use crate::secp::{P, U256, is_valid_secp_x};
use std::fs;
use std::io::Write;
use std::path::Path;
use std::time::Instant;

pub struct PtfWhtConfig {
    pub m: usize,
    pub d: u32,
    pub offset: u64,
    pub iters: usize,
    pub margin: f64,
    pub out_path: Option<String>,
    pub threads: usize,
}

impl Default for PtfWhtConfig {
    fn default() -> Self {
        Self {
            m: 18,
            d: 8,
            offset: 0,
            iters: 300,
            margin: 1.0,
            out_path: None,
            threads: num_threads(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct PtfWhtResult {
    pub m: usize,
    pub d: u32,
    pub offset: u64,
    pub n_points: usize,
    pub valid_count: usize,
    pub invalid_count: usize,
    pub low_deg_dim: usize,
    pub all_lt_p: bool,
    pub continuous_iters: usize,
    pub polish_iters: usize,
    pub max_abs_u: i64,
    pub min_signed_w: i128,
    pub max_abs_w: i128,
    pub lane_bits_needed: u32,
    pub verified: bool,
    pub legendre_ms: f64,
    pub solve_ms: f64,
    pub verify_ms: f64,
    pub total_ms: f64,
    pub u_int: Vec<i64>,
}

fn num_threads() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
}

/// Choose largest power-of-two thread count <= `max_threads` and <= `n / 1024`.
fn effective_pow2_threads(n: usize, max_threads: usize) -> usize {
    let mut t = 1usize;
    while t * 2 <= max_threads && t * 2048 <= n {
        t *= 2;
    }
    t
}

/// Computes exact `secp256k1` Legendre signs `s[t] ∈ {-1, +1}` for `x = offset + t`, `t ∈ 0..2^m`.
pub fn compute_secp_signs(m: usize, offset: u64, threads: usize) -> (Vec<i8>, usize, usize, bool) {
    let n = 1usize << m;
    let mut signs = vec![0i8; n];
    let n_threads = threads.max(1).min(n);
    let chunk = (n + n_threads - 1) / n_threads;

    let mut counts = vec![(0usize, 0usize); n_threads];
    std::thread::scope(|sc| {
        let mut rest = signs.as_mut_slice();
        for (tid, cnt_slot) in counts.iter_mut().enumerate() {
            let start = tid * chunk;
            if start >= n {
                break;
            }
            let len = chunk.min(n - start);
            let (slice, next) = rest.split_at_mut(len);
            rest = next;
            sc.spawn(move || {
                let mut v = 0usize;
                let mut inv = 0usize;
                for (i, slot) in slice.iter_mut().enumerate() {
                    let x = U256::from_u64(offset.wrapping_add((start + i) as u64));
                    if is_valid_secp_x(x) {
                        *slot = 1;
                        v += 1;
                    } else {
                        *slot = -1;
                        inv += 1;
                    }
                }
                *cnt_slot = (v, inv);
            });
        }
    });

    let valid: usize = counts.iter().map(|c| c.0).sum();
    let invalid: usize = counts.iter().map(|c| c.1).sum();
    let max_x = U256::from_u64(offset).adc(U256::from_u64((n - 1) as u64));
    let all_lt_p = !max_x.1 && max_x.0 < P;
    (signs, valid, invalid, all_lt_p)
}

/// Sequential in-place unnormalized FWHT on `f64` slice of power-of-two length.
#[inline]
fn fwht_f64_seq(a: &mut [f64]) {
    let n = a.len();
    let mut len = 1usize;
    while len < n {
        let step = len << 1;
        let mut i = 0usize;
        while i < n {
            let (lo, hi) = a[i..i + step].split_at_mut(len);
            for j in 0..len {
                let u = lo[j];
                let v = hi[j];
                lo[j] = u + v;
                hi[j] = u - v;
            }
            i += step;
        }
        len = step;
    }
}

/// Parallel in-place unnormalized FWHT on `f64` slice of power-of-two length.
pub fn fwht_f64_par(a: &mut [f64], max_threads: usize) {
    let n = a.len();
    let t = effective_pow2_threads(n, max_threads);
    if t == 1 {
        fwht_f64_seq(a);
        return;
    }
    let chunk = n / t;
    // Lower stages (len < chunk): each thread runs independently in L1/L2 cache!
    std::thread::scope(|sc| {
        for slice in a.chunks_mut(chunk) {
            sc.spawn(move || {
                fwht_f64_seq(slice);
            });
        }
    });
    // Upper stages (len >= chunk): split each butterfly block across threads.
    let mut len = chunk;
    while len < n {
        let step = len << 1;
        let num_blocks = n / step;
        let sub_threads = (t / num_blocks).max(1);
        let sub_len = len / sub_threads;
        std::thread::scope(|sc| {
            for block in a.chunks_mut(step) {
                let (lo, hi) = block.split_at_mut(len);
                for (lo_c, hi_c) in lo.chunks_mut(sub_len).zip(hi.chunks_mut(sub_len)) {
                    sc.spawn(move || {
                        for j in 0..lo_c.len() {
                            let u = lo_c[j];
                            let v = hi_c[j];
                            lo_c[j] = u + v;
                            hi_c[j] = u - v;
                        }
                    });
                }
            }
        });
        len = step;
    }
}

/// Projects `src` onto `H_{>d}` (`w = (1 / N) * H(high_d(H(src)))`) into `dst` in parallel.
fn project_high_deg_f64(src: &[f64], dst: &mut [f64], d: u32, max_threads: usize) {
    let n = src.len();
    dst.copy_from_slice(src);
    fwht_f64_par(dst, max_threads);
    let t = effective_pow2_threads(n, max_threads);
    let chunk = n / t;
    let inv_n = 1.0 / (n as f64);
    std::thread::scope(|sc| {
        for (tid, slice) in dst.chunks_mut(chunk).enumerate() {
            let base = tid * chunk;
            sc.spawn(move || {
                for (i, val) in slice.iter_mut().enumerate() {
                    if (base + i).count_ones() <= d {
                        *val = 0.0;
                    } else {
                        *val *= inv_n;
                    }
                }
            });
        }
    });
    fwht_f64_par(dst, max_threads);
}

/// Sequential in-place exact `i64` FWHT.
fn fwht_i64_seq(a: &mut [i64]) {
    let n = a.len();
    let mut len = 1usize;
    while len < n {
        let step = len << 1;
        let mut i = 0usize;
        while i < n {
            let (lo, hi) = a[i..i + step].split_at_mut(len);
            for j in 0..len {
                let u = lo[j];
                let v = hi[j];
                lo[j] = u + v;
                hi[j] = u - v;
            }
            i += step;
        }
        len = step;
    }
}

/// Parallel in-place exact `i64` FWHT.
pub fn fwht_i64_par(a: &mut [i64], max_threads: usize) {
    let n = a.len();
    let t = effective_pow2_threads(n, max_threads);
    if t == 1 {
        fwht_i64_seq(a);
        return;
    }
    let chunk = n / t;
    std::thread::scope(|sc| {
        for slice in a.chunks_mut(chunk) {
            sc.spawn(move || fwht_i64_seq(slice));
        }
    });
    let mut len = chunk;
    while len < n {
        let step = len << 1;
        let num_blocks = n / step;
        let sub_threads = (t / num_blocks).max(1);
        let sub_len = len / sub_threads;
        std::thread::scope(|sc| {
            for block in a.chunks_mut(step) {
                let (lo, hi) = block.split_at_mut(len);
                for (lo_c, hi_c) in lo.chunks_mut(sub_len).zip(hi.chunks_mut(sub_len)) {
                    sc.spawn(move || {
                        for j in 0..lo_c.len() {
                            let u = lo_c[j];
                            let v = hi_c[j];
                            lo_c[j] = u + v;
                            hi_c[j] = u - v;
                        }
                    });
                }
            }
        });
        len = step;
    }
}

/// Sequential in-place exact `i128` FWHT (zero overflow risk for independent verification).
fn fwht_i128_seq(a: &mut [i128]) {
    let n = a.len();
    let mut len = 1usize;
    while len < n {
        let step = len << 1;
        let mut i = 0usize;
        while i < n {
            let (lo, hi) = a[i..i + step].split_at_mut(len);
            for j in 0..len {
                let u = lo[j];
                let v = hi[j];
                lo[j] = u + v;
                hi[j] = u - v;
            }
            i += step;
        }
        len = step;
    }
}

/// Parallel in-place exact `i128` FWHT.
pub fn fwht_i128_par(a: &mut [i128], max_threads: usize) {
    let n = a.len();
    let t = effective_pow2_threads(n, max_threads);
    if t == 1 {
        fwht_i128_seq(a);
        return;
    }
    let chunk = n / t;
    std::thread::scope(|sc| {
        for slice in a.chunks_mut(chunk) {
            sc.spawn(move || fwht_i128_seq(slice));
        }
    });
    let mut len = chunk;
    while len < n {
        let step = len << 1;
        let num_blocks = n / step;
        let sub_threads = (t / num_blocks).max(1);
        let sub_len = len / sub_threads;
        std::thread::scope(|sc| {
            for block in a.chunks_mut(step) {
                let (lo, hi) = block.split_at_mut(len);
                for (lo_c, hi_c) in lo.chunks_mut(sub_len).zip(hi.chunks_mut(sub_len)) {
                    sc.spawn(move || {
                        for j in 0..lo_c.len() {
                            let u = lo_c[j];
                            let v = hi_c[j];
                            lo_c[j] = u + v;
                            hi_c[j] = u - v;
                        }
                    });
                }
            }
        });
        len = step;
    }
}

/// Exact integer `w_int = H(high_d(H(u_int)))` using `i64`.
fn eval_w_i64(u_int: &[i64], d: u32, max_threads: usize) -> Vec<i64> {
    let mut buf = u_int.to_vec();
    fwht_i64_par(&mut buf, max_threads);
    for (s, val) in buf.iter_mut().enumerate() {
        if s.count_ones() <= d {
            *val = 0;
        }
    }
    fwht_i64_par(&mut buf, max_threads);
    buf
}

/// Independent exact `i128` verifier for `u_int`:
/// checks `∀ t, s[t] * w[t] > 0` and `∀ S with popcount(S) <= d, fwht(w)[S] == 0`.
pub fn verify_dual_exact_i128(
    signs: &[i8],
    u_int: &[i64],
    d: u32,
    max_threads: usize,
) -> (bool, i128, i128) {
    let n = signs.len();
    let mut w: Vec<i128> = u_int.iter().map(|&v| v as i128).collect();
    fwht_i128_par(&mut w, max_threads);
    for (s, val) in w.iter_mut().enumerate() {
        if s.count_ones() <= d {
            *val = 0;
        }
    }
    fwht_i128_par(&mut w, max_threads);

    let mut min_signed = i128::MAX;
    let mut max_abs = 0i128;
    for t in 0..n {
        let sw = (signs[t] as i128) * w[t];
        if sw < min_signed {
            min_signed = sw;
        }
        let aw = w[t].abs();
        if aw > max_abs {
            max_abs = aw;
        }
    }
    if min_signed <= 0 {
        return (false, min_signed, max_abs);
    }

    // Independent low-degree orthogonality check: fwht(w)[S] == 0 for all popcount(S) <= d
    fwht_i128_par(&mut w, max_threads);
    for (s, &val) in w.iter().enumerate() {
        if s.count_ones() <= d && val != 0 {
            return (false, min_signed, max_abs);
        }
    }
    (true, min_signed, max_abs)
}

/// Solve continuous dual `u` using Nesterov-accelerated projected gradient on `H_{>d}`
/// minimizing `0.5 * sum_t max(0, margin - s[t] * (P_{>d} u)[t])^2`, plus optional L_inf cap.
fn solve_continuous_nesterov(
    signs: &[i8],
    d: u32,
    max_iters: usize,
    margin: f64,
    threads: usize,
) -> (Vec<f64>, usize) {
    let n = signs.len();
    let mut u: Vec<f64> = signs.iter().map(|&s| s as f64).collect();
    let mut u_prev = u.clone();
    let mut y = u.clone();
    let mut w = vec![0.0f64; n];

    let mut best_u = u.clone();
    let mut best_ratio = f64::NEG_INFINITY;
    let mut mom_k = 0usize;
    let mut iters_used = max_iters;

    for iter in 1..=max_iters {
        project_high_deg_f64(&y, &mut w, d, threads);

        let mut min_sw = f64::INFINITY;
        let mut max_abs_y = 0.0f64;
        let mut viol_count = 0usize;
        let mut grad_dot_diff = 0.0f64;

        // Compute stats and step u_next = y + eta * r(w)
        // Because ||P_{>d}||_2 = 1, step size eta = 1.0 is exact for L = 1,
        // and slight over-relaxation 1.35 speeds up margin separation.
        let eta = 1.25f64;
        for t in 0..n {
            let st = signs[t] as f64;
            let sw = st * w[t];
            if sw < min_sw {
                min_sw = sw;
            }
            let ay = y[t].abs();
            if ay > max_abs_y {
                max_abs_y = ay;
            }
            let viol = margin - sw;
            let step = if viol > 0.0 {
                viol_count += 1;
                st * viol * eta
            } else {
                0.0
            };
            let u_new = y[t] + step;
            grad_dot_diff += (-step) * (u_new - u[t]);
            u_prev[t] = u[t];
            u[t] = u_new;
        }

        if min_sw > 0.0 && max_abs_y > 0.0 {
            let ratio = min_sw / max_abs_y;
            if ratio > best_ratio {
                best_ratio = ratio;
                best_u.copy_from_slice(&y);
            }
        }

        if viol_count == 0 {
            // Reached full target margin! Check final ratio and stop early once strong.
            iters_used = iter;
            break;
        }

        // Adaptive Nesterov restart (O'Donoghue–Candes)
        if grad_dot_diff > 0.0 {
            mom_k = 0;
            y.copy_from_slice(&u);
        } else {
            mom_k += 1;
            let beta = ((mom_k as f64) - 1.0) / ((mom_k as f64) + 2.0);
            for t in 0..n {
                y[t] = u[t] + beta * (u[t] - u_prev[t]);
            }
        }
    }

    if best_ratio > 0.0 {
        (best_u, iters_used)
    } else {
        (u, iters_used)
    }
}

/// Box-constrained FISTA on `u ∈ [-1, 1]^N` to maximize `min_t s[t] * (P_{>d} u)[t] / ||u||_∞`.
fn refine_box_constrained(
    signs: &[i8],
    u_init: &[f64],
    d: u32,
    iters: usize,
    target_gamma: f64,
    threads: usize,
) -> Vec<f64> {
    let n = signs.len();
    let max_init = u_init.iter().fold(1e-12f64, |acc, &v| acc.max(v.abs()));
    let mut u: Vec<f64> = u_init.iter().map(|&v| (v / max_init).clamp(-1.0, 1.0)).collect();
    let mut u_prev = u.clone();
    let mut y = u.clone();
    let mut w = vec![0.0f64; n];
    let mut r = vec![0.0f64; n];
    let mut g = vec![0.0f64; n];

    let mut best_u = u.clone();
    let mut best_min = f64::NEG_INFINITY;
    let mut mom_k = 0usize;

    for _ in 0..iters {
        project_high_deg_f64(&y, &mut w, d, threads);
        let mut min_sw = f64::INFINITY;
        let mut viol_cnt = 0usize;
        for t in 0..n {
            let st = signs[t] as f64;
            let sw = st * w[t];
            if sw < min_sw {
                min_sw = sw;
            }
            let viol = target_gamma - sw;
            if viol > 0.0 {
                viol_cnt += 1;
                r[t] = st * viol;
            } else {
                r[t] = 0.0;
            }
        }
        if min_sw > best_min {
            best_min = min_sw;
            best_u.copy_from_slice(&y);
        }
        if viol_cnt == 0 {
            break;
        }
        project_high_deg_f64(&r, &mut g, d, threads);
        let mut restart_dot = 0.0f64;
        for t in 0..n {
            let u_new = (y[t] + 1.5 * g[t]).clamp(-1.0, 1.0);
            restart_dot += (y[t] - u_new) * (u_new - u[t]);
            u_prev[t] = u[t];
            u[t] = u_new;
        }
        if restart_dot > 0.0 {
            mom_k = 0;
            y.copy_from_slice(&u);
        } else {
            mom_k += 1;
            let beta = ((mom_k as f64) - 1.0) / ((mom_k as f64) + 2.0);
            for t in 0..n {
                y[t] = (u[t] + beta * (u[t] - u_prev[t])).clamp(-1.0, 1.0);
            }
        }
    }
    best_u
}

/// Try quantizing continuous `u` to integers in `[-scale, +scale]` with up to `max_polish`
/// greedy integer polishing rounds on any remaining sign violations.
fn try_quantize_and_polish(
    signs: &[i8],
    u_cont: &[f64],
    d: u32,
    scale: i64,
    max_polish: usize,
    threads: usize,
) -> Option<(Vec<i64>, usize)> {
    let n = signs.len();
    let max_abs = u_cont.iter().fold(1e-12f64, |acc, &v| acc.max(v.abs()));
    let mult = (scale as f64) / max_abs;
    let mut u_int: Vec<i64> = u_cont
        .iter()
        .map(|&v| (v * mult).round().clamp(-(scale as f64), scale as f64) as i64)
        .collect();

    for round in 0..=max_polish {
        let w_int = eval_w_i64(&u_int, d, threads);
        let mut viols = 0usize;
        let mut changed = 0usize;
        for t in 0..n {
            let sw = (signs[t] as i64) * w_int[t];
            if sw <= 0 {
                viols += 1;
            }
        }
        if viols == 0 {
            return Some((u_int, round));
        }
        if round == max_polish || viols > n / 20 {
            return None;
        }
        // Nudge violated entries (and very tiny-margin entries) in direction of signs[t]
        let small_thresh = (n as i64) / 8;
        for t in 0..n {
            let st = signs[t] as i64;
            let sw = st * w_int[t];
            if sw <= 0 || (viols <= 64 && sw < small_thresh) {
                let next = (u_int[t] + st).clamp(-scale, scale);
                if next != u_int[t] {
                    u_int[t] = next;
                    changed += 1;
                }
            }
        }
        if changed == 0 {
            return None;
        }
    }
    None
}

/// Computes `lane_bits` such that `2 * max_abs_w * 2^m < 2^lane_bits` (for Lean's `fastMom` packing).
fn compute_lane_bits(m: usize, max_abs_w: i128) -> u32 {
    let prod: u128 = 2u128
        .saturating_mul(max_abs_w.unsigned_abs())
        .saturating_mul(1u128 << m);
    let mut bits = 1u32;
    while bits < 128 && (1u128 << bits) <= prod {
        bits += 1;
    }
    bits
}

pub fn run_ptf_wht(cfg: &PtfWhtConfig) -> PtfWhtResult {
    let t_total = Instant::now();
    let n = 1usize << cfg.m;

    let t_leg = Instant::now();
    let (signs, valid_count, invalid_count, all_lt_p) =
        compute_secp_signs(cfg.m, cfg.offset, cfg.threads);
    let legendre_ms = t_leg.elapsed().as_secs_f64() * 1000.0;

    let low_deg_dim: usize = (0..n).filter(|s| s.count_ones() <= cfg.d).count();

    let t_solve = Instant::now();
    let (u_cont, continuous_iters) =
        solve_continuous_nesterov(&signs, cfg.d, cfg.iters, cfg.margin, cfg.threads);

    // Sweep quantization scales (plus smaller 8, 12 for ultra-compact Lean kernels!)
    let scales: [i64; 9] = [8, 12, 16, 24, 32, 48, 64, 96, 128];
    let mut found: Option<(Vec<i64>, usize)> = None;
    for &s in &scales {
        if let Some(res) = try_quantize_and_polish(&signs, &u_cont, cfg.d, s, 12, cfg.threads) {
            found = Some(res);
            break;
        }
    }

    // If best scale > 32 or not found, run box-constrained L_inf refinement and re-sweep!
    let need_box_refine = match &found {
        None => true,
        Some((u, _)) => u.iter().map(|v| v.abs()).max().unwrap_or(0) > 32,
    };
    if need_box_refine {
        let mut w_tmp = vec![0.0f64; n];
        let max_u = u_cont.iter().fold(1e-12f64, |acc, &v| acc.max(v.abs()));
        let u_unit: Vec<f64> = u_cont.iter().map(|&v| v / max_u).collect();
        project_high_deg_f64(&u_unit, &mut w_tmp, cfg.d, cfg.threads);
        let cur_min = (0..n)
            .map(|t| (signs[t] as f64) * w_tmp[t])
            .fold(f64::INFINITY, f64::min);
        let target_gamma = (cur_min * 1.5).max(0.06).min(0.25);
        let u_box = refine_box_constrained(&signs, &u_cont, cfg.d, 120, target_gamma, cfg.threads);
        for &s in &scales {
            let best_so_far = found
                .as_ref()
                .map(|(u, _)| u.iter().map(|v| v.abs()).max().unwrap_or(i64::MAX))
                .unwrap_or(i64::MAX);
            if s >= best_so_far {
                break;
            }
            if let Some(res) = try_quantize_and_polish(&signs, &u_box, cfg.d, s, 12, cfg.threads) {
                found = Some(res);
                break;
            }
        }
    }

    // Final fallback at higher scales if needed
    if found.is_none() {
        for &s in &[192i64, 256, 512, 1024] {
            if let Some(res) = try_quantize_and_polish(&signs, &u_cont, cfg.d, s, 12, cfg.threads) {
                found = Some(res);
                break;
            }
        }
    }
    let solve_ms = t_solve.elapsed().as_secs_f64() * 1000.0;

    let (u_int, polish_iters) = found.unwrap_or_else(|| (vec![0i64; n], 0));
    let max_abs_u = u_int.iter().map(|v| v.abs()).max().unwrap_or(0);

    let t_ver = Instant::now();
    let (verified, min_signed_w, max_abs_w) =
        verify_dual_exact_i128(&signs, &u_int, cfg.d, cfg.threads);
    let verify_ms = t_ver.elapsed().as_secs_f64() * 1000.0;
    let lane_bits_needed = compute_lane_bits(cfg.m, max_abs_w);
    let total_ms = t_total.elapsed().as_secs_f64() * 1000.0;

    let result = PtfWhtResult {
        m: cfg.m,
        d: cfg.d,
        offset: cfg.offset,
        n_points: n,
        valid_count,
        invalid_count,
        low_deg_dim,
        all_lt_p,
        continuous_iters,
        polish_iters,
        max_abs_u,
        min_signed_w,
        max_abs_w,
        lane_bits_needed,
        verified,
        legendre_ms,
        solve_ms,
        verify_ms,
        total_ms,
        u_int,
    };

    if let Some(path) = &cfg.out_path {
        write_ptf_json(path, &result).expect("failed to write ptf-wht output JSON");
    }

    result
}

fn write_ptf_json(path: &str, r: &PtfWhtResult) -> std::io::Result<()> {
    if let Some(parent) = Path::new(path).parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)?;
        }
    }
    let file = fs::File::create(path)?;
    let mut w = std::io::BufWriter::new(file);
    writeln!(w, "{{")?;
    writeln!(w, "  \"m\": {},", r.m)?;
    writeln!(w, "  \"d\": {},", r.d)?;
    writeln!(w, "  \"offset\": {},", r.offset)?;
    writeln!(w, "  \"n_points\": {},", r.n_points)?;
    writeln!(w, "  \"valid_count\": {},", r.valid_count)?;
    writeln!(w, "  \"invalid_count\": {},", r.invalid_count)?;
    writeln!(w, "  \"low_deg_dim\": {},", r.low_deg_dim)?;
    writeln!(w, "  \"all_lt_p\": {},", r.all_lt_p)?;
    writeln!(w, "  \"continuous_iters\": {},", r.continuous_iters)?;
    writeln!(w, "  \"polish_iters\": {},", r.polish_iters)?;
    writeln!(w, "  \"max_abs_u\": {},", r.max_abs_u)?;
    writeln!(w, "  \"min_signed_w\": {},", r.min_signed_w)?;
    writeln!(w, "  \"max_abs_w\": {},", r.max_abs_w)?;
    writeln!(w, "  \"lane_bits_needed\": {},", r.lane_bits_needed)?;
    writeln!(w, "  \"verified\": {},", r.verified)?;
    writeln!(w, "  \"legendre_ms\": {:.3},", r.legendre_ms)?;
    writeln!(w, "  \"solve_ms\": {:.3},", r.solve_ms)?;
    writeln!(w, "  \"verify_ms\": {:.3},", r.verify_ms)?;
    writeln!(w, "  \"total_ms\": {:.3},", r.total_ms)?;
    write!(w, "  \"u_int\": [")?;
    for (i, &v) in r.u_int.iter().enumerate() {
        if i > 0 {
            write!(w, ",")?;
        }
        write!(w, "{}", v)?;
    }
    writeln!(w, "]")?;
    writeln!(w, "}}")?;
    w.flush()
}

pub fn print_ptf_report(r: &PtfWhtResult) {
    let low_pct = 100.0 * (r.low_deg_dim as f64) / (r.n_points as f64);
    println!("=== ptf-wht (m={}, d={}, offset={}) ===", r.m, r.d, r.offset);
    println!(
        "  Points: {} (valid={}, invalid={}, all < p: {})",
        r.n_points, r.valid_count, r.invalid_count, r.all_lt_p
    );
    println!(
        "  Subspace: low_deg_dim = {} / {} ({:.2}%), high_deg_dim = {} ({:.2}%)",
        r.low_deg_dim,
        r.n_points,
        low_pct,
        r.n_points - r.low_deg_dim,
        100.0 - low_pct
    );
    println!(
        "  Dual seed: max|u| = {}, continuous_iters = {}, polish_iters = {}",
        r.max_abs_u, r.continuous_iters, r.polish_iters
    );
    println!(
        "  Weights:   min(s*w) = {}, max|w| = {}, lane_bits_needed = {}",
        r.min_signed_w, r.max_abs_w, r.lane_bits_needed
    );
    println!("  Independent exact i128 verification: {}", r.verified);
    println!(
        "  Timing:    legendre={:.1}ms, solve={:.1}ms, verify={:.1}ms, total={:.1}ms",
        r.legendre_ms, r.solve_ms, r.verify_ms, r.total_ms
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fwht_involution() {
        let mut a: Vec<i128> = (0..1024).map(|i| ((i * 37) % 19) as i128 - 9).collect();
        let orig = a.clone();
        fwht_i128_par(&mut a, 4);
        fwht_i128_par(&mut a, 4);
        for i in 0..1024 {
            assert_eq!(a[i], orig[i] * 1024);
        }
    }

    #[test]
    fn test_ptf_wht_small_m12_d5() {
        let cfg = PtfWhtConfig {
            m: 12,
            d: 5,
            offset: 0,
            iters: 150,
            margin: 1.0,
            out_path: None,
            threads: 4,
        };
        let res = run_ptf_wht(&cfg);
        assert!(res.verified, "m=12, d=5 dual must verify exactly");
        assert!(res.all_lt_p);
        assert!(res.max_abs_u <= 64);
        assert!(res.min_signed_w > 0);
    }
}
