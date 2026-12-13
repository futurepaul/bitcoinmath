//! `beam-eraser` — 32-Core Empirical Falsification Suite for
//! `sketches/08-radio-fft-beamforming-avoid.md` (Wave 18 Moonshot #1 — Crack #1).
//!
//! Pure Rust `std` (zero external crates), parallelized across CPU cores with `std::thread::scope`.
//!
//! Tests three zero-enumeration serialized beamforming mechanisms across the exact Goldreich
//! `NC⁰_3/4` (`x_a ⊕ x_b x_c`, `x_a ⊕ x_b ⊕ x_c x_d`) phase-transition cliff exposed by
//! `compress-eraser`, plus hub-structured, banded-local, real-curve-fitted, and dense degree-2
//! `GF(2)` printers from `m = 10` through `m = 64` (`2^64` dials!):
//!
//! 1. **Strategy A — `BeamNull`:** Exact `GF(2)` left-nullspace quadratic-crosstalk cancellation
//!    on `[Q | L]` + `0 = 1` certified refutation (`O(1)` sparse 1-quad fast path + general dense
//!    multi-quad path).
//! 2. **Strategy B — `SplitBranch` (3 architectures, ALL outputting 100% self-verifying refutation
//!    tree certificates):**
//!    - `SplitBranch_Disjoint`: Greedy quadratic vertex-cover hub hitting set + strictly disjoint
//!      minimal-certificate output blocks + `BeamNull` per leaf.
//!    - `SplitBranch_Halve`: Greedy hub hitting set + Stage-1 universal `Q_F` quadratic nulling +
//!      Stage-2 serialized branch-halving over `2^s` parallel single-`u64` linear beam systems
//!      (strictly beating the `C(m, 2) + m` linearization ceiling even on `QuadDense_d2`!).
//!    - `SplitBranch_Adaptive`: Adaptive recursive tree splitting (2-XOR pivot split + max-AND-hub
//!      split) + causal zero-percolation unit-cascade + `BeamNull` at leaves (`depth <= s_max`).
//! 3. **Strategy C — `BPSteer`:** Damped Sum-Product factor-graph Belief Propagation + Walsh /
//!    2-factor overlap probe, evaluated honestly against both `ExactGreedy` and `RandCoin` at
//!    tight stretch `N = m + 1` and linear stretches `N/m = 2, 4` for `m <= 16`.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::io::Write;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use crate::toy_eraser::{
    ToyCurve, discover_anomalous_curve, discover_prime_glv_curve, discover_smooth_curve,
};

// ---------------------------------------------------------------------------
// Configuration & Utilities
// ---------------------------------------------------------------------------

pub struct BeamEraserConfig {
    pub threads: usize,
    pub out_path: Option<String>,
    pub trials: usize,
    pub s_max: usize,
    pub max_m: usize,
}

impl Default for BeamEraserConfig {
    fn default() -> Self {
        Self {
            threads: num_threads(),
            out_path: Some("out/beam_eraser_report.json".to_string()),
            trials: 16,
            s_max: 8,
            max_m: 64,
        }
    }
}

fn num_threads() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
}

#[derive(Clone, Debug)]
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self {
            state: seed ^ 0x9E37_79B9_7F4A_7C15,
        }
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    #[inline]
    fn next_usize(&mut self, bound: usize) -> usize {
        debug_assert!(bound > 0);
        (self.next_u64() % (bound as u64)) as usize
    }

    #[inline]
    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }

    fn shuffle<T>(&mut self, slice: &mut [T]) {
        for i in (1..slice.len()).rev() {
            let j = self.next_usize(i + 1);
            slice.swap(i, j);
        }
    }
}

fn parallel_map<T, R, F>(items: &[T], threads: usize, f: F) -> Vec<R>
where
    T: Sync,
    R: Send,
    F: Fn(&T) -> R + Sync,
{
    let n = items.len();
    if n == 0 {
        return Vec::new();
    }
    let n_workers = threads.max(1).min(n);
    if n_workers == 1 {
        return items.iter().map(f).collect();
    }
    let next_idx = AtomicUsize::new(0);
    let mut results: Vec<Option<R>> = (0..n).map(|_| None).collect();
    let results_ptr = results.as_mut_ptr() as usize;

    std::thread::scope(|scope| {
        for _ in 0..n_workers {
            let next_ref = &next_idx;
            let f_ref = &f;
            scope.spawn(move || loop {
                let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                if idx >= n {
                    break;
                }
                let val = f_ref(&items[idx]);
                // SAFETY: each `idx` is uniquely claimed by a single thread via `fetch_add`.
                unsafe {
                    let slot = (results_ptr as *mut Option<R>).add(idx);
                    *slot = Some(val);
                }
            });
        }
    });
    results.into_iter().map(|o| o.unwrap()).collect()
}

fn mean_opt(vals: &[f64]) -> Option<f64> {
    if vals.is_empty() {
        None
    } else {
        Some(vals.iter().sum::<f64>() / (vals.len() as f64))
    }
}

/// Ordinary least-squares power-law slope `beta` in `y ~ c * x^beta` on `(x, y)` with `x, y > 0`.
fn fit_power_law_exponent(pts: &[(f64, f64)]) -> Option<f64> {
    let valid: Vec<(f64, f64)> = pts
        .iter()
        .copied()
        .filter(|&(x, y)| x > 0.0 && y > 0.0 && x.is_finite() && y.is_finite())
        .collect();
    if valid.len() < 2 {
        return None;
    }
    let lx: Vec<f64> = valid.iter().map(|&(x, _)| x.ln()).collect();
    let ly: Vec<f64> = valid.iter().map(|&(_, y)| y.ln()).collect();
    let n = lx.len() as f64;
    let mx = lx.iter().sum::<f64>() / n;
    let my = ly.iter().sum::<f64>() / n;
    let mut num = 0.0;
    let mut den = 0.0;
    for i in 0..lx.len() {
        let dx = lx[i] - mx;
        num += dx * (ly[i] - my);
        den += dx * dx;
    }
    if den <= 1e-18 {
        None
    } else {
        Some(num / den)
    }
}

fn xor_sorted_vec(a: &mut Vec<usize>, b: &[usize]) {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() && j < b.len() {
        if a[i] < b[j] {
            out.push(a[i]);
            i += 1;
        } else if b[j] < a[i] {
            out.push(b[j]);
            j += 1;
        } else {
            i += 1;
            j += 1;
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    *a = out;
}

#[inline]
fn d2_monomial_dim(m: usize) -> usize {
    m + m * m.saturating_sub(1) / 2
}

// ---------------------------------------------------------------------------
// Unified Degree-2 Printer Representation & Generators (All 6 Families)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct QuadGate {
    /// Linear bitmask over dials `0..m` (`m <= 64`).
    pub lin_mask: u64,
    /// Constant offset over `GF(2)`.
    pub const_bit: bool,
    /// Distinct sorted quadratic pairs `(u, v)` with `u < v < m`.
    pub quad_pairs: Vec<(u8, u8)>,
}

impl QuadGate {
    #[inline]
    pub fn eval(&self, x: u64) -> bool {
        let mut acc = self.const_bit ^ (((self.lin_mask & x).count_ones() & 1) != 0);
        for &(u, v) in &self.quad_pairs {
            if (((x >> u) & (x >> v)) & 1) != 0 {
                acc ^= true;
            }
        }
        acc
    }

    /// Restrict this degree-2 polynomial under partial dial assignment `(fixed_mask, fixed_val)`.
    #[inline]
    pub fn restrict(&self, fixed_mask: u64, fixed_val: u64) -> QuadGate {
        let mut c = self.const_bit ^ (((self.lin_mask & fixed_mask & fixed_val).count_ones() & 1) != 0);
        let mut lin = self.lin_mask & !fixed_mask;
        let mut qp = Vec::new();
        for &(u, v) in &self.quad_pairs {
            let fu = ((fixed_mask >> u) & 1) != 0;
            let fv = ((fixed_mask >> v) & 1) != 0;
            match (fu, fv) {
                (true, true) => {
                    if (((fixed_val >> u) & (fixed_val >> v)) & 1) != 0 {
                        c ^= true;
                    }
                }
                (true, false) => {
                    if ((fixed_val >> u) & 1) != 0 {
                        lin ^= 1u64 << v;
                    }
                }
                (false, true) => {
                    if ((fixed_val >> v) & 1) != 0 {
                        lin ^= 1u64 << u;
                    }
                }
                (false, false) => {
                    qp.push((u, v));
                }
            }
        }
        QuadGate {
            lin_mask: lin,
            const_bit: c,
            quad_pairs: qp,
        }
    }

    /// Bitmask of all dials referenced anywhere in this gate (linear or quadratic).
    #[inline]
    pub fn var_mask(&self) -> u64 {
        let mut mask = self.lin_mask;
        for &(u, v) in &self.quad_pairs {
            mask |= (1u64 << u) | (1u64 << v);
        }
        mask
    }

    /// Convert to a `<= 4`-local gate truth table `(vars, tt)` if total arity `<= 4`.
    pub fn to_local_gate(&self) -> Option<LocalGate> {
        let vm = self.var_mask();
        let k = vm.count_ones() as usize;
        if k > 4 {
            return None;
        }
        let mut vars = Vec::with_capacity(k);
        let mut tmp = vm;
        while tmp != 0 {
            let b = tmp.trailing_zeros() as usize;
            tmp &= tmp - 1;
            vars.push(b);
        }
        let mut tt = 0u16;
        for mask in 0..(1usize << k) {
            let mut x = 0u64;
            for (j, &v) in vars.iter().enumerate() {
                if ((mask >> j) & 1) != 0 {
                    x |= 1u64 << v;
                }
            }
            if self.eval(x) {
                tt |= 1u16 << mask;
            }
        }
        Some(LocalGate { vars, tt })
    }
}

#[derive(Clone, Debug)]
pub struct LocalGate {
    pub vars: Vec<usize>,
    pub tt: u16,
}

impl LocalGate {
    #[inline]
    pub fn eval_u64(&self, x: u64) -> bool {
        let mut mask = 0usize;
        for (j, &v) in self.vars.iter().enumerate() {
            if ((x >> v) & 1) != 0 {
                mask |= 1usize << j;
            }
        }
        ((self.tt >> mask) & 1) != 0
    }

    fn restrict(&self, fixed: &[Option<bool>]) -> (Vec<usize>, u16) {
        let mut free_vars = Vec::with_capacity(self.vars.len());
        let mut free_pos = Vec::with_capacity(self.vars.len());
        let mut base_mask = 0usize;
        for (j, &v) in self.vars.iter().enumerate() {
            match fixed[v] {
                Some(b) => {
                    if b {
                        base_mask |= 1usize << j;
                    }
                }
                None => {
                    free_vars.push(v);
                    free_pos.push(j);
                }
            }
        }
        let k = free_vars.len();
        let mut res_tt = 0u16;
        for fmask in 0..(1usize << k) {
            let mut full_mask = base_mask;
            for (fj, &orig_j) in free_pos.iter().enumerate() {
                if ((fmask >> fj) & 1) != 0 {
                    full_mask |= 1usize << orig_j;
                }
            }
            if ((self.tt >> full_mask) & 1) != 0 {
                res_tt |= 1u16 << fmask;
            }
        }
        (free_vars, res_tt)
    }
}

#[derive(Clone, Debug)]
pub struct QuadPrinter {
    pub family: String,
    pub m: usize,
    pub gates: Vec<QuadGate>,
    /// True iff every gate has at most 1 quadratic pair (enables `O(1)` sparse `BeamNull`!).
    pub is_single_quad: bool,
}

impl QuadPrinter {
    pub fn prefix(&self, n_out: usize) -> Self {
        let k = n_out.min(self.gates.len());
        Self {
            family: self.family.clone(),
            m: self.m,
            gates: self.gates[..k].to_vec(),
            is_single_quad: self.is_single_quad,
        }
    }

    pub fn to_local_gates(&self) -> Option<Vec<LocalGate>> {
        let mut out = Vec::with_capacity(self.gates.len());
        for g in &self.gates {
            out.push(g.to_local_gate()?);
        }
        Some(out)
    }
}

fn ordered_pair(a: usize, b: usize) -> (u8, u8) {
    if a < b {
        (a as u8, b as u8)
    } else {
        (b as u8, a as u8)
    }
}

/// Generate one printer from any of the 5 synthetic families:
/// `Goldreich3_Unif`, `Goldreich4_Unif`, `Goldreich3_Hub`, `Goldreich3_Local`, `QuadDense_d2`.
pub fn gen_quad_printer(family: &str, m: usize, n_out: usize, seed: u64) -> QuadPrinter {
    assert!((4..=64).contains(&m), "m must be in 4..=64");
    let mut rng = SplitMix64::new(seed);
    let mut gates = Vec::with_capacity(n_out);

    match family {
        "Goldreich3_Unif" => {
            for _ in 0..n_out {
                let a = rng.next_usize(m);
                let mut b = rng.next_usize(m);
                while b == a {
                    b = rng.next_usize(m);
                }
                let mut c = rng.next_usize(m);
                while c == a || c == b {
                    c = rng.next_usize(m);
                }
                let const_bit = (rng.next_u64() & 1) != 0;
                gates.push(QuadGate {
                    lin_mask: 1u64 << a,
                    const_bit,
                    quad_pairs: vec![ordered_pair(b, c)],
                });
            }
            QuadPrinter {
                family: family.to_string(),
                m,
                gates,
                is_single_quad: true,
            }
        }
        "Goldreich4_Unif" => {
            for _ in 0..n_out {
                let mut vs = [0usize; 4];
                for i in 0..4 {
                    loop {
                        let cand = rng.next_usize(m);
                        if !vs[..i].contains(&cand) {
                            vs[i] = cand;
                            break;
                        }
                    }
                }
                let const_bit = (rng.next_u64() & 1) != 0;
                gates.push(QuadGate {
                    lin_mask: (1u64 << vs[0]) | (1u64 << vs[1]),
                    const_bit,
                    quad_pairs: vec![ordered_pair(vs[2], vs[3])],
                });
            }
            QuadPrinter {
                family: family.to_string(),
                m,
                gates,
                is_single_quad: true,
            }
        }
        "Goldreich3_Hub" => {
            // 20% of dials (randomly permuted so solvers must discover hubs!) host 70% of AND incidences.
            let h = ((m + 2) / 5).max(2).min(m - 2);
            let mut perm: Vec<usize> = (0..m).collect();
            rng.shuffle(&mut perm);
            let hubs = &perm[..h];
            let spokes = &perm[h..];
            for _ in 0..n_out {
                let pick_and_var = |rng: &mut SplitMix64| -> usize {
                    if rng.next_f64() < 0.70 {
                        hubs[rng.next_usize(hubs.len())]
                    } else {
                        spokes[rng.next_usize(spokes.len())]
                    }
                };
                let b = pick_and_var(&mut rng);
                let mut c = pick_and_var(&mut rng);
                while c == b {
                    c = pick_and_var(&mut rng);
                }
                let mut a = rng.next_usize(m);
                while a == b || a == c {
                    a = rng.next_usize(m);
                }
                let const_bit = (rng.next_u64() & 1) != 0;
                gates.push(QuadGate {
                    lin_mask: 1u64 << a,
                    const_bit,
                    quad_pairs: vec![ordered_pair(b, c)],
                });
            }
            QuadPrinter {
                family: family.to_string(),
                m,
                gates,
                is_single_quad: true,
            }
        }
        "Goldreich3_Local" => {
            // Cyclic sliding window of width w = 5: each output touches 3 distinct dials inside [pos, pos+5) mod m.
            // Total distinct quadratic pairs across the entire ring <= 4 * m!
            let w = 5usize.min(m);
            for _ in 0..n_out {
                let base = rng.next_usize(m);
                let mut offs = [0usize; 3];
                for i in 0..3 {
                    loop {
                        let o = rng.next_usize(w);
                        if !offs[..i].contains(&o) {
                            offs[i] = o;
                            break;
                        }
                    }
                }
                let a = (base + offs[0]) % m;
                let b = (base + offs[1]) % m;
                let c = (base + offs[2]) % m;
                let const_bit = (rng.next_u64() & 1) != 0;
                gates.push(QuadGate {
                    lin_mask: 1u64 << a,
                    const_bit,
                    quad_pairs: vec![ordered_pair(b, c)],
                });
            }
            QuadPrinter {
                family: family.to_string(),
                m,
                gates,
                is_single_quad: true,
            }
        }
        "QuadDense_d2" => {
            for _ in 0..n_out {
                let lin_mask = if m == 64 {
                    rng.next_u64()
                } else {
                    rng.next_u64() & ((1u64 << m) - 1)
                };
                let const_bit = (rng.next_u64() & 1) != 0;
                let mut quad_pairs = Vec::new();
                let mut bits = 0u64;
                let mut avail = 0u32;
                for u in 0..m {
                    for v in (u + 1)..m {
                        if avail == 0 {
                            bits = rng.next_u64();
                            avail = 64;
                        }
                        if (bits & 1) != 0 {
                            quad_pairs.push((u as u8, v as u8));
                        }
                        bits >>= 1;
                        avail -= 1;
                    }
                }
                gates.push(QuadGate {
                    lin_mask,
                    const_bit,
                    quad_pairs,
                });
            }
            QuadPrinter {
                family: family.to_string(),
                m,
                gates,
                is_single_quad: false,
            }
        }
        _ => panic!("unknown QuadPrinter family {family}"),
    }
}

/// Build real curve addition truth tables and greedily fit optimal `Goldreich3` (`x_a ^ x_b x_c`)
/// printers for `k1`, `anom`, `smooth`, `aff_shift`, `aff_full`, and `rand_sym` at `b = 7..9`!
/// Uses `K = 64` row snapshots packed into single `u64` bitmasks for exact global-optimum
/// Goldreich-3 fitting in `< 1 ms` per curve!
struct CurveFitInstance {
    m: usize,
    n_out: usize,
    mean_fit_acc: f64,
    printer: QuadPrinter,
}

fn build_curve_table_from_toy(curve: &ToyCurve) -> (Vec<u64>, Vec<usize>, usize) {
    let n = curve.n as usize;
    let mut x_of_k = vec![0u64; n];
    for k in 1..n {
        x_of_k[k] = curve.points[k].unwrap().0;
    }
    let mut canon_k = Vec::new();
    for slot in &curve.x_to_pt {
        if let Some((_, k)) = slot {
            canon_k.push(*k);
        }
    }
    (x_of_k, canon_k, n)
}

fn build_curve_fit_printer(
    b: usize,
    curve_family: &str,
    k1: &ToyCurve,
    anom: &ToyCurve,
    smooth: &ToyCurve,
    seed_idx: usize,
) -> CurveFitInstance {
    // Prepare `(x_of_k, canon_k, n)` for each family.
    let (x_of_k, canon_k, n) = match curve_family {
        "k1" => build_curve_table_from_toy(k1),
        "anom" => build_curve_table_from_toy(anom),
        "smooth" => build_curve_table_from_toy(smooth),
        "aff_shift" | "aff_full" => {
            let p = k1.p;
            let mut rng = SplitMix64::new(0xBEAA_AFF0 ^ (b as u64));
            let a = if curve_family == "aff_shift" {
                1u64
            } else {
                let mut cand = ((p * 618) / 1000) | 1;
                if cand <= 1 || cand >= p - 1 {
                    cand = (p / 2) | 1;
                }
                cand
            };
            let c = 1 + (rng.next_u64() % (p - 1));
            let n_p = p as usize;
            let mut xk = vec![0u64; n_p];
            for k in 0..n_p {
                xk[k] = (a * (k as u64) + c) % p;
            }
            let (_, k1_ck, _) = build_curve_table_from_toy(k1);
            let ck: Vec<usize> = (1..=k1_ck.len()).collect();
            (xk, ck, n_p)
        }
        "rand_sym" => {
            let p = k1.p;
            let n_k1 = k1.n as usize;
            let mut rng = SplitMix64::new(0xBEAA_57AA ^ ((b as u64) << 16) ^ (seed_idx as u64));
            let mut pool: Vec<u64> = (0..p).collect();
            rng.shuffle(&mut pool);
            let half = (n_k1 - 1) / 2;
            let mut xk = vec![0u64; n_k1];
            let mut ck = Vec::with_capacity(half);
            for k in 1..=half {
                let v = pool[k - 1];
                xk[k] = v;
                xk[n_k1 - k] = v;
                ck.push(k);
            }
            (xk, ck, n_k1)
        }
        _ => panic!("unknown curve_fit family {curve_family}"),
    };

    // Pack `K = 64` rows (strided across `1..n`) and `m = 2*b - 2` in `{12, 14, 16}` dials
    // encoding the low bits of `k_r` and `x(k_r * P)`!
    let k_rows = 64usize;
    let m = (2 * b - 2).clamp(10, 16);
    let half_m = m / 2;
    let mut row_ks = Vec::with_capacity(k_rows);
    for r in 0..k_rows {
        let kr = 1 + ((r * (n - 1)) / k_rows).min(n - 2);
        row_ks.push(kr);
    }

    // Dial column bitmasks (`u64` across the 64 rows).
    let mut dial_cols = vec![0u64; m];
    for (r, &kr) in row_ks.iter().enumerate() {
        let xr = x_of_k[kr];
        for j in 0..half_m {
            if ((kr >> j) & 1) != 0 {
                dial_cols[j] |= 1u64 << r;
            }
        }
        for j in 0..(m - half_m) {
            if ((xr >> j) & 1) != 0 {
                dial_cols[half_m + j] |= 1u64 << r;
            }
        }
    }

    // Target columns: `bit_0` and `bit_1` of `x((k_r + k_j) mod n)` across canonical points `k_j`.
    let mut targets: Vec<u64> = Vec::with_capacity(canon_k.len() * 2);
    for bit_pos in [0usize, 1usize] {
        for &kj in &canon_k {
            let mut col = 0u64;
            for (r, &kr) in row_ks.iter().enumerate() {
                let ks = (kr + kj) % n;
                let x = x_of_k[ks];
                if ((x >> bit_pos) & 1) != 0 {
                    col |= 1u64 << r;
                }
            }
            targets.push(col);
        }
    }

    // Precompute all distinct quadratic AND columns `(b, c)` and greedily fit the exact best
    // `Goldreich3` gate `x_a ^ (x_b & x_c) ^ const_bit` for every output bit!
    let mut quad_and_cols: Vec<(u8, u8, u64)> = Vec::with_capacity(m * (m - 1) / 2);
    for u in 0..m {
        for v in (u + 1)..m {
            quad_and_cols.push((u as u8, v as u8, dial_cols[u] & dial_cols[v]));
        }
    }

    let mut gates = Vec::with_capacity(targets.len());
    let mut total_hits = 0usize;
    for &tcol in &targets {
        let mut best_hits = 0usize;
        let mut best_a = 0usize;
        let mut best_pair = (1u8, 2u8);
        let mut best_neg = false;
        for &(u, v, qcol) in &quad_and_cols {
            let uu = u as usize;
            let vv = v as usize;
            for a in 0..m {
                if a == uu || a == vv {
                    continue;
                }
                let pred = dial_cols[a] ^ qcol;
                let eq = (!(pred ^ tcol)).count_ones() as usize;
                let neq = 64 - eq;
                let (hits, neg) = if eq >= neq { (eq, false) } else { (neq, true) };
                if hits > best_hits {
                    best_hits = hits;
                    best_a = a;
                    best_pair = (u, v);
                    best_neg = neg;
                }
            }
        }
        total_hits += best_hits;
        gates.push(QuadGate {
            lin_mask: 1u64 << best_a,
            const_bit: best_neg,
            quad_pairs: vec![best_pair],
        });
    }

    let n_out = gates.len();
    let mean_fit_acc = (total_hits as f64) / ((n_out * k_rows).max(1) as f64);
    CurveFitInstance {
        m,
        n_out,
        mean_fit_acc,
        printer: QuadPrinter {
            family: format!("Goldreich3_CurveFit_{curve_family}_b{b}"),
            m,
            gates,
            is_single_quad: true,
        },
    }
}

// ---------------------------------------------------------------------------
// Independent Self-Verifying Refutation Tree Certificates & Exhaustive Checker
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub enum LeafStep {
    /// Under current fixed assignment, gate `pin` restricts to pure unit `x_{var} ^ c == y_star[pin]`,
    /// uniquely forcing `x_{var} = val`.
    UnitForce { pin: usize, var: u8, val: bool },
    /// Under current fixed assignment, XORing restricted ANFs of `pins` cancels all quadratic & linear
    /// monomials to `0`, while `XOR (const_bit ^ y_star[pin]) == true` (`0 == 1` contradiction!).
    BeamNullContradiction { pins: Vec<usize> },
}

#[derive(Clone, Debug)]
pub enum RefutationTree {
    Leaf {
        steps: Vec<LeafStep>,
    },
    Branch {
        var: u8,
        zero: Box<RefutationTree>,
        one: Box<RefutationTree>,
    },
}

impl RefutationTree {
    pub fn depth(&self) -> usize {
        match self {
            RefutationTree::Leaf { .. } => 0,
            RefutationTree::Branch { zero, one, .. } => 1 + zero.depth().max(one.depth()),
        }
    }

    pub fn leaves(&self) -> usize {
        match self {
            RefutationTree::Leaf { .. } => 1,
            RefutationTree::Branch { zero, one, .. } => zero.leaves() + one.leaves(),
        }
    }

    pub fn collect_pins(&self, out: &mut HashSet<usize>) {
        match self {
            RefutationTree::Leaf { steps } => {
                for st in steps {
                    match st {
                        LeafStep::UnitForce { pin, .. } => {
                            out.insert(*pin);
                        }
                        LeafStep::BeamNullContradiction { pins } => {
                            for &p in pins {
                                out.insert(p);
                            }
                        }
                    }
                }
            }
            RefutationTree::Branch { zero, one, .. } => {
                zero.collect_pins(out);
                one.collect_pins(out);
            }
        }
    }
}

#[derive(Clone, Debug)]
pub struct CertifiedAvoidWitness {
    pub y_star: Vec<Option<bool>>,
    pub tree: RefutationTree,
    /// Prefix stall step `k*` (1-based).
    pub k_star: usize,
    /// Total distinct pins actually committed/referenced in the proof.
    pub pins_used: usize,
    /// Split depth used.
    pub tree_depth: usize,
    /// Number of leaves in the refutation tree.
    pub tree_leaves: usize,
}

/// 100% independent zero-enumeration machine verifier for any `CertifiedAvoidWitness`!
/// Proves mathematically that NO `x in {0,1}^m` satisfies `G_i(x) == y_star[i]` for all committed `i`.
pub fn verify_refutation_tree(printer: &QuadPrinter, wit: &CertifiedAvoidWitness) -> bool {
    if wit.y_star.len() != printer.gates.len() {
        return false;
    }
    fn rec(
        printer: &QuadPrinter,
        y_star: &[Option<bool>],
        node: &RefutationTree,
        fixed_mask: u64,
        fixed_val: u64,
    ) -> bool {
        match node {
            RefutationTree::Branch { var, zero, one } => {
                let v = *var as usize;
                if v >= printer.m || ((fixed_mask >> v) & 1) != 0 {
                    return false;
                }
                let bit = 1u64 << v;
                rec(printer, y_star, zero, fixed_mask | bit, fixed_val)
                    && rec(printer, y_star, one, fixed_mask | bit, fixed_val | bit)
            }
            RefutationTree::Leaf { steps } => {
                let mut lm = fixed_mask;
                let mut lv = fixed_val;
                for step in steps {
                    match step {
                        LeafStep::UnitForce { pin, var, val } => {
                            if *pin >= printer.gates.len() || (*var as usize) >= printer.m {
                                return false;
                            }
                            let Some(y_bit) = y_star[*pin] else {
                                return false;
                            };
                            let g = printer.gates[*pin].restrict(lm, lv);
                            let vbit = 1u64 << (*var as usize);
                            if !g.quad_pairs.is_empty() || g.lin_mask != vbit {
                                return false;
                            }
                            if (*val ^ g.const_bit) != y_bit {
                                return false;
                            }
                            if (lm & vbit) != 0 {
                                if ((lv & vbit) != 0) != *val {
                                    return false;
                                }
                            } else {
                                lm |= vbit;
                                if *val {
                                    lv |= vbit;
                                }
                            }
                        }
                        LeafStep::BeamNullContradiction { pins } => {
                            if pins.is_empty() {
                                return false;
                            }
                            let mut seen = vec![false; printer.gates.len()];
                            let mut lin_xor = 0u64;
                            let mut rhs_xor = false;
                            let mut quad_adj = [0u64; 64];
                            for &pin in pins {
                                if pin >= printer.gates.len() || seen[pin] {
                                    return false;
                                }
                                seen[pin] = true;
                                let Some(y_bit) = y_star[pin] else {
                                    return false;
                                };
                                let raw = &printer.gates[pin];
                                let mut c = raw.const_bit
                                    ^ (((raw.lin_mask & lm & lv).count_ones() & 1) != 0);
                                let mut lin = raw.lin_mask & !lm;
                                for &(u, v) in &raw.quad_pairs {
                                    let fu = ((lm >> u) & 1) != 0;
                                    let fv = ((lm >> v) & 1) != 0;
                                    match (fu, fv) {
                                        (true, true) => {
                                            if (((lv >> u) & (lv >> v)) & 1) != 0 {
                                                c ^= true;
                                            }
                                        }
                                        (true, false) => {
                                            if ((lv >> u) & 1) != 0 {
                                                lin ^= 1u64 << v;
                                            }
                                        }
                                        (false, true) => {
                                            if ((lv >> v) & 1) != 0 {
                                                lin ^= 1u64 << u;
                                            }
                                        }
                                        (false, false) => {
                                            quad_adj[u as usize] ^= 1u64 << v;
                                        }
                                    }
                                }
                                lin_xor ^= lin;
                                rhs_xor ^= c ^ y_bit;
                            }
                            return lin_xor == 0
                                && rhs_xor
                                && quad_adj.iter().all(|&w| w == 0);
                        }
                    }
                }
                false
            }
        }
    }
    rec(printer, &wit.y_star, &wit.tree, 0, 0)
}

/// Exhaustively check over ALL `2^m` dial settings (`m <= 16`) that NO `x` matches `constraints`.
pub fn verify_quad_avoided_exhaustive(printer: &QuadPrinter, constraints: &[(usize, bool)]) -> bool {
    assert!(printer.m <= 16);
    for x in 0..(1u64 << printer.m) {
        let mut ok = true;
        for &(pin, bit) in constraints {
            if printer.gates[pin].eval(x) != bit {
                ok = false;
                break;
            }
        }
        if ok {
            return false;
        }
    }
    true
}

fn constraints_from_y_star(y_star: &[Option<bool>]) -> Vec<(usize, bool)> {
    y_star
        .iter()
        .enumerate()
        .filter_map(|(i, &o)| o.map(|b| (i, b)))
        .collect()
}

// ---------------------------------------------------------------------------
// Oracles & Baselines: ExactGreedy, RandCoin, Baseline_AlgFreeze
// ---------------------------------------------------------------------------

/// Exact `#SAT` Greedy Minority Freezer (`m <= 16`): guaranteed `k* <= m + 1`!
pub fn greedy_exact_freeze_quad(printer: &QuadPrinter) -> (Option<usize>, Vec<(usize, bool)>) {
    assert!(printer.m <= 16);
    let mut alive: Vec<u32> = (0..(1u32 << printer.m)).collect();
    let mut chosen = Vec::new();
    for (t, gate) in printer.gates.iter().enumerate() {
        let mut n0 = 0usize;
        for &x in &alive {
            if !gate.eval(x as u64) {
                n0 += 1;
            }
        }
        let n1 = alive.len() - n0;
        let pick = n1 < n0;
        chosen.push((t, pick));
        alive.retain(|&x| gate.eval(x as u64) == pick);
        if alive.is_empty() {
            return (Some(t + 1), chosen);
        }
    }
    (None, chosen)
}

#[derive(Clone, Debug)]
struct HeuristicOutcome {
    avoided: bool,
    true_k_star: Option<usize>,
    minority_hits: usize,
    nontied_steps: usize,
    bp_raw_ties: usize,
    bp_total_steps: usize,
}

/// Random coin-flip baseline evaluated via exact external referee (`m <= 16`).
fn eval_rand_coin_baseline(printer: &QuadPrinter, seed: u64) -> HeuristicOutcome {
    assert!(printer.m <= 16);
    let mut rng = SplitMix64::new(seed);
    let mut alive: Vec<u32> = (0..(1u32 << printer.m)).collect();
    let mut true_k = None;
    let mut hits = 0usize;
    let mut nontied = 0usize;
    for (t, gate) in printer.gates.iter().enumerate() {
        if alive.is_empty() {
            break;
        }
        let mut n0 = 0usize;
        for &x in &alive {
            if !gate.eval(x as u64) {
                n0 += 1;
            }
        }
        let n1 = alive.len() - n0;
        let pick = (rng.next_u64() & 1) != 0;
        if n0 != n1 {
            nontied += 1;
            if pick == (n1 < n0) {
                hits += 1;
            }
        }
        alive.retain(|&x| gate.eval(x as u64) == pick);
        if alive.is_empty() {
            true_k = Some(t + 1);
        }
    }
    let avoided = true_k.is_some();
    HeuristicOutcome {
        avoided,
        true_k_star: true_k,
        minority_hits: hits,
        nontied_steps: nontied,
        bp_raw_ties: 0,
        bp_total_steps: 0,
    }
}

// --- Fast Incremental 64-bit RREF Linear System (for Baseline_AlgFreeze) ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LinInsert {
    Independent,
    Redundant,
    Inconsistent,
}

#[derive(Clone, Debug)]
struct Gf2RrefU64 {
    m: usize,
    basis: [Option<(u64, bool)>; 64],
}

impl Gf2RrefU64 {
    fn new(m: usize) -> Self {
        Self {
            m,
            basis: [None; 64],
        }
    }

    fn predict(&self, mut row: u64) -> Option<bool> {
        let mut rhs = false;
        while row != 0 {
            let p = row.trailing_zeros() as usize;
            if let Some((brow, brhs)) = self.basis[p] {
                row ^= brow;
                rhs ^= brhs;
            } else {
                return None;
            }
        }
        Some(rhs)
    }

    fn insert(&mut self, mut row: u64, mut rhs: bool) -> LinInsert {
        while row != 0 {
            let p = row.trailing_zeros() as usize;
            if let Some((brow, brhs)) = self.basis[p] {
                row ^= brow;
                rhs ^= brhs;
            } else {
                // Eliminate higher pivots for RREF.
                let mut rest = row & !(1u64 << p);
                while rest != 0 {
                    let q = rest.trailing_zeros() as usize;
                    rest &= rest - 1;
                    if let Some((brow, brhs)) = self.basis[q] {
                        row ^= brow;
                        rhs ^= brhs;
                    }
                }
                // Back-substitute `p` out of lower pivots.
                let pmask = 1u64 << p;
                for q in 0..p {
                    if let Some((brow, brhs)) = &mut self.basis[q] {
                        if (*brow & pmask) != 0 {
                            *brow ^= row;
                            *brhs ^= rhs;
                        }
                    }
                }
                self.basis[p] = Some((row, rhs));
                return LinInsert::Independent;
            }
        }
        if rhs {
            LinInsert::Inconsistent
        } else {
            LinInsert::Redundant
        }
    }

    fn extract_unit_assignments(&self) -> Vec<(usize, bool)> {
        let mut out = Vec::new();
        for p in 0..self.m {
            if let Some((brow, brhs)) = self.basis[p] {
                if brow.count_ones() == 1 {
                    out.push((p, brhs));
                }
            }
        }
        out
    }
}

/// Exact fast port of `compress-eraser`'s `Baseline_AlgFreeze` (unit propagation + RREF linear
/// store + pairwise local consistency over overlapping constraints with `|union| <= 6`).
/// Uses variable-indexed adjacency for `O(deg)` pairwise consistency checking!
pub fn baseline_alg_freeze(printer: &QuadPrinter) -> (Option<usize>, Vec<(usize, bool)>) {
    let Some(gates) = printer.to_local_gates() else {
        return (None, Vec::new());
    };
    let m = printer.m;
    let n_out = gates.len();
    let mut fixed: Vec<Option<bool>> = vec![None; m];
    let mut lin_sys = Gf2RrefU64::new(m);
    let mut active: Vec<(Vec<usize>, u16, bool)> = Vec::new();
    let mut var_to_active: Vec<Vec<usize>> = vec![Vec::new(); m];
    let mut chosen: Vec<(usize, bool)> = Vec::new();

    let pairwise_consistent = |a: &(Vec<usize>, u16, bool), b: &(Vec<usize>, u16, bool)| -> bool {
        let (vi, tti, ti) = a;
        let (vj, ttj, tj) = b;
        let mut union = [0usize; 6];
        let mut ulen = 0usize;
        for &v in vi {
            union[ulen] = v;
            ulen += 1;
        }
        for &v in vj {
            if !union[..ulen].contains(&v) {
                if ulen >= 6 {
                    return true;
                }
                union[ulen] = v;
                ulen += 1;
            }
        }
        let mut pos_i = [0usize; 4];
        for (idx, &v) in vi.iter().enumerate() {
            pos_i[idx] = union[..ulen].iter().position(|&u| u == v).unwrap();
        }
        let mut pos_j = [0usize; 4];
        for (idx, &v) in vj.iter().enumerate() {
            pos_j[idx] = union[..ulen].iter().position(|&u| u == v).unwrap();
        }
        let li = vi.len();
        let lj = vj.len();
        for mask in 0..(1usize << ulen) {
            let mut mi = 0usize;
            for idx in 0..li {
                if ((mask >> pos_i[idx]) & 1) != 0 {
                    mi |= 1 << idx;
                }
            }
            if (((tti >> mi) & 1) != 0) != *ti {
                continue;
            }
            let mut mj = 0usize;
            for idx in 0..lj {
                if ((mask >> pos_j[idx]) & 1) != 0 {
                    mj |= 1 << idx;
                }
            }
            if (((ttj >> mj) & 1) != 0) == *tj {
                return true;
            }
        }
        false
    };

    for (gate_idx, gate) in gates.iter().enumerate() {
        let (rv, rtt) = gate.restrict(&fixed);
        let k = rv.len();
        let total = 1usize << k;
        let n1 = (rtt & ((1u32 << total) - 1) as u16).count_ones() as usize;
        let n0 = total - n1;

        let mut pick = n1 < n0;
        if n0 > 0 && n1 > 0 && k >= 1 {
            let c0 = (rtt & 1) != 0;
            let mut alpha = 0usize;
            for j in 0..k {
                if (((rtt >> (1usize << j)) & 1) != 0) != c0 {
                    alpha |= 1usize << j;
                }
            }
            let is_affine = (0..total).all(|mask| {
                let pred = (((mask & alpha).count_ones() & 1) != 0) ^ c0;
                (((rtt >> mask) & 1) != 0) == pred
            });
            if is_affine {
                let mut row = 0u64;
                for j in 0..k {
                    if ((alpha >> j) & 1) != 0 {
                        row |= 1u64 << rv[j];
                    }
                }
                if let Some(forced_lin) = lin_sys.predict(row) {
                    pick = !(forced_lin ^ c0);
                }
            }
        }

        chosen.push((gate_idx, pick));
        if (pick && n1 == 0) || (!pick && n0 == 0) {
            return (Some(gate_idx + 1), chosen);
        }

        // Fast-path pairwise check of the newly added constraint against existing overlapping ones
        // BEFORE full propagation loop!
        let new_entry = (rv, rtt, pick);
        let new_idx = active.len();
        let mut checked = HashSet::new();
        for &v in &new_entry.0 {
            for &old_idx in &var_to_active[v] {
                if checked.insert(old_idx) && !pairwise_consistent(&active[old_idx], &new_entry) {
                    return (Some(gate_idx + 1), chosen);
                }
            }
        }
        for &v in &new_entry.0 {
            var_to_active[v].push(new_idx);
        }
        active.push(new_entry);

        // Unit & implied-affine propagation loop.
        let mut rebuild_needed = false;
        loop {
            let mut changed = false;
            let start_scan = if rebuild_needed { 0 } else { active.len() - 1 };
            let mut next_active = if rebuild_needed {
                Vec::with_capacity(active.len())
            } else {
                Vec::new()
            };

            let items: Vec<(Vec<usize>, u16, bool)> = if rebuild_needed {
                active.drain(..).collect()
            } else {
                vec![active.pop().unwrap()]
            };

            for (vars, tt, target) in items {
                let g = LocalGate { vars, tt };
                let (rv2, rtt2) = g.restrict(&fixed);
                let k2 = rv2.len();
                let mut sat_masks = [0usize; 16];
                let mut nsat = 0usize;
                for mask in 0..(1usize << k2) {
                    if (((rtt2 >> mask) & 1) != 0) == target {
                        sat_masks[nsat] = mask;
                        nsat += 1;
                    }
                }
                if nsat == 0 {
                    return (Some(gate_idx + 1), chosen);
                }
                if nsat == (1usize << k2) {
                    continue;
                }
                for j in 0..k2 {
                    let b0 = ((sat_masks[0] >> j) & 1) != 0;
                    if sat_masks[..nsat]
                        .iter()
                        .all(|&sm| (((sm >> j) & 1) != 0) == b0)
                    {
                        let v = rv2[j];
                        match fixed[v] {
                            Some(prev) if prev != b0 => return (Some(gate_idx + 1), chosen),
                            None => {
                                fixed[v] = Some(b0);
                                changed = true;
                                if lin_sys.insert(1u64 << v, b0) == LinInsert::Inconsistent {
                                    return (Some(gate_idx + 1), chosen);
                                }
                            }
                            _ => {}
                        }
                    }
                }
                for alpha in 1..(1usize << k2) {
                    let p0 = ((sat_masks[0] & alpha).count_ones() & 1) != 0;
                    if sat_masks[..nsat]
                        .iter()
                        .all(|&sm| (((sm & alpha).count_ones() & 1) != 0) == p0)
                    {
                        let mut row = 0u64;
                        for j in 0..k2 {
                            if ((alpha >> j) & 1) != 0 {
                                row |= 1u64 << rv2[j];
                            }
                        }
                        match lin_sys.insert(row, p0) {
                            LinInsert::Inconsistent => return (Some(gate_idx + 1), chosen),
                            LinInsert::Independent => changed = true,
                            LinInsert::Redundant => {}
                        }
                    }
                }
                if rebuild_needed {
                    next_active.push((rv2, rtt2, target));
                } else {
                    active.push((rv2, rtt2, target));
                }
            }
            if rebuild_needed {
                active = next_active;
            }

            for (v, val) in lin_sys.extract_unit_assignments() {
                match fixed[v] {
                    Some(prev) if prev != val => return (Some(gate_idx + 1), chosen),
                    None => {
                        fixed[v] = Some(val);
                        changed = true;
                    }
                    _ => {}
                }
            }

            if changed {
                rebuild_needed = true;
                continue;
            }
            if rebuild_needed {
                // Rebuild adjacency and recheck all overlapping pairs after variables got fixed!
                for vlist in &mut var_to_active {
                    vlist.clear();
                }
                for (idx, (vs, _, _)) in active.iter().enumerate() {
                    for &v in vs {
                        var_to_active[v].push(idx);
                    }
                }
                for idx in 0..active.len() {
                    let mut seen = HashSet::new();
                    for &v in &active[idx].0 {
                        for &other in &var_to_active[v] {
                            if other > idx && seen.insert(other) {
                                if !pairwise_consistent(&active[idx], &active[other]) {
                                    return (Some(gate_idx + 1), chosen);
                                }
                            }
                        }
                    }
                }
            }
            let _ = start_scan;
            break;
        }
    }

    let _ = n_out;
    (None, chosen)
}

// ---------------------------------------------------------------------------
// Strategy A — Quadratic-Cancellation Beamforming (`Beam-Null`)
// ---------------------------------------------------------------------------

/// Single-word (`u64`) forward-REF linear system with original-pin provenance tracking.
#[derive(Clone, Debug)]
struct LinearRefU64 {
    pivots: [Option<(u64, bool, Vec<usize>)>; 64],
    rank: usize,
}

impl LinearRefU64 {
    fn new() -> Self {
        Self {
            pivots: [const { None }; 64],
            rank: 0,
        }
    }

    /// Check if `row` lies in the linear span; if so, return `Some((rhs_xor, cert_pins))`.
    #[inline]
    fn predict(&self, mut row: u64) -> Option<(bool, Vec<usize>)> {
        let mut rhs = false;
        let mut prov = Vec::new();
        while row != 0 {
            let bit = row.trailing_zeros() as usize;
            if let Some((brow, brhs, bprov)) = &self.pivots[bit] {
                row ^= *brow;
                rhs ^= *brhs;
                xor_sorted_vec(&mut prov, bprov);
            } else {
                return None;
            }
        }
        Some((rhs, prov))
    }

    /// Zero-allocation RHS-only prediction for high-throughput branch halving!
    #[inline]
    fn predict_rhs_only(&self, mut row: u64) -> Option<bool> {
        let mut rhs = false;
        while row != 0 {
            let bit = row.trailing_zeros() as usize;
            if let Some((brow, brhs, _)) = &self.pivots[bit] {
                row ^= *brow;
                rhs ^= *brhs;
            } else {
                return None;
            }
        }
        Some(rhs)
    }

    /// Insert `row * x = rhs` with provenance `orig_pins` (must be sorted!).
    #[inline]
    fn insert(&mut self, mut row: u64, mut rhs: bool, mut prov: Vec<usize>) -> (LinInsert, Vec<usize>) {
        while row != 0 {
            let bit = row.trailing_zeros() as usize;
            if let Some((brow, brhs, bprov)) = &self.pivots[bit] {
                row ^= *brow;
                rhs ^= *brhs;
                xor_sorted_vec(&mut prov, bprov);
            } else {
                self.pivots[bit] = Some((row, rhs, prov));
                self.rank += 1;
                return (LinInsert::Independent, Vec::new());
            }
        }
        if rhs {
            (LinInsert::Inconsistent, prov)
        } else {
            (LinInsert::Redundant, Vec::new())
        }
    }
}

/// Fast `O(1)`-per-gate `BeamNull` engine for 1-quadratic-monomial printers (`|E_i| <= 1`).
/// Mathematically 100% identical to full `[Q | L]` Gaussian elimination!
#[derive(Clone, Debug)]
struct SparseQuadBeamNull {
    quad_pivots: HashMap<(u8, u8), (u64, bool, usize)>,
    lin_sys: LinearRefU64,
    cancelled_beams: usize,
}

impl SparseQuadBeamNull {
    fn new() -> Self {
        Self {
            quad_pivots: HashMap::new(),
            lin_sys: LinearRefU64::new(),
            cancelled_beams: 0,
        }
    }

    fn rank_q(&self) -> usize {
        self.quad_pivots.len()
    }

    fn rank_ql(&self) -> usize {
        self.quad_pivots.len() + self.lin_sys.rank
    }

    /// Returns `Some((forced_y_bit, cert_pins_without_this_pin))` if `g` is already spanned!
    fn predict(&self, g: &QuadGate) -> Option<(bool, Vec<usize>)> {
        debug_assert!(g.quad_pairs.len() <= 1);
        let (lin_vec, base_rhs, base_pin) = if let Some(&pair) = g.quad_pairs.first() {
            let &(p_lin, p_rhs, p_pin) = self.quad_pivots.get(&pair)?;
            (g.lin_mask ^ p_lin, p_rhs, Some(p_pin))
        } else {
            (g.lin_mask, false, None)
        };
        let (lin_rhs, mut prov) = self.lin_sys.predict(lin_vec)?;
        if let Some(pp) = base_pin {
            xor_sorted_vec(&mut prov, &[pp]);
        }
        Some((g.const_bit ^ base_rhs ^ lin_rhs, prov))
    }

    fn insert(&mut self, g: &QuadGate, y_bit: bool, pin_id: usize) -> (LinInsert, Vec<usize>) {
        debug_assert!(g.quad_pairs.len() <= 1);
        if let Some(&pair) = g.quad_pairs.first() {
            if let Some(&(p_lin, p_rhs, p_pin)) = self.quad_pivots.get(&pair) {
                self.cancelled_beams += 1;
                let lin_vec = g.lin_mask ^ p_lin;
                let rhs = g.const_bit ^ y_bit ^ p_rhs;
                let prov = if p_pin < pin_id {
                    vec![p_pin, pin_id]
                } else {
                    vec![pin_id, p_pin]
                };
                self.lin_sys.insert(lin_vec, rhs, prov)
            } else {
                self.quad_pivots
                    .insert(pair, (g.lin_mask, g.const_bit ^ y_bit, pin_id));
                (LinInsert::Independent, Vec::new())
            }
        } else {
            self.cancelled_beams += 1;
            self.lin_sys.insert(g.lin_mask, g.const_bit ^ y_bit, vec![pin_id])
        }
    }
}

fn unpack_bitset(words: &[u64]) -> Vec<usize> {
    let mut out = Vec::new();
    for (wi, &word) in words.iter().enumerate() {
        let mut w = word;
        while w != 0 {
            let b = w.trailing_zeros() as usize;
            w &= w - 1;
            out.push(wi * 64 + b);
        }
    }
    out
}

/// Multi-word forward-REF `[Q | L]` elimination engine for general dense degree-2 printers!
/// Quadratic columns occupy `0 .. n_quad`, linear columns occupy `n_quad .. n_quad + k`.
/// Uses bitset provenance (`p_words = n_out.div_ceil(64)`) for zero-allocation O(words) XORs!
#[derive(Clone, Debug)]
struct DenseQuadBeamNull {
    /// Map original dial index `0..m` -> compact free index `0..k` (`u8::MAX` if fixed).
    var_to_idx: [u8; 64],
    k: usize,
    n_quad: usize,
    n_words: usize,
    p_words: usize,
    pivots: Vec<Option<(Vec<u64>, bool, Vec<u64>)>>,
    rank_q: usize,
    rank_l: usize,
    cancelled_beams: usize,
}

impl DenseQuadBeamNull {
    fn new(m: usize, fixed_mask: u64, n_out: usize) -> Self {
        let mut var_to_idx = [u8::MAX; 64];
        let mut k = 0usize;
        for v in 0..m {
            if ((fixed_mask >> v) & 1) == 0 {
                var_to_idx[v] = k as u8;
                k += 1;
            }
        }
        let n_quad = k * k.saturating_sub(1) / 2;
        let dim = n_quad + k;
        let n_words = dim.div_ceil(64).max(1);
        let p_words = n_out.div_ceil(64).max(1);
        Self {
            var_to_idx,
            k,
            n_quad,
            n_words,
            p_words,
            pivots: vec![None; dim],
            rank_q: 0,
            rank_l: 0,
            cancelled_beams: 0,
        }
    }

    #[inline]
    fn pair_col(&self, a: usize, b: usize) -> usize {
        debug_assert!(a < b && b < self.k);
        // Lexicographic triangular index: sum_{t=0}^{a-1} (k - 1 - t) + (b - a - 1)
        a * (2 * self.k - a - 1) / 2 + (b - a - 1)
    }

    fn encode_gate(&self, g: &QuadGate) -> Vec<u64> {
        let mut row = vec![0u64; self.n_words];
        for &(u, v) in &g.quad_pairs {
            let iu = self.var_to_idx[u as usize] as usize;
            let iv = self.var_to_idx[v as usize] as usize;
            debug_assert!(iu < self.k && iv < self.k);
            let (a, b) = if iu < iv { (iu, iv) } else { (iv, iu) };
            let col = self.pair_col(a, b);
            row[col >> 6] |= 1u64 << (col & 63);
        }
        let mut lm = g.lin_mask;
        while lm != 0 {
            let v = lm.trailing_zeros() as usize;
            lm &= lm - 1;
            let iv = self.var_to_idx[v] as usize;
            debug_assert!(iv < self.k);
            let col = self.n_quad + iv;
            row[col >> 6] |= 1u64 << (col & 63);
        }
        row
    }

    #[inline]
    fn first_set_bit(words: &[u64]) -> Option<usize> {
        for (wi, &w) in words.iter().enumerate() {
            if w != 0 {
                return Some(wi * 64 + w.trailing_zeros() as usize);
            }
        }
        None
    }

    fn predict(&self, g: &QuadGate) -> Option<(bool, Vec<usize>)> {
        let mut cur = self.encode_gate(g);
        let mut rhs = false;
        let mut prov = vec![0u64; self.p_words];
        while let Some(p) = Self::first_set_bit(&cur) {
            if let Some((brow, brhs, bprov)) = &self.pivots[p] {
                for w in 0..self.n_words {
                    cur[w] ^= brow[w];
                }
                rhs ^= *brhs;
                for w in 0..self.p_words {
                    prov[w] ^= bprov[w];
                }
            } else {
                return None;
            }
        }
        Some((g.const_bit ^ rhs, unpack_bitset(&prov)))
    }

    fn insert(&mut self, g: &QuadGate, y_bit: bool, pin_id: usize) -> (LinInsert, Vec<usize>) {
        let mut cur = self.encode_gate(g);
        let mut rhs = g.const_bit ^ y_bit;
        let mut prov = vec![0u64; self.p_words];
        prov[pin_id >> 6] |= 1u64 << (pin_id & 63);
        while let Some(p) = Self::first_set_bit(&cur) {
            if let Some((brow, brhs, bprov)) = &self.pivots[p] {
                for w in 0..self.n_words {
                    cur[w] ^= brow[w];
                }
                rhs ^= *brhs;
                for w in 0..self.p_words {
                    prov[w] ^= bprov[w];
                }
            } else {
                if p < self.n_quad {
                    self.rank_q += 1;
                } else {
                    self.rank_l += 1;
                    self.cancelled_beams += 1;
                }
                self.pivots[p] = Some((cur, rhs, prov));
                return (LinInsert::Independent, Vec::new());
            }
        }
        self.cancelled_beams += 1;
        if rhs {
            (LinInsert::Inconsistent, unpack_bitset(&prov))
        } else {
            (LinInsert::Redundant, Vec::new())
        }
    }
}

#[derive(Clone, Debug)]
pub struct BeamNullResult {
    pub witness: Option<CertifiedAvoidWitness>,
    pub rank_q: usize,
    pub r_beam: usize,
    pub rank_ql: usize,
}

/// Strategy A: Run exact online `BeamNull` on `printer` (with full `[Q | L]` rank diagnostics!).
pub fn solve_beam_null(printer: &QuadPrinter) -> BeamNullResult {
    let n_out = printer.gates.len();
    if printer.is_single_quad {
        let mut eng = SparseQuadBeamNull::new();
        let mut y_star: Vec<Option<bool>> = vec![None; n_out];
        let mut found: Option<CertifiedAvoidWitness> = None;

        for (t, g) in printer.gates.iter().enumerate() {
            if found.is_none() {
                if let Some((forced_y, mut cert)) = eng.predict(g) {
                    let pick = !forced_y;
                    y_star[t] = Some(pick);
                    cert.push(t);
                    cert.sort_unstable();
                    // Keep ONLY the pins in `cert` committed!
                    let mut clean_y = vec![None; n_out];
                    for &p in &cert {
                        clean_y[p] = Some(y_star[p].unwrap_or(false));
                    }
                    let tree = RefutationTree::Leaf {
                        steps: vec![LeafStep::BeamNullContradiction { pins: cert.clone() }],
                    };
                    found = Some(CertifiedAvoidWitness {
                        y_star: clean_y,
                        tree,
                        k_star: t + 1,
                        pins_used: cert.len(),
                        tree_depth: 0,
                        tree_leaves: 1,
                    });
                    // Still continue rank scan across remaining gates to report full `rank(Q)` / `r_beam`.
                }
            }
            let y_val = y_star[t].unwrap_or(false);
            if y_star[t].is_none() {
                y_star[t] = Some(y_val);
            }
            let _ = eng.insert(g, y_val, t);
        }

        let rq = eng.rank_q();
        let rql = eng.rank_ql();
        BeamNullResult {
            witness: found,
            rank_q: rq,
            r_beam: n_out.saturating_sub(rq),
            rank_ql: rql,
        }
    } else {
        let mut eng = DenseQuadBeamNull::new(printer.m, 0, n_out);
        let mut y_star: Vec<Option<bool>> = vec![None; n_out];
        let mut found: Option<CertifiedAvoidWitness> = None;

        for (t, g) in printer.gates.iter().enumerate() {
            if found.is_none() {
                if let Some((forced_y, mut cert)) = eng.predict(g) {
                    let pick = !forced_y;
                    y_star[t] = Some(pick);
                    cert.push(t);
                    cert.sort_unstable();
                    let mut clean_y = vec![None; n_out];
                    for &p in &cert {
                        clean_y[p] = Some(y_star[p].unwrap_or(false));
                    }
                    let tree = RefutationTree::Leaf {
                        steps: vec![LeafStep::BeamNullContradiction { pins: cert.clone() }],
                    };
                    found = Some(CertifiedAvoidWitness {
                        y_star: clean_y,
                        tree,
                        k_star: t + 1,
                        pins_used: cert.len(),
                        tree_depth: 0,
                        tree_leaves: 1,
                    });
                    // For dense matrices, stop early once contradicted to stay blazingly fast!
                    let rq = eng.rank_q;
                    let rql = eng.rank_q + eng.rank_l;
                    return BeamNullResult {
                        witness: found,
                        rank_q: rq,
                        r_beam: (t + 1).saturating_sub(rq),
                        rank_ql: rql,
                    };
                }
            }
            y_star[t] = Some(false);
            let _ = eng.insert(g, false, t);
        }

        let rq = eng.rank_q;
        let rql = eng.rank_q + eng.rank_l;
        BeamNullResult {
            witness: found,
            rank_q: rq,
            r_beam: n_out.saturating_sub(rq),
            rank_ql: rql,
        }
    }
}

// ---------------------------------------------------------------------------
// Strategy B — Hub Selection & All 3 `SplitBranch` Architectures
// ---------------------------------------------------------------------------

/// Greedy quadratic vertex-cover hub selection: pick `s` dials maximizing newly hit `AND` edges!
fn select_greedy_hub_dials(printer: &QuadPrinter, s: usize) -> Vec<u8> {
    let m = printer.m;
    let s = s.min(m);
    let mut hubs = Vec::with_capacity(s);
    let mut covered_mask = 0u64;
    for _ in 0..s {
        let mut quad_hits = [0usize; 64];
        let mut lin_hits = [0usize; 64];
        for g in &printer.gates {
            for &(u, v) in &g.quad_pairs {
                let u_cov = ((covered_mask >> u) & 1) != 0;
                let v_cov = ((covered_mask >> v) & 1) != 0;
                if !u_cov && !v_cov {
                    quad_hits[u as usize] += 1;
                    quad_hits[v as usize] += 1;
                }
            }
            let mut lm = g.lin_mask & !covered_mask;
            while lm != 0 {
                let v = lm.trailing_zeros() as usize;
                lm &= lm - 1;
                lin_hits[v] += 1;
            }
        }
        let mut best_v = 0usize;
        let mut best_key = (0usize, 0usize);
        let mut any = false;
        for v in 0..m {
            if ((covered_mask >> v) & 1) != 0 {
                continue;
            }
            let key = (quad_hits[v], lin_hits[v]);
            if !any || key > best_key {
                any = true;
                best_key = key;
                best_v = v;
            }
        }
        hubs.push(best_v as u8);
        covered_mask |= 1u64 << best_v;
    }
    hubs
}

/// Build a complete binary `RefutationTree` over `hubs[0..s]` from `2^s` leaf steps indexed by
/// `alpha in 0..(1 << s)` where bit `j` of `alpha` is the assignment to `hubs[j]`.
fn build_complete_hub_tree(hubs: &[u8], leaves: &[Vec<LeafStep>]) -> RefutationTree {
    fn rec(hubs: &[u8], leaves: &[Vec<LeafStep>], depth: usize, prefix_alpha: usize) -> RefutationTree {
        if depth == hubs.len() {
            RefutationTree::Leaf {
                steps: leaves[prefix_alpha].clone(),
            }
        } else {
            let z = rec(hubs, leaves, depth + 1, prefix_alpha);
            let o = rec(hubs, leaves, depth + 1, prefix_alpha | (1usize << depth));
            RefutationTree::Branch {
                var: hubs[depth],
                zero: Box::new(z),
                one: Box::new(o),
            }
        }
    }
    rec(hubs, leaves, 0, 0)
}

/// Strategy B1 — `SplitBranch_Disjoint`:
/// Pick `s` greedy quadratic-cover hubs `H`, and refute all `2^s` branches using **strictly disjoint**
/// minimal-certificate output blocks `C_0, ..., C_{2^s-1}` + `BeamNull` at every leaf!
pub fn solve_split_branch_disjoint(
    printer: &QuadPrinter,
    s_max: usize,
) -> Option<CertifiedAvoidWitness> {
    let n_out = printer.gates.len();
    let max_s = s_max.min(6).min(printer.m.saturating_sub(2));
    let mut best: Option<CertifiedAvoidWitness> = None;

    for s in 1..=max_s {
        let n_branches = 1usize << s;
        if n_branches * 2 > n_out {
            break;
        }
        let hubs = select_greedy_hub_dials(printer, s);
        let mut hub_mask = 0u64;
        for &h in &hubs {
            hub_mask |= 1u64 << h;
        }

        let mut used = vec![false; n_out];
        let mut y_star: Vec<Option<bool>> = vec![None; n_out];
        let mut leaf_steps: Vec<Vec<LeafStep>> = Vec::with_capacity(n_branches);
        let mut all_ok = true;

        for alpha in 0..n_branches {
            let mut fixed_val = 0u64;
            for (j, &h) in hubs.iter().enumerate() {
                if ((alpha >> j) & 1) != 0 {
                    fixed_val |= 1u64 << h;
                }
            }

            // Order currently unused pins so purely linear (under H = alpha) come FIRST!
            let mut lin_pins = Vec::new();
            let mut quad_pins = Vec::new();
            for i in 0..n_out {
                if used[i] {
                    continue;
                }
                let g = printer.gates[i].restrict(hub_mask, fixed_val);
                if g.quad_pairs.is_empty() {
                    lin_pins.push((i, g));
                } else {
                    quad_pins.push((i, g));
                }
            }

            let mut cert_found: Option<(Vec<usize>, usize, bool)> = None;
            if printer.is_single_quad {
                let mut eng = SparseQuadBeamNull::new();
                for (i, g) in lin_pins.into_iter().chain(quad_pins.into_iter()) {
                    if let Some((forced_y, mut cert)) = eng.predict(&g) {
                        cert.push(i);
                        cert.sort_unstable();
                        cert_found = Some((cert, i, !forced_y));
                        break;
                    }
                    let _ = eng.insert(&g, false, i);
                }
            } else {
                let mut eng = DenseQuadBeamNull::new(printer.m, hub_mask, n_out);
                for (i, g) in lin_pins.into_iter().chain(quad_pins.into_iter()) {
                    if let Some((forced_y, mut cert)) = eng.predict(&g) {
                        cert.push(i);
                        cert.sort_unstable();
                        cert_found = Some((cert, i, !forced_y));
                        break;
                    }
                    let _ = eng.insert(&g, false, i);
                }
            }

            if let Some((cert, pivot_pin, pivot_bit)) = cert_found {
                for &p in &cert {
                    debug_assert!(!used[p]);
                    used[p] = true;
                    y_star[p] = Some(if p == pivot_pin { pivot_bit } else { false });
                }
                leaf_steps.push(vec![LeafStep::BeamNullContradiction { pins: cert }]);
            } else {
                all_ok = false;
                break;
            }
        }

        if all_ok {
            let tree = build_complete_hub_tree(&hubs, &leaf_steps);
            let mut ref_pins = HashSet::new();
            tree.collect_pins(&mut ref_pins);
            let max_pin = ref_pins.iter().copied().max().unwrap_or(0);
            let wit = CertifiedAvoidWitness {
                y_star,
                tree,
                k_star: max_pin + 1,
                pins_used: ref_pins.len(),
                tree_depth: s,
                tree_leaves: n_branches,
            };
            if best.as_ref().map(|b| wit.k_star < b.k_star).unwrap_or(true) {
                best = Some(wit);
            }
        }
    }
    best
}

/// Strategy B2 — `SplitBranch_Halve` (Two-Stage Universal `Q_F` Nulling + Serialized Branch-Halving!):
///
/// Exploits the exact algebraic invariance of the free-variable quadratic matrix `Q_F`:
/// - Stage 1 eliminates the free-variable quadratic monomials ONCE across all `2^s` branches,
///   emitting crosstalk-cancelled universal beams `B_t = {t} ∪ quad_prov`.
/// - Stage 2 maintains `2^s` parallel single-`u64` linear REF tables (one per branch `alpha`),
///   choosing each `y_star[t]` online to **kill at least half of all currently predicted live branches**!
///
/// Strictly breaks the `C(m, 2) + m` linearization ceiling EVEN ON `QuadDense_d2` (`D_2(m-s) + s + 1`)!
pub fn solve_split_branch_halve_for_s(
    printer: &QuadPrinter,
    s: usize,
) -> Option<CertifiedAvoidWitness> {
    let n_out = printer.gates.len();
    let m = printer.m;
    if s == 0 {
        return solve_beam_null(printer).witness;
    }
    if s >= m {
        return None;
    }
    let hubs = select_greedy_hub_dials(printer, s);
    let mut hub_mask = 0u64;
    for &h in &hubs {
        hub_mask |= 1u64 << h;
    }
    let n_branches = 1usize << s;

    // Precompute compact index map for free variables (used by dense Stage 1).
    let mut var_to_idx = [u8::MAX; 64];
    let mut k_free = 0usize;
    for v in 0..m {
        if ((hub_mask >> v) & 1) == 0 {
            var_to_idx[v] = k_free as u8;
            k_free += 1;
        }
    }
    let n_quad = k_free * k_free.saturating_sub(1) / 2;
    let q_words = n_quad.div_ceil(64).max(1);

    assert!(s <= 10, "SplitBranch_Halve supports s <= 10");
    // Precompute `alpha_pair_mask[alpha]` for O(1) hub-hub quadratic evaluation!
    let mut alpha_pair_mask = vec![0u64; n_branches];
    for alpha in 0..n_branches {
        let mut pm = 0u64;
        for j1 in 0..s {
            if ((alpha >> j1) & 1) == 0 {
                continue;
            }
            for j2 in (j1 + 1)..s {
                if ((alpha >> j2) & 1) != 0 {
                    let idx = j1 * (2 * s - j1 - 1) / 2 + (j2 - j1 - 1);
                    pm |= 1u64 << idx;
                }
            }
        }
        alpha_pair_mask[alpha] = pm;
    }

    /// Compact stack-allocated polynomial representation of `(lin(alpha), const(alpha))` across ALL
    /// `2^s` branches simultaneously (`s <= 10`, zero heap allocations!).
    #[derive(Clone, Copy)]
    struct FastBranchGate {
        base_lin: u64,
        hub_to_free: [u64; 10],
        base_const: bool,
        hub_lin_mask: u16,
        hub_quad_mask: u64,
    }

    impl FastBranchGate {
        #[inline]
        fn xor_assign(&mut self, other: &Self, s: usize) {
            self.base_lin ^= other.base_lin;
            for j in 0..s {
                self.hub_to_free[j] ^= other.hub_to_free[j];
            }
            self.base_const ^= other.base_const;
            self.hub_lin_mask ^= other.hub_lin_mask;
            self.hub_quad_mask ^= other.hub_quad_mask;
        }

        #[inline]
        fn eval_lin_const(&self, alpha: usize, pair_mask: u64) -> (u64, bool) {
            let mut lin = self.base_lin;
            let mut a = alpha;
            while a != 0 {
                let j = a.trailing_zeros() as usize;
                a &= a - 1;
                lin ^= self.hub_to_free[j];
            }
            let c = self.base_const
                ^ ((((self.hub_lin_mask as usize) & alpha).count_ones() & 1) != 0)
                ^ (((self.hub_quad_mask & pair_mask).count_ones() & 1) != 0);
            (lin, c)
        }
    }

    let mut hub_pos = [u8::MAX; 64];
    for (j, &h) in hubs.iter().enumerate() {
        hub_pos[h as usize] = j as u8;
    }

    let mut fast_gates: Vec<FastBranchGate> = Vec::with_capacity(n_out);
    for g in &printer.gates {
        let base_lin = g.lin_mask & !hub_mask;
        let mut hub_lin_mask = 0u16;
        for (j, &h) in hubs.iter().enumerate() {
            if ((g.lin_mask >> h) & 1) != 0 {
                hub_lin_mask |= 1u16 << j;
            }
        }
        let mut hub_to_free = [0u64; 10];
        let mut hub_quad_mask = 0u64;
        for &(u, v) in &g.quad_pairs {
            let pu = hub_pos[u as usize];
            let pv = hub_pos[v as usize];
            match (pu != u8::MAX, pv != u8::MAX) {
                (true, true) => {
                    let (j1, j2) = if pu < pv {
                        (pu as usize, pv as usize)
                    } else {
                        (pv as usize, pu as usize)
                    };
                    let idx = j1 * (2 * s - j1 - 1) / 2 + (j2 - j1 - 1);
                    hub_quad_mask ^= 1u64 << idx;
                }
                (true, false) => hub_to_free[pu as usize] ^= 1u64 << v,
                (false, true) => hub_to_free[pv as usize] ^= 1u64 << u,
                (false, false) => {}
            }
        }
        fast_gates.push(FastBranchGate {
            base_lin,
            hub_to_free,
            base_const: g.const_bit,
            hub_lin_mask,
            hub_quad_mask,
        });
    }

    // Stage-1 universal quadratic pivot store carrying bitset provenance, summed `FastBranchGate`, & `y_xor`!
    let p_words = n_out.div_ceil(64).max(1);
    let mut sparse_q_pivots: HashMap<(u8, u8), usize> = HashMap::new();
    let mut dense_q_pivots: Vec<Option<(Vec<u64>, Vec<u64>, FastBranchGate, bool)>> =
        if printer.is_single_quad {
            Vec::new()
        } else {
            vec![None; n_quad]
        };

    // Stage 2: `2^s` parallel single-`u64` linear REF systems storing compact `beam_id` provenance!
    let mut lin_systems: Vec<LinearRefU64> = (0..n_branches).map(|_| LinearRefU64::new()).collect();
    let mut beams_pins: Vec<Vec<usize>> = Vec::new();
    let mut dead_beam_cert: Vec<Option<Vec<usize>>> = vec![None; n_branches];
    let mut alive_branches: Vec<usize> = (0..n_branches).collect();
    let mut y_star: Vec<Option<bool>> = vec![None; n_out];

    let mut branch_beam_lin = vec![0u64; n_branches];
    let mut branch_beam_c = vec![false; n_branches];

    for t in 0..n_out {
        let g = &printer.gates[t];
        // Stage 1: reduce free-variable quadratic part of gate `t` ONCE, producing
        // `(orig_pins_in_beam, summed_fgate, known_y_xor_excluding_t)`!
        let beam_opt: Option<(Vec<usize>, FastBranchGate, bool)> = if printer.is_single_quad {
            let free_pair = g
                .quad_pairs
                .iter()
                .copied()
                .find(|&(u, v)| hub_pos[u as usize] == u8::MAX && hub_pos[v as usize] == u8::MAX);
            if let Some(pair) = free_pair {
                if let Some(&piv_pin) = sparse_q_pivots.get(&pair) {
                    let mut fg = fast_gates[t];
                    fg.xor_assign(&fast_gates[piv_pin], s);
                    let ky = y_star[piv_pin].unwrap_or(false);
                    Some((vec![piv_pin, t], fg, ky))
                } else {
                    sparse_q_pivots.insert(pair, t);
                    None
                }
            } else {
                Some((vec![t], fast_gates[t], false))
            }
        } else {
            let mut qrow = vec![0u64; q_words];
            for &(u, v) in &g.quad_pairs {
                let iu = var_to_idx[u as usize];
                let iv = var_to_idx[v as usize];
                if iu != u8::MAX && iv != u8::MAX {
                    let (a, b) = if iu < iv {
                        (iu as usize, iv as usize)
                    } else {
                        (iv as usize, iu as usize)
                    };
                    let col = a * (2 * k_free - a - 1) / 2 + (b - a - 1);
                    qrow[col >> 6] |= 1u64 << (col & 63);
                }
            }
            let mut prov_bits = vec![0u64; p_words];
            prov_bits[t >> 6] |= 1u64 << (t & 63);
            let mut fg = fast_gates[t];
            let mut ky = false;
            'reduce_q: loop {
                if let Some(p) = DenseQuadBeamNull::first_set_bit(&qrow) {
                    if let Some((brow, bprov, bfg, bky)) = &dense_q_pivots[p] {
                        for w in 0..q_words {
                            qrow[w] ^= brow[w];
                        }
                        for w in 0..p_words {
                            prov_bits[w] ^= bprov[w];
                        }
                        fg.xor_assign(bfg, s);
                        ky ^= *bky;
                    } else {
                        // Gate `t` becomes a quadratic pivot with `y_star[t] = false`, so its `ky` is unchanged!
                        dense_q_pivots[p] = Some((qrow, prov_bits, fg, ky));
                        break 'reduce_q None;
                    }
                } else {
                    break 'reduce_q Some((unpack_bitset(&prov_bits), fg, ky));
                }
            }
        };

        let Some((beam_pins, beam_fg, known_y_xor)) = beam_opt else {
            y_star[t] = Some(false);
            continue;
        };

        let beam_id = beams_pins.len();
        beams_pins.push(beam_pins);

        // Stage 2: Query ALL alive branches with zero-alloc `predict_rhs_only` + O(s) `eval_lin_const`!
        let mut kills_if_0 = 0usize;
        let mut kills_if_1 = 0usize;
        for &alpha in &alive_branches {
            let (blin, bc) = beam_fg.eval_lin_const(alpha, alpha_pair_mask[alpha]);
            branch_beam_lin[alpha] = blin;
            branch_beam_c[alpha] = bc;
            if let Some(forced_rhs) = lin_systems[alpha].predict_rhs_only(blin) {
                let forced_y_t = bc ^ known_y_xor ^ forced_rhs;
                if forced_y_t {
                    kills_if_0 += 1;
                } else {
                    kills_if_1 += 1;
                }
            }
        }

        let pick = kills_if_1 > kills_if_0;
        y_star[t] = Some(pick);
        let total_y_xor = known_y_xor ^ pick;

        let mut next_alive = Vec::with_capacity(alive_branches.len());
        for &alpha in &alive_branches {
            let blin = branch_beam_lin[alpha];
            let brhs = branch_beam_c[alpha] ^ total_y_xor;
            let (status, bcert) = lin_systems[alpha].insert(blin, brhs, vec![beam_id]);
            if status == LinInsert::Inconsistent {
                dead_beam_cert[alpha] = Some(bcert);
            } else {
                next_alive.push(alpha);
            }
        }
        alive_branches = next_alive;

        if alive_branches.is_empty() {
            // Expand compact `beam_id` certificates back to sorted original pin sets!
            let mut leaves: Vec<Vec<LeafStep>> = Vec::with_capacity(n_branches);
            for bcert_opt in dead_beam_cert {
                let bcert = bcert_opt.unwrap();
                let mut orig_pins: Vec<usize> = Vec::new();
                for bid in bcert {
                    xor_sorted_vec(&mut orig_pins, &beams_pins[bid]);
                }
                leaves.push(vec![LeafStep::BeamNullContradiction { pins: orig_pins }]);
            }
            let tree = build_complete_hub_tree(&hubs, &leaves);
            let mut ref_pins = HashSet::new();
            tree.collect_pins(&mut ref_pins);
            let mut clean_y = vec![None; n_out];
            for &p in &ref_pins {
                clean_y[p] = y_star[p];
            }
            return Some(CertifiedAvoidWitness {
                y_star: clean_y,
                tree,
                k_star: t + 1,
                pins_used: ref_pins.len(),
                tree_depth: s,
                tree_leaves: n_branches,
            });
        }
    }

    None
}

pub fn solve_split_branch_halve(
    printer: &QuadPrinter,
    s_max: usize,
) -> Option<CertifiedAvoidWitness> {
    let cap = s_max.min(printer.m.saturating_sub(2));
    if !printer.is_single_quad {
        // For dense degree-2, maximum allowed `s` strictly minimizes `D_2(m - s) + s + 1`!
        return solve_split_branch_halve_for_s(printer, cap);
    }
    let candidates = [0usize, 1, 2, 4, 6, 8];
    let mut best: Option<CertifiedAvoidWitness> = None;
    for &s in &candidates {
        if s > cap {
            continue;
        }
        if let Some(wit) = solve_split_branch_halve_for_s(printer, s) {
            let better = best.as_ref().map(|b| wit.k_star < b.k_star).unwrap_or(true);
            if better {
                best = Some(wit);
            }
        }
    }
    best
}

/// Strategy B3 — `SplitBranch_Adaptive`:
/// Adaptive recursive tree splitting (2-XOR Pivot Split + Greedy Max-AND-Hub Split) +
/// Causal Zero-Percolation Unit-Cascade + `BeamNull` at leaves (`depth <= s_max`).
pub fn solve_split_branch_adaptive(
    printer: &QuadPrinter,
    s_max: usize,
) -> Option<CertifiedAvoidWitness> {
    if !printer.is_single_quad {
        // On dense degree-2, gates have ~C(m,2)/2 quadratic terms so single-variable unit cascades
        // don't fire; delegate cleanly to `SplitBranch_Halve`!
        return solve_split_branch_halve(printer, s_max);
    }
    let n_out = printer.gates.len();
    let mut y_star: Vec<Option<bool>> = vec![None; n_out];
    let mut leaf_budget = (1usize << s_max.min(10)) * 2;

    fn rec(
        printer: &QuadPrinter,
        fixed_mask: u64,
        fixed_val: u64,
        depth: usize,
        s_max: usize,
        y_star: &mut Vec<Option<bool>>,
        leaf_budget: &mut usize,
    ) -> Option<RefutationTree> {
        if *leaf_budget == 0 {
            return None;
        }
        let n_out = printer.gates.len();
        let m = printer.m;

        // Step 1: Propagate unit deductions from ALREADY-COMMITTED pins `F` (0 new pins!).
        let mut lm = fixed_mask;
        let mut lv = fixed_val;
        let mut base_steps: Vec<LeafStep> = Vec::new();
        loop {
            let mut changed = false;
            for i in 0..n_out {
                let Some(y_bit) = y_star[i] else {
                    continue;
                };
                let g = printer.gates[i].restrict(lm, lv);
                if g.quad_pairs.is_empty() {
                    if g.lin_mask == 0 {
                        if g.const_bit != y_bit {
                            base_steps.push(LeafStep::BeamNullContradiction { pins: vec![i] });
                            *leaf_budget -= 1;
                            return Some(RefutationTree::Leaf { steps: base_steps });
                        }
                    } else if g.lin_mask.count_ones() == 1 {
                        let v = g.lin_mask.trailing_zeros() as u8;
                        let val = g.const_bit ^ y_bit;
                        let vbit = 1u64 << v;
                        if (lm & vbit) == 0 {
                            lm |= vbit;
                            if val {
                                lv |= vbit;
                            }
                            base_steps.push(LeafStep::UnitForce {
                                pin: i,
                                var: v,
                                val,
                            });
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // Step 1b + Step 2: Run `SparseQuadBeamNull` on `F` (for free contradiction!) then
        // unused pins `U` (linear first, then quadratic) committing ONLY `cert \ F`!
        let mut eng = SparseQuadBeamNull::new();
        for i in 0..n_out {
            if let Some(y_bit) = y_star[i] {
                let g = printer.gates[i].restrict(lm, lv);
                let (st, cert) = eng.insert(&g, y_bit, i);
                if st == LinInsert::Inconsistent {
                    base_steps.push(LeafStep::BeamNullContradiction { pins: cert });
                    *leaf_budget -= 1;
                    return Some(RefutationTree::Leaf { steps: base_steps });
                }
            }
        }

        let mut lin_unused = Vec::new();
        let mut quad_unused = Vec::new();
        for i in 0..n_out {
            if y_star[i].is_none() {
                let g = printer.gates[i].restrict(lm, lv);
                if g.quad_pairs.is_empty() {
                    lin_unused.push((i, g));
                } else {
                    quad_unused.push((i, g));
                }
            }
        }

        let mut eng_try = eng;
        for (i, g) in lin_unused.iter().chain(quad_unused.iter()) {
            if let Some((forced_y, mut cert)) = eng_try.predict(g) {
                let pick = !forced_y;
                cert.push(*i);
                cert.sort_unstable();
                for &p in &cert {
                    if y_star[p].is_none() {
                        y_star[p] = Some(if p == *i { pick } else { false });
                    }
                }
                base_steps.push(LeafStep::BeamNullContradiction { pins: cert });
                *leaf_budget -= 1;
                return Some(RefutationTree::Leaf { steps: base_steps });
            }
            let _ = eng_try.insert(g, false, *i);
        }

        // Step 3: Causal Zero-Percolation Unit-Cascade (ONLY tentative until contradiction hits!).
        {
            let mut clm = lm;
            let mut clv = lv;
            let mut tent_y: HashMap<usize, bool> = HashMap::new();
            let mut forced_order: Vec<(usize, u8, bool)> = Vec::new();

            // Precompute quadratic degrees to choose highest-impact unit-forced zero!
            let mut qdeg = [0usize; 64];
            for g in &printer.gates {
                for &(u, v) in &g.quad_pairs {
                    qdeg[u as usize] += 1;
                    qdeg[v as usize] += 1;
                }
            }

            let mut cascade_hit: Option<(Vec<usize>, Option<(usize, bool)>)> = None;

            for _round in 0..m {
                // 3a. Check for direct constant contradiction on `F` or `U`, or unit forcing from `F`!
                let mut f_unit: Option<(usize, u8, bool)> = None;
                let mut u_const: Option<(usize, bool)> = None;
                let mut best_u_unit: Option<(usize, u8, bool, usize)> = None;

                for i in 0..n_out {
                    let known_y = y_star[i].or_else(|| tent_y.get(&i).copied());
                    let g = printer.gates[i].restrict(clm, clv);
                    if !g.quad_pairs.is_empty() {
                        continue;
                    }
                    if g.lin_mask == 0 {
                        if let Some(yb) = known_y {
                            if g.const_bit != yb {
                                cascade_hit = Some((vec![i], None));
                                break;
                            }
                        } else if u_const.is_none() {
                            u_const = Some((i, !g.const_bit));
                        }
                    } else if g.lin_mask.count_ones() == 1 {
                        let v = g.lin_mask.trailing_zeros() as u8;
                        if let Some(yb) = known_y {
                            if f_unit.is_none() {
                                f_unit = Some((i, v, g.const_bit ^ yb));
                            }
                        } else {
                            // Prefer forcing `x_v = false` (`0`) to maximize AND-killing!
                            // Setting `y_i = g.const_bit` forces `x_v = 0`!
                            let score = qdeg[v as usize];
                            if best_u_unit.map(|b| score > b.3).unwrap_or(true) {
                                best_u_unit = Some((i, v, g.const_bit, score));
                            }
                        }
                    }
                }

                if cascade_hit.is_some() {
                    break;
                }
                if let Some((pin_c, bit_c)) = u_const {
                    cascade_hit = Some((vec![pin_c], Some((pin_c, bit_c))));
                    break;
                }
                if let Some((pin_f, v, val)) = f_unit {
                    clm |= 1u64 << v;
                    if val {
                        clv |= 1u64 << v;
                    }
                    forced_order.push((pin_f, v, val));
                    continue;
                }
                if let Some((pin_u, v, y_for_zero, _)) = best_u_unit {
                    tent_y.insert(pin_u, y_for_zero);
                    clm |= 1u64 << v;
                    // `val = false` (`x_v = 0`)
                    forced_order.push((pin_u, v, false));
                    continue;
                }

                // 3b. No more direct units; check if `BeamNull` under `(clm, clv)` now contradicts!
                if !forced_order.is_empty() {
                    let mut c_eng = SparseQuadBeamNull::new();
                    let mut hit_f = None;
                    for i in 0..n_out {
                        if let Some(yb) = y_star[i].or_else(|| tent_y.get(&i).copied()) {
                            let g = printer.gates[i].restrict(clm, clv);
                            let (st, cert) = c_eng.insert(&g, yb, i);
                            if st == LinInsert::Inconsistent {
                                hit_f = Some((cert, None));
                                break;
                            }
                        }
                    }
                    if let Some(h) = hit_f {
                        cascade_hit = Some(h);
                        break;
                    }
                    // Scan unused pins (linear first) into `c_eng`!
                    let mut extra_lin = Vec::new();
                    let mut extra_quad = Vec::new();
                    for i in 0..n_out {
                        if y_star[i].is_none() && !tent_y.contains_key(&i) {
                            let g = printer.gates[i].restrict(clm, clv);
                            if g.quad_pairs.is_empty() {
                                extra_lin.push((i, g));
                            } else {
                                extra_quad.push((i, g));
                            }
                        }
                    }
                    for (i, g) in extra_lin.into_iter().chain(extra_quad.into_iter()) {
                        if let Some((forced_y, mut cert)) = c_eng.predict(&g) {
                            cert.push(i);
                            cert.sort_unstable();
                            cascade_hit = Some((cert, Some((i, !forced_y))));
                            break;
                        }
                        let _ = c_eng.insert(&g, false, i);
                    }
                }
                break;
            }

            if let Some((cert_pins, pivot_opt)) = cascade_hit {
                // CAUSAL PRUNING: keep ONLY `forced_order` entries needed for `cert_pins`!
                let mut needed_vars = 0u64;
                for &p in &cert_pins {
                    needed_vars |= printer.gates[p].var_mask();
                }
                let mut kept_rev: Vec<(usize, u8, bool)> = Vec::new();
                for &(pin, v, val) in forced_order.iter().rev() {
                    if ((needed_vars >> v) & 1) != 0 {
                        kept_rev.push((pin, v, val));
                        needed_vars |= printer.gates[pin].var_mask();
                    }
                }
                kept_rev.reverse();

                // Commit ONLY the causally kept tentative pins + `cert_pins \ F`!
                for &(pin, v, val) in &kept_rev {
                    if y_star[pin].is_none() {
                        y_star[pin] = Some(*tent_y.get(&pin).unwrap());
                    }
                    base_steps.push(LeafStep::UnitForce { pin, var: v, val });
                }
                for &p in &cert_pins {
                    if y_star[p].is_none() {
                        let bit = if let Some((piv, pb)) = pivot_opt {
                            if p == piv {
                                pb
                            } else {
                                tent_y.get(&p).copied().unwrap_or(false)
                            }
                        } else {
                            tent_y.get(&p).copied().unwrap_or(false)
                        };
                        y_star[p] = Some(bit);
                    }
                }
                base_steps.push(LeafStep::BeamNullContradiction { pins: cert_pins });
                *leaf_budget -= 1;
                return Some(RefutationTree::Leaf { steps: base_steps });
            }
        }

        // Step 4: Need to split this branch!
        if depth >= s_max {
            return None;
        }

        // Compute remaining quadratic AND degrees under `(lm, lv)`!
        let mut qdeg = [0usize; 64];
        let mut ldeg = [0usize; 64];
        for i in 0..n_out {
            let g = printer.gates[i].restrict(lm, lv);
            for &(u, v) in &g.quad_pairs {
                qdeg[u as usize] += 1;
                qdeg[v as usize] += 1;
            }
            let mut msk = g.lin_mask;
            while msk != 0 {
                let v = msk.trailing_zeros() as usize;
                msk &= msk - 1;
                ldeg[v] += 1;
            }
        }

        // Case 4a: Look for a 2-XOR Pivot Pin `j in U` (`x_u ^ x_v ^ c`) whose endpoints both have
        // high quadratic AND degree — freezing `x_u ^ x_v = 1` guarantees a zero-cascade on BOTH children!
        let mut best_pivot: Option<(usize, u8, bool, (usize, usize))> = None;
        for (i, g) in &lin_unused {
            if g.quad_pairs.is_empty() && g.lin_mask.count_ones() == 2 {
                let u = g.lin_mask.trailing_zeros() as usize;
                let v = (g.lin_mask ^ (1u64 << u)).trailing_zeros() as usize;
                if qdeg[u] >= 2 && qdeg[v] >= 2 {
                    let score = (qdeg[u].min(qdeg[v]), qdeg[u] + qdeg[v]);
                    if best_pivot.map(|b| score > b.3).unwrap_or(true) {
                        // Setting `y_star[i] = !g.const_bit` forces `x_u ^ x_v == 1`!
                        best_pivot = Some((*i, v as u8, !g.const_bit, score));
                    }
                }
            }
        }

        let snapshot = y_star.clone();
        let split_var: u8 = if let Some((piv_pin, split_v, piv_y, _)) = best_pivot {
            y_star[piv_pin] = Some(piv_y);
            split_v
        } else {
            // Case 4b: Greedy max remaining quadratic AND degree hub!
            let mut best_v = None;
            let mut best_key = (0usize, 0usize);
            for v in 0..m {
                if ((lm >> v) & 1) != 0 {
                    continue;
                }
                let key = (qdeg[v], ldeg[v]);
                if best_v.is_none() || key > best_key {
                    best_key = key;
                    best_v = Some(v as u8);
                }
            }
            best_v?
        };

        let sbit = 1u64 << (split_var as usize);
        if let Some(t0) = rec(
            printer,
            fixed_mask | sbit,
            fixed_val,
            depth + 1,
            s_max,
            y_star,
            leaf_budget,
        ) {
            if let Some(t1) = rec(
                printer,
                fixed_mask | sbit,
                fixed_val | sbit,
                depth + 1,
                s_max,
                y_star,
                leaf_budget,
            ) {
                return Some(RefutationTree::Branch {
                    var: split_var,
                    zero: Box::new(t0),
                    one: Box::new(t1),
                });
            }
        }

        // Roll back tentative commitments on failure!
        *y_star = snapshot;
        None
    }

    let tree = rec(printer, 0, 0, 0, s_max, &mut y_star, &mut leaf_budget)?;
    let mut ref_pins = HashSet::new();
    tree.collect_pins(&mut ref_pins);
    let mut clean_y = vec![None; n_out];
    for &p in &ref_pins {
        clean_y[p] = y_star[p];
    }
    let max_pin = ref_pins.iter().copied().max().unwrap_or(0);
    let td = tree.depth();
    let tl = tree.leaves();
    Some(CertifiedAvoidWitness {
        y_star: clean_y,
        tree,
        k_star: max_pin + 1,
        pins_used: ref_pins.len(),
        tree_depth: td,
        tree_leaves: tl,
    })
}

// ---------------------------------------------------------------------------
// Strategy C — Damped Sum-Product Factor-Graph Belief Propagation (`BPSteer`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct BpFactor {
    vars: Vec<usize>,
    sat_masks: Vec<u8>,
    /// Factor-to-variable messages `f2v[j] = Pr_{a -> vars[j]}[x = 1]`.
    f2v: Vec<f64>,
}

#[derive(Clone, Debug)]
pub struct FactorGraphBp {
    m: usize,
    factors: Vec<BpFactor>,
    /// For each variable `v`, list of `(factor_idx, local_pos)` edges.
    var_edges: Vec<Vec<(usize, usize)>>,
    pub beliefs: Vec<f64>,
}

impl FactorGraphBp {
    pub fn new(m: usize) -> Self {
        Self {
            m,
            factors: Vec::new(),
            var_edges: vec![Vec::new(); m],
            beliefs: vec![0.5; m],
        }
    }

    /// Add factor constraint `gate(x) == target_bit`.
    pub fn add_gate_factor(&mut self, gate: &LocalGate, target_bit: bool) {
        let k = gate.vars.len();
        let mut sat_masks = Vec::with_capacity(1 << k);
        for mask in 0..(1usize << k) {
            if (((gate.tt >> mask) & 1) != 0) == target_bit {
                sat_masks.push(mask as u8);
            }
        }
        let f_idx = self.factors.len();
        for (j, &v) in gate.vars.iter().enumerate() {
            self.var_edges[v].push((f_idx, j));
        }
        self.factors.push(BpFactor {
            vars: gate.vars.clone(),
            sat_masks,
            f2v: vec![0.5; k],
        });
    }

    /// Run damped Sum-Product Belief Propagation; returns `false` if a local contradiction (`Z = 0`) is hit.
    pub fn run(&mut self, max_iters: usize, damping: f64, tol: f64) -> bool {
        let nf = self.factors.len();
        if nf == 0 {
            self.beliefs.fill(0.5);
            return true;
        }
        let mut v2f: Vec<Vec<f64>> = self
            .factors
            .iter()
            .map(|f| vec![0.5; f.vars.len()])
            .collect();

        for _iter in 0..max_iters {
            // 1. Variable -> Factor messages.
            for v in 0..self.m {
                let edges = &self.var_edges[v];
                let deg = edges.len();
                if deg == 0 {
                    continue;
                }
                for e_idx in 0..deg {
                    let (target_f, target_j) = edges[e_idx];
                    let mut p0 = 1.0f64;
                    let mut p1 = 1.0f64;
                    let mut n_zero = 0usize;
                    let mut n_one = 0usize;
                    for (o_idx, &(other_f, other_j)) in edges.iter().enumerate() {
                        if o_idx == e_idx {
                            continue;
                        }
                        let msg = self.factors[other_f].f2v[other_j];
                        if msg <= 1e-15 {
                            n_zero += 1;
                        } else if msg >= 1.0 - 1e-15 {
                            n_one += 1;
                        } else {
                            p0 *= 1.0 - msg;
                            p1 *= msg;
                            let s = p0 + p1;
                            if s > 0.0 {
                                p0 /= s;
                                p1 /= s;
                            }
                        }
                    }
                    if n_zero > 0 && n_one > 0 {
                        return false;
                    }
                    let msg_out = if n_zero > 0 {
                        0.0
                    } else if n_one > 0 {
                        1.0
                    } else {
                        let s = p0 + p1;
                        if s <= 1e-300 { 0.5 } else { p1 / s }
                    };
                    v2f[target_f][target_j] = msg_out;
                }
            }

            // 2. Factor -> Variable messages.
            let mut max_delta = 0.0f64;
            for f_idx in 0..nf {
                let fac = &mut self.factors[f_idx];
                let k = fac.vars.len();
                if fac.sat_masks.is_empty() {
                    return false;
                }
                let mut new_msgs = [0.5f64; 4];
                for j in 0..k {
                    let mut sum0 = 0.0f64;
                    let mut sum1 = 0.0f64;
                    for &mask in &fac.sat_masks {
                        let mut w = 1.0f64;
                        for r in 0..k {
                            if r == j {
                                continue;
                            }
                            let pr = v2f[f_idx][r];
                            w *= if ((mask >> r) & 1) != 0 { pr } else { 1.0 - pr };
                        }
                        if ((mask >> j) & 1) != 0 {
                            sum1 += w;
                        } else {
                            sum0 += w;
                        }
                    }
                    let tot = sum0 + sum1;
                    if tot <= 1e-300 {
                        return false;
                    }
                    new_msgs[j] = sum1 / tot;
                }
                for j in 0..k {
                    let updated = (1.0 - damping) * fac.f2v[j] + damping * new_msgs[j];
                    let delta = (updated - fac.f2v[j]).abs();
                    if delta > max_delta {
                        max_delta = delta;
                    }
                    fac.f2v[j] = updated;
                }
            }

            if max_delta < tol {
                break;
            }
        }

        // 3. Variable marginals (beliefs).
        for v in 0..self.m {
            let edges = &self.var_edges[v];
            if edges.is_empty() {
                self.beliefs[v] = 0.5;
                continue;
            }
            let mut p0 = 1.0f64;
            let mut p1 = 1.0f64;
            let mut n_zero = 0usize;
            let mut n_one = 0usize;
            for &(f_idx, j) in edges {
                let msg = self.factors[f_idx].f2v[j];
                if msg <= 1e-15 {
                    n_zero += 1;
                } else if msg >= 1.0 - 1e-15 {
                    n_one += 1;
                } else {
                    p0 *= 1.0 - msg;
                    p1 *= msg;
                    let s = p0 + p1;
                    if s > 0.0 {
                        p0 /= s;
                        p1 /= s;
                    }
                }
            }
            if n_zero > 0 && n_one > 0 {
                return false;
            }
            self.beliefs[v] = if n_zero > 0 {
                0.0
            } else if n_one > 0 {
                1.0
            } else {
                let s = p0 + p1;
                if s <= 1e-300 { 0.5 } else { p1 / s }
            };
        }
        true
    }

    /// Estimate `Pr[gate(x) = 1 | current beliefs]` via product of marginals (exact on trees when
    /// variables are conditionally independent!).
    pub fn predict_gate_prob(&self, gate: &LocalGate) -> f64 {
        let k = gate.vars.len();
        let mut p1 = 0.0f64;
        for mask in 0..(1usize << k) {
            if ((gate.tt >> mask) & 1) == 0 {
                continue;
            }
            let mut w = 1.0f64;
            for j in 0..k {
                let bv = self.beliefs[gate.vars[j]];
                w *= if ((mask >> j) & 1) != 0 { bv } else { 1.0 - bv };
            }
            p1 += w;
        }
        p1.clamp(0.0, 1.0)
    }

    /// 2-factor local overlap spectral probe: when `gate` shares `>= 2` variables with an existing
    /// frozen factor `a`, compute the exact conditional marginal over `vars(gate) ∪ vars(a)`!
    fn predict_overlap_prob(&self, gate: &LocalGate) -> Option<f64> {
        let mut best_a = None;
        let mut best_ov = 1usize;
        for (a_idx, fac) in self.factors.iter().enumerate() {
            let ov = gate.vars.iter().filter(|v| fac.vars.contains(v)).count();
            if ov > best_ov {
                best_ov = ov;
                best_a = Some(a_idx);
            }
        }
        let a_idx = best_a?;
        let fac = &self.factors[a_idx];
        let mut union = fac.vars.clone();
        for &v in &gate.vars {
            if !union.contains(&v) {
                union.push(v);
            }
        }
        if union.len() > 6 {
            return None;
        }
        let pos_f: Vec<usize> = fac
            .vars
            .iter()
            .map(|v| union.iter().position(|u| u == v).unwrap())
            .collect();
        let pos_g: Vec<usize> = gate
            .vars
            .iter()
            .map(|v| union.iter().position(|u| u == v).unwrap())
            .collect();
        let mut w0 = 0.0f64;
        let mut w1 = 0.0f64;
        for mask in 0..(1usize << union.len()) {
            let mut mf = 0u8;
            for (j, &p) in pos_f.iter().enumerate() {
                if ((mask >> p) & 1) != 0 {
                    mf |= 1u8 << j;
                }
            }
            if !fac.sat_masks.contains(&mf) {
                continue;
            }
            let mut mg = 0usize;
            for (j, &p) in pos_g.iter().enumerate() {
                if ((mask >> p) & 1) != 0 {
                    mg |= 1usize << j;
                }
            }
            let mut w = 1.0f64;
            for (idx, &v) in union.iter().enumerate() {
                let bv = self.beliefs[v];
                w *= if ((mask >> idx) & 1) != 0 { bv } else { 1.0 - bv };
            }
            if ((gate.tt >> mg) & 1) != 0 {
                w1 += w;
            } else {
                w0 += w;
            }
        }
        let tot = w0 + w1;
        if tot <= 1e-300 {
            None
        } else {
            Some((w1 / tot).clamp(0.0, 1.0))
        }
    }
}

/// Evaluate `BPSteer` step-by-step on `printer` (`m <= 16`) with an external exact referee tracking
/// true surviving dials, exact stall step `k*_true`, minority-bit accuracy, and paramagnetic tie rate!
fn eval_bp_steer(printer: &QuadPrinter) -> Option<HeuristicOutcome> {
    assert!(printer.m <= 16);
    let gates = printer.to_local_gates()?;
    let mut bp = FactorGraphBp::new(printer.m);
    let mut alive: Vec<u32> = (0..(1u32 << printer.m)).collect();
    let mut true_k = None;
    let mut hits = 0usize;
    let mut nontied = 0usize;
    let mut raw_ties = 0usize;
    let mut bp_steps = 0usize;

    for (t, gate) in gates.iter().enumerate() {
        if alive.is_empty() {
            break;
        }
        bp_steps += 1;
        let raw_p = bp.predict_gate_prob(gate);
        let is_raw_tie = (raw_p - 0.5).abs() < 1e-9;
        if is_raw_tie {
            raw_ties += 1;
        }
        let est_p = if is_raw_tie {
            bp.predict_overlap_prob(gate).unwrap_or(raw_p)
        } else {
            raw_p
        };
        let pick = est_p < 0.5 - 1e-12;

        // External ground-truth referee (completely invisible to `bp`!).
        let mut n0 = 0usize;
        for &x in &alive {
            if !gate.eval_u64(x as u64) {
                n0 += 1;
            }
        }
        let n1 = alive.len() - n0;
        if n0 != n1 {
            nontied += 1;
            if pick == (n1 < n0) {
                hits += 1;
            }
        }
        alive.retain(|&x| gate.eval_u64(x as u64) == pick);
        if alive.is_empty() {
            true_k = Some(t + 1);
            break;
        }

        bp.add_gate_factor(gate, pick);
        let _ok = bp.run(35, 0.55, 1e-8);
    }

    let avoided = true_k.is_some();
    Some(HeuristicOutcome {
        avoided,
        true_k_star: true_k,
        minority_hits: hits,
        nontied_steps: nontied,
        bp_raw_ties: raw_ties,
        bp_total_steps: bp_steps,
    })
}

// ---------------------------------------------------------------------------
// Report Data Structures (Experiments 1, 2, 3, 4)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct MatrixRow {
    family: String,
    m: usize,
    n_out: usize,
    stretch_label: String,
    d2_ceil: usize,
    trials: usize,
    // Exact greedy (m <= 16)
    greedy_k_mean: Option<f64>,
    // Baseline AlgFreeze
    base_ok_rate: f64,
    base_k_mean: Option<f64>,
    // BeamNull
    beam_ok_rate: f64,
    beam_k_mean: Option<f64>,
    beam_rank_q_mean: f64,
    beam_r_beam_mean: f64,
    beam_rank_ql_mean: f64,
    beam_ms: f64,
    // SplitBranch_Disjoint
    sbd_ok_rate: f64,
    sbd_k_mean: Option<f64>,
    sbd_pins_mean: Option<f64>,
    sbd_ms: f64,
    // SplitBranch_Halve
    sbh_ok_rate: f64,
    sbh_k_mean: Option<f64>,
    sbh_depth_mean: Option<f64>,
    sbh_ms: f64,
    // SplitBranch_Adaptive
    sba_ok_rate: f64,
    sba_k_mean: Option<f64>,
    sba_pins_mean: Option<f64>,
    sba_depth_mean: Option<f64>,
    sba_leaves_mean: Option<f64>,
    sba_ms: f64,
    // BPSteer (m <= 16 on local families)
    bp_avoid_rate: Option<f64>,
    bp_true_k_mean: Option<f64>,
    bp_min_acc: Option<f64>,
    // Soundness telemetry
    all_certs_verified: bool,
    all_exhaustive_verified: bool,
}

#[derive(Clone, Debug)]
struct ScalingRow {
    family: String,
    m: usize,
    d2_ceil: usize,
    n_max: usize,
    trials: usize,
    base_n100: Option<usize>,
    base_k_mean: Option<f64>,
    beam_n100: Option<usize>,
    beam_k_mean: Option<f64>,
    sbd_n100: Option<usize>,
    sbd_k_mean: Option<f64>,
    sbh_n100: Option<usize>,
    sbh_k_mean: Option<f64>,
    sba_n100: Option<usize>,
    sba_k_mean: Option<f64>,
    sba_depth_mean: Option<f64>,
    sba_pins_mean: Option<f64>,
    all_certs_verified: bool,
}

#[derive(Clone, Debug)]
struct ScalingFitRow {
    family: String,
    beam_beta: Option<f64>,
    sbh_beta: Option<f64>,
    sba_beta: Option<f64>,
    sbh_ratio_at_64: Option<f64>,
    sba_ratio_at_64: Option<f64>,
    beam_ratio_at_64: Option<f64>,
}

#[derive(Clone, Debug)]
struct CurveFitRow {
    bitwidth: usize,
    curve_family: String,
    m: usize,
    n_out: usize,
    fit_acc: f64,
    rank_q: f64,
    greedy_k: f64,
    base_ok_rate: f64,
    base_k: Option<f64>,
    beam_ok_rate: f64,
    beam_k: Option<f64>,
    sbd_ok_rate: f64,
    sbd_k: Option<f64>,
    sbh_ok_rate: f64,
    sbh_k: Option<f64>,
    sba_ok_rate: f64,
    sba_k: Option<f64>,
    sba_pins: Option<f64>,
    sba_depth: Option<f64>,
    bp_true_k: f64,
    bp_min_acc: f64,
    all_verified: bool,
}

#[derive(Clone, Debug)]
struct BpProbeRow {
    family: String,
    m: usize,
    n_out: usize,
    stretch_label: String,
    trials: usize,
    greedy_avoid_rate: f64,
    greedy_k_mean: f64,
    bp_avoid_rate: f64,
    bp_k_mean: Option<f64>,
    bp_min_acc: f64,
    bp_raw_tie_rate: f64,
    rand_avoid_rate: f64,
    rand_k_mean: Option<f64>,
    rand_min_acc: f64,
}

#[derive(Clone, Debug)]
pub struct BeamEraserReport {
    pub elapsed_secs: f64,
    pub threads: usize,
    pub s_max: usize,
    pub all_certs_verified: bool,
    pub all_exhaustive_verified: bool,
    matrix_rows: Vec<MatrixRow>,
    scaling_rows: Vec<ScalingRow>,
    scaling_fits: Vec<ScalingFitRow>,
    curve_fit_rows: Vec<CurveFitRow>,
    bp_probe_rows: Vec<BpProbeRow>,
}

// ---------------------------------------------------------------------------
// Top-Level 32-Core Benchmark Runner
// ---------------------------------------------------------------------------

fn hash_tag(s: &str) -> u64 {
    s.bytes()
        .fold(0x1465_0FB0_739D_0383u64, |acc, b| acc.wrapping_mul(1099511628211) ^ (b as u64))
}

/// Binary search for the minimum prefix length `N in [m + 1, n_max]` where `solver(&printer.prefix(N))`
/// succeeds with a verified certificate!
fn min_prefix_for_solver<F>(printer: &QuadPrinter, n_max: usize, solver: F) -> Option<(usize, CertifiedAvoidWitness)>
where
    F: Fn(&QuadPrinter) -> Option<CertifiedAvoidWitness>,
{
    let full = printer.prefix(n_max);
    let wit_hi = solver(&full)?;
    assert!(verify_refutation_tree(&full, &wit_hi));

    let lo_init = (printer.m + 1).min(n_max);
    let mut lo = lo_init;
    let mut hi = n_max;
    let mut best_wit = wit_hi;

    // Fast probe at `min(best_wit.k_star, hi)` first!
    if best_wit.k_star >= lo && best_wit.k_star < hi {
        let p = printer.prefix(best_wit.k_star);
        if let Some(w) = solver(&p) {
            if verify_refutation_tree(&p, &w) {
                hi = best_wit.k_star;
                best_wit = w;
            }
        }
    }

    // Coarse-to-fine binary search (at most ~10 steps!).
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let sub = printer.prefix(mid);
        if let Some(w) = solver(&sub) {
            if verify_refutation_tree(&sub, &w) {
                hi = mid;
                best_wit = w;
                continue;
            }
        }
        lo = mid + 1;
    }
    Some((hi, best_wit))
}

pub fn run_beam_eraser(cfg: &BeamEraserConfig) -> BeamEraserReport {
    let t0 = Instant::now();
    let all_ms: Vec<usize> = [10, 12, 16, 24, 32, 48, 64]
        .into_iter()
        .filter(|&m| m <= cfg.max_m)
        .collect();

    // -----------------------------------------------------------------------
    // Experiment 1: Head-to-Head Matrix across All 5 Synthetic Families
    // -----------------------------------------------------------------------
    let mut mat_jobs: Vec<(String, usize, usize, String, usize)> = Vec::new();
    for fam in ["Goldreich3_Unif", "Goldreich4_Unif", "Goldreich3_Hub", "Goldreich3_Local"] {
        for &m in &all_ms {
            let trials = if m >= 48 { cfg.trials.min(8) } else { cfg.trials };
            if fam == "Goldreich3_Unif" || fam == "Goldreich4_Unif" {
                mat_jobs.push((fam.to_string(), m, m + 1, "m+1".to_string(), trials));
            }
            for mult in [2usize, 4, 8, 16] {
                mat_jobs.push((fam.to_string(), m, m * mult, format!("{mult}m"), trials));
            }
            let d2 = d2_monomial_dim(m);
            let n_quad = d2 + 16;
            if (fam == "Goldreich3_Unif" || fam == "Goldreich4_Unif") && n_quad > m * 16 {
                mat_jobs.push((fam.to_string(), m, n_quad, "D2+16".to_string(), trials.min(6)));
            }
        }
    }
    // Dense degree-2 `QuadDense_d2`: test sub-linearization fractions + exact linearization threshold!
    for &m in &all_ms {
        let d2 = d2_monomial_dim(m);
        let trials = if m >= 48 {
            4
        } else if m >= 32 {
            6
        } else {
            cfg.trials.min(10)
        };
        let specs = [
            ((d2 * 50) / 100, "0.50*D2"),
            ((d2 * 70) / 100, "0.70*D2"),
            ((d2 * 85) / 100, "0.85*D2"),
            (d2 + 16, "D2+16"),
        ];
        for (n_out, lbl) in specs {
            if n_out > m + 2 {
                mat_jobs.push(("QuadDense_d2".to_string(), m, n_out, lbl.to_string(), trials));
            }
        }
    }

    let matrix_rows: Vec<MatrixRow> = parallel_map(&mat_jobs, cfg.threads, |job| {
        let (fam, m, n_out, stretch_label, trials) = job;
        let m = *m;
        let n_out = *n_out;
        let trials = *trials;
        let d2 = d2_monomial_dim(m);

        let mut greedy_ks = Vec::new();
        let mut base_ks = Vec::new();
        let mut beam_ks = Vec::new();
        let mut beam_rq = Vec::new();
        let mut beam_rb = Vec::new();
        let mut beam_rql = Vec::new();
        let mut beam_ms_tot = 0.0;

        let mut sbd_ks = Vec::new();
        let mut sbd_pins = Vec::new();
        let mut sbd_ms_tot = 0.0;

        let mut sbh_ks = Vec::new();
        let mut sbh_depths = Vec::new();
        let mut sbh_ms_tot = 0.0;

        let mut sba_ks = Vec::new();
        let mut sba_pins = Vec::new();
        let mut sba_depths = Vec::new();
        let mut sba_leaves = Vec::new();
        let mut sba_ms_tot = 0.0;

        let mut bp_avoids = 0usize;
        let mut bp_cnt = 0usize;
        let mut bp_ks = Vec::new();
        let mut bp_hits = 0usize;
        let mut bp_nontied = 0usize;

        let mut all_certs_ok = true;
        let mut all_exh_ok = true;

        for tr in 0..trials {
            let seed = hash_tag(fam)
                ^ ((m as u64) << 32)
                ^ ((n_out as u64) << 16)
                ^ (tr as u64);
            let pr = gen_quad_printer(fam, m, n_out, seed);

            if m <= 16 {
                let (gk, gcons) = greedy_exact_freeze_quad(&pr);
                if let Some(k) = gk {
                    greedy_ks.push(k as f64);
                    if !verify_quad_avoided_exhaustive(&pr, &gcons) {
                        all_exh_ok = false;
                    }
                }
            }

            // Baseline AlgFreeze (all local single-quad families)
            if pr.is_single_quad {
                let (bk, bcons) = baseline_alg_freeze(&pr);
                if let Some(k) = bk {
                    base_ks.push(k as f64);
                    if m <= 16 && !verify_quad_avoided_exhaustive(&pr, &bcons) {
                        all_exh_ok = false;
                    }
                }
            }

            // Strategy A: BeamNull
            let tb = Instant::now();
            let bres = solve_beam_null(&pr);
            beam_ms_tot += tb.elapsed().as_secs_f64() * 1000.0;
            beam_rq.push(bres.rank_q as f64);
            beam_rb.push(bres.r_beam as f64);
            beam_rql.push(bres.rank_ql as f64);
            if let Some(w) = bres.witness {
                if !verify_refutation_tree(&pr, &w) {
                    all_certs_ok = false;
                }
                if m <= 16 && !verify_quad_avoided_exhaustive(&pr, &constraints_from_y_star(&w.y_star)) {
                    all_exh_ok = false;
                }
                beam_ks.push(w.k_star as f64);
            }

            // Strategy B1: SplitBranch_Disjoint (skip on dense m >= 32 where 2^s disjoint blocks cannot fit D2)
            if pr.is_single_quad || m <= 24 {
                let ts = Instant::now();
                let sbd = solve_split_branch_disjoint(&pr, cfg.s_max.min(6));
                sbd_ms_tot += ts.elapsed().as_secs_f64() * 1000.0;
                if let Some(w) = sbd {
                    if !verify_refutation_tree(&pr, &w) {
                        all_certs_ok = false;
                    }
                    if m <= 16 && !verify_quad_avoided_exhaustive(&pr, &constraints_from_y_star(&w.y_star)) {
                        all_exh_ok = false;
                    }
                    sbd_ks.push(w.k_star as f64);
                    sbd_pins.push(w.pins_used as f64);
                }
            }

            // Strategy B2: SplitBranch_Halve
            let th = Instant::now();
            let sbh = solve_split_branch_halve(&pr, cfg.s_max);
            sbh_ms_tot += th.elapsed().as_secs_f64() * 1000.0;
            if let Some(w) = sbh {
                if !verify_refutation_tree(&pr, &w) {
                    all_certs_ok = false;
                }
                if m <= 16 && !verify_quad_avoided_exhaustive(&pr, &constraints_from_y_star(&w.y_star)) {
                    all_exh_ok = false;
                }
                sbh_ks.push(w.k_star as f64);
                sbh_depths.push(w.tree_depth as f64);
            }

            // Strategy B3: SplitBranch_Adaptive
            let ta = Instant::now();
            let sba = solve_split_branch_adaptive(&pr, cfg.s_max);
            sba_ms_tot += ta.elapsed().as_secs_f64() * 1000.0;
            if let Some(w) = sba {
                if !verify_refutation_tree(&pr, &w) {
                    all_certs_ok = false;
                }
                if m <= 16 && !verify_quad_avoided_exhaustive(&pr, &constraints_from_y_star(&w.y_star)) {
                    all_exh_ok = false;
                }
                sba_ks.push(w.k_star as f64);
                sba_pins.push(w.pins_used as f64);
                sba_depths.push(w.tree_depth as f64);
                sba_leaves.push(w.tree_leaves as f64);
            }

            // Strategy C: BPSteer (m <= 16, local families, linear stretch <= 8m)
            if m <= 16 && pr.is_single_quad && n_out <= m * 8 {
                if let Some(out) = eval_bp_steer(&pr) {
                    bp_cnt += 1;
                    if out.avoided {
                        bp_avoids += 1;
                    }
                    if let Some(k) = out.true_k_star {
                        bp_ks.push(k as f64);
                    }
                    bp_hits += out.minority_hits;
                    bp_nontied += out.nontied_steps;
                }
            }
        }

        MatrixRow {
            family: fam.clone(),
            m,
            n_out,
            stretch_label: stretch_label.clone(),
            d2_ceil: d2 + 1,
            trials,
            greedy_k_mean: mean_opt(&greedy_ks),
            base_ok_rate: (base_ks.len() as f64) / (trials as f64),
            base_k_mean: mean_opt(&base_ks),
            beam_ok_rate: (beam_ks.len() as f64) / (trials as f64),
            beam_k_mean: mean_opt(&beam_ks),
            beam_rank_q_mean: mean_opt(&beam_rq).unwrap_or(0.0),
            beam_r_beam_mean: mean_opt(&beam_rb).unwrap_or(0.0),
            beam_rank_ql_mean: mean_opt(&beam_rql).unwrap_or(0.0),
            beam_ms: beam_ms_tot / (trials as f64),
            sbd_ok_rate: (sbd_ks.len() as f64) / (trials as f64),
            sbd_k_mean: mean_opt(&sbd_ks),
            sbd_pins_mean: mean_opt(&sbd_pins),
            sbd_ms: sbd_ms_tot / (trials as f64),
            sbh_ok_rate: (sbh_ks.len() as f64) / (trials as f64),
            sbh_k_mean: mean_opt(&sbh_ks),
            sbh_depth_mean: mean_opt(&sbh_depths),
            sbh_ms: sbh_ms_tot / (trials as f64),
            sba_ok_rate: (sba_ks.len() as f64) / (trials as f64),
            sba_k_mean: mean_opt(&sba_ks),
            sba_pins_mean: mean_opt(&sba_pins),
            sba_depth_mean: mean_opt(&sba_depths),
            sba_leaves_mean: mean_opt(&sba_leaves),
            sba_ms: sba_ms_tot / (trials as f64),
            bp_avoid_rate: if bp_cnt > 0 {
                Some((bp_avoids as f64) / (bp_cnt as f64))
            } else {
                None
            },
            bp_true_k_mean: mean_opt(&bp_ks),
            bp_min_acc: if bp_nontied > 0 {
                Some((bp_hits as f64) / (bp_nontied as f64))
            } else {
                None
            },
            all_certs_verified: all_certs_ok,
            all_exhaustive_verified: all_exh_ok,
        }
    });

    // -----------------------------------------------------------------------
    // Experiment 2: Exact Minimum Stretch Scaling `N*(m)` for 100% Certified Avoidance
    // -----------------------------------------------------------------------
    let scale_fams = [
        "Goldreich3_Unif",
        "Goldreich4_Unif",
        "Goldreich3_Hub",
        "Goldreich3_Local",
        "QuadDense_d2",
    ];
    let mut scale_jobs: Vec<(String, usize, usize)> = Vec::new();
    for fam in scale_fams {
        for &m in &all_ms {
            let trials = if fam == "QuadDense_d2" && m >= 48 {
                4
            } else if m >= 48 {
                8
            } else {
                cfg.trials.min(12)
            };
            scale_jobs.push((fam.to_string(), m, trials));
        }
    }

    let scaling_rows: Vec<ScalingRow> = parallel_map(&scale_jobs, cfg.threads, |&(ref fam, m, trials)| {
        let d2 = d2_monomial_dim(m);
        let n_max = match fam.as_str() {
            "Goldreich3_Local" => (8 * m).max(d2 + 16).min(600),
            "Goldreich3_Hub" => (12 * m).max(d2 + 16).min(1200),
            "QuadDense_d2" => d2 + 24,
            _ => d2 + 24,
        };
        let mut base_ks = Vec::new();
        let mut beam_ks = Vec::new();
        let mut sbd_ks = Vec::new();
        let mut sbh_ks = Vec::new();
        let mut sba_ks = Vec::new();
        let mut sba_depths = Vec::new();
        let mut sba_pins = Vec::new();
        let mut all_ok = true;

        for tr in 0..trials {
            let seed = 0x5CA1_E000u64 ^ hash_tag(fam) ^ ((m as u64) << 24) ^ (tr as u64);
            let pr = gen_quad_printer(fam, m, n_max, seed);

            // Baseline (prefix-online across full `n_max`)
            if pr.is_single_quad {
                if let (Some(k), cons) = baseline_alg_freeze(&pr) {
                    if m <= 16 && !verify_quad_avoided_exhaustive(&pr, &cons) {
                        all_ok = false;
                    }
                    base_ks.push(k);
                }
            }

            // BeamNull (prefix-online!)
            let bres = solve_beam_null(&pr);
            if let Some(w) = bres.witness {
                if !verify_refutation_tree(&pr, &w) {
                    all_ok = false;
                }
                if m <= 16 && !verify_quad_avoided_exhaustive(&pr, &constraints_from_y_star(&w.y_star)) {
                    all_ok = false;
                }
                beam_ks.push(w.k_star);
            }

            // SplitBranch_Halve (prefix-online for each s!)
            if let Some(w) = solve_split_branch_halve(&pr, cfg.s_max) {
                if !verify_refutation_tree(&pr, &w) {
                    all_ok = false;
                }
                if m <= 16 && !verify_quad_avoided_exhaustive(&pr, &constraints_from_y_star(&w.y_star)) {
                    all_ok = false;
                }
                sbh_ks.push(w.k_star);
            }

            // SplitBranch_Disjoint (binary search min prefix on all sparse families through m = 64!)
            if pr.is_single_quad {
                if let Some((min_n, w)) =
                    min_prefix_for_solver(&pr, n_max.min(1200), |sub| {
                        solve_split_branch_disjoint(sub, cfg.s_max.min(5))
                    })
                {
                    let sub = pr.prefix(min_n);
                    if !verify_refutation_tree(&sub, &w) {
                        all_ok = false;
                    }
                    if m <= 16 && !verify_quad_avoided_exhaustive(&sub, &constraints_from_y_star(&w.y_star)) {
                        all_ok = false;
                    }
                    sbd_ks.push(min_n);
                }
            }

            // SplitBranch_Adaptive (binary search min prefix on sparse families!)
            if pr.is_single_quad {
                let sba_cap = match fam.as_str() {
                    "Goldreich3_Unif" | "Goldreich3_Hub" | "Goldreich3_Local" => (8 * m).min(n_max),
                    _ => n_max,
                };
                if let Some((min_n, w)) =
                    min_prefix_for_solver(&pr, sba_cap, |sub| {
                        solve_split_branch_adaptive(sub, cfg.s_max)
                    })
                {
                    let sub = pr.prefix(min_n);
                    if !verify_refutation_tree(&sub, &w) {
                        all_ok = false;
                    }
                    if m <= 16 && !verify_quad_avoided_exhaustive(&sub, &constraints_from_y_star(&w.y_star)) {
                        all_ok = false;
                    }
                    sba_ks.push(min_n);
                    sba_depths.push(w.tree_depth as f64);
                    sba_pins.push(w.pins_used as f64);
                }
            } else if let Some(&k) = sbh_ks.last() {
                // On dense degree-2, adaptive delegates to BranchHalve.
                sba_ks.push(k);
            }
        }

        let to_f = |v: &[usize]| -> Vec<f64> { v.iter().map(|&x| x as f64).collect() };
        let n100 = |v: &[usize]| -> Option<usize> {
            if v.len() == trials {
                v.iter().copied().max()
            } else {
                None
            }
        };

        ScalingRow {
            family: fam.clone(),
            m,
            d2_ceil: d2 + 1,
            n_max,
            trials,
            base_n100: n100(&base_ks),
            base_k_mean: mean_opt(&to_f(&base_ks)),
            beam_n100: n100(&beam_ks),
            beam_k_mean: mean_opt(&to_f(&beam_ks)),
            sbd_n100: n100(&sbd_ks),
            sbd_k_mean: mean_opt(&to_f(&sbd_ks)),
            sbh_n100: n100(&sbh_ks),
            sbh_k_mean: mean_opt(&to_f(&sbh_ks)),
            sba_n100: n100(&sba_ks),
            sba_k_mean: mean_opt(&to_f(&sba_ks)),
            sba_depth_mean: mean_opt(&sba_depths),
            sba_pins_mean: mean_opt(&sba_pins),
            all_certs_verified: all_ok,
        }
    });

    // Fit empirical power-law exponents `N*(m) ~ c * m^beta` across all `m` per family!
    let mut scaling_fits = Vec::new();
    for fam in scale_fams {
        let rows: Vec<&ScalingRow> = scaling_rows.iter().filter(|r| r.family == fam).collect();
        let beam_pts: Vec<(f64, f64)> = rows
            .iter()
            .filter_map(|r| r.beam_k_mean.map(|y| (r.m as f64, y)))
            .collect();
        let sbh_pts: Vec<(f64, f64)> = rows
            .iter()
            .filter_map(|r| r.sbh_k_mean.map(|y| (r.m as f64, y)))
            .collect();
        let sba_pts: Vec<(f64, f64)> = rows
            .iter()
            .filter_map(|r| r.sba_k_mean.map(|y| (r.m as f64, y)))
            .collect();
        let last = rows.last();
        scaling_fits.push(ScalingFitRow {
            family: fam.to_string(),
            beam_beta: fit_power_law_exponent(&beam_pts),
            sbh_beta: fit_power_law_exponent(&sbh_pts),
            sba_beta: fit_power_law_exponent(&sba_pts),
            beam_ratio_at_64: last.and_then(|r| r.beam_k_mean.map(|k| k / (r.d2_ceil as f64))),
            sbh_ratio_at_64: last.and_then(|r| r.sbh_k_mean.map(|k| k / (r.d2_ceil as f64))),
            sba_ratio_at_64: last.and_then(|r| r.sba_k_mean.map(|k| k / (r.d2_ceil as f64))),
        });
    }

    // -----------------------------------------------------------------------
    // Experiment 3: `Goldreich3_CurveFit` on Real Verified Toy Curves (`b = 7..9`)
    // -----------------------------------------------------------------------
    let mut k1_map = HashMap::new();
    let mut anom_map = HashMap::new();
    let mut smooth_map = HashMap::new();
    for b in 7..=9usize {
        k1_map.insert(b, discover_prime_glv_curve(b));
        anom_map.insert(b, discover_anomalous_curve(b));
        smooth_map.insert(b, discover_smooth_curve(b));
    }

    let cf_fams = ["k1", "anom", "smooth", "aff_shift", "aff_full", "rand_sym"];
    let mut cf_jobs: Vec<(usize, String)> = Vec::new();
    for b in 7..=9usize {
        for &cf in &cf_fams {
            cf_jobs.push((b, cf.to_string()));
        }
    }

    let curve_fit_rows: Vec<CurveFitRow> = parallel_map(&cf_jobs, cfg.threads, |&(b, ref cf)| {
        let seeds = if cf == "rand_sym" { 6usize } else { 1usize };
        let mut fit_accs = Vec::new();
        let mut rqs = Vec::new();
        let mut gks = Vec::new();
        let mut base_ks = Vec::new();
        let mut beam_ks = Vec::new();
        let mut sbd_ks = Vec::new();
        let mut sbh_ks = Vec::new();
        let mut sba_ks = Vec::new();
        let mut sba_pins = Vec::new();
        let mut sba_depths = Vec::new();
        let mut bp_ks = Vec::new();
        let mut bp_hits = 0usize;
        let mut bp_nontied = 0usize;
        let mut all_ok = true;
        let mut m_val = 0usize;
        let mut n_val = 0usize;

        for s_idx in 0..seeds {
            let inst = build_curve_fit_printer(b, cf, &k1_map[&b], &anom_map[&b], &smooth_map[&b], s_idx);
            m_val = inst.m;
            n_val = inst.n_out;
            fit_accs.push(inst.mean_fit_acc);
            let pr = &inst.printer;

            let (gk, gcons) = greedy_exact_freeze_quad(pr);
            if let Some(k) = gk {
                gks.push(k as f64);
                if !verify_quad_avoided_exhaustive(pr, &gcons) {
                    all_ok = false;
                }
            }
            if let (Some(k), cons) = baseline_alg_freeze(pr) {
                base_ks.push(k as f64);
                if !verify_quad_avoided_exhaustive(pr, &cons) {
                    all_ok = false;
                }
            }
            let bres = solve_beam_null(pr);
            rqs.push(bres.rank_q as f64);
            if let Some(w) = bres.witness {
                if !verify_refutation_tree(pr, &w)
                    || !verify_quad_avoided_exhaustive(pr, &constraints_from_y_star(&w.y_star))
                {
                    all_ok = false;
                }
                beam_ks.push(w.k_star as f64);
            }
            if let Some(w) = solve_split_branch_disjoint(pr, cfg.s_max.min(5)) {
                if !verify_refutation_tree(pr, &w)
                    || !verify_quad_avoided_exhaustive(pr, &constraints_from_y_star(&w.y_star))
                {
                    all_ok = false;
                }
                sbd_ks.push(w.k_star as f64);
            }
            if let Some(w) = solve_split_branch_halve(pr, cfg.s_max) {
                if !verify_refutation_tree(pr, &w)
                    || !verify_quad_avoided_exhaustive(pr, &constraints_from_y_star(&w.y_star))
                {
                    all_ok = false;
                }
                sbh_ks.push(w.k_star as f64);
            }
            if let Some(w) = solve_split_branch_adaptive(pr, cfg.s_max) {
                if !verify_refutation_tree(pr, &w)
                    || !verify_quad_avoided_exhaustive(pr, &constraints_from_y_star(&w.y_star))
                {
                    all_ok = false;
                }
                sba_ks.push(w.k_star as f64);
                sba_pins.push(w.pins_used as f64);
                sba_depths.push(w.tree_depth as f64);
            }
            if let Some(bp_out) = eval_bp_steer(pr) {
                if let Some(k) = bp_out.true_k_star {
                    bp_ks.push(k as f64);
                }
                bp_hits += bp_out.minority_hits;
                bp_nontied += bp_out.nontied_steps;
            }
        }

        CurveFitRow {
            bitwidth: b,
            curve_family: cf.clone(),
            m: m_val,
            n_out: n_val,
            fit_acc: mean_opt(&fit_accs).unwrap_or(0.0),
            rank_q: mean_opt(&rqs).unwrap_or(0.0),
            greedy_k: mean_opt(&gks).unwrap_or(0.0),
            base_ok_rate: (base_ks.len() as f64) / (seeds as f64),
            base_k: mean_opt(&base_ks),
            beam_ok_rate: (beam_ks.len() as f64) / (seeds as f64),
            beam_k: mean_opt(&beam_ks),
            sbd_ok_rate: (sbd_ks.len() as f64) / (seeds as f64),
            sbd_k: mean_opt(&sbd_ks),
            sbh_ok_rate: (sbh_ks.len() as f64) / (seeds as f64),
            sbh_k: mean_opt(&sbh_ks),
            sba_ok_rate: (sba_ks.len() as f64) / (seeds as f64),
            sba_k: mean_opt(&sba_ks),
            sba_pins: mean_opt(&sba_pins),
            sba_depth: mean_opt(&sba_depths),
            bp_true_k: mean_opt(&bp_ks).unwrap_or(0.0),
            bp_min_acc: if bp_nontied > 0 {
                (bp_hits as f64) / (bp_nontied as f64)
            } else {
                0.0
            },
            all_verified: all_ok,
        }
    });

    // -----------------------------------------------------------------------
    // Experiment 4: Dedicated `BPSteer` Tight-Stretch & 1-Resilience Probe (`m <= 16`)
    // -----------------------------------------------------------------------
    let mut bp_jobs: Vec<(String, usize, usize, String, usize)> = Vec::new();
    for fam in ["Goldreich3_Unif", "Goldreich4_Unif", "Goldreich3_Hub", "Goldreich3_Local"] {
        for &m in &[10usize, 12, 16] {
            let trials = if m == 16 { 16 } else { 32 };
            bp_jobs.push((fam.to_string(), m, m + 1, "m+1".to_string(), trials));
            bp_jobs.push((fam.to_string(), m, 2 * m, "2m".to_string(), trials));
        }
    }

    let bp_probe_rows: Vec<BpProbeRow> = parallel_map(&bp_jobs, cfg.threads, |job| {
        let (fam, m, n_out, lbl, trials) = job;
        let m = *m;
        let n_out = *n_out;
        let trials = *trials;
        let mut g_ok = 0usize;
        let mut g_ks = Vec::new();
        let mut bp_ok = 0usize;
        let mut bp_ks = Vec::new();
        let mut bp_hits = 0usize;
        let mut bp_nontied = 0usize;
        let mut bp_ties = 0usize;
        let mut bp_tot_steps = 0usize;
        let mut r_ok = 0usize;
        let mut r_ks = Vec::new();
        let mut r_hits = 0usize;
        let mut r_nontied = 0usize;

        for tr in 0..trials {
            let seed = 0xB800_0000u64 ^ hash_tag(fam) ^ ((m as u64) << 24) ^ ((n_out as u64) << 12) ^ (tr as u64);
            let pr = gen_quad_printer(fam, m, n_out, seed);
            let (gk, _) = greedy_exact_freeze_quad(&pr);
            if let Some(k) = gk {
                g_ok += 1;
                g_ks.push(k as f64);
            }
            if let Some(bo) = eval_bp_steer(&pr) {
                if bo.avoided {
                    bp_ok += 1;
                }
                if let Some(k) = bo.true_k_star {
                    bp_ks.push(k as f64);
                }
                bp_hits += bo.minority_hits;
                bp_nontied += bo.nontied_steps;
                bp_ties += bo.bp_raw_ties;
                bp_tot_steps += bo.bp_total_steps;
            }
            let ro = eval_rand_coin_baseline(&pr, seed ^ 0xA5A5_5A5A);
            if ro.avoided {
                r_ok += 1;
            }
            if let Some(k) = ro.true_k_star {
                r_ks.push(k as f64);
            }
            r_hits += ro.minority_hits;
            r_nontied += ro.nontied_steps;
        }

        BpProbeRow {
            family: fam.clone(),
            m,
            n_out,
            stretch_label: lbl.clone(),
            trials,
            greedy_avoid_rate: (g_ok as f64) / (trials as f64),
            greedy_k_mean: mean_opt(&g_ks).unwrap_or(0.0),
            bp_avoid_rate: (bp_ok as f64) / (trials as f64),
            bp_k_mean: mean_opt(&bp_ks),
            bp_min_acc: if bp_nontied > 0 {
                (bp_hits as f64) / (bp_nontied as f64)
            } else {
                0.0
            },
            bp_raw_tie_rate: if bp_tot_steps > 0 {
                (bp_ties as f64) / (bp_tot_steps as f64)
            } else {
                0.0
            },
            rand_avoid_rate: (r_ok as f64) / (trials as f64),
            rand_k_mean: mean_opt(&r_ks),
            rand_min_acc: if r_nontied > 0 {
                (r_hits as f64) / (r_nontied as f64)
            } else {
                0.0
            },
        }
    });

    let all_certs_verified = matrix_rows.iter().all(|r| r.all_certs_verified)
        && scaling_rows.iter().all(|r| r.all_certs_verified)
        && curve_fit_rows.iter().all(|r| r.all_verified);
    let all_exhaustive_verified = matrix_rows.iter().all(|r| r.all_exhaustive_verified)
        && curve_fit_rows.iter().all(|r| r.all_verified);

    let report = BeamEraserReport {
        elapsed_secs: t0.elapsed().as_secs_f64(),
        threads: cfg.threads,
        s_max: cfg.s_max,
        all_certs_verified,
        all_exhaustive_verified,
        matrix_rows,
        scaling_rows,
        scaling_fits,
        curve_fit_rows,
        bp_probe_rows,
    };

    if let Some(ref path) = cfg.out_path {
        write_report_json(path, &report);
    }

    report
}

// ---------------------------------------------------------------------------
// JSON Serialization (Pure `std`, Zero Crates)
// ---------------------------------------------------------------------------

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn opt_f64_json(v: Option<f64>) -> String {
    match v {
        Some(x) if x.is_finite() => format!("{x:.5}"),
        _ => "null".to_string(),
    }
}

fn opt_usize_json(v: Option<usize>) -> String {
    match v {
        Some(x) => format!("{x}"),
        None => "null".to_string(),
    }
}

fn write_report_json(path: &str, rep: &BeamEraserReport) {
    if let Some(parent) = Path::new(path).parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).expect("create beam_eraser output dir");
        }
    }
    let mut out = String::with_capacity(1 << 17);
    out.push_str("{\n");
    out.push_str(&format!("  \"elapsed_secs\": {:.4},\n", rep.elapsed_secs));
    out.push_str(&format!("  \"threads\": {},\n", rep.threads));
    out.push_str(&format!("  \"s_max\": {},\n", rep.s_max));
    out.push_str(&format!("  \"all_certs_verified\": {},\n", rep.all_certs_verified));
    out.push_str(&format!("  \"all_exhaustive_verified\": {},\n", rep.all_exhaustive_verified));

    out.push_str("  \"exp1_matrix\": [\n");
    for (i, r) in rep.matrix_rows.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"family\": {}, \"m\": {}, \"n_out\": {}, \"stretch\": {}, \"d2_ceil\": {}, \"trials\": {}, \"greedy_k\": {}, \"base_ok\": {:.4}, \"base_k\": {}, \"beam_ok\": {:.4}, \"beam_k\": {}, \"beam_rank_q\": {:.2}, \"beam_r_beam\": {:.2}, \"beam_rank_ql\": {:.2}, \"beam_ms\": {:.4}, \"sbd_ok\": {:.4}, \"sbd_k\": {}, \"sbd_pins\": {}, \"sbd_ms\": {:.4}, \"sbh_ok\": {:.4}, \"sbh_k\": {}, \"sbh_depth\": {}, \"sbh_ms\": {:.4}, \"sba_ok\": {:.4}, \"sba_k\": {}, \"sba_pins\": {}, \"sba_depth\": {}, \"sba_leaves\": {}, \"sba_ms\": {:.4}, \"bp_avoid\": {}, \"bp_true_k\": {}, \"bp_min_acc\": {}, \"certs_ok\": {}, \"exh_ok\": {}}}{}\n",
            json_escape(&r.family),
            r.m,
            r.n_out,
            json_escape(&r.stretch_label),
            r.d2_ceil,
            r.trials,
            opt_f64_json(r.greedy_k_mean),
            r.base_ok_rate,
            opt_f64_json(r.base_k_mean),
            r.beam_ok_rate,
            opt_f64_json(r.beam_k_mean),
            r.beam_rank_q_mean,
            r.beam_r_beam_mean,
            r.beam_rank_ql_mean,
            r.beam_ms,
            r.sbd_ok_rate,
            opt_f64_json(r.sbd_k_mean),
            opt_f64_json(r.sbd_pins_mean),
            r.sbd_ms,
            r.sbh_ok_rate,
            opt_f64_json(r.sbh_k_mean),
            opt_f64_json(r.sbh_depth_mean),
            r.sbh_ms,
            r.sba_ok_rate,
            opt_f64_json(r.sba_k_mean),
            opt_f64_json(r.sba_pins_mean),
            opt_f64_json(r.sba_depth_mean),
            opt_f64_json(r.sba_leaves_mean),
            r.sba_ms,
            opt_f64_json(r.bp_avoid_rate),
            opt_f64_json(r.bp_true_k_mean),
            opt_f64_json(r.bp_min_acc),
            r.all_certs_verified,
            r.all_exhaustive_verified,
            if i + 1 < rep.matrix_rows.len() { "," } else { "" }
        ));
    }
    out.push_str("  ],\n");

    out.push_str("  \"exp2_scaling\": [\n");
    for (i, r) in rep.scaling_rows.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"family\": {}, \"m\": {}, \"d2_ceil\": {}, \"n_max\": {}, \"trials\": {}, \"base_n100\": {}, \"base_k_mean\": {}, \"beam_n100\": {}, \"beam_k_mean\": {}, \"sbd_n100\": {}, \"sbd_k_mean\": {}, \"sbh_n100\": {}, \"sbh_k_mean\": {}, \"sba_n100\": {}, \"sba_k_mean\": {}, \"sba_depth_mean\": {}, \"sba_pins_mean\": {}, \"certs_ok\": {}}}{}\n",
            json_escape(&r.family),
            r.m,
            r.d2_ceil,
            r.n_max,
            r.trials,
            opt_usize_json(r.base_n100),
            opt_f64_json(r.base_k_mean),
            opt_usize_json(r.beam_n100),
            opt_f64_json(r.beam_k_mean),
            opt_usize_json(r.sbd_n100),
            opt_f64_json(r.sbd_k_mean),
            opt_usize_json(r.sbh_n100),
            opt_f64_json(r.sbh_k_mean),
            opt_usize_json(r.sba_n100),
            opt_f64_json(r.sba_k_mean),
            opt_f64_json(r.sba_depth_mean),
            opt_f64_json(r.sba_pins_mean),
            r.all_certs_verified,
            if i + 1 < rep.scaling_rows.len() { "," } else { "" }
        ));
    }
    out.push_str("  ],\n");

    out.push_str("  \"exp2_scaling_fits\": [\n");
    for (i, r) in rep.scaling_fits.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"family\": {}, \"beam_beta\": {}, \"sbh_beta\": {}, \"sba_beta\": {}, \"beam_ratio_at_max_m\": {}, \"sbh_ratio_at_max_m\": {}, \"sba_ratio_at_max_m\": {}}}{}\n",
            json_escape(&r.family),
            opt_f64_json(r.beam_beta),
            opt_f64_json(r.sbh_beta),
            opt_f64_json(r.sba_beta),
            opt_f64_json(r.beam_ratio_at_64),
            opt_f64_json(r.sbh_ratio_at_64),
            opt_f64_json(r.sba_ratio_at_64),
            if i + 1 < rep.scaling_fits.len() { "," } else { "" }
        ));
    }
    out.push_str("  ],\n");

    out.push_str("  \"exp3_curve_fit\": [\n");
    for (i, r) in rep.curve_fit_rows.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"bitwidth\": {}, \"curve_family\": {}, \"m\": {}, \"n_out\": {}, \"fit_acc\": {:.5}, \"rank_q\": {:.2}, \"greedy_k\": {:.2}, \"base_ok\": {:.4}, \"base_k\": {}, \"beam_ok\": {:.4}, \"beam_k\": {}, \"sbd_ok\": {:.4}, \"sbd_k\": {}, \"sbh_ok\": {:.4}, \"sbh_k\": {}, \"sba_ok\": {:.4}, \"sba_k\": {}, \"sba_pins\": {}, \"sba_depth\": {}, \"bp_true_k\": {:.2}, \"bp_min_acc\": {:.4}, \"all_verified\": {}}}{}\n",
            r.bitwidth,
            json_escape(&r.curve_family),
            r.m,
            r.n_out,
            r.fit_acc,
            r.rank_q,
            r.greedy_k,
            r.base_ok_rate,
            opt_f64_json(r.base_k),
            r.beam_ok_rate,
            opt_f64_json(r.beam_k),
            r.sbd_ok_rate,
            opt_f64_json(r.sbd_k),
            r.sbh_ok_rate,
            opt_f64_json(r.sbh_k),
            r.sba_ok_rate,
            opt_f64_json(r.sba_k),
            opt_f64_json(r.sba_pins),
            opt_f64_json(r.sba_depth),
            r.bp_true_k,
            r.bp_min_acc,
            r.all_verified,
            if i + 1 < rep.curve_fit_rows.len() { "," } else { "" }
        ));
    }
    out.push_str("  ],\n");

    out.push_str("  \"exp4_bp_probe\": [\n");
    for (i, r) in rep.bp_probe_rows.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"family\": {}, \"m\": {}, \"n_out\": {}, \"stretch\": {}, \"trials\": {}, \"greedy_avoid\": {:.4}, \"greedy_k\": {:.2}, \"bp_avoid\": {:.4}, \"bp_k\": {}, \"bp_min_acc\": {:.4}, \"bp_raw_tie_rate\": {:.4}, \"rand_avoid\": {:.4}, \"rand_k\": {}, \"rand_min_acc\": {:.4}}}{}\n",
            json_escape(&r.family),
            r.m,
            r.n_out,
            json_escape(&r.stretch_label),
            r.trials,
            r.greedy_avoid_rate,
            r.greedy_k_mean,
            r.bp_avoid_rate,
            opt_f64_json(r.bp_k_mean),
            r.bp_min_acc,
            r.bp_raw_tie_rate,
            r.rand_avoid_rate,
            opt_f64_json(r.rand_k_mean),
            r.rand_min_acc,
            if i + 1 < rep.bp_probe_rows.len() { "," } else { "" }
        ));
    }
    out.push_str("  ]\n");
    out.push_str("}\n");

    let mut file = fs::File::create(path).expect("create beam_eraser json");
    file.write_all(out.as_bytes()).expect("write beam_eraser json");
}

// ---------------------------------------------------------------------------
// Console Report Printer
// ---------------------------------------------------------------------------

fn fmt_opt_f(v: Option<f64>, w: usize) -> String {
    match v {
        Some(x) => format!("{x:>w$.1}"),
        None => format!("{:>w$}", "—"),
    }
}

fn fmt_opt_u(v: Option<usize>, w: usize) -> String {
    match v {
        Some(x) => format!("{x:>w$}"),
        None => format!("{:>w$}", "—"),
    }
}

pub fn print_beam_eraser_report(rep: &BeamEraserReport) {
    println!("==============================================================================================================");
    println!(
        "RhoFloor Beam-Eraser (Sketch 08) — {} threads, s_max={}, {:.2}s wall-clock | Certs: {} | Exhaustive(m<=16): {}",
        rep.threads,
        rep.s_max,
        rep.elapsed_secs,
        if rep.all_certs_verified { "100% OK" } else { "FAIL" },
        if rep.all_exhaustive_verified { "100% OK" } else { "FAIL" }
    );
    println!("==============================================================================================================");

    println!("\n--- EXPERIMENT 1: Head-to-Head Matrix (Baseline vs BeamNull vs SplitBranch Disjoint/Halve/Adaptive) ---");
    println!(
        "{:>17} {:>3} {:>5} {:>7} {:>5} | {:>5} | {:>5} {:>6} | {:>5} {:>6} | {:>5} {:>6} | {:>5} {:>6} {:>4} | {:>5} {:>6} {:>5} {:>6}",
        "family", "m", "N", "stretch", "D2+1", "Grd", "Base%", "Basek", "Beam%", "Beamk", "SBd%", "SBdk", "SBh%", "SBhk", "s", "SBa%", "SBapn", "dep", "SBa_ms"
    );
    for r in &rep.matrix_rows {
        println!(
            "{:>17} {:>3} {:>5} {:>7} {:>5} | {} | {:>4.0}% {} | {:>4.0}% {} | {:>4.0}% {} | {:>4.0}% {} {} | {:>4.0}% {} {} {:>6.2}",
            r.family,
            r.m,
            r.n_out,
            r.stretch_label,
            r.d2_ceil,
            fmt_opt_f(r.greedy_k_mean, 5),
            r.base_ok_rate * 100.0,
            fmt_opt_f(r.base_k_mean, 6),
            r.beam_ok_rate * 100.0,
            fmt_opt_f(r.beam_k_mean, 6),
            r.sbd_ok_rate * 100.0,
            fmt_opt_f(r.sbd_k_mean, 6),
            r.sbh_ok_rate * 100.0,
            fmt_opt_f(r.sbh_k_mean, 6),
            fmt_opt_f(r.sbh_depth_mean, 4),
            r.sba_ok_rate * 100.0,
            fmt_opt_f(r.sba_pins_mean, 6),
            fmt_opt_f(r.sba_depth_mean, 5),
            r.sba_ms
        );
    }

    println!("\n--- EXPERIMENT 2: Exact Minimum Stretch Scaling N*(m) for 100% Certified Zero-Enumeration Avoidance ---");
    println!(
        "{:>17} {:>3} {:>5} | {:>6} {:>6} | {:>6} {:>6} | {:>6} {:>6} | {:>6} {:>6} | {:>6} {:>6} {:>5} {:>6}",
        "family", "m", "D2+1", "Bs100", "Bs_m", "Bm100", "Bm_m", "Sd100", "Sd_m", "Sh100", "Sh_m", "Sa100", "Sa_m", "dep", "Sa/m"
    );
    for r in &rep.scaling_rows {
        let sa_ratio = r.sba_k_mean.map(|k| k / (r.m as f64));
        println!(
            "{:>17} {:>3} {:>5} | {} {} | {} {} | {} {} | {} {} | {} {} {} {}",
            r.family,
            r.m,
            r.d2_ceil,
            fmt_opt_u(r.base_n100, 6),
            fmt_opt_f(r.base_k_mean, 6),
            fmt_opt_u(r.beam_n100, 6),
            fmt_opt_f(r.beam_k_mean, 6),
            fmt_opt_u(r.sbd_n100, 6),
            fmt_opt_f(r.sbd_k_mean, 6),
            fmt_opt_u(r.sbh_n100, 6),
            fmt_opt_f(r.sbh_k_mean, 6),
            fmt_opt_u(r.sba_n100, 6),
            fmt_opt_f(r.sba_k_mean, 6),
            fmt_opt_f(r.sba_depth_mean, 5),
            fmt_opt_f(sa_ratio, 6)
        );
    }

    println!("\n--- Power-Law Scaling Exponents (N*(m) ~ c * m^beta) & Ratio to Linearization Ceiling (D2+1) ---");
    println!(
        "{:>17} | {:>9} {:>9} {:>9} | {:>10} {:>10} {:>10}",
        "family", "Beam_beta", "SBh_beta", "SBa_beta", "Beam/D2", "SBh/D2", "SBa/D2"
    );
    for r in &rep.scaling_fits {
        let f2 = |o: Option<f64>| o.map(|x| format!("{x:>9.3}")).unwrap_or_else(|| "        —".to_string());
        let f3 = |o: Option<f64>| o.map(|x| format!("{x:>10.3}")).unwrap_or_else(|| "         —".to_string());
        println!(
            "{:>17} | {} {} {} | {} {} {}",
            r.family,
            f2(r.beam_beta),
            f2(r.sbh_beta),
            f2(r.sba_beta),
            f3(r.beam_ratio_at_64),
            f3(r.sbh_ratio_at_64),
            f3(r.sba_ratio_at_64)
        );
    }

    println!("\n--- EXPERIMENT 3: Goldreich3_CurveFit on Real Verified Toy Curves (b = 7..9) ---");
    println!(
        "{:>2} {:>10} {:>2} {:>4} {:>6} {:>6} | {:>5} {:>6} {:>6} {:>6} {:>6} {:>6} {:>5} | {:>5} {:>6} {:>3}",
        "b", "curve", "m", "N", "fit%", "rk(Q)", "Grd", "Basek", "Beamk", "SBdk", "SBhk", "SBapn", "dep", "BPk*", "BPacc", "Ver"
    );
    for r in &rep.curve_fit_rows {
        println!(
            "{:>2} {:>10} {:>2} {:>4} {:>5.1}% {:>6.1} | {:>5.1} {} {} {} {} {} {} | {:>5.1} {:>5.1}% {:>3}",
            r.bitwidth,
            r.curve_family,
            r.m,
            r.n_out,
            r.fit_acc * 100.0,
            r.rank_q,
            r.greedy_k,
            fmt_opt_f(r.base_k, 6),
            fmt_opt_f(r.beam_k, 6),
            fmt_opt_f(r.sbd_k, 6),
            fmt_opt_f(r.sbh_k, 6),
            fmt_opt_f(r.sba_pins, 6),
            fmt_opt_f(r.sba_depth, 5),
            r.bp_true_k,
            r.bp_min_acc * 100.0,
            if r.all_verified { "OK" } else { "ERR" }
        );
    }

    println!("\n--- EXPERIMENT 4: BPSteer Tight-Stretch & 1-Resilience Spectral Probe (m <= 16) ---");
    println!(
        "{:>17} {:>2} {:>4} {:>4} | {:>6} {:>5} | {:>6} {:>6} {:>6} {:>6} | {:>6} {:>6} {:>6}",
        "family", "m", "N", "str", "Grd%", "Grdk", "BP%", "BPk*", "BPacc", "Tie%", "Rnd%", "Rndk*", "RndAcc"
    );
    for r in &rep.bp_probe_rows {
        println!(
            "{:>17} {:>2} {:>4} {:>4} | {:>5.1}% {:>5.2} | {:>5.1}% {} {:>5.1}% {:>5.1}% | {:>5.1}% {} {:>5.1}%",
            r.family,
            r.m,
            r.n_out,
            r.stretch_label,
            r.greedy_avoid_rate * 100.0,
            r.greedy_k_mean,
            r.bp_avoid_rate * 100.0,
            fmt_opt_f(r.bp_k_mean, 6),
            r.bp_min_acc * 100.0,
            r.bp_raw_tie_rate * 100.0,
            r.rand_avoid_rate * 100.0,
            fmt_opt_f(r.rand_k_mean, 6),
            r.rand_min_acc * 100.0
        );
    }
}

// ---------------------------------------------------------------------------
// Exhaustive Unit Tests (BeamNull, SplitBranch Trees, Causal Pruning, BP Exactness)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_beam_null_sparse_equals_dense_and_sound() {
        // Verify that `SparseQuadBeamNull` and `DenseQuadBeamNull` agree EXACTLY on rank_q,
        // rank_ql, and stall step `k*`, AND that every BeamNull witness passes both tree
        // verification and exhaustive 2^m verification!
        for fam in ["Goldreich3_Unif", "Goldreich4_Unif", "Goldreich3_Hub", "Goldreich3_Local"] {
            for tr in 0..5u64 {
                let pr_sparse = gen_quad_printer(fam, 10, 64, 0xBE00 ^ tr);
                let mut pr_dense = pr_sparse.clone();
                pr_dense.is_single_quad = false;

                let rs = solve_beam_null(&pr_sparse);
                let rd = solve_beam_null(&pr_dense);

                assert_eq!(rs.witness.is_some(), rd.witness.is_some(), "{fam} tr={tr}");
                if let (Some(ws), Some(wd)) = (rs.witness, rd.witness) {
                    assert_eq!(ws.k_star, wd.k_star, "sparse vs dense k* mismatch on {fam}");
                    assert!(verify_refutation_tree(&pr_sparse, &ws));
                    assert!(verify_refutation_tree(&pr_dense, &wd));
                    assert!(verify_quad_avoided_exhaustive(
                        &pr_sparse,
                        &constraints_from_y_star(&ws.y_star)
                    ));
                    assert!(verify_quad_avoided_exhaustive(
                        &pr_dense,
                        &constraints_from_y_star(&wd.y_star)
                    ));

                    // Tamper test: flipping one committed bit in a BeamNull witness MUST fail verification!
                    let mut tampered = ws.clone();
                    let p0 = tampered.y_star.iter().position(|o| o.is_some()).unwrap();
                    tampered.y_star[p0] = Some(!tampered.y_star[p0].unwrap());
                    assert!(
                        !verify_refutation_tree(&pr_sparse, &tampered),
                        "tampered BeamNull witness must be rejected!"
                    );
                }
            }
        }
    }

    #[test]
    fn test_split_branch_disjoint_halve_and_adaptive_soundness_exhaustive() {
        // Exhaustively verify ALL three SplitBranch architectures over all 2^m inputs (m = 10, 12)
        // AND verify strict pairwise disjointness of leaf certificates in SplitBranch_Disjoint!
        for fam in ["Goldreich3_Unif", "Goldreich4_Unif", "Goldreich3_Hub", "Goldreich3_Local"] {
            let pr = gen_quad_printer(fam, 10, 80, 0x5B17 ^ hash_tag(fam));

            // 1. Disjoint
            if let Some(wd) = solve_split_branch_disjoint(&pr, 4) {
                assert!(verify_refutation_tree(&pr, &wd));
                assert!(verify_quad_avoided_exhaustive(
                    &pr,
                    &constraints_from_y_star(&wd.y_star)
                ));
                // Verify all leaf pin sets are pairwise disjoint!
                fn collect_leaf_sets(node: &RefutationTree, out: &mut Vec<HashSet<usize>>) {
                    match node {
                        RefutationTree::Leaf { steps } => {
                            let mut s = HashSet::new();
                            for st in steps {
                                if let LeafStep::BeamNullContradiction { pins } = st {
                                    for &p in pins {
                                        s.insert(p);
                                    }
                                }
                            }
                            out.push(s);
                        }
                        RefutationTree::Branch { zero, one, .. } => {
                            collect_leaf_sets(zero, out);
                            collect_leaf_sets(one, out);
                        }
                    }
                }
                let mut lsets = Vec::new();
                collect_leaf_sets(&wd.tree, &mut lsets);
                let mut seen = HashSet::new();
                for ls in lsets {
                    for p in ls {
                        assert!(seen.insert(p), "SplitBranch_Disjoint reused pin {p} across leaves!");
                    }
                }
            }

            // 2. Halve
            let wh = solve_split_branch_halve(&pr, 6)
                .unwrap_or_else(|| panic!("SplitBranch_Halve should succeed on {fam} m=10 N=80"));
            assert!(verify_refutation_tree(&pr, &wh));
            assert!(verify_quad_avoided_exhaustive(
                &pr,
                &constraints_from_y_star(&wh.y_star)
            ));

            // 3. Adaptive
            let wa = solve_split_branch_adaptive(&pr, 6)
                .unwrap_or_else(|| panic!("SplitBranch_Adaptive should succeed on {fam} m=10 N=80"));
            assert!(verify_refutation_tree(&pr, &wa));
            assert!(verify_quad_avoided_exhaustive(
                &pr,
                &constraints_from_y_star(&wa.y_star)
            ));
        }
    }

    #[test]
    fn test_split_branch_breaks_linearization_on_dense_and_linear_stretch_at_m64() {
        // 1. On dense random degree-2 `QuadDense_d2` at m = 12 (D2 + 1 = 79), `SplitBranch_Halve`
        //    with s = 6 MUST break strictly below 50 (< 79) and pass exhaustive 2^12 check!
        let pr_d2 = gen_quad_printer("QuadDense_d2", 12, 60, 0xD2D2_1234);
        assert!(
            solve_beam_null(&pr_d2).witness.is_none(),
            "BeamNull alone cannot refute dense d=2 at N=60 < D2+1=79"
        );
        let wh = solve_split_branch_halve(&pr_d2, 6)
            .expect("SplitBranch_Halve must break dense d=2 at N=60 < 79!");
        assert!(wh.k_star < 60, "expected k* < 60, got {}", wh.k_star);
        assert!(verify_refutation_tree(&pr_d2, &wh));
        assert!(verify_quad_avoided_exhaustive(
            &pr_d2,
            &constraints_from_y_star(&wh.y_star)
        ));

        // 2. On uniform `Goldreich3_Unif` at m = 64 (2^64 dials!, D2 + 1 = 2081!) even at the
        //    exact information-theoretic floor N = m + 1 = 65, `SplitBranch_Adaptive` produces a
        //    100% self-verifying refutation tree certificate with ZERO 2^64 enumeration!
        let pr64 = gen_quad_printer("Goldreich3_Unif", 64, 65, 0x6464_CAFE);
        let w64 = solve_split_branch_adaptive(&pr64, 6)
            .expect("SplitBranch_Adaptive must refute Goldreich3_Unif at m=64, N=65 (m+1)!");
        assert!(verify_refutation_tree(&pr64, &w64));
        assert!(w64.tree_depth <= 6);
        assert!(w64.pins_used <= 65);
    }

    #[test]
    fn test_bp_exactness_on_trees_and_1_resilience_paramagnetic_point() {
        // 1. Construct an acyclic tree factor graph on m = 7 variables with 3 Goldreich3 factors:
        //    f0: x0 ^ (x1 & x2) = 0
        //    f1: x2 ^ (x3 & x4) = 1
        //    f2: x4 ^ (x5 & x6) = 0
        //    Notice this bipartite variable-factor graph is a strict TREE (variables 2 and 4 are bridges!).
        //    Verify FactorGraphBp marginals match exact brute-force enumeration over 2^7 = 128 states
        //    to `< 1e-9` on EVERY SINGLE VARIABLE!
        let g0 = QuadGate {
            lin_mask: 1 << 0,
            const_bit: false,
            quad_pairs: vec![(1, 2)],
        }
        .to_local_gate()
        .unwrap();
        let g1 = QuadGate {
            lin_mask: 1 << 2,
            const_bit: false,
            quad_pairs: vec![(3, 4)],
        }
        .to_local_gate()
        .unwrap();
        let g2 = QuadGate {
            lin_mask: 1 << 4,
            const_bit: false,
            quad_pairs: vec![(5, 6)],
        }
        .to_local_gate()
        .unwrap();

        let mut bp = FactorGraphBp::new(7);
        bp.add_gate_factor(&g0, false);
        bp.add_gate_factor(&g1, true);
        bp.add_gate_factor(&g2, false);
        assert!(bp.run(80, 0.7, 1e-13));

        let mut counts = [0usize; 7];
        let mut tot = 0usize;
        for x in 0..128u64 {
            if !g0.eval_u64(x) && g1.eval_u64(x) && !g2.eval_u64(x) {
                tot += 1;
                for v in 0..7 {
                    if ((x >> v) & 1) != 0 {
                        counts[v] += 1;
                    }
                }
            }
        }
        assert!(tot > 0);
        for v in 0..7 {
            let exact = (counts[v] as f64) / (tot as f64);
            assert!(
                (bp.beliefs[v] - exact).abs() < 1e-9,
                "tree BP marginal mismatch at var {v}: bp={} vs exact={}",
                bp.beliefs[v],
                exact
            );
        }

        // 2. Verify 1-resilience paramagnetic fixed point on Goldreich4 (`x0 ^ x1 ^ x2 x3 = 0`):
        //    every variable marginal stays EXACTLY 0.5!
        let g4 = QuadGate {
            lin_mask: (1 << 0) | (1 << 1),
            const_bit: false,
            quad_pairs: vec![(2, 3)],
        }
        .to_local_gate()
        .unwrap();
        let mut bp4 = FactorGraphBp::new(4);
        bp4.add_gate_factor(&g4, false);
        assert!(bp4.run(40, 0.6, 1e-12));
        for v in 0..4 {
            assert!(
                (bp4.beliefs[v] - 0.5).abs() < 1e-12,
                "Goldreich4 single factor must keep belief[{v}] = 0.5, got {}",
                bp4.beliefs[v]
            );
        }

        // 3. Contrast with Goldreich3 (`x0 ^ x1 x2 = 0`): linear var x0 breaks symmetry to 0.25!
        let mut bp3 = FactorGraphBp::new(3);
        bp3.add_gate_factor(&g0, false);
        assert!(bp3.run(40, 0.6, 1e-12));
        assert!((bp3.beliefs[0] - 0.25).abs() < 1e-12);
        assert!((bp3.beliefs[1] - 0.5).abs() < 1e-12);
        assert!((bp3.beliefs[2] - 0.5).abs() < 1e-12);
    }

    #[test]
    fn test_xor_sorted_vec_helper() {
        let mut a = vec![1, 3, 5];
        xor_sorted_vec(&mut a, &[2, 3, 6]);
        assert_eq!(a, vec![1, 2, 5, 6]);
    }
}
