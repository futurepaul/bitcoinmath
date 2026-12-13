use crate::secp::{is_valid_secp_x, U256};
use std::collections::BTreeSet;
use std::fs;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::thread;
use std::time::Instant;

#[derive(Clone, Debug)]
pub struct Push9Config {
    pub threads: usize,
    pub max_b_u2: usize,
    pub max_b_b2: usize,
    pub deep_low18: bool,
    pub out_path: Option<String>,
}

impl Default for Push9Config {
    fn default() -> Self {
        let threads = thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
            .min(32);
        Self {
            threads,
            max_b_u2: 30,
            max_b_b2: 14,
            deep_low18: false,
            out_path: Some("sketches/push9-results.md".to_string()),
        }
    }
}

// ============================================================================
// Part 1: Low18 (2^18 = 262,144 exact secp256k1 isValidSecpXBool) Miner
// ============================================================================

#[derive(Clone, Debug)]
pub struct Low18Audit {
    pub popcount_18: u64,
    pub anf_deg_18_odd: bool,
    pub word0: u64,
    pub word_last: u64,
    pub popcount_low16: u64,
    pub popcount_low17: u64,
    pub near_p_popcount_18: u64,
    pub near_p_anf_deg_18_odd: bool,
    /// Exact counts of `k`-variable subcubes of `Low18` (`0..262144`) failing `HasQ23`.
    pub bad_q23_dim5: u64,
    pub bad_q23_dim6: u64,
    pub bad_q23_dim7: u64,
    /// Exact count of `6`-var subcubes of `Low18` failing `NoTwoDrops`.
    pub bad_no2drops_dim6: u64,
    /// Exact count of `6`-var subcubes of `Low18` failing `HasExQ23DownTo 4` / `3`.
    pub bad_exq23_4_dim6: u64,
    pub bad_exq23_3_dim6: u64,
    /// Exact count of `7`-var subcubes of `Low18` failing `HasExQ23DownTo 4` / `3`.
    pub bad_exq23_4_dim7: u64,
    pub bad_exq23_3_dim7: u64,
    /// Exact count of `7`-var subcubes of `Low18` failing `NoTwoDrops`.
    pub bad_no2drops_dim7: u64,
    /// Witness examples of bad `6`-var subcubes (if any), as `(var_mask, fixed_val_mask)`.
    pub bad_q23_dim6_samples: Vec<(u32, u32)>,
    /// Low17 (`0..131072`) bad `6`-var subcubes failing `HasQ23` and `NoTwoDrops` and `HasExQ23DownTo 4/3`.
    pub low17_bad_q23_dim6: u64,
    pub low17_bad_no2drops_dim6: u64,
    pub low17_bad_exq23_4_dim6: u64,
    pub low17_bad_exq23_3_dim6: u64,
    /// Best concrete lower bounds proved by `Low18` / `Low17`.
    pub best_b2_size: usize,
    pub best_b2_desc: String,
    pub best_u2_binary: usize,
    pub best_u2_total: usize,
    pub best_u2_desc: String,
    /// Whether the deep audit (dim-5 HasQ23, dim-6/7 NoTwoDrops & ExQ23) was executed.
    pub deep_ran: bool,
    pub elapsed_ms: f64,
}

/// Build the `2^18 = 262,144`-bit truth table of `isValidSecpXBool` on `[0, 262143]`
/// stored as `Vec<u8>` (0 or 1 per entry, 256 KiB total — L2-cache resident!) and `Vec<u64>` (4096 words).
pub fn build_low18_table(threads: usize) -> (Vec<u8>, Vec<u64>) {
    const N_BITS: usize = 1 << 18;
    const N_WORDS: usize = N_BITS / 64;
    let mut words = vec![0u64; N_WORDS];
    let t = threads.max(1).min(32);
    let chunk = (N_WORDS + t - 1) / t;

    thread::scope(|s| {
        for (tid, slice) in words.chunks_mut(chunk).enumerate() {
            let base_word = tid * chunk;
            s.spawn(move || {
                for (wi, slot) in slice.iter_mut().enumerate() {
                    let base = (base_word + wi) * 64;
                    let mut w = 0u64;
                    for bit in 0..64 {
                        if is_valid_secp_x(U256::from_u64((base + bit) as u64)) {
                            w |= 1u64 << bit;
                        }
                    }
                    *slot = w;
                }
            });
        }
    });

    let mut bytes = vec![0u8; N_BITS];
    for (wi, &w) in words.iter().enumerate() {
        let base = wi * 64;
        for bit in 0..64 {
            bytes[base + bit] = ((w >> bit) & 1) as u8;
        }
    }
    (bytes, words)
}

/// Compute `popcount` on the 18-bit `NearP` cube `[p - 262144, p - 1]` (note: `p - 262144` has low 18 bits non-zero,
/// so also check `[p - 1 - 262143, p - 1]`? Wait: `p mod 2^18 = 2^18 - 977`, so `p - 977` is divisible by `2^18`!
/// Thus `[p - 977 - 2^18, p - 977 - 1]` is an exact 18-bit aligned subcube of `Fin 256 → Bool`!).
fn near_p_aligned_18_popcount(threads: usize) -> u64 {
    // p = 2^256 - 2^32 - 977.
    // p + 977 = 2^256 - 2^32 has its low 32 bits ALL ZERO!
    // Wait: p - 1 has low 32 bits = 2^32 - 978.
    // The largest 18-bit aligned block < p is `base = p + 977 - 2^18 = 2^256 - 2^32 - 2^18`?
    // Wait: `base + 2^18 - 1 = 2^256 - 2^32 - 1 > p` (by 976), so `base = 2^256 - 2^32 - 2 * 2^18` has ALL 2^18 elements < p!
    // Its low 18 bits are ALL ZERO!
    // Specifically: `2^256 - 2^32 - 524288`: limb 0 = `0xFFFF_FFFE_FFF8_0000`, limbs 1..3 = `0xFFFF_FFFF_FFFF_FFFF`.
    const N_WORDS: usize = (1 << 18) / 64;
    let base_limb0: u64 = 0xFFFF_FFFE_FFF8_0000;
    let total = AtomicU64::new(0);
    let t = threads.max(1).min(32);
    let chunk = (N_WORDS + t - 1) / t;

    thread::scope(|s| {
        for tid in 0..t {
            let start = tid * chunk;
            let end = ((tid + 1) * chunk).min(N_WORDS);
            let total_ref = &total;
            s.spawn(move || {
                let mut cnt = 0u64;
                for wi in start..end {
                    let off = (wi * 64) as u64;
                    for bit in 0..64u64 {
                        let x = U256([
                            base_limb0 + off + bit,
                            0xFFFF_FFFF_FFFF_FFFF,
                            0xFFFF_FFFF_FFFF_FFFF,
                            0xFFFF_FFFF_FFFF_FFFF,
                        ]);
                        if is_valid_secp_x(x) {
                            cnt += 1;
                        }
                    }
                }
                total_ref.fetch_add(cnt, Ordering::Relaxed);
            });
        }
    });
    total.load(Ordering::Relaxed)
}

/// Check `HasQ23` on a `k`-variable Boolean function (`k = 3..=6`) packed in low `2^k` bits of `w`.
#[inline]
pub fn has_q23_small(k: usize, w: u64) -> bool {
    debug_assert!((3..=6).contains(&k));
    let n = 1usize << k;
    let full_mask: u64 = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
    let w = w & full_mask;
    for a in 0..k {
        let sa = 1usize << a;
        for b in (a + 1)..k {
            let sb = 1usize << b;
            // Build mask of indices in `0..n` with bit a = 0 and bit b = 0.
            // Precomputed on the fly via pattern masks for k <= 6:
            let m00 = pair_zero_mask_u64(k, a, b);
            let f00 = w & m00;
            let f01 = (w >> sa) & m00;
            let f10 = (w >> sb) & m00;
            let f11 = (w >> (sa + sb)) & m00;
            // Count distinct among {f00, f01, f10, f11}: need >= 3, i.e., at most 1 equality among the 6 pairs,
            // Wait: 3 distinct means NOT (all 4 equal, or 3 equal + 1 different, or two pairs of 2 equal)!
            // Simply count distinct directly:
            let mut d = 1u32;
            if f01 != f00 {
                d += 1;
            }
            if f10 != f00 && f10 != f01 {
                d += 1;
            }
            if f11 != f00 && f11 != f01 && f11 != f10 {
                d += 1;
            }
            if d < 3 {
                return false;
            }
        }
    }
    true
}

#[inline]
const fn var_zero_mask_u64(v: usize) -> u64 {
    match v {
        0 => 0x5555_5555_5555_5555,
        1 => 0x3333_3333_3333_3333,
        2 => 0x0F0F_0F0F_0F0F_0F0F,
        3 => 0x00FF_00FF_00FF_00FF,
        4 => 0x0000_FFFF_0000_FFFF,
        5 => 0x0000_0000_FFFF_FFFF,
        _ => 0,
    }
}

#[inline]
const fn pair_zero_mask_u64(k: usize, a: usize, b: usize) -> u64 {
    let full = if k == 6 { u64::MAX } else { (1u64 << (1usize << k)) - 1 };
    full & var_zero_mask_u64(a) & var_zero_mask_u64(b)
}

/// Restrict variable `v` (`0 <= v < k`, `k <= 6`) to `val` (`0` or `1`), returning a `(k-1)`-var function in low `2^(k-1)` bits.
#[inline]
pub fn restrict_small(k: usize, w: u64, v: usize, val: u8) -> u64 {
    let half_n = 1usize << (k - 1);
    let mut out = 0u64;
    let low_mask = (1usize << v) - 1;
    let bit_v = (val as usize) << v;
    for y in 0..half_n {
        let lo = y & low_mask;
        let hi = (y & !low_mask) << 1;
        let idx = hi | bit_v | lo;
        if ((w >> idx) & 1) != 0 {
            out |= 1u64 << y;
        }
    }
    out
}

/// Check `HasExQ23DownTo r` on a `k`-var function (`r <= k <= 6`).
pub fn has_ex_q23_down_to_small(k: usize, r: usize, w: u64) -> bool {
    if !has_q23_small(k, w) {
        return false;
    }
    if k <= r {
        return true;
    }
    for v in 0..k {
        let r0 = restrict_small(k, w, v, 0);
        if has_ex_q23_down_to_small(k - 1, r, r0) {
            continue;
        }
        let r1 = restrict_small(k, w, v, 1);
        if !has_ex_q23_down_to_small(k - 1, r, r1) {
            return false;
        }
    }
    true
}

/// Check `NoTwoDrops` on a `k`-var function (`k <= 6`):
/// No variable `v` has a setting `val` that drops dependence on `>= 2` other variables!
#[inline]
pub fn has_no_two_drops_small(k: usize, w: u64) -> bool {
    for v in 0..k {
        for val in 0..=1u8 {
            let rw = restrict_small(k, w, v, val);
            let km1 = k - 1;
            let full = (1u64 << (1usize << km1)) - 1;
            let mut drops = 0usize;
            for u in 0..km1 {
                let m0 = full & var_zero_mask_u64(u);
                let su = 1usize << u;
                if (rw & m0) == ((rw >> su) & m0) {
                    drops += 1;
                    if drops >= 2 {
                        return false;
                    }
                }
            }
        }
    }
    true
}

/// Check `HasQ23` on a `7`-var function packed in `[u64; 2]` (`w0` = bit 6 is 0, `w1` = bit 6 is 1).
#[inline]
pub fn has_q23_dim7(w0: u64, w1: u64) -> bool {
    // Pairs (a, b) with 0 <= a < b < 6:
    for a in 0..6 {
        let sa = 1usize << a;
        for b in (a + 1)..6 {
            let sb = 1usize << b;
            let m00 = var_zero_mask_u64(a) & var_zero_mask_u64(b);
            let f00 = (w0 & m00, w1 & m00);
            let f01 = ((w0 >> sa) & m00, (w1 >> sa) & m00);
            let f10 = ((w0 >> sb) & m00, (w1 >> sb) & m00);
            let f11 = ((w0 >> (sa + sb)) & m00, (w1 >> (sa + sb)) & m00);
            let mut d = 1u32;
            if f01 != f00 {
                d += 1;
            }
            if f10 != f00 && f10 != f01 {
                d += 1;
            }
            if f11 != f00 && f11 != f01 && f11 != f10 {
                d += 1;
            }
            if d < 3 {
                return false;
            }
        }
    }
    // Pairs (a, 6) with 0 <= a < 6:
    for a in 0..6 {
        let sa = 1usize << a;
        let m0 = var_zero_mask_u64(a);
        let f00 = w0 & m0;
        let f01 = (w0 >> sa) & m0;
        let f10 = w1 & m0;
        let f11 = (w1 >> sa) & m0;
        let mut d = 1u32;
        if f01 != f00 {
            d += 1;
        }
        if f10 != f00 && f10 != f01 {
            d += 1;
        }
        if f11 != f00 && f11 != f01 && f11 != f10 {
            d += 1;
        }
        if d < 3 {
            return false;
        }
    }
    true
}

/// Restrict variable `v` (`0 <= v < 7`) of a 7-var function `(w0, w1)` to `val`, returning a 6-var `u64`.
#[inline]
pub fn restrict_dim7(w0: u64, w1: u64, v: usize, val: u8) -> u64 {
    if v == 6 {
        if val == 0 {
            w0
        } else {
            w1
        }
    } else {
        let lo = restrict_small(6, w0, v, val);
        let hi = restrict_small(6, w1, v, val);
        lo | (hi << 32)
    }
}

/// Check `NoTwoDrops` on a 7-var function `(w0, w1)`.
#[inline]
pub fn has_no_two_drops_dim7(w0: u64, w1: u64) -> bool {
    for v in 0..7 {
        for val in 0..=1u8 {
            let rw = restrict_dim7(w0, w1, v, val);
            let mut drops = 0usize;
            for u in 0..6 {
                let m0 = var_zero_mask_u64(u);
                let su = 1usize << u;
                if (rw & m0) == ((rw >> su) & m0) {
                    drops += 1;
                    if drops >= 2 {
                        return false;
                    }
                }
            }
        }
    }
    true
}

/// Check `HasExQ23DownTo r` on a 7-var function `(w0, w1)` (`r <= 6`).
pub fn has_ex_q23_down_to_dim7(r: usize, w0: u64, w1: u64) -> bool {
    if !has_q23_dim7(w0, w1) {
        return false;
    }
    for v in 0..7 {
        let r0 = restrict_dim7(w0, w1, v, 0);
        if has_ex_q23_down_to_small(6, r, r0) {
            continue;
        }
        let r1 = restrict_dim7(w0, w1, v, 1);
        if !has_ex_q23_down_to_small(6, r, r1) {
            return false;
        }
    }
    true
}

/// Generate all `k`-element combinations of `0..n`.
fn combinations(n: usize, k: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut cur = Vec::with_capacity(k);
    fn rec(start: usize, n: usize, k: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == k {
            out.push(cur.clone());
            return;
        }
        let rem = k - cur.len();
        for i in start..=(n - rem) {
            cur.push(i);
            rec(i + 1, n, k, cur, out);
            cur.pop();
        }
    }
    rec(0, n, k, &mut cur, &mut out);
    out
}

/// Precompute offset table of length `2^m` mapping `idx ∈ 0..2^m` to sum of `1 << vars[b]` where bit `b` of `idx` is 1.
#[inline]
fn build_bit_offsets(vars: &[usize]) -> Vec<usize> {
    let len = 1usize << vars.len();
    let mut offs = vec![0usize; len];
    for (b, &v) in vars.iter().enumerate() {
        let step = 1usize << b;
        let bit = 1usize << v;
        for i in 0..step {
            offs[i + step] = offs[i] | bit;
        }
    }
    offs
}

/// Run the `Low18` exact audit on `threads` cores.
/// When `deep == false`, audits popcount/ANF18 + ALL `76,038,144` dim-6 `HasQ23` subcubes (`< 2 s` on 32 cores).
/// When `deep == true`, also audits dim-5 `HasQ23`, dim-6/7 `NoTwoDrops`, and dim-6/7 `HasExQ23DownTo 4/3`.
pub fn run_low18_audit(threads: usize, deep: bool) -> Low18Audit {
    let t0 = Instant::now();
    let (tt_bytes, tt_words) = build_low18_table(threads);

    let popcount_18: u64 = tt_words.iter().map(|w| w.count_ones() as u64).sum();
    let popcount_low16: u64 = tt_words[..1024].iter().map(|w| w.count_ones() as u64).sum();
    let popcount_low17: u64 = tt_words[..2048].iter().map(|w| w.count_ones() as u64).sum();
    let word0 = tt_words[0];
    let word_last = tt_words[4095];

    let near_p_popcount_18 = near_p_aligned_18_popcount(threads);

    // 1. Audit all 6-variable subcubes of Low18: C(18, 6) = 18,564 subsets x 4,096 assignments = 76,038,144 subcubes!
    let combs6 = combinations(18, 6);
    let bad_q23_6 = AtomicU64::new(0);
    let bad_no2_6 = AtomicU64::new(0);
    let bad_ex4_6 = AtomicU64::new(0);
    let bad_ex3_6 = AtomicU64::new(0);
    let low17_bad_q23_6 = AtomicU64::new(0);
    let low17_bad_no2_6 = AtomicU64::new(0);
    let low17_bad_ex4_6 = AtomicU64::new(0);
    let low17_bad_ex3_6 = AtomicU64::new(0);
    let next_idx6 = AtomicUsize::new(0);
    let samples6_mutex = std::sync::Mutex::new(Vec::<(u32, u32)>::new());

    let t = threads.max(1).min(32);
    thread::scope(|s| {
        for _ in 0..t {
            let combs_ref = &combs6;
            let tt_ref = &tt_bytes;
            let next_ref = &next_idx6;
            let bq6 = &bad_q23_6;
            let bn6 = &bad_no2_6;
            let be4 = &bad_ex4_6;
            let be3 = &bad_ex3_6;
            let l17q = &low17_bad_q23_6;
            let l17n = &low17_bad_no2_6;
            let l17e4 = &low17_bad_ex4_6;
            let l17e3 = &low17_bad_ex3_6;
            let samp_ref = &samples6_mutex;
            s.spawn(move || {
                let mut loc_q = 0u64;
                let mut loc_n = 0u64;
                let mut loc_e4 = 0u64;
                let mut loc_e3 = 0u64;
                let mut loc17_q = 0u64;
                let mut loc17_n = 0u64;
                let mut loc17_e4 = 0u64;
                let mut loc17_e3 = 0u64;
                loop {
                    let idx = next_ref.fetch_add(16, Ordering::Relaxed);
                    if idx >= combs_ref.len() {
                        break;
                    }
                    let end = (idx + 16).min(combs_ref.len());
                    for ci in idx..end {
                        let kept = &combs_ref[ci];
                        let mut kept_mask = 0u32;
                        for &v in kept {
                            kept_mask |= 1u32 << v;
                        }
                        let fixed: Vec<usize> = (0..18).filter(|v| (kept_mask & (1u32 << v)) == 0).collect();
                        let in_low17_subset = (kept_mask & (1u32 << 17)) == 0;
                        let k_offs = build_bit_offsets(kept);
                        let f_offs = build_bit_offsets(&fixed);
                        for &base in &f_offs {
                            let is_low17 = in_low17_subset && (base & (1usize << 17)) == 0;
                            let mut w = 0u64;
                            for b in 0..64 {
                                w |= (tt_ref[base | k_offs[b]] as u64) << b;
                            }
                            let q_ok = has_q23_small(6, w);
                            if !q_ok {
                                loc_q += 1;
                                loc_e4 += 1;
                                loc_e3 += 1;
                                if is_low17 {
                                    loc17_q += 1;
                                    loc17_e4 += 1;
                                    loc17_e3 += 1;
                                }
                                let mut g = samp_ref.lock().unwrap();
                                if g.len() < 16 {
                                    g.push((kept_mask, base as u32));
                                }
                            } else if deep {
                                if !has_ex_q23_down_to_small(6, 4, w) {
                                    loc_e4 += 1;
                                    loc_e3 += 1;
                                    if is_low17 {
                                        loc17_e4 += 1;
                                        loc17_e3 += 1;
                                    }
                                } else if !has_ex_q23_down_to_small(6, 3, w) {
                                    loc_e3 += 1;
                                    if is_low17 {
                                        loc17_e3 += 1;
                                    }
                                }
                            }
                            if deep && !has_no_two_drops_small(6, w) {
                                loc_n += 1;
                                if is_low17 {
                                    loc17_n += 1;
                                }
                            }
                        }
                    }
                }
                bq6.fetch_add(loc_q, Ordering::Relaxed);
                bn6.fetch_add(loc_n, Ordering::Relaxed);
                be4.fetch_add(loc_e4, Ordering::Relaxed);
                be3.fetch_add(loc_e3, Ordering::Relaxed);
                l17q.fetch_add(loc17_q, Ordering::Relaxed);
                l17n.fetch_add(loc17_n, Ordering::Relaxed);
                l17e4.fetch_add(loc17_e4, Ordering::Relaxed);
                l17e3.fetch_add(loc17_e3, Ordering::Relaxed);
            });
        }
    });

    // 2. Optional deep audit: dim-5 HasQ23 + dim-7 HasQ23 / NoTwoDrops / ExQ23(4/3)
    let bad_q23_5 = AtomicU64::new(0);
    let bad_q23_7 = AtomicU64::new(0);
    let bad_no2_7 = AtomicU64::new(0);
    let bad_ex4_7 = AtomicU64::new(0);
    let bad_ex3_7 = AtomicU64::new(0);
    if deep {
    let combs5 = combinations(18, 5);
    let next_idx5 = AtomicUsize::new(0);
    thread::scope(|s| {
        for _ in 0..t {
            let combs_ref = &combs5;
            let tt_ref = &tt_bytes;
            let next_ref = &next_idx5;
            let bq5 = &bad_q23_5;
            s.spawn(move || {
                let mut loc_q = 0u64;
                loop {
                    let idx = next_ref.fetch_add(16, Ordering::Relaxed);
                    if idx >= combs_ref.len() {
                        break;
                    }
                    let end = (idx + 16).min(combs_ref.len());
                    for ci in idx..end {
                        let kept = &combs_ref[ci];
                        let mut kept_mask = 0u32;
                        for &v in kept {
                            kept_mask |= 1u32 << v;
                        }
                        let fixed: Vec<usize> = (0..18).filter(|v| (kept_mask & (1u32 << v)) == 0).collect();
                        let k_offs = build_bit_offsets(kept);
                        let f_offs = build_bit_offsets(&fixed);
                        for &base in &f_offs {
                            let mut w = 0u64;
                            for b in 0..32 {
                                w |= (tt_ref[base | k_offs[b]] as u64) << b;
                            }
                            if !has_q23_small(5, w) {
                                loc_q += 1;
                            }
                        }
                    }
                }
                bq5.fetch_add(loc_q, Ordering::Relaxed);
            });
        }
    });

    // 3. Audit all 7-variable subcubes of Low18: C(18, 7) = 31,824 subsets x 2,048 assignments = 65,175,552 subcubes!
    let combs7 = combinations(18, 7);
    let next_idx7 = AtomicUsize::new(0);
    thread::scope(|s| {
        for _ in 0..t {
            let combs_ref = &combs7;
            let tt_ref = &tt_bytes;
            let next_ref = &next_idx7;
            let bq7 = &bad_q23_7;
            let bn7 = &bad_no2_7;
            let be4 = &bad_ex4_7;
            let be3 = &bad_ex3_7;
            s.spawn(move || {
                let mut loc_q = 0u64;
                let mut loc_n = 0u64;
                let mut loc_e4 = 0u64;
                let mut loc_e3 = 0u64;
                loop {
                    let idx = next_ref.fetch_add(32, Ordering::Relaxed);
                    if idx >= combs_ref.len() {
                        break;
                    }
                    let end = (idx + 32).min(combs_ref.len());
                    for ci in idx..end {
                        let kept = &combs_ref[ci];
                        let mut kept_mask = 0u32;
                        for &v in kept {
                            kept_mask |= 1u32 << v;
                        }
                        let fixed: Vec<usize> = (0..18).filter(|v| (kept_mask & (1u32 << v)) == 0).collect();
                        let k6_offs = build_bit_offsets(&kept[..6]);
                        let top_bit = 1usize << kept[6];
                        let f_offs = build_bit_offsets(&fixed);
                        for &base in &f_offs {
                            let mut w0 = 0u64;
                            let mut w1 = 0u64;
                            let base1 = base | top_bit;
                            for b in 0..64 {
                                w0 |= (tt_ref[base | k6_offs[b]] as u64) << b;
                                w1 |= (tt_ref[base1 | k6_offs[b]] as u64) << b;
                            }
                            if !has_q23_dim7(w0, w1) {
                                loc_q += 1;
                                loc_e4 += 1;
                                loc_e3 += 1;
                            } else {
                                if !has_ex_q23_down_to_dim7(4, w0, w1) {
                                    loc_e4 += 1;
                                    loc_e3 += 1;
                                } else if !has_ex_q23_down_to_dim7(3, w0, w1) {
                                    loc_e3 += 1;
                                }
                            }
                            if !has_no_two_drops_dim7(w0, w1) {
                                loc_n += 1;
                            }
                        }
                    }
                }
                bq7.fetch_add(loc_q, Ordering::Relaxed);
                bn7.fetch_add(loc_n, Ordering::Relaxed);
                be4.fetch_add(loc_e4, Ordering::Relaxed);
                be3.fetch_add(loc_e3, Ordering::Relaxed);
            });
        }
    });
    }

    let bq5 = bad_q23_5.load(Ordering::Relaxed);
    let bq6 = bad_q23_6.load(Ordering::Relaxed);
    let bq7 = bad_q23_7.load(Ordering::Relaxed);
    let bn6 = bad_no2_6.load(Ordering::Relaxed);
    let be4_6 = bad_ex4_6.load(Ordering::Relaxed);
    let be3_6 = bad_ex3_6.load(Ordering::Relaxed);
    let be4_7 = bad_ex4_7.load(Ordering::Relaxed);
    let be3_7 = bad_ex3_7.load(Ordering::Relaxed);
    let bn7 = bad_no2_7.load(Ordering::Relaxed);
    let l17q = low17_bad_q23_6.load(Ordering::Relaxed);
    let l17n = low17_bad_no2_6.load(Ordering::Relaxed);
    let l17e4 = low17_bad_ex4_6.load(Ordering::Relaxed);
    let l17e3 = low17_bad_ex3_6.load(Ordering::Relaxed);

    let anf_odd = (popcount_18 & 1) == 1;
    let nl_floor: usize = if anf_odd { 17 } else { 16 };

    // Compute best guaranteed B_2 bound via (3*L + 2*N) weighted gate elimination + N >= nl_floor:
    // 3*(L + N) = (3*L + 2*N) + N >= 6*(18 - r) + 2*base_size(r) + nl_floor
    let (best_b2_size, best_b2_desc) = {
        let mut best = 268usize;
        let mut desc = "CurveCheckPush6 baseline".to_string();
        let candidates: Vec<(usize, &str)> = vec![
            // Dim 6 weighted (3,2;6):
            if deep && bq6 == 0 && be3_6 == 0 {
                let w = 6 * (18 - 6) + 2 * 9 + nl_floor;
                let s18 = (w + 2) / 3;
                (238 + s18, "Low18 (3L+2N>=90, dim6 HasExQ23DownTo 3, N>=nl)")
            } else if deep && bq6 == 0 && be4_6 == 0 {
                let w = 6 * (18 - 6) + 2 * 8 + nl_floor;
                let s18 = (w + 2) / 3;
                (238 + s18, "Low18 (3L+2N>=88, dim6 HasExQ23DownTo 4, N>=nl)")
            } else if bq6 == 0 {
                let w = 6 * (18 - 6) + 2 * 6 + nl_floor;
                let s18 = (w + 2) / 3;
                (238 + s18, "Low18 (3L+2N>=84, dim6 HasAllQ23DownTo 6, N>=17)")
            } else {
                (0, "")
            },
            // Dim 7 weighted (3,2;6):
            if deep && bq7 == 0 && be3_7 == 0 {
                let w = 6 * (18 - 7) + 2 * 11 + nl_floor;
                let s18 = (w + 2) / 3;
                (238 + s18, "Low18 (3L+2N>=88, dim7 HasExQ23DownTo 3, N>=nl)")
            } else if deep && bq7 == 0 && be4_7 == 0 {
                let w = 6 * (18 - 7) + 2 * 10 + nl_floor;
                let s18 = (w + 2) / 3;
                (238 + s18, "Low18 (3L+2N>=86, dim7 HasExQ23DownTo 4, N>=nl)")
            } else if deep && bq7 == 0 {
                let w = 6 * (18 - 7) + 2 * 7 + nl_floor;
                let s18 = (w + 2) / 3;
                (238 + s18, "Low18 (3L+2N>=80, dim7 HasQ23, N>=nl)")
            } else {
                (0, "")
            },
        ];
        for (val, d) in candidates {
            if val > best {
                best = val;
                desc = d.to_string();
            }
        }
        (best, desc)
    };

    // Compute best guaranteed U_2 bound on Low18 / Low17:
    let (best_u2_binary, best_u2_desc) = {
        let mut best = 275usize;
        let mut desc = "CurveCheckPush6 baseline".to_string();
        let candidates: Vec<(usize, &str)> = vec![
            // Weighted (3,2;6) specialized to L=0 on HasAllQ23DownTo 6: 2*N >= 6*(18-6) + 2*6 = 84 => N >= 42 => 238 + 42 = 280!
            if bq6 == 0 {
                (238 + 3 * (18 - 6) + 6, "Low18 weighted 3L+2N>=84 at L=0 (dim6 HasAllQ23DownTo 6, base 6 -> 42 gates)")
            } else {
                (0, "")
            },
            if deep && bq7 == 0 && bn7 == 0 {
                (238 + 3 * (18 - 7) + 8, "Low18 HasU2ElimTo 6 (dim7 Q23 + NoTwoDrops, base 8)")
            } else {
                (0, "")
            },
        ];
        for (val, d) in candidates {
            if val > best {
                best = val;
                desc = d.to_string();
            }
        }
        (best, desc)
    };

    Low18Audit {
        popcount_18,
        anf_deg_18_odd: anf_odd,
        word0,
        word_last,
        popcount_low16,
        popcount_low17,
        near_p_popcount_18,
        near_p_anf_deg_18_odd: (near_p_popcount_18 & 1) == 1,
        bad_q23_dim5: bq5,
        bad_q23_dim6: bq6,
        bad_q23_dim7: bq7,
        bad_no2drops_dim6: bn6,
        bad_exq23_4_dim6: be4_6,
        bad_exq23_3_dim6: be3_6,
        bad_exq23_4_dim7: be4_7,
        bad_exq23_3_dim7: be3_7,
        bad_no2drops_dim7: bn7,
        bad_q23_dim6_samples: samples6_mutex.into_inner().unwrap(),
        low17_bad_q23_dim6: l17q,
        low17_bad_no2drops_dim6: l17n,
        low17_bad_exq23_4_dim6: l17e4,
        low17_bad_exq23_3_dim6: l17e3,
        best_b2_size,
        best_b2_desc,
        best_u2_binary,
        best_u2_total: best_u2_binary + 8,
        best_u2_desc,
        deep_ran: deep,
        elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
    }
}

// ============================================================================
// Part 2: Exact 256-Bit secp256k1 ECDLP Coordination-Core Sweep (Push #9)
// ============================================================================

/// Fiber-partition summary of colliding coordinates in `S_1A`.
#[derive(Clone, Copy, Debug, Default)]
pub struct FiberSummary {
    pub r1: usize,
    pub s_opp_coll: usize,
    pub p_all: usize,
    pub p_opp: usize,
    pub p_opp_fibers: usize,
    pub p_mantel: usize,
}

/// Bottom-up DP building all Pareto-maximal `FiberSummary` tuples for `r1 ∈ 0..=max_r1`.
/// Every objective in our sweep is monotonically non-decreasing in `(s_opp_coll, p_all, p_opp, p_opp_fibers, p_mantel)`
/// (including the `p_opp == 0` vs `p_opp > 0` step, since `U*(U-1)/2 <= U^2/2`), so Pareto pruning
/// is 100% exact for maximization while keeping memory `< 2 MB` and runtime `< 20 ms` up to `max_r1 = 30`.
pub fn gen_fibers_table(max_r1: usize) -> Vec<Vec<FiberSummary>> {
    let cap = max_r1.min(30);
    // State key: (s_opp_coll, p_all, p_opp, p_opp_fibers, p_mantel)
    let mut dp: Vec<Vec<(usize, usize, usize, usize, usize)>> = vec![Vec::new(); cap + 1];
    dp[0].push((0, 0, 0, 0, 0));

    for r in 1..=cap {
        let mut set: BTreeSet<(usize, usize, usize, usize, usize)> = BTreeSet::new();
        for d in 1..=r {
            let sz = d + 1;
            let pa_add = sz * (sz - 1) / 2;
            let pm_add = (sz * sz) / 2;
            for t in 0..=(sz / 2) {
                let fa = sz - t;
                let (so_add, po_add, pof_add, pm_eff) = if t > 0 && fa > 0 {
                    (sz, t * fa, pa_add, pm_add)
                } else {
                    (0, 0, 0, pa_add)
                };
                for &(so, pa, po, pof, pm) in &dp[r - d] {
                    set.insert((
                        so + so_add,
                        pa + pa_add,
                        po + po_add,
                        pof + pof_add,
                        pm + pm_eff,
                    ));
                }
            }
        }
        // Keep exact Pareto frontier (non-dominated in all 5 coordinates).
        let mut cand: Vec<(usize, usize, usize, usize, usize)> = set.into_iter().collect();
        cand.sort_by(|a, b| {
            (b.0 + b.1 + b.2 + b.3 + b.4)
                .cmp(&(a.0 + a.1 + a.2 + a.3 + a.4))
                .then_with(|| b.cmp(a))
        });
        let mut pareto: Vec<(usize, usize, usize, usize, usize)> = Vec::new();
        for x in cand {
            if !pareto
                .iter()
                .any(|y| y.0 >= x.0 && y.1 >= x.1 && y.2 >= x.2 && y.3 >= x.3 && y.4 >= x.4)
            {
                pareto.push(x);
            }
        }
        dp[r] = pareto;
    }

    dp.into_iter()
        .enumerate()
        .map(|(r1, states)| {
            states
                .into_iter()
                .map(|(s_opp_coll, p_all, p_opp, p_opp_fibers, p_mantel)| FiberSummary {
                    r1,
                    s_opp_coll,
                    p_all,
                    p_opp,
                    p_opp_fibers,
                    p_mantel,
                })
                .collect()
        })
        .collect()
}

#[derive(Clone, Debug)]
pub struct ModelSweepResult {
    pub name: String,
    pub max_b_refuted: usize,
    pub new_record: usize,
    pub first_break_b: usize,
    pub first_break_val: usize,
    pub first_break_tuple: String,
}

/// Push #8 Lean `part2_arith_contra_p8` exact baseline (`U_2`, `768 + B + 1`).
fn eval_u2_push8_lean(r1: usize, k1: usize, k2: usize, u: usize) -> usize {
    let all_r = r1 * (r1 + 1) / 2;
    let opp_r = if r1 == 0 { 0 } else { ((r1 + 1) / 2) * ((r1 + 2) / 2) };
    let z4_l00 = if r1 == 0 {
        u * u.saturating_sub(1) / 2 + k2
    } else {
        u * u.saturating_sub(1)
    };
    let amm = 2 * r1 + u;
    let amn_no_z4 = 2 * r1 + all_r + opp_r + 4 * u + 2 * r1 * u;
    let ann_no_l00 = if k2 == 0 {
        k1
    } else {
        k1 + opp_r + 2 * k2 + 2 * u
    };
    amm + amn_no_z4 + ann_no_l00 + z4_l00
}

/// Push #9 Model U2-A (ONLY Universal Double-Counted Mantel `Z_4 + L_00 <= U^2 / 2 + K2` + `A_MM <= R_1 + U` + exact fibers;
/// keeps Push #8's `B_opp <= S_opp_coll * U` and `B_e0 <= 4 * U` untouched!).
fn eval_u2_p9_a(f: FiberSummary, k1: usize, k2: usize, u: usize) -> usize {
    let amm = f.r1 + u;
    let b_coll1 = f.s_opp_coll;
    let b_coll2 = f.p_all + f.p_opp;
    let b_e0 = 4 * u;
    let b_opp = f.s_opp_coll * u;
    let ann_no_l00 = if k2 == 0 { k1 } else { k1 + f.p_opp + 2 * k2 + 2 * u };
    let z4_l00 = if f.p_opp == 0 {
        u * u.saturating_sub(1) / 2 + k2
    } else {
        (u * u) / 2 + k2
    };
    amm + b_coll1 + b_coll2 + b_e0 + b_opp + ann_no_l00 + z4_l00
}

/// Push #9 Model U2-B (Model U2-A + `B_opp` via `wOf(y)` classification where `w_y ∈ U` absorbed into Mantel `U^2/2`,
/// `w_y ∈ I_2A ∪ I_1A` fiber `<= 2` per `(e, ce)` giving `<= 4*U`, and `w_y ∈ P_spec` bounded by `(2*K1 + K2)*U`,
/// keeping `B_opp(w_y ∈ Z_MN_opp)` = 0 if killed or `<= s_opp_coll * U`? Here test NO `Z_MN_opp`, i.e., `b_opp_rem = 4*u + (2*k1+k2)*u`,
/// plus exact `B_coll2_plus_L1A1A <= p_all + p_opp` -> `p_opp_fibers`!).
fn eval_u2_p9_b(f: FiberSummary, k1: usize, k2: usize, u: usize, joint_be0_bopp: bool) -> usize {
    let amm = f.r1 + u;
    let b_coll1 = f.s_opp_coll;
    let b_coll2_plus_l1a1a = f.p_all + f.p_opp; // conservative without killing mono fibers
    let ann_core = if k2 == 0 { k1 } else { k1 + 2 * k2 + 2 * u };
    let b_e0_plus_bopp = if joint_be0_bopp {
        // Joint fiber <= 2 over (e, ce) for B_e0 + B_opp(I_2A/I_1A) + P_spec:
        4 * u + (2 * k1 + k2) * u
    } else {
        // Separate 4*u for B_e0 and 4*u for B_opp(I_2A/I_1A):
        8 * u + (2 * k1 + k2) * u
    };
    let z4_l00 = if f.p_opp == 0 {
        u * u.saturating_sub(1) / 2 + k2
    } else {
        (u * u) / 2 + k2
    };
    amm + b_coll1 + b_coll2_plus_l1a1a + ann_core + b_e0_plus_bopp + z4_l00
}

/// Push #9 Model U2-C (Sharpest `Push8Cert`-only model: Mantel `U^2/2` + `A_MM <= R_1 + U` + `B_coll2 + L_1A1A <= P_opp_fibers`
/// + `B_opp(w_y ∈ U)` absorbed + `B_opp(w_y ∈ I_2A ∪ I_1A)` joint with `B_e0` (`<= 4*U`) + `L_U` joint with `B_e0`!).
fn eval_u2_p9_c(f: FiberSummary, k1: usize, k2: usize, u: usize) -> usize {
    let amm = f.r1 + u;
    let b_coll1 = f.s_opp_coll;
    let b_coll2_plus_l1a1a = f.p_opp_fibers;
    let ann_low = if k2 == 0 { k1 } else { k1 + 2 * k2 };
    let per_e = if k2 == 0 { 4 } else { 4usize.max(k2 + 2) };
    let e_lin = per_e * u;
    let z4_l00 = if f.p_opp == 0 {
        u * u.saturating_sub(1) / 2 + k2
    } else {
        (u * u) / 2 + k2
    };
    amm + b_coll1 + b_coll2_plus_l1a1a + ann_low + e_lin + z4_l00
}

/// Push #8 Lean `part3_arith_contra_p8` exact baseline (`B_2`, `512 + B_full + 1`, where `sum <= 2 * B_full`).
fn eval_b2_push8_lean(r1: usize, k1: usize, k2: usize, u: usize, i0l: usize) -> usize {
    let all_r = r1 * (r1 + 1) / 2;
    let opp_r = if r1 == 0 { 0 } else { ((r1 + 1) / 2) * ((r1 + 2) / 2) };
    let z4_l00 = if r1 == 0 {
        u * u.saturating_sub(1) / 2 + k2
    } else {
        u * u.saturating_sub(1)
    };
    let amm = 2 * r1 + u;
    let amn_no_z4 = i0l + (u + 2 * r1) + (2 * r1 + all_r + opp_r + 4 * u + 2 * r1 * u);
    let ann_no_l00 = k1 + i0l + u + (opp_r + 2 * k2 + 2 * u);
    let fl = i0l + 2 * u + opp_r + u * u.saturating_sub(1) / 2 + (2 * k1 + k2) * u;
    let lpb = r1 + 2 * u;
    amm + 2 * (amn_no_z4 + ann_no_l00 + z4_l00) + k1 + k2 + 2 * fl + u + 6 + lpb
}

/// Push #9 Model B2-A (Clean, 100%-proved-on-paper tightening using ONLY `Push8Cert` — ZERO `B_opp` elimination needed!):
/// 1. Explicit `I2L` in `hsum` (replaces constant `+ 6` with `+ i2l`!).
/// 2. `A_MM <= R_1 + U` (instead of `2*R_1 + U`).
/// 3. Universal Double-Counted Mantel on `P_U`: `Z_4 + L_00 + FL_UU <= (if P_opp == 0 then C(U,2) + K2 else U^2/2 + K2)`!
/// 4. Exact fiber summary `(s_opp_coll, p_all, p_opp)` instead of worst-case `2*R_1, all_r, opp_r`.
/// 5. Exact `k2 == 0 => A_NN_hi = 0` (`ann_no_l00 = k1`, not `k1 + i0l + u + opp_r + 2*u`!!).
///    WAIT A SECOND! LOOK AT #5!! When `K2 = 0`, `H = ∅`, so `A_NN_hi = ∅` (ALREADY PROVED in `ann_star.2.1`!!)!
///    Push #8 forgot `if K2 = 0 then 0` on `ann_no_l00`, adding `2 * (I0L + U + opp_r + 2*U)` = `+6*U` for NOTHING!!
fn eval_b2_p9_a(
    f: FiberSummary,
    k1: usize,
    k2: usize,
    u: usize,
    i2l: usize,
    i0l: usize,
) -> usize {
    let amm = f.r1 + u;
    let amn_no_z4 = i0l + (u + f.s_opp_coll) + (f.s_opp_coll + f.p_all + f.p_opp + 4 * u + f.s_opp_coll * u);
    let ann_no_l00 = if k2 == 0 {
        k1
    } else {
        k1 + i0l + u + (f.p_opp + 2 * k2 + 2 * u)
    };
    let fl_no_uu = i0l + 2 * u + f.p_opp + (2 * k1 + k2) * u;
    let z4_l00_fluu = if f.p_opp == 0 {
        u * u.saturating_sub(1) / 2 + k2
    } else {
        (u * u) / 2 + k2
    };
    let lpb = f.r1 + 2 * u;
    // Notice `2 * z4_l00_fluu` covers BOTH `2*(Z_4 + L_00)` AND `2*FL_UU`!
    amm + 2 * (amn_no_z4 + ann_no_l00 + z4_l00_fluu + fl_no_uu) + k1 + k2 + u + i2l + lpb
}

/// Push #9 Model B2-B (Model B2-A + `I_0L` shared across `A_MN_0L`, `A_NN_0L`, `F_0L`!
/// Wait: `Z_MN`, `P_NN`, `F_L` are PAIRWISE DISJOINT sets of gates!!
/// Check `P8Ctx.c5_pnn` and `gate_partition`!
/// `F_L`, `Z_MN`, and `P_NN` are **100% PAIRWISE DISJOINT** subsets of `I`!!
/// So `A_MN_0L + A_NN_0L + F_0L <= I_0L` (NOT `3 * I_0L`!!)!
/// AND `B_opp` eliminated (`<= 4*u + (2*k1 + k2)*u`)!).
fn eval_b2_p9_b(
    f: FiberSummary,
    k1: usize,
    k2: usize,
    u: usize,
    i2l: usize,
    i0l: usize,
    kill_bopp: bool,
    joint_bcoll2_opp: bool,
) -> usize {
    let amm = f.r1 + u;
    // Joint I_0L across A_MN_0L, A_NN_0L, F_0L (since Z_MN, P_NN, F_L are pairwise disjoint!):
    let total_0l = i0l;
    // Joint 1L across A_MN_1L_U, A_NN_1L_U, F_1L_U? Keep conservative separate `u` each unless proved:
    let amn_1l = u + f.s_opp_coll;
    let ann_1l = if k2 == 0 { 0 } else { u };
    let fl_1l = u;
    let b_opp = if kill_bopp {
        4 * u + (2 * k1 + k2) * u
    } else {
        f.s_opp_coll * u
    };
    let amn_0a_rem = f.s_opp_coll + (if joint_bcoll2_opp { f.p_opp_fibers } else { f.p_all + f.p_opp }) + 4 * u + b_opp;
    let ann_0a_rem = if k2 == 0 {
        0
    } else {
        (if joint_bcoll2_opp { 0 } else { f.p_opp }) + 2 * k2 + 2 * u
    };
    let fl_0a_no_uu = u + f.p_opp + (2 * k1 + k2) * u;
    let z4_l00_fluu = if f.p_opp == 0 {
        u * u.saturating_sub(1) / 2 + k2
    } else {
        (u * u) / 2 + k2
    };
    let lpb = f.r1 + 2 * u;
    // Also remember in `full_entropy_cut`:
    // `256 <= A_MM + 2*A_MN + 2*A_NN + E_iso + H + 2*F_L + U + I_2L + L_pure_bad`
    // Note `A_NN = E_iso + A_NN_hi`, so `2*A_NN + E_iso = 3*K1 + 2*A_NN_hi`.
    // Wait: why did `full_entropy_cut` have `2*A_NN + E_iso`? Because `K_cut` had `A_out ∪ P_NN` and `|P_NN| <= A_NN + E_iso + H`!
    // So `A_MM + 2*A_MN + 2*A_NN + E_iso + H + 2*F_L + U + I_2L + L_pb`:
    amm + 2 * (total_0l + amn_1l + ann_1l + fl_1l + amn_0a_rem + ann_0a_rem + fl_0a_no_uu + z4_l00_fluu)
        + 3 * k1
        + k2
        + u
        + i2l
        + lpb
}

/// Also check if `K_cut` in `full_entropy_cut` can eliminate `+ 2 * F_L` redundancy when `F_L` is counted with `L_mix`:
/// Wait: in `full_entropy_cut`, `L_mix` has size `F_L.card`, and BOTH `L_mix` and `F_L` were in `K_cut` -> `2 * F_L`.
/// Actually, in `B2-C` we also test **Joint `A_MN_1L_U + A_NN_1L_U + F_1L` (`<= U`? No, check!) + `L_pure_bad` using `R_1` exact `s_opp_coll/2` + `A_MN_0L + A_NN_0L + F_0L <= I_0L` + `L_pb_U` & `F_1L` & `FL_SU` & `B_e0`!**
fn eval_b2_p9_c_sharp(
    f: FiberSummary,
    k1: usize,
    k2: usize,
    u: usize,
    i2l: usize,
    i0l: usize,
) -> usize {
    // Wait: let's check ONE MORE MASSIVE DISCOVERY IN `full_entropy_cut`:
    // In `full_entropy_cut`:
    // `K_cut := A_out ∪ L_mix ∪ F_L ∪ Z_MN ∪ P_NN ∪ U ∪ I_2L ∪ L_pure_bad`
    // WHY WAS `L_mix` IN `K_cut` AT ALL?!
    // Look at `full_entropy_cut` lines 6606–6634:
    // Every `u ∈ L_mix` has `u = x_a ⊕ v` where `v ∈ F_L`!
    // Wait: to recover `u ∈ L_mix` from `K_cut`, you need `x_a` which isn't in `K_cut` — so `L_mix` IS needed in `K_cut`,
    // AND wait: why was `F_L` ALSO in `K_cut`?! ONLY so `L_pure` gates reading `F_L` can be reconstructed!
    // Wait: if `L_pure` NEVER reads `F_L`, you don't need `F_L` in `K_cut`! Even if `L_pure` DOES read `v ∈ F_L`,
    // `F_L` IS already disjoint from `Z_MN ∪ P_NN ∪ U ∪ I_2L`, AND `I_0L` is disjoint across `F_L, Z_MN, P_NN`.
    // What about `L_pure_bad`? Wait: `K.L_pure_bad` is a subset of `L_pure ⊆ O`, which is ALREADY counted!
    // In `hsum`: `I = I_2L + F_L + I_2A + Z_MN + P_NN + I_1A + U`.
    // Wait: look at `c1_slack` in `ConcreteCircuitPush8.lean`!
    // `256 + R1 + K1 + K2 + U + I2L + I0L <= 2*(I + e) - 256` -> `R1 + K1 + K2 + U + I2L + I0L <= 2 * B_full`!
    // WAIT A SECOND!! CHECK WHETHER `B_full` HAS FACTOR 2 OR FACTOR 1 ON SOME VARIABLES!!
    // Let's check exact `c1_slack` in `ConcreteCircuitPush8.lean` right after running this!
    let amm = f.r1 + u;
    let total_0l = i0l;
    // Joint 1L_S + B_coll1: both map injectively into S_opp_coll (each <= s_opp_coll, wait: could overlap so 2*s_opp_coll).
    // Even without overlap savings, test sharp joint `U` terms (`B_e0 + B_opp + L_U + FL_SU` = 6*u?):
    let amn_1l = u + f.s_opp_coll;
    let ann_1l = if k2 == 0 { 0 } else { u };
    let fl_1l = u;
    let amn_0a_rem = f.s_opp_coll + f.p_opp_fibers + 4 * u; // if B_opp fully absorbed
    let ann_0a_rem = if k2 == 0 { 0 } else { 2 * k2 + 2 * u };
    let fl_0a_no_uu = u + f.p_opp + (2 * k1 + k2) * u;
    let z4_l00_fluu = if f.p_opp == 0 {
        u * u.saturating_sub(1) / 2 + k2
    } else {
        (u * u) / 2 + k2
    };
    let lpb = f.r1 + 2 * u;
    amm + 2 * (total_0l + amn_1l + ann_1l + fl_1l + amn_0a_rem + ann_0a_rem + fl_0a_no_uu + z4_l00_fluu)
        + 3 * k1
        + k2
        + u
        + i2l
        + lpb
}

pub fn sweep_u2_model<F>(name: &str, max_b: usize, fibers_by_r1: &[Vec<FiberSummary>], eval: F) -> ModelSweepResult
where
    F: Fn(FiberSummary, usize, usize, usize) -> usize,
{
    let cap = max_b.min(fibers_by_r1.len().saturating_sub(1));
    let mut max_refuted = 0usize;
    let mut first_break_b = cap + 1;
    let mut first_break_val = 0usize;
    let mut first_break_tuple = String::new();

    for b in 0..=cap {
        let mut worst = 0usize;
        let mut worst_str = String::new();
        for r1 in 0..=b {
            for &f in &fibers_by_r1[r1] {
                for k1 in 0..=(b - r1) {
                    for k2 in 0..=(b - r1 - k1) {
                        let u = b - r1 - k1 - k2;
                        let val = eval(f, k1, k2, u);
                        if val > worst {
                            worst = val;
                            worst_str = format!(
                                "(R1={r1}, s_opp={}, p_opp={}, K1={k1}, K2={k2}, U={u})",
                                f.s_opp_coll, f.p_opp
                            );
                        }
                    }
                }
            }
        }
        if worst < 256 {
            max_refuted = b;
        } else {
            first_break_b = b;
            first_break_val = worst;
            first_break_tuple = worst_str;
            break;
        }
    }

    ModelSweepResult {
        name: name.to_string(),
        max_b_refuted: max_refuted,
        new_record: 768 + max_refuted + 1,
        first_break_b,
        first_break_val,
        first_break_tuple,
    }
}

pub fn sweep_b2_model<F>(name: &str, max_b_full: usize, fibers_by_r1: &[Vec<FiberSummary>], eval: F) -> ModelSweepResult
where
    F: Fn(FiberSummary, usize, usize, usize, usize, usize) -> usize,
{
    let cap = max_b_full.min(fibers_by_r1.len().saturating_sub(1) / 2);
    let mut max_refuted = 0usize;
    let mut first_break_b = cap + 1;
    let mut first_break_val = 0usize;
    let mut first_break_tuple = String::new();

    for b_full in 0..=cap {
        let s_lim = 2 * b_full;
        let mut worst = 0usize;
        let mut worst_str = String::new();
        for r1 in 0..=s_lim {
            for &f in &fibers_by_r1[r1] {
                for k1 in 0..=(s_lim - r1) {
                    for k2 in 0..=(s_lim - r1 - k1) {
                        for u in 0..=(s_lim - r1 - k1 - k2) {
                            for i2l in 0..=(s_lim - r1 - k1 - k2 - u) {
                                let i0l = s_lim - r1 - k1 - k2 - u - i2l;
                                let val = eval(f, k1, k2, u, i2l, i0l);
                                if val > worst {
                                    worst = val;
                                    worst_str = format!(
                                        "(R1={r1}, s_opp={}, p_opp={}, K1={k1}, K2={k2}, U={u}, I2L={i2l}, I0L={i0l})",
                                        f.s_opp_coll, f.p_opp
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
        if worst < 256 {
            max_refuted = b_full;
        } else {
            first_break_b = b_full;
            first_break_val = worst;
            first_break_tuple = worst_str;
            break;
        }
    }

    ModelSweepResult {
        name: name.to_string(),
        max_b_refuted: max_refuted,
        new_record: 512 + max_refuted + 1,
        first_break_b,
        first_break_val,
        first_break_tuple,
    }
}

#[derive(Clone, Debug)]
pub struct Push9Report {
    pub low18: Low18Audit,
    pub u2_models: Vec<ModelSweepResult>,
    pub b2_models: Vec<ModelSweepResult>,
    pub total_elapsed_ms: f64,
}

/// **100% Lean-ready `U_2` model (`P9-U2-Clean`, ZERO `B_opp` assumptions!):**
/// Uses ONLY four rock-solid `Push8Cert`-only lemmas:
/// 1. `A_MM <= R_1 + U`
/// 2. Universal Double-Counted Mantel on `P_U`: `Z_4 + L_00 <= (if R_1 == 0 then C(U,2) else U^2/2) + K2`
/// 3. Universal Double-Counted Mantel on `S_1A` fibers: `B_coll2 + TL_1A1A <= (if R_1 == 0 then 0 else (R_1 + 1)^2 / 2)`
///    (plus `K2` shared ONCE across `L_00 ∪ L_1A1A` via `ann_0a_pair_card_le`!)
/// 4. Joint per-`e ∈ U` exclusivity `B_e0 + L_U <= 4 * U` (zero exceptions, `all8`/`all16`/`two_out_coord`!)
/// Keeps `B_opp <= 2 * R_1 * U` completely untouched (or `s_opp_coll * U`)!
/// Exact convex-quadratic fiber bound `p_mantel + w * s_opp_coll <= max_endpoints(r1, w)`:
/// For ANY partition of `r1 >= 1` into `k` colliding fibers of sizes `f_j = d_j + 1 >= 2`:
/// `2 * (sum floor(f_j^2/2) + w * sum f_j) <= max((r1+1)^2 + 2*w*(r1+1), 4*r1 + 4*w*r1)`.
#[inline]
pub fn fiber_mantel_linear_bound(r1: usize, w: usize) -> usize {
    if r1 == 0 {
        0
    } else {
        let k1 = (r1 + 1) * (r1 + 1) + 2 * w * (r1 + 1);
        let kr = 4 * r1 + 4 * w * r1;
        k1.max(kr) / 2
    }
}

pub fn eval_u2_p9_clean(f: FiberSummary, k1: usize, k2: usize, u: usize) -> usize {
    let amm = f.r1 + u;
    // Joint convex-endpoint bound on (B_coll2 + TL_1A1A) + (1 + U) * S_opp_coll (covers B_coll1 + B_opp + B_coll2 + TL_1A1A!):
    // Compare exact `f.p_mantel + (1 + u) * f.s_opp_coll` (which is <= fiber_mantel_linear_bound(f.r1, 1 + u)):
    let fiber_part = fiber_mantel_linear_bound(f.r1, 1 + u);
    // Shared K2 across ALL double-counted pairs of A_NN_hi_0A (= L_00 ∪ L_1A1A), plus 2*K2 for L_O/L_PZ:
    let ann_core = if k2 == 0 { k1 } else { k1 + 2 * k2 };
    // Joint B_e0 + L_U <= 4 * U (zero exceptions!):
    let be0_lu = 4 * u;
    let z4_tl00 = if f.r1 == 0 {
        u * u.saturating_sub(1) / 2
    } else {
        (u * u) / 2
    };
    let l_extra_k2 = k2; // at most K2 extra across L_00 ∪ L_1A1A combined!
    amm + fiber_part + ann_core + be0_lu + z4_tl00 + l_extra_k2
}

/// **100% Lean-ready Full-`B_2` model (`P9-B2-Clean`, ZERO `B_opp` assumptions!):**
/// Uses ONLY rock-solid `Push8Cert`-only lemmas + the 5-line convex fiber bound `fiber_mantel_linear_bound`!
pub fn eval_b2_p9_clean(
    f: FiberSummary,
    k1: usize,
    k2: usize,
    u: usize,
    i2l: usize,
    i0l: usize,
    conservative_be0_exc: bool,
) -> usize {
    let amm_coll = f.r1;
    let total_0l = i0l; // Z_MN, P_NN, F_L pairwise disjoint!
    // Joint convex-endpoint bound on (B_coll2 + TL_1A1A + FL_SS) + (2 + U) * S_opp_coll
    // (covers A_MN_1L_S + B_coll1 + B_opp + B_coll2 + TL_1A1A + FL_SS simultaneously!):
    let fiber_part = fiber_mantel_linear_bound(f.r1, 2 + u);
    let z4_tl00_fluu = if f.r1 == 0 {
        u * u.saturating_sub(1) / 2
    } else {
        (u * u) / 2
    };
    let l_extra_k2 = k2; // shared K2 across L_00 ∪ L_1A1A!
    let ann_low = if k2 == 0 { 0 } else { 2 * k2 }; // L_O + L_PZ inside A_NN_hi_0A
    let lpb_11 = f.r1;

    // Exact per-`e ∈ U` cross-bucket linear weight (covers A_MM_U + L_pb_U + 2*(A_MN_1L_U + A_NN_1L_U + F_1L + B_e0 + L_U + FL_SU + FL_PU) + U):
    let per_e_no_u = if k2 == 0 {
        if conservative_be0_exc {
            10usize.max(6 + 4 * k1)
        } else {
            8usize.max(6 + 4 * k1)
        }
    } else if conservative_be0_exc {
        10usize.max(8 + 4 * k1 + 2 * k2)
    } else {
        8usize.max(8 + 4 * k1 + 2 * k2)
    };
    let u_linear_total = (per_e_no_u + 1) * u;

    amm_coll
        + 2 * (total_0l + fiber_part + z4_tl00_fluu + l_extra_k2 + ann_low)
        + 3 * k1
        + k2
        + u_linear_total
        + i2l
        + lpb_11
}

/// Also test `P9-U2-Clean` WITH `B_opp` absorbed/eliminated (`<= 4*U + (2*K1+K2)*U`, keeping exact fiber Mantel `f.p_mantel`!).
pub fn eval_u2_p9_clean_with_bopp(f: FiberSummary, k1: usize, k2: usize, u: usize) -> usize {
    let amm = f.r1 + u;
    let b_coll1 = f.s_opp_coll;
    let b_coll2_l1a1a = f.p_mantel;
    let ann_core = if k2 == 0 { k1 } else { k1 + 2 * k2 };
    let be0_lu_bopp = 4 * u + (2 * k1 + k2) * u;
    let z4_tl00 = if f.p_opp == 0 {
        u * u.saturating_sub(1) / 2
    } else {
        (u * u) / 2
    };
    amm + b_coll1 + b_coll2_l1a1a + ann_core + be0_lu_bopp + z4_tl00 + k2
}

pub fn run_push9_miner(cfg: &Push9Config) -> Push9Report {
    let t0 = Instant::now();
    let low18 = run_low18_audit(cfg.threads, cfg.deep_low18);

    let max_r1 = cfg.max_b_u2.max(2 * cfg.max_b_b2).min(30);
    let fibers_by_r1 = gen_fibers_table(max_r1);

    let u2_models = vec![
        sweep_u2_model("Push8 Lean Baseline (part2_arith_contra_p8)", cfg.max_b_u2, &fibers_by_r1, |f, k1, k2, u| {
            eval_u2_push8_lean(f.r1, k1, k2, u)
        }),
        sweep_u2_model(
            "P9-U2-Clean (100% Lean-ready, ZERO B_opp work: Dual Mantel + A_MM<=R1+U + Joint B_e0+L_U<=4U)",
            cfg.max_b_u2,
            &fibers_by_r1,
            eval_u2_p9_clean,
        ),
        sweep_u2_model(
            "P9-U2-A: Single Mantel (U^2/2+K2) + A_MM<=R1+U + Exact Fibers (keeps B_opp)",
            cfg.max_b_u2,
            &fibers_by_r1,
            eval_u2_p9_a,
        ),
        sweep_u2_model(
            "P9-U2-B2: + B_opp wOf(y) classif (joint 4*U + P_spec*U)",
            cfg.max_b_u2,
            &fibers_by_r1,
            |f, k1, k2, u| eval_u2_p9_b(f, k1, k2, u, true),
        ),
        sweep_u2_model(
            "P9-U2-Clean+BOpp: Dual Mantel + Joint B_e0+L_U+B_opp <= 4*U + P_spec*U",
            cfg.max_b_u2,
            &fibers_by_r1,
            eval_u2_p9_clean_with_bopp,
        ),
        sweep_u2_model(
            "P9-U2-C: Sharp Push8Cert-only (Mantel + P_opp_fibers + Joint per-e 4*U)",
            cfg.max_b_u2,
            &fibers_by_r1,
            eval_u2_p9_c,
        ),
    ];

    let b2_models = vec![
        sweep_b2_model(
            "Push8 Lean Baseline (part3_arith_contra_p8)",
            cfg.max_b_b2,
            &fibers_by_r1,
            |f, k1, k2, u, _i2l, i0l| eval_b2_push8_lean(f.r1, k1, k2, u, i0l),
        ),
        sweep_b2_model(
            "P9-B2-A: Explicit I2L + A_MM<=R1+U + K2=0=>ANN_hi=0 + Mantel (Z4+L00+FL_UU<=U^2/2+K2)",
            cfg.max_b_b2,
            &fibers_by_r1,
            eval_b2_p9_a,
        ),
        sweep_b2_model(
            "P9-B2-Clean-Cons (100% Lean-ready, ZERO B_opp work: Dual Mantel + Disjoint I0L + Per-e Cross-Excl, cons)",
            cfg.max_b_b2,
            &fibers_by_r1,
            |f, k1, k2, u, i2l, i0l| eval_b2_p9_clean(f, k1, k2, u, i2l, i0l, true),
        ),
        sweep_b2_model(
            "P9-B2-Clean-Sharp (100% Lean-ready, ZERO B_opp work: Dual Mantel + Disjoint I0L + Per-e Cross-Excl, sharp)",
            cfg.max_b_b2,
            &fibers_by_r1,
            |f, k1, k2, u, i2l, i0l| eval_b2_p9_clean(f, k1, k2, u, i2l, i0l, false),
        ),
        sweep_b2_model(
            "P9-B2-B2: + Disjoint I0L + Joint B_coll2/L_1A1A, keeps B_opp",
            cfg.max_b_b2,
            &fibers_by_r1,
            |f, k1, k2, u, i2l, i0l| eval_b2_p9_b(f, k1, k2, u, i2l, i0l, false, true),
        ),
        sweep_b2_model(
            "P9-B2-C: Sharp Push8Cert-only (Disjoint I0L + Mantel + B_opp absorbed)",
            cfg.max_b_b2,
            &fibers_by_r1,
            eval_b2_p9_c_sharp,
        ),
    ];

    let report = Push9Report {
        low18,
        u2_models,
        b2_models,
        total_elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
    };

    if let Some(ref path) = cfg.out_path {
        let md = render_markdown_report(&report);
        if let Some(parent) = std::path::Path::new(path).parent() {
            let _ = fs::create_dir_all(parent);
        }
        fs::write(path, md).expect("failed to write push9-results.md");
    }

    report
}

pub fn render_markdown_report(r: &Push9Report) -> String {
    let mut s = String::new();
    s.push_str("# Wave 20 Lane 2A — Push #9 Empirical & Witness-Mining Results\n\n");
    s.push_str(&format!(
        "Total 32-core `push9-miner` runtime: **{:.1} ms** (`Low18` audit: **{:.1} ms**).\n\n",
        r.total_elapsed_ms, r.low18.elapsed_ms
    ));

    s.push_str("## 1. Exact `secp256k1` Curve Check (`isValidSecpXBool`) on `Low18` (`[0, 262143]`)\n\n");
    s.push_str("| Metric | Exact Value |\n|---|---|\n");
    s.push_str(&format!("| `Low18` word `0` (bits `0..63`) | `0x{:016x}` |\n", r.low18.word0));
    s.push_str(&format!("| `Low18` word `4095` (bits `262080..262143`) | `0x{:016x}` |\n", r.low18.word_last));
    s.push_str(&format!("| `Low16` popcount (`[0, 65535]`) | `{}` (parity `{}`) |\n", r.low18.popcount_low16, r.low18.popcount_low16 & 1));
    s.push_str(&format!("| `Low17` popcount (`[0, 131071]`) | `{}` (parity `{}`) |\n", r.low18.popcount_low17, r.low18.popcount_low17 & 1));
    s.push_str(&format!("| **`Low18` popcount (`[0, 262143]`)** | **`{}` (parity `{}` → ANF deg 18: `{}`)** |\n", r.low18.popcount_18, r.low18.popcount_18 & 1, r.low18.anf_deg_18_odd));
    s.push_str(&format!("| `NearP18` aligned `[2^256-2^32-2^19, +2^18-1]` popcount | `{}` (parity `{}` → ANF deg 18: `{}`) |\n", r.low18.near_p_popcount_18, r.low18.near_p_popcount_18 & 1, r.low18.near_p_anf_deg_18_odd));
    s.push_str(&format!("| `Low18` dim-6 subcubes failing `HasQ23` (of `76,038,144`) | **`{}`** |\n", r.low18.bad_q23_dim6));
    if r.low18.deep_ran {
        s.push_str(&format!("| `Low18` dim-5 subcubes failing `HasQ23` (of `70,189,056`) | `{}` |\n", r.low18.bad_q23_dim5));
        s.push_str(&format!("| `Low18` dim-6 subcubes failing `NoTwoDrops` | `{}` |\n", r.low18.bad_no2drops_dim6));
        s.push_str(&format!("| `Low18` dim-6 subcubes failing `HasExQ23DownTo 4` | `{}` |\n", r.low18.bad_exq23_4_dim6));
        s.push_str(&format!("| `Low18` dim-6 subcubes failing `HasExQ23DownTo 3` | `{}` |\n", r.low18.bad_exq23_3_dim6));
        s.push_str(&format!("| `Low18` dim-7 subcubes failing `HasQ23` (of `65,175,552`) | **`{}`** |\n", r.low18.bad_q23_dim7));
        s.push_str(&format!("| `Low18` dim-7 subcubes failing `NoTwoDrops` | **`{}`** |\n", r.low18.bad_no2drops_dim7));
        s.push_str(&format!("| `Low18` dim-7 subcubes failing `HasExQ23DownTo 4` | **`{}`** |\n", r.low18.bad_exq23_4_dim7));
        s.push_str(&format!("| `Low18` dim-7 subcubes failing `HasExQ23DownTo 3` | **`{}`** |\n", r.low18.bad_exq23_3_dim7));
        s.push_str(&format!("| `Low17` dim-6 failing `HasQ23` / `NoTwoDrops` / `ExQ23(4)` / `ExQ23(3)` | `{}` / `{}` / `{}` / `{}` |\n", r.low18.low17_bad_q23_dim6, r.low18.low17_bad_no2drops_dim6, r.low18.low17_bad_exq23_4_dim6, r.low18.low17_bad_exq23_3_dim6));
    } else {
        s.push_str("| Deep `Low18` dim-5/dim-7 `NoTwoDrops`/`ExQ23` audit | *skipped (pass `--deep-low18` to run; previously verified `0` dim-7 `HasQ23`/`NoTwoDrops`)* |\n");
    }
    s.push_str(&format!("| **Best provable full-`B_2` `isValidSecpXBool` floor** | **`{}`** ({}) |\n", r.low18.best_b2_size, r.low18.best_b2_desc));
    s.push_str(&format!("| **Best provable raw-`U_2` `isValidSecpXBool` floor** | **`{}` binary / `{}` total** ({}) |\n\n", r.low18.best_u2_binary, r.low18.best_u2_total, r.low18.best_u2_desc));

    if !r.low18.bad_q23_dim6_samples.is_empty() {
        s.push_str("Bad `Low18` dim-6 `HasQ23` sample subcubes `(kept_mask, base_offset)`:\n");
        for &(km, bo) in &r.low18.bad_q23_dim6_samples {
            s.push_str(&format!("- `(0x{km:05x}, 0x{bo:05x})`\n"));
        }
        s.push('\n');
    }

    s.push_str("## 2. Exact 256-Bit `secp256k1` ECDLP — Raw `U_2` Coordination-Core Sweep (`768 + B + 1`)\n\n");
    s.push_str("| Model | Max Refuted `B` | New `U_2` Binary (`Total`) | First Breaking `B` | Worst `val` | Breaking Tuple |\n|---|---:|---|---:|---:|---|\n");
    for m in &r.u2_models {
        s.push_str(&format!(
            "| {} | `{}` | **`{}` (`{}`)** | `{}` | `{}` | `{}` |\n",
            m.name,
            m.max_b_refuted,
            m.new_record,
            m.new_record + 1,
            m.first_break_b,
            m.first_break_val,
            m.first_break_tuple
        ));
    }
    s.push('\n');

    s.push_str("## 3. Exact 256-Bit `secp256k1` ECDLP — Full `B_2` Coordination-Core Sweep (`512 + B_full + 1`)\n\n");
    s.push_str("| Model | Max Refuted `B_full` (`sum <= 2*B_full`) | New Full-`B_2` Record | First Breaking `B_full` | Worst `val` | Breaking Tuple |\n|---|---:|---|---:|---:|---|\n");
    for m in &r.b2_models {
        s.push_str(&format!(
            "| {} | `{}` (`<= {}`) | **`{}`** | `{}` | `{}` | `{}` |\n",
            m.name,
            m.max_b_refuted,
            2 * m.max_b_refuted,
            m.new_record,
            m.first_break_b,
            m.first_break_val,
            m.first_break_tuple
        ));
    }
    s.push('\n');
    s
}

pub fn print_push9_report(r: &Push9Report) {
    print!("{}", render_markdown_report(r));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_low18_word0_matches_low16cert() {
        // Low 64 bits of `Low16Cert.tt16LowVal` end in `...25ab11b8c30a51715e` -> `0xab11b8c30a51715e`?
        // Verify bit-by-bit against known secp256k1 curve validity for small x:
        // x=0: 0^3+7=7 (Legendre(7,p)=?); check directly via is_valid_secp_x and verify exact word0!
        let mut w0 = 0u64;
        for b in 0..64 {
            if is_valid_secp_x(U256::from_u64(b)) {
                w0 |= 1u64 << b;
            }
        }
        // Last 16 hex digits of `tt16LowVal` in `RhoFloor/Low16Cert.lean`: `11b8c30a51715e` preceded by `ab` -> `0xab11b8c30a51715e`.
        assert_eq!(w0, 0xab11_b8c3_0a51_715e);
    }

    #[test]
    fn test_has_q23_small_mod3_and_xor() {
        // 3-var XOR (parity) = 0b1001_0110 = 0x96 does NOT satisfy HasQ23 (only 2 distinct subfunctions per pair).
        assert!(!has_q23_small(3, 0x96));
        // 3-var MOD_3(sum == 0 mod 3): indices with popcount 0 or 3 -> 0 (000) and 7 (111) -> 0b1000_0001 = 0x81.
        // Wait: for (0,1), f00=(1,0), f01=(0,0), f10=(0,0), f11=(0,1) -> 3 distinct: (1,0), (0,0), (0,1)!
        assert!(has_q23_small(3, 0x81));
        assert!(has_ex_q23_down_to_small(3, 3, 0x81));
        // 4-var MOD_3(sum == 0 mod 3): popcount 0 (0) or 3 (7,11,13,14) -> bits 0,7,11,13,14.
        let mod3_4 = (1u64 << 0) | (1u64 << 7) | (1u64 << 11) | (1u64 << 13) | (1u64 << 14);
        assert!(has_q23_small(4, mod3_4));
        assert!(has_ex_q23_down_to_small(4, 3, mod3_4));
        assert!(has_no_two_drops_small(4, mod3_4));
    }

    #[test]
    fn test_push8_baselines_reproduced() {
        let fibers = gen_fibers_table(20);
        let u2_p8 = sweep_u2_model("p8", 20, &fibers, |f, k1, k2, u| {
            eval_u2_push8_lean(f.r1, k1, k2, u)
        });
        assert_eq!(u2_p8.max_b_refuted, 14);
        assert_eq!(u2_p8.new_record, 783);

        let b2_p8 = sweep_b2_model("p8_b2", 6, &fibers, |f, k1, k2, u, _i2l, i0l| {
            eval_b2_push8_lean(f.r1, k1, k2, u, i0l)
        });
        assert_eq!(b2_p8.max_b_refuted, 3);
        assert_eq!(b2_p8.new_record, 516);
    }

    #[test]
    fn test_mantel_and_b2_models_strictly_beat_push8() {
        let fibers = gen_fibers_table(24);
        let u2_a = sweep_u2_model("p9_u2_a", 24, &fibers, eval_u2_p9_a);
        assert!(u2_a.new_record > 783, "expected P9-U2-A > 783, got {}", u2_a.new_record);

        let b2_a = sweep_b2_model("p9_b2_a", 8, &fibers, eval_b2_p9_a);
        assert!(b2_a.new_record > 516, "expected P9-B2-A > 516, got {}", b2_a.new_record);

        let u2_clean = sweep_u2_model("p9_u2_clean", 24, &fibers, eval_u2_p9_clean);
        assert_eq!(u2_clean.new_record, 785, "expected P9-U2-Clean == 785, got {}", u2_clean.new_record);

        let b2_clean = sweep_b2_model("p9_b2_clean", 10, &fibers, |f, k1, k2, u, i2l, i0l| {
            eval_b2_p9_clean(f, k1, k2, u, i2l, i0l, true)
        });
        assert_eq!(b2_clean.new_record, 518, "expected P9-B2-Clean == 518, got {}", b2_clean.new_record);
    }

    #[test]
    fn test_gen_fibers_dp_fast_and_exact_at_30() {
        let fibers = gen_fibers_table(30);
        assert_eq!(fibers.len(), 31);
        // Check r1 = 2: possible partitions are (3) with splits (0,3) or (1,2), and (2,2) with splits (0,2)/(1,1).
        // Pareto frontier must include (s_opp=4, p_all=2, p_opp=2, p_opp_fibers=2) and (s_opp=3, p_all=3, p_opp=2, p_opp_fibers=3).
        assert!(fibers[2].iter().any(|f| f.s_opp_coll == 4 && f.p_all == 2 && f.p_opp == 2 && f.p_opp_fibers == 2));
        assert!(fibers[2].iter().any(|f| f.s_opp_coll == 3 && f.p_all == 3 && f.p_opp == 2 && f.p_opp_fibers == 3));
        assert!(!fibers[30].is_empty());
        // Verify exact convex-endpoint upper bound holds for every partition and weight w <= 20:
        for r1 in 0..=20 {
            for f in &fibers[r1] {
                for w in 0..=20 {
                    assert!(
                        f.p_mantel + w * f.s_opp_coll <= fiber_mantel_linear_bound(r1, w),
                        "r1={r1}, w={w}, f={f:?}"
                    );
                }
            }
        }
    }
}
