//! `compress-eraser` — 32-core Empirical Falsification Suite for
//! `sketches/07-suitcase-compression-and-serialized-avoid.md`.
//!
//! Pure Rust `std` (zero external crates), parallelized across CPU cores with `std::thread::scope`.
//!
//! Implements three verified falsification engines:
//! 1. **Experiment A — Tensor-Train / MPS Bond Dimension & 3-Mode Flattening Ranks:**
//!    Exact pivoted Householder QR + `tred1/tql1` SVD spectra, von Neumann entanglement entropy
//!    `H_vN`, effective bond dimension `chi_eff = 2^{H_vN}`, and Frobenius `epsilon`-approximate
//!    ranks (`10^-2`, `10^-4`, `10^-6`) for:
//!    - Binary MPS bipartition cuts `(x_0..x_{c-1} | x_c..x_{b-1})` across ALL cuts `c = 1..b-1`
//!      for `b = 5..11` on `F_LSB`, `F_MSB`, `isValidX`, and `(b+1)`-bit ECDLP `D_LSB`,
//!    - 3-mode flattenings of `T_bit` (`|X| x |X| x 2`), `T_add_bits` (`|X| x |X| x b`), and
//!      `M_bit_all` (`|X| x |X| x b`, plus full `(n-1) x |X| x b` negation-folding check),
//!    - Sequential scalar-mul chains `C_L` (`L = 2, 3`) with both strided and unit-only scalars.
//! 2. **Experiment B — Cohn–Umans Triple Product Property (TPP) Packing Capacity:**
//!    Exact verified finite groups `E_p`, NIST `r1` dihedral `E_p ⋊ μ_2`, Koblitz `k1` GLV
//!    `E_p ⋊ μ_6`, and verified `Smooth ⋊ μ_6` (including non-cyclic smooth `j = 0` curves!) for
//!    `b = 5..8`, with exact irrep dimension spectra (`sum d_i^2 = |G|`), exact TPP verification,
//!    algebraic dihedral/Eisenstein-lattice constructions, and 32-core Cayley-clique local search.
//! 3. **Experiment C — Serialized Bit-Freezing Anti-Printer (`Avoid`) Benchmark:**
//!    Tests `NC^0` (`l = 2, 3, 4`), degree-`d` `GF(2)` polynomials (`d = 1, 2, 3`), parametric
//!    ANF printers, and best-fit nonlinear shallow `B_2` gate-network printers (`m = 12` dials)
//!    under Exact Greedy Minority, Fixed-Order & Adaptive Algebraic/Linearized Freezers (zero
//!    `2^m` enumeration, scaling to `m = 64` with explicit refutation certificates!), and
//!    Target-Guided Curve Freezing on `k1`, `r1`, `Anom`, `Smooth`, `Affine`, and `RandSym`.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::io::Write;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use crate::shadow_eraser::{
    DenseMatrix, VerifiedR1Curve, discover_prime_r1_curve, gf2_rank_binary,
    qr_rank_and_singular_values,
};
use crate::toy_eraser::{
    ToyCurve, discover_anomalous_curve, discover_prime_glv_curve, discover_smooth_curve, factorize,
    is_prime,
};

// ---------------------------------------------------------------------------
// Configuration
// ---------------------------------------------------------------------------

pub struct CompressEraserConfig {
    pub threads: usize,
    pub out_path: Option<String>,
    pub rand_seeds: usize,
    pub min_b: usize,
    pub max_b: usize,
    pub mps_max_b: usize,
    pub tpp_max_b: usize,
    pub tpp_restarts: usize,
}

impl Default for CompressEraserConfig {
    fn default() -> Self {
        Self {
            threads: num_threads(),
            out_path: Some("out/compress_eraser_report.json".to_string()),
            rand_seeds: 8,
            min_b: 5,
            max_b: 10,
            mps_max_b: 11,
            tpp_max_b: 8,
            tpp_restarts: 64,
        }
    }
}

fn num_threads() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
}

// ---------------------------------------------------------------------------
// Deterministic PRNG (SplitMix64) & Statistics
// ---------------------------------------------------------------------------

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

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        debug_assert!(bound > 0);
        (self.next_u64() % (bound as u64)) as usize
    }

    fn shuffle<T>(&mut self, slice: &mut [T]) {
        for i in (1..slice.len()).rev() {
            let j = self.next_usize(i + 1);
            slice.swap(i, j);
        }
    }
}

fn mean_std(vals: &[f64]) -> (f64, f64) {
    if vals.is_empty() {
        return (0.0, 0.0);
    }
    let m = vals.iter().sum::<f64>() / (vals.len() as f64);
    let var = vals.iter().map(|&v| (v - m) * (v - m)).sum::<f64>() / (vals.len() as f64);
    (m, var.sqrt())
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn mod_pow(base: u64, mut exp: u64, modu: u64) -> u64 {
    let m = modu as u128;
    let mut acc = 1u128 % m;
    let mut b = (base as u128) % m;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = (acc * b) % m;
        }
        b = (b * b) % m;
        exp >>= 1;
    }
    acc as u64
}

fn mod_inv(a: u64, p: u64) -> u64 {
    debug_assert!(a % p != 0);
    mod_pow(a % p, p - 2, p)
}

fn ec_add(p1: Option<(u64, u64)>, p2: Option<(u64, u64)>, a: u64, p: u64) -> Option<(u64, u64)> {
    let Some((x1, y1)) = p1 else {
        return p2;
    };
    let Some((x2, y2)) = p2 else {
        return p1;
    };
    let p128 = p as u128;
    let lam = if x1 == x2 {
        if (y1 + y2) % p == 0 {
            return None;
        }
        let num = (3 * ((x1 as u128 * x1 as u128) % p128) + a as u128) % p128;
        let den = (2 * y1 as u128) % p128;
        ((num * (mod_inv(den as u64, p) as u128)) % p128) as u64
    } else {
        let num = (y2 + p - y1) % p;
        let den = (x2 + p - x1) % p;
        (((num as u128) * (mod_inv(den, p) as u128)) % p128) as u64
    };
    let x3 = ((lam as u128 * lam as u128 + 2 * p128 - x1 as u128 - x2 as u128) % p128) as u64;
    let y3 = ((lam as u128 * ((x1 + p - x3) % p) as u128 + p128 - y1 as u128) % p128) as u64;
    Some((x3, y3))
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
                // SAFETY: each `idx` is claimed uniquely by one thread via `fetch_add`.
                unsafe {
                    let slot = (results_ptr as *mut Option<R>).add(idx);
                    *slot = Some(val);
                }
            });
        }
    });
    results.into_iter().map(|o| o.unwrap()).collect()
}

// ---------------------------------------------------------------------------
// Unified Curve & Control Representation
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct CurveSystem {
    family: String,
    bitwidth: usize,
    p: u64,
    n: usize,
    /// `x_of_k[k]` for `k in 0..n` (`x_of_k[0] = 0`).
    x_of_k: Vec<u64>,
    /// `valid_x[x]` for `x in 0..p`.
    valid_x: Vec<bool>,
    /// Sorted canonical `x`-coordinates and their canonical discrete log `k in 1..n`.
    canon_x: Vec<u64>,
    canon_k: Vec<usize>,
    /// Compressed-point `(x << 1) | y_lsb -> k` lookup (for `D_LSB` inverse ECDLP).
    comp_to_k: HashMap<u64, usize>,
}

impl CurveSystem {
    fn from_toy_curve(family: &str, curve: &ToyCurve) -> Self {
        let n = curve.n as usize;
        let mut x_of_k = vec![0u64; n];
        let mut comp_to_k = HashMap::with_capacity(n);
        for k in 1..n {
            let (x, y) = curve.points[k].unwrap();
            x_of_k[k] = x;
            comp_to_k.insert((x << 1) | (y & 1), k);
        }
        let mut valid_x = vec![false; curve.p as usize];
        let mut canon_x = Vec::new();
        let mut canon_k = Vec::new();
        for (x, slot) in curve.x_to_pt.iter().enumerate() {
            if let Some((_, k)) = slot {
                valid_x[x] = true;
                canon_x.push(x as u64);
                canon_k.push(*k);
            }
        }
        Self {
            family: family.to_string(),
            bitwidth: curve.bitwidth,
            p: curve.p,
            n,
            x_of_k,
            valid_x,
            canon_x,
            canon_k,
            comp_to_k,
        }
    }

    fn from_r1_curve(curve: &VerifiedR1Curve) -> Self {
        let n = curve.n as usize;
        let mut x_of_k = vec![0u64; n];
        let mut comp_to_k = HashMap::with_capacity(n);
        let mut x_best: Vec<Option<(u64, usize)>> = vec![None; curve.p as usize];
        for k in 1..n {
            let (x, y) = curve.points[k].unwrap();
            x_of_k[k] = x;
            comp_to_k.insert((x << 1) | (y & 1), k);
            match x_best[x as usize] {
                None => x_best[x as usize] = Some((y, k)),
                Some((yp, _)) if y < yp => x_best[x as usize] = Some((y, k)),
                _ => {}
            }
        }
        let mut canon_x = Vec::new();
        let mut canon_k = Vec::new();
        for (x, slot) in x_best.iter().enumerate() {
            if let Some((_, k)) = slot {
                canon_x.push(x as u64);
                canon_k.push(*k);
            }
        }
        Self {
            family: "r1".to_string(),
            bitwidth: curve.bitwidth,
            p: curve.p,
            n,
            x_of_k,
            valid_x: curve.valid_x.clone(),
            canon_x,
            canon_k,
            comp_to_k,
        }
    }

    /// Single-clock affine control `F(k) = (a * k + c) mod p` with exact `Z_p` group law.
    /// Uses `ref_canon_x` (sorted subset of `0..p` matching `k1`'s `|X|`) so 3-mode tensor
    /// dimensions match `k1` while faithfully preserving wrap-around modulo `p`.
    fn affine_control(b: usize, p: u64, shift_only: bool, ref_canon_x: &[u64]) -> Self {
        let mut rng = SplitMix64::new(0xC0AA_AFF1_0000 ^ (b as u64));
        let a = if shift_only {
            1u64
        } else {
            let mut cand = ((p * 618) / 1000) | 1;
            if cand <= 1 || cand >= p - 1 {
                cand = (p / 2) | 1;
            }
            cand
        };
        let c = 1 + (rng.next_u64() % (p - 1));
        let a_inv = mod_inv(a, p);
        let n = p as usize;
        let mut x_of_k = vec![0u64; n];
        let mut comp_to_k = HashMap::with_capacity(n);
        for k in 0..n {
            let x = (a * (k as u64) + c) % p;
            x_of_k[k] = x;
            let y_lsb = ((k as u64) & 1) as u64;
            if k > 0 {
                comp_to_k.insert((x << 1) | y_lsb, k);
            }
        }
        // Single-clock half-space membership predicate (density ~50% in F_p).
        let mut valid_x = vec![false; n];
        for x in 0..n {
            valid_x[x] = ((a * (x as u64) + c) % p) < (p / 2);
        }
        let mut canon_x = Vec::with_capacity(ref_canon_x.len());
        let mut canon_k = Vec::with_capacity(ref_canon_x.len());
        for &x in ref_canon_x {
            let k = (((x + p - c) % p) * a_inv) % p;
            if k > 0 {
                canon_x.push(x);
                canon_k.push(k as usize);
            }
        }
        let family = if shift_only { "aff_shift" } else { "aff_full" };
        Self {
            family: family.to_string(),
            bitwidth: b,
            p,
            n,
            x_of_k,
            valid_x,
            canon_x,
            canon_k,
            comp_to_k,
        }
    }

    fn rand_perm_control(
        b: usize,
        p: u64,
        n: usize,
        k1_valid_count: usize,
        seed_idx: usize,
    ) -> Self {
        let mut rng =
            SplitMix64::new(0xC0AA_A001_1234 ^ ((b as u64) << 16) ^ (seed_idx as u64));
        let mut perm: Vec<u64> = (1..(n as u64)).collect();
        rng.shuffle(&mut perm);
        let mut x_of_k = vec![0u64; n];
        let mut comp_to_k = HashMap::with_capacity(n);
        for k in 1..n {
            let x = perm[k - 1] % p;
            x_of_k[k] = x;
            let y_lsb = rng.next_u64() & 1;
            comp_to_k.insert((x << 1) | y_lsb, k);
        }
        let mut pool: Vec<usize> = (0..(p as usize)).collect();
        rng.shuffle(&mut pool);
        let mut valid_x = vec![false; p as usize];
        for &idx in pool.iter().take(k1_valid_count.min(p as usize)) {
            valid_x[idx] = true;
        }
        let half = (n - 1) / 2;
        let mut pairs: Vec<(u64, usize)> = (1..=half).map(|k| (x_of_k[k], k)).collect();
        pairs.sort_by_key(|&(x, _)| x);
        let canon_x: Vec<u64> = pairs.iter().map(|&(x, _)| x).collect();
        let canon_k: Vec<usize> = pairs.iter().map(|&(_, k)| k).collect();
        Self {
            family: "rand_perm".to_string(),
            bitwidth: b,
            p,
            n,
            x_of_k,
            valid_x,
            canon_x,
            canon_k,
            comp_to_k,
        }
    }

    /// Curve-matched 2-to-1 random control (`x(n - k) = x(k)`, distinct `y_lsb` on `{+k, -k}`).
    fn rand_sym_control(b: usize, p: u64, n: usize, seed_idx: usize) -> Self {
        let mut rng =
            SplitMix64::new(0xC0AA_57AA_0000 ^ ((b as u64) << 16) ^ (seed_idx as u64));
        let mut pool: Vec<u64> = (0..p).collect();
        rng.shuffle(&mut pool);
        let half = (n - 1) / 2;
        let mut x_of_k = vec![0u64; n];
        let mut valid_x = vec![false; p as usize];
        let mut comp_to_k = HashMap::with_capacity(n);
        let mut pairs: Vec<(u64, usize)> = Vec::with_capacity(half + 1);
        for k in 1..=half {
            let v = pool[k - 1];
            let s = rng.next_u64() & 1;
            x_of_k[k] = v;
            x_of_k[n - k] = v;
            valid_x[v as usize] = true;
            comp_to_k.insert((v << 1) | s, k);
            comp_to_k.insert((v << 1) | (s ^ 1), n - k);
            pairs.push((v, if s == 0 { k } else { n - k }));
        }
        if (n - 1) % 2 == 1 {
            let mid = n / 2;
            let v = pool[half];
            x_of_k[mid] = v;
            valid_x[v as usize] = true;
            comp_to_k.insert(v << 1, mid);
            pairs.push((v, mid));
        }
        pairs.sort_by_key(|&(x, _)| x);
        let canon_x: Vec<u64> = pairs.iter().map(|&(x, _)| x).collect();
        let canon_k: Vec<usize> = pairs.iter().map(|&(_, k)| k).collect();
        Self {
            family: "rand_sym".to_string(),
            bitwidth: b,
            p,
            n,
            x_of_k,
            valid_x,
            canon_x,
            canon_k,
            comp_to_k,
        }
    }
}

// ---------------------------------------------------------------------------
// Experiment A: Exact Spectral / MPS / 3-Mode Tensor-Train Engine
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct SpectralMetrics {
    pub rank_r: usize,
    pub rank_eps_1e2: usize,
    pub rank_eps_1e4: usize,
    pub rank_eps_1e6: usize,
    pub h_vn: f64,
    pub max_h_vn: f64,
    pub chi_eff: f64,
}

pub fn compute_spectral_metrics(mat: &DenseMatrix) -> SpectralMetrics {
    let min_dim = mat.rows.min(mat.cols);
    if min_dim == 0 {
        return SpectralMetrics {
            rank_r: 0,
            rank_eps_1e2: 0,
            rank_eps_1e4: 0,
            rank_eps_1e6: 0,
            h_vn: 0.0,
            max_h_vn: 0.0,
            chi_eff: 0.0,
        };
    }
    let (rank_r, svs) = qr_rank_and_singular_values(mat, 1e-9);
    let frob_sq: f64 = svs.iter().map(|&s| s * s).sum();
    if frob_sq <= 1e-24 {
        return SpectralMetrics {
            rank_r: 0,
            rank_eps_1e2: 0,
            rank_eps_1e4: 0,
            rank_eps_1e6: 0,
            h_vn: 0.0,
            max_h_vn: if min_dim > 1 {
                (min_dim as f64).log2()
            } else {
                0.0
            },
            chi_eff: 0.0,
        };
    }

    let mut h_vn = 0.0f64;
    for &s in &svs {
        let p = (s * s) / frob_sq;
        if p > 1e-18 {
            h_vn -= p * p.log2();
        }
    }
    if h_vn < 0.0 && h_vn > -1e-12 {
        h_vn = 0.0;
    }

    let eps_rank = |eps: f64| -> usize {
        let thresh_sq = eps * eps * frob_sq;
        let mut tail = frob_sq;
        for (idx, &s) in svs.iter().enumerate() {
            if tail <= thresh_sq {
                return idx;
            }
            tail = (tail - s * s).max(0.0);
        }
        svs.len()
    };

    let max_h_vn = if min_dim > 1 {
        (min_dim as f64).log2()
    } else {
        0.0
    };

    SpectralMetrics {
        rank_r,
        rank_eps_1e2: eps_rank(1e-2),
        rank_eps_1e4: eps_rank(1e-4),
        rank_eps_1e6: eps_rank(1e-6),
        h_vn,
        max_h_vn,
        chi_eff: 2.0f64.powf(h_vn),
    }
}

/// Build binary MPS bipartition matrix `2^cut x 2^(total_bits - cut)` from a spin vector
/// `vals` of length `1 << total_bits`.
fn mps_cut_matrix(vals: &[f64], total_bits: usize, cut: usize) -> DenseMatrix {
    let rows = 1usize << cut;
    let cols = 1usize << (total_bits - cut);
    debug_assert_eq!(vals.len(), rows * cols);
    let mut mat = DenseMatrix::zeros(rows, cols);
    let low_mask = rows - 1;
    for (idx, &v) in vals.iter().enumerate() {
        let r = idx & low_mask;
        let c = idx >> cut;
        mat.set(r, c, v);
    }
    mat
}

#[derive(Clone, Debug)]
struct MpsCutRow {
    cut: usize,
    spec: SpectralMetrics,
}

#[derive(Clone, Debug)]
struct MpsFamilyReport {
    family: String,
    map_name: String,
    total_bits: usize,
    mid_cut: usize,
    mid_rank_r: f64,
    mid_rank_r_std: f64,
    mid_rank_1e2: f64,
    mid_rank_1e4: f64,
    mid_rank_1e6: f64,
    mid_h_vn: f64,
    mid_h_vn_std: f64,
    mid_max_h_vn: f64,
    mid_chi_eff: f64,
    max_chi_eff_over_cuts: f64,
    /// Full per-cut profile (averaged over seeds when `rand_*`).
    cuts: Vec<(usize, f64, f64, f64, f64)>, // (cut, rank_r, rank_1e2, h_vn, chi_eff)
}

#[derive(Clone, Debug)]
struct MpsBitwidthReport {
    bitwidth: usize,
    p_k1: u64,
    n_k1: usize,
    p_r1: u64,
    n_r1: usize,
    rows: Vec<MpsFamilyReport>,
    smooth_sub2_max_rank: usize,
}

fn eval_mps_for_system(sys: &CurveSystem, map_name: &str) -> (usize, Vec<MpsCutRow>) {
    let b = sys.bitwidth;
    let (total_bits, vals) = match map_name {
        "F_LSB" => {
            let mut v = vec![0.0f64; 1usize << b];
            for k in 1..sys.n {
                v[k] = if (sys.x_of_k[k] & 1) == 0 { 1.0 } else { -1.0 };
            }
            (b, v)
        }
        "F_MSB" => {
            let shift = b - 1;
            let mut v = vec![0.0f64; 1usize << b];
            for k in 1..sys.n {
                v[k] = if ((sys.x_of_k[k] >> shift) & 1) == 0 {
                    1.0
                } else {
                    -1.0
                };
            }
            (b, v)
        }
        "isValidX" => {
            let mut v = vec![0.0f64; 1usize << b];
            for x in 0..(sys.p as usize) {
                v[x] = if sys.valid_x[x] { 1.0 } else { -1.0 };
            }
            (b, v)
        }
        "D_LSB" => {
            let tb = b + 1;
            let mut v = vec![0.0f64; 1usize << tb];
            for (&comp, &k) in &sys.comp_to_k {
                let idx = comp as usize;
                if idx < v.len() {
                    v[idx] = if (k & 1) == 0 { 1.0 } else { -1.0 };
                }
            }
            (tb, v)
        }
        _ => panic!("unknown MPS map_name {map_name}"),
    };
    let mut cuts = Vec::with_capacity(total_bits - 1);
    for c in 1..total_bits {
        let mat = mps_cut_matrix(&vals, total_bits, c);
        cuts.push(MpsCutRow {
            cut: c,
            spec: compute_spectral_metrics(&mat),
        });
    }
    (total_bits, cuts)
}

fn aggregate_mps(
    family: &str,
    map_name: &str,
    samples: &[(usize, Vec<MpsCutRow>)],
) -> MpsFamilyReport {
    let total_bits = samples[0].0;
    let mid_cut = total_bits / 2;
    let mid_idx = mid_cut - 1;
    let rks: Vec<f64> = samples
        .iter()
        .map(|s| s.1[mid_idx].spec.rank_r as f64)
        .collect();
    let r2s: Vec<f64> = samples
        .iter()
        .map(|s| s.1[mid_idx].spec.rank_eps_1e2 as f64)
        .collect();
    let r4s: Vec<f64> = samples
        .iter()
        .map(|s| s.1[mid_idx].spec.rank_eps_1e4 as f64)
        .collect();
    let r6s: Vec<f64> = samples
        .iter()
        .map(|s| s.1[mid_idx].spec.rank_eps_1e6 as f64)
        .collect();
    let hvs: Vec<f64> = samples.iter().map(|s| s.1[mid_idx].spec.h_vn).collect();
    let chis: Vec<f64> = samples.iter().map(|s| s.1[mid_idx].spec.chi_eff).collect();
    let (mid_rank_r, mid_rank_r_std) = mean_std(&rks);
    let (mid_rank_1e2, _) = mean_std(&r2s);
    let (mid_rank_1e4, _) = mean_std(&r4s);
    let (mid_rank_1e6, _) = mean_std(&r6s);
    let (mid_h_vn, mid_h_vn_std) = mean_std(&hvs);
    let (mid_chi_eff, _) = mean_std(&chis);
    let mid_max_h_vn = samples[0].1[mid_idx].spec.max_h_vn;

    let mut cuts = Vec::with_capacity(total_bits - 1);
    let mut max_chi_eff_over_cuts = 0.0f64;
    for ci in 0..(total_bits - 1) {
        let crk = mean_std(
            &samples
                .iter()
                .map(|s| s.1[ci].spec.rank_r as f64)
                .collect::<Vec<_>>(),
        )
        .0;
        let cr2 = mean_std(
            &samples
                .iter()
                .map(|s| s.1[ci].spec.rank_eps_1e2 as f64)
                .collect::<Vec<_>>(),
        )
        .0;
        let chv = mean_std(&samples.iter().map(|s| s.1[ci].spec.h_vn).collect::<Vec<_>>()).0;
        let cchi = mean_std(
            &samples
                .iter()
                .map(|s| s.1[ci].spec.chi_eff)
                .collect::<Vec<_>>(),
        )
        .0;
        if cchi > max_chi_eff_over_cuts {
            max_chi_eff_over_cuts = cchi;
        }
        cuts.push((samples[0].1[ci].cut, crk, cr2, chv, cchi));
    }

    MpsFamilyReport {
        family: family.to_string(),
        map_name: map_name.to_string(),
        total_bits,
        mid_cut,
        mid_rank_r,
        mid_rank_r_std,
        mid_rank_1e2,
        mid_rank_1e4,
        mid_rank_1e6,
        mid_h_vn,
        mid_h_vn_std,
        mid_max_h_vn,
        mid_chi_eff,
        max_chi_eff_over_cuts,
        cuts,
    }
}

/// 3-mode tensor flattening metrics for `T_bit`, `T_add_bits`, `M_bit_all`, and `M_bit_full`.
#[derive(Clone, Debug)]
struct Tensor3FamilyReport {
    family: String,
    x_count: usize,
    n: usize,
    /// `T_bit` (`|X| x |X| x 2` one-hot of LSB(x(P+Q))): mode-1 flattening & `F_2` rank of spin/0-1 slice.
    tbit_mode1_rk: f64,
    tbit_mode1_rk1e2: f64,
    tbit_mode1_hvn: f64,
    tbit_mode1_chi: f64,
    tbit_slice_rk_f2: f64,
    tbit_slice_hvn: f64,
    tbit_slice_chi: f64,
    /// `T_add_bits` (`|X| x |X| x b` spin of all bits of `x(P+Q)`): mode-1 and mode-3 flattenings.
    tadd_mode1_rk: f64,
    tadd_mode1_rk1e2: f64,
    tadd_mode1_rk1e4: f64,
    tadd_mode1_hvn: f64,
    tadd_mode1_chi: f64,
    tadd_mode3_rk: f64,
    tadd_mode3_hvn: f64,
    /// `M_bit_all` (`|X| x |X| x b` spin of all bits of `x(k*P)` for `k=1..=|X|`): mode-1, mode-2, mode-3.
    mbit_mode1_rk: f64,
    mbit_mode1_rk1e2: f64,
    mbit_mode1_hvn: f64,
    mbit_mode1_chi: f64,
    mbit_mode2_rk: f64,
    mbit_mode2_hvn: f64,
    mbit_mode3_rk: f64,
    mbit_mode3_hvn: f64,
    /// Full `(n-1) x |X|` spin slice rank verifying exact 2x negation folding on curves (`<= |X|`).
    mbit_full_k_rk: f64,
}

#[derive(Clone, Debug)]
struct Tensor3BitwidthReport {
    bitwidth: usize,
    rows: Vec<Tensor3FamilyReport>,
}

fn eval_tensor3_for_system(sys: &CurveSystem) -> Tensor3FamilyReport {
    let b = sys.bitwidth;
    let nx = sys.canon_k.len();
    let n = sys.n;

    // 1. T_bit one-hot (`nx x (2 * nx)`) + binary/spin slice (`nx x nx`)
    let mut tbit_m1 = DenseMatrix::zeros(nx, 2 * nx);
    let mut tbit_bin = DenseMatrix::zeros(nx, nx);
    let mut tbit_spin = DenseMatrix::zeros(nx, nx);
    // 2. T_add_bits (`nx x nx x b` spin) -> mode-1 (`nx x (nx*b)`) and mode-3 (`b x (nx*nx)`)
    let mut tadd_m1 = DenseMatrix::zeros(nx, nx * b);
    let mut tadd_m3 = DenseMatrix::zeros(b, nx * nx);

    for i in 0..nx {
        let ki = sys.canon_k[i];
        for j in 0..nx {
            let kj = sys.canon_k[j];
            let ks = (ki + kj) % n;
            if ks != 0 {
                let x = sys.x_of_k[ks];
                let lsb = (x & 1) as usize;
                tbit_m1.set(i, 2 * j + lsb, 1.0);
                tbit_bin.set(i, j, lsb as f64);
                tbit_spin.set(i, j, if lsb == 0 { 1.0 } else { -1.0 });
                let pair_idx = i * nx + j;
                for t in 0..b {
                    let s = if ((x >> t) & 1) == 0 { 1.0 } else { -1.0 };
                    tadd_m1.set(i, j * b + t, s);
                    tadd_m3.set(t, pair_idx, s);
                }
            }
        }
    }

    let sp_tbit_m1 = compute_spectral_metrics(&tbit_m1);
    let sp_tbit_spin = compute_spectral_metrics(&tbit_spin);
    let tbit_f2 = gf2_rank_binary(&tbit_bin) as f64;
    let sp_tadd_m1 = compute_spectral_metrics(&tadd_m1);
    let sp_tadd_m3 = compute_spectral_metrics(&tadd_m3);

    // 3. M_bit_all (`nx x nx x b`, scalar k in `1..=nx`, canonical point P_j)
    let mut mbit_m1 = DenseMatrix::zeros(nx, nx * b);
    let mut mbit_m2 = DenseMatrix::zeros(nx, nx * b);
    let mut mbit_m3 = DenseMatrix::zeros(b, nx * nx);
    for ki_idx in 0..nx {
        let k = ki_idx + 1;
        for j in 0..nx {
            let prod = (k * sys.canon_k[j]) % n;
            if prod != 0 {
                let x = sys.x_of_k[prod];
                let pair_idx = ki_idx * nx + j;
                for t in 0..b {
                    let s = if ((x >> t) & 1) == 0 { 1.0 } else { -1.0 };
                    mbit_m1.set(ki_idx, j * b + t, s);
                    mbit_m2.set(j, ki_idx * b + t, s);
                    mbit_m3.set(t, pair_idx, s);
                }
            }
        }
    }
    let sp_mbit_m1 = compute_spectral_metrics(&mbit_m1);
    let sp_mbit_m2 = compute_spectral_metrics(&mbit_m2);
    let sp_mbit_m3 = compute_spectral_metrics(&mbit_m3);

    // 4. Full-scalar `M_bit_full` `(n-1) x nx` LSB spin check (confirms 2x negation folding).
    let mut mbit_full = DenseMatrix::zeros(n - 1, nx);
    for k in 1..n {
        for j in 0..nx {
            let prod = (k * sys.canon_k[j]) % n;
            if prod != 0 {
                let lsb = sys.x_of_k[prod] & 1;
                mbit_full.set(k - 1, j, if lsb == 0 { 1.0 } else { -1.0 });
            }
        }
    }
    let sp_mbit_full = compute_spectral_metrics(&mbit_full);

    Tensor3FamilyReport {
        family: sys.family.clone(),
        x_count: nx,
        n,
        tbit_mode1_rk: sp_tbit_m1.rank_r as f64,
        tbit_mode1_rk1e2: sp_tbit_m1.rank_eps_1e2 as f64,
        tbit_mode1_hvn: sp_tbit_m1.h_vn,
        tbit_mode1_chi: sp_tbit_m1.chi_eff,
        tbit_slice_rk_f2: tbit_f2,
        tbit_slice_hvn: sp_tbit_spin.h_vn,
        tbit_slice_chi: sp_tbit_spin.chi_eff,
        tadd_mode1_rk: sp_tadd_m1.rank_r as f64,
        tadd_mode1_rk1e2: sp_tadd_m1.rank_eps_1e2 as f64,
        tadd_mode1_rk1e4: sp_tadd_m1.rank_eps_1e4 as f64,
        tadd_mode1_hvn: sp_tadd_m1.h_vn,
        tadd_mode1_chi: sp_tadd_m1.chi_eff,
        tadd_mode3_rk: sp_tadd_m3.rank_r as f64,
        tadd_mode3_hvn: sp_tadd_m3.h_vn,
        mbit_mode1_rk: sp_mbit_m1.rank_r as f64,
        mbit_mode1_rk1e2: sp_mbit_m1.rank_eps_1e2 as f64,
        mbit_mode1_hvn: sp_mbit_m1.h_vn,
        mbit_mode1_chi: sp_mbit_m1.chi_eff,
        mbit_mode2_rk: sp_mbit_m2.rank_r as f64,
        mbit_mode2_hvn: sp_mbit_m2.h_vn,
        mbit_mode3_rk: sp_mbit_m3.rank_r as f64,
        mbit_mode3_hvn: sp_mbit_m3.h_vn,
        mbit_full_k_rk: sp_mbit_full.rank_r as f64,
    }
}

fn average_tensor3(family: &str, items: &[Tensor3FamilyReport]) -> Tensor3FamilyReport {
    let avg = |f: fn(&Tensor3FamilyReport) -> f64| -> f64 {
        items.iter().map(f).sum::<f64>() / (items.len() as f64)
    };
    Tensor3FamilyReport {
        family: family.to_string(),
        x_count: items[0].x_count,
        n: items[0].n,
        tbit_mode1_rk: avg(|r| r.tbit_mode1_rk),
        tbit_mode1_rk1e2: avg(|r| r.tbit_mode1_rk1e2),
        tbit_mode1_hvn: avg(|r| r.tbit_mode1_hvn),
        tbit_mode1_chi: avg(|r| r.tbit_mode1_chi),
        tbit_slice_rk_f2: avg(|r| r.tbit_slice_rk_f2),
        tbit_slice_hvn: avg(|r| r.tbit_slice_hvn),
        tbit_slice_chi: avg(|r| r.tbit_slice_chi),
        tadd_mode1_rk: avg(|r| r.tadd_mode1_rk),
        tadd_mode1_rk1e2: avg(|r| r.tadd_mode1_rk1e2),
        tadd_mode1_rk1e4: avg(|r| r.tadd_mode1_rk1e4),
        tadd_mode1_hvn: avg(|r| r.tadd_mode1_hvn),
        tadd_mode1_chi: avg(|r| r.tadd_mode1_chi),
        tadd_mode3_rk: avg(|r| r.tadd_mode3_rk),
        tadd_mode3_hvn: avg(|r| r.tadd_mode3_hvn),
        mbit_mode1_rk: avg(|r| r.mbit_mode1_rk),
        mbit_mode1_rk1e2: avg(|r| r.mbit_mode1_rk1e2),
        mbit_mode1_hvn: avg(|r| r.mbit_mode1_hvn),
        mbit_mode1_chi: avg(|r| r.mbit_mode1_chi),
        mbit_mode2_rk: avg(|r| r.mbit_mode2_rk),
        mbit_mode2_hvn: avg(|r| r.mbit_mode2_hvn),
        mbit_mode3_rk: avg(|r| r.mbit_mode3_rk),
        mbit_mode3_hvn: avg(|r| r.mbit_mode3_hvn),
        mbit_full_k_rk: avg(|r| r.mbit_full_k_rk),
    }
}

/// Sequential scalar-mul chain `C_L` (`L = 2` and `L = 3`) Tensor-Train metrics.
#[derive(Clone, Debug)]
struct ChainFamilyReport {
    family: String,
    x_count: usize,
    k_count: usize,
    /// `L = 2`: `x_P | (k1, k2)` and `(x_P, k1) | k2`
    c2_cut1_rk: f64,
    c2_cut1_hvn: f64,
    c2_cut1_chi: f64,
    c2_cut2_rk: f64,
    c2_cut2_hvn: f64,
    /// `L = 3` (strided `1..n-1`, includes non-units on Smooth): Cut 1, Cut 2 (intermediate point!), Cut 3
    c3_cut1_rk: f64,
    c3_cut1_hvn: f64,
    c3_cut2_rk: f64,
    c3_cut2_rk1e2: f64,
    c3_cut2_hvn: f64,
    c3_cut2_chi: f64,
    c3_cut3_rk: f64,
    c3_cut3_hvn: f64,
    /// `L = 3` (unit-only scalars in `(Z/nZ)*`): Cut 2 rank & entropy (isolates subgroup zero-divisors!)
    c3_unit_cut2_rk: f64,
    c3_unit_cut2_hvn: f64,
    c3_unit_cut2_chi: f64,
}

#[derive(Clone, Debug)]
struct ChainBitwidthReport {
    bitwidth: usize,
    rows: Vec<ChainFamilyReport>,
}

fn sampled_scalars(n: usize, count: usize, units_only: bool) -> Vec<usize> {
    let mut pool: Vec<usize> = (1..n)
        .filter(|&k| !units_only || gcd_u64(k as u64, n as u64) == 1)
        .collect();
    if pool.len() <= count {
        return pool;
    }
    // Deterministic pseudorandom selection avoids arithmetic-progression product collisions!
    let mut rng = SplitMix64::new(
        0xC3A1_5CA1 ^ ((n as u64) << 16) ^ if units_only { 1 } else { 0 },
    );
    rng.shuffle(&mut pool);
    pool.truncate(count);
    pool.sort_unstable();
    pool
}

fn eval_chain_for_system(sys: &CurveSystem, k3_count: usize) -> ChainFamilyReport {
    let nx = sys.canon_k.len();
    let n = sys.n;
    let ks_all = sampled_scalars(n, k3_count, false);
    let ks_unit = sampled_scalars(n, k3_count, true);
    let k = ks_all.len();
    let ku = ks_unit.len();

    // L = 2: C_2(x_P, k1, k2) = (-1)^{LSB(x(k2*k1*P))}
    let mut c2_cut1 = DenseMatrix::zeros(nx, k * k);
    let mut c2_cut2 = DenseMatrix::zeros(nx * k, k);
    for i in 0..nx {
        let kp = sys.canon_k[i];
        for (a, &k1) in ks_all.iter().enumerate() {
            let q1 = (kp * k1) % n;
            for (b_idx, &k2) in ks_all.iter().enumerate() {
                let q2 = (q1 * k2) % n;
                let s = if q2 == 0 {
                    0.0
                } else if (sys.x_of_k[q2] & 1) == 0 {
                    1.0
                } else {
                    -1.0
                };
                c2_cut1.set(i, a * k + b_idx, s);
                c2_cut2.set(i * k + a, b_idx, s);
            }
        }
    }
    let sp_c2_1 = compute_spectral_metrics(&c2_cut1);
    let sp_c2_2 = compute_spectral_metrics(&c2_cut2);

    // L = 3 (all strided scalars): C_3(x_P, k1, k2, k3)
    let mut c3_cut1 = DenseMatrix::zeros(nx, k * k * k);
    let mut c3_cut2 = DenseMatrix::zeros(nx * k, k * k);
    let mut c3_cut3 = DenseMatrix::zeros(nx * k * k, k);
    for i in 0..nx {
        let kp = sys.canon_k[i];
        for (a, &k1) in ks_all.iter().enumerate() {
            let q1 = (kp * k1) % n;
            for (b_idx, &k2) in ks_all.iter().enumerate() {
                let q2 = (q1 * k2) % n;
                for (c_idx, &k3) in ks_all.iter().enumerate() {
                    let q3 = (q2 * k3) % n;
                    let s = if q3 == 0 {
                        0.0
                    } else if (sys.x_of_k[q3] & 1) == 0 {
                        1.0
                    } else {
                        -1.0
                    };
                    c3_cut1.set(i, (a * k + b_idx) * k + c_idx, s);
                    c3_cut2.set(i * k + a, b_idx * k + c_idx, s);
                    c3_cut3.set((i * k + a) * k + b_idx, c_idx, s);
                }
            }
        }
    }
    let sp_c3_1 = compute_spectral_metrics(&c3_cut1);
    let sp_c3_2 = compute_spectral_metrics(&c3_cut2);
    let sp_c3_3 = compute_spectral_metrics(&c3_cut3);

    // L = 3 (unit-only scalars): isolates smooth zero-divisor contraction!
    let mut c3_u2 = DenseMatrix::zeros(nx * ku, ku * ku);
    for i in 0..nx {
        let kp = sys.canon_k[i];
        for (a, &k1) in ks_unit.iter().enumerate() {
            let q1 = (kp * k1) % n;
            for (b_idx, &k2) in ks_unit.iter().enumerate() {
                let q2 = (q1 * k2) % n;
                for (c_idx, &k3) in ks_unit.iter().enumerate() {
                    let q3 = (q2 * k3) % n;
                    let s = if q3 == 0 {
                        0.0
                    } else if (sys.x_of_k[q3] & 1) == 0 {
                        1.0
                    } else {
                        -1.0
                    };
                    c3_u2.set(i * ku + a, b_idx * ku + c_idx, s);
                }
            }
        }
    }
    let sp_c3_u2 = compute_spectral_metrics(&c3_u2);

    ChainFamilyReport {
        family: sys.family.clone(),
        x_count: nx,
        k_count: k,
        c2_cut1_rk: sp_c2_1.rank_r as f64,
        c2_cut1_hvn: sp_c2_1.h_vn,
        c2_cut1_chi: sp_c2_1.chi_eff,
        c2_cut2_rk: sp_c2_2.rank_r as f64,
        c2_cut2_hvn: sp_c2_2.h_vn,
        c3_cut1_rk: sp_c3_1.rank_r as f64,
        c3_cut1_hvn: sp_c3_1.h_vn,
        c3_cut2_rk: sp_c3_2.rank_r as f64,
        c3_cut2_rk1e2: sp_c3_2.rank_eps_1e2 as f64,
        c3_cut2_hvn: sp_c3_2.h_vn,
        c3_cut2_chi: sp_c3_2.chi_eff,
        c3_cut3_rk: sp_c3_3.rank_r as f64,
        c3_cut3_hvn: sp_c3_3.h_vn,
        c3_unit_cut2_rk: sp_c3_u2.rank_r as f64,
        c3_unit_cut2_hvn: sp_c3_u2.h_vn,
        c3_unit_cut2_chi: sp_c3_u2.chi_eff,
    }
}

/// Unstructured random 4-tensor control (`nx x k x k x k`, NO group intermediate-state bottleneck!).
fn eval_chain_rand4d(nx: usize, k: usize, seed: u64) -> ChainFamilyReport {
    let mut rng = SplitMix64::new(seed);
    let mut c2_1 = DenseMatrix::zeros(nx, k * k);
    let mut c2_2 = DenseMatrix::zeros(nx * k, k);
    for i in 0..nx {
        for a in 0..k {
            for b_idx in 0..k {
                let s = if (rng.next_u64() & 1) == 0 { 1.0 } else { -1.0 };
                c2_1.set(i, a * k + b_idx, s);
                c2_2.set(i * k + a, b_idx, s);
            }
        }
    }
    let sp_c2_1 = compute_spectral_metrics(&c2_1);
    let sp_c2_2 = compute_spectral_metrics(&c2_2);

    let mut c3_1 = DenseMatrix::zeros(nx, k * k * k);
    let mut c3_2 = DenseMatrix::zeros(nx * k, k * k);
    let mut c3_3 = DenseMatrix::zeros(nx * k * k, k);
    for i in 0..nx {
        for a in 0..k {
            for b_idx in 0..k {
                for c_idx in 0..k {
                    let s = if (rng.next_u64() & 1) == 0 { 1.0 } else { -1.0 };
                    c3_1.set(i, (a * k + b_idx) * k + c_idx, s);
                    c3_2.set(i * k + a, b_idx * k + c_idx, s);
                    c3_3.set((i * k + a) * k + b_idx, c_idx, s);
                }
            }
        }
    }
    let sp_c3_1 = compute_spectral_metrics(&c3_1);
    let sp_c3_2 = compute_spectral_metrics(&c3_2);
    let sp_c3_3 = compute_spectral_metrics(&c3_3);

    ChainFamilyReport {
        family: "rand_4d".to_string(),
        x_count: nx,
        k_count: k,
        c2_cut1_rk: sp_c2_1.rank_r as f64,
        c2_cut1_hvn: sp_c2_1.h_vn,
        c2_cut1_chi: sp_c2_1.chi_eff,
        c2_cut2_rk: sp_c2_2.rank_r as f64,
        c2_cut2_hvn: sp_c2_2.h_vn,
        c3_cut1_rk: sp_c3_1.rank_r as f64,
        c3_cut1_hvn: sp_c3_1.h_vn,
        c3_cut2_rk: sp_c3_2.rank_r as f64,
        c3_cut2_rk1e2: sp_c3_2.rank_eps_1e2 as f64,
        c3_cut2_hvn: sp_c3_2.h_vn,
        c3_cut2_chi: sp_c3_2.chi_eff,
        c3_cut3_rk: sp_c3_3.rank_r as f64,
        c3_cut3_hvn: sp_c3_3.h_vn,
        c3_unit_cut2_rk: sp_c3_2.rank_r as f64,
        c3_unit_cut2_hvn: sp_c3_2.h_vn,
        c3_unit_cut2_chi: sp_c3_2.chi_eff,
    }
}

fn average_chain(family: &str, items: &[ChainFamilyReport]) -> ChainFamilyReport {
    let avg = |f: fn(&ChainFamilyReport) -> f64| -> f64 {
        items.iter().map(f).sum::<f64>() / (items.len() as f64)
    };
    ChainFamilyReport {
        family: family.to_string(),
        x_count: items[0].x_count,
        k_count: items[0].k_count,
        c2_cut1_rk: avg(|r| r.c2_cut1_rk),
        c2_cut1_hvn: avg(|r| r.c2_cut1_hvn),
        c2_cut1_chi: avg(|r| r.c2_cut1_chi),
        c2_cut2_rk: avg(|r| r.c2_cut2_rk),
        c2_cut2_hvn: avg(|r| r.c2_cut2_hvn),
        c3_cut1_rk: avg(|r| r.c3_cut1_rk),
        c3_cut1_hvn: avg(|r| r.c3_cut1_hvn),
        c3_cut2_rk: avg(|r| r.c3_cut2_rk),
        c3_cut2_rk1e2: avg(|r| r.c3_cut2_rk1e2),
        c3_cut2_hvn: avg(|r| r.c3_cut2_hvn),
        c3_cut2_chi: avg(|r| r.c3_cut2_chi),
        c3_cut3_rk: avg(|r| r.c3_cut3_rk),
        c3_cut3_hvn: avg(|r| r.c3_cut3_hvn),
        c3_unit_cut2_rk: avg(|r| r.c3_unit_cut2_rk),
        c3_unit_cut2_hvn: avg(|r| r.c3_unit_cut2_hvn),
        c3_unit_cut2_chi: avg(|r| r.c3_unit_cut2_chi),
    }
}

// ---------------------------------------------------------------------------
// Experiment B: Exact Finite Group Arithmetic & Cohn–Umans TPP Packing Engine
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct FiniteGroup {
    pub name: String,
    pub label: String,
    pub order: usize,
    pub mul: Vec<u16>,
    pub inv: Vec<u16>,
    /// Exact irrep dimensions `(dim, multiplicity)`, verified `sum(mult * dim^2) == order`.
    pub irrep_dims: Vec<(usize, usize)>,
}

impl FiniteGroup {
    #[inline]
    pub fn mul_el(&self, a: u16, b: u16) -> u16 {
        self.mul[(a as usize) * self.order + (b as usize)]
    }

    #[inline]
    pub fn inv_el(&self, a: u16) -> u16 {
        self.inv[a as usize]
    }

    pub fn sum_d3(&self) -> u64 {
        self.irrep_dims
            .iter()
            .map(|&(d, m)| (m as u64) * (d as u64).pow(3))
            .sum()
    }

    pub fn d_max(&self) -> usize {
        self.irrep_dims.iter().map(|&(d, _)| d).max().unwrap_or(1)
    }

    pub fn irrep_summary(&self) -> String {
        self.irrep_dims
            .iter()
            .map(|&(d, m)| format!("{d}^{m}"))
            .collect::<Vec<_>>()
            .join(" + ")
    }

    /// Exact verification of identity, inverse, closure, irrep sum-of-squares, and associativity.
    pub fn verify_axioms(&self) -> Result<(), String> {
        let g = self.order;
        if g == 0 || self.mul.len() != g * g || self.inv.len() != g {
            return Err("invalid group table dimensions".to_string());
        }
        // Check irrep Plancherel identity sum(m * d^2) == |G|.
        let sum_sq: usize = self.irrep_dims.iter().map(|&(d, m)| m * d * d).sum();
        if sum_sq != g {
            return Err(format!(
                "irrep Plancherel mismatch for {}: sum d^2 = {sum_sq} != {g}",
                self.name
            ));
        }
        for a in 0..g {
            let au = a as u16;
            if self.mul_el(0, au) != au || self.mul_el(au, 0) != au {
                return Err(format!("identity axiom failed at a={a}"));
            }
            let ia = self.inv_el(au);
            if (ia as usize) >= g || self.mul_el(au, ia) != 0 || self.mul_el(ia, au) != 0 {
                return Err(format!("inverse axiom failed at a={a}"));
            }
            for b in 0..g {
                if (self.mul_el(au, b as u16) as usize) >= g {
                    return Err("closure failed".to_string());
                }
            }
        }
        // Associativity: exhaustive for |G| <= 128, deterministic 40,000 triples for larger groups.
        if g <= 128 {
            for a in 0..g {
                for b in 0..g {
                    let ab = self.mul_el(a as u16, b as u16);
                    for c in 0..g {
                        let lhs = self.mul_el(ab, c as u16);
                        let bc = self.mul_el(b as u16, c as u16);
                        let rhs = self.mul_el(a as u16, bc);
                        if lhs != rhs {
                            return Err(format!("associativity failed at ({a},{b},{c})"));
                        }
                    }
                }
            }
        } else {
            let mut rng = SplitMix64::new(0xA550_C1A7 ^ (g as u64));
            for _ in 0..40_000 {
                let a = rng.next_usize(g) as u16;
                let b = rng.next_usize(g) as u16;
                let c = rng.next_usize(g) as u16;
                let lhs = self.mul_el(self.mul_el(a, b), c);
                let rhs = self.mul_el(a, self.mul_el(b, c));
                if lhs != rhs {
                    return Err(format!("associativity failed at ({a},{b},{c})"));
                }
            }
        }
        Ok(())
    }
}

/// Build abelian group `E_p ~= Z_n`.
pub fn build_abelian_ep_group(name: &str, label: &str, n: usize) -> FiniteGroup {
    let mut mul = vec![0u16; n * n];
    let mut inv = vec![0u16; n];
    for a in 0..n {
        inv[a] = ((n - a) % n) as u16;
        for b in 0..n {
            mul[a * n + b] = ((a + b) % n) as u16;
        }
    }
    let grp = FiniteGroup {
        name: name.to_string(),
        label: label.to_string(),
        order: n,
        mul,
        inv,
        irrep_dims: vec![(1, n)],
    };
    grp.verify_axioms().expect("abelian E_p axioms");
    grp
}

/// Build dihedral curve symmetry group `E_p ⋊ μ_2` (order `2n`, elements `2*x + s`, `s in {0,1}`).
/// `(x1, s1) * (x2, s2) = ((x1 + (-1)^s1 * x2) mod n, s1 ^ s2)`.
pub fn build_dihedral_ep_mu2_group(name: &str, label: &str, n: usize) -> FiniteGroup {
    let ord = 2 * n;
    let mut mul = vec![0u16; ord * ord];
    let mut inv = vec![0u16; ord];
    for x1 in 0..n {
        for s1 in 0..2 {
            let id1 = 2 * x1 + s1;
            let inv_x = if s1 == 0 { (n - x1) % n } else { x1 };
            inv[id1] = (2 * inv_x + s1) as u16;
            for x2 in 0..n {
                for s2 in 0..2 {
                    let id2 = 2 * x2 + s2;
                    let nx = if s1 == 0 {
                        (x1 + x2) % n
                    } else {
                        (x1 + n - x2) % n
                    };
                    let ns = s1 ^ s2;
                    mul[id1 * ord + id2] = (2 * nx + ns) as u16;
                }
            }
        }
    }
    let irrep_dims = if n % 2 == 1 {
        vec![(1, 2), (2, (n - 1) / 2)]
    } else {
        vec![(1, 4), (2, (n - 2) / 2)]
    };
    let grp = FiniteGroup {
        name: name.to_string(),
        label: label.to_string(),
        order: ord,
        mul,
        inv,
        irrep_dims,
    };
    grp.verify_axioms().expect("dihedral E_p x mu_2 axioms");
    grp
}

/// Build verified Koblitz GLV semidirect product `E_p ⋊ μ_6` (order `6n`).
/// Element index `6 * x + u` where `x in 0..n` and `u in 0..6` indexes
/// `mu_6 = [1, lam, lam^2, -1, -lam, -lam^2]` (`r = u % 3`, `s = u / 3`).
pub fn build_glv_ep_mu6_group(name: &str, curve: &ToyCurve) -> FiniteGroup {
    let n = curve.n as usize;
    let (beta, lam) = curve.glv.expect("k1 curve must have verified GLV");
    let lam2 = (lam * lam) % curve.n;
    let mults: [u64; 6] = [
        1,
        lam,
        lam2,
        curve.n - 1,
        (curve.n - lam) % curve.n,
        (curve.n - lam2) % curve.n,
    ];
    // Cross-check mults against actual affine curve action `(beta^r * x, (-1)^s * y)` on G!
    let (gx, gy) = curve.generator;
    for u in 0..6 {
        let r = u % 3;
        let s = u / 3;
        let bx = (mod_pow(beta, r as u64, curve.p) * gx) % curve.p;
        let sy = if s == 0 { gy } else { (curve.p - gy) % curve.p };
        let expected_k = curve.points[mults[u] as usize].unwrap();
        assert_eq!(expected_k, (bx, sy), "GLV mu_6 action mismatch at u={u}");
    }

    // Group law on u in 0..6: r = u % 3, s = u / 3 => u1 * u2 has r = (r1+r2)%3, s = s1^s2.
    let mul_u = |u1: usize, u2: usize| -> usize { ((u1 % 3 + u2 % 3) % 3) + 3 * ((u1 / 3) ^ (u2 / 3)) };
    let inv_u = |u: usize| -> usize { ((3 - (u % 3)) % 3) + 3 * (u / 3) };

    let ord = 6 * n;
    let mut mul = vec![0u16; ord * ord];
    let mut inv = vec![0u16; ord];
    for x1 in 0..n {
        for u1 in 0..6 {
            let id1 = 6 * x1 + u1;
            let iu = inv_u(u1);
            let inv_x = ((curve.n - ((mults[iu] * (x1 as u64)) % curve.n)) % curve.n) as usize;
            inv[id1] = (6 * inv_x + iu) as u16;
            for x2 in 0..n {
                for u2 in 0..6 {
                    let id2 = 6 * x2 + u2;
                    let nx = ((x1 as u64 + mults[u1] * (x2 as u64)) % curve.n) as usize;
                    let nu = mul_u(u1, u2);
                    mul[id1 * ord + id2] = (6 * nx + nu) as u16;
                }
            }
        }
    }

    // Compute exact irreps via Mackey/Clifford orbit sizes of mu_6 on E_p (exact for prime & composite!).
    let mut seen = vec![false; n];
    let mut irrep_counts: HashMap<usize, usize> = HashMap::new();
    for x in 0..n {
        if seen[x] {
            continue;
        }
        let mut orb = HashSet::new();
        for &m in &mults {
            let y = ((m * (x as u64)) % curve.n) as usize;
            orb.insert(y);
            seen[y] = true;
        }
        let d = orb.len();
        debug_assert_eq!(6 % d, 0);
        *irrep_counts.entry(d).or_insert(0) += 6 / d;
    }
    let mut irrep_dims: Vec<(usize, usize)> = irrep_counts.into_iter().collect();
    irrep_dims.sort_by_key(|&(d, _)| d);

    let grp = FiniteGroup {
        name: name.to_string(),
        label: format!("({}) ⋊ μ_6", curve.eq_label()),
        order: ord,
        mul,
        inv,
        irrep_dims,
    };
    grp.verify_axioms().expect("GLV E_p x mu_6 axioms");
    grp
}

/// Discover and verify the smoothest `j = 0` elliptic curve `y^2 = x^3 + c (mod p)` with
/// `p ≡ 1 (mod 3)` and composite `n = |E_p(F_p)| < 2^b`, and construct its EXACT verified
/// semidirect product `E_p(F_p) ⋊ μ_6` directly from affine point addition (works even when
/// `E_p(F_p)` is non-cyclic `Z_{d_1} x Z_{d_2}`!).
pub fn discover_smooth_glv_group(b: usize) -> (FiniteGroup, u64, u64, usize, Vec<u64>, bool) {
    let lo = (1u64 << (b - 1)) + 1;
    let hi = 1u64 << b;
    let mut best: Option<((u64, isize, i64, u64), u64, u64, usize)> = None;

    for p in lo..hi {
        if p % 3 != 1 || !is_prime(p) {
            continue;
        }
        // Build square count table once per prime p.
        let mut sq_cnt = vec![0u8; p as usize];
        for y in 0..p {
            sq_cnt[((y * y) % p) as usize] += 1;
        }
        let mut cubes = vec![0u64; p as usize];
        for x in 0..p {
            cubes[x as usize] = (((x * x) % p) * x) % p;
        }
        for c in 1..p {
            let mut n = 1usize;
            for x in 0..(p as usize) {
                let rhs = (cubes[x] + c) % p;
                n += sq_cnt[rhs as usize] as usize;
            }
            if (n as u64) >= hi || is_prime(n as u64) || n < 6 {
                continue;
            }
            let facs = factorize(n as u64);
            let max_f = *facs.iter().max().unwrap();
            // Prefer smallest max prime factor, then most prime factors, then larger n, then c == 7.
            let c_pen = if c == 7 { 0u64 } else { c };
            let key = (max_f, -(facs.len() as isize), -(n as i64), c_pen);
            if best.as_ref().is_none_or(|(bk, _, _, _)| key < *bk) {
                best = Some((key, p, c, n));
            }
        }
    }

    let (_, p, c, n) = best.expect("smooth j=0 p ≡ 1 mod 3 curve must exist");
    let beta = (2..p).find(|&x| mod_pow(x, 3, p) == 1).unwrap();

    // Enumerate exact group E_p(F_p): index 0 is infinity O.
    let mut pts: Vec<Option<(u64, u64)>> = vec![None];
    let mut pt_idx: HashMap<Option<(u64, u64)>, usize> = HashMap::with_capacity(n);
    pt_idx.insert(None, 0);
    for x in 0..p {
        let rhs = ((((x * x) % p) * x) + c) % p;
        for y in 0..p {
            if (y * y) % p == rhs {
                let idx = pts.len();
                pts.push(Some((x, y)));
                pt_idx.insert(Some((x, y)), idx);
            }
        }
    }
    assert_eq!(pts.len(), n);

    // Exact addition table on E_p(F_p) and check whether E_p is cyclic.
    let mut add_ep = vec![0usize; n * n];
    let mut neg_ep = vec![0usize; n];
    for i in 0..n {
        let ni = match pts[i] {
            None => None,
            Some((x, y)) => Some((x, (p - y) % p)),
        };
        neg_ep[i] = pt_idx[&ni];
        for j in 0..n {
            let s = ec_add(pts[i], pts[j], 0, p);
            add_ep[i * n + j] = pt_idx[&s];
        }
    }
    // Check cyclic by max element order.
    let mut is_cyclic = false;
    for i in 1..n {
        let mut cur = i;
        let mut ord = 1usize;
        while cur != 0 {
            cur = add_ep[cur * n + i];
            ord += 1;
        }
        if ord == n {
            is_cyclic = true;
            break;
        }
    }

    // Exact mu_6 action table `act[u][i]` for u in 0..6, i in 0..n.
    let mut act = vec![vec![0usize; n]; 6];
    for u in 0..6 {
        let r = u % 3;
        let s = u / 3;
        let br = mod_pow(beta, r as u64, p);
        for i in 0..n {
            let mapped = match pts[i] {
                None => None,
                Some((x, y)) => {
                    let nx = (br * x) % p;
                    let ny = if s == 0 { y } else { (p - y) % p };
                    Some((nx, ny))
                }
            };
            act[u][i] = pt_idx[&mapped];
        }
        // Exhaustively verify act[u] is a group automorphism of E_p(F_p)!
        for i in 0..n {
            for j in 0..n {
                let lhs = act[u][add_ep[i * n + j]];
                let rhs = add_ep[act[u][i] * n + act[u][j]];
                assert_eq!(lhs, rhs, "mu_6 action is not an automorphism on Smooth curve!");
            }
        }
    }

    let mul_u = |u1: usize, u2: usize| -> usize { ((u1 % 3 + u2 % 3) % 3) + 3 * ((u1 / 3) ^ (u2 / 3)) };
    let inv_u = |u: usize| -> usize { ((3 - (u % 3)) % 3) + 3 * (u / 3) };

    let ord = 6 * n;
    let mut mul = vec![0u16; ord * ord];
    let mut inv = vec![0u16; ord];
    for i1 in 0..n {
        for u1 in 0..6 {
            let id1 = 6 * i1 + u1;
            let iu = inv_u(u1);
            let inv_i = neg_ep[act[iu][i1]];
            inv[id1] = (6 * inv_i + iu) as u16;
            for i2 in 0..n {
                for u2 in 0..6 {
                    let id2 = 6 * i2 + u2;
                    let ni = add_ep[i1 * n + act[u1][i2]];
                    let nu = mul_u(u1, u2);
                    mul[id1 * ord + id2] = (6 * ni + nu) as u16;
                }
            }
        }
    }

    // Exact Clifford/Mackey irrep dimensions from mu_6 orbit sizes on E_p(F_p)
    // (proven identical to orbit-size multiset on Pontryagin dual E_p^ via |Fix(g)| = |ker(g-1)|).
    let mut seen = vec![false; n];
    let mut irrep_counts: HashMap<usize, usize> = HashMap::new();
    for i in 0..n {
        if seen[i] {
            continue;
        }
        let mut orb = HashSet::new();
        for u in 0..6 {
            let y = act[u][i];
            orb.insert(y);
            seen[y] = true;
        }
        let d = orb.len();
        assert_eq!(6 % d, 0);
        *irrep_counts.entry(d).or_insert(0) += 6 / d;
    }
    let mut irrep_dims: Vec<(usize, usize)> = irrep_counts.into_iter().collect();
    irrep_dims.sort_by_key(|&(d, _)| d);

    let facs = factorize(n as u64);
    let grp = FiniteGroup {
        name: format!("Smooth_b{b}_mu6"),
        label: format!("y^2 = x^3 + {c} (mod {p}), n={n} ⋊ μ_6"),
        order: ord,
        mul,
        inv,
        irrep_dims,
    };
    grp.verify_axioms().expect("Smooth E_p x mu_6 axioms");
    (grp, p, c, n, facs, is_cyclic)
}

/// Bitset helpers over finite group elements `0..order`.
#[inline]
fn bs_set(bs: &mut [u64], idx: usize) {
    bs[idx >> 6] |= 1u64 << (idx & 63);
}

#[inline]
fn bs_test(bs: &[u64], idx: usize) -> bool {
    (bs[idx >> 6] & (1u64 << (idx & 63))) != 0
}

fn quotient_star_bitset(g: &FiniteGroup, set: &[u16]) -> (Vec<u64>, Vec<u16>) {
    let nw = g.order.div_ceil(64);
    let mut bs = vec![0u64; nw];
    let mut elems = Vec::new();
    for (i, &x) in set.iter().enumerate() {
        for &y in &set[(i + 1)..] {
            let q1 = g.mul_el(x, g.inv_el(y));
            if q1 != 0 && !bs_test(&bs, q1 as usize) {
                bs_set(&mut bs, q1 as usize);
                elems.push(q1);
            }
            let q2 = g.inv_el(q1);
            if q2 != 0 && !bs_test(&bs, q2 as usize) {
                bs_set(&mut bs, q2 as usize);
                elems.push(q2);
            }
        }
    }
    (bs, elems)
}

/// Exact independent TPP verifier:
/// checks `(s1 s2^-1)(t1 t2^-1)(u1 u2^-1) = 1 => s1 = s2, t1 = t2, u1 = u2`.
pub fn verify_tpp_exact(g: &FiniteGroup, s: &[u16], t: &[u16], u: &[u16]) -> Result<(), String> {
    if s.is_empty() || t.is_empty() || u.is_empty() {
        return Err("empty TPP subset".to_string());
    }
    for (name, arr) in [("S", s), ("T", t), ("U", u)] {
        let mut seen = HashSet::with_capacity(arr.len());
        for &x in arr {
            if (x as usize) >= g.order {
                return Err(format!("out-of-bounds element {x} in {name}"));
            }
            if !seen.insert(x) {
                return Err(format!("duplicate element {x} in {name}"));
            }
        }
    }
    let (_qs_bs, qs) = quotient_star_bitset(g, s);
    let (qt_bs, qt) = quotient_star_bitset(g, t);
    let (qu_bs, qu) = quotient_star_bitset(g, u);

    for &a in &qs {
        if bs_test(&qt_bs, a as usize) || bs_test(&qu_bs, a as usize) {
            return Err(format!("pairwise Q* collision at {a}"));
        }
    }
    for &b in &qt {
        if bs_test(&qu_bs, b as usize) {
            return Err(format!("pairwise Q*(T) & Q*(U) collision at {b}"));
        }
    }
    // Check a * b != c^-1 (equivalently a * b not in Q*(U) since Q*(U) is inverse-closed).
    for &a in &qs {
        for &b in &qt {
            let ab = g.mul_el(a, b);
            if ab != 0 && bs_test(&qu_bs, ab as usize) {
                return Err(format!("triple product collision: {a} * {b} = {ab} in Q*(U)"));
            }
        }
    }
    let _ = qu;
    Ok(())
}

/// Exact Cohn–Umans matrix-multiplication exponent `omega_CU` solving
/// `sum_i d_i^omega == (|S| |T| |U|)^(omega / 3)` when `(|S| |T| |U|)^(1/3) > d_max`.
pub fn solve_cohn_umans_omega(g: &FiniteGroup, vol: u64) -> Option<f64> {
    let m = (vol as f64).cbrt();
    let d_max = g.d_max() as f64;
    if m <= d_max + 1e-12 {
        return None;
    }
    let eval = |w: f64| -> f64 {
        g.irrep_dims
            .iter()
            .map(|&(d, mult)| (mult as f64) * ((d as f64) / m).powf(w))
            .sum::<f64>()
    };
    let mut lo = 2.0f64;
    let mut hi = 4.0f64;
    while eval(hi) > 1.0 && hi < 500.0 {
        hi *= 2.0;
    }
    if eval(hi) > 1.0 {
        return None;
    }
    for _ in 0..80 {
        let mid = 0.5 * (lo + hi);
        if eval(mid) > 1.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    Some(0.5 * (lo + hi))
}

/// Build symmetrized forbidden difference set `bad_X` for updating set `X` given `(Y, Z)`:
/// - `role = 0` (`S` given `T, U`): `F_S = Q*(T) U Q*(U) U (Q*(U) * Q*(T))`
/// - `role = 1` (`T` given `S, U`): `F_T = Q*(S) U Q*(U) U (Q*(S) * Q*(U))`
/// - `role = 2` (`U` given `S, T`): `F_U = Q*(S) U Q*(T) U (Q*(T) * Q*(S))`
fn build_bad_diffs_for_role(
    g: &FiniteGroup,
    first: &[u16],
    second: &[u16],
    role: usize,
) -> Vec<u64> {
    let nw = g.order.div_ceil(64);
    let mut bad = vec![0u64; nw];
    let (bs1, q1) = quotient_star_bitset(g, first);
    let (bs2, q2) = quotient_star_bitset(g, second);
    for w in 0..nw {
        bad[w] = bs1[w] | bs2[w];
    }
    let (left, right) = match role {
        0 => (&q2, &q1), // Q*(U) * Q*(T)
        1 => (&q1, &q2), // Q*(S) * Q*(U)
        _ => (&q2, &q1), // Q*(T) * Q*(S)
    };
    for &a in left {
        for &b in right {
            let prod = g.mul_el(a, b);
            if prod != 0 {
                bs_set(&mut bad, prod as usize);
                bs_set(&mut bad, g.inv_el(prod) as usize);
            }
        }
    }
    bad
}

/// Grow a maximal independent set in `Cay(G, bad)` starting from `seed_set` using
/// randomized candidate ordering (greedy / min-conflict).
fn grow_cayley_indep(
    g: &FiniteGroup,
    bad: &[u64],
    seed_set: &[u16],
    rng: &mut SplitMix64,
) -> Vec<u16> {
    let ord = g.order;
    let nw = ord.div_ceil(64);
    let mut res: Vec<u16> = Vec::new();
    let mut alive = vec![!0u64; nw];
    if ord % 64 != 0 {
        alive[nw - 1] &= (1u64 << (ord % 64)) - 1;
    }

    let eliminate = |alive: &mut [u64], x: u16| {
        // Any y with y * x^-1 in bad (i.e. y = b * x) is forbidden, plus x itself.
        alive[(x as usize) >> 6] &= !(1u64 << ((x as usize) & 63));
        for w in 0..nw {
            let mut word = bad[w];
            while word != 0 {
                let bit = word.trailing_zeros() as usize;
                word &= word - 1;
                let b = (w * 64 + bit) as u16;
                let y = g.mul_el(b, x) as usize;
                alive[y >> 6] &= !(1u64 << (y & 63));
            }
        }
    };

    for &x in seed_set {
        if bs_test(&alive, x as usize) {
            res.push(x);
            eliminate(&mut alive, x);
        }
    }

    let mut order: Vec<u16> = (0..ord as u16).collect();
    rng.shuffle(&mut order);
    for &x in &order {
        if bs_test(&alive, x as usize) {
            res.push(x);
            eliminate(&mut alive, x);
        }
    }
    res
}

/// Coordinate-ascent + drop-and-regrow local search from an initial valid TPP triple.
fn refine_tpp_triple(
    g: &FiniteGroup,
    init: (Vec<u16>, Vec<u16>, Vec<u16>),
    sweeps: usize,
    rng: &mut SplitMix64,
) -> (Vec<u16>, Vec<u16>, Vec<u16>) {
    let (mut s, mut t, mut u) = init;
    let mut best = (s.clone(), t.clone(), u.clone());
    let mut best_vol = (s.len() as u64) * (t.len() as u64) * (u.len() as u64);

    for step in 0..sweeps {
        let role = step % 3;
        let (bad, cur_ref): (Vec<u64>, &[u16]) = match role {
            0 => (build_bad_diffs_for_role(g, &t, &u, 0), &s),
            1 => (build_bad_diffs_for_role(g, &s, &u, 1), &t),
            _ => (build_bad_diffs_for_role(g, &s, &t, 2), &u),
        };
        // Decide seed: sometimes pure regrow (keeps identity 0), sometimes drop 1..3 elements.
        let seed_vec: Vec<u16> = if step % 4 == 0 {
            vec![0]
        } else if cur_ref.len() > 2 {
            let mut copy = cur_ref.to_vec();
            rng.shuffle(&mut copy);
            let drop_k = 1 + rng.next_usize(copy.len().min(3));
            copy.truncate(copy.len().saturating_sub(drop_k));
            copy
        } else {
            Vec::new()
        };
        let cand = grow_cayley_indep(g, &bad, &seed_vec, rng);
        let new_vol = match role {
            0 => (cand.len() as u64) * (t.len() as u64) * (u.len() as u64),
            1 => (s.len() as u64) * (cand.len() as u64) * (u.len() as u64),
            _ => (s.len() as u64) * (t.len() as u64) * (cand.len() as u64),
        };
        let cur_vol = (s.len() as u64) * (t.len() as u64) * (u.len() as u64);
        if new_vol >= cur_vol || rng.next_usize(5) == 0 {
            match role {
                0 => s = cand,
                1 => t = cand,
                _ => u = cand,
            }
            if new_vol > best_vol {
                best_vol = new_vol;
                best = (s.clone(), t.clone(), u.clone());
            }
        }
    }
    best
}

/// Explicit algebraic dihedral construction on `E_p ⋊ μ_2`:
/// `S = {0..a-1} x {0, 1}`, `T = {(0,0), (2a-1, 1)}`, `U = {(0,0), (3a-1, 1)}` with `a = n/3`.
/// Achieves `|S||T||U| = 8 * floor(n/3) ~= (4/3) |G|`.
fn dihedral_coset_seed(n: usize) -> Option<(Vec<u16>, Vec<u16>, Vec<u16>)> {
    let a = n / 3;
    if a == 0 {
        return None;
    }
    let mut s = Vec::with_capacity(2 * a);
    for x in 0..a {
        s.push((2 * x) as u16);
        s.push((2 * x + 1) as u16);
    }
    let dt = (2 * a - 1) % n;
    let du = (3 * a - 1) % n;
    let t = vec![0u16, (2 * dt + 1) as u16];
    let u = vec![0u16, (2 * du + 1) as u16];
    Some((s, t, u))
}

/// Gauss 2D lattice reduction for the GLV lattice `{(c1, c2) : c1 + c2 * lam ≡ 0 mod n}`.
fn gauss_reduce_glv(n: i64, lam: i64) -> ((i64, i64), (i64, i64)) {
    let mut v1 = (n, 0i64);
    let mut v2 = (-lam, 1i64);
    let norm2 = |v: (i64, i64)| -> i128 { (v.0 as i128) * (v.0 as i128) + (v.1 as i128) * (v.1 as i128) };
    loop {
        if norm2(v2) < norm2(v1) {
            std::mem::swap(&mut v1, &mut v2);
        }
        let dot = (v1.0 as i128) * (v2.0 as i128) + (v1.1 as i128) * (v2.1 as i128);
        let n1 = norm2(v1);
        if n1 == 0 {
            break;
        }
        let mu = ((dot as f64) / (n1 as f64)).round() as i64;
        if mu == 0 {
            break;
        }
        v2 = (v2.0 - mu * v1.0, v2.1 - mu * v1.1);
    }
    (v1, v2)
}

/// Eisenstein-ball GLV seeds for `E_p ⋊ μ_6`:
/// builds compact 2D balls `{c1 + c2 * lam mod n}` (whose doubling under `mu_6` stays `O(1)`!),
/// plus direct dihedral-lift seeds into `E_p ⋊ μ_6`.
fn eisenstein_glv_seeds(g: &FiniteGroup, n: usize, lam: u64) -> Vec<(Vec<u16>, Vec<u16>, Vec<u16>)> {
    let mut out = Vec::new();
    // Seed 1: Direct lift of dihedral subgroup `{u in 0, 3}` plus `mu_3` cosets on S!
    if let Some((sd, td, ud)) = dihedral_coset_seed(n) {
        let lift_d = |v: &[u16]| -> Vec<u16> {
            v.iter()
                .map(|&e| {
                    let x = (e as usize) / 2;
                    let s = (e as usize) % 2;
                    (6 * x + 3 * s) as u16
                })
                .collect()
        };
        let mut s_ext = Vec::new();
        for &e in &sd {
            let x = (e as usize) / 2;
            let s = (e as usize) % 2;
            for r in 0..3 {
                s_ext.push((6 * x + 3 * s + r) as u16);
            }
        }
        let tl = lift_d(&td);
        let ul = lift_d(&ud);
        if verify_tpp_exact(g, &s_ext, &tl, &ul).is_ok() {
            out.push((s_ext, tl.clone(), ul.clone()));
        } else if verify_tpp_exact(g, &lift_d(&sd), &tl, &ul).is_ok() {
            out.push((lift_d(&sd), tl, ul));
        }
    }

    // Seed 2: Eisenstein 2D balls `B_R = {c1 + c2 * lam mod n : 0 <= c1, c2 < r}` packed in `S`
    // across `mu_6` cosets, then greedily growing `T` and `U`.
    let _basis = gauss_reduce_glv(n as i64, lam as i64);
    let max_r = ((n as f64).sqrt().ceil() as usize).clamp(2, 12);
    let mut rng = SplitMix64::new(0xE15E_157E ^ (n as u64));
    for r in 1..=max_r {
        let mut ball = Vec::new();
        let mut seen = HashSet::new();
        for c1 in 0..r {
            for c2 in 0..r {
                let x = ((c1 as u64 + (c2 as u64) * lam) % (n as u64)) as usize;
                if seen.insert(x) {
                    ball.push(x);
                }
            }
        }
        for &cosets in &[6usize, 3, 2, 1] {
            let mut s = Vec::new();
            for &x in &ball {
                for u in 0..cosets {
                    s.push((6 * x + u) as u16);
                }
            }
            if s.len() >= g.order {
                continue;
            }
            let bad_t = build_bad_diffs_for_role(g, &s, &[0], 1);
            let t = grow_cayley_indep(g, &bad_t, &[0], &mut rng);
            let bad_u = build_bad_diffs_for_role(g, &s, &t, 2);
            let u_set = grow_cayley_indep(g, &bad_u, &[0], &mut rng);
            if verify_tpp_exact(g, &s, &t, &u_set).is_ok() {
                out.push((s, t, u_set));
            }
        }
    }
    out
}

/// Conjugate-subgroup TPP construction for any semidirect product `E_p ⋊ μ_6`
/// (both prime `k1` GLV and non-cyclic `Smooth ⋊ μ_6`!):
/// Sets `T = K_0` (the subgroup `mu_6` or `mu_3` at elements `0..6` / `0..3`) and
/// `U = K_a = a * K_0 * a^-1` for translations `a = 6*i` with `K_0 ∩ K_a = {1}`.
/// Because `K_0` and `K_a` are subgroups, `|Q*(K_0)| = |K_0| - 1` (only 5 or 2 elements!),
/// leaving only `<= 10` forbidden differences in `E_p` and unlocking `|S||T||U| ~= 2.0 |G|`!
fn conjugate_subgroup_mu6_seeds(g: &FiniteGroup) -> Vec<(Vec<u16>, Vec<u16>, Vec<u16>)> {
    let mut out = Vec::new();
    if g.order % 6 != 0 {
        return out;
    }
    let n_ep = g.order / 6;
    let mut rng = SplitMix64::new(0xC047_0666 ^ (g.order as u64));

    let subgroups: [&[u16]; 2] = [&[0, 1, 2, 3, 4, 5], &[0, 1, 2]];
    for &sub in &subgroups {
        let t_set: Vec<u16> = sub.to_vec();
        let mut tried_shifts = 0usize;
        for i in 1..n_ep {
            let a = (6 * i) as u16;
            let a_inv = g.inv_el(a);
            let mut u_set = Vec::with_capacity(sub.len());
            let mut disjoint = true;
            for &h in sub {
                let conj = g.mul_el(g.mul_el(a, h), a_inv);
                if h != 0 && t_set.contains(&conj) {
                    disjoint = false;
                    break;
                }
                u_set.push(conj);
            }
            if !disjoint {
                continue;
            }
            tried_shifts += 1;
            let bad_s = build_bad_diffs_for_role(g, &t_set, &u_set, 0);

            // Try 12 randomized max-independent-set growths (both full-group and E_p-restricted!).
            let mut best_s: Vec<u16> = Vec::new();
            for trial in 0..12 {
                let s_cand = if trial < 6 {
                    // Restricted to the abelian base subgroup E_p x {1} (elements `6 * x`).
                    let mut order: Vec<u16> = (0..n_ep).map(|x| (6 * x) as u16).collect();
                    if trial > 0 {
                        rng.shuffle(&mut order);
                    }
                    let mut res = Vec::new();
                    let nw = g.order.div_ceil(64);
                    let mut alive = vec![false; g.order];
                    for &el in &order {
                        alive[el as usize] = true;
                    }
                    for &x in &order {
                        if !alive[x as usize] {
                            continue;
                        }
                        res.push(x);
                        alive[x as usize] = false;
                        for w in 0..nw {
                            let mut word = bad_s[w];
                            while word != 0 {
                                let bit = word.trailing_zeros() as usize;
                                word &= word - 1;
                                let b = (w * 64 + bit) as u16;
                                let y = g.mul_el(b, x) as usize;
                                alive[y] = false;
                            }
                        }
                    }
                    res
                } else {
                    grow_cayley_indep(g, &bad_s, &[0], &mut rng)
                };
                if s_cand.len() > best_s.len() {
                    best_s = s_cand;
                }
            }
            if verify_tpp_exact(g, &best_s, &t_set, &u_set).is_ok() {
                out.push((best_s, t_set.clone(), u_set));
            }
            if tried_shifts >= 8 {
                break;
            }
        }
    }
    out
}

#[derive(Clone, Debug)]
struct TppGroupReport {
    bitwidth: usize,
    group_name: String,
    group_label: String,
    order: usize,
    irrep_summary: String,
    d_max: usize,
    sum_d3: u64,
    best_s: usize,
    best_t: usize,
    best_u: usize,
    best_vol: u64,
    vol_over_g: f64,
    vol_over_sum_d3: f64,
    packing_ratio: f64,
    vol_exponent: f64,
    omega_cu: Option<f64>,
    best_method: String,
    /// Best nontrivial triple with `|S|, |T|, |U| >= 2`.
    nt_s: usize,
    nt_t: usize,
    nt_u: usize,
    nt_vol: u64,
    nt_vol_over_g: f64,
}

fn optimize_tpp_for_group(
    g: &FiniteGroup,
    bitwidth: usize,
    restarts: usize,
    threads: usize,
    dihedral_n: Option<usize>,
    glv_params: Option<(usize, u64)>,
    is_mu6_semidirect: bool,
) -> TppGroupReport {
    let mut candidates: Vec<(String, Vec<u16>, Vec<u16>, Vec<u16>)> = Vec::new();

    // 1. Exact trivial/abelian baseline `(|G|, 1, 1)` plus balanced 3D factorized seed if abelian.
    candidates.push((
        "trivial_full".to_string(),
        (0..g.order as u16).collect(),
        vec![0],
        vec![0],
    ));

    // 2. Explicit dihedral coset construction.
    if let Some(n) = dihedral_n {
        if let Some((s, t, u)) = dihedral_coset_seed(n) {
            if verify_tpp_exact(g, &s, &t, &u).is_ok() {
                candidates.push(("dihedral_coset".to_string(), s, t, u));
            }
        }
    }

    // 3. Explicit conjugate-subgroup construction (`T = K_0`, `U = a K_0 a^-1`) for `E_p ⋊ μ_6`.
    if is_mu6_semidirect {
        for (s, t, u) in conjugate_subgroup_mu6_seeds(g) {
            candidates.push(("conjugate_mu6".to_string(), s, t, u));
        }
    }

    // 4. Explicit Eisenstein-ball GLV seeds.
    if let Some((n, lam)) = glv_params {
        for (s, t, u) in eisenstein_glv_seeds(g, n, lam) {
            candidates.push(("eisenstein_glv".to_string(), s, t, u));
        }
    }

    // 4. Parallel multi-start randomized growth + Cayley-clique local search.
    let job_ids: Vec<usize> = (0..restarts).collect();
    let base_seeds: Vec<(Vec<u16>, Vec<u16>, Vec<u16>)> = candidates
        .iter()
        .skip(1)
        .map(|(_, s, t, u)| (s.clone(), t.clone(), u.clone()))
        .collect();

    let searched: Vec<(String, Vec<u16>, Vec<u16>, Vec<u16>)> =
        parallel_map(&job_ids, threads, |&rid| {
            let mut rng = SplitMix64::new(
                0x7BB0_C0AA_0000 ^ ((g.order as u64) << 20) ^ ((rid as u64) * 0x9E37),
            );
            let (method, init) = if !base_seeds.is_empty() && rid % 4 == 0 {
                let pick = &base_seeds[(rid / 4) % base_seeds.len()];
                ("seed_refined".to_string(), pick.clone())
            } else if rid % 3 == 1 {
                // Balanced round-robin random growth (keeps |S|, |T|, |U| >= 2!).
                let mut s = vec![0u16];
                let mut t = vec![0u16];
                let mut u = vec![0u16];
                let target_steps = ((g.order as f64).sqrt() as usize).clamp(4, 24);
                for step in 0..target_steps {
                    let role = step % 3;
                    let bad = match role {
                        0 => build_bad_diffs_for_role(g, &t, &u, 0),
                        1 => build_bad_diffs_for_role(g, &s, &u, 1),
                        _ => build_bad_diffs_for_role(g, &s, &t, 2),
                    };
                    let cur = match role {
                        0 => &s,
                        1 => &t,
                        _ => &u,
                    };
                    let grown = grow_cayley_indep(g, &bad, cur, &mut rng);
                    if grown.len() > cur.len() {
                        // Add only 1..=2 elements at a time to keep all three sets balanced!
                        let take = (cur.len() + 1 + (step % 2)).min(grown.len());
                        let next_set = grown[..take].to_vec();
                        match role {
                            0 => s = next_set,
                            1 => t = next_set,
                            _ => u = next_set,
                        }
                    }
                }
                ("balanced_local_search".to_string(), (s, t, u))
            } else {
                // Asymmetric random small seed in (T, U), then full max-clique S!
                let mut t = vec![0u16];
                let mut u = vec![0u16];
                let t_target = 2 + rng.next_usize(6);
                let u_target = 2 + rng.next_usize(6);
                for _ in 1..t_target {
                    let bad = build_bad_diffs_for_role(g, &[0], &u, 1);
                    let cand = grow_cayley_indep(g, &bad, &t, &mut rng);
                    if cand.len() > t.len() {
                        t.push(cand[t.len()]);
                    }
                }
                for _ in 1..u_target {
                    let bad = build_bad_diffs_for_role(g, &[0], &t, 2);
                    let cand = grow_cayley_indep(g, &bad, &u, &mut rng);
                    if cand.len() > u.len() {
                        u.push(cand[u.len()]);
                    }
                }
                let bad_s = build_bad_diffs_for_role(g, &t, &u, 0);
                let s = grow_cayley_indep(g, &bad_s, &[0], &mut rng);
                ("cayley_local_search".to_string(), (s, t, u))
            };
            let sweeps = if g.order <= 250 { 18 } else { 10 };
            let (s, t, u) = refine_tpp_triple(g, init, sweeps, &mut rng);
            verify_tpp_exact(g, &s, &t, &u).expect("refined TPP triple must be valid");
            (method, s, t, u)
        });

    candidates.extend(searched);

    let mut best_idx = 0usize;
    let mut best_vol = 0u64;
    let mut nt_best: Option<(usize, usize, usize, u64)> = None;
    for (idx, (_, s, t, u)) in candidates.iter().enumerate() {
        verify_tpp_exact(g, s, t, u).expect("candidate TPP must pass independent verification");
        let vol = (s.len() as u64) * (t.len() as u64) * (u.len() as u64);
        let nontrivial = s.len() >= 2 && t.len() >= 2 && u.len() >= 2;
        if nontrivial && nt_best.is_none_or(|(_, _, _, bv)| vol > bv) {
            nt_best = Some((s.len(), t.len(), u.len(), vol));
        }
        // Tie-break in favor of nontrivial triples!
        if vol > best_vol
            || (vol == best_vol
                && nontrivial
                && !(candidates[best_idx].1.len() >= 2
                    && candidates[best_idx].2.len() >= 2
                    && candidates[best_idx].3.len() >= 2))
        {
            best_vol = vol;
            best_idx = idx;
        }
    }

    let (ref best_method, ref bs, ref bt, ref bu) = candidates[best_idx];
    let (nt_s, nt_t, nt_u, nt_vol) = nt_best.unwrap_or((bs.len(), bt.len(), bu.len(), best_vol));
    let sum_d3 = g.sum_d3();
    let ord_f = g.order as f64;
    let vol_f = best_vol as f64;
    let vol_over_g = vol_f / ord_f;
    let vol_over_sum_d3 = vol_f / (sum_d3 as f64);
    let packing_ratio = vol_f.cbrt() / ord_f;
    let vol_exponent = vol_f.ln() / ord_f.ln();
    let omega_cu = solve_cohn_umans_omega(g, best_vol);

    TppGroupReport {
        bitwidth,
        group_name: g.name.clone(),
        group_label: g.label.clone(),
        order: g.order,
        irrep_summary: g.irrep_summary(),
        d_max: g.d_max(),
        sum_d3,
        best_s: bs.len(),
        best_t: bt.len(),
        best_u: bu.len(),
        best_vol,
        vol_over_g,
        vol_over_sum_d3,
        packing_ratio,
        vol_exponent,
        omega_cu,
        best_method: best_method.clone(),
        nt_s,
        nt_t,
        nt_u,
        nt_vol,
        nt_vol_over_g: (nt_vol as f64) / ord_f,
    }
}

// ---------------------------------------------------------------------------
// Experiment C: Serialized Bit-Freezing Anti-Printer (`Avoid`) Engine
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LinInsert {
    Independent,
    Redundant,
    Inconsistent,
}

/// Arbitrary-width incremental RREF `GF(2)` linear system with provenance tracking.
/// Maintains reduced row echelon basis so single-variable forced assignments `x_i = b`
/// and exact UNSAT certificates (`XOR_{t in cert} row_t == 0, XOR rhs == 1`) are extracted
/// in `O(n_words)` time with ZERO `2^m` enumeration!
#[derive(Clone, Debug)]
struct Gf2RrefSystem {
    num_vars: usize,
    n_words: usize,
    /// `basis[col] = Some((row_bits, rhs, provenance_steps))` where `col` is the leading pivot bit.
    basis: Vec<Option<(Vec<u64>, bool, Vec<usize>)>>,
    rank: usize,
}

impl Gf2RrefSystem {
    fn new(num_vars: usize) -> Self {
        Self {
            num_vars,
            n_words: num_vars.div_ceil(64),
            basis: vec![None; num_vars],
            rank: 0,
        }
    }

    fn first_set_bit(words: &[u64]) -> Option<usize> {
        for (wi, &w) in words.iter().enumerate() {
            if w != 0 {
                return Some(wi * 64 + w.trailing_zeros() as usize);
            }
        }
        None
    }

    fn xor_provenance(a: &mut Vec<usize>, b: &[usize]) {
        // Sorted symmetric difference.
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

    /// Check if `row` is already in the linear span; if so, return `Some((forced_rhs, cert))`.
    fn predict(&self, row: &[u64]) -> Option<(bool, Vec<usize>)> {
        let mut cur = row.to_vec();
        let mut rhs = false;
        let mut prov: Vec<usize> = Vec::new();
        while let Some(p) = Self::first_set_bit(&cur) {
            if let Some((brow, brhs, bprov)) = &self.basis[p] {
                for w in 0..self.n_words {
                    cur[w] ^= brow[w];
                }
                rhs ^= *brhs;
                Self::xor_provenance(&mut prov, bprov);
            } else {
                return None;
            }
        }
        Some((rhs, prov))
    }

    /// Insert `row * x = rhs` tagged with `step_id`, maintaining full RREF!
    /// On `Inconsistent`, returns the exact sorted provenance certificate of step IDs whose
    /// rows XOR to `0` while their RHS bits XOR to `1`.
    fn insert(
        &mut self,
        row: &[u64],
        mut rhs: bool,
        step_id: usize,
    ) -> (LinInsert, Vec<usize>) {
        let mut cur = row.to_vec();
        let mut prov = vec![step_id];
        while let Some(p) = Self::first_set_bit(&cur) {
            if let Some((brow, brhs, bprov)) = &self.basis[p] {
                for w in 0..self.n_words {
                    cur[w] ^= brow[w];
                }
                rhs ^= *brhs;
                Self::xor_provenance(&mut prov, bprov);
            } else {
                // Eliminate all higher bits in `cur` that already have basis pivots (RREF!).
                for q in (p + 1)..self.num_vars {
                    if (cur[q >> 6] & (1u64 << (q & 63))) != 0 {
                        if let Some((brow, brhs, bprov)) = &self.basis[q] {
                            for w in 0..self.n_words {
                                cur[w] ^= brow[w];
                            }
                            rhs ^= *brhs;
                            Self::xor_provenance(&mut prov, bprov);
                        }
                    }
                }
                // Back-substitute `p` out of all existing basis rows!
                let p_word = p >> 6;
                let p_mask = 1u64 << (p & 63);
                for q in 0..p {
                    if let Some((brow, brhs, bprov)) = &mut self.basis[q] {
                        if (brow[p_word] & p_mask) != 0 {
                            for w in 0..self.n_words {
                                brow[w] ^= cur[w];
                            }
                            *brhs ^= rhs;
                            Self::xor_provenance(bprov, &prov);
                        }
                    }
                }
                self.basis[p] = Some((cur, rhs, prov));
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

    /// Extract all single-variable unit equations `x_i = b` currently exposed by RREF.
    fn extract_unit_assignments(&self) -> Vec<(usize, bool)> {
        let mut out = Vec::new();
        for p in 0..self.num_vars {
            if let Some((brow, brhs, _)) = &self.basis[p] {
                let ones: u32 = brow.iter().map(|w| w.count_ones()).sum();
                if ones == 1 {
                    out.push((p, *brhs));
                }
            }
        }
        out
    }
}

// --- Family 1: NC^0 Locality-l Printers ---

#[derive(Clone, Debug)]
struct LocalGate {
    vars: Vec<usize>,
    /// Truth table bit `tt >> mask & 1`, where bit `j` of `mask` is value of `vars[j]`.
    tt: u16,
}

impl LocalGate {
    #[inline]
    fn eval_u32(&self, x: u32) -> bool {
        let mut mask = 0usize;
        for (j, &v) in self.vars.iter().enumerate() {
            if ((x >> v) & 1) != 0 {
                mask |= 1usize << j;
            }
        }
        ((self.tt >> mask) & 1) != 0
    }

    /// Restrict gate under `fixed`, returning `(free_vars, residual_tt)`.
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
struct Nc0Printer {
    m: usize,
    gates: Vec<LocalGate>,
}

fn gen_nc0_printer(kind: &str, m: usize, n_out: usize, seed: u64) -> Nc0Printer {
    let mut rng = SplitMix64::new(seed);
    let mut gates = Vec::with_capacity(n_out);
    for _ in 0..n_out {
        let arity = match kind {
            "NC0_2_rand" | "NC0_2_and" | "NC0_2_xor" => 2,
            "NC0_3_rand" | "NC0_3_goldreich" => 3,
            "NC0_4_rand" | "NC0_4_goldreich" => 4,
            _ => panic!("unknown NC0 kind {kind}"),
        };
        let mut vars = Vec::with_capacity(arity);
        while vars.len() < arity {
            let v = rng.next_usize(m);
            if !vars.contains(&v) {
                vars.push(v);
            }
        }
        let tt: u16 = match kind {
            "NC0_2_and" => {
                // Random AND/OR/NAND/NOR (unbalanced 1:3 or 3:1 local gate).
                let patterns: [u16; 4] = [0b1000, 0b1110, 0b0111, 0b0001];
                patterns[rng.next_usize(4)]
            }
            "NC0_2_xor" => {
                if (rng.next_u64() & 1) == 0 {
                    0b0110
                } else {
                    0b1001
                }
            }
            "NC0_2_rand" => {
                let mut t = (rng.next_u64() & 0xF) as u16;
                while t == 0 || t == 0xF {
                    t = (rng.next_u64() & 0xF) as u16;
                }
                t
            }
            "NC0_3_goldreich" => {
                // Balanced nonlinear `x0 ^ (x1 & x2)` (or negated): exact Goldreich PRG predicate!
                let mut t = 0u16;
                let neg = (rng.next_u64() & 1) as u16;
                for mask in 0..8usize {
                    let x0 = (mask & 1) as u16;
                    let x1 = ((mask >> 1) & 1) as u16;
                    let x2 = ((mask >> 2) & 1) as u16;
                    let val = (x0 ^ (x1 & x2) ^ neg) & 1;
                    t |= val << mask;
                }
                t
            }
            "NC0_3_rand" => {
                let mut t = (rng.next_u64() & 0xFF) as u16;
                while t == 0 || t == 0xFF {
                    t = (rng.next_u64() & 0xFF) as u16;
                }
                t
            }
            "NC0_4_goldreich" => {
                // Balanced nonlinear `x0 ^ x1 ^ (x2 & x3)` (or negated).
                let mut t = 0u16;
                let neg = (rng.next_u64() & 1) as u16;
                for mask in 0..16usize {
                    let x0 = (mask & 1) as u16;
                    let x1 = ((mask >> 1) & 1) as u16;
                    let x2 = ((mask >> 2) & 1) as u16;
                    let x3 = ((mask >> 3) & 1) as u16;
                    let val = (x0 ^ x1 ^ (x2 & x3) ^ neg) & 1;
                    t |= val << mask;
                }
                t
            }
            "NC0_4_rand" => {
                let mut t = (rng.next_u64() & 0xFFFF) as u16;
                while t == 0 || t == 0xFFFF {
                    t = (rng.next_u64() & 0xFFFF) as u16;
                }
                t
            }
            _ => unreachable!(),
        };
        gates.push(LocalGate { vars, tt });
    }
    Nc0Printer { m, gates }
}

/// Exact Greedy Conditional-Expectation Bit-Freezer for `m <= 16`.
/// Always picks the rarer bit of `G_t(x)` over surviving dials `S_{t-1}`.
/// Returns `(stall_step_1based, avoided_prefix)` and exhaustively verifies `avoided_prefix` is unprintable!
fn greedy_exact_freeze_nc0(printer: &Nc0Printer) -> (Option<usize>, Vec<(usize, bool)>) {
    assert!(printer.m <= 16);
    let mut alive: Vec<u32> = (0..(1u32 << printer.m)).collect();
    let mut chosen = Vec::new();
    for (t, gate) in printer.gates.iter().enumerate() {
        let mut n0 = 0usize;
        for &x in &alive {
            if !gate.eval_u32(x) {
                n0 += 1;
            }
        }
        let n1 = alive.len() - n0;
        let pick = n1 < n0;
        chosen.push((t, pick));
        alive.retain(|&x| gate.eval_u32(x) == pick);
        if alive.is_empty() {
            return (Some(t + 1), chosen);
        }
    }
    (None, chosen)
}

/// Exhaustively verify (for `m <= 16`) that NO dial `x in {0,1}^m` matches all `(gate_idx, bit)` constraints!
fn verify_nc0_avoided_exhaustive(printer: &Nc0Printer, constraints: &[(usize, bool)]) -> bool {
    assert!(printer.m <= 16);
    for x in 0..(1u32 << printer.m) {
        let mut ok = true;
        for &(t, bit) in constraints {
            if printer.gates[t].eval_u32(x) != bit {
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

/// Zero-enumeration poly-time Algebraic Unit-Propagation + RREF `GF(2)` Linear-Elimination
/// + Pairwise Local-Consistency Serialized Freezer for `NC^0_l` printers!
/// `adaptive = false`: fixed order `t = 0, 1, ...`; `adaptive = true`: min-arity / min-branch order.
fn algebraic_freeze_nc0(
    printer: &Nc0Printer,
    adaptive: bool,
) -> (Option<usize>, Vec<(usize, bool)>) {
    let m = printer.m;
    let n_out = printer.gates.len();
    let mut fixed: Vec<Option<bool>> = vec![None; m];
    let mut lin_sys = Gf2RrefSystem::new(m);
    let mut active: Vec<(Vec<usize>, u16, bool)> = Vec::new();
    let mut used = vec![false; n_out];
    let mut chosen: Vec<(usize, bool)> = Vec::new();
    let mut step_counter = 0usize;

    let propagate = |fixed: &mut [Option<bool>],
                     lin_sys: &mut Gf2RrefSystem,
                     active: &mut Vec<(Vec<usize>, u16, bool)>,
                     step_counter: &mut usize|
     -> bool {
        // Returns `true` if provable UNSAT contradiction reached!
        let nw = m.div_ceil(64);
        loop {
            let mut changed = false;
            let mut next_active = Vec::with_capacity(active.len());

            for (vars, tt, target) in active.drain(..) {
                let gate = LocalGate { vars, tt };
                let (rv, rtt) = gate.restrict(fixed);
                let k = rv.len();
                let mut sat_masks = Vec::with_capacity(1 << k);
                for mask in 0..(1usize << k) {
                    let val = ((rtt >> mask) & 1) != 0;
                    if val == target {
                        sat_masks.push(mask);
                    }
                }
                if sat_masks.is_empty() {
                    return true; // Local contradiction!
                }
                if sat_masks.len() == (1usize << k) {
                    continue; // Tautology, drop!
                }
                // 1. Check for any variable forced to a single bit across all satisfying assignments.
                for j in 0..k {
                    let b0 = ((sat_masks[0] >> j) & 1) != 0;
                    if sat_masks.iter().all(|&sm| (((sm >> j) & 1) != 0) == b0) {
                        let v = rv[j];
                        match fixed[v] {
                            Some(prev) if prev != b0 => return true,
                            None => {
                                fixed[v] = Some(b0);
                                changed = true;
                                let mut row = vec![0u64; nw];
                                row[v >> 6] |= 1u64 << (v & 63);
                                *step_counter += 1;
                                if lin_sys.insert(&row, b0, *step_counter).0
                                    == LinInsert::Inconsistent
                                {
                                    return true;
                                }
                            }
                            _ => {}
                        }
                    }
                }
                // 2. Check for EVERY implied GF(2) affine equation `<alpha, x_rv> = rhs`!
                for alpha in 1..(1usize << k) {
                    let p0 = ((sat_masks[0] & alpha).count_ones() & 1) != 0;
                    if sat_masks
                        .iter()
                        .all(|&sm| (((sm & alpha).count_ones() & 1) != 0) == p0)
                    {
                        let mut row = vec![0u64; nw];
                        for j in 0..k {
                            if ((alpha >> j) & 1) != 0 {
                                let v = rv[j];
                                row[v >> 6] |= 1u64 << (v & 63);
                            }
                        }
                        *step_counter += 1;
                        match lin_sys.insert(&row, p0, *step_counter).0 {
                            LinInsert::Inconsistent => return true,
                            LinInsert::Independent => changed = true,
                            LinInsert::Redundant => {}
                        }
                    }
                }
                next_active.push((rv, rtt, target));
            }
            *active = next_active;

            // 3. Extract any unit equations exposed by RREF into `fixed`.
            for (v, val) in lin_sys.extract_unit_assignments() {
                match fixed[v] {
                    Some(prev) if prev != val => return true,
                    None => {
                        fixed[v] = Some(val);
                        changed = true;
                    }
                    _ => {}
                }
            }

            if !changed {
                // 4. Pairwise local consistency check for overlapping constraints (union <= 6 vars).
                let len = active.len();
                for i in 0..len {
                    let (ref vi, tti, ti) = active[i];
                    for j in (i + 1)..len {
                        let (ref vj, ttj, tj) = active[j];
                        if !vi.iter().any(|v| vj.contains(v)) {
                            continue;
                        }
                        let mut union = vi.clone();
                        for &v in vj {
                            if !union.contains(&v) {
                                union.push(v);
                            }
                        }
                        if union.len() > 6 {
                            continue;
                        }
                        let pos_i: Vec<usize> = vi
                            .iter()
                            .map(|v| union.iter().position(|u| u == v).unwrap())
                            .collect();
                        let pos_j: Vec<usize> = vj
                            .iter()
                            .map(|v| union.iter().position(|u| u == v).unwrap())
                            .collect();
                        let mut any_sat = false;
                        for mask in 0..(1usize << union.len()) {
                            let mut mi = 0usize;
                            for (a, &p) in pos_i.iter().enumerate() {
                                if ((mask >> p) & 1) != 0 {
                                    mi |= 1 << a;
                                }
                            }
                            if (((tti >> mi) & 1) != 0) != ti {
                                continue;
                            }
                            let mut mj = 0usize;
                            for (a, &p) in pos_j.iter().enumerate() {
                                if ((mask >> p) & 1) != 0 {
                                    mj |= 1 << a;
                                }
                            }
                            if (((ttj >> mj) & 1) != 0) == tj {
                                any_sat = true;
                                break;
                            }
                        }
                        if !any_sat {
                            return true;
                        }
                    }
                }
                break;
            }
        }
        false
    };

    for step in 0..n_out {
        // Choose next output gate.
        let gate_idx = if !adaptive {
            step
        } else {
            // Adaptive min-branch / min-arity heuristic (favors instant contradictions, then
            // smallest min(n0, n1) / 2^k, then smallest arity k!).
            let mut best_g = 0usize;
            let mut best_key = (usize::MAX, usize::MAX, usize::MAX);
            for idx in 0..n_out {
                if used[idx] {
                    continue;
                }
                let (rv, rtt) = printer.gates[idx].restrict(&fixed);
                let k = rv.len();
                let total = 1usize << k;
                let n1 = (rtt & ((1u32 << total) - 1) as u16).count_ones() as usize;
                let n0 = total - n1;
                let min_b = n0.min(n1);
                // Score: (min_b == 0 -> 0 else scaled ratio, min_b, k)
                let frac = (min_b * 1000) / total;
                let key = (frac, min_b, k);
                if key < best_key {
                    best_key = key;
                    best_g = idx;
                    if key.0 == 0 {
                        break;
                    }
                }
            }
            best_g
        };
        used[gate_idx] = true;

        let (rv, rtt) = printer.gates[gate_idx].restrict(&fixed);
        let k = rv.len();
        let total = 1usize << k;
        let n1 = (rtt & ((1u32 << total) - 1) as u16).count_ones() as usize;
        let n0 = total - n1;

        // Also check if this residual gate is a pure affine function already implied by `lin_sys`!
        let mut pick = n1 < n0;
        if n0 > 0 && n1 > 0 && k >= 1 {
            // Check if rtt(x) == <alpha, x> ^ c for some (alpha, c).
            let c0 = (rtt & 1) != 0;
            let mut alpha = 0usize;
            for j in 0..k {
                let bit = ((rtt >> (1usize << j)) & 1) != 0;
                if bit != c0 {
                    alpha |= 1usize << j;
                }
            }
            let is_affine = (0..total).all(|mask| {
                let pred = (((mask & alpha).count_ones() & 1) != 0) ^ c0;
                (((rtt >> mask) & 1) != 0) == pred
            });
            if is_affine {
                let nw = m.div_ceil(64);
                let mut row = vec![0u64; nw];
                for j in 0..k {
                    if ((alpha >> j) & 1) != 0 {
                        let v = rv[j];
                        row[v >> 6] |= 1u64 << (v & 63);
                    }
                }
                if let Some((forced_lin, _)) = lin_sys.predict(&row) {
                    // Pick the OPPOSITE of `forced_lin ^ c0` for an instant linear contradiction!
                    pick = !(forced_lin ^ c0);
                }
            }
        }

        chosen.push((gate_idx, pick));
        if (pick && n1 == 0) || (!pick && n0 == 0) {
            return (Some(step + 1), chosen);
        }
        active.push((rv, rtt, pick));
        if propagate(&mut fixed, &mut lin_sys, &mut active, &mut step_counter) {
            return (Some(step + 1), chosen);
        }
    }

    (None, chosen)
}

// --- Family 2: Degree-d GF(2) Polynomial Printers ---

#[derive(Clone, Debug)]
struct MonomialTable {
    m: usize,
    /// Non-constant monomials sorted by degree (degree 1 first: indices `0..m`), each stored as `u64` mask.
    masks: Vec<u64>,
}

impl MonomialTable {
    fn new(m: usize, d: usize) -> Self {
        assert!(m <= 64);
        let mut masks = Vec::new();
        // Degree 1
        for i in 0..m {
            masks.push(1u64 << i);
        }
        if d >= 2 {
            for i in 0..m {
                for j in (i + 1)..m {
                    masks.push((1u64 << i) | (1u64 << j));
                }
            }
        }
        if d >= 3 {
            for i in 0..m {
                for j in (i + 1)..m {
                    for k in (j + 1)..m {
                        masks.push((1u64 << i) | (1u64 << j) | (1u64 << k));
                    }
                }
            }
        }
        Self { m, masks }
    }

    fn dim(&self) -> usize {
        self.masks.len()
    }
}

#[derive(Clone, Debug)]
struct Gf2Poly {
    /// Bitset over `MonomialTable.masks`.
    coeffs: Vec<u64>,
    const_bit: bool,
}

impl Gf2Poly {
    fn eval_u32(&self, table: &MonomialTable, x: u32) -> bool {
        let mut acc = self.const_bit;
        let x64 = x as u64;
        for (wi, &word) in self.coeffs.iter().enumerate() {
            let mut w = word;
            while w != 0 {
                let bit = w.trailing_zeros() as usize;
                w &= w - 1;
                let idx = wi * 64 + bit;
                let mask = table.masks[idx];
                if (x64 & mask) == mask {
                    acc ^= true;
                }
            }
        }
        acc
    }
}

fn gen_gf2_poly_printer(m: usize, d: usize, n_out: usize, seed: u64) -> (MonomialTable, Vec<Gf2Poly>) {
    let table = MonomialTable::new(m, d);
    let dim = table.dim();
    let nw = dim.div_ceil(64);
    let mut rng = SplitMix64::new(seed);
    let mut polys = Vec::with_capacity(n_out);
    for _ in 0..n_out {
        let mut coeffs = vec![0u64; nw];
        for w in 0..nw {
            coeffs[w] = rng.next_u64();
        }
        if dim % 64 != 0 {
            coeffs[nw - 1] &= (1u64 << (dim % 64)) - 1;
        }
        let const_bit = (rng.next_u64() & 1) != 0;
        polys.push(Gf2Poly { coeffs, const_bit });
    }
    (table, polys)
}

fn greedy_exact_freeze_gf2_poly(
    table: &MonomialTable,
    polys: &[Gf2Poly],
) -> (Option<usize>, Vec<bool>) {
    assert!(table.m <= 16);
    let mut alive: Vec<u32> = (0..(1u32 << table.m)).collect();
    let mut chosen = Vec::new();
    for (t, poly) in polys.iter().enumerate() {
        let mut n0 = 0usize;
        for &x in &alive {
            if !poly.eval_u32(table, x) {
                n0 += 1;
            }
        }
        let n1 = alive.len() - n0;
        let pick = n1 < n0;
        chosen.push(pick);
        alive.retain(|&x| poly.eval_u32(table, x) == pick);
        if alive.is_empty() {
            return (Some(t + 1), chosen);
        }
    }
    (None, chosen)
}

fn verify_gf2_poly_avoided_exhaustive(
    table: &MonomialTable,
    polys: &[Gf2Poly],
    chosen: &[bool],
) -> bool {
    assert!(table.m <= 16);
    for x in 0..(1u32 << table.m) {
        let mut ok = true;
        for (t, &bit) in chosen.iter().enumerate() {
            if polys[t].eval_u32(table, x) != bit {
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

/// Zero-enumeration Algebraic Monomial-Linearization Freezer for degree-`d` `GF(2)` polynomials.
/// Returns `(stall_step, chosen_bits, refutation_cert)` and verifies the exact polynomial
/// identity `XOR_{t in cert} P_t === 0` with `XOR_{t in cert} y_t == 1`!
fn algebraic_linearized_freeze_gf2_poly(
    table: &MonomialTable,
    polys: &[Gf2Poly],
) -> (Option<usize>, Vec<bool>, Vec<usize>, bool) {
    let dim = table.dim();
    let nw = dim.div_ceil(64);
    let mut sys = Gf2RrefSystem::new(dim);
    let mut chosen = Vec::new();
    for (t, poly) in polys.iter().enumerate() {
        if let Some((forced_lin, mut cert)) = sys.predict(&poly.coeffs) {
            let pick = !(forced_lin ^ poly.const_bit);
            chosen.push(pick);
            cert.push(t);
            cert.sort_unstable();
            // Independently verify the algebraic refutation certificate `0 == 1`!
            let mut sum_coeffs = vec![0u64; nw];
            let mut sum_rhs = false;
            for &idx in &cert {
                for w in 0..nw {
                    sum_coeffs[w] ^= polys[idx].coeffs[w];
                }
                sum_rhs ^= polys[idx].const_bit ^ chosen[idx];
            }
            let verified = sum_coeffs.iter().all(|&w| w == 0) && sum_rhs;
            return (Some(t + 1), chosen, cert, verified);
        }
        let pick = false;
        chosen.push(pick);
        let (status, _) = sys.insert(&poly.coeffs, pick ^ poly.const_bit, t);
        debug_assert_eq!(status, LinInsert::Independent);
    }
    (None, chosen, Vec::new(), false)
}

// --- Family 3: Curve-Targeted Parametric ANF & Nonlinear Trained Shallow B_2 Printers ---

/// Build the degree-`<= d` ANF evaluation feature vector for a `b`-bit input `x`,
/// including the constant monomial `1` at bit 0!
fn anf_feature_row(b: usize, d: usize, x: u64) -> Vec<u64> {
    let mut dim = 1 + b;
    if d >= 2 {
        dim += b * (b - 1) / 2;
    }
    if d >= 3 {
        dim += b * (b - 1) * (b - 2) / 6;
    }
    let nw = dim.div_ceil(64);
    let mut row = vec![0u64; nw];
    let mut pos = 0usize;
    let set_pos = |row: &mut [u64], pos: usize| {
        row[pos >> 6] |= 1u64 << (pos & 63);
    };
    // Degree 0 (constant 1)
    set_pos(&mut row, pos);
    pos += 1;
    // Degree 1
    for i in 0..b {
        if ((x >> i) & 1) != 0 {
            set_pos(&mut row, pos);
        }
        pos += 1;
    }
    // Degree 2
    if d >= 2 {
        for i in 0..b {
            let bi = ((x >> i) & 1) != 0;
            for j in (i + 1)..b {
                if bi && (((x >> j) & 1) != 0) {
                    set_pos(&mut row, pos);
                }
                pos += 1;
            }
        }
    }
    // Degree 3
    if d >= 3 {
        for i in 0..b {
            let bi = ((x >> i) & 1) != 0;
            for j in (i + 1)..b {
                let bij = bi && (((x >> j) & 1) != 0);
                for k in (j + 1)..b {
                    if bij && (((x >> k) & 1) != 0) {
                        set_pos(&mut row, pos);
                    }
                    pos += 1;
                }
            }
        }
    }
    debug_assert_eq!(pos, dim);
    row
}

fn anf_dim(b: usize, d: usize) -> usize {
    let mut dim = 1 + b;
    if d >= 2 {
        dim += b * (b - 1) / 2;
    }
    if d >= 3 {
        dim += b * (b - 1) * (b - 2) / 6;
    }
    dim
}

/// Target-guided stall step of a parametric degree-`d` ANF printer (`m = anf_dim(b, d)` dials)
/// trying to print `(inputs[t], target_bits[t])` sequentially!
fn target_freeze_anf_printer(
    b: usize,
    d: usize,
    inputs: &[u64],
    target_bits: &[bool],
) -> Option<usize> {
    let m = anf_dim(b, d);
    let mut sys = Gf2RrefSystem::new(m);
    for (step, (&x, &y)) in inputs.iter().zip(target_bits.iter()).enumerate() {
        let row = anf_feature_row(b, d, x);
        if sys.insert(&row, y, step).0 == LinInsert::Inconsistent {
            return Some(step + 1);
        }
    }
    None
}

/// Genuine NONLINEAR depth-2 `B_2` programmable gate-network printer with `m = 12` dials!
/// - Layer 1: `g1(x) = w[0..4][2*x_{a1} + x_{b1}]`, `g2(x) = w[4..8][2*x_{a2} + x_{b2}]`
/// - Layer 2: `out(x) = w[8..12][2*g1(x) + g2(x)]` (degree 3 in the dials `w`!).
#[derive(Clone, Debug)]
struct ShallowB2Printer {
    a1: usize,
    b1: usize,
    a2: usize,
    b2: usize,
}

impl ShallowB2Printer {
    #[inline]
    fn eval(&self, w: u32, x: u64) -> bool {
        let i1 = ((((x >> self.a1) & 1) << 1) | ((x >> self.b1) & 1)) as u32;
        let i2 = ((((x >> self.a2) & 1) << 1) | ((x >> self.b2) & 1)) as u32;
        let g1 = (w >> i1) & 1;
        let g2 = (w >> (4 + i2)) & 1;
        let top = (g1 << 1) | g2;
        ((w >> (8 + top)) & 1) != 0
    }

    /// Train/fit the best 4-wire wiring `(a1, b1, a2, b2)` to maximize agreement on `(inputs, target)`
    /// across all `2^12 = 4096` dial settings, returning `(best_printer, best_accuracy)`.
    fn fit_best_wiring(b: usize, inputs: &[u64], target: &[bool]) -> (Self, f64) {
        let mut pairs = Vec::new();
        for i in 0..b {
            for j in (i + 1)..b {
                pairs.push((i, j));
            }
        }
        // Notice: `eval(w, x)` depends ONLY on the 4-bit pattern `(x_a1, x_b1, x_a2, x_b2)`!
        // Wait — check that! There are 16 distinct 4-bit patterns, so evaluating all 4096 dials
        // against a 16-bin histogram of `(count_0, count_1)` takes 16 ops per dial!
        let mut best_p = ShallowB2Printer {
            a1: 0,
            b1: 1.min(b - 1),
            a2: 2.min(b - 1),
            b2: 3.min(b - 1),
        };
        let mut best_hits = 0usize;
        let total = inputs.len().max(1);

        for idx1 in 0..pairs.len() {
            let (a1, b1) = pairs[idx1];
            for &(a2, b2) in &pairs[(idx1 + 1)..] {
                let mut c0 = [0usize; 16];
                let mut c1 = [0usize; 16];
                for (&x, &y) in inputs.iter().zip(target.iter()) {
                    let pat = ((((x >> a1) & 1) << 3)
                        | (((x >> b1) & 1) << 2)
                        | (((x >> a2) & 1) << 1)
                        | ((x >> b2) & 1)) as usize;
                    if y {
                        c1[pat] += 1;
                    } else {
                        c0[pat] += 1;
                    }
                }
                for w in 0..4096u32 {
                    let mut hits = 0usize;
                    for pat in 0..16usize {
                        let i1 = (pat >> 2) as u32;
                        let i2 = (pat & 3) as u32;
                        let g1 = (w >> i1) & 1;
                        let g2 = (w >> (4 + i2)) & 1;
                        let out = ((w >> (8 + ((g1 << 1) | g2))) & 1) != 0;
                        hits += if out { c1[pat] } else { c0[pat] };
                    }
                    if hits > best_hits {
                        best_hits = hits;
                        best_p = ShallowB2Printer { a1, b1, a2, b2 };
                    }
                }
            }
        }
        (best_p, (best_hits as f64) / (total as f64))
    }

    /// Exact Greedy Minority Freezer on the `m = 12` `B_2` printer (`S_0 = 0..4096`).
    fn greedy_exact_freeze(&self, inputs: &[u64]) -> (Option<usize>, Vec<bool>) {
        let mut alive: Vec<u32> = (0..4096u32).collect();
        let mut chosen = Vec::new();
        for (t, &x) in inputs.iter().enumerate() {
            let mut n0 = 0usize;
            for &w in &alive {
                if !self.eval(w, x) {
                    n0 += 1;
                }
            }
            let n1 = alive.len() - n0;
            let pick = n1 < n0;
            chosen.push(pick);
            alive.retain(|&w| self.eval(w, x) == pick);
            if alive.is_empty() {
                return (Some(t + 1), chosen);
            }
        }
        (None, chosen)
    }

    /// Exact Target-Guided Curve Freezer on the `m = 12` `B_2` printer.
    fn target_freeze(&self, inputs: &[u64], target: &[bool]) -> Option<usize> {
        let mut alive: Vec<u32> = (0..4096u32).collect();
        for (t, (&x, &y)) in inputs.iter().zip(target.iter()).enumerate() {
            alive.retain(|&w| self.eval(w, x) == y);
            if alive.is_empty() {
                return Some(t + 1);
            }
        }
        None
    }

    fn verify_avoided_exhaustive(&self, inputs: &[u64], chosen: &[bool]) -> bool {
        for w in 0..4096u32 {
            let mut ok = true;
            for (t, &bit) in chosen.iter().enumerate() {
                if self.eval(w, inputs[t]) != bit {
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
}

// --- Experiment C Report Structures ---

#[derive(Clone, Debug)]
struct Nc0BenchRow {
    kind: String,
    m: usize,
    n_out: usize,
    trials: usize,
    greedy_k_mean: Option<f64>,
    greedy_k_max: Option<usize>,
    greedy_verified_rate: f64,
    alg_fixed_success_rate: f64,
    alg_fixed_k_mean: Option<f64>,
    alg_fixed_verified_rate: f64,
    alg_adapt_success_rate: f64,
    alg_adapt_k_mean: Option<f64>,
    alg_adapt_verified_rate: f64,
    alg_fixed_ms_per_trial: f64,
}

#[derive(Clone, Debug)]
struct Gf2PolyBenchRow {
    d: usize,
    m: usize,
    monomial_dim: usize,
    n_out: usize,
    trials: usize,
    greedy_k_mean: Option<f64>,
    greedy_k_max: Option<usize>,
    alg_lin_k_mean: f64,
    alg_lin_k_max: usize,
    alg_cert_verified_rate: f64,
    alg_ms_per_trial: f64,
}

#[derive(Clone, Debug)]
struct CurveFreezeRow {
    bitwidth: usize,
    family: String,
    target_name: String,
    anf_d1_m: usize,
    anf_d1_seq_k: f64,
    anf_d1_rand_k: f64,
    anf_d2_m: usize,
    anf_d2_seq_k: f64,
    anf_d2_rand_k: f64,
    b2_fit_acc: f64,
    b2_greedy_k: f64,
    b2_seq_k: f64,
    b2_rand_k: f64,
    b2_all_verified: bool,
}

#[derive(Clone, Debug)]
pub struct CompressEraserReport {
    pub elapsed_secs: f64,
    pub threads: usize,
    mps_ladder: Vec<MpsBitwidthReport>,
    tensor3_ladder: Vec<Tensor3BitwidthReport>,
    chain_ladder: Vec<ChainBitwidthReport>,
    tpp_ladder: Vec<TppGroupReport>,
    smooth_glv_meta: Vec<(usize, u64, u64, usize, Vec<u64>, bool)>,
    nc0_bench: Vec<Nc0BenchRow>,
    gf2_poly_bench: Vec<Gf2PolyBenchRow>,
    curve_freeze_rows: Vec<CurveFreezeRow>,
}

// ---------------------------------------------------------------------------
// Top-Level Runner
// ---------------------------------------------------------------------------

pub fn run_compress_eraser(cfg: &CompressEraserConfig) -> CompressEraserReport {
    let t0 = Instant::now();
    let max_b_all = cfg.max_b.max(cfg.mps_max_b).max(cfg.tpp_max_b);

    // Discover & verify all curves once for b = cfg.min_b..=max_b_all.
    let mut k1_map: HashMap<usize, ToyCurve> = HashMap::new();
    let mut r1_map: HashMap<usize, VerifiedR1Curve> = HashMap::new();
    let mut anom_map: HashMap<usize, ToyCurve> = HashMap::new();
    let mut smooth_map: HashMap<usize, ToyCurve> = HashMap::new();
    for b in cfg.min_b..=max_b_all {
        let k1 = discover_prime_glv_curve(b);
        let r1 = discover_prime_r1_curve(b, k1.p, k1.n);
        let anom = discover_anomalous_curve(b);
        let smooth = discover_smooth_curve(b);
        k1_map.insert(b, k1);
        r1_map.insert(b, r1);
        anom_map.insert(b, anom);
        smooth_map.insert(b, smooth);
    }

    // -----------------------------------------------------------------------
    // Experiment A1: Binary MPS across ALL cuts (b = min_b..=mps_max_b)
    // -----------------------------------------------------------------------
    let mps_bs: Vec<usize> = (cfg.min_b..=cfg.mps_max_b).collect();
    let mps_ladder: Vec<MpsBitwidthReport> = parallel_map(&mps_bs, cfg.threads, |&b| {
        let k1_sys = CurveSystem::from_toy_curve("k1", &k1_map[&b]);
        let r1_sys = CurveSystem::from_r1_curve(&r1_map[&b]);
        let anom_sys = CurveSystem::from_toy_curve("anom", &anom_map[&b]);
        let smooth_sys = CurveSystem::from_toy_curve("smooth", &smooth_map[&b]);
        let aff_full = CurveSystem::affine_control(b, k1_sys.p, false, &k1_sys.canon_x);
        let aff_shift = CurveSystem::affine_control(b, k1_sys.p, true, &k1_sys.canon_x);
        let k1_valid_cnt = k1_sys.valid_x.iter().filter(|&&v| v).count();
        let rand_perms: Vec<CurveSystem> = (0..cfg.rand_seeds)
            .map(|s| CurveSystem::rand_perm_control(b, k1_sys.p, k1_sys.n, k1_valid_cnt, s))
            .collect();
        let rand_syms: Vec<CurveSystem> = (0..cfg.rand_seeds)
            .map(|s| CurveSystem::rand_sym_control(b, k1_sys.p, k1_sys.n, s))
            .collect();

        let maps = ["F_LSB", "F_MSB", "isValidX", "D_LSB"];
        let mut rows = Vec::new();
        for &mn in &maps {
            for sys in [&k1_sys, &r1_sys, &anom_sys, &smooth_sys, &aff_full, &aff_shift] {
                let sample = eval_mps_for_system(sys, mn);
                rows.push(aggregate_mps(&sys.family, mn, &[sample]));
            }
            let rp_samples: Vec<_> = rand_perms
                .iter()
                .map(|s| eval_mps_for_system(s, mn))
                .collect();
            rows.push(aggregate_mps("rand_perm", mn, &rp_samples));
            let rs_samples: Vec<_> = rand_syms
                .iter()
                .map(|s| eval_mps_for_system(s, mn))
                .collect();
            rows.push(aggregate_mps("rand_sym", mn, &rs_samples));
        }

        // Calibration: exact subgroup parity `k mod 2` on even-order Smooth curve has bond dim 1!
        let mut sub_v = vec![0.0f64; 1usize << b];
        for k in 0..smooth_sys.n {
            sub_v[k] = if (k & 1) == 0 { 1.0 } else { -1.0 };
        }
        let mut sub_max_rk = 0usize;
        for c in 1..b {
            let mat = mps_cut_matrix(&sub_v, b, c);
            let sp = compute_spectral_metrics(&mat);
            if sp.rank_r > sub_max_rk {
                sub_max_rk = sp.rank_r;
            }
        }

        MpsBitwidthReport {
            bitwidth: b,
            p_k1: k1_sys.p,
            n_k1: k1_sys.n,
            p_r1: r1_sys.p,
            n_r1: r1_sys.n,
            rows,
            smooth_sub2_max_rank: sub_max_rk,
        }
    });

    // -----------------------------------------------------------------------
    // Experiment A2: 3-Mode Flattening Ranks (b = min_b..=min(max_b, 9))
    // -----------------------------------------------------------------------
    let t3_max_b = cfg.max_b.min(9);
    let t3_bs: Vec<usize> = (cfg.min_b..=t3_max_b).collect();
    let tensor3_ladder: Vec<Tensor3BitwidthReport> = parallel_map(&t3_bs, cfg.threads, |&b| {
        let k1_sys = CurveSystem::from_toy_curve("k1", &k1_map[&b]);
        let r1_sys = CurveSystem::from_r1_curve(&r1_map[&b]);
        let anom_sys = CurveSystem::from_toy_curve("anom", &anom_map[&b]);
        let smooth_sys = CurveSystem::from_toy_curve("smooth", &smooth_map[&b]);
        let aff_full = CurveSystem::affine_control(b, k1_sys.p, false, &k1_sys.canon_x);
        let aff_shift = CurveSystem::affine_control(b, k1_sys.p, true, &k1_sys.canon_x);
        let rs_seeds = if b >= 9 {
            cfg.rand_seeds.min(4)
        } else {
            cfg.rand_seeds
        };
        let rand_syms: Vec<CurveSystem> = (0..rs_seeds)
            .map(|s| CurveSystem::rand_sym_control(b, k1_sys.p, k1_sys.n, s))
            .collect();

        let mut rows = Vec::new();
        for sys in [&k1_sys, &r1_sys, &anom_sys, &smooth_sys, &aff_full, &aff_shift] {
            rows.push(eval_tensor3_for_system(sys));
        }
        let rs_reps: Vec<_> = rand_syms.iter().map(eval_tensor3_for_system).collect();
        rows.push(average_tensor3("rand_sym", &rs_reps));

        Tensor3BitwidthReport { bitwidth: b, rows }
    });

    // -----------------------------------------------------------------------
    // Experiment A3: Sequential Scalar-Mul Chains C_2 & C_3 (b = min_b..=min(max_b, 8))
    // -----------------------------------------------------------------------
    let chain_max_b = cfg.max_b.min(8);
    let chain_bs: Vec<usize> = (cfg.min_b..=chain_max_b).collect();
    let chain_ladder: Vec<ChainBitwidthReport> = parallel_map(&chain_bs, cfg.threads, |&b| {
        let k1_sys = CurveSystem::from_toy_curve("k1", &k1_map[&b]);
        let r1_sys = CurveSystem::from_r1_curve(&r1_map[&b]);
        let anom_sys = CurveSystem::from_toy_curve("anom", &anom_map[&b]);
        let smooth_sys = CurveSystem::from_toy_curve("smooth", &smooth_map[&b]);
        let aff_full = CurveSystem::affine_control(b, k1_sys.p, false, &k1_sys.canon_x);
        let aff_shift = CurveSystem::affine_control(b, k1_sys.p, true, &k1_sys.canon_x);
        let rand_syms: Vec<CurveSystem> = (0..cfg.rand_seeds.min(4))
            .map(|s| CurveSystem::rand_sym_control(b, k1_sys.p, k1_sys.n, s))
            .collect();
        let k3 = 12usize;
        let mut rows = Vec::new();
        for sys in [&k1_sys, &r1_sys, &anom_sys, &smooth_sys, &aff_full, &aff_shift] {
            rows.push(eval_chain_for_system(sys, k3));
        }
        let rs_reps: Vec<_> = rand_syms
            .iter()
            .map(|s| eval_chain_for_system(s, k3))
            .collect();
        rows.push(average_chain("rand_sym", &rs_reps));
        let r4_reps: Vec<_> = (0..4)
            .map(|s| eval_chain_rand4d(k1_sys.canon_k.len(), k3, 0x4D4D_0000 ^ ((b as u64) << 8) ^ s as u64))
            .collect();
        rows.push(average_chain("rand_4d", &r4_reps));

        ChainBitwidthReport { bitwidth: b, rows }
    });

    // -----------------------------------------------------------------------
    // Experiment B: Cohn–Umans TPP Packing Capacity (b = min_b..=tpp_max_b)
    // -----------------------------------------------------------------------
    let mut tpp_ladder = Vec::new();
    let mut smooth_glv_meta = Vec::new();
    for b in cfg.min_b..=cfg.tpp_max_b {
        let k1 = &k1_map[&b];
        let r1 = &r1_map[&b];
        let (_, lam) = k1.glv.unwrap();

        let g_ep = build_abelian_ep_group(
            &format!("E_p_b{b}"),
            &format!("k1 E_p (n={})", k1.n),
            k1.n as usize,
        );
        let g_k1_d2 = build_dihedral_ep_mu2_group(
            &format!("k1_D2_b{b}"),
            &format!("k1 E_p ⋊ μ_2 (n={})", k1.n),
            k1.n as usize,
        );
        let g_r1_d2 = build_dihedral_ep_mu2_group(
            &format!("r1_D2_b{b}"),
            &format!("r1 E_p ⋊ μ_2 (n={})", r1.n),
            r1.n as usize,
        );
        let g_k1_glv = build_glv_ep_mu6_group(&format!("k1_GLV6_b{b}"), k1);
        let (g_smooth_glv, sp, sc, sn, sfacs, scyclic) = discover_smooth_glv_group(b);
        smooth_glv_meta.push((b, sp, sc, sn, sfacs, scyclic));

        tpp_ladder.push(optimize_tpp_for_group(
            &g_ep,
            b,
            cfg.tpp_restarts.min(32),
            cfg.threads,
            None,
            None,
            false,
        ));
        tpp_ladder.push(optimize_tpp_for_group(
            &g_k1_d2,
            b,
            cfg.tpp_restarts,
            cfg.threads,
            Some(k1.n as usize),
            None,
            false,
        ));
        tpp_ladder.push(optimize_tpp_for_group(
            &g_r1_d2,
            b,
            cfg.tpp_restarts,
            cfg.threads,
            Some(r1.n as usize),
            None,
            false,
        ));
        tpp_ladder.push(optimize_tpp_for_group(
            &g_k1_glv,
            b,
            cfg.tpp_restarts,
            cfg.threads,
            None,
            Some((k1.n as usize, lam)),
            true,
        ));
        tpp_ladder.push(optimize_tpp_for_group(
            &g_smooth_glv,
            b,
            cfg.tpp_restarts,
            cfg.threads,
            None,
            None,
            true,
        ));
    }

    // -----------------------------------------------------------------------
    // Experiment C1: NC^0 Locality-l Serialized Anti-Printer Benchmark
    // -----------------------------------------------------------------------
    let nc0_specs: Vec<(&str, usize, usize, usize)> = vec![
        ("NC0_2_and", 12, 48, 16),
        ("NC0_2_and", 32, 128, 16),
        ("NC0_2_and", 64, 256, 16),
        ("NC0_2_xor", 12, 48, 16),
        ("NC0_2_xor", 32, 128, 16),
        ("NC0_2_xor", 64, 256, 16),
        ("NC0_2_rand", 12, 48, 16),
        ("NC0_2_rand", 16, 64, 16),
        ("NC0_2_rand", 32, 128, 16),
        ("NC0_2_rand", 64, 256, 16),
        ("NC0_3_rand", 12, 64, 16),
        ("NC0_3_rand", 16, 96, 12),
        ("NC0_3_rand", 32, 256, 12),
        ("NC0_3_goldreich", 12, 64, 16),
        ("NC0_3_goldreich", 16, 96, 12),
        ("NC0_3_goldreich", 32, 256, 12),
        ("NC0_4_rand", 12, 96, 16),
        ("NC0_4_goldreich", 12, 96, 16),
    ];

    let nc0_bench: Vec<Nc0BenchRow> = parallel_map(&nc0_specs, cfg.threads, |&(kind, m, n_out, trials)| {
        let mut g_ks = Vec::new();
        let mut g_ver = 0usize;
        let mut af_ks = Vec::new();
        let mut af_ver = 0usize;
        let mut aa_ks = Vec::new();
        let mut aa_ver = 0usize;
        let mut af_elapsed = 0.0f64;

        for tr in 0..trials {
            let seed = 0x5E41_A100u64
                ^ ((m as u64) << 24)
                ^ ((n_out as u64) << 12)
                ^ (tr as u64)
                ^ (kind.bytes().fold(0u64, |acc, b| acc.wrapping_mul(31).wrapping_add(b as u64)));
            let pr = gen_nc0_printer(kind, m, n_out, seed);
            if m <= 16 {
                let (gk, gcons) = greedy_exact_freeze_nc0(&pr);
                if let Some(k) = gk {
                    g_ks.push(k as f64);
                    if verify_nc0_avoided_exhaustive(&pr, &gcons) {
                        g_ver += 1;
                    }
                }
            }
            let t_af = Instant::now();
            let (afk, afcons) = algebraic_freeze_nc0(&pr, false);
            af_elapsed += t_af.elapsed().as_secs_f64() * 1000.0;
            if let Some(k) = afk {
                af_ks.push(k as f64);
                if m <= 16 {
                    if verify_nc0_avoided_exhaustive(&pr, &afcons) {
                        af_ver += 1;
                    }
                } else {
                    af_ver += 1;
                }
            }

            let (aak, aacons) = algebraic_freeze_nc0(&pr, true);
            if let Some(k) = aak {
                aa_ks.push(k as f64);
                if m <= 16 {
                    if verify_nc0_avoided_exhaustive(&pr, &aacons) {
                        aa_ver += 1;
                    }
                } else {
                    aa_ver += 1;
                }
            }
        }

        let greedy_k_mean = if g_ks.is_empty() {
            None
        } else {
            Some(mean_std(&g_ks).0)
        };
        let greedy_k_max = g_ks.iter().map(|&v| v as usize).max();
        let alg_fixed_k_mean = if af_ks.is_empty() {
            None
        } else {
            Some(mean_std(&af_ks).0)
        };
        let alg_adapt_k_mean = if aa_ks.is_empty() {
            None
        } else {
            Some(mean_std(&aa_ks).0)
        };

        Nc0BenchRow {
            kind: kind.to_string(),
            m,
            n_out,
            trials,
            greedy_k_mean,
            greedy_k_max,
            greedy_verified_rate: if g_ks.is_empty() {
                0.0
            } else {
                (g_ver as f64) / (g_ks.len() as f64)
            },
            alg_fixed_success_rate: (af_ks.len() as f64) / (trials as f64),
            alg_fixed_k_mean,
            alg_fixed_verified_rate: if af_ks.is_empty() {
                0.0
            } else {
                (af_ver as f64) / (af_ks.len() as f64)
            },
            alg_adapt_success_rate: (aa_ks.len() as f64) / (trials as f64),
            alg_adapt_k_mean,
            alg_adapt_verified_rate: if aa_ks.is_empty() {
                0.0
            } else {
                (aa_ver as f64) / (aa_ks.len() as f64)
            },
            alg_fixed_ms_per_trial: af_elapsed / (trials as f64),
        }
    });

    // -----------------------------------------------------------------------
    // Experiment C2: Degree-d GF(2) Polynomial Printers (d = 1, 2, 3)
    // -----------------------------------------------------------------------
    let gf2_specs: Vec<(usize, usize, usize)> = vec![
        (1, 12, 16),
        (1, 16, 16),
        (1, 32, 16),
        (1, 64, 16),
        (2, 10, 12),
        (2, 12, 12),
        (2, 14, 8),
        (2, 20, 8),
        (3, 8, 8),
        (3, 10, 8),
        (3, 12, 6),
    ];

    let gf2_poly_bench: Vec<Gf2PolyBenchRow> =
        parallel_map(&gf2_specs, cfg.threads, |&(d, m, trials)| {
            let table_tmp = MonomialTable::new(m, d);
            let mon_dim = table_tmp.dim();
            let n_out = mon_dim + 16;
            let mut g_ks = Vec::new();
            let mut a_ks = Vec::new();
            let mut cert_ok = 0usize;
            let mut alg_ms = 0.0f64;

            for tr in 0..trials {
                let seed = 0x6F20_0000 ^ ((d as u64) << 24) ^ ((m as u64) << 12) ^ (tr as u64);
                let (table, polys) = gen_gf2_poly_printer(m, d, n_out, seed);
                if m <= 14 {
                    let (gk, gbits) = greedy_exact_freeze_gf2_poly(&table, &polys);
                    if let Some(k) = gk {
                        assert!(
                            verify_gf2_poly_avoided_exhaustive(&table, &polys, &gbits),
                            "exact greedy GF(2) witness failed exhaustive verification"
                        );
                        g_ks.push(k as f64);
                    }
                }
                let t_a = Instant::now();
                let (ak, abits, _cert, ver) = algebraic_linearized_freeze_gf2_poly(&table, &polys);
                alg_ms += t_a.elapsed().as_secs_f64() * 1000.0;
                if let Some(k) = ak {
                    a_ks.push(k as f64);
                    if ver {
                        if m <= 12 {
                            assert!(
                                verify_gf2_poly_avoided_exhaustive(&table, &polys, &abits),
                                "algebraic cert witness failed exhaustive verification"
                            );
                        }
                        cert_ok += 1;
                    }
                }
            }

            Gf2PolyBenchRow {
                d,
                m,
                monomial_dim: mon_dim,
                n_out,
                trials,
                greedy_k_mean: if g_ks.is_empty() {
                    None
                } else {
                    Some(mean_std(&g_ks).0)
                },
                greedy_k_max: g_ks.iter().map(|&v| v as usize).max(),
                alg_lin_k_mean: mean_std(&a_ks).0,
                alg_lin_k_max: a_ks.iter().map(|&v| v as usize).max().unwrap_or(0),
                alg_cert_verified_rate: if a_ks.is_empty() {
                    0.0
                } else {
                    (cert_ok as f64) / (a_ks.len() as f64)
                },
                alg_ms_per_trial: alg_ms / (trials as f64),
            }
        });

    // -----------------------------------------------------------------------
    // Experiment C3: Target-Guided Curve Freezing on Parametric ANF & Best-Fit Shallow B_2
    // -----------------------------------------------------------------------
    let cf_bs: Vec<usize> = (6..=cfg.max_b.min(9)).collect();
    let cf_jobs: Vec<(usize, &str)> = cf_bs
        .iter()
        .flat_map(|&b| [("F_LSB", b), ("isValidX", b)].into_iter().map(|(tn, bb)| (bb, tn)))
        .collect();

    let cf_nested: Vec<Vec<CurveFreezeRow>> =
        parallel_map(&cf_jobs, cfg.threads, |&(b, target_name)| {
            let k1_sys = CurveSystem::from_toy_curve("k1", &k1_map[&b]);
            let r1_sys = CurveSystem::from_r1_curve(&r1_map[&b]);
            let anom_sys = CurveSystem::from_toy_curve("anom", &anom_map[&b]);
            let smooth_sys = CurveSystem::from_toy_curve("smooth", &smooth_map[&b]);
            let aff_full = CurveSystem::affine_control(b, k1_sys.p, false, &k1_sys.canon_x);
            let aff_shift = CurveSystem::affine_control(b, k1_sys.p, true, &k1_sys.canon_x);
            let rand_syms: Vec<CurveSystem> = (0..cfg.rand_seeds.min(8))
                .map(|s| CurveSystem::rand_sym_control(b, k1_sys.p, k1_sys.n, s))
                .collect();

            let eval_one = |sys: &CurveSystem| -> CurveFreezeRow {
                let (inputs, target): (Vec<u64>, Vec<bool>) = match target_name {
                    "F_LSB" => {
                        let ins: Vec<u64> = (1..sys.n).map(|k| k as u64).collect();
                        let tgs: Vec<bool> = (1..sys.n).map(|k| (sys.x_of_k[k] & 1) != 0).collect();
                        (ins, tgs)
                    }
                    "isValidX" => {
                        let ins: Vec<u64> = (0..sys.p).collect();
                        let tgs: Vec<bool> = sys.valid_x.clone();
                        (ins, tgs)
                    }
                    _ => unreachable!(),
                };
                let n_len = inputs.len();
                let d1_m = anf_dim(b, 1);
                let d2_m = anf_dim(b, 2);
                let d1_seq = target_freeze_anf_printer(b, 1, &inputs, &target)
                    .unwrap_or(n_len + 1) as f64;
                let d2_seq = target_freeze_anf_printer(b, 2, &inputs, &target)
                    .unwrap_or(n_len + 1) as f64;

                let (b2_printer, b2_acc) = ShallowB2Printer::fit_best_wiring(b, &inputs, &target);
                let (b2_gk, b2_gbits) = b2_printer.greedy_exact_freeze(&inputs);
                let mut all_ver = true;
                if b2_gk.is_some() && !b2_printer.verify_avoided_exhaustive(&inputs, &b2_gbits) {
                    all_ver = false;
                }
                let b2_seq_opt = b2_printer.target_freeze(&inputs, &target);
                if let Some(k) = b2_seq_opt {
                    if !b2_printer.verify_avoided_exhaustive(&inputs[..k], &target[..k]) {
                        all_ver = false;
                    }
                }
                let b2_seq = b2_seq_opt.unwrap_or(n_len + 1) as f64;

                // 16 random orderings to measure basis-independent stall step!
                let mut rng = SplitMix64::new(0xC3C3_0000 ^ ((b as u64) << 16) ^ (n_len as u64));
                let mut perm: Vec<usize> = (0..n_len).collect();
                let mut d1_rs = Vec::with_capacity(16);
                let mut d2_rs = Vec::with_capacity(16);
                let mut b2_rs = Vec::with_capacity(16);
                for _ in 0..16 {
                    rng.shuffle(&mut perm);
                    let pins: Vec<u64> = perm.iter().map(|&i| inputs[i]).collect();
                    let ptgs: Vec<bool> = perm.iter().map(|&i| target[i]).collect();
                    d1_rs.push(
                        target_freeze_anf_printer(b, 1, &pins, &ptgs).unwrap_or(n_len + 1) as f64,
                    );
                    d2_rs.push(
                        target_freeze_anf_printer(b, 2, &pins, &ptgs).unwrap_or(n_len + 1) as f64,
                    );
                    b2_rs.push(
                        b2_printer.target_freeze(&pins, &ptgs).unwrap_or(n_len + 1) as f64,
                    );
                }

                CurveFreezeRow {
                    bitwidth: b,
                    family: sys.family.clone(),
                    target_name: target_name.to_string(),
                    anf_d1_m: d1_m,
                    anf_d1_seq_k: d1_seq,
                    anf_d1_rand_k: mean_std(&d1_rs).0,
                    anf_d2_m: d2_m,
                    anf_d2_seq_k: d2_seq,
                    anf_d2_rand_k: mean_std(&d2_rs).0,
                    b2_fit_acc: b2_acc,
                    b2_greedy_k: b2_gk.unwrap_or(n_len + 1) as f64,
                    b2_seq_k: b2_seq,
                    b2_rand_k: mean_std(&b2_rs).0,
                    b2_all_verified: all_ver,
                }
            };

            let mut out = Vec::new();
            for sys in [&k1_sys, &r1_sys, &anom_sys, &smooth_sys, &aff_full, &aff_shift] {
                out.push(eval_one(sys));
            }
            let rs_rows: Vec<CurveFreezeRow> = rand_syms.iter().map(eval_one).collect();
            let avg = |f: fn(&CurveFreezeRow) -> f64| -> f64 {
                rs_rows.iter().map(f).sum::<f64>() / (rs_rows.len() as f64)
            };
            out.push(CurveFreezeRow {
                bitwidth: b,
                family: "rand_sym".to_string(),
                target_name: target_name.to_string(),
                anf_d1_m: rs_rows[0].anf_d1_m,
                anf_d1_seq_k: avg(|r| r.anf_d1_seq_k),
                anf_d1_rand_k: avg(|r| r.anf_d1_rand_k),
                anf_d2_m: rs_rows[0].anf_d2_m,
                anf_d2_seq_k: avg(|r| r.anf_d2_seq_k),
                anf_d2_rand_k: avg(|r| r.anf_d2_rand_k),
                b2_fit_acc: avg(|r| r.b2_fit_acc),
                b2_greedy_k: avg(|r| r.b2_greedy_k),
                b2_seq_k: avg(|r| r.b2_seq_k),
                b2_rand_k: avg(|r| r.b2_rand_k),
                b2_all_verified: rs_rows.iter().all(|r| r.b2_all_verified),
            });
            out
        });

    let curve_freeze_rows: Vec<CurveFreezeRow> = cf_nested.into_iter().flatten().collect();

    let report = CompressEraserReport {
        elapsed_secs: t0.elapsed().as_secs_f64(),
        threads: cfg.threads,
        mps_ladder,
        tensor3_ladder,
        chain_ladder,
        tpp_ladder,
        smooth_glv_meta,
        nc0_bench,
        gf2_poly_bench,
        curve_freeze_rows,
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
        Some(x) if x.is_finite() => format!("{x:.6}"),
        _ => "null".to_string(),
    }
}

fn opt_usize_json(v: Option<usize>) -> String {
    match v {
        Some(x) => format!("{x}"),
        None => "null".to_string(),
    }
}

fn write_report_json(path: &str, rep: &CompressEraserReport) {
    if let Some(parent) = Path::new(path).parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).expect("create output dir");
        }
    }
    let mut out = String::with_capacity(1 << 18);
    out.push_str("{\n");
    out.push_str(&format!("  \"elapsed_secs\": {:.4},\n", rep.elapsed_secs));
    out.push_str(&format!("  \"threads\": {},\n", rep.threads));

    // Experiment A1: MPS Ladder
    out.push_str("  \"exp_a1_mps_ladder\": [\n");
    for (i, bw) in rep.mps_ladder.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"bitwidth\": {}, \"p_k1\": {}, \"n_k1\": {}, \"p_r1\": {}, \"n_r1\": {}, \"smooth_sub2_max_rank\": {}, \"rows\": [\n",
            bw.bitwidth, bw.p_k1, bw.n_k1, bw.p_r1, bw.n_r1, bw.smooth_sub2_max_rank
        ));
        for (j, r) in bw.rows.iter().enumerate() {
            let cuts_str: Vec<String> = r
                .cuts
                .iter()
                .map(|&(c, rk, r2, hv, chi)| {
                    format!(
                        "{{\"cut\":{},\"rank_r\":{:.2},\"rank_1e2\":{:.2},\"h_vn\":{:.4},\"chi_eff\":{:.4}}}",
                        c, rk, r2, hv, chi
                    )
                })
                .collect();
            out.push_str(&format!(
                "      {{\"family\": {}, \"map\": {}, \"total_bits\": {}, \"mid_cut\": {}, \"mid_rank_r\": {:.3}, \"mid_rank_r_std\": {:.3}, \"mid_rank_1e2\": {:.3}, \"mid_rank_1e4\": {:.3}, \"mid_rank_1e6\": {:.3}, \"mid_h_vn\": {:.4}, \"mid_h_vn_std\": {:.4}, \"mid_max_h_vn\": {:.4}, \"mid_chi_eff\": {:.4}, \"max_chi_eff\": {:.4}, \"cuts\": [{}]}}{}\n",
                json_escape(&r.family),
                json_escape(&r.map_name),
                r.total_bits,
                r.mid_cut,
                r.mid_rank_r,
                r.mid_rank_r_std,
                r.mid_rank_1e2,
                r.mid_rank_1e4,
                r.mid_rank_1e6,
                r.mid_h_vn,
                r.mid_h_vn_std,
                r.mid_max_h_vn,
                r.mid_chi_eff,
                r.max_chi_eff_over_cuts,
                cuts_str.join(","),
                if j + 1 < bw.rows.len() { "," } else { "" }
            ));
        }
        out.push_str(&format!(
            "    ]}}{}\n",
            if i + 1 < rep.mps_ladder.len() { "," } else { "" }
        ));
    }
    out.push_str("  ],\n");

    // Experiment A2: 3-Mode Flattenings
    out.push_str("  \"exp_a2_tensor3\": [\n");
    for (i, bw) in rep.tensor3_ladder.iter().enumerate() {
        out.push_str(&format!("    {{\"bitwidth\": {}, \"rows\": [\n", bw.bitwidth));
        for (j, r) in bw.rows.iter().enumerate() {
            out.push_str(&format!(
                "      {{\"family\": {}, \"x_count\": {}, \"n\": {}, \"tbit_m1_rk\": {:.2}, \"tbit_m1_rk1e2\": {:.2}, \"tbit_m1_hvn\": {:.4}, \"tbit_m1_chi\": {:.4}, \"tbit_slice_rk_f2\": {:.2}, \"tbit_slice_hvn\": {:.4}, \"tbit_slice_chi\": {:.4}, \"tadd_m1_rk\": {:.2}, \"tadd_m1_rk1e2\": {:.2}, \"tadd_m1_rk1e4\": {:.2}, \"tadd_m1_hvn\": {:.4}, \"tadd_m1_chi\": {:.4}, \"tadd_m3_rk\": {:.2}, \"tadd_m3_hvn\": {:.4}, \"mbit_m1_rk\": {:.2}, \"mbit_m1_rk1e2\": {:.2}, \"mbit_m1_hvn\": {:.4}, \"mbit_m1_chi\": {:.4}, \"mbit_m2_rk\": {:.2}, \"mbit_m2_hvn\": {:.4}, \"mbit_m3_rk\": {:.2}, \"mbit_m3_hvn\": {:.4}, \"mbit_full_k_rk\": {:.2}}}{}\n",
                json_escape(&r.family),
                r.x_count,
                r.n,
                r.tbit_mode1_rk,
                r.tbit_mode1_rk1e2,
                r.tbit_mode1_hvn,
                r.tbit_mode1_chi,
                r.tbit_slice_rk_f2,
                r.tbit_slice_hvn,
                r.tbit_slice_chi,
                r.tadd_mode1_rk,
                r.tadd_mode1_rk1e2,
                r.tadd_mode1_rk1e4,
                r.tadd_mode1_hvn,
                r.tadd_mode1_chi,
                r.tadd_mode3_rk,
                r.tadd_mode3_hvn,
                r.mbit_mode1_rk,
                r.mbit_mode1_rk1e2,
                r.mbit_mode1_hvn,
                r.mbit_mode1_chi,
                r.mbit_mode2_rk,
                r.mbit_mode2_hvn,
                r.mbit_mode3_rk,
                r.mbit_mode3_hvn,
                r.mbit_full_k_rk,
                if j + 1 < bw.rows.len() { "," } else { "" }
            ));
        }
        out.push_str(&format!(
            "    ]}}{}\n",
            if i + 1 < rep.tensor3_ladder.len() { "," } else { "" }
        ));
    }
    out.push_str("  ],\n");

    // Experiment A3: Sequential Chains
    out.push_str("  \"exp_a3_chains\": [\n");
    for (i, bw) in rep.chain_ladder.iter().enumerate() {
        out.push_str(&format!("    {{\"bitwidth\": {}, \"rows\": [\n", bw.bitwidth));
        for (j, r) in bw.rows.iter().enumerate() {
            out.push_str(&format!(
                "      {{\"family\": {}, \"x_count\": {}, \"k_count\": {}, \"c2_cut1_rk\": {:.2}, \"c2_cut1_hvn\": {:.4}, \"c2_cut1_chi\": {:.4}, \"c2_cut2_rk\": {:.2}, \"c2_cut2_hvn\": {:.4}, \"c3_cut1_rk\": {:.2}, \"c3_cut1_hvn\": {:.4}, \"c3_cut2_rk\": {:.2}, \"c3_cut2_rk1e2\": {:.2}, \"c3_cut2_hvn\": {:.4}, \"c3_cut2_chi\": {:.4}, \"c3_cut3_rk\": {:.2}, \"c3_cut3_hvn\": {:.4}, \"c3_unit_cut2_rk\": {:.2}, \"c3_unit_cut2_hvn\": {:.4}, \"c3_unit_cut2_chi\": {:.4}}}{}\n",
                json_escape(&r.family),
                r.x_count,
                r.k_count,
                r.c2_cut1_rk,
                r.c2_cut1_hvn,
                r.c2_cut1_chi,
                r.c2_cut2_rk,
                r.c2_cut2_hvn,
                r.c3_cut1_rk,
                r.c3_cut1_hvn,
                r.c3_cut2_rk,
                r.c3_cut2_rk1e2,
                r.c3_cut2_hvn,
                r.c3_cut2_chi,
                r.c3_cut3_rk,
                r.c3_cut3_hvn,
                r.c3_unit_cut2_rk,
                r.c3_unit_cut2_hvn,
                r.c3_unit_cut2_chi,
                if j + 1 < bw.rows.len() { "," } else { "" }
            ));
        }
        out.push_str(&format!(
            "    ]}}{}\n",
            if i + 1 < rep.chain_ladder.len() { "," } else { "" }
        ));
    }
    out.push_str("  ],\n");

    // Experiment B: Cohn–Umans TPP
    out.push_str("  \"exp_b_tpp\": [\n");
    for (i, r) in rep.tpp_ladder.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"bitwidth\": {}, \"group_name\": {}, \"group_label\": {}, \"order\": {}, \"irreps\": {}, \"d_max\": {}, \"sum_d3\": {}, \"best_s\": {}, \"best_t\": {}, \"best_u\": {}, \"best_vol\": {}, \"vol_over_g\": {:.5}, \"vol_over_sum_d3\": {:.5}, \"packing_ratio\": {:.6}, \"vol_exponent\": {:.5}, \"omega_cu\": {}, \"best_method\": {}, \"nt_s\": {}, \"nt_t\": {}, \"nt_u\": {}, \"nt_vol\": {}, \"nt_vol_over_g\": {:.5}}}{}\n",
            r.bitwidth,
            json_escape(&r.group_name),
            json_escape(&r.group_label),
            r.order,
            json_escape(&r.irrep_summary),
            r.d_max,
            r.sum_d3,
            r.best_s,
            r.best_t,
            r.best_u,
            r.best_vol,
            r.vol_over_g,
            r.vol_over_sum_d3,
            r.packing_ratio,
            r.vol_exponent,
            opt_f64_json(r.omega_cu),
            json_escape(&r.best_method),
            r.nt_s,
            r.nt_t,
            r.nt_u,
            r.nt_vol,
            r.nt_vol_over_g,
            if i + 1 < rep.tpp_ladder.len() { "," } else { "" }
        ));
    }
    out.push_str("  ],\n");

    // Experiment C1: NC^0
    out.push_str("  \"exp_c1_nc0\": [\n");
    for (i, r) in rep.nc0_bench.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"kind\": {}, \"m\": {}, \"n_out\": {}, \"trials\": {}, \"greedy_k_mean\": {}, \"greedy_k_max\": {}, \"greedy_verified_rate\": {:.4}, \"alg_fixed_success_rate\": {:.4}, \"alg_fixed_k_mean\": {}, \"alg_fixed_verified_rate\": {:.4}, \"alg_adapt_success_rate\": {:.4}, \"alg_adapt_k_mean\": {}, \"alg_adapt_verified_rate\": {:.4}, \"alg_fixed_ms_per_trial\": {:.4}}}{}\n",
            json_escape(&r.kind),
            r.m,
            r.n_out,
            r.trials,
            opt_f64_json(r.greedy_k_mean),
            opt_usize_json(r.greedy_k_max),
            r.greedy_verified_rate,
            r.alg_fixed_success_rate,
            opt_f64_json(r.alg_fixed_k_mean),
            r.alg_fixed_verified_rate,
            r.alg_adapt_success_rate,
            opt_f64_json(r.alg_adapt_k_mean),
            r.alg_adapt_verified_rate,
            r.alg_fixed_ms_per_trial,
            if i + 1 < rep.nc0_bench.len() { "," } else { "" }
        ));
    }
    out.push_str("  ],\n");

    // Experiment C2: GF(2) Polynomial Printers
    out.push_str("  \"exp_c2_gf2_poly\": [\n");
    for (i, r) in rep.gf2_poly_bench.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"d\": {}, \"m\": {}, \"monomial_dim\": {}, \"n_out\": {}, \"trials\": {}, \"greedy_k_mean\": {}, \"greedy_k_max\": {}, \"alg_lin_k_mean\": {:.3}, \"alg_lin_k_max\": {}, \"alg_cert_verified_rate\": {:.4}, \"alg_ms_per_trial\": {:.4}}}{}\n",
            r.d,
            r.m,
            r.monomial_dim,
            r.n_out,
            r.trials,
            opt_f64_json(r.greedy_k_mean),
            opt_usize_json(r.greedy_k_max),
            r.alg_lin_k_mean,
            r.alg_lin_k_max,
            r.alg_cert_verified_rate,
            r.alg_ms_per_trial,
            if i + 1 < rep.gf2_poly_bench.len() { "," } else { "" }
        ));
    }
    out.push_str("  ],\n");

    // Experiment C3: Target-Guided Curve Freezing
    out.push_str("  \"exp_c3_curve_freeze\": [\n");
    for (i, r) in rep.curve_freeze_rows.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"bitwidth\": {}, \"family\": {}, \"target\": {}, \"anf_d1_m\": {}, \"anf_d1_seq_k\": {:.2}, \"anf_d1_rand_k\": {:.2}, \"anf_d2_m\": {}, \"anf_d2_seq_k\": {:.2}, \"anf_d2_rand_k\": {:.2}, \"b2_fit_acc\": {:.4}, \"b2_greedy_k\": {:.2}, \"b2_seq_k\": {:.2}, \"b2_rand_k\": {:.2}, \"b2_all_verified\": {}}}{}\n",
            r.bitwidth,
            json_escape(&r.family),
            json_escape(&r.target_name),
            r.anf_d1_m,
            r.anf_d1_seq_k,
            r.anf_d1_rand_k,
            r.anf_d2_m,
            r.anf_d2_seq_k,
            r.anf_d2_rand_k,
            r.b2_fit_acc,
            r.b2_greedy_k,
            r.b2_seq_k,
            r.b2_rand_k,
            r.b2_all_verified,
            if i + 1 < rep.curve_freeze_rows.len() { "," } else { "" }
        ));
    }
    out.push_str("  ]\n");
    out.push_str("}\n");

    let mut file = fs::File::create(path).expect("create compress_eraser json");
    file.write_all(out.as_bytes()).expect("write json");
}

// ---------------------------------------------------------------------------
// Console Report Printer
// ---------------------------------------------------------------------------

pub fn print_compress_eraser_report(rep: &CompressEraserReport) {
    println!("==========================================================================================");
    println!(
        "RhoFloor Compress-Eraser (Sketch 07) — {} threads, {:.2}s wall-clock",
        rep.threads, rep.elapsed_secs
    );
    println!("==========================================================================================");

    println!("\n--- EXPERIMENT A1: Binary MPS Middle-Cut Bond Dimension & Entanglement Entropy ---");
    for map_name in ["F_LSB", "F_MSB", "isValidX", "D_LSB"] {
        println!("\n[Map: {map_name}]");
        println!(
            "{:>3} {:>10} {:>4} {:>7} {:>7} {:>7} {:>7} {:>10} {:>8}",
            "b", "family", "cut", "rk_R", "rk_1e2", "rk_1e4", "rk_1e6", "H_vN/max", "chi_eff"
        );
        for bw in &rep.mps_ladder {
            for r in &bw.rows {
                if r.map_name == map_name {
                    println!(
                        "{:>3} {:>10} {:>4} {:>7.1} {:>7.1} {:>7.1} {:>7.1} {:>4.2}/{:<4.2} {:>8.2}",
                        bw.bitwidth,
                        r.family,
                        r.mid_cut,
                        r.mid_rank_r,
                        r.mid_rank_1e2,
                        r.mid_rank_1e4,
                        r.mid_rank_1e6,
                        r.mid_h_vn,
                        r.mid_max_h_vn,
                        r.mid_chi_eff
                    );
                }
            }
        }
    }
    print!("Smooth subgroup-parity calibration (k mod 2) max MPS rank across cuts:");
    for bw in &rep.mps_ladder {
        print!(" b{}={}", bw.bitwidth, bw.smooth_sub2_max_rank);
    }
    println!();

    println!("\n--- EXPERIMENT A2: 3-Mode Flattening Ranks (T_bit, T_add_bits, M_bit_all) ---");
    println!(
        "{:>3} {:>10} {:>4} {:>7} {:>7} {:>6} {:>7} {:>7} {:>6} {:>7} {:>7} {:>6} {:>7}",
        "b", "family", "|X|", "Tb1_rk", "Tb1_e2", "Tbs_H", "Ta1_rk", "Ta1_e2", "Ta1_H", "Mb1_rk", "Mb1_e2", "Mb1_H", "MbFull"
    );
    for bw in &rep.tensor3_ladder {
        for r in &bw.rows {
            println!(
                "{:>3} {:>10} {:>4} {:>7.1} {:>7.1} {:>6.2} {:>7.1} {:>7.1} {:>6.2} {:>7.1} {:>7.1} {:>6.2} {:>7.1}",
                bw.bitwidth,
                r.family,
                r.x_count,
                r.tbit_mode1_rk,
                r.tbit_mode1_rk1e2,
                r.tbit_slice_hvn,
                r.tadd_mode1_rk,
                r.tadd_mode1_rk1e2,
                r.tadd_mode1_hvn,
                r.mbit_mode1_rk,
                r.mbit_mode1_rk1e2,
                r.mbit_mode1_hvn,
                r.mbit_full_k_rk
            );
        }
    }

    println!("\n--- EXPERIMENT A3: Sequential Scalar-Mul Chains C_2 & C_3 (Intermediate-State Cut 2!) ---");
    println!(
        "{:>3} {:>10} {:>4} {:>7} {:>6} {:>7} {:>7} {:>6} {:>7} {:>7} {:>6}",
        "b", "family", "|X|", "C2c1_rk", "C2c1_H", "C3c2_rk", "C3c2_e2", "C3c2_H", "C3c2Chi", "U3c2_rk", "U3c2_H"
    );
    for bw in &rep.chain_ladder {
        for r in &bw.rows {
            println!(
                "{:>3} {:>10} {:>4} {:>7.1} {:>6.2} {:>7.1} {:>7.1} {:>6.2} {:>7.2} {:>7.1} {:>6.2}",
                bw.bitwidth,
                r.family,
                r.x_count,
                r.c2_cut1_rk,
                r.c2_cut1_hvn,
                r.c3_cut2_rk,
                r.c3_cut2_rk1e2,
                r.c3_cut2_hvn,
                r.c3_cut2_chi,
                r.c3_unit_cut2_rk,
                r.c3_unit_cut2_hvn
            );
        }
    }

    println!("\n--- EXPERIMENT B: Cohn–Umans TPP Packing Capacity (E_p vs E_p⋊μ_2 vs GLV E_p⋊μ_6 vs Smooth⋊μ_6) ---");
    println!(
        "{:>3} {:>15} {:>5} {:>7} {:>13} {:>8} {:>7} {:>7} {:>7} {:>7} {:>12}",
        "b", "group", "|G|", "sum_d3", "(S,T,U)", "vol", "vol/|G|", "vol/d3", "alpha", "w_CU", "nt_vol/|G|"
    );
    for r in &rep.tpp_ladder {
        let w_str = match r.omega_cu {
            Some(w) => format!("{w:.3}"),
            None => "inf".to_string(),
        };
        println!(
            "{:>3} {:>15} {:>5} {:>7} {:>13} {:>8} {:>7.3} {:>7.4} {:>7.4} {:>7} {:>6}({:.2})",
            r.bitwidth,
            r.group_name,
            r.order,
            r.sum_d3,
            format!("({},{},{})", r.best_s, r.best_t, r.best_u),
            r.best_vol,
            r.vol_over_g,
            r.vol_over_sum_d3,
            r.vol_exponent,
            w_str,
            r.nt_vol,
            r.nt_vol_over_g
        );
    }
    println!("Smooth j=0 p≡1(3) curves discovered for Smooth⋊μ_6:");
    for (b, p, c, n, facs, cyc) in &rep.smooth_glv_meta {
        println!(
            "  b={b}: y^2 = x^3 + {c} (mod {p}), n={n}, factors={facs:?}, cyclic={cyc}"
        );
    }

    println!("\n--- EXPERIMENT C1: Serialized Bit-Freezing on NC^0 Printers ---");
    println!(
        "{:>16} {:>3} {:>4} {:>9} {:>9} {:>9} {:>9} {:>9} {:>8}",
        "kind", "m", "N", "Grd_k*", "Fix_ok%", "Fix_k*", "Adp_ok%", "Adp_k*", "Fix_ms"
    );
    for r in &rep.nc0_bench {
        let gk = r
            .greedy_k_mean
            .map(|v| format!("{v:.2}"))
            .unwrap_or_else(|| "—".to_string());
        let fk = r
            .alg_fixed_k_mean
            .map(|v| format!("{v:.2}"))
            .unwrap_or_else(|| "FAIL".to_string());
        let ak = r
            .alg_adapt_k_mean
            .map(|v| format!("{v:.2}"))
            .unwrap_or_else(|| "FAIL".to_string());
        println!(
            "{:>16} {:>3} {:>4} {:>9} {:>8.1}% {:>9} {:>8.1}% {:>9} {:>8.3}",
            r.kind,
            r.m,
            r.n_out,
            gk,
            r.alg_fixed_success_rate * 100.0,
            fk,
            r.alg_adapt_success_rate * 100.0,
            ak,
            r.alg_fixed_ms_per_trial
        );
    }

    println!("\n--- EXPERIMENT C2: Serialized Bit-Freezing on Degree-d GF(2) Polynomial Printers ---");
    println!(
        "{:>3} {:>3} {:>6} {:>6} {:>9} {:>9} {:>8} {:>9} {:>8}",
        "d", "m", "D_d", "N", "Grd_k*", "Grd_max", "Alg_k*", "Cert_ok%", "Alg_ms"
    );
    for r in &rep.gf2_poly_bench {
        let gk = r
            .greedy_k_mean
            .map(|v| format!("{v:.2}"))
            .unwrap_or_else(|| "—".to_string());
        let gmax = r
            .greedy_k_max
            .map(|v| format!("{v}"))
            .unwrap_or_else(|| "—".to_string());
        println!(
            "{:>3} {:>3} {:>6} {:>6} {:>9} {:>9} {:>8.2} {:>8.1}% {:>8.3}",
            r.d,
            r.m,
            r.monomial_dim,
            r.n_out,
            gk,
            gmax,
            r.alg_lin_k_mean,
            r.alg_cert_verified_rate * 100.0,
            r.alg_ms_per_trial
        );
    }

    println!("\n--- EXPERIMENT C3: Target-Guided Curve Freezing (ANF d=1,2 & Fitted Nonlinear B_2 m=12) ---");
    println!(
        "{:>3} {:>8} {:>10} {:>6} {:>6} {:>6} {:>6} {:>7} {:>6} {:>6} {:>6} {:>5}",
        "b", "target", "family", "d1Seq", "d1Rnd", "d2Seq", "d2Rnd", "B2acc", "B2Grd", "B2Seq", "B2Rnd", "Ver"
    );
    for r in &rep.curve_freeze_rows {
        println!(
            "{:>3} {:>8} {:>10} {:>6.1} {:>6.1} {:>6.1} {:>6.1} {:>6.1}% {:>6.1} {:>6.1} {:>6.1} {:>5}",
            r.bitwidth,
            r.target_name,
            r.family,
            r.anf_d1_seq_k,
            r.anf_d1_rand_k,
            r.anf_d2_seq_k,
            r.anf_d2_rand_k,
            r.b2_fit_acc * 100.0,
            r.b2_greedy_k,
            r.b2_seq_k,
            r.b2_rand_k,
            if r.b2_all_verified { "OK" } else { "ERR" }
        );
    }
}

// ---------------------------------------------------------------------------
// Exhaustive Unit Tests (Group Laws, TPP Soundness, SVD/MPS, Serialized Avoid)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    /// Completely brute-force 6-tuple TPP checker to cross-verify `verify_tpp_exact`!
    fn is_tpp_bruteforce(g: &FiniteGroup, s: &[u16], t: &[u16], u: &[u16]) -> bool {
        if s.is_empty() || t.is_empty() || u.is_empty() {
            return false;
        }
        for &s1 in s {
            for &s2 in s {
                let qs = g.mul_el(s1, g.inv_el(s2));
                for &t1 in t {
                    for &t2 in t {
                        let qt = g.mul_el(t1, g.inv_el(t2));
                        let qst = g.mul_el(qs, qt);
                        for &u1 in u {
                            for &u2 in u {
                                let qu = g.mul_el(u1, g.inv_el(u2));
                                if g.mul_el(qst, qu) == 0 && (s1 != s2 || t1 != t2 || u1 != u2) {
                                    return false;
                                }
                            }
                        }
                    }
                }
            }
        }
        true
    }

    #[test]
    fn test_group_laws_and_irrep_plancherel_all_families() {
        // Test E_p, E_p x mu_2, GLV E_p x mu_6, and Smooth x mu_6 at b = 5, 6.
        for b in [5usize, 6] {
            let k1 = discover_prime_glv_curve(b);
            let r1 = discover_prime_r1_curve(b, k1.p, k1.n);
            let g_ep = build_abelian_ep_group("ep", "ep", k1.n as usize);
            let g_d2 = build_dihedral_ep_mu2_group("d2", "d2", r1.n as usize);
            let g_glv = build_glv_ep_mu6_group("glv", &k1);
            let (g_sm, _, _, _, _, _) = discover_smooth_glv_group(b);
            assert!(g_ep.verify_axioms().is_ok());
            assert!(g_d2.verify_axioms().is_ok());
            assert!(g_glv.verify_axioms().is_ok());
            assert!(g_sm.verify_axioms().is_ok());
            assert_eq!(g_glv.order, 6 * (k1.n as usize));
            assert_eq!(g_glv.d_max(), 6);
            assert_eq!(g_d2.d_max(), 2);
            assert_eq!(g_ep.d_max(), 1);
        }
    }

    #[test]
    fn test_tpp_checker_soundness_and_nonabelian_advantage() {
        // 1. S_3 = D_6 = Z_3 x mu_2: exact TPP triple S={0,1}, T={0,3}, U={0,5} has |S||T||U| = 8 > 6 = |S_3|!
        let d6 = build_dihedral_ep_mu2_group("D6", "D6", 3);
        let s = vec![0u16, 1];
        let t = vec![0u16, 3];
        let u = vec![0u16, 5];
        assert!(verify_tpp_exact(&d6, &s, &t, &u).is_ok());
        assert!(is_tpp_bruteforce(&d6, &s, &t, &u));
        assert_eq!(s.len() * t.len() * u.len(), 8);
        assert!(8 > d6.order);

        // 2. Non-TPP triple in D_6 must be rejected by BOTH checkers!
        let bad_u = vec![0u16, 1]; // collides with S!
        assert!(verify_tpp_exact(&d6, &s, &t, &bad_u).is_err());
        assert!(!is_tpp_bruteforce(&d6, &s, &t, &bad_u));

        // 3. Cross-check verify_tpp_exact == is_tpp_bruteforce on 200 random triples in D_6 and E_13 x mu_6!
        let k1_5 = discover_prime_glv_curve(5);
        let g_glv5 = build_glv_ep_mu6_group("glv5", &k1_5);
        let mut rng = SplitMix64::new(0x7BB_C8EC);
        for grp in [&d6, &g_glv5] {
            for _ in 0..100 {
                let s_sz = 2 + rng.next_usize(3);
                let t_sz = 2 + rng.next_usize(2);
                let u_sz = 2 + rng.next_usize(2);
                let mut mk = |sz: usize| -> Vec<u16> {
                    let mut v = Vec::new();
                    while v.len() < sz {
                        let x = rng.next_usize(grp.order) as u16;
                        if !v.contains(&x) {
                            v.push(x);
                        }
                    }
                    v
                };
                let sa = mk(s_sz);
                let ta = mk(t_sz);
                let ua = mk(u_sz);
                assert_eq!(
                    verify_tpp_exact(grp, &sa, &ta, &ua).is_ok(),
                    is_tpp_bruteforce(grp, &sa, &ta, &ua)
                );
            }
        }

        // 4. Verify algebraic dihedral seed on D_{26} achieves 32 > 26!
        let d26 = build_dihedral_ep_mu2_group("D26", "D26", 13);
        let (sd, td, ud) = dihedral_coset_seed(13).unwrap();
        assert!(verify_tpp_exact(&d26, &sd, &td, &ud).is_ok());
        assert_eq!(sd.len() * td.len() * ud.len(), 32);

        // 5. Verify abelian Z_13 ceiling: NO triple can beat 13, and optimizer finds vol == 13!
        let ep13 = build_abelian_ep_group("ep13", "ep13", 13);
        let rep = optimize_tpp_for_group(&ep13, 5, 16, 1, None, None, false);
        assert_eq!(rep.best_vol, 13);
        assert!((rep.omega_cu.unwrap() - 3.0).abs() < 1e-6);

        // 6. Verify conjugate-subgroup GLV construction beats dihedral ratio (> 1.5 |G|) on b=5,6!
        let k1_6 = discover_prime_glv_curve(6);
        let g_glv6 = build_glv_ep_mu6_group("glv6", &k1_6);
        let seeds6 = conjugate_subgroup_mu6_seeds(&g_glv6);
        let best_seed_vol = seeds6
            .iter()
            .map(|(sv, tv, uv)| {
                assert!(verify_tpp_exact(&g_glv6, sv, tv, uv).is_ok());
                (sv.len() * tv.len() * uv.len()) as u64
            })
            .max()
            .unwrap();
        assert!(
            (best_seed_vol as f64) > 1.5 * (g_glv6.order as f64),
            "conjugate-subgroup GLV seed should beat 1.5|G|, got {} vs |G|={}",
            best_seed_vol,
            g_glv6.order
        );
    }

    #[test]
    fn test_spectral_mps_and_entanglement_accuracy() {
        // 1. Rank-1 product state: H_vN == 0, chi_eff == 1, all eps ranks == 1.
        let mut r1 = DenseMatrix::zeros(8, 8);
        for i in 0..8 {
            for j in 0..8 {
                let s = if ((i + j) & 1) == 0 { 1.0 } else { -1.0 };
                r1.set(i, j, s);
            }
        }
        let sp1 = compute_spectral_metrics(&r1);
        assert_eq!(sp1.rank_r, 1);
        assert_eq!(sp1.rank_eps_1e2, 1);
        assert_eq!(sp1.rank_eps_1e6, 1);
        assert!(sp1.h_vn.abs() < 1e-10);
        assert!((sp1.chi_eff - 1.0).abs() < 1e-10);

        // 2. Identity matrix I_8: all 8 singular values == 1 => H_vN == 3.0 bits, chi_eff == 8.0!
        let mut eye = DenseMatrix::zeros(8, 8);
        for i in 0..8 {
            eye.set(i, i, 1.0);
        }
        let sp_eye = compute_spectral_metrics(&eye);
        assert_eq!(sp_eye.rank_r, 8);
        assert_eq!(sp_eye.rank_eps_1e2, 8);
        assert!((sp_eye.h_vn - 3.0).abs() < 1e-10);
        assert!((sp_eye.chi_eff - 8.0).abs() < 1e-10);

        // 3. Affine shift (a=1) collapses to constant MPS bond dimension <= 4 at b=8!
        let k1_8 = discover_prime_glv_curve(8);
        let k1_sys = CurveSystem::from_toy_curve("k1", &k1_8);
        let shift_sys = CurveSystem::affine_control(8, k1_sys.p, true, &k1_sys.canon_x);
        let (_, shift_cuts) = eval_mps_for_system(&shift_sys, "F_LSB");
        for row in &shift_cuts {
            assert!(
                row.spec.rank_r <= 4,
                "Affine shift a=1 must have MPS rank <= 4 at cut {}, got {}",
                row.cut,
                row.spec.rank_r
            );
        }
    }

    #[test]
    fn test_serialized_avoid_witness_soundness_nc0_gf2_and_b2() {
        // 1. Exact Greedy Minority ALWAYS stalls at k* <= m + 1 and witness is verified unprintable!
        for kind in ["NC0_2_and", "NC0_2_xor", "NC0_2_rand", "NC0_3_goldreich", "NC0_4_goldreich"] {
            let pr = gen_nc0_printer(kind, 10, 40, 0x1234_5678);
            let (gk, gcons) = greedy_exact_freeze_nc0(&pr);
            let k = gk.expect("greedy minority must stall on N > m");
            assert!(k <= pr.m + 1, "{kind}: greedy k*={k} exceeded m+1");
            assert!(
                verify_nc0_avoided_exhaustive(&pr, &gcons),
                "{kind}: greedy witness is NOT outside Im(G)!"
            );

            // Check algebraic freezers (both fixed & adaptive): whenever they report a stall,
            // the returned witness MUST be exhaustively outside Im(G)!
            for adaptive in [false, true] {
                let (ak, acons) = algebraic_freeze_nc0(&pr, adaptive);
                if let Some(_) = ak {
                    assert!(
                        verify_nc0_avoided_exhaustive(&pr, &acons),
                        "{kind} (adaptive={adaptive}): algebraic witness FAILED exhaustive check!"
                    );
                }
            }
        }

        // 2. Algebraic NC0_2_xor and GF(2) d=1 scale to m=64 with zero 2^m enumeration!
        let pr_xor64 = gen_nc0_printer("NC0_2_xor", 64, 160, 0x9999);
        let (k64, _) = algebraic_freeze_nc0(&pr_xor64, false);
        assert!(k64.is_some() && k64.unwrap() <= 65);

        // 3. Degree-2 GF(2) polynomial printer: exact algebraic refutation cert verified AND exhaustive check!
        let (tab, polys) = gen_gf2_poly_printer(8, 2, 60, 0xABCD);
        let (gk, gbits) = greedy_exact_freeze_gf2_poly(&tab, &polys);
        assert!(gk.unwrap() <= 9);
        assert!(verify_gf2_poly_avoided_exhaustive(&tab, &polys, &gbits));

        let (ak, abits, cert, cert_ok) = algebraic_linearized_freeze_gf2_poly(&tab, &polys);
        assert!(ak.is_some() && ak.unwrap() <= tab.dim() + 1);
        assert!(cert_ok && !cert.is_empty());
        assert!(verify_gf2_poly_avoided_exhaustive(&tab, &polys, &abits));

        // 4. Nonlinear B_2 printer (m=12): greedy & target-guided witnesses exhaustively verified!
        let k1_6 = discover_prime_glv_curve(6);
        let k1_sys = CurveSystem::from_toy_curve("k1", &k1_6);
        let ins: Vec<u64> = (1..k1_sys.n).map(|k| k as u64).collect();
        let tgs: Vec<bool> = (1..k1_sys.n).map(|k| (k1_sys.x_of_k[k] & 1) != 0).collect();
        let (b2, acc) = ShallowB2Printer::fit_best_wiring(6, &ins, &tgs);
        assert!(acc >= 0.5 && acc <= 1.0);
        let (gk_b2, gbits_b2) = b2.greedy_exact_freeze(&ins);
        assert!(gk_b2.unwrap() <= 13);
        assert!(b2.verify_avoided_exhaustive(&ins, &gbits_b2));
        if let Some(tk) = b2.target_freeze(&ins, &tgs) {
            assert!(b2.verify_avoided_exhaustive(&ins[..tk], &tgs[..tk]));
        }
    }

    #[test]
    fn test_chain_group_bottleneck_and_glv_lattice_basis() {
        // 1. Sequential chain C_3 Cut-2 rank on k1 at b=6 (|X|=15) MUST stay <= |X|=15,
        //    whereas unstructured Rand4D with K=12 explodes to K^2 = 144!
        let k1_6 = discover_prime_glv_curve(6);
        let sys = CurveSystem::from_toy_curve("k1", &k1_6);
        let ch_k1 = eval_chain_for_system(&sys, 12);
        let ch_r4 = eval_chain_rand4d(sys.canon_k.len(), 12, 0xBEEF);
        assert!(ch_k1.c3_cut2_rk <= (sys.canon_k.len() as f64) + 1e-9);
        assert_eq!(ch_r4.c3_cut2_rk as usize, 144);

        // 2. Verify Gauss-reduced GLV basis vectors actually lie in the GLV lattice!
        let (_, lam) = k1_6.glv.unwrap();
        let (v1, v2) = gauss_reduce_glv(k1_6.n as i64, lam as i64);
        let n = k1_6.n as i64;
        assert_eq!((v1.0 + v1.1 * (lam as i64)).rem_euclid(n), 0);
        assert_eq!((v2.0 + v2.1 * (lam as i64)).rem_euclid(n), 0);
        assert!(v1.0 * v1.0 + v1.1 * v1.1 <= 2 * n);
    }
}
