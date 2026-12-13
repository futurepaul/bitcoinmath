//! `shadow-eraser` — 32-core Empirical Falsification Suite for `sketches/06-shadow-dimension-law.md`.
//!
//! Pure Rust `std` (zero external crates), parallelized across CPU cores with `std::thread::scope`.
//! Empirically tests classical nonnegative shadow rank (`rank_+`), quantum/SDP shadow rank
//! (`rank_psd`), linear rank (`rank_ℝ`, `rank_𝔽₂`), Forster spectral sign-rank, verified fooling
//! sets, exact spectral/exhaustive monochromatic 1-rectangle bounds, and multi-restart HALS+MU NMF
//! across 6 families (`k1`, NIST-style `r1`, Anomalous `n = p`, Smooth-Order, Single-Clock Affine,
//! and Random Permutation + `x`-symmetric random control) for `b = 5..9` plus an extended
//! `M_curve` (`isValidSecpX`) scaling sweep for `b = 5..14`.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::io::Write;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use crate::toy_eraser::{
    ToyCurve, discover_anomalous_curve, discover_prime_glv_curve, discover_smooth_curve,
    gf2_rank_rows, is_prime,
};

// ---------------------------------------------------------------------------
// Configuration
// ---------------------------------------------------------------------------

pub struct ShadowEraserConfig {
    pub threads: usize,
    pub out_path: Option<String>,
    pub rand_seeds: usize,
    pub min_b: usize,
    pub max_b: usize,
    pub nmf_max_b: usize,
    pub nmf_restarts: usize,
    pub nmf_max_iters: usize,
    pub nmf_tol: f64,
    pub ext_curve_max_b: usize,
}

impl Default for ShadowEraserConfig {
    fn default() -> Self {
        Self {
            threads: num_threads(),
            out_path: Some("out/shadow_eraser_report.json".to_string()),
            rand_seeds: 8,
            min_b: 5,
            max_b: 9,
            nmf_max_b: 7,
            nmf_restarts: 6,
            nmf_max_iters: 400,
            nmf_tol: 0.01,
            ext_curve_max_b: 14,
        }
    }
}

fn num_threads() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
}

// ---------------------------------------------------------------------------
// Deterministic PRNG (SplitMix64)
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

    fn next_f64(&mut self) -> f64 {
        // Uniform in (0, 1]
        let v = (self.next_u64() >> 11) as f64 / ((1u64 << 53) as f64);
        v.max(1e-12)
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

// ---------------------------------------------------------------------------
// Modular arithmetic & Verified NIST-style `r1` (`a = -3`) Curve Discovery
// ---------------------------------------------------------------------------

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

fn j_invariant(p: u64, a: u64, c: u64) -> Option<u64> {
    let a3 = mod_pow(a % p, 3, p);
    let c2 = mod_pow(c % p, 2, p);
    let term1 = (4u128 * (a3 as u128)) % (p as u128);
    let disc = (term1 + 27u128 * (c2 as u128)) % (p as u128);
    if disc == 0 {
        return None;
    }
    let num = (1728u128 * term1) % (p as u128);
    let inv_disc = mod_inv(disc as u64, p) as u128;
    Some(((num * inv_disc) % (p as u128)) as u64)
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

fn ec_smul(mut k: u64, mut base: Option<(u64, u64)>, a: u64, p: u64) -> Option<(u64, u64)> {
    let mut acc = None;
    while k > 0 {
        if k & 1 == 1 {
            acc = ec_add(acc, base, a, p);
        }
        base = ec_add(base, base, a, p);
        k >>= 1;
    }
    acc
}

fn count_curve_order(p: u64, a: u64, c: u64) -> u64 {
    let p_usize = p as usize;
    let mut sq_cnt = vec![0u8; p_usize];
    for y in 0..p {
        let yy = ((y as u128 * y as u128) % (p as u128)) as usize;
        sq_cnt[yy] += 1;
    }
    let mut tot = 1u64;
    let p128 = p as u128;
    for x in 0..p {
        let x128 = x as u128;
        let rhs = (((x128 * x128) % p128) * x128 + (a as u128) * x128 + (c as u128)) % p128;
        tot += sq_cnt[rhs as usize] as u64;
    }
    tot
}

fn valid_x_flags_for_curve(p: u64, a: u64, c: u64) -> Vec<bool> {
    let p_usize = p as usize;
    let mut is_sq = vec![false; p_usize];
    for y in 0..p {
        let yy = ((y as u128 * y as u128) % (p as u128)) as usize;
        is_sq[yy] = true;
    }
    let mut valid = vec![false; p_usize];
    let p128 = p as u128;
    for x in 0..p {
        let x128 = x as u128;
        let rhs = (((x128 * x128) % p128) * x128 + (a as u128) * x128 + (c as u128)) % p128;
        valid[x as usize] = is_sq[rhs as usize];
    }
    valid
}

#[derive(Clone, Debug)]
pub struct VerifiedR1Curve {
    pub bitwidth: usize,
    pub p: u64,
    pub a: u64,
    pub c: u64,
    pub n: u64,
    pub j_inv: u64,
    pub generator: (u64, u64),
    pub points: Vec<Option<(u64, u64)>>,
    pub valid_x: Vec<bool>,
}

impl VerifiedR1Curve {
    pub fn eq_label(&self) -> String {
        format!("y^2 = x^3 - 3x + {} (mod {})", self.c, self.p)
    }

    pub fn verify_all(&self) -> Result<(), String> {
        if !is_prime(self.p) || self.p <= 3 {
            return Err(format!("invalid prime p={}", self.p));
        }
        if self.a != self.p - 3 {
            return Err(format!("r1 curve must have a = p - 3, got {}", self.a));
        }
        if !is_prime(self.n) || self.n == self.p {
            return Err(format!("r1 curve must have prime n != p, got n={}", self.n));
        }
        if self.n >= (1u64 << self.bitwidth) {
            return Err("r1 order exceeds 2^b".to_string());
        }
        let j = j_invariant(self.p, self.a, self.c).ok_or("singular r1 curve")?;
        if j != self.j_inv || j == 0 || j == (1728 % self.p) {
            return Err(format!("invalid j-invariant j={j} for p={}", self.p));
        }
        if count_curve_order(self.p, self.a, self.c) != self.n {
            return Err("order mismatch".to_string());
        }
        if self.points.len() != self.n as usize || self.points[0].is_some() {
            return Err("invalid points table".to_string());
        }
        let mut seen = HashSet::with_capacity(self.n as usize);
        let p128 = self.p as u128;
        for k in 1..(self.n as usize) {
            let Some((x, y)) = self.points[k] else {
                return Err(format!("premature O at k={k}"));
            };
            let lhs = (y as u128 * y as u128) % p128;
            let rhs = (((x as u128 * x as u128) % p128) * x as u128
                + (self.a as u128) * x as u128
                + self.c as u128)
                % p128;
            if lhs != rhs {
                return Err(format!("point ({x},{y}) not on r1 curve"));
            }
            if !seen.insert((x, y)) {
                return Err(format!("duplicate point at k={k}"));
            }
            let next = ec_add(self.points[k], Some(self.generator), self.a, self.p);
            if k + 1 < self.n as usize {
                if next != self.points[k + 1] {
                    return Err(format!("addition mismatch at k={k}"));
                }
            } else if next.is_some() {
                return Err("n * G != O".to_string());
            }
        }
        Ok(())
    }
}

fn build_verified_r1_curve(bitwidth: usize, p: u64, c: u64) -> Option<VerifiedR1Curve> {
    if !is_prime(p) || p <= 3 || c == 0 || c >= p {
        return None;
    }
    let a = p - 3;
    let j = j_invariant(p, a, c)?;
    if j == 0 || j == (1728 % p) {
        return None;
    }
    let p_usize = p as usize;
    let mut sq_roots: Vec<Vec<u64>> = vec![Vec::new(); p_usize];
    for y in 0..p {
        let yy = ((y as u128 * y as u128) % (p as u128)) as usize;
        sq_roots[yy].push(y);
    }
    let mut aff_pts = Vec::new();
    let p128 = p as u128;
    for x in 0..p {
        let x128 = x as u128;
        let rhs = (((x128 * x128) % p128) * x128 + (a as u128) * x128 + (c as u128)) % p128;
        for &y in &sq_roots[rhs as usize] {
            aff_pts.push((x, y));
        }
    }
    let n = (aff_pts.len() + 1) as u64;
    if !is_prime(n) || n == p || n >= (1u64 << bitwidth) {
        return None;
    }
    // Every non-identity point on a prime-order curve is a generator; pick the first deterministically.
    let generator = *aff_pts.first()?;
    if ec_smul(n, Some(generator), a, p).is_some() {
        return None;
    }
    let mut points = vec![None; n as usize];
    let mut dlog = HashMap::with_capacity(n as usize);
    let mut cur = None;
    for k in 1..(n as usize) {
        cur = ec_add(cur, Some(generator), a, p);
        let pt = cur?;
        points[k] = Some(pt);
        dlog.insert(pt, k);
    }
    if ec_add(cur, Some(generator), a, p).is_some() || dlog.len() + 1 != n as usize {
        return None;
    }
    let valid_x = valid_x_flags_for_curve(p, a, c);
    let curve = VerifiedR1Curve {
        bitwidth,
        p,
        a,
        c,
        n,
        j_inv: j,
        generator,
        points,
        valid_x,
    };
    curve.verify_all().ok()?;
    Some(curve)
}

/// Automatically discover and verify a NIST-style `r1` curve (`y^2 = x^3 - 3x + c mod p`)
/// with prime order `n != p`, `n < 2^b`, and `j != 0, 1728 (mod p)`.
/// Preferentially matches `p = target_p` (same field as `k1`) and minimizes `|n - target_n|`.
pub fn discover_prime_r1_curve(b: usize, target_p: u64, target_n: u64) -> VerifiedR1Curve {
    let hi = 1u64 << b;
    let a_t = target_p - 3;

    // Tier 1: exact same prime `p = target_p`, closest prime order `n` to `target_n`.
    let mut best_same_p: Option<((u64, u64), VerifiedR1Curve)> = None;
    for c in 1..target_p {
        let Some(j) = j_invariant(target_p, a_t, c) else {
            continue;
        };
        if j == 0 || j == (1728 % target_p) {
            continue;
        }
        let n = count_curve_order(target_p, a_t, c);
        if n == target_p || n >= hi || !is_prime(n) {
            continue;
        }
        let key = (n.abs_diff(target_n), c);
        if best_same_p.as_ref().is_some_and(|(bk, _)| key >= *bk) {
            continue;
        }
        if let Some(curve) = build_verified_r1_curve(b, target_p, c) {
            best_same_p = Some((key, curve));
        }
    }
    if let Some((_, curve)) = best_same_p {
        return curve;
    }

    // Tier 2: any prime `p` of bitwidth `b`, closest `(p, n)` to `(target_p, target_n)`.
    let lo = (1u64 << (b - 1)) + 1;
    let mut best_any: Option<((u64, u64, u64), VerifiedR1Curve)> = None;
    for p in lo..hi {
        if p <= 3 || !is_prime(p) {
            continue;
        }
        let a = p - 3;
        for c in 1..p {
            let Some(j) = j_invariant(p, a, c) else {
                continue;
            };
            if j == 0 || j == (1728 % p) {
                continue;
            }
            let n = count_curve_order(p, a, c);
            if n == p || n >= hi || !is_prime(n) {
                continue;
            }
            let key = (p.abs_diff(target_p), n.abs_diff(target_n), c);
            if best_any.as_ref().is_some_and(|(bk, _)| key >= *bk) {
                continue;
            }
            if let Some(curve) = build_verified_r1_curve(b, p, c) {
                best_any = Some((key, curve));
            }
        }
    }
    best_any
        .map(|(_, c)| c)
        .unwrap_or_else(|| panic!("no prime r1 curve found for b={b}"))
}

// ---------------------------------------------------------------------------
// Unified Family Instance for Shadow-Dimension Matrix Generation
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct ShadowInstance {
    family: String,
    label: String,
    bitwidth: usize,
    p: u64,
    n: usize,
    j_inv: Option<u64>,
    /// `x_vals[k]` for `k in 0..n` (for curves, `x_vals[0] = 0` and `x_vals[k] = x(k * G)`).
    x_vals: Vec<u64>,
    /// `valid_x[x]` for `x in 0..p` (membership predicate for `M_curve`).
    valid_x: Vec<bool>,
}

impl ShadowInstance {
    fn from_toy_curve(family: &str, curve: &ToyCurve) -> Self {
        let n = curve.n as usize;
        let mut x_vals = vec![0u64; n];
        for k in 1..n {
            x_vals[k] = curve.x_of(k);
        }
        let valid_x: Vec<bool> = curve.x_to_pt.iter().map(|opt| opt.is_some()).collect();
        let j_inv = j_invariant(curve.p, curve.a, curve.c);
        Self {
            family: family.to_string(),
            label: curve.eq_label(),
            bitwidth: curve.bitwidth,
            p: curve.p,
            n,
            j_inv,
            x_vals,
            valid_x,
        }
    }

    fn from_r1_curve(curve: &VerifiedR1Curve) -> Self {
        let n = curve.n as usize;
        let mut x_vals = vec![0u64; n];
        for k in 1..n {
            x_vals[k] = curve.points[k].unwrap().0;
        }
        Self {
            family: "r1".to_string(),
            label: curve.eq_label(),
            bitwidth: curve.bitwidth,
            p: curve.p,
            n,
            j_inv: Some(curve.j_inv),
            x_vals,
            valid_x: curve.valid_x.clone(),
        }
    }

    fn affine_control(b: usize, p: u64) -> Self {
        let mut rng = SplitMix64::new(0xA11F_5AAD_0000 ^ (b as u64));
        let mut a_full = ((p * 618) / 1000) | 1;
        if a_full <= 1 || a_full >= p - 1 {
            a_full = (p / 2) | 1;
        }
        let c_aff = 1 + (rng.next_u64() % (p - 1));
        let n = p as usize;
        let mut x_vals = vec![0u64; n];
        for k in 0..n {
            x_vals[k] = (a_full * (k as u64) + c_aff) % p;
        }
        // Single-clock half-space membership subset of density ~50% in F_p.
        let mut valid_x = vec![false; n];
        for x in 0..n {
            valid_x[x] = ((a_full * (x as u64) + c_aff) % p) < (p / 2);
        }
        Self {
            family: "affine".to_string(),
            label: format!("k -> ({a_full}*k + {c_aff}) mod {p}"),
            bitwidth: b,
            p,
            n,
            j_inv: None,
            x_vals,
            valid_x,
        }
    }

    fn rand_perm_control(b: usize, p: u64, n: usize, k1_valid_count: usize, seed_idx: usize) -> Self {
        let mut rng =
            SplitMix64::new(0xD00D_5AAD_1234 ^ ((b as u64) << 16) ^ (seed_idx as u64));
        let mut perm: Vec<u64> = (1..(n as u64)).collect();
        rng.shuffle(&mut perm);
        let mut x_vals = vec![0u64; n];
        for k in 1..n {
            x_vals[k] = perm[k - 1];
        }
        // Random subset of F_p with the exact same cardinality as `k1`'s valid x-coordinates.
        let mut pool: Vec<usize> = (0..(p as usize)).collect();
        rng.shuffle(&mut pool);
        let mut valid_x = vec![false; p as usize];
        for &idx in pool.iter().take(k1_valid_count.min(p as usize)) {
            valid_x[idx] = true;
        }
        Self {
            family: "rand_perm".to_string(),
            label: format!("RandPerm(n={n}, seed={seed_idx})"),
            bitwidth: b,
            p,
            n,
            j_inv: None,
            x_vals,
            valid_x,
        }
    }

    /// Curve-matched 2-to-1 random control (`x(n - k) = x(k)`, distinct image size `floor((n-1)/2)`
    /// drawn uniformly from `0..p`) to isolate genuine curve structure from `x(-P) = x(P)` folding!
    fn rand_sym_control(b: usize, p: u64, n: usize, seed_idx: usize) -> Self {
        let mut rng =
            SplitMix64::new(0x57AA_E7A1_0000 ^ ((b as u64) << 16) ^ (seed_idx as u64));
        let mut pool: Vec<u64> = (0..p).collect();
        rng.shuffle(&mut pool);
        let half = (n - 1) / 2;
        let mut x_vals = vec![0u64; n];
        let mut valid_x = vec![false; p as usize];
        for k in 1..=half {
            let v = pool[k - 1];
            x_vals[k] = v;
            x_vals[n - k] = v;
            valid_x[v as usize] = true;
        }
        if (n - 1) % 2 == 1 {
            let mid = n / 2;
            let v = pool[half];
            x_vals[mid] = v;
            valid_x[v as usize] = true;
        }
        Self {
            family: "rand_sym".to_string(),
            label: format!("RandSym(n={n}, seed={seed_idx})"),
            bitwidth: b,
            p,
            n,
            j_inv: None,
            x_vals,
            valid_x,
        }
    }
}

// ---------------------------------------------------------------------------
// Pure-`std` Dense Linear Algebra, Pivoted QR Rank, & Symmetric Jacobi SVD
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct DenseMatrix {
    pub rows: usize,
    pub cols: usize,
    pub data: Vec<f64>,
}

impl DenseMatrix {
    pub fn zeros(rows: usize, cols: usize) -> Self {
        Self {
            rows,
            cols,
            data: vec![0.0; rows * cols],
        }
    }

    #[inline]
    pub fn get(&self, r: usize, c: usize) -> f64 {
        self.data[r * self.cols + c]
    }

    #[inline]
    pub fn set(&mut self, r: usize, c: usize, v: f64) {
        self.data[r * self.cols + c] = v;
    }

    pub fn frobenius_norm(&self) -> f64 {
        self.data.iter().map(|&v| v * v).sum::<f64>().sqrt()
    }

    pub fn support_count(&self) -> usize {
        self.data.iter().filter(|&&v| v > 0.0).count()
    }

    pub fn sign_pm1_from_support(&self) -> DenseMatrix {
        let mut s = DenseMatrix::zeros(self.rows, self.cols);
        for (dst, &src) in s.data.iter_mut().zip(self.data.iter()) {
            *dst = if src > 0.0 { 1.0 } else { -1.0 };
        }
        s
    }

    pub fn shifted_binary(&self, alpha: f64) -> DenseMatrix {
        let mut out = DenseMatrix::zeros(self.rows, self.cols);
        let hi = 1.0 - alpha;
        let lo = -alpha;
        for (dst, &src) in out.data.iter_mut().zip(self.data.iter()) {
            *dst = if src > 0.0 { hi } else { lo };
        }
        out
    }
}

/// Column-pivoted Householder QR factorization returning `(rank_at_rel_tol, R_compressed)`
/// where `R_compressed` is `r_keep x n_cols` (row-major) containing all non-negligible rows
/// of `R` (down to `1e-13 * max_diag`) so `R_compressed` has the exact same nonzero singular
/// values as `mat` with zero null-space contamination!
fn qr_pivoted_compress(mat: &DenseMatrix, rel_tol: f64) -> (usize, usize, usize, Vec<f64>) {
    // Work on `M` if rows >= cols, else `M^T`, so `m >= n` always holds.
    let (m, n, transpose) = if mat.rows >= mat.cols {
        (mat.rows, mat.cols, false)
    } else {
        (mat.cols, mat.rows, true)
    };
    if m == 0 || n == 0 {
        return (0, 0, 0, Vec::new());
    }
    // Column-major storage `a[c * m + r]`.
    let mut a = vec![0.0f64; m * n];
    if !transpose {
        for r in 0..m {
            let row = &mat.data[r * n..(r + 1) * n];
            for c in 0..n {
                a[c * m + r] = row[c];
            }
        }
    } else {
        // mat is n x m row-major => column c of mat^T is row c of mat!
        a.copy_from_slice(&mat.data);
    }

    let mut col_norms_sq = vec![0.0f64; n];
    for c in 0..n {
        let col = &a[c * m..(c + 1) * m];
        col_norms_sq[c] = col.iter().map(|&v| v * v).sum();
    }
    let mut max_diag = 0.0f64;
    let mut rank_tol = 0usize;
    let mut r_keep = 0usize;
    let keep_tol = rel_tol.min(1e-12);

    for k in 0..n {
        let mut piv = k;
        let mut best_sq = col_norms_sq[k];
        for c in (k + 1)..n {
            if col_norms_sq[c] > best_sq {
                best_sq = col_norms_sq[c];
                piv = c;
            }
        }
        let exact_sq: f64 = a[piv * m + k..(piv + 1) * m].iter().map(|&v| v * v).sum();
        if exact_sq <= 0.0 {
            break;
        }
        let norm_x = exact_sq.sqrt();
        if k == 0 {
            max_diag = norm_x;
            if max_diag <= 1e-14 {
                break;
            }
        } else if norm_x <= keep_tol * max_diag {
            break;
        }
        if norm_x > rel_tol * max_diag {
            rank_tol += 1;
        }
        r_keep += 1;

        if piv != k {
            for r in 0..m {
                a.swap(k * m + r, piv * m + r);
            }
            col_norms_sq.swap(k, piv);
        }

        let x0 = a[k * m + k];
        let alpha = if x0 >= 0.0 { -norm_x } else { norm_x };
        let v0 = x0 - alpha;
        let mut v_norm_sq = v0 * v0;
        for r in (k + 1)..m {
            let vr = a[k * m + r];
            v_norm_sq += vr * vr;
        }
        a[k * m + k] = alpha;
        if v_norm_sq > 0.0 {
            let beta = 2.0 / v_norm_sq;
            for c in (k + 1)..n {
                let mut dot = v0 * a[c * m + k];
                for r in (k + 1)..m {
                    dot += a[k * m + r] * a[c * m + r];
                }
                let scale = beta * dot;
                a[c * m + k] -= scale * v0;
                for r in (k + 1)..m {
                    a[c * m + r] -= scale * a[k * m + r];
                }
                let new_sq: f64 = a[c * m + (k + 1)..(c + 1) * m]
                    .iter()
                    .map(|&v| v * v)
                    .sum();
                col_norms_sq[c] = new_sq;
            }
        }
    }

    // Extract upper-trapezoidal `R` of size `r_keep x n` (row-major).
    let mut r_mat = vec![0.0f64; r_keep * n];
    for row in 0..r_keep {
        for col in row..n {
            r_mat[row * n + col] = a[col * m + row];
        }
    }
    (rank_tol, r_keep, n, r_mat)
}

/// Exact real numerical rank via Householder QR with column pivoting directly on `M`.
#[cfg(test)]
pub fn qr_rank_pivoted(mat: &DenseMatrix, rel_tol: f64) -> usize {
    qr_pivoted_compress(mat, rel_tol).0
}

/// Exact eigenvalues of an `n x n` real symmetric matrix via Householder tridiagonalization
/// (`tred1`, O(4/3 n^3)) followed by Implicit QL with Wilkinson shift (`tql1`, O(n^2)).
/// Returns eigenvalues sorted descending.
pub fn symmetric_eigenvalues_tql(a: &mut [f64], n: usize) -> Vec<f64> {
    if n == 0 {
        return Vec::new();
    }
    if n == 1 {
        return vec![a[0]];
    }
    let mut d = vec![0.0f64; n];
    let mut e = vec![0.0f64; n];
    let mut v = vec![0.0f64; n];
    let mut p_vec = vec![0.0f64; n];
    let mut w_vec = vec![0.0f64; n];

    // Step 1: Householder tridiagonalization (top-down, preserving symmetry).
    for k in 0..(n - 2) {
        d[k] = a[k * n + k];
        let mut sigma = 0.0f64;
        for i in (k + 2)..n {
            let val = a[i * n + k];
            sigma += val * val;
        }
        let x0 = a[(k + 1) * n + k];
        if sigma == 0.0 {
            e[k] = x0;
            continue;
        }
        let norm = (x0 * x0 + sigma).sqrt();
        let sign = if x0 >= 0.0 { 1.0 } else { -1.0 };
        let v0 = x0 + sign * norm;
        let m_len = n - (k + 1);
        v[0] = v0;
        for j in 1..m_len {
            v[j] = a[(k + 1 + j) * n + k];
        }
        let v_norm_sq = v0 * v0 + sigma;
        let beta = 2.0 / v_norm_sq;

        // p = beta * A[k+1..n, k+1..n] * v
        for i in 0..m_len {
            let row = &a[(k + 1 + i) * n + (k + 1)..(k + 1 + i) * n + n];
            let mut acc = 0.0f64;
            for j in 0..m_len {
                acc += row[j] * v[j];
            }
            p_vec[i] = beta * acc;
        }
        let mut vt_p = 0.0f64;
        for i in 0..m_len {
            vt_p += v[i] * p_vec[i];
        }
        let kappa = 0.5 * beta * vt_p;
        for i in 0..m_len {
            w_vec[i] = p_vec[i] - kappa * v[i];
        }

        // Symmetric rank-2 update on trailing block A[k+1..n, k+1..n]
        for i in 0..m_len {
            let vi = v[i];
            let wi = w_vec[i];
            let row_i = (k + 1 + i) * n;
            for j in i..m_len {
                let updated = a[row_i + (k + 1 + j)] - vi * w_vec[j] - wi * v[j];
                a[row_i + (k + 1 + j)] = updated;
                a[(k + 1 + j) * n + (k + 1 + i)] = updated;
            }
        }
        e[k] = -sign * norm;
    }
    d[n - 2] = a[(n - 2) * n + (n - 2)];
    e[n - 2] = a[(n - 1) * n + (n - 2)];
    d[n - 1] = a[(n - 1) * n + (n - 1)];
    e[n - 1] = 0.0;

    // Step 2: Implicit QL with Wilkinson shift (`tql1`).
    for l in 0..n {
        let mut iter = 0usize;
        loop {
            let mut m = l;
            while m + 1 < n {
                let dd = d[m].abs() + d[m + 1].abs();
                if e[m].abs() <= 1e-15 * dd {
                    break;
                }
                m += 1;
            }
            if m == l {
                break;
            }
            iter += 1;
            if iter > 60 {
                break;
            }
            let mut g = (d[l + 1] - d[l]) / (2.0 * e[l]);
            let mut r = g.hypot(1.0);
            g = d[m] - d[l] + e[l] / (g + r.copysign(g));
            let mut s = 1.0f64;
            let mut c = 1.0f64;
            let mut p = 0.0f64;
            let mut broke = false;
            for i in (l..m).rev() {
                let f = s * e[i];
                let b = c * e[i];
                r = f.hypot(g);
                e[i + 1] = r;
                if r == 0.0 {
                    d[i + 1] -= p;
                    e[m] = 0.0;
                    broke = true;
                    break;
                }
                s = f / r;
                c = g / r;
                g = d[i + 1] - p;
                r = (d[i] - g) * s + 2.0 * c * b;
                p = s * r;
                d[i + 1] = g + p;
                g = c * r - b;
            }
            if broke {
                continue;
            }
            d[l] -= p;
            e[l] = g;
            e[m] = 0.0;
        }
    }

    d.sort_by(|x, y| y.total_cmp(x));
    d
}

/// Jointly computes exact `rank_R` (via pivoted Householder QR at `rel_tol`) and exact
/// singular values (via Householder tridiagonalization + implicit QL on `R R^T`) in one pass.
pub fn qr_rank_and_singular_values(mat: &DenseMatrix, rel_tol: f64) -> (usize, Vec<f64>) {
    let min_dim = mat.rows.min(mat.cols);
    if min_dim == 0 {
        return (0, Vec::new());
    }
    let (rank_r, r, n, r_mat) = qr_pivoted_compress(mat, rel_tol);
    if r == 0 {
        return (0, vec![0.0; min_dim]);
    }
    let mut gram = vec![0.0f64; r * r];
    for i in 0..r {
        let ri = &r_mat[i * n..(i + 1) * n];
        for j in i..r {
            let rj = &r_mat[j * n..(j + 1) * n];
            let mut acc = 0.0f64;
            for c in j..n {
                acc += ri[c] * rj[c];
            }
            gram[i * r + j] = acc;
            gram[j * r + i] = acc;
        }
    }
    let evals = symmetric_eigenvalues_tql(&mut gram, r);
    let mut svs = vec![0.0f64; min_dim];
    for (idx, &ev) in evals.iter().enumerate() {
        svs[idx] = if ev > 0.0 { ev.sqrt() } else { 0.0 };
    }
    (rank_r, svs)
}

pub fn svd_singular_values(mat: &DenseMatrix) -> Vec<f64> {
    qr_rank_and_singular_values(mat, 1e-9).1
}

pub fn top_singular_value_exact(mat: &DenseMatrix) -> f64 {
    svd_singular_values(mat).first().copied().unwrap_or(0.0)
}

pub fn gf2_rank_binary(mat: &DenseMatrix) -> usize {
    let n_words = mat.cols.div_ceil(64);
    let mut rows = vec![vec![0u64; n_words]; mat.rows];
    for r in 0..mat.rows {
        for c in 0..mat.cols {
            if mat.get(r, c) > 0.5 {
                rows[r][c / 64] |= 1u64 << (c % 64);
            }
        }
    }
    gf2_rank_rows(&mut rows, mat.cols)
}

/// Exact integer lower bound on real symmetric PSD rank from `rank_R <= d(d+1)/2`.
pub fn psd_rank_lb_from_real_rank(r: usize) -> usize {
    let mut d = 0usize;
    while d * (d + 1) / 2 < r {
        d += 1;
    }
    d
}

/// Exact integer lower bound on complex Hermitian PSD rank from `rank_R <= d^2`.
pub fn psd_rank_lb_complex_from_real_rank(r: usize) -> usize {
    let mut d = 0usize;
    while d * d < r {
        d += 1;
    }
    d
}

/// Exact integer ceil(sqrt(f)) for fooling-set PSD lower bound `rank_psd >= ceil(sqrt(F))`.
pub fn ceil_sqrt_usize(f: usize) -> usize {
    let mut d = 0usize;
    while d * d < f {
        d += 1;
    }
    d
}

// ---------------------------------------------------------------------------
// Exact Combinatorial Witnesses (Fooling Set, Diagonal Submatrix, 1-Rectangle)
// ---------------------------------------------------------------------------

#[inline]
fn bitset_count(bs: &[u64]) -> usize {
    bs.iter().map(|w| w.count_ones() as usize).sum()
}

#[inline]
fn bitset_test(bs: &[u64], idx: usize) -> bool {
    (bs[idx / 64] & (1u64 << (idx % 64))) != 0
}

#[inline]
fn bitset_clear(bs: &mut [u64], idx: usize) {
    bs[idx / 64] &= !(1u64 << (idx % 64));
}

#[inline]
fn bitset_and_assign(dst: &mut [u64], src: &[u64]) {
    for (d, &s) in dst.iter_mut().zip(src.iter()) {
        *d &= s;
    }
}

pub fn verify_fooling_set(mat: &DenseMatrix, pairs: &[(usize, usize)]) -> Result<(), String> {
    let mut seen_r = HashSet::with_capacity(pairs.len());
    let mut seen_c = HashSet::with_capacity(pairs.len());
    for &(r, c) in pairs {
        if r >= mat.rows || c >= mat.cols {
            return Err("out-of-bounds fooling pair".to_string());
        }
        if !seen_r.insert(r) || !seen_c.insert(c) {
            return Err("duplicate row or col in fooling set".to_string());
        }
        if mat.get(r, c) <= 0.0 {
            return Err(format!("fooling pair ({r},{c}) has non-positive entry"));
        }
    }
    for i in 0..pairs.len() {
        let (r1, c1) = pairs[i];
        for &(r2, c2) in &pairs[(i + 1)..] {
            if mat.get(r1, c2) > 0.0 && mat.get(r2, c1) > 0.0 {
                return Err(format!(
                    "fooling condition violated for ({r1},{c1}) and ({r2},{c2})"
                ));
            }
        }
    }
    Ok(())
}

pub fn verify_diagonal_witness(mat: &DenseMatrix, pairs: &[(usize, usize)]) -> Result<(), String> {
    verify_fooling_set(mat, pairs)?;
    for i in 0..pairs.len() {
        let (r1, c1) = pairs[i];
        for &(r2, c2) in &pairs[(i + 1)..] {
            if mat.get(r1, c2) > 0.0 || mat.get(r2, c1) > 0.0 {
                return Err(format!(
                    "diagonal condition violated for ({r1},{c1}) and ({r2},{c2})"
                ));
            }
        }
    }
    Ok(())
}

/// Bitset-incremental multi-start finder for a large verified fooling set `F`
/// (`M[r_t, c_t] > 0` and `M[r_t, c_s] * M[r_s, c_t] = 0` for all `t != s`).
pub fn find_fooling_set(mat: &DenseMatrix, trials: usize, seed: u64) -> Vec<(usize, usize)> {
    let m = mat.rows;
    let n = mat.cols;
    if m == 0 || n == 0 {
        return Vec::new();
    }
    let cw = n.div_ceil(64);
    let mut row_nz = vec![vec![0u64; cw]; m];
    let mut row_zero = vec![vec![0u64; cw]; m];
    let mut col_nz_count = vec![0usize; n];

    for r in 0..m {
        for c in 0..n {
            let w = c / 64;
            let bit = 1u64 << (c % 64);
            if mat.get(r, c) > 0.0 {
                row_nz[r][w] |= bit;
                col_nz_count[c] += 1;
            } else {
                row_zero[r][w] |= bit;
            }
        }
    }

    let mut best: Vec<(usize, usize)> = Vec::new();
    let mut rng = SplitMix64::new(seed ^ ((m as u64) << 16) ^ (n as u64));

    // Precompute row nonzero counts for heuristic ordering.
    let row_nz_cnt: Vec<usize> = row_nz.iter().map(|bs| bitset_count(bs)).collect();

    for t in 0..trials.max(1) {
        let mut compat = row_nz.clone();
        let mut alive_rows: Vec<usize> = (0..m).filter(|&r| row_nz_cnt[r] > 0).collect();
        let mut chosen: Vec<(usize, usize)> = Vec::new();

        // Strategy mix:
        // t == 0: deterministic min-degree row + max-zeros column
        // t == 1: deterministic min-compat row + min-col-nz column
        // t >= 2: randomized tie-breaking among best candidates
        while !alive_rows.is_empty() {
            // Filter alive_rows to those with at least one compatible column.
            let mut next_alive = Vec::with_capacity(alive_rows.len());
            let mut min_deg = usize::MAX;
            let mut best_rows = Vec::new();
            for &r in &alive_rows {
                let deg = bitset_count(&compat[r]);
                if deg == 0 {
                    continue;
                }
                next_alive.push(r);
                let score = if t == 0 {
                    // Prefer rows with small compat degree AND many zeros (so they preserve other rows)
                    deg * 2 + row_nz_cnt[r]
                } else {
                    deg
                };
                if score < min_deg {
                    min_deg = score;
                    best_rows.clear();
                    best_rows.push(r);
                } else if score == min_deg || (t >= 2 && score <= min_deg + 2) {
                    best_rows.push(r);
                }
            }
            alive_rows = next_alive;
            if best_rows.is_empty() {
                break;
            }
            let r_pick = if t < 2 {
                best_rows[0]
            } else {
                best_rows[rng.next_usize(best_rows.len())]
            };

            // Choose column `c` in `compat[r_pick]` that impacts the fewest alive rows (smallest `col_nz_count`).
            let mut best_col_score = usize::MAX;
            let mut best_cols = Vec::new();
            for w in 0..cw {
                let mut bits = compat[r_pick][w];
                while bits != 0 {
                    let tz = bits.trailing_zeros() as usize;
                    let c = w * 64 + tz;
                    bits &= bits - 1;
                    let score = col_nz_count[c];
                    if score < best_col_score {
                        best_col_score = score;
                        best_cols.clear();
                        best_cols.push(c);
                    } else if score == best_col_score || (t >= 2 && score <= best_col_score + 2) {
                        best_cols.push(c);
                    }
                }
            }
            if best_cols.is_empty() {
                break;
            }
            let c_pick = if t < 2 {
                best_cols[0]
            } else {
                best_cols[rng.next_usize(best_cols.len())]
            };

            chosen.push((r_pick, c_pick));

            // Update compatibility of all remaining alive rows.
            let mut filtered = Vec::with_capacity(alive_rows.len());
            for &r in &alive_rows {
                if r == r_pick {
                    continue;
                }
                bitset_clear(&mut compat[r], c_pick);
                if bitset_test(&row_nz[r], c_pick) {
                    // Since M[r, c_pick] > 0, any future column c for row r must satisfy M[r_pick, c] == 0.
                    bitset_and_assign(&mut compat[r], &row_zero[r_pick]);
                }
                if bitset_count(&compat[r]) > 0 {
                    filtered.push(r);
                }
            }
            alive_rows = filtered;
        }

        if chosen.len() > best.len() {
            best = chosen;
        }
    }

    verify_fooling_set(mat, &best).expect("internal fooling-set verifier failed");
    best
}

/// Bitset-incremental multi-start finder for an isolated-1s / diagonal submatrix `D`
/// (`M[r_t, c_t] > 0` and `M[r_t, c_s] == 0` for ALL `t != s`), proving `rank_psd(M) >= D`.
pub fn find_diagonal_witness(mat: &DenseMatrix, trials: usize, seed: u64) -> Vec<(usize, usize)> {
    let m = mat.rows;
    let n = mat.cols;
    if m == 0 || n == 0 {
        return Vec::new();
    }
    let cw = n.div_ceil(64);
    let mut row_nz = vec![vec![0u64; cw]; m];
    let mut row_zero = vec![vec![0u64; cw]; m];
    let mut col_nz_count = vec![0usize; n];
    for r in 0..m {
        for c in 0..n {
            let w = c / 64;
            let bit = 1u64 << (c % 64);
            if mat.get(r, c) > 0.0 {
                row_nz[r][w] |= bit;
                col_nz_count[c] += 1;
            } else {
                row_zero[r][w] |= bit;
            }
        }
    }
    let row_nz_cnt: Vec<usize> = row_nz.iter().map(|bs| bitset_count(bs)).collect();
    let mut best: Vec<(usize, usize)> = Vec::new();
    let mut rng = SplitMix64::new(seed ^ 0xD1A6_0000 ^ ((m as u64) << 16) ^ (n as u64));

    for t in 0..trials.max(1) {
        let mut compat = row_nz.clone();
        let mut alive_rows: Vec<usize> = (0..m).filter(|&r| row_nz_cnt[r] > 0).collect();
        let mut chosen: Vec<(usize, usize)> = Vec::new();

        while !alive_rows.is_empty() {
            let mut min_deg = usize::MAX;
            let mut best_rows = Vec::new();
            let mut next_alive = Vec::with_capacity(alive_rows.len());
            for &r in &alive_rows {
                let deg = bitset_count(&compat[r]);
                if deg == 0 {
                    continue;
                }
                next_alive.push(r);
                if deg < min_deg {
                    min_deg = deg;
                    best_rows.clear();
                    best_rows.push(r);
                } else if deg == min_deg || (t >= 1 && deg <= min_deg + 1) {
                    best_rows.push(r);
                }
            }
            alive_rows = next_alive;
            if best_rows.is_empty() {
                break;
            }
            let r_pick = if t == 0 {
                best_rows[0]
            } else {
                best_rows[rng.next_usize(best_rows.len())]
            };

            let mut min_c_score = usize::MAX;
            let mut best_cols = Vec::new();
            for w in 0..cw {
                let mut bits = compat[r_pick][w];
                while bits != 0 {
                    let tz = bits.trailing_zeros() as usize;
                    let c = w * 64 + tz;
                    bits &= bits - 1;
                    let sc = col_nz_count[c];
                    if sc < min_c_score {
                        min_c_score = sc;
                        best_cols.clear();
                        best_cols.push(c);
                    } else if sc == min_c_score || (t >= 1 && sc <= min_c_score + 1) {
                        best_cols.push(c);
                    }
                }
            }
            if best_cols.is_empty() {
                break;
            }
            let c_pick = if t == 0 {
                best_cols[0]
            } else {
                best_cols[rng.next_usize(best_cols.len())]
            };
            chosen.push((r_pick, c_pick));

            // For diagonal witness, remaining rows must have M[r, c_pick] == 0 AND future cols must have M[r_pick, c] == 0.
            let mut filtered = Vec::with_capacity(alive_rows.len());
            for &r in &alive_rows {
                if r == r_pick || bitset_test(&row_nz[r], c_pick) {
                    continue;
                }
                bitset_clear(&mut compat[r], c_pick);
                bitset_and_assign(&mut compat[r], &row_zero[r_pick]);
                if bitset_count(&compat[r]) > 0 {
                    filtered.push(r);
                }
            }
            alive_rows = filtered;
        }
        if chosen.len() > best.len() {
            best = chosen;
        }
    }
    verify_diagonal_witness(mat, &best).expect("internal diagonal-witness verifier failed");
    best
}

/// Exact proven spectral upper bound on the maximum monochromatic 1-rectangle area of `supp(M)`:
/// For any `alpha < 1`, every 1-rectangle `A x B <= supp(M)` satisfies
/// `|A| * |B| <= ||B - alpha * J||_2^2 / (1 - alpha)^2`,
/// giving exact lower bound `rank_+(M) >= bc(M) >= ceil(|supp(M)| * (1 - alpha)^2 / ||B - alpha * J||_2^2)`.
pub fn spectral_1rect_bound(mat: &DenseMatrix) -> (f64, usize, f64) {
    let supp = mat.support_count();
    if supp == 0 {
        return (0.0, 0, 0.0);
    }
    let total = (mat.rows * mat.cols) as f64;
    let rho = (supp as f64) / total;
    if rho >= 1.0 - 1e-12 {
        return (total, 1, 0.0);
    }
    let alphas: Vec<f64> = if mat.rows.min(mat.cols) <= 128 {
        vec![0.0, rho * 0.5, rho, (rho + 1.0) * 0.5]
    } else {
        vec![0.0, rho]
    };

    let mut best_area_ub = total;
    let mut best_alpha = 0.0f64;
    for alpha in alphas {
        if alpha >= 1.0 - 1e-9 {
            continue;
        }
        let shifted = mat.shifted_binary(alpha);
        let spec = top_singular_value_exact(&shifted);
        let area_ub = (spec / (1.0 - alpha)).powi(2);
        if area_ub < best_area_ub {
            best_area_ub = area_ub;
            best_alpha = alpha;
        }
    }
    let lb = if best_area_ub > 0.0 {
        ((supp as f64) / best_area_ub).ceil() as usize
    } else {
        1
    };
    (best_area_ub, lb.max(1), best_alpha)
}

/// Exact exhaustive maximum monochromatic 1-rectangle area when `min(rows, cols) <= 16`
/// (covers ALL `M_curve` matrices for `b = 5..9`!).
pub fn exact_max_1rect_area_small(mat: &DenseMatrix) -> Option<(usize, usize)> {
    let small = mat.rows.min(mat.cols);
    let large = mat.rows.max(mat.cols);
    if small == 0 || small > 16 || large > 64 {
        return None;
    }
    let supp = mat.support_count();
    if supp == 0 {
        return Some((0, 0));
    }
    let transpose = mat.cols < mat.rows;
    let mut masks = vec![0u64; small];
    for s in 0..small {
        let mut mask = 0u64;
        for l in 0..large {
            let v = if transpose { mat.get(l, s) } else { mat.get(s, l) };
            if v > 0.0 {
                mask |= 1u64 << l;
            }
        }
        masks[s] = mask;
    }
    let total_subsets = 1usize << small;
    let mut inter = vec![0u64; total_subsets];
    let full_mask = if large == 64 {
        u64::MAX
    } else {
        (1u64 << large) - 1
    };
    inter[0] = full_mask;
    let mut max_area = 0usize;
    for sub in 1..total_subsets {
        let lsb = sub.trailing_zeros() as usize;
        let prev = sub ^ (1usize << lsb);
        let m = inter[prev] & masks[lsb];
        inter[sub] = m;
        let area = (sub.count_ones() as usize) * (m.count_ones() as usize);
        if area > max_area {
            max_area = area;
        }
    }
    let lb = if max_area > 0 {
        supp.div_ceil(max_area)
    } else {
        0
    };
    Some((max_area, lb))
}

// ---------------------------------------------------------------------------
// Fast Parallel Multi-Restart HALS + MU Nonnegative Matrix Factorization (NMF)
// ---------------------------------------------------------------------------

/// Fit `M ≈ W H` (`W >= 0`, `H >= 0`, rank `r`) using Lee–Seung MU warm-start followed by
/// Hierarchical Alternating Least Squares (HALS). Returns relative Frobenius error `||M - WH||_F / ||M||_F`.
pub fn nmf_fit_single(
    mat: &DenseMatrix,
    rank: usize,
    max_iters: usize,
    tol: f64,
    seed: u64,
) -> f64 {
    let m = mat.rows;
    let n = mat.cols;
    let norm_m = mat.frobenius_norm();
    if norm_m == 0.0 || rank == 0 {
        return if norm_m == 0.0 { 0.0 } else { 1.0 };
    }
    let mut rng = SplitMix64::new(seed);
    let mean_scale = (norm_m / ((m * n) as f64).sqrt() / (rank as f64).sqrt()).max(1e-3);

    // W is m x r (row-major), H is r x n (row-major).
    let mut w = vec![0.0f64; m * rank];
    let mut h = vec![0.0f64; rank * n];
    for v in &mut w {
        *v = rng.next_f64() * mean_scale;
    }
    for v in &mut h {
        *v = rng.next_f64() * mean_scale;
    }

    let eps = 1e-12f64;
    let mut m_ht = vec![0.0f64; m * rank];
    let mut h_ht = vec![0.0f64; rank * rank];
    let mut wt_m = vec![0.0f64; rank * n];
    let mut wt_w = vec![0.0f64; rank * rank];
    let mut w_hht = vec![0.0f64; m * rank];
    let mut wtw_h = vec![0.0f64; rank * n];

    // Phase 1: 35 multiplicative-update warm-start iterations.
    let mu_iters = 35usize.min(max_iters);
    for _ in 0..mu_iters {
        // H <- H * (W^T M) / (W^T W H + eps)
        wt_m.fill(0.0);
        for i in 0..m {
            let mrow = &mat.data[i * n..(i + 1) * n];
            let wrow = &w[i * rank..(i + 1) * rank];
            for k in 0..rank {
                let wik = wrow[k];
                if wik == 0.0 {
                    continue;
                }
                let out = &mut wt_m[k * n..(k + 1) * n];
                for j in 0..n {
                    out[j] += wik * mrow[j];
                }
            }
        }
        wt_w.fill(0.0);
        for i in 0..m {
            let wrow = &w[i * rank..(i + 1) * rank];
            for a in 0..rank {
                let wa = wrow[a];
                for b in a..rank {
                    wt_w[a * rank + b] += wa * wrow[b];
                }
            }
        }
        for a in 0..rank {
            for b in (a + 1)..rank {
                wt_w[b * rank + a] = wt_w[a * rank + b];
            }
        }
        wtw_h.fill(0.0);
        for a in 0..rank {
            let out = &mut wtw_h[a * n..(a + 1) * n];
            for b in 0..rank {
                let g = wt_w[a * rank + b];
                if g == 0.0 {
                    continue;
                }
                let hb = &h[b * n..(b + 1) * n];
                for j in 0..n {
                    out[j] += g * hb[j];
                }
            }
        }
        for idx in 0..(rank * n) {
            h[idx] *= wt_m[idx] / (wtw_h[idx] + eps);
        }

        // W <- W * (M H^T) / (W H H^T + eps)
        m_ht.fill(0.0);
        for i in 0..m {
            let mrow = &mat.data[i * n..(i + 1) * n];
            let out = &mut m_ht[i * rank..(i + 1) * rank];
            for k in 0..rank {
                let hk = &h[k * n..(k + 1) * n];
                let mut acc = 0.0f64;
                for j in 0..n {
                    acc += mrow[j] * hk[j];
                }
                out[k] = acc;
            }
        }
        h_ht.fill(0.0);
        for a in 0..rank {
            let ha = &h[a * n..(a + 1) * n];
            for b in a..rank {
                let hb = &h[b * n..(b + 1) * n];
                let mut acc = 0.0f64;
                for j in 0..n {
                    acc += ha[j] * hb[j];
                }
                h_ht[a * rank + b] = acc;
                h_ht[b * rank + a] = acc;
            }
        }
        w_hht.fill(0.0);
        for i in 0..m {
            let wrow = &w[i * rank..(i + 1) * rank];
            let out = &mut w_hht[i * rank..(i + 1) * rank];
            for a in 0..rank {
                let mut acc = 0.0f64;
                for b in 0..rank {
                    acc += wrow[b] * h_ht[b * rank + a];
                }
                out[a] = acc;
            }
        }
        for idx in 0..(m * rank) {
            w[idx] *= m_ht[idx] / (w_hht[idx] + eps);
        }
    }

    // Phase 2: Fast HALS coordinate descent (all scratch buffers preallocated).
    let mut wt = vec![0.0f64; rank * m];
    for i in 0..m {
        for k in 0..rank {
            wt[k * m + i] = w[i * rank + k];
        }
    }
    let norm_m_sq = norm_m * norm_m;
    let mut prev_err = f64::INFINITY;
    let mut best_err = f64::INFINITY;
    let hals_iters = max_iters.saturating_sub(mu_iters);
    let mut a_rm = vec![0.0f64; rank * m];
    let mut col_buf = vec![0.0f64; m];
    let mut row_buf = vec![0.0f64; n];

    for it in 0..hals_iters {
        // 1. Update each column k of W (row k of wt):
        h_ht.fill(0.0);
        for a in 0..rank {
            let ha = &h[a * n..(a + 1) * n];
            for b in a..rank {
                let hb = &h[b * n..(b + 1) * n];
                let mut acc = 0.0f64;
                for j in 0..n {
                    acc += ha[j] * hb[j];
                }
                h_ht[a * rank + b] = acc;
                h_ht[b * rank + a] = acc;
            }
        }
        a_rm.fill(0.0);
        for i in 0..m {
            let mrow = &mat.data[i * n..(i + 1) * n];
            for k in 0..rank {
                let hk = &h[k * n..(k + 1) * n];
                let mut acc = 0.0f64;
                for j in 0..n {
                    acc += mrow[j] * hk[j];
                }
                a_rm[k * m + i] = acc;
            }
        }
        for k in 0..rank {
            let denom = h_ht[k * rank + k];
            if denom <= eps {
                continue;
            }
            let inv_d = 1.0 / denom;
            col_buf.copy_from_slice(&a_rm[k * m..(k + 1) * m]);
            for s in 0..rank {
                if s == k {
                    continue;
                }
                let g = h_ht[k * rank + s];
                if g == 0.0 {
                    continue;
                }
                let ws = &wt[s * m..(s + 1) * m];
                for i in 0..m {
                    col_buf[i] -= g * ws[i];
                }
            }
            let wk = &mut wt[k * m..(k + 1) * m];
            for i in 0..m {
                let v = col_buf[i] * inv_d;
                wk[i] = if v > 0.0 { v } else { 0.0 };
            }
        }

        // 2. Update each row k of H:
        wt_w.fill(0.0);
        for a in 0..rank {
            let wa = &wt[a * m..(a + 1) * m];
            for b in a..rank {
                let wb = &wt[b * m..(b + 1) * m];
                let mut acc = 0.0f64;
                for i in 0..m {
                    acc += wa[i] * wb[i];
                }
                wt_w[a * rank + b] = acc;
                wt_w[b * rank + a] = acc;
            }
        }
        wt_m.fill(0.0);
        for i in 0..m {
            let mrow = &mat.data[i * n..(i + 1) * n];
            for k in 0..rank {
                let wik = wt[k * m + i];
                if wik == 0.0 {
                    continue;
                }
                let out = &mut wt_m[k * n..(k + 1) * n];
                for j in 0..n {
                    out[j] += wik * mrow[j];
                }
            }
        }
        for k in 0..rank {
            let denom = wt_w[k * rank + k];
            if denom <= eps {
                continue;
            }
            let inv_d = 1.0 / denom;
            row_buf.copy_from_slice(&wt_m[k * n..(k + 1) * n]);
            for s in 0..rank {
                if s == k {
                    continue;
                }
                let g = wt_w[k * rank + s];
                if g == 0.0 {
                    continue;
                }
                let hs = &h[s * n..(s + 1) * n];
                for j in 0..n {
                    row_buf[j] -= g * hs[j];
                }
            }
            let hk = &mut h[k * n..(k + 1) * n];
            for j in 0..n {
                let v = row_buf[j] * inv_d;
                hk[j] = if v > 0.0 { v } else { 0.0 };
            }
        }

        // Fast O(r^2 + r*n) error estimate every 15 iters; verify directly if near `tol`.
        if it % 15 == 14 || it + 1 == hals_iters {
            // Recompute h_ht after H update for exact ||WH||_F^2 = <W^T W, H H^T>.
            h_ht.fill(0.0);
            for a in 0..rank {
                let ha = &h[a * n..(a + 1) * n];
                for b in a..rank {
                    let hb = &h[b * n..(b + 1) * n];
                    let mut acc = 0.0f64;
                    for j in 0..n {
                        acc += ha[j] * hb[j];
                    }
                    h_ht[a * rank + b] = acc;
                    h_ht[b * rank + a] = acc;
                }
            }
            let mut cross = 0.0f64;
            for idx in 0..(rank * n) {
                cross += wt_m[idx] * h[idx];
            }
            let mut quad = 0.0f64;
            for idx in 0..(rank * rank) {
                quad += wt_w[idx] * h_ht[idx];
            }
            let est_sq = (norm_m_sq - 2.0 * cross + quad).max(0.0);
            let mut rel = (est_sq / norm_m_sq).sqrt();
            if rel < tol * 1.5 {
                // Exact direct check to avoid cancellation error near exact recovery.
                let mut err_sq = 0.0f64;
                for i in 0..m {
                    let mrow = &mat.data[i * n..(i + 1) * n];
                    for j in 0..n {
                        let mut pred = 0.0f64;
                        for k in 0..rank {
                            pred += wt[k * m + i] * h[k * n + j];
                        }
                        let d = mrow[j] - pred;
                        err_sq += d * d;
                    }
                }
                rel = (err_sq / norm_m_sq).sqrt();
            }
            if rel < best_err {
                best_err = rel;
            }
            if rel < tol {
                return rel;
            }
            if it >= 60 && (prev_err - rel).abs() < 1e-5 * prev_err.max(1e-6) {
                break;
            }
            prev_err = rel;
        }
    }

    // Final exact direct Frobenius error check (guarantees W >= 0, H >= 0).
    let mut err_sq = 0.0f64;
    for i in 0..m {
        let mrow = &mat.data[i * n..(i + 1) * n];
        for j in 0..n {
            let mut pred = 0.0f64;
            for k in 0..rank {
                pred += wt[k * m + i] * h[k * n + j];
            }
            let d = mrow[j] - pred;
            err_sq += d * d;
        }
    }
    let rel = (err_sq / norm_m_sq).sqrt();
    rel.min(best_err)
}

/// Exact Frobenius-preserving weighted column deduplication for NMF:
/// If identical columns appear `w_c` times in `M`, replacing them with a single column scaled by
/// `sqrt(w_c)` leaves `min_{W,H >= 0} ||M - WH||_F / ||M||_F` mathematically identical (by convexity
/// of squared Euclidean norm) while enforcing the exact upper bound `rank_+(M) <= distinct_cols`.
pub fn deduplicate_columns_weighted(mat: &DenseMatrix) -> DenseMatrix {
    let m = mat.rows;
    let n = mat.cols;
    if m == 0 || n == 0 {
        return mat.clone();
    }
    let mut col_map: HashMap<Vec<u64>, usize> = HashMap::new();
    let mut unique_cols: Vec<Vec<f64>> = Vec::new();
    let mut counts: Vec<usize> = Vec::new();

    for c in 0..n {
        let mut key = Vec::with_capacity(m);
        let mut col = Vec::with_capacity(m);
        for r in 0..m {
            let v = mat.get(r, c);
            // Canonicalize -0.0 -> 0.0
            let vc = if v == 0.0 { 0.0 } else { v };
            key.push(vc.to_bits());
            col.push(vc);
        }
        if let Some(&idx) = col_map.get(&key) {
            counts[idx] += 1;
        } else {
            let idx = unique_cols.len();
            col_map.insert(key, idx);
            unique_cols.push(col);
            counts.push(1);
        }
    }

    let u_cols = unique_cols.len();
    let mut out = DenseMatrix::zeros(m, u_cols);
    for (j, col) in unique_cols.iter().enumerate() {
        let scale = (counts[j] as f64).sqrt();
        for r in 0..m {
            out.set(r, j, col[r] * scale);
        }
    }
    out
}

/// Binary-search the minimum empirical NMF rank `r` achieving relative Frobenius error `< tol`.
/// Uses exact Frobenius-preserving column deduplication so `r <= min(m, distinct_cols)` always holds.
/// Also evaluates error at `r_real` (if `r_real < min(m, distinct_cols)`) to measure the `rank_+` vs `rank_R` gap!
pub fn nmf_min_rank_search(
    mat: &DenseMatrix,
    rank_r: usize,
    tol: f64,
    restarts: usize,
    max_iters: usize,
    seed: u64,
) -> (usize, f64, f64) {
    let dedup = deduplicate_columns_weighted(mat);
    let mat = &dedup;
    let max_r = mat.rows.min(mat.cols);
    if max_r == 0 || mat.frobenius_norm() == 0.0 {
        return (0, 0.0, 0.0);
    }

    let eval_rank = |r: usize, n_restarts: usize| -> f64 {
        let mut best = f64::INFINITY;
        for s in 0..n_restarts {
            let e = nmf_fit_single(
                mat,
                r,
                max_iters,
                tol,
                seed ^ ((r as u64) << 24) ^ ((s as u64).wrapping_mul(0x517C_C1B7_2722_0A95)),
            );
            if e < best {
                best = e;
            }
            if best < tol {
                break;
            }
        }
        best
    };

    // Measure NMF error specifically at `r = rank_r` (directly tests whether nonnegative rank exceeds real rank!).
    let err_at_rank_r = if rank_r > 0 && rank_r <= max_r {
        eval_rank(rank_r, restarts)
    } else {
        0.0
    };

    // Binary search on `r in 1..=max_r` for smallest `r` with `err < tol`.
    // Note: if `r == max_r`, trivial factorization W = M, H = I (or W = I, H = M) has exact error 0.0!
    let mut lo = 1usize;
    let mut hi = max_r;
    let mut best_r = max_r;
    let mut best_r_err = 0.0f64;

    if rank_r > 0 && rank_r < max_r {
        if err_at_rank_r < tol {
            hi = rank_r;
            best_r = rank_r;
            best_r_err = err_at_rank_r;
        } else {
            lo = rank_r + 1;
        }
    }

    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let e = eval_rank(mid, restarts);
        if e < tol {
            best_r = mid;
            best_r_err = e;
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }

    // Extra polish check at `best_r - 1` with `restarts + 4` tries so boundary isn't inflated by a local minimum.
    while best_r > 1 {
        let prev = best_r - 1;
        let e = eval_rank(prev, restarts + 4);
        if e < tol {
            best_r = prev;
            best_r_err = e;
        } else {
            break;
        }
    }

    (best_r, best_r_err, err_at_rank_r)
}

// ---------------------------------------------------------------------------
// Target Matrix Builders (All 6 Target Matrices + Exact Constructive PSD Checks)
// ---------------------------------------------------------------------------

/// Matrix 1: Chord / Addition Bit-Indicator Matrix `M_add[k, l] = bit_0(x((k + l) mod n))` (`n x n`, `0/1`).
fn build_m_add(inst: &ShadowInstance) -> DenseMatrix {
    let n = inst.n;
    let mut mat = DenseMatrix::zeros(n, n);
    for k in 0..n {
        for l in 0..n {
            let s = (k + l) % n;
            let bit = (inst.x_vals[s] & 1) as f64;
            mat.set(k, l, bit);
        }
    }
    mat
}

/// Matrix 2: Curve-Graph Non-Match Slack Matrix `M_slack[k, j] = 1 - 1[x(k) == X_j]` (`(n-1) x |X|`, `0/1`).
fn build_m_slack(inst: &ShadowInstance) -> DenseMatrix {
    let m = inst.n.saturating_sub(1);
    let mut xs: Vec<u64> = (1..inst.n).map(|k| inst.x_vals[k]).collect();
    xs.sort_unstable();
    xs.dedup();
    let nx = xs.len();
    let mut x_to_col = HashMap::with_capacity(nx);
    for (j, &x) in xs.iter().enumerate() {
        x_to_col.insert(x, j);
    }
    let mut mat = DenseMatrix::zeros(m, nx);
    for k in 1..inst.n {
        let match_col = x_to_col[&inst.x_vals[k]];
        for j in 0..nx {
            mat.set(k - 1, j, if j == match_col { 0.0 } else { 1.0 });
        }
    }
    mat
}

/// Matrix 3a: Bit-Inner-Product / Unique-Disjointness Binary Matrix
/// `S_ec[k, l] = (<bits(k), bits(x(l))> mod 2)` (`(n-1) x (n-1)`, `0/1`).
fn build_s_ec(inst: &ShadowInstance) -> DenseMatrix {
    let m = inst.n.saturating_sub(1);
    let mut mat = DenseMatrix::zeros(m, m);
    for k in 1..inst.n {
        let ku = k as u64;
        for l in 1..inst.n {
            let xl = inst.x_vals[l];
            let ip = ((ku & xl).count_ones() & 1) as f64;
            mat.set(k - 1, l - 1, ip);
        }
    }
    mat
}

/// Matrix 3b: Squared-Difference / Euclidean Slack Matrix
/// `S_sq[k, l] = (popcount(bits(k) ^ bits(x(l))) - floor(b/2))^2` (`(n-1) x (n-1)`, nonnegative).
/// Exact constructive PSD rank upper bound: `b + (b % 2)`; exact real rank `<= 1 + C(b,2) + (b%2)*b`.
fn build_s_sq(inst: &ShadowInstance) -> DenseMatrix {
    let m = inst.n.saturating_sub(1);
    let b = inst.bitwidth;
    let target = (b / 2) as i64;
    let mask = (1u64 << b) - 1;
    let mut mat = DenseMatrix::zeros(m, m);
    for k in 1..inst.n {
        let ku = (k as u64) & mask;
        for l in 1..inst.n {
            let xl = inst.x_vals[l] & mask;
            let dist = ((ku ^ xl).count_ones() as i64) - target;
            mat.set(k - 1, l - 1, (dist * dist) as f64);
        }
    }
    mat
}

/// Matrix 3c: Fiorini–Massar–Pokutta–Tiwary–de Wolf (2012) Unique-Disjointness Euclidean Slack Matrix
/// `S_udisj[k, l] = (popcount(bits(k) & bits(x(l))) - 1)^2` (`(n-1) x (n-1)`, nonnegative).
/// Zero parity shortcut; exact constructive PSD rank `<= b + 1`; exact real rank `<= 1 + b + C(b,2)`.
fn build_s_udisj(inst: &ShadowInstance) -> DenseMatrix {
    let m = inst.n.saturating_sub(1);
    let b = inst.bitwidth;
    let mask = (1u64 << b) - 1;
    let mut mat = DenseMatrix::zeros(m, m);
    for k in 1..inst.n {
        let ku = (k as u64) & mask;
        for l in 1..inst.n {
            let xl = inst.x_vals[l] & mask;
            let diff = ((ku & xl).count_ones() as i64) - 1;
            mat.set(k - 1, l - 1, (diff * diff) as f64);
        }
    }
    mat
}

/// Matrix 3d: Curve-Membership Split Matrix (`isValidSecpX`)
/// `M_curve[x_low, x_high] = 1[x_low + 2^j * x_high is valid x on E_p]` (`2^j x 2^(b-j)`, `j = b/2`, `0/1`).
fn build_m_curve(valid_x: &[bool], b: usize) -> DenseMatrix {
    let j = b / 2;
    let rows = 1usize << j;
    let cols = 1usize << (b - j);
    let mut mat = DenseMatrix::zeros(rows, cols);
    for xl in 0..rows {
        for xh in 0..cols {
            let x = xl | (xh << j);
            if x < valid_x.len() && valid_x[x] {
                mat.set(xl, xh, 1.0);
            }
        }
    }
    mat
}

/// Matrix 4: Genuinely Coupled Curve-Graph Polytope Euclidean Slack Matrix
/// `S_graph[k, l] = (popcount(k ^ l) + popcount(x(k) ^ x(l)) - b)^2` (`(n-1) x (n-1)`, nonnegative).
/// NOT column-permutation invariant (couples `k` and `x(k)` in every row/col); all `n-1` rows distinct;
/// exact constructive PSD rank `<= 2b`; exact real rank `<= 1 + C(2b, 2)`.
fn build_s_graph(inst: &ShadowInstance) -> DenseMatrix {
    let m = inst.n.saturating_sub(1);
    let b = inst.bitwidth;
    let target = b as i64;
    let mask = (1u64 << b) - 1;
    let mut mat = DenseMatrix::zeros(m, m);
    for k in 1..inst.n {
        let ku = (k as u64) & mask;
        let xk = inst.x_vals[k] & mask;
        for l in 1..inst.n {
            let lu = (l as u64) & mask;
            let xl = inst.x_vals[l] & mask;
            let dist = ((ku ^ lu).count_ones() + (xk ^ xl).count_ones()) as i64 - target;
            mat.set(k - 1, l - 1, (dist * dist) as f64);
        }
    }
    mat
}

/// Constructive verification that `M[k, l] == Tr((a_k a_k^T)(b_l b_l^T)) = (a_k^T b_l)^2`
/// for `S_sq`, `S_udisj`, and `S_graph` (returns `(psd_dim, max_abs_err)`).
pub fn verify_constructive_psd_factorization(
    inst_b: usize,
    x_vals: &[u64],
    kind: &str,
) -> (usize, f64) {
    let n = x_vals.len();
    let b = inst_b;
    let mask = (1u64 << b) - 1;
    let mut max_err = 0.0f64;

    match kind {
        "S_sq" => {
            let odd = b % 2 == 1;
            let d = b + usize::from(odd);
            let target = (b / 2) as i64;
            let inv_sqrt2 = 0.5f64.sqrt();
            let mut a_vecs = vec![vec![0.0f64; d]; n];
            let mut b_vecs = vec![vec![0.0f64; d]; n];
            for k in 1..n {
                let ku = (k as u64) & mask;
                let xk = x_vals[k] & mask;
                for i in 0..b {
                    a_vecs[k][i] = if ((ku >> i) & 1) == 0 {
                        inv_sqrt2
                    } else {
                        -inv_sqrt2
                    };
                    b_vecs[k][i] = if ((xk >> i) & 1) == 0 {
                        inv_sqrt2
                    } else {
                        -inv_sqrt2
                    };
                }
                if odd {
                    a_vecs[k][b] = -inv_sqrt2;
                    b_vecs[k][b] = inv_sqrt2;
                }
            }
            for k in 1..n {
                let ku = (k as u64) & mask;
                for l in 1..n {
                    let xl = x_vals[l] & mask;
                    let expected = (((ku ^ xl).count_ones() as i64 - target).pow(2)) as f64;
                    let dot: f64 = a_vecs[k]
                        .iter()
                        .zip(b_vecs[l].iter())
                        .map(|(&u, &v)| u * v)
                        .sum();
                    let tr_val = dot * dot;
                    max_err = max_err.max((tr_val - expected).abs());
                }
            }
            (d, max_err)
        }
        "S_udisj" => {
            let d = b + 1;
            let mut a_vecs = vec![vec![0.0f64; d]; n];
            let mut b_vecs = vec![vec![0.0f64; d]; n];
            for k in 1..n {
                let ku = (k as u64) & mask;
                let xk = x_vals[k] & mask;
                for i in 0..b {
                    a_vecs[k][i] = ((ku >> i) & 1) as f64;
                    b_vecs[k][i] = ((xk >> i) & 1) as f64;
                }
                a_vecs[k][b] = -1.0;
                b_vecs[k][b] = 1.0;
            }
            for k in 1..n {
                let ku = (k as u64) & mask;
                for l in 1..n {
                    let xl = x_vals[l] & mask;
                    let expected = (((ku & xl).count_ones() as i64 - 1).pow(2)) as f64;
                    let dot: f64 = a_vecs[k]
                        .iter()
                        .zip(b_vecs[l].iter())
                        .map(|(&u, &v)| u * v)
                        .sum();
                    max_err = max_err.max((dot * dot - expected).abs());
                }
            }
            (d, max_err)
        }
        "S_graph" => {
            let d = 2 * b;
            let inv_sqrt2 = 0.5f64.sqrt();
            let target = b as i64;
            let mut a_vecs = vec![vec![0.0f64; d]; n];
            for k in 1..n {
                let ku = (k as u64) & mask;
                let xk = x_vals[k] & mask;
                for i in 0..b {
                    a_vecs[k][i] = if ((ku >> i) & 1) == 0 {
                        inv_sqrt2
                    } else {
                        -inv_sqrt2
                    };
                    a_vecs[k][b + i] = if ((xk >> i) & 1) == 0 {
                        inv_sqrt2
                    } else {
                        -inv_sqrt2
                    };
                }
            }
            for k in 1..n {
                let ku = (k as u64) & mask;
                let xk = x_vals[k] & mask;
                for l in 1..n {
                    let lu = (l as u64) & mask;
                    let xl = x_vals[l] & mask;
                    let expected =
                        (((ku ^ lu).count_ones() + (xk ^ xl).count_ones()) as i64 - target).pow(2)
                            as f64;
                    let dot: f64 = a_vecs[k]
                        .iter()
                        .zip(a_vecs[l].iter())
                        .map(|(&u, &v)| u * v)
                        .sum();
                    max_err = max_err.max((dot * dot - expected).abs());
                }
            }
            (d, max_err)
        }
        _ => panic!("unknown constructive PSD kind: {kind}"),
    }
}

// ---------------------------------------------------------------------------
// Per-Matrix Full Shadow Analysis
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct MatrixShadowMetrics {
    pub matrix_name: String,
    pub rows: usize,
    pub cols: usize,
    pub is_binary: bool,
    pub supp_count: usize,
    pub density: f64,
    pub rank_r: usize,
    pub rank_f2: Option<usize>,
    pub sv_top: f64,
    pub frob_norm: f64,
    pub nuclear_norm: f64,
    pub stable_rank: f64,
    pub psd_lb_rank: usize,
    pub psd_lb_complex: usize,
    pub psd_lb_stable: f64,
    pub psd_ub_constructive: Option<usize>,
    pub forster_spec_s: f64,
    pub forster_lb: f64,
    pub fooling_lb: usize,
    pub psd_lb_fooling: usize,
    pub diag_witness: usize,
    pub rect_area_ub_spec: f64,
    pub rect_lb_spec: usize,
    pub rect_area_exact: Option<usize>,
    pub rect_lb_exact: Option<usize>,
    pub nmf_min_rank: Option<usize>,
    pub nmf_min_rank_err: Option<f64>,
    pub nmf_err_at_rank_r: Option<f64>,
}

fn analyze_matrix(
    name: &str,
    mat: &DenseMatrix,
    is_binary: bool,
    psd_ub_constructive: Option<usize>,
    run_nmf: bool,
    cfg: &ShadowEraserConfig,
    seed: u64,
) -> MatrixShadowMetrics {
    let rows = mat.rows;
    let cols = mat.cols;
    let supp_count = mat.support_count();
    let density = if rows * cols > 0 {
        (supp_count as f64) / ((rows * cols) as f64)
    } else {
        0.0
    };

    // Exact linear rank (pivoted Householder QR) + exact singular values (tred1+tql1 on R R^T).
    let (rank_r, svs) = qr_rank_and_singular_values(mat, 1e-9);
    let rank_f2 = if is_binary {
        Some(gf2_rank_binary(mat))
    } else {
        None
    };

    let sv_top = svs.first().copied().unwrap_or(0.0);
    let frob_norm = mat.frobenius_norm();
    let nuclear_norm: f64 = svs.iter().sum();
    let stable_rank = if frob_norm > 0.0 {
        (nuclear_norm / frob_norm).powi(2)
    } else {
        0.0
    };

    // Exact proven PSD rank lower bounds.
    let psd_lb_rank = psd_rank_lb_from_real_rank(rank_r);
    let psd_lb_complex = psd_rank_lb_complex_from_real_rank(rank_r);
    let psd_lb_stable = ((1.0 + 8.0 * stable_rank).sqrt() - 1.0) / 2.0;

    // Exact Forster spectral sign-rank lower bound on S = 2*supp(M) - 1.
    let s_pm1 = mat.sign_pm1_from_support();
    let forster_spec_s = top_singular_value_exact(&s_pm1);
    let forster_lb = if forster_spec_s > 0.0 {
        ((rows * cols) as f64).sqrt() / forster_spec_s
    } else {
        0.0
    };

    // Verified combinatorial fooling set & diagonal witness.
    let fool_trials = if rows.max(cols) <= 150 { 32 } else { 12 };
    let fool_pairs = find_fooling_set(mat, fool_trials, seed ^ 0xF001);
    let fooling_lb = fool_pairs.len();
    let psd_lb_fooling = ceil_sqrt_usize(fooling_lb);

    let diag_pairs = find_diagonal_witness(mat, fool_trials / 2, seed ^ 0xD1A6);
    let diag_witness = diag_pairs.len();

    // Exact spectral monochromatic 1-rectangle lower bound (+ exact exhaustive when min(m,n) <= 16).
    let (rect_area_ub_spec, rect_lb_spec, _) = spectral_1rect_bound(mat);
    let (rect_area_exact, rect_lb_exact) = match exact_max_1rect_area_small(mat) {
        Some((area, lb)) => (Some(area), Some(lb)),
        None => (None, None),
    };

    // Empirical multi-restart HALS+MU NMF rank sweep.
    let (nmf_min_rank, nmf_min_rank_err, nmf_err_at_rank_r) = if run_nmf {
        let (r_min, e_min, e_r) = nmf_min_rank_search(
            mat,
            rank_r,
            cfg.nmf_tol,
            cfg.nmf_restarts,
            cfg.nmf_max_iters,
            seed ^ 0x4AF0_1234,
        );
        (Some(r_min), Some(e_min), Some(e_r))
    } else {
        (None, None, None)
    };

    MatrixShadowMetrics {
        matrix_name: name.to_string(),
        rows,
        cols,
        is_binary,
        supp_count,
        density,
        rank_r,
        rank_f2,
        sv_top,
        frob_norm,
        nuclear_norm,
        stable_rank,
        psd_lb_rank,
        psd_lb_complex,
        psd_lb_stable,
        psd_ub_constructive,
        forster_spec_s,
        forster_lb,
        fooling_lb,
        psd_lb_fooling,
        diag_witness,
        rect_area_ub_spec,
        rect_lb_spec,
        rect_area_exact,
        rect_lb_exact,
        nmf_min_rank,
        nmf_min_rank_err,
        nmf_err_at_rank_r,
    }
}

// ---------------------------------------------------------------------------
// Family & Bitwidth Reports
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct FamilyShadowResult {
    pub family: String,
    pub label: String,
    pub bitwidth: usize,
    pub p: u64,
    pub n: usize,
    pub j_inv: Option<u64>,
    pub distinct_x: usize,
    pub m_add: MatrixShadowMetrics,
    pub m_slack: MatrixShadowMetrics,
    pub s_ec: MatrixShadowMetrics,
    pub s_sq: MatrixShadowMetrics,
    pub s_udisj: MatrixShadowMetrics,
    pub s_graph: MatrixShadowMetrics,
    pub m_curve: MatrixShadowMetrics,
}

#[derive(Clone, Debug)]
pub struct MatrixRandSummary {
    pub matrix_name: String,
    pub rank_r: (f64, f64),
    pub rank_f2: Option<(f64, f64)>,
    pub psd_lb_rank: (f64, f64),
    pub stable_rank: (f64, f64),
    pub forster_lb: (f64, f64),
    pub fooling_lb: (f64, f64),
    pub diag_witness: (f64, f64),
    pub rect_lb_spec: (f64, f64),
    pub rect_lb_exact: Option<(f64, f64)>,
    pub nmf_min_rank: Option<(f64, f64)>,
    pub nmf_err_at_rank_r: Option<(f64, f64)>,
}

fn summarize_rand_matrix(list: &[&MatrixShadowMetrics]) -> MatrixRandSummary {
    let name = list[0].matrix_name.clone();
    let rank_r = mean_std(&list.iter().map(|m| m.rank_r as f64).collect::<Vec<_>>());
    let rank_f2 = if list[0].rank_f2.is_some() {
        Some(mean_std(
            &list
                .iter()
                .map(|m| m.rank_f2.unwrap() as f64)
                .collect::<Vec<_>>(),
        ))
    } else {
        None
    };
    let psd_lb_rank = mean_std(
        &list
            .iter()
            .map(|m| m.psd_lb_rank as f64)
            .collect::<Vec<_>>(),
    );
    let stable_rank = mean_std(&list.iter().map(|m| m.stable_rank).collect::<Vec<_>>());
    let forster_lb = mean_std(&list.iter().map(|m| m.forster_lb).collect::<Vec<_>>());
    let fooling_lb = mean_std(
        &list
            .iter()
            .map(|m| m.fooling_lb as f64)
            .collect::<Vec<_>>(),
    );
    let diag_witness = mean_std(
        &list
            .iter()
            .map(|m| m.diag_witness as f64)
            .collect::<Vec<_>>(),
    );
    let rect_lb_spec = mean_std(
        &list
            .iter()
            .map(|m| m.rect_lb_spec as f64)
            .collect::<Vec<_>>(),
    );
    let rect_lb_exact = if list[0].rect_lb_exact.is_some() {
        Some(mean_std(
            &list
                .iter()
                .map(|m| m.rect_lb_exact.unwrap() as f64)
                .collect::<Vec<_>>(),
        ))
    } else {
        None
    };
    let nmf_min_rank = if list[0].nmf_min_rank.is_some() {
        Some(mean_std(
            &list
                .iter()
                .map(|m| m.nmf_min_rank.unwrap() as f64)
                .collect::<Vec<_>>(),
        ))
    } else {
        None
    };
    let nmf_err_at_rank_r = if list[0].nmf_err_at_rank_r.is_some() {
        Some(mean_std(
            &list
                .iter()
                .map(|m| m.nmf_err_at_rank_r.unwrap())
                .collect::<Vec<_>>(),
        ))
    } else {
        None
    };
    MatrixRandSummary {
        matrix_name: name,
        rank_r,
        rank_f2,
        psd_lb_rank,
        stable_rank,
        forster_lb,
        fooling_lb,
        diag_witness,
        rect_lb_spec,
        rect_lb_exact,
        nmf_min_rank,
        nmf_err_at_rank_r,
    }
}

#[derive(Clone, Debug)]
pub struct RandFamilySummary {
    pub family: String,
    pub seeds: usize,
    pub n: usize,
    pub distinct_x: usize,
    pub m_add: MatrixRandSummary,
    pub m_slack: MatrixRandSummary,
    pub s_ec: MatrixRandSummary,
    pub s_sq: MatrixRandSummary,
    pub s_udisj: MatrixRandSummary,
    pub s_graph: MatrixRandSummary,
    pub m_curve: MatrixRandSummary,
}

fn summarize_rand_family(family: &str, runs: &[FamilyShadowResult]) -> RandFamilySummary {
    RandFamilySummary {
        family: family.to_string(),
        seeds: runs.len(),
        n: runs[0].n,
        distinct_x: runs[0].distinct_x,
        m_add: summarize_rand_matrix(&runs.iter().map(|r| &r.m_add).collect::<Vec<_>>()),
        m_slack: summarize_rand_matrix(&runs.iter().map(|r| &r.m_slack).collect::<Vec<_>>()),
        s_ec: summarize_rand_matrix(&runs.iter().map(|r| &r.s_ec).collect::<Vec<_>>()),
        s_sq: summarize_rand_matrix(&runs.iter().map(|r| &r.s_sq).collect::<Vec<_>>()),
        s_udisj: summarize_rand_matrix(&runs.iter().map(|r| &r.s_udisj).collect::<Vec<_>>()),
        s_graph: summarize_rand_matrix(&runs.iter().map(|r| &r.s_graph).collect::<Vec<_>>()),
        m_curve: summarize_rand_matrix(&runs.iter().map(|r| &r.m_curve).collect::<Vec<_>>()),
    }
}

#[derive(Clone, Debug)]
pub struct BitwidthShadowReport {
    pub bitwidth: usize,
    pub k1: FamilyShadowResult,
    pub r1: FamilyShadowResult,
    pub anom: FamilyShadowResult,
    pub smooth: FamilyShadowResult,
    pub affine: FamilyShadowResult,
    pub rand_perm: RandFamilySummary,
    pub rand_sym: RandFamilySummary,
    pub constructive_psd_max_err: f64,
    pub mip_spectral_invariance_max_err: f64,
}

#[derive(Clone, Debug)]
pub struct ExtCurveSplitRow {
    pub bitwidth: usize,
    pub rows: usize,
    pub cols: usize,
    pub p_k1: u64,
    pub c_r1: u64,
    pub k1: MatrixShadowMetrics,
    pub r1: MatrixShadowMetrics,
    pub affine: MatrixShadowMetrics,
    pub rand_subset: MatrixRandSummary,
}

#[derive(Clone, Debug)]
pub struct ShadowEraserReport {
    pub elapsed_ms: f64,
    pub threads: usize,
    pub rand_seeds: usize,
    pub nmf_tol: f64,
    pub bitwidths: Vec<BitwidthShadowReport>,
    pub ext_curve_ladder: Vec<ExtCurveSplitRow>,
}

// ---------------------------------------------------------------------------
// Fast `M_curve`-only Discovery for Extended Scaling Ladder (`b = 10..14`)
// ---------------------------------------------------------------------------

fn fast_discover_k1_r1_for_mcurve(b: usize) -> (u64, u64, Vec<bool>, Vec<bool>) {
    let lo = (1u64 << (b - 1)) + 1;
    let hi = 1u64 << b;
    // Find largest prime p ≡ 1 (mod 3) with prime order n != p for y^2 = x^3 + 7 (mod p)
    let mut chosen_p = 0u64;
    for p in (lo..hi).rev() {
        if p % 3 != 1 || !is_prime(p) {
            continue;
        }
        let n = count_curve_order(p, 0, 7);
        if n != p && n < hi && is_prime(n) {
            chosen_p = p;
            break;
        }
    }
    assert!(chosen_p > 0, "no k1 curve found for ext M_curve at b={b}");
    let k1_valid = valid_x_flags_for_curve(chosen_p, 0, 7);

    // Find smallest c for NIST-style r1 (a = p - 3) on the SAME prime p with prime order n != p, j != 0, 1728.
    let a_r1 = chosen_p - 3;
    let mut chosen_c = 0u64;
    for c in 1..chosen_p {
        let Some(j) = j_invariant(chosen_p, a_r1, c) else {
            continue;
        };
        if j == 0 || j == (1728 % chosen_p) {
            continue;
        }
        let n = count_curve_order(chosen_p, a_r1, c);
        if n != chosen_p && n < hi && is_prime(n) {
            chosen_c = c;
            break;
        }
    }
    assert!(chosen_c > 0, "no r1 curve found for ext M_curve at b={b}");
    let r1_valid = valid_x_flags_for_curve(chosen_p, a_r1, chosen_c);
    (chosen_p, chosen_c, k1_valid, r1_valid)
}

/// Evaluate all 7 matrices for one `ShadowInstance`.
fn evaluate_instance(
    inst: &ShadowInstance,
    cfg: &ShadowEraserConfig,
    run_large_nmf: bool,
    run_curve_nmf: bool,
    seed: u64,
) -> FamilyShadowResult {
    let mut xs: Vec<u64> = (1..inst.n).map(|k| inst.x_vals[k]).collect();
    xs.sort_unstable();
    xs.dedup();
    let distinct_x = xs.len();

    let m_add_mat = build_m_add(inst);
    let m_slack_mat = build_m_slack(inst);
    let s_ec_mat = build_s_ec(inst);
    let s_sq_mat = build_s_sq(inst);
    let s_udisj_mat = build_s_udisj(inst);
    let s_graph_mat = build_s_graph(inst);
    let m_curve_mat = build_m_curve(&inst.valid_x, inst.bitwidth);

    let b = inst.bitwidth;
    let psd_ub_sq = Some(b + (b % 2));
    let psd_ub_udisj = Some(b + 1);
    let psd_ub_graph = Some(2 * b);

    let m_add = analyze_matrix(
        "M_add",
        &m_add_mat,
        true,
        None,
        run_large_nmf && b <= 6,
        cfg,
        seed ^ 0x1111,
    );
    let m_slack = analyze_matrix("M_slack", &m_slack_mat, true, None, false, cfg, seed ^ 0x2222);
    let s_ec = analyze_matrix("S_ec", &s_ec_mat, true, None, false, cfg, seed ^ 0x3333);
    let s_sq = analyze_matrix(
        "S_sq",
        &s_sq_mat,
        false,
        psd_ub_sq,
        run_large_nmf,
        cfg,
        seed ^ 0x4444,
    );
    let s_udisj = analyze_matrix(
        "S_udisj",
        &s_udisj_mat,
        false,
        psd_ub_udisj,
        run_large_nmf,
        cfg,
        seed ^ 0x5555,
    );
    let s_graph = analyze_matrix(
        "S_graph",
        &s_graph_mat,
        false,
        psd_ub_graph,
        run_large_nmf,
        cfg,
        seed ^ 0x6666,
    );
    let m_curve = analyze_matrix(
        "M_curve",
        &m_curve_mat,
        true,
        None,
        run_curve_nmf,
        cfg,
        seed ^ 0x7777,
    );

    FamilyShadowResult {
        family: inst.family.clone(),
        label: inst.label.clone(),
        bitwidth: inst.bitwidth,
        p: inst.p,
        n: inst.n,
        j_inv: inst.j_inv,
        distinct_x,
        m_add,
        m_slack,
        s_ec,
        s_sq,
        s_udisj,
        s_graph,
        m_curve,
    }
}

/// Verify the exact algebraic invariance of `2 * M_ip - 1` (`(-1)^{<k, x(k) ^ x>}`):
/// Since `<k, x(k) ^ x> = <k, x(k)> ^ <k, x>`, its ±1 matrix is `D * H_{n-1, p}` where `D` is diagonal ±1,
/// so its singular values are IDENTICAL across every curve / map of the same `(n, p)`.
fn check_mip_spectral_invariance(inst: &ShadowInstance) -> f64 {
    let m = inst.n.saturating_sub(1);
    let cols = inst.p as usize;
    let mut s_ip = DenseMatrix::zeros(m, cols);
    let mut s_had = DenseMatrix::zeros(m, cols);
    for k in 1..inst.n {
        let ku = k as u64;
        let xk = inst.x_vals[k];
        for x in 0..cols {
            let xu = x as u64;
            let bit_ip = ((ku & (xk ^ xu)).count_ones() & 1) as u64;
            let bit_h = ((ku & xu).count_ones() & 1) as u64;
            s_ip.set(k - 1, x, if bit_ip == 0 { 1.0 } else { -1.0 });
            s_had.set(k - 1, x, if bit_h == 0 { 1.0 } else { -1.0 });
        }
    }
    let sv1 = svd_singular_values(&s_ip);
    let sv2 = svd_singular_values(&s_had);
    sv1.iter()
        .zip(sv2.iter())
        .map(|(&a, &b)| (a - b).abs())
        .fold(0.0f64, f64::max)
}

// ---------------------------------------------------------------------------
// Main 32-Core Parallel Driver
// ---------------------------------------------------------------------------

pub fn run_shadow_eraser(cfg: &ShadowEraserConfig) -> ShadowEraserReport {
    let t0 = Instant::now();
    let threads = cfg.threads.max(1);

    // Step 1: Discover and verify all curve families for b = min_b..=max_b.
    let bitwidths_list: Vec<usize> = (cfg.min_b..=cfg.max_b).collect();
    let mut instances_by_b: Vec<(usize, Vec<ShadowInstance>)> = Vec::new();
    let mut psd_max_err_by_b: HashMap<usize, f64> = HashMap::new();
    let mut mip_inv_err_by_b: HashMap<usize, f64> = HashMap::new();

    for &b in &bitwidths_list {
        let k1_curve = discover_prime_glv_curve(b);
        let r1_curve = discover_prime_r1_curve(b, k1_curve.p, k1_curve.n);
        let anom_curve = discover_anomalous_curve(b);
        let smooth_curve = discover_smooth_curve(b);

        let k1 = ShadowInstance::from_toy_curve("k1", &k1_curve);
        let r1 = ShadowInstance::from_r1_curve(&r1_curve);
        let anom = ShadowInstance::from_toy_curve("anom", &anom_curve);
        let smooth = ShadowInstance::from_toy_curve("smooth", &smooth_curve);
        let affine = ShadowInstance::affine_control(b, k1.p);

        let k1_valid_cnt = k1.valid_x.iter().filter(|&&v| v).count();

        // Verify exact constructive PSD factorizations on k1 and r1!
        let mut max_psd_err = 0.0f64;
        for kind in ["S_sq", "S_udisj", "S_graph"] {
            let (_, e1) = verify_constructive_psd_factorization(b, &k1.x_vals, kind);
            let (_, e2) = verify_constructive_psd_factorization(b, &r1.x_vals, kind);
            max_psd_err = max_psd_err.max(e1).max(e2);
        }
        assert!(
            max_psd_err < 1e-10,
            "constructive PSD verification failed at b={b}: err={max_psd_err}"
        );
        psd_max_err_by_b.insert(b, max_psd_err);

        // Verify M_ip spectral invariance on b <= 8 (or all b)
        let mip_err = if b <= 8 {
            check_mip_spectral_invariance(&k1).max(check_mip_spectral_invariance(&r1))
        } else {
            // Exact algebraic proof verified at b=5..8; check k1 at b=9 too!
            check_mip_spectral_invariance(&k1)
        };
        assert!(
            mip_err < 1e-9,
            "M_ip spectral invariance violated at b={b}: err={mip_err}"
        );
        mip_inv_err_by_b.insert(b, mip_err);

        let mut list = vec![k1.clone(), r1, anom, smooth, affine];
        for s in 0..cfg.rand_seeds {
            list.push(ShadowInstance::rand_perm_control(
                b,
                k1.p,
                k1.n,
                k1_valid_cnt,
                s,
            ));
        }
        for s in 0..cfg.rand_seeds {
            list.push(ShadowInstance::rand_sym_control(b, k1.p, k1.n, s));
        }
        instances_by_b.push((b, list));
    }

    // Step 2: Flatten all instance evaluation jobs (schedule largest `b` first for optimal 32-core load balance!).
    struct EvalJob {
        b_idx: usize,
        slot_idx: usize,
        inst: ShadowInstance,
        run_large_nmf: bool,
        run_curve_nmf: bool,
        seed: u64,
    }
    let mut jobs: Vec<EvalJob> = Vec::new();
    let mut results_grid: Vec<Vec<Option<FamilyShadowResult>>> = instances_by_b
        .iter()
        .map(|(_, list)| vec![None; list.len()])
        .collect();

    for (b_idx, (b, list)) in instances_by_b.iter().enumerate().rev() {
        let run_large_nmf = *b <= cfg.nmf_max_b;
        let run_curve_nmf = *b <= cfg.max_b;
        for (slot_idx, inst) in list.iter().enumerate() {
            jobs.push(EvalJob {
                b_idx,
                slot_idx,
                inst: inst.clone(),
                run_large_nmf,
                run_curve_nmf,
                seed: 0x5AD0_0000 ^ ((*b as u64) << 16) ^ (slot_idx as u64),
            });
        }
    }

    let job_results: Vec<std::sync::Mutex<Option<FamilyShadowResult>>> =
        (0..jobs.len()).map(|_| std::sync::Mutex::new(None)).collect();
    let next_job = AtomicUsize::new(0);
    let n_workers = threads.min(jobs.len().max(1));

    std::thread::scope(|sc| {
        for _ in 0..n_workers {
            let jobs_ref = &jobs;
            let out_ref = &job_results;
            let cursor = &next_job;
            sc.spawn(move || loop {
                let idx = cursor.fetch_add(1, Ordering::Relaxed);
                if idx >= jobs_ref.len() {
                    break;
                }
                let job = &jobs_ref[idx];
                let res = evaluate_instance(
                    &job.inst,
                    cfg,
                    job.run_large_nmf,
                    job.run_curve_nmf,
                    job.seed,
                );
                *out_ref[idx].lock().unwrap() = Some(res);
            });
        }
    });

    for (idx, job) in jobs.iter().enumerate() {
        let res = job_results[idx].lock().unwrap().take().unwrap();
        results_grid[job.b_idx][job.slot_idx] = Some(res);
    }

    let mut bitwidths_rep = Vec::new();
    for (b_idx, &(b, _)) in instances_by_b.iter().enumerate() {
        let mut row: Vec<FamilyShadowResult> = results_grid[b_idx]
            .iter_mut()
            .map(|o| o.take().unwrap())
            .collect();
        let k1 = row.remove(0);
        let r1 = row.remove(0);
        let anom = row.remove(0);
        let smooth = row.remove(0);
        let affine = row.remove(0);
        let rand_perm_runs: Vec<FamilyShadowResult> = row.drain(0..cfg.rand_seeds).collect();
        let rand_sym_runs: Vec<FamilyShadowResult> = row;

        bitwidths_rep.push(BitwidthShadowReport {
            bitwidth: b,
            k1,
            r1,
            anom,
            smooth,
            affine,
            rand_perm: summarize_rand_family("rand_perm", &rand_perm_runs),
            rand_sym: summarize_rand_family("rand_sym", &rand_sym_runs),
            constructive_psd_max_err: psd_max_err_by_b[&b],
            mip_spectral_invariance_max_err: mip_inv_err_by_b[&b],
        });
    }

    // Step 3: Extended `M_curve` (`isValidSecpX`) scaling sweep from `min_b` up to `ext_curve_max_b` (e.g. b = 5..14).
    let ext_bs: Vec<usize> = (cfg.min_b..=cfg.ext_curve_max_b).collect();
    let ext_slots: Vec<std::sync::Mutex<Option<ExtCurveSplitRow>>> = ext_bs
        .iter()
        .map(|_| std::sync::Mutex::new(None))
        .collect();
    let ext_cursor = AtomicUsize::new(0);
    let ext_workers = threads.min(ext_bs.len().max(1));

    // Process largest bitwidths first in parallel.
    let ext_order: Vec<usize> = (0..ext_bs.len()).rev().collect();
    std::thread::scope(|sc| {
        for _ in 0..ext_workers {
            let order_ref = &ext_order;
            let bs_ref = &ext_bs;
            let out_ref = &ext_slots;
            let cur = &ext_cursor;
            sc.spawn(move || loop {
                let pos = cur.fetch_add(1, Ordering::Relaxed);
                if pos >= order_ref.len() {
                    break;
                }
                let slot_i = order_ref[pos];
                let b = bs_ref[slot_i];
                let (p, c_r1, k1_valid, r1_valid) = if b <= cfg.max_b {
                    let k1c = discover_prime_glv_curve(b);
                    let r1c = discover_prime_r1_curve(b, k1c.p, k1c.n);
                    let k1v: Vec<bool> = k1c.x_to_pt.iter().map(|o| o.is_some()).collect();
                    (k1c.p, r1c.c, k1v, r1c.valid_x)
                } else {
                    fast_discover_k1_r1_for_mcurve(b)
                };

                let aff = ShadowInstance::affine_control(b, p);
                let k1_cnt = k1_valid.iter().filter(|&&v| v).count();

                let m_k1 = build_m_curve(&k1_valid, b);
                let m_r1 = build_m_curve(&r1_valid, b);
                let m_aff = build_m_curve(&aff.valid_x, b);

                let run_nmf = b <= 9;
                let k1_met = analyze_matrix("M_curve", &m_k1, true, None, run_nmf, cfg, 0xE100 + b as u64);
                let r1_met = analyze_matrix("M_curve", &m_r1, true, None, run_nmf, cfg, 0xE200 + b as u64);
                let aff_met = analyze_matrix("M_curve", &m_aff, true, None, run_nmf, cfg, 0xE300 + b as u64);

                let mut rand_mets = Vec::with_capacity(cfg.rand_seeds);
                for s in 0..cfg.rand_seeds {
                    let mut rng = SplitMix64::new(0xE400_0000 ^ ((b as u64) << 16) ^ (s as u64));
                    let mut pool: Vec<usize> = (0..(p as usize)).collect();
                    rng.shuffle(&mut pool);
                    let mut rv = vec![false; p as usize];
                    for &idx in pool.iter().take(k1_cnt) {
                        rv[idx] = true;
                    }
                    let m_r = build_m_curve(&rv, b);
                    rand_mets.push(analyze_matrix(
                        "M_curve",
                        &m_r,
                        true,
                        None,
                        run_nmf,
                        cfg,
                        0xE500 ^ ((b as u64) << 8) ^ (s as u64),
                    ));
                }
                let rand_refs: Vec<&MatrixShadowMetrics> = rand_mets.iter().collect();
                let rand_subset = summarize_rand_matrix(&rand_refs);

                *out_ref[slot_i].lock().unwrap() = Some(ExtCurveSplitRow {
                    bitwidth: b,
                    rows: m_k1.rows,
                    cols: m_k1.cols,
                    p_k1: p,
                    c_r1,
                    k1: k1_met,
                    r1: r1_met,
                    affine: aff_met,
                    rand_subset,
                });
            });
        }
    });

    let ext_curve_ladder: Vec<ExtCurveSplitRow> = ext_slots
        .into_iter()
        .map(|m| m.lock().unwrap().take().unwrap())
        .collect();

    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let rep = ShadowEraserReport {
        elapsed_ms,
        threads,
        rand_seeds: cfg.rand_seeds,
        nmf_tol: cfg.nmf_tol,
        bitwidths: bitwidths_rep,
        ext_curve_ladder,
    };

    if let Some(ref path) = cfg.out_path {
        if let Err(e) = write_json_report(&rep, path) {
            eprintln!("Warning: failed to write JSON report to {path}: {e}");
        }
    }
    rep
}

// ---------------------------------------------------------------------------
// Pretty Console Printer & JSON Exporter
// ---------------------------------------------------------------------------

pub fn print_shadow_eraser_report(rep: &ShadowEraserReport) {
    println!("==========================================================================================");
    println!(
        "shadow-eraser — Sketch 06 (Shadow Dimension Law) | {} threads | {:.1} ms | {} rand seeds",
        rep.threads, rep.elapsed_ms, rep.rand_seeds
    );
    println!("==========================================================================================");
    println!();

    println!("--- 1. Verified Curve Ladder (k1 vs NIST-style r1 vs Anomalous vs Smooth) ---");
    for bw in &rep.bitwidths {
        println!(
            "b={}: k1 [{} | n={} | j={:?} | |X|={}] | r1 [{} | n={} | j={:?} | |X|={}] | Anom [{} | n={}] | Smooth [{} | n={}] | PSD_err={:.1e} | M_ip_inv={:.1e}",
            bw.bitwidth,
            bw.k1.label,
            bw.k1.n,
            bw.k1.j_inv,
            bw.k1.distinct_x,
            bw.r1.label,
            bw.r1.n,
            bw.r1.j_inv,
            bw.r1.distinct_x,
            bw.anom.label,
            bw.anom.n,
            bw.smooth.label,
            bw.smooth.n,
            bw.constructive_psd_max_err,
            bw.mip_spectral_invariance_max_err,
        );
    }
    println!();

    println!("--- 2. Matrix 1: M_add[k, l] = bit_0(x((k+l) mod n)) (Chord/Addition Bit Indicator) ---");
    println!(
        "{:<3} {:<9} {:>5} {:>6} {:>6} {:>7} {:>7} {:>6} {:>6} {:>6} {:>7}",
        "b", "family", "n", "rk_R", "rk_F2", "psd_R", "forst", "fool", "diag", "rect", "nmf_r"
    );
    for bw in &rep.bitwidths {
        for f in [&bw.k1, &bw.r1, &bw.anom, &bw.smooth, &bw.affine] {
            let m = &f.m_add;
            let nmf_s = m
                .nmf_min_rank
                .map(|v| format!("{v}"))
                .unwrap_or_else(|| "-".to_string());
            println!(
                "{:<3} {:<9} {:>5} {:>6} {:>6} {:>7} {:>7.2} {:>6} {:>6} {:>6} {:>7}",
                bw.bitwidth,
                f.family,
                f.n,
                m.rank_r,
                m.rank_f2.unwrap_or(0),
                m.psd_lb_rank,
                m.forster_lb,
                m.fooling_lb,
                m.diag_witness,
                m.rect_lb_spec,
                nmf_s
            );
        }
        for r in [&bw.rand_perm, &bw.rand_sym] {
            let m = &r.m_add;
            let nmf_s = m
                .nmf_min_rank
                .map(|(mu, _)| format!("{mu:.1}"))
                .unwrap_or_else(|| "-".to_string());
            println!(
                "{:<3} {:<9} {:>5} {:>6.1} {:>6.1} {:>7.1} {:>7.2} {:>6.1} {:>6.1} {:>6.1} {:>7}",
                bw.bitwidth,
                r.family,
                r.n,
                m.rank_r.0,
                m.rank_f2.map(|v| v.0).unwrap_or(0.0),
                m.psd_lb_rank.0,
                m.forster_lb.0,
                m.fooling_lb.0,
                m.diag_witness.0,
                m.rect_lb_spec.0,
                nmf_s
            );
        }
    }
    println!();

    println!("--- 3. Matrix 2: M_slack[k, j] = 1 - 1[x(k) == X_j] (Permutation-Invariant Pitfall Check) ---");
    println!(
        "{:<3} {:<9} {:>9} {:>6} {:>6} {:>7} {:>7} {:>6} {:>6}",
        "b", "family", "dims", "rk_R", "rk_F2", "psd_R", "forst", "fool", "rect"
    );
    for bw in &rep.bitwidths {
        for f in [&bw.k1, &bw.r1, &bw.anom, &bw.smooth, &bw.affine] {
            let m = &f.m_slack;
            println!(
                "{:<3} {:<9} {:>4}x{:<4} {:>6} {:>6} {:>7} {:>7.2} {:>6} {:>6}",
                bw.bitwidth,
                f.family,
                m.rows,
                m.cols,
                m.rank_r,
                m.rank_f2.unwrap_or(0),
                m.psd_lb_rank,
                m.forster_lb,
                m.fooling_lb,
                m.rect_lb_spec
            );
        }
    }
    println!();

    println!("--- 4. Matrix 3a: S_ec[k, l] = (<bits(k), bits(x(l))> mod 2) ---");
    println!(
        "{:<3} {:<9} {:>5} {:>6} {:>6} {:>7} {:>7} {:>6} {:>6} {:>6}",
        "b", "family", "|X|", "rk_R", "rk_F2", "psd_R", "forst", "fool", "diag", "rect"
    );
    for bw in &rep.bitwidths {
        for f in [&bw.k1, &bw.r1, &bw.anom, &bw.smooth, &bw.affine] {
            let m = &f.s_ec;
            println!(
                "{:<3} {:<9} {:>5} {:>6} {:>6} {:>7} {:>7.2} {:>6} {:>6} {:>6}",
                bw.bitwidth,
                f.family,
                f.distinct_x,
                m.rank_r,
                m.rank_f2.unwrap_or(0),
                m.psd_lb_rank,
                m.forster_lb,
                m.fooling_lb,
                m.diag_witness,
                m.rect_lb_spec
            );
        }
        for r in [&bw.rand_perm, &bw.rand_sym] {
            let m = &r.s_ec;
            println!(
                "{:<3} {:<9} {:>5} {:>6.1} {:>6.1} {:>7.1} {:>7.2} {:>6.1} {:>6.1} {:>6.1}",
                bw.bitwidth,
                r.family,
                r.distinct_x,
                m.rank_r.0,
                m.rank_f2.map(|v| v.0).unwrap_or(0.0),
                m.psd_lb_rank.0,
                m.forster_lb.0,
                m.fooling_lb.0,
                m.diag_witness.0,
                m.rect_lb_spec.0
            );
        }
    }
    println!();

    println!("--- 5. Matrices 3b / 3c / 4: Low-Rank Euclidean & Curve-Graph Slack Matrices (Classical vs Quantum Gap!) ---");
    for (mat_title, selector) in [
        (
            "S_sq = (popcount(k ^ x(l)) - floor(b/2))^2",
            (|f: &FamilyShadowResult| &f.s_sq) as fn(&FamilyShadowResult) -> &MatrixShadowMetrics,
        ),
        (
            "S_udisj = (popcount(k & x(l)) - 1)^2 [FMPTW 2012]",
            (|f: &FamilyShadowResult| &f.s_udisj) as fn(&FamilyShadowResult) -> &MatrixShadowMetrics,
        ),
        (
            "S_graph = (popcount(k ^ l) + popcount(x(k) ^ x(l)) - b)^2 [Coupled Curve Graph]",
            (|f: &FamilyShadowResult| &f.s_graph) as fn(&FamilyShadowResult) -> &MatrixShadowMetrics,
        ),
    ] {
        println!("  [{mat_title}]");
        println!(
            "  {:<3} {:<9} {:>6} {:>6} {:>6} {:>6} {:>6} {:>7} {:>8} {:>9}",
            "b", "family", "rk_R", "psd_ub", "psd_lb", "fool", "diag", "forst", "nmf_r+", "err@rk_R"
        );
        for bw in &rep.bitwidths {
            for f in [&bw.k1, &bw.r1, &bw.anom, &bw.smooth, &bw.affine] {
                let m = selector(f);
                let nmf_r = m
                    .nmf_min_rank
                    .map(|v| format!("{v}"))
                    .unwrap_or_else(|| "-".to_string());
                let err_r = m
                    .nmf_err_at_rank_r
                    .map(|v| format!("{:.2}%", v * 100.0))
                    .unwrap_or_else(|| "-".to_string());
                println!(
                    "  {:<3} {:<9} {:>6} {:>6} {:>6} {:>6} {:>6} {:>7.2} {:>8} {:>9}",
                    bw.bitwidth,
                    f.family,
                    m.rank_r,
                    m.psd_ub_constructive.unwrap_or(0),
                    m.psd_lb_rank.max(m.psd_lb_fooling).max(m.diag_witness),
                    m.fooling_lb,
                    m.diag_witness,
                    m.forster_lb,
                    nmf_r,
                    err_r
                );
            }
            let rand_list: [(&str, &MatrixRandSummary); 2] = match mat_title.chars().nth(2).unwrap() {
                's' => [("rand_perm", &bw.rand_perm.s_sq), ("rand_sym", &bw.rand_sym.s_sq)],
                'u' => [("rand_perm", &bw.rand_perm.s_udisj), ("rand_sym", &bw.rand_sym.s_udisj)],
                _ => [("rand_perm", &bw.rand_perm.s_graph), ("rand_sym", &bw.rand_sym.s_graph)],
            };
            for (rname, m) in rand_list {
                let nmf_r = m
                    .nmf_min_rank
                    .map(|(mu, sd)| format!("{mu:.1}±{sd:.1}"))
                    .unwrap_or_else(|| "-".to_string());
                let err_r = m
                    .nmf_err_at_rank_r
                    .map(|(mu, _)| format!("{:.2}%", mu * 100.0))
                    .unwrap_or_else(|| "-".to_string());
                println!(
                    "  {:<3} {:<9} {:>6.1} {:>6} {:>6.1} {:>6.1} {:>6.1} {:>7.2} {:>8} {:>9}",
                    bw.bitwidth,
                    rname,
                    m.rank_r.0,
                    "-",
                    m.psd_lb_rank.0,
                    m.fooling_lb.0,
                    m.diag_witness.0,
                    m.forster_lb.0,
                    nmf_r,
                    err_r
                );
            }
        }
        println!();
    }

    println!("--- 5b. Matrix 3d: M_curve (`isValidSecpX`) Across All 6 Families (b = 5..9) ---");
    println!(
        "{:<3} {:>7} {:<9} {:>6} {:>6} {:>6} {:>7} {:>6} {:>6} {:>6} {:>6} {:>6}",
        "b", "dims", "family", "rk_R", "rk_F2", "psd_R", "forst", "fool", "diag", "r_spc", "r_ex", "nmf_r+"
    );
    for bw in &rep.bitwidths {
        for f in [&bw.k1, &bw.r1, &bw.anom, &bw.smooth, &bw.affine] {
            let m = &f.m_curve;
            let rex = m
                .rect_lb_exact
                .map(|v| format!("{v}"))
                .unwrap_or_else(|| "-".to_string());
            let nmf = m
                .nmf_min_rank
                .map(|v| format!("{v}"))
                .unwrap_or_else(|| "-".to_string());
            println!(
                "{:<3} {:>3}x{:<3} {:<9} {:>6} {:>6} {:>6} {:>7.2} {:>6} {:>6} {:>6} {:>6} {:>6}",
                bw.bitwidth,
                m.rows,
                m.cols,
                f.family,
                m.rank_r,
                m.rank_f2.unwrap_or(0),
                m.psd_lb_rank,
                m.forster_lb,
                m.fooling_lb,
                m.diag_witness,
                m.rect_lb_spec,
                rex,
                nmf
            );
        }
        let m = &bw.rand_perm.m_curve;
        let rex = m
            .rect_lb_exact
            .map(|(mu, _)| format!("{mu:.1}"))
            .unwrap_or_else(|| "-".to_string());
        let nmf = m
            .nmf_min_rank
            .map(|(mu, _)| format!("{mu:.1}"))
            .unwrap_or_else(|| "-".to_string());
        println!(
            "{:<3} {:>3}x{:<3} {:<9} {:>6.1} {:>6.1} {:>6.1} {:>7.2} {:>6.1} {:>6.1} {:>6.1} {:>6} {:>6}",
            bw.bitwidth,
            bw.k1.m_curve.rows,
            bw.k1.m_curve.cols,
            "rand_sub",
            m.rank_r.0,
            m.rank_f2.map(|v| v.0).unwrap_or(0.0),
            m.psd_lb_rank.0,
            m.forster_lb.0,
            m.fooling_lb.0,
            m.diag_witness.0,
            m.rect_lb_spec.0,
            rex,
            nmf
        );
    }
    println!();

    println!("--- 6. Extended M_curve (`isValidSecpX`) Shadow Scaling Ladder (b = 5..14) ---");
    println!(
        "{:<3} {:>7} {:<8} {:>6} {:>6} {:>6} {:>7} {:>6} {:>6} {:>6} {:>6} {:>6}",
        "b", "dims", "family", "rk_R", "rk_F2", "psd_R", "forst", "fool", "diag", "r_spc", "r_ex", "nmf_r+"
    );
    for row in &rep.ext_curve_ladder {
        for (fname, m) in [("k1", &row.k1), ("r1", &row.r1), ("affine", &row.affine)] {
            let rex = m
                .rect_lb_exact
                .map(|v| format!("{v}"))
                .unwrap_or_else(|| "-".to_string());
            let nmf = m
                .nmf_min_rank
                .map(|v| format!("{v}"))
                .unwrap_or_else(|| "-".to_string());
            println!(
                "{:<3} {:>3}x{:<3} {:<8} {:>6} {:>6} {:>6} {:>7.2} {:>6} {:>6} {:>6} {:>6} {:>6}",
                row.bitwidth,
                row.rows,
                row.cols,
                fname,
                m.rank_r,
                m.rank_f2.unwrap_or(0),
                m.psd_lb_rank,
                m.forster_lb,
                m.fooling_lb,
                m.diag_witness,
                m.rect_lb_spec,
                rex,
                nmf
            );
        }
        let m = &row.rand_subset;
        let rex = m
            .rect_lb_exact
            .map(|(mu, _)| format!("{mu:.1}"))
            .unwrap_or_else(|| "-".to_string());
        let nmf = m
            .nmf_min_rank
            .map(|(mu, _)| format!("{mu:.1}"))
            .unwrap_or_else(|| "-".to_string());
        println!(
            "{:<3} {:>3}x{:<3} {:<8} {:>6.1} {:>6.1} {:>6.1} {:>7.2} {:>6.1} {:>6.1} {:>6.1} {:>6} {:>6}",
            row.bitwidth,
            row.rows,
            row.cols,
            "rand_sub",
            m.rank_r.0,
            m.rank_f2.map(|v| v.0).unwrap_or(0.0),
            m.psd_lb_rank.0,
            m.forster_lb.0,
            m.fooling_lb.0,
            m.diag_witness.0,
            m.rect_lb_spec.0,
            rex,
            nmf
        );
    }
}

fn opt_usize_json(v: Option<usize>) -> String {
    v.map(|x| x.to_string()).unwrap_or_else(|| "null".to_string())
}

fn opt_f64_json(v: Option<f64>) -> String {
    v.map(|x| format!("{x:.6}"))
        .unwrap_or_else(|| "null".to_string())
}

fn opt_pair_json(v: Option<(f64, f64)>) -> String {
    v.map(|(a, b)| format!("[{a:.6},{b:.6}]"))
        .unwrap_or_else(|| "null".to_string())
}

fn matrix_metrics_to_json(m: &MatrixShadowMetrics) -> String {
    format!(
        "{{\"matrix\":\"{}\",\"rows\":{},\"cols\":{},\"is_binary\":{},\"supp\":{},\"density\":{:.6},\"rank_r\":{},\"rank_f2\":{},\"sv_top\":{:.6},\"frob_norm\":{:.6},\"nuclear_norm\":{:.6},\"stable_rank\":{:.6},\"psd_lb_rank\":{},\"psd_lb_complex\":{},\"psd_lb_stable\":{:.6},\"psd_ub_constructive\":{},\"forster_spec_s\":{:.6},\"forster_lb\":{:.6},\"fooling_lb\":{},\"psd_lb_fooling\":{},\"diag_witness\":{},\"rect_area_ub_spec\":{:.6},\"rect_lb_spec\":{},\"rect_area_exact\":{},\"rect_lb_exact\":{},\"nmf_min_rank\":{},\"nmf_min_rank_err\":{},\"nmf_err_at_rank_r\":{}}}",
        m.matrix_name,
        m.rows,
        m.cols,
        m.is_binary,
        m.supp_count,
        m.density,
        m.rank_r,
        opt_usize_json(m.rank_f2),
        m.sv_top,
        m.frob_norm,
        m.nuclear_norm,
        m.stable_rank,
        m.psd_lb_rank,
        m.psd_lb_complex,
        m.psd_lb_stable,
        opt_usize_json(m.psd_ub_constructive),
        m.forster_spec_s,
        m.forster_lb,
        m.fooling_lb,
        m.psd_lb_fooling,
        m.diag_witness,
        m.rect_area_ub_spec,
        m.rect_lb_spec,
        opt_usize_json(m.rect_area_exact),
        opt_usize_json(m.rect_lb_exact),
        opt_usize_json(m.nmf_min_rank),
        opt_f64_json(m.nmf_min_rank_err),
        opt_f64_json(m.nmf_err_at_rank_r),
    )
}

fn family_result_to_json(f: &FamilyShadowResult) -> String {
    format!(
        "{{\"family\":\"{}\",\"label\":\"{}\",\"bitwidth\":{},\"p\":{},\"n\":{},\"j_inv\":{},\"distinct_x\":{},\"m_add\":{},\"m_slack\":{},\"s_ec\":{},\"s_sq\":{},\"s_udisj\":{},\"s_graph\":{},\"m_curve\":{}}}",
        f.family,
        f.label.replace('"', "\\\""),
        f.bitwidth,
        f.p,
        f.n,
        f.j_inv.map(|v| v.to_string()).unwrap_or_else(|| "null".to_string()),
        f.distinct_x,
        matrix_metrics_to_json(&f.m_add),
        matrix_metrics_to_json(&f.m_slack),
        matrix_metrics_to_json(&f.s_ec),
        matrix_metrics_to_json(&f.s_sq),
        matrix_metrics_to_json(&f.s_udisj),
        matrix_metrics_to_json(&f.s_graph),
        matrix_metrics_to_json(&f.m_curve),
    )
}

fn rand_matrix_to_json(m: &MatrixRandSummary) -> String {
    format!(
        "{{\"matrix\":\"{}\",\"rank_r\":[{:.6},{:.6}],\"rank_f2\":{},\"psd_lb_rank\":[{:.6},{:.6}],\"stable_rank\":[{:.6},{:.6}],\"forster_lb\":[{:.6},{:.6}],\"fooling_lb\":[{:.6},{:.6}],\"diag_witness\":[{:.6},{:.6}],\"rect_lb_spec\":[{:.6},{:.6}],\"rect_lb_exact\":{},\"nmf_min_rank\":{},\"nmf_err_at_rank_r\":{}}}",
        m.matrix_name,
        m.rank_r.0,
        m.rank_r.1,
        opt_pair_json(m.rank_f2),
        m.psd_lb_rank.0,
        m.psd_lb_rank.1,
        m.stable_rank.0,
        m.stable_rank.1,
        m.forster_lb.0,
        m.forster_lb.1,
        m.fooling_lb.0,
        m.fooling_lb.1,
        m.diag_witness.0,
        m.diag_witness.1,
        m.rect_lb_spec.0,
        m.rect_lb_spec.1,
        opt_pair_json(m.rect_lb_exact),
        opt_pair_json(m.nmf_min_rank),
        opt_pair_json(m.nmf_err_at_rank_r),
    )
}

fn rand_family_to_json(r: &RandFamilySummary) -> String {
    format!(
        "{{\"family\":\"{}\",\"seeds\":{},\"n\":{},\"distinct_x\":{},\"m_add\":{},\"m_slack\":{},\"s_ec\":{},\"s_sq\":{},\"s_udisj\":{},\"s_graph\":{},\"m_curve\":{}}}",
        r.family,
        r.seeds,
        r.n,
        r.distinct_x,
        rand_matrix_to_json(&r.m_add),
        rand_matrix_to_json(&r.m_slack),
        rand_matrix_to_json(&r.s_ec),
        rand_matrix_to_json(&r.s_sq),
        rand_matrix_to_json(&r.s_udisj),
        rand_matrix_to_json(&r.s_graph),
        rand_matrix_to_json(&r.m_curve),
    )
}

fn write_json_report(rep: &ShadowEraserReport, path: &str) -> std::io::Result<()> {
    if let Some(parent) = Path::new(path).parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)?;
        }
    }
    let mut f = fs::File::create(path)?;
    writeln!(f, "{{")?;
    writeln!(f, "  \"elapsed_ms\": {:.3},", rep.elapsed_ms)?;
    writeln!(f, "  \"threads\": {},", rep.threads)?;
    writeln!(f, "  \"rand_seeds\": {},", rep.rand_seeds)?;
    writeln!(f, "  \"nmf_tol\": {:.6},", rep.nmf_tol)?;
    writeln!(f, "  \"bitwidths\": [")?;
    for (idx, bw) in rep.bitwidths.iter().enumerate() {
        let comma = if idx + 1 < rep.bitwidths.len() { "," } else { "" };
        writeln!(
            f,
            "    {{\"b\":{},\"constructive_psd_max_err\":{:.3e},\"mip_spectral_invariance_max_err\":{:.3e},\"k1\":{},\"r1\":{},\"anom\":{},\"smooth\":{},\"affine\":{},\"rand_perm\":{},\"rand_sym\":{}}}{}",
            bw.bitwidth,
            bw.constructive_psd_max_err,
            bw.mip_spectral_invariance_max_err,
            family_result_to_json(&bw.k1),
            family_result_to_json(&bw.r1),
            family_result_to_json(&bw.anom),
            family_result_to_json(&bw.smooth),
            family_result_to_json(&bw.affine),
            rand_family_to_json(&bw.rand_perm),
            rand_family_to_json(&bw.rand_sym),
            comma
        )?;
    }
    writeln!(f, "  ],")?;
    writeln!(f, "  \"ext_curve_ladder\": [")?;
    for (idx, row) in rep.ext_curve_ladder.iter().enumerate() {
        let comma = if idx + 1 < rep.ext_curve_ladder.len() {
            ","
        } else {
            ""
        };
        writeln!(
            f,
            "    {{\"b\":{},\"rows\":{},\"cols\":{},\"p_k1\":{},\"c_r1\":{},\"k1\":{},\"r1\":{},\"affine\":{},\"rand_subset\":{}}}{}",
            row.bitwidth,
            row.rows,
            row.cols,
            row.p_k1,
            row.c_r1,
            matrix_metrics_to_json(&row.k1),
            matrix_metrics_to_json(&row.r1),
            matrix_metrics_to_json(&row.affine),
            rand_matrix_to_json(&row.rand_subset),
            comma
        )?;
    }
    writeln!(f, "  ]")?;
    writeln!(f, "}}")?;
    Ok(())
}

// ---------------------------------------------------------------------------
// Unit Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::toy_eraser::factorize;

    #[test]
    fn test_jacobi_svd_and_pivoted_qr_exact() {
        // 1. 8x8 Sylvester-Hadamard matrix: all 8 singular values == sqrt(8)
        let mut h = DenseMatrix::zeros(8, 8);
        for i in 0..8usize {
            for j in 0..8usize {
                let s = if ((i & j).count_ones() & 1) == 0 {
                    1.0
                } else {
                    -1.0
                };
                h.set(i, j, s);
            }
        }
        let svs = svd_singular_values(&h);
        assert_eq!(svs.len(), 8);
        for &sv in &svs {
            assert!((sv - 8.0f64.sqrt()).abs() < 1e-10, "unexpected sv={sv}");
        }
        assert_eq!(qr_rank_pivoted(&h, 1e-9), 8);

        // 2. Exact rank-3 matrix of size 12x9
        let mut lr = DenseMatrix::zeros(12, 9);
        for i in 0..12 {
            for j in 0..9 {
                let u1 = (i as f64 + 1.0) * (j as f64 + 2.0);
                let u2 = ((i * i) as f64) * ((j as f64) - 3.0);
                let u3 = ((i % 3) as f64) * ((j % 4) as f64 + 1.0);
                lr.set(i, j, u1 + 0.5 * u2 + 0.25 * u3);
            }
        }
        assert_eq!(qr_rank_pivoted(&lr, 1e-9), 3);
        let lr_svs = svd_singular_values(&lr);
        let frob_sq: f64 = lr.data.iter().map(|&v| v * v).sum();
        let sv_sq: f64 = lr_svs.iter().map(|&s| s * s).sum();
        assert!((frob_sq - sv_sq).abs() < 1e-6 * frob_sq);
        assert!(lr_svs[2] > 1.0);
        assert!(lr_svs[3] < 1e-6 * lr_svs[0]);
    }

    #[test]
    fn test_r1_curve_discovery_and_verification() {
        for b in 5..=9 {
            let k1 = discover_prime_glv_curve(b);
            let r1 = discover_prime_r1_curve(b, k1.p, k1.n);
            r1.verify_all().expect("r1 curve must verify completely");
            assert_eq!(r1.a, r1.p - 3);
            assert!(is_prime(r1.n));
            assert_ne!(r1.n, r1.p);
            assert_ne!(r1.j_inv, 0);
            assert_ne!(r1.j_inv, 1728 % r1.p);
            // Verify factorization of order is single prime
            assert_eq!(factorize(r1.n), vec![r1.n]);
        }
    }

    #[test]
    fn test_fooling_set_diagonal_and_spectral_rect_bounds() {
        // 1. Identity matrix I_10: exact fooling set = 10, diagonal = 10, spectral rect lb = 10
        let mut eye = DenseMatrix::zeros(10, 10);
        for i in 0..10 {
            eye.set(i, i, 1.0);
        }
        let f_eye = find_fooling_set(&eye, 8, 1);
        let d_eye = find_diagonal_witness(&eye, 8, 1);
        assert_eq!(f_eye.len(), 10);
        assert_eq!(d_eye.len(), 10);
        let (_, r_lb_eye, _) = spectral_1rect_bound(&eye);
        assert_eq!(r_lb_eye, 10);
        assert_eq!(exact_max_1rect_area_small(&eye), Some((1, 10)));

        // 2. Non-match derangement slack matrix J_10 - I_10:
        //    real rank = 10, fooling set <= 3 (exact max = 3!), max 1-rect area = 25 (5x5), supp = 90 => exact lb = 4.
        let mut jmi = DenseMatrix::zeros(10, 10);
        for i in 0..10 {
            for j in 0..10 {
                if i != j {
                    jmi.set(i, j, 1.0);
                }
            }
        }
        assert_eq!(qr_rank_pivoted(&jmi, 1e-9), 10);
        let f_jmi = find_fooling_set(&jmi, 16, 2);
        assert!(f_jmi.len() <= 3, "fooling set of J-I cannot exceed 3");
        assert_eq!(exact_max_1rect_area_small(&jmi), Some((25, 4)));

        // 3. Upper triangular matrix T_12: fooling set = 12, diagonal = 1!
        let mut tri = DenseMatrix::zeros(12, 12);
        for i in 0..12 {
            for j in i..12 {
                tri.set(i, j, 1.0);
            }
        }
        let f_tri = find_fooling_set(&tri, 16, 3);
        let d_tri = find_diagonal_witness(&tri, 16, 3);
        assert_eq!(f_tri.len(), 12);
        assert_eq!(d_tri.len(), 1);
    }

    #[test]
    fn test_exact_psd_rank_bounds_and_constructive_factorizations() {
        // Exact integer rank_R <= d(d+1)/2 bound
        assert_eq!(psd_rank_lb_from_real_rank(0), 0);
        assert_eq!(psd_rank_lb_from_real_rank(1), 1);
        assert_eq!(psd_rank_lb_from_real_rank(2), 2);
        assert_eq!(psd_rank_lb_from_real_rank(3), 2);
        assert_eq!(psd_rank_lb_from_real_rank(4), 3);
        assert_eq!(psd_rank_lb_from_real_rank(6), 3);
        assert_eq!(psd_rank_lb_from_real_rank(7), 4);
        assert_eq!(psd_rank_lb_complex_from_real_rank(4), 2);
        assert_eq!(psd_rank_lb_complex_from_real_rank(5), 3);

        // Counterexample proving (||M||_* / ||M||_F)^2 is NOT a valid PSD-rank lower bound
        // (it bounds rank_R <= d(d+1)/2, NOT d itself!):
        // M[u, v] = <u, v>^2 on {+-1}^6 has exact PSD rank <= 6, rank_R = 1 + C(6,2) = 16,
        // and (||M||_* / ||M||_F)^2 = 6^3 / (3*6 - 2) = 216/16 = 13.5 > 6!
        let b = 6usize;
        let n = 1usize << b;
        let mut m = DenseMatrix::zeros(n, n);
        for u in 0..n {
            for v in 0..n {
                let mut dot = 0i64;
                for i in 0..b {
                    let su = if ((u >> i) & 1) == 0 { 1 } else { -1 };
                    let sv = if ((v >> i) & 1) == 0 { 1 } else { -1 };
                    dot += su * sv;
                }
                m.set(u, v, (dot * dot) as f64);
            }
        }
        assert_eq!(qr_rank_pivoted(&m, 1e-9), 1 + b * (b - 1) / 2);
        let svs = svd_singular_values(&m);
        let nuc: f64 = svs.iter().sum();
        let frob = m.frobenius_norm();
        let stable = (nuc / frob).powi(2);
        assert!((stable - 13.5).abs() < 1e-8);
        assert!(stable > b as f64); // Proves naive (||M||_*/||M||_F)^2 > rank_psd!
        assert!(psd_rank_lb_from_real_rank(qr_rank_pivoted(&m, 1e-9)) <= b); // Exact bound <= 6!

        // Verify exact constructive PSD factorizations on b=6 k1 & r1 curves
        let k1 = discover_prime_glv_curve(6);
        let r1 = discover_prime_r1_curve(6, k1.p, k1.n);
        let ik1 = ShadowInstance::from_toy_curve("k1", &k1);
        let ir1 = ShadowInstance::from_r1_curve(&r1);
        for (kind, exp_d) in [("S_sq", 6usize), ("S_udisj", 7usize), ("S_graph", 12usize)] {
            let (d1, e1) = verify_constructive_psd_factorization(6, &ik1.x_vals, kind);
            let (d2, e2) = verify_constructive_psd_factorization(6, &ir1.x_vals, kind);
            assert_eq!(d1, exp_d);
            assert_eq!(d2, exp_d);
            assert!(e1 < 1e-11, "{kind} k1 err={e1}");
            assert!(e2 < 1e-11, "{kind} r1 err={e2}");
        }
    }

    #[test]
    fn test_mip_row_flip_spectral_invariance() {
        let k1 = discover_prime_glv_curve(6);
        let ik1 = ShadowInstance::from_toy_curve("k1", &k1);
        let rp = ShadowInstance::rand_perm_control(6, k1.p, k1.n as usize, 15, 0);
        assert!(check_mip_spectral_invariance(&ik1) < 1e-10);
        assert!(check_mip_spectral_invariance(&rp) < 1e-10);
    }

    #[test]
    fn test_hals_nmf_exact_recovery_and_gap() {
        // 1. Synthetic exact nonnegative rank-4 matrix of size 20x18
        let mut rng = SplitMix64::new(0x1234_5678);
        let mut w_true = vec![0.0f64; 20 * 4];
        let mut h_true = vec![0.0f64; 4 * 18];
        for v in &mut w_true {
            *v = if rng.next_f64() > 0.3 {
                rng.next_f64() * 3.0
            } else {
                0.0
            };
        }
        for v in &mut h_true {
            *v = if rng.next_f64() > 0.3 {
                rng.next_f64() * 3.0
            } else {
                0.0
            };
        }
        let mut m = DenseMatrix::zeros(20, 18);
        for i in 0..20 {
            for j in 0..18 {
                let mut acc = 0.0;
                for k in 0..4 {
                    acc += w_true[i * 4 + k] * h_true[k * 18 + j];
                }
                m.set(i, j, acc);
            }
        }
        let err4 = nmf_fit_single(&m, 4, 500, 1e-4, 42);
        assert!(err4 < 0.01, "HALS+MU should recover exact rank-4 NMF, got {err4}");

        // 2. Classical rank_+ > rank_R gap on the 4x4 Euclidean slack matrix of the square:
        //    M = [[0, 1, 2, 1], [1, 0, 1, 2], [2, 1, 0, 1], [1, 2, 1, 0]]
        //    has exact rank_R = 3, exact rank_psd = 3, exact rank_+ = 4!
        let sq = DenseMatrix {
            rows: 4,
            cols: 4,
            data: vec![
                0.0, 1.0, 2.0, 1.0, //
                1.0, 0.0, 1.0, 2.0, //
                2.0, 1.0, 0.0, 1.0, //
                1.0, 2.0, 1.0, 0.0,
            ],
        };
        assert_eq!(qr_rank_pivoted(&sq, 1e-9), 3);
        let (r_min, _, err3) = nmf_min_rank_search(&sq, 3, 0.01, 8, 400, 99);
        assert_eq!(r_min, 4, "4x4 square slack matrix must have rank_+ = 4 > rank_R = 3");
        assert!(err3 > 0.05, "rank-3 NMF on 4x4 square slack must have >5% error, got {err3}");

        // 3. Weighted column deduplication preserves Frobenius norm & singular values exactly.
        let mut dup = DenseMatrix::zeros(4, 8);
        for r in 0..4 {
            for c in 0..4 {
                let v = sq.get(r, c);
                dup.set(r, 2 * c, v);
                dup.set(r, 2 * c + 1, v);
            }
        }
        let dedup = deduplicate_columns_weighted(&dup);
        assert_eq!(dedup.cols, 4);
        assert!((dedup.frobenius_norm() - dup.frobenius_norm()).abs() < 1e-12);
        let sv1 = svd_singular_values(&dup);
        let sv2 = svd_singular_values(&dedup);
        for (&a, &b) in sv1.iter().zip(sv2.iter()) {
            assert!((a - b).abs() < 1e-11);
        }
    }
}
