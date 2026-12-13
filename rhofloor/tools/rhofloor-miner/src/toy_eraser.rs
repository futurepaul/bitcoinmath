//! `toy-eraser` — 32-core Empirical Falsification Suite for `sketches/01..04`.
//!
//! Pure Rust `std` (zero external crates), parallelized across CPU cores with `std::thread::scope`.
//! Every curve, GLV endomorphism, `𝔽₂` rank, Walsh–Hadamard discrepancy, mutual information,
//! bit-routing matrix, and ANF hitting-set size is computed exactly and verified.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::io::Write;
use std::path::Path;
use std::time::Instant;

// ---------------------------------------------------------------------------
// Configuration
// ---------------------------------------------------------------------------

pub struct ToyEraserConfig {
    pub threads: usize,
    pub out_path: Option<String>,
    pub rand_seeds: usize,
    pub skeleton_trials: usize,
}

impl Default for ToyEraserConfig {
    fn default() -> Self {
        Self {
            threads: num_threads(),
            out_path: Some("out/toy_eraser_report.json".to_string()),
            rand_seeds: 16,
            skeleton_trials: 50,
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

    fn shuffle<T>(&mut self, slice: &mut [T]) {
        for i in (1..slice.len()).rev() {
            let j = self.next_usize(i + 1);
            slice.swap(i, j);
        }
    }
}

// ---------------------------------------------------------------------------
// Number-theoretic & linear-algebraic primitives
// ---------------------------------------------------------------------------

pub fn is_prime(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    if n == 2 || n == 3 {
        return true;
    }
    if n % 2 == 0 || n % 3 == 0 {
        return false;
    }
    let mut d = 5u64;
    while d * d <= n {
        if n % d == 0 || n % (d + 2) == 0 {
            return false;
        }
        d += 6;
    }
    true
}

pub fn factorize(mut n: u64) -> Vec<u64> {
    let mut out = Vec::new();
    let mut d = 2u64;
    while d * d <= n {
        while n % d == 0 {
            out.push(d);
            n /= d;
        }
        d += if d == 2 { 1 } else { 2 };
    }
    if n > 1 {
        out.push(n);
    }
    out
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

fn bit_len(v: u64) -> usize {
    if v == 0 {
        0
    } else {
        (64 - v.leading_zeros()) as usize
    }
}

/// Exact `𝔽₂` rank of a matrix whose rows are bit-packed in `Vec<u64>`.
pub fn gf2_rank_rows(rows: &mut [Vec<u64>], n_cols: usize) -> usize {
    let n_rows = rows.len();
    if n_rows == 0 || n_cols == 0 {
        return 0;
    }
    let n_words = (n_cols + 63) / 64;
    let mut pivot_row = 0usize;
    for col in 0..n_cols {
        if pivot_row >= n_rows {
            break;
        }
        let w = col / 64;
        let mask = 1u64 << (col % 64);
        let mut found = None;
        for (r, row) in rows.iter().enumerate().skip(pivot_row) {
            if (row[w] & mask) != 0 {
                found = Some(r);
                break;
            }
        }
        let Some(p) = found else {
            continue;
        };
        if p != pivot_row {
            rows.swap(p, pivot_row);
        }
        let (head, tail) = rows.split_at_mut(pivot_row + 1);
        let prow = &head[pivot_row];
        for r in tail.iter_mut() {
            if (r[w] & mask) != 0 {
                for j in w..n_words {
                    r[j] ^= prow[j];
                }
            }
        }
        pivot_row += 1;
    }
    pivot_row
}

/// Exact `𝔽₂` rank of rows packed in `u64` (up to 64 columns).
pub fn gf2_rank_u64(rows: &mut [u64]) -> usize {
    let mut basis = [0u64; 64];
    let mut rank = 0usize;
    for &mut row in rows.iter_mut() {
        let mut x = row;
        while x != 0 {
            let b = x.trailing_zeros() as usize;
            if basis[b] != 0 {
                x ^= basis[b];
            } else {
                basis[b] = x;
                rank += 1;
                break;
            }
        }
    }
    rank
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BasisInsert {
    Independent,
    Redundant,
    Inconsistent,
}

/// Incremental `𝔽₂` linear system `A c = f` over up to 64 features.
#[derive(Clone, Debug)]
struct Gf2IncrementalSystem {
    basis_mask: [u64; 64],
    basis_rhs: [bool; 64],
    rank: usize,
}

impl Gf2IncrementalSystem {
    fn new() -> Self {
        Self {
            basis_mask: [0u64; 64],
            basis_rhs: [false; 64],
            rank: 0,
        }
    }

    fn insert(&mut self, mut mask: u64, mut rhs: bool) -> BasisInsert {
        while mask != 0 {
            let b = mask.trailing_zeros() as usize;
            if self.basis_mask[b] != 0 {
                mask ^= self.basis_mask[b];
                rhs ^= self.basis_rhs[b];
            } else {
                self.basis_mask[b] = mask;
                self.basis_rhs[b] = rhs;
                self.rank += 1;
                return BasisInsert::Independent;
            }
        }
        if rhs {
            BasisInsert::Inconsistent
        } else {
            BasisInsert::Redundant
        }
    }
}

/// In-place unnormalized 1D Fast Walsh–Hadamard Transform (`a.len()` must be a power of 2).
pub fn fwht_i64(a: &mut [i64]) {
    let n = a.len();
    debug_assert!(n.is_power_of_two());
    let mut h = 1usize;
    while h < n {
        let step = h << 1;
        let mut i = 0usize;
        while i < n {
            for j in i..(i + h) {
                let u = a[j];
                let v = a[j + h];
                a[j] = u + v;
                a[j + h] = u - v;
            }
            i += step;
        }
        h = step;
    }
}

/// Exact mutual information `I(X; Y)` in bits from a `rows × cols` joint count table.
pub fn mutual_info_bits(joint: &[u64], rows: usize, cols: usize) -> f64 {
    debug_assert_eq!(joint.len(), rows * cols);
    let mut row_sums = vec![0u64; rows];
    let mut col_sums = vec![0u64; cols];
    let mut total = 0u64;
    for r in 0..rows {
        for c in 0..cols {
            let v = joint[r * cols + c];
            row_sums[r] += v;
            col_sums[c] += v;
            total += v;
        }
    }
    if total == 0 {
        return 0.0;
    }
    let tot = total as f64;
    let mut mi = 0.0f64;
    for r in 0..rows {
        let pr = row_sums[r] as f64;
        if pr == 0.0 {
            continue;
        }
        for c in 0..cols {
            let v = joint[r * cols + c];
            if v == 0 {
                continue;
            }
            let pc = col_sums[c] as f64;
            let pxy = (v as f64) / tot;
            mi += pxy * ((v as f64) * tot / (pr * pc)).log2();
        }
    }
    if mi < 0.0 && mi > -1e-12 {
        0.0
    } else {
        mi
    }
}

fn shannon_entropy_bits(probs: &[f64]) -> f64 {
    let mut h = 0.0f64;
    for &p in probs {
        if p > 0.0 {
            h -= p * p.log2();
        }
    }
    if h < 0.0 && h > -1e-12 { 0.0 } else { h }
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
// Toy Elliptic Curve Engine (`y^2 = x^3 + a*x + c mod p`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CurveKind {
    PrimeGlv,
    Anomalous,
    SmoothCyclic,
}

#[derive(Clone, Debug)]
pub struct ToyCurve {
    pub bitwidth: usize,
    pub p: u64,
    pub a: u64,
    pub c: u64,
    pub n: u64,
    pub kind: CurveKind,
    pub used_c7: bool,
    pub factors_n: Vec<u64>,
    pub generator: (u64, u64),
    pub glv: Option<(u64, u64)>, // (beta in F_p*, lambda in Z_n*)
    /// `points[k] = k * G` for `k in 0..n` (`points[0] = None` is infinity `O`).
    pub points: Vec<Option<(u64, u64)>>,
    /// Lookup from `(x, y)` to discrete log `k in 1..n`.
    pub dlog: HashMap<(u64, u64), usize>,
    /// For each `x in 0..p`, canonical point `(y_low, k)` if `x` is valid on `E_p`.
    pub x_to_pt: Vec<Option<(u64, usize)>>,
}

fn ec_add(p1: Option<(u64, u64)>, p2: Option<(u64, u64)>, a: u64, p: u64) -> Option<(u64, u64)> {
    let Some((x1, y1)) = p1 else {
        return p2;
    };
    let Some((x2, y2)) = p2 else {
        return p1;
    };
    let lam = if x1 == x2 {
        if (y1 + y2) % p == 0 {
            return None;
        }
        let num = (3 * ((x1 * x1) % p) + a) % p;
        let den = (2 * y1) % p;
        (num * mod_inv(den, p)) % p
    } else {
        let num = (y2 + p - y1) % p;
        let den = (x2 + p - x1) % p;
        (num * mod_inv(den, p)) % p
    };
    let x3 = (lam * lam + 2 * p - x1 - x2) % p;
    let y3 = (lam * ((x1 + p - x3) % p) + p - y1) % p;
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

fn enumerate_affine_points(p: u64, a: u64, c: u64) -> Vec<(u64, u64)> {
    let p_usize = p as usize;
    let mut sq_roots: Vec<Vec<u64>> = vec![Vec::new(); p_usize];
    for y in 0..p {
        let yy = ((y * y) % p) as usize;
        sq_roots[yy].push(y);
    }
    let mut pts = Vec::new();
    for x in 0..p {
        let rhs = (((x * x) % p) * x + a * x + c) % p;
        for &y in &sq_roots[rhs as usize] {
            pts.push((x, y));
        }
    }
    pts
}

fn count_curve_order(p: u64, a: u64, c: u64) -> u64 {
    let p_usize = p as usize;
    let mut sq_cnt = vec![0u8; p_usize];
    for y in 0..p {
        sq_cnt[((y * y) % p) as usize] += 1;
    }
    let mut tot = 1u64; // O
    for x in 0..p {
        let rhs = (((x * x) % p) * x + a * x + c) % p;
        tot += sq_cnt[rhs as usize] as u64;
    }
    tot
}

fn point_order(pt: (u64, u64), a: u64, p: u64, group_order: u64, distinct_primes: &[u64]) -> u64 {
    let mut ord = group_order;
    for &q in distinct_primes {
        while ord % q == 0 && ec_smul(ord / q, Some(pt), a, p).is_none() {
            ord /= q;
        }
    }
    ord
}

fn build_verified_curve(
    bitwidth: usize,
    p: u64,
    a: u64,
    c: u64,
    kind: CurveKind,
) -> Option<ToyCurve> {
    if !is_prime(p) {
        return None;
    }
    let disc = (4 * mod_pow(a, 3, p) + 27 * mod_pow(c, 2, p)) % p;
    if disc == 0 {
        return None;
    }
    let aff_pts = enumerate_affine_points(p, a, c);
    let n = (aff_pts.len() + 1) as u64;
    let factors_n = factorize(n);
    let mut distinct_primes = factors_n.clone();
    distinct_primes.dedup();

    // Find deterministic generator of full order n (if cyclic).
    let mut found_gen = None;
    for &pt in &aff_pts {
        if point_order(pt, a, p, n, &distinct_primes) == n {
            found_gen = Some(pt);
            break;
        }
    }
    let generator = found_gen?;

    let mut points = vec![None; n as usize];
    let mut dlog = HashMap::with_capacity(n as usize);
    let mut cur = None;
    for k in 1..(n as usize) {
        cur = ec_add(cur, Some(generator), a, p);
        let pt = cur?;
        points[k] = Some(pt);
        dlog.insert(pt, k);
    }
    // Verify n * G == O
    if ec_add(cur, Some(generator), a, p).is_some() {
        return None;
    }
    if dlog.len() + 1 != (n as usize) {
        return None;
    }

    // Build x_to_pt canonical table.
    let mut x_to_pt: Vec<Option<(u64, usize)>> = vec![None; p as usize];
    for k in 1..(n as usize) {
        let (x, y) = points[k].unwrap();
        match x_to_pt[x as usize] {
            None => x_to_pt[x as usize] = Some((y, k)),
            Some((y_prev, _)) => {
                if y < y_prev {
                    x_to_pt[x as usize] = Some((y, k));
                }
            }
        }
    }

    // Discover & verify GLV endomorphism (beta, lambda) whenever a == 0 && p % 3 == 1 && n % 3 == 1.
    let glv = if a == 0 && p % 3 == 1 && n % 3 == 1 {
        let beta = (2..p).find(|&b| mod_pow(b, 3, p) == 1)?;
        let (gx, gy) = generator;
        let phi_g = ((beta * gx) % p, gy);
        let lam = *dlog.get(&phi_g)? as u64;
        if lam <= 1 || (lam * lam + lam + 1) % n != 0 {
            return None;
        }
        Some((beta, lam))
    } else {
        None
    };

    let curve = ToyCurve {
        bitwidth,
        p,
        a,
        c,
        n,
        kind,
        used_c7: a == 0 && c == 7,
        factors_n,
        generator,
        glv,
        points,
        dlog,
        x_to_pt,
    };
    curve.verify_all().ok()?;
    Some(curve)
}

impl ToyCurve {
    pub fn verify_all(&self) -> Result<(), String> {
        if !is_prime(self.p) {
            return Err(format!("p={} is not prime", self.p));
        }
        match self.kind {
            CurveKind::PrimeGlv => {
                if !is_prime(self.n) || self.n == self.p {
                    return Err("PrimeGlv curve must have prime n != p".to_string());
                }
            }
            CurveKind::Anomalous => {
                if self.n != self.p {
                    return Err("Anomalous curve must have n == p".to_string());
                }
            }
            CurveKind::SmoothCyclic => {
                if is_prime(self.n) {
                    return Err("SmoothCyclic curve must have composite n".to_string());
                }
            }
        }
        let disc = (4 * mod_pow(self.a, 3, self.p) + 27 * mod_pow(self.c, 2, self.p)) % self.p;
        if disc == 0 {
            return Err("singular curve".to_string());
        }
        let exact_n = count_curve_order(self.p, self.a, self.c);
        if exact_n != self.n {
            return Err(format!("order mismatch: {} vs {}", exact_n, self.n));
        }
        if self.points.len() != self.n as usize || self.points[0].is_some() {
            return Err("invalid points table".to_string());
        }
        let mut seen = HashSet::with_capacity(self.n as usize);
        for k in 1..(self.n as usize) {
            let Some((x, y)) = self.points[k] else {
                return Err(format!("premature O at k={k}"));
            };
            if self.dlog.get(&(x, y)) != Some(&k) {
                return Err(format!("dlog mismatch at k={k}"));
            }
            let lhs = (y * y) % self.p;
            let rhs = (((x * x) % self.p) * x + self.a * x + self.c) % self.p;
            if lhs != rhs {
                return Err(format!("point ({x},{y}) not on curve"));
            }
            if !seen.insert((x, y)) {
                return Err(format!("duplicate point at k={k}"));
            }
            let expected_next = ec_add(self.points[k], Some(self.generator), self.a, self.p);
            if k + 1 < self.n as usize {
                if expected_next != self.points[k + 1] {
                    return Err(format!("addition mismatch at k={k}"));
                }
            } else if expected_next.is_some() {
                return Err("n * G != O".to_string());
            }
        }
        if let Some((beta, lam)) = self.glv {
            if beta <= 1 || mod_pow(beta, 3, self.p) != 1 {
                return Err("invalid beta".to_string());
            }
            if lam <= 1 || (lam * lam + lam + 1) % self.n != 0 {
                return Err("invalid lambda".to_string());
            }
            for k in 1..(self.n as usize) {
                let (x, y) = self.points[k].unwrap();
                let lk = ((k as u64 * lam) % self.n) as usize;
                let expected = ((beta * x) % self.p, y);
                if self.points[lk] != Some(expected) {
                    return Err(format!("GLV failed at k={k}"));
                }
            }
        }
        Ok(())
    }

    pub fn x_of(&self, k: usize) -> u64 {
        match self.points[k % (self.n as usize)] {
            Some((x, _)) => x,
            None => 0,
        }
    }

    pub fn xy_of(&self, k: usize) -> (u64, u64) {
        self.points[k % (self.n as usize)].unwrap_or((0, 0))
    }

    pub fn compressed_of(&self, k: usize) -> u64 {
        let (x, y) = self.xy_of(k);
        (x << 1) | (y & 1)
    }

    pub fn eq_label(&self) -> String {
        if self.a == 0 {
            format!("y^2 = x^3 + {} (mod {})", self.c, self.p)
        } else {
            format!("y^2 = x^3 + {}x + {} (mod {})", self.a, self.c, self.p)
        }
    }
}

fn glv_doubling_orbit_size(n: u64, lam: u64) -> usize {
    let mut seen = vec![false; n as usize];
    let mut cur = 1u64;
    let mut cnt = 0usize;
    let lams = [1u64, lam, (lam * lam) % n];
    loop {
        let mut added = false;
        for &l in &lams {
            let v1 = (cur * l) % n;
            let v2 = (n - v1) % n;
            for v in [v1, v2] {
                if !seen[v as usize] {
                    seen[v as usize] = true;
                    cnt += 1;
                    added = true;
                }
            }
        }
        if !added {
            break;
        }
        cur = (cur * 2) % n;
    }
    cnt
}

pub fn discover_prime_glv_curve(b: usize) -> ToyCurve {
    let lo = (1u64 << (b - 1)) + 1;
    let hi = 1u64 << b;

    // Tier 1: exact y^2 = x^3 + 7 (mod p), p ≡ 1 (mod 3), prime n != p, n < 2^b.
    let mut best: Option<((usize, u64, u64), ToyCurve)> = None;
    for p in lo..hi {
        if p % 3 != 1 || !is_prime(p) {
            continue;
        }
        let n = count_curve_order(p, 0, 7);
        if n == p || n >= hi || !is_prime(n) {
            continue;
        }
        if let Some(curve) = build_verified_curve(b, p, 0, 7, CurveKind::PrimeGlv) {
            if let Some((_, lam)) = curve.glv {
                let orb = glv_doubling_orbit_size(n, lam);
                let full_orb = usize::from(orb + 1 == n as usize);
                // Prefer high bit-fill min(p, n), full GLV-doubling orbit, and larger n.
                let key = (full_orb, p.min(n), n);
                if best.as_ref().is_none_or(|(bk, _)| key > *bk) {
                    best = Some((key, curve));
                }
            }
        }
    }
    if let Some((_, c)) = best {
        return c;
    }

    // Tier 2 (only needed at b=5, where p=19=>n=12 and p=31=>n=21 for c=7):
    // j=0 GLV curve y^2 = x^3 + c (mod p), p ≡ 1 (mod 3), prime n != p, n < 2^b.
    let mut fallback: Option<((u64, u64), ToyCurve)> = None;
    for p in lo..hi {
        if p % 3 != 1 || !is_prime(p) {
            continue;
        }
        for c in 1..p {
            let n = count_curve_order(p, 0, c);
            if n == p || n >= hi || !is_prime(n) {
                continue;
            }
            if let Some(curve) = build_verified_curve(b, p, 0, c, CurveKind::PrimeGlv) {
                if curve.glv.is_some() {
                    let key = (p.min(n), p - c);
                    if fallback.as_ref().is_none_or(|(bk, _)| key > *bk) {
                        fallback = Some((key, curve));
                    }
                    break;
                }
            }
        }
    }
    fallback
        .map(|(_, c)| c)
        .unwrap_or_else(|| panic!("no prime GLV curve found for b={b}"))
}

pub fn discover_anomalous_curve(b: usize) -> ToyCurve {
    let lo = (1u64 << (b - 1)) + 1;
    let hi = 1u64 << b;

    // Tier 1: exact y^2 = x^3 + 7 (mod p), p ≡ 1 (mod 3), n == p (largest p).
    for p in (lo..hi).rev() {
        if p % 3 == 1 && is_prime(p) && count_curve_order(p, 0, 7) == p {
            if let Some(curve) = build_verified_curve(b, p, 0, 7, CurveKind::Anomalous) {
                return curve;
            }
        }
    }
    // Tier 2: y^2 = x^3 + c (mod p), p ≡ 1 (mod 3), n == p (largest p, smallest c).
    for p in (lo..hi).rev() {
        if p % 3 != 1 || !is_prime(p) {
            continue;
        }
        for c in 1..p {
            if count_curve_order(p, 0, c) == p {
                if let Some(curve) = build_verified_curve(b, p, 0, c, CurveKind::Anomalous) {
                    return curve;
                }
            }
        }
    }
    // Tier 3: general y^2 = x^3 + a*x + c (mod p), n == p (largest p).
    for p in (lo..hi).rev() {
        if !is_prime(p) {
            continue;
        }
        for a in 1..p.min(16) {
            for c in 1..p {
                let disc = (4 * mod_pow(a, 3, p) + 27 * mod_pow(c, 2, p)) % p;
                if disc == 0 {
                    continue;
                }
                if count_curve_order(p, a, c) == p {
                    if let Some(curve) = build_verified_curve(b, p, a, c, CurveKind::Anomalous) {
                        return curve;
                    }
                }
            }
        }
    }
    panic!("no anomalous curve found for b={b}");
}

pub fn discover_smooth_curve(b: usize) -> ToyCurve {
    let lo = (1u64 << (b - 1)) + 1;
    let hi = 1u64 << b;
    let mut best: Option<((u64, isize, i64), ToyCurve)> = None;
    for p in lo..hi {
        if !is_prime(p) {
            continue;
        }
        let n = count_curve_order(p, 0, 7);
        if n >= hi || is_prime(n) {
            continue;
        }
        let facs = factorize(n);
        let max_f = *facs.iter().max().unwrap();
        let key = (max_f, -(facs.len() as isize), -(n as i64));
        if best.as_ref().is_some_and(|(bk, _)| key >= *bk) {
            continue;
        }
        if let Some(curve) = build_verified_curve(b, p, 0, 7, CurveKind::SmoothCyclic) {
            best = Some((key, curve));
        }
    }
    best.map(|(_, c)| c)
        .unwrap_or_else(|| panic!("no smooth cyclic curve found for b={b}"))
}

// ---------------------------------------------------------------------------
// Eraser Test 1 — Sketch 01 (The Two-Clock Law)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct TwoClockMetrics {
    pub label: String,
    pub domain_size: usize,
    pub in_bits: usize,
    pub out_bits: usize,
    pub delta_clock_raw: f64,
    pub delta_clock_cov: f64,
    pub cut_rank_lsb: usize,
    pub cut_rank_bit_mean: f64,
    pub cut_rank_allbits: usize,
    pub cut_max_rows: usize,
    pub mn_width_full: usize,
    pub mn_width_high: usize,
    pub mn_width_lsb: usize,
}

#[derive(Clone, Debug)]
pub struct TwoClockRandSummary {
    pub delta_raw_mean: f64,
    pub delta_raw_std: f64,
    pub delta_cov_mean: f64,
    pub delta_cov_std: f64,
    pub cut_rank_lsb_mean: f64,
    pub cut_rank_lsb_std: f64,
    pub cut_rank_allbits_mean: f64,
    pub mn_full_mean: f64,
    pub mn_high_mean: f64,
    pub mn_lsb_mean: f64,
}

#[derive(Clone, Debug)]
pub struct TwoClockBitwidthRow {
    pub bitwidth: usize,
    pub prime_fwd: TwoClockMetrics,
    pub prime_inv: TwoClockMetrics,
    pub anomalous_fwd: TwoClockMetrics,
    pub anomalous_inv: TwoClockMetrics,
    pub smooth_fwd: TwoClockMetrics,
    pub affine_full: TwoClockMetrics,
    pub affine_shift: TwoClockMetrics,
    pub rand_perm: TwoClockRandSummary,
}

/// Evaluate exact Two-Clock metrics on a partial function `samples: &[(u64, u64)]`
/// mapping `in_bits`-bit inputs to `out_bits`-bit outputs.
fn compute_two_clock_metrics(
    label: &str,
    samples: &[(u64, u64)],
    in_bits: usize,
    out_bits: usize,
    threads: usize,
) -> TwoClockMetrics {
    let n_in = 1usize << in_bits;
    let n_out = 1usize << out_bits;
    let m = samples.len();
    assert!(m > 0);

    // 1. Exact expectation of input characters: E[(-1)^{<alpha, x>}] via 1D FWHT.
    let mut in_indicator = vec![0i64; n_in];
    let mut out_indicator = vec![0i64; n_out];
    for &(x, y) in samples {
        in_indicator[x as usize] += 1;
        out_indicator[y as usize] += 1;
    }
    let mut in_wht = in_indicator;
    fwht_i64(&mut in_wht);
    let mut out_wht = out_indicator;
    fwht_i64(&mut out_wht);

    // 2. Parallel exact cross-clock FWHT over all beta in 1..n_out.
    let n_beta = n_out - 1;
    let n_threads = threads.max(1).min(n_beta.max(1));
    let chunk = (n_beta + n_threads - 1) / n_threads;
    let mut partials = vec![(0.0f64, 0.0f64); n_threads];

    let mf = m as f64;
    let inv_m = 1.0 / mf;
    let inv_m2 = inv_m * inv_m;

    std::thread::scope(|sc| {
        for (tid, slot) in partials.iter_mut().enumerate() {
            let b_start = 1 + tid * chunk;
            let b_end = (b_start + chunk).min(n_out);
            let in_wht_ref = &in_wht;
            let out_wht_ref = &out_wht;
            sc.spawn(move || {
                let mut max_raw = 0.0f64;
                let mut max_cov = 0.0f64;
                let mut buf = vec![0i64; n_in];
                for beta in b_start..b_end {
                    buf.fill(0);
                    for &(x, y) in samples {
                        let sign = if ((beta as u64) & y).count_ones() & 1 == 0 {
                            1i64
                        } else {
                            -1i64
                        };
                        buf[x as usize] += sign;
                    }
                    fwht_i64(&mut buf);
                    let e_b = out_wht_ref[beta] as f64;
                    for alpha in 1..n_in {
                        let raw_val = (buf[alpha].abs() as f64) * inv_m;
                        if raw_val > max_raw {
                            max_raw = raw_val;
                        }
                        let cov_val =
                            ((buf[alpha] as f64) * inv_m - (in_wht_ref[alpha] as f64) * e_b * inv_m2)
                                .abs();
                        if cov_val > max_cov {
                            max_cov = cov_val;
                        }
                    }
                }
                *slot = (max_raw, max_cov);
            });
        }
    });

    let mut delta_clock_raw = 0.0f64;
    let mut delta_clock_cov = 0.0f64;
    for (r, c) in partials {
        if r > delta_clock_raw {
            delta_clock_raw = r;
        }
        if c > delta_clock_cov {
            delta_clock_cov = c;
        }
    }

    // 3. Bit-Boundary Cut Rank and Myhill-Nerode Carry-Automaton Width at middle split j = in_bits / 2.
    let j = in_bits / 2;
    let rows_low = 1usize << j;
    let cols_high = 1usize << (in_bits - j);

    // Dense table `table[x] = Some(y)` for x in 0..n_in.
    let mut table = vec![None::<u64>; n_in];
    for &(x, y) in samples {
        table[x as usize] = Some(y);
    }

    // Per-output-bit cut ranks.
    let mut bit_ranks = Vec::with_capacity(out_bits);
    let words_per_bit = (cols_high + 63) / 64;
    for r in 0..out_bits {
        let mut mat = vec![vec![0u64; words_per_bit]; rows_low];
        for k_low in 0..rows_low {
            for k_high in 0..cols_high {
                let x = k_low | (k_high << j);
                if let Some(y) = table[x] {
                    if ((y >> r) & 1) != 0 {
                        mat[k_low][k_high / 64] |= 1u64 << (k_high % 64);
                    }
                }
            }
        }
        bit_ranks.push(gf2_rank_rows(&mut mat, cols_high));
    }
    let cut_rank_lsb = bit_ranks[0];
    let cut_rank_bit_mean =
        bit_ranks.iter().map(|&v| v as f64).sum::<f64>() / (out_bits as f64);

    // Stacked all-bits cut rank: `rows_low × (out_bits * cols_high)`.
    let total_all_cols = out_bits * cols_high;
    let words_all = (total_all_cols + 63) / 64;
    let mut mat_all = vec![vec![0u64; words_all]; rows_low];
    for k_low in 0..rows_low {
        for k_high in 0..cols_high {
            let x = k_low | (k_high << j);
            if let Some(y) = table[x] {
                for r in 0..out_bits {
                    if ((y >> r) & 1) != 0 {
                        let c = r * cols_high + k_high;
                        mat_all[k_low][c / 64] |= 1u64 << (c % 64);
                    }
                }
            }
        }
    }
    let cut_rank_allbits = gf2_rank_rows(&mut mat_all, total_all_cols);

    // Myhill-Nerode residual function counts across all `2^j` prefixes `k_low`.
    let out_high_shift = out_bits / 2;
    let mut set_full: HashSet<Vec<u64>> = HashSet::with_capacity(rows_low);
    let mut set_high: HashSet<Vec<u64>> = HashSet::with_capacity(rows_low);
    let mut set_lsb: HashSet<Vec<u8>> = HashSet::with_capacity(rows_low);
    for k_low in 0..rows_low {
        let mut rf_full = Vec::with_capacity(cols_high);
        let mut rf_high = Vec::with_capacity(cols_high);
        let mut rf_lsb = Vec::with_capacity(cols_high);
        for k_high in 0..cols_high {
            let x = k_low | (k_high << j);
            match table[x] {
                Some(y) => {
                    rf_full.push(y);
                    rf_high.push(y >> out_high_shift);
                    rf_lsb.push((y & 1) as u8);
                }
                None => {
                    rf_full.push(u64::MAX);
                    rf_high.push(u64::MAX);
                    rf_lsb.push(2u8);
                }
            }
        }
        set_full.insert(rf_full);
        set_high.insert(rf_high);
        set_lsb.insert(rf_lsb);
    }

    TwoClockMetrics {
        label: label.to_string(),
        domain_size: m,
        in_bits,
        out_bits,
        delta_clock_raw,
        delta_clock_cov,
        cut_rank_lsb,
        cut_rank_bit_mean,
        cut_rank_allbits,
        cut_max_rows: rows_low,
        mn_width_full: set_full.len(),
        mn_width_high: set_high.len(),
        mn_width_lsb: set_lsb.len(),
    }
}

fn run_two_clock_bitwidth(
    prime: &ToyCurve,
    anom: &ToyCurve,
    smooth: &ToyCurve,
    rand_seeds: usize,
    threads: usize,
) -> TwoClockBitwidthRow {
    let b = prime.bitwidth;
    let prime_fwd_samples: Vec<(u64, u64)> = (1..prime.n as usize)
        .map(|k| (k as u64, prime.x_of(k)))
        .collect();
    let prime_inv_samples: Vec<(u64, u64)> = (1..prime.n as usize)
        .map(|k| (prime.compressed_of(k), k as u64))
        .collect();
    let anom_fwd_samples: Vec<(u64, u64)> = (1..anom.n as usize)
        .map(|k| (k as u64, anom.x_of(k)))
        .collect();
    let anom_inv_samples: Vec<(u64, u64)> = (1..anom.n as usize)
        .map(|k| (anom.compressed_of(k), k as u64))
        .collect();
    let smooth_fwd_samples: Vec<(u64, u64)> = (1..smooth.n as usize)
        .map(|k| (k as u64, smooth.x_of(k)))
        .collect();

    // Control C (full-bitwidth odd a): k -> (a*k + c) mod p on k in 1..p-1.
    let p = prime.p;
    let mut rng_aff = SplitMix64::new(0xA11F_0000 ^ (b as u64));
    let mut a_full = ((p * 618) / 1000) | 1;
    if a_full <= 1 || a_full >= p - 1 {
        a_full = (p / 2) | 1;
    }
    let c_aff = 1 + (rng_aff.next_u64() % (p - 1));
    let affine_full_samples: Vec<(u64, u64)> = (1..p)
        .map(|k| (k, (a_full * k + c_aff) % p))
        .collect();
    let affine_shift_samples: Vec<(u64, u64)> = (1..p)
        .map(|k| (k, (k + c_aff) % p))
        .collect();

    let prime_fwd = compute_two_clock_metrics("prime_fwd", &prime_fwd_samples, b, b, threads);
    let prime_inv = compute_two_clock_metrics("prime_inv", &prime_inv_samples, b + 1, b, threads);
    let anomalous_fwd = compute_two_clock_metrics("anom_fwd", &anom_fwd_samples, b, b, threads);
    let anomalous_inv =
        compute_two_clock_metrics("anom_inv", &anom_inv_samples, b + 1, b, threads);
    let smooth_fwd = compute_two_clock_metrics("smooth_fwd", &smooth_fwd_samples, b, b, threads);
    let affine_full =
        compute_two_clock_metrics("affine_full", &affine_full_samples, b, b, threads);
    let affine_shift =
        compute_two_clock_metrics("affine_shift", &affine_shift_samples, b, b, threads);

    // Control D: Random Permutation of {1..n-1}, averaged over `rand_seeds` seeds.
    let n_dom = (prime.n - 1) as usize;
    let mut seed_results: Vec<Option<TwoClockMetrics>> = vec![None; rand_seeds];
    let inner_threads = if rand_seeds >= threads {
        1
    } else {
        (threads / rand_seeds).max(1)
    };
    std::thread::scope(|sc| {
        for (s_idx, slot) in seed_results.iter_mut().enumerate() {
            sc.spawn(move || {
                let mut rng = SplitMix64::new(0xD00D_1234_0000 ^ ((b as u64) << 16) ^ (s_idx as u64));
                let mut perm: Vec<u64> = (1..prime.n).collect();
                rng.shuffle(&mut perm);
                let samples: Vec<(u64, u64)> = (0..n_dom)
                    .map(|i| ((i + 1) as u64, perm[i]))
                    .collect();
                *slot = Some(compute_two_clock_metrics(
                    "rand_perm",
                    &samples,
                    b,
                    b,
                    inner_threads,
                ));
            });
        }
    });
    let rlist: Vec<TwoClockMetrics> = seed_results.into_iter().map(|o| o.unwrap()).collect();
    let (delta_raw_mean, delta_raw_std) =
        mean_std(&rlist.iter().map(|r| r.delta_clock_raw).collect::<Vec<_>>());
    let (delta_cov_mean, delta_cov_std) =
        mean_std(&rlist.iter().map(|r| r.delta_clock_cov).collect::<Vec<_>>());
    let (cut_rank_lsb_mean, cut_rank_lsb_std) = mean_std(
        &rlist
            .iter()
            .map(|r| r.cut_rank_lsb as f64)
            .collect::<Vec<_>>(),
    );
    let cut_rank_allbits_mean =
        rlist.iter().map(|r| r.cut_rank_allbits as f64).sum::<f64>() / (rlist.len() as f64);
    let mn_full_mean =
        rlist.iter().map(|r| r.mn_width_full as f64).sum::<f64>() / (rlist.len() as f64);
    let mn_high_mean =
        rlist.iter().map(|r| r.mn_width_high as f64).sum::<f64>() / (rlist.len() as f64);
    let mn_lsb_mean =
        rlist.iter().map(|r| r.mn_width_lsb as f64).sum::<f64>() / (rlist.len() as f64);

    TwoClockBitwidthRow {
        bitwidth: b,
        prime_fwd,
        prime_inv,
        anomalous_fwd,
        anomalous_inv,
        smooth_fwd,
        affine_full,
        affine_shift,
        rand_perm: TwoClockRandSummary {
            delta_raw_mean,
            delta_raw_std,
            delta_cov_mean,
            delta_cov_std,
            cut_rank_lsb_mean,
            cut_rank_lsb_std,
            cut_rank_allbits_mean,
            mn_full_mean,
            mn_high_mean,
            mn_lsb_mean,
        },
    }
}

// ---------------------------------------------------------------------------
// Eraser Test 2 — Sketch 02 (The Equivariant Cut Law)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct EquivObsStats {
    pub bit1_max: f64,
    pub bit1_mean: f64,
    pub bit1_best_label: String,
    pub bit2_max: f64,
    pub bit2_mean: f64,
    pub dlog_lsb_mi: f64,
    pub subgroup_q2_mi: Option<f64>,
    pub subgroup_q3_ind_mi: Option<f64>,
    pub subgroup_q3_full_mi: Option<f64>,
}

#[derive(Clone, Debug)]
pub struct GlvTripleReport {
    pub bitwidth: usize,
    pub p: u64,
    pub n: u64,
    pub beta: u64,
    pub lam: u64,
    pub num_glv_points: usize,
    pub num_triples: usize,
    pub lsb_pair_mi: f64,
    pub lsb_cond_mi: f64, // I(B2; B0, B1)
    pub lsb_total_corr: f64,
    pub lsb_parity_bias: f64,
    pub glv_xbit_max_mi: f64,
    pub rank_3b_glv: usize,
    pub rank_3b_max_possible: usize,
    pub rank_3b_indep_mean: f64,
    // Depth-2 / Low-degree elimination survival
    pub single_min_anf_deg: usize,
    pub glv_xor_min_anf_deg: usize,
    pub single_best_affine_bias: f64,
    pub glv_7parities_max_affine_bias: f64,
    pub single_best_b2_acc: f64,
    pub glv_3out_joint_b2_acc: f64,
    pub restr1_non_affine_single: f64,
    pub restr1_non_affine_glv_any: f64,
    pub restr1_non_affine_glv_all: f64,
    pub restr2_non_affine_single: f64,
    pub restr2_non_affine_glv_any: f64,
    pub restr2_non_affine_glv_all: f64,
    pub restr1_non_deg2_single: f64,
    pub restr1_non_deg2_glv_any: f64,
    pub oracle_fp_helps_phi_affine_bias: f64,
    pub oracle_fp_deg2_exact: bool,
}

#[derive(Clone, Debug)]
pub struct EquivBitwidthRow {
    pub bitwidth: usize,
    pub prime: EquivObsStats,
    pub smooth: EquivObsStats,
    pub rand_bit1_max_mean: f64,
    pub rand_bit1_max_std: f64,
    pub rand_bit1_mean_mean: f64,
    pub rand_bit2_max_mean: f64,
    pub rand_bit2_max_std: f64,
    pub rand_bit2_mean_mean: f64,
    pub rand_sym_bit1_max_mean: f64,
    pub rand_sym_bit1_max_std: f64,
    pub rand_sym_bit2_max_mean: f64,
    pub rand_sym_bit2_max_std: f64,
    pub glv: GlvTripleReport,
}

/// Exact group-addition mutual information `I(h(P+Q); h(P), h(Q))` over all `n^2` pairs.
pub fn exact_group_addition_mi(h: &[u8], k_vals: usize) -> f64 {
    let n = h.len();
    let rows = k_vals * k_vals;
    let mut joint = vec![0u64; rows * k_vals];
    for a in 0..n {
        let ha = h[a] as usize;
        let base_row = ha * k_vals;
        for b in 0..n {
            let hb = h[b] as usize;
            let s = a + b;
            let idx = if s >= n { s - n } else { s };
            let hs = h[idx] as usize;
            joint[(base_row + hb) * k_vals + hs] += 1;
        }
    }
    mutual_info_bits(&joint, rows, k_vals)
}

fn eval_equiv_observables(
    coords: &[(u64, u64)],
    b: usize,
    is_smooth: bool,
    threads: usize,
) -> EquivObsStats {
    let n = coords.len();
    let total_bits = 2 * b;

    // Extract all 2b coordinate bit tables.
    let mut bit_tables: Vec<Vec<u8>> = Vec::with_capacity(total_bits);
    let mut bit_labels: Vec<String> = Vec::with_capacity(total_bits);
    for i in 0..b {
        bit_tables.push(coords.iter().map(|&(x, _)| ((x >> i) & 1) as u8).collect());
        bit_labels.push(format!("x[{i}]"));
    }
    for i in 0..b {
        bit_tables.push(coords.iter().map(|&(_, y)| ((y >> i) & 1) as u8).collect());
        bit_labels.push(format!("y[{i}]"));
    }

    // Build all observables (1-bit + 2-bit pairs) and evaluate in parallel.
    let mut pairs: Vec<(usize, usize)> = Vec::new();
    for i in 0..total_bits {
        for j in (i + 1)..total_bits {
            pairs.push((i, j));
        }
    }

    let mut mi1 = vec![0.0f64; total_bits];
    let mut mi2 = vec![0.0f64; pairs.len()];

    let n_threads = threads.max(1);
    std::thread::scope(|sc| {
        // 1-bit observables
        let chunk1 = (total_bits + n_threads - 1) / n_threads;
        for (tid, slice) in mi1.chunks_mut(chunk1.max(1)).enumerate() {
            let start = tid * chunk1.max(1);
            let bt = &bit_tables;
            sc.spawn(move || {
                for (off, slot) in slice.iter_mut().enumerate() {
                    *slot = exact_group_addition_mi(&bt[start + off], 2);
                }
            });
        }
        // 2-bit observables
        let chunk2 = (pairs.len() + n_threads - 1) / n_threads;
        for (tid, slice) in mi2.chunks_mut(chunk2.max(1)).enumerate() {
            let start = tid * chunk2.max(1);
            let bt = &bit_tables;
            let pr = &pairs;
            sc.spawn(move || {
                let mut h2 = vec![0u8; n];
                for (off, slot) in slice.iter_mut().enumerate() {
                    let (i, j) = pr[start + off];
                    for k in 0..n {
                        h2[k] = (bt[i][k] << 1) | bt[j][k];
                    }
                    *slot = exact_group_addition_mi(&h2, 4);
                }
            });
        }
    });

    let mut bit1_max = -1.0f64;
    let mut bit1_best_idx = 0usize;
    for (idx, &v) in mi1.iter().enumerate() {
        if v > bit1_max {
            bit1_max = v;
            bit1_best_idx = idx;
        }
    }
    let bit1_mean = mi1.iter().sum::<f64>() / (mi1.len() as f64);
    let bit2_max = mi2.iter().copied().fold(0.0f64, f64::max);
    let bit2_mean = mi2.iter().sum::<f64>() / (mi2.len() as f64);

    // Check LSB(D(P)) on every curve, plus subgroup indicators on smooth curves.
    let h_dlog_lsb: Vec<u8> = (0..n).map(|k| (k & 1) as u8).collect();
    let dlog_lsb_mi = exact_group_addition_mi(&h_dlog_lsb, 2);

    let (subgroup_q2_mi, subgroup_q3_ind_mi, subgroup_q3_full_mi) = if is_smooth {
        let q2 = if n % 2 == 0 {
            let h: Vec<u8> = (0..n).map(|k| u8::from(k % 2 == 0)).collect();
            Some(exact_group_addition_mi(&h, 2))
        } else {
            None
        };
        let (q3_ind, q3_full) = if n % 3 == 0 {
            let h_ind: Vec<u8> = (0..n).map(|k| u8::from(k % 3 == 0)).collect();
            let h_full: Vec<u8> = (0..n).map(|k| (k % 3) as u8).collect();
            (
                Some(exact_group_addition_mi(&h_ind, 2)),
                Some(exact_group_addition_mi(&h_full, 3)),
            )
        } else {
            (None, None)
        };
        (q2, q3_ind, q3_full)
    } else {
        (None, None, None)
    };

    EquivObsStats {
        bit1_max,
        bit1_mean,
        bit1_best_label: bit_labels[bit1_best_idx].clone(),
        bit2_max,
        bit2_mean,
        dlog_lsb_mi,
        subgroup_q2_mi,
        subgroup_q3_ind_mi,
        subgroup_q3_full_mi,
    }
}

/// Build monomial feature bitmask for degree <= 1 (`m + 1` bits) or degree <= 2 (`1 + m + C(m,2)` bits).
fn monomial_mask_deg1(u: u64, m: usize) -> u64 {
    let mut mask = 1u64; // constant 1
    for i in 0..m {
        if ((u >> i) & 1) != 0 {
            mask |= 1u64 << (1 + i);
        }
    }
    mask
}

fn monomial_mask_deg2(u: u64, m: usize) -> u64 {
    let mut mask = 1u64;
    let mut pos = 1usize;
    for i in 0..m {
        if ((u >> i) & 1) != 0 {
            mask |= 1u64 << pos;
        }
        pos += 1;
    }
    for i in 0..m {
        let bi = (u >> i) & 1;
        for j in (i + 1)..m {
            let bj = (u >> j) & 1;
            if (bi & bj) != 0 {
                mask |= 1u64 << pos;
            }
            pos += 1;
        }
    }
    debug_assert!(pos <= 64);
    mask
}

/// Check if target `f` over inputs `us` is exactly representable by a degree-`d` `𝔽₂` polynomial
/// (supports arbitrary degree `d` via bit-packed `Vec<u64>` Gaussian elimination).
fn has_exact_anf_of_degree(us: &[u64], fs: &[bool], m: usize, max_deg: usize) -> bool {
    // Enumerate all subsets of `0..m` with popcount <= max_deg.
    let mut monoms: Vec<u64> = Vec::new();
    for mask in 0u64..(1u64 << m) {
        if (mask.count_ones() as usize) <= max_deg {
            monoms.push(mask);
        }
    }
    let n_feat = monoms.len();
    let n_cols_aug = n_feat + 1;
    let n_words_feat = (n_feat + 63) / 64;
    let n_words_aug = (n_cols_aug + 63) / 64;

    let mut rows_a = vec![vec![0u64; n_words_feat]; us.len()];
    let mut rows_aug = vec![vec![0u64; n_words_aug]; us.len()];
    for (r, (&u, &f)) in us.iter().zip(fs.iter()).enumerate() {
        for (c, &mon) in monoms.iter().enumerate() {
            if (u & mon) == mon {
                rows_a[r][c / 64] |= 1u64 << (c % 64);
                rows_aug[r][c / 64] |= 1u64 << (c % 64);
            }
        }
        if f {
            rows_aug[r][n_feat / 64] |= 1u64 << (n_feat % 64);
        }
    }
    let ra = gf2_rank_rows(&mut rows_a, n_feat);
    let raug = gf2_rank_rows(&mut rows_aug, n_cols_aug);
    ra == raug
}

fn is_consistent_deg1(us: &[u64], fs: &[bool], m: usize) -> bool {
    let mut sys = Gf2IncrementalSystem::new();
    for (&u, &f) in us.iter().zip(fs.iter()) {
        if sys.insert(monomial_mask_deg1(u, m), f) == BasisInsert::Inconsistent {
            return false;
        }
    }
    true
}

fn is_consistent_deg2(us: &[u64], fs: &[bool], m: usize) -> bool {
    let mut sys = Gf2IncrementalSystem::new();
    for (&u, &f) in us.iter().zip(fs.iter()) {
        if sys.insert(monomial_mask_deg2(u, m), f) == BasisInsert::Inconsistent {
            return false;
        }
    }
    true
}

/// Exact max affine `𝔽₂` bias `max_{w, c} |E[(-1)^{f(u) ^ <w,u> ^ c}]|` via 1D FWHT.
fn max_affine_bias_fwht(us: &[u64], fs: &[bool], m: usize) -> f64 {
    let n = 1usize << m;
    let mut buf = vec![0i64; n];
    for (&u, &f) in us.iter().zip(fs.iter()) {
        buf[u as usize] += if f { -1 } else { 1 };
    }
    fwht_i64(&mut buf);
    let max_abs = buf.iter().map(|&v| v.abs()).max().unwrap_or(0) as f64;
    max_abs / (us.len() as f64)
}

/// Best single `B_2` gate (16 truth tables on 2 input bits) accuracy for a target Boolean function.
fn best_single_b2_gate(us: &[u64], fs: &[bool], m: usize) -> (f64, Vec<bool>) {
    let mut best_cnt = 0usize;
    let mut best_pred = vec![false; us.len()];
    for i in 0..m {
        for j in (i + 1)..m {
            for tt in 0u8..16 {
                let mut cnt = 0usize;
                for (&u, &f) in us.iter().zip(fs.iter()) {
                    let idx = (((u >> i) & 1) << 1) | ((u >> j) & 1);
                    let g = ((tt >> idx) & 1) != 0;
                    if g == f {
                        cnt += 1;
                    }
                }
                if cnt > best_cnt {
                    best_cnt = cnt;
                    for (idx_p, &u) in us.iter().enumerate() {
                        let idx = (((u >> i) & 1) << 1) | ((u >> j) & 1);
                        best_pred[idx_p] = ((tt >> idx) & 1) != 0;
                    }
                }
            }
        }
    }
    ((best_cnt as f64) / (us.len() as f64), best_pred)
}

fn compute_glv_triple_report(curve: &ToyCurve, rand_seeds: usize) -> GlvTripleReport {
    let (beta, lam) = curve.glv.expect("PrimeGlv curve must have verified GLV");
    let p = curve.p;
    let n = curve.n;
    let b = curve.bitwidth;
    let bn = bit_len(n - 1);

    // Enumerate all non-identity points with x != 0 (every such point lies in a size-3 fixed-y orbit).
    let mut glv_ks: Vec<usize> = Vec::new();
    for k in 1..(n as usize) {
        let (x, _) = curve.points[k].unwrap();
        if x != 0 {
            glv_ks.push(k);
        }
    }
    let num_glv_points = glv_ks.len();
    assert_eq!(num_glv_points % 3, 0);
    let num_triples = num_glv_points / 3;

    // 1. Joint distribution of (B0, B1, B2) = (LSB(k), LSB(lam*k), LSB(lam^2*k)).
    let mut cnt8 = [0u64; 8];
    let mut joint_b0_b1 = [0u64; 4];
    let mut joint_b01_b2 = [0u64; 8];
    let mut parity_sum = 0i64;
    let mut us = Vec::with_capacity(num_glv_points);
    let mut f0 = Vec::with_capacity(num_glv_points);
    let mut f1 = Vec::with_capacity(num_glv_points);
    let mut f2 = Vec::with_capacity(num_glv_points);

    for &k in &glv_ks {
        let k1 = ((k as u64 * lam) % n) as usize;
        let k2 = ((k1 as u64 * lam) % n) as usize;
        let b0 = k & 1;
        let b1 = k1 & 1;
        let b2 = k2 & 1;
        cnt8[(b0 << 2) | (b1 << 1) | b2] += 1;
        joint_b0_b1[(b0 << 1) | b1] += 1;
        joint_b01_b2[((b0 << 1) | b1) * 2 + b2] += 1;
        parity_sum += if (b0 ^ b1 ^ b2) == 0 { 1 } else { -1 };

        us.push(curve.compressed_of(k));
        f0.push(b0 != 0);
        f1.push(b1 != 0);
        f2.push(b2 != 0);
    }
    let tot_f = num_glv_points as f64;
    let lsb_pair_mi = mutual_info_bits(&joint_b0_b1, 2, 2);
    let lsb_cond_mi = mutual_info_bits(&joint_b01_b2, 4, 2);
    let p_joint: Vec<f64> = cnt8.iter().map(|&c| (c as f64) / tot_f).collect();
    let mut p0 = [0.0f64; 2];
    let mut p1 = [0.0f64; 2];
    let mut p2 = [0.0f64; 2];
    for idx in 0..8 {
        p0[(idx >> 2) & 1] += p_joint[idx];
        p1[(idx >> 1) & 1] += p_joint[idx];
        p2[idx & 1] += p_joint[idx];
    }
    let lsb_total_corr = (shannon_entropy_bits(&p0)
        + shannon_entropy_bits(&p1)
        + shannon_entropy_bits(&p2)
        - shannon_entropy_bits(&p_joint))
    .max(0.0);
    let lsb_parity_bias = (parity_sum.abs() as f64) / tot_f;

    // GLV x-bit scrambling MI: max_i I(bit_i(beta*x mod p); bit_i(x)) over GLV points.
    let mut glv_xbit_max_mi = 0.0f64;
    for i in 0..b {
        let mut jt = [0u64; 4];
        for &k in &glv_ks {
            let (x, _) = curve.points[k].unwrap();
            let bx = (beta * x) % p;
            let xi = ((x >> i) & 1) as usize;
            let bxi = ((bx >> i) & 1) as usize;
            jt[xi * 2 + bxi] += 1;
        }
        let mi = mutual_info_bits(&jt, 2, 2);
        if mi > glv_xbit_max_mi {
            glv_xbit_max_mi = mi;
        }
    }

    // 2. Exact F_2-rank of concatenated 3*bn-bit GLV scalar matrix vs 3 independent scalars.
    let n_cols = 3 * bn;
    let mut glv_rows: Vec<u64> = glv_ks
        .iter()
        .map(|&k| {
            let k0 = k as u64;
            let k1 = (k0 * lam) % n;
            let k2 = (k1 * lam) % n;
            k0 | (k1 << bn) | (k2 << (2 * bn))
        })
        .collect();
    let rank_3b_glv = gf2_rank_u64(&mut glv_rows);

    let mut indep_ranks = Vec::with_capacity(rand_seeds);
    for s in 0..rand_seeds {
        let mut rng = SplitMix64::new(0x61F0_0000 ^ ((b as u64) << 12) ^ (s as u64));
        let mut rows: Vec<u64> = (0..num_glv_points)
            .map(|_| {
                let k0 = 1 + (rng.next_u64() % (n - 1));
                let k1 = 1 + (rng.next_u64() % (n - 1));
                let k2 = 1 + (rng.next_u64() % (n - 1));
                k0 | (k1 << bn) | (k2 << (2 * bn))
            })
            .collect();
        indep_ranks.push(gf2_rank_u64(&mut rows) as f64);
    }
    let rank_3b_indep_mean = indep_ranks.iter().sum::<f64>() / (indep_ranks.len() as f64);

    // 3. Depth-2 / low-degree elimination survival on m = b + 1 compressed-point bits.
    let m = b + 1;
    let mut single_min_anf_deg = m;
    for d in 0..=m {
        if has_exact_anf_of_degree(&us, &f0, m, d) {
            single_min_anf_deg = d;
            break;
        }
    }
    let f_xor: Vec<bool> = (0..num_glv_points).map(|i| f0[i] ^ f1[i] ^ f2[i]).collect();
    let mut glv_xor_min_anf_deg = m;
    for d in 0..=m {
        if has_exact_anf_of_degree(&us, &f_xor, m, d) {
            glv_xor_min_anf_deg = d;
            break;
        }
    }

    let single_best_affine_bias = max_affine_bias_fwht(&us, &f0, m);
    let mut glv_7parities_max_affine_bias = 0.0f64;
    for c_mask in 1u8..8 {
        let fc: Vec<bool> = (0..num_glv_points)
            .map(|i| {
                ((c_mask & 1 != 0) && f0[i])
                    ^ ((c_mask & 2 != 0) && f1[i])
                    ^ ((c_mask & 4 != 0) && f2[i])
            })
            .collect();
        let bias = max_affine_bias_fwht(&us, &fc, m);
        if bias > glv_7parities_max_affine_bias {
            glv_7parities_max_affine_bias = bias;
        }
    }

    let (single_best_b2_acc, pred0) = best_single_b2_gate(&us, &f0, m);
    let (_, pred1) = best_single_b2_gate(&us, &f1, m);
    let (_, pred2) = best_single_b2_gate(&us, &f2, m);
    let joint_ok = (0..num_glv_points)
        .filter(|&i| pred0[i] == f0[i] && pred1[i] == f1[i] && pred2[i] == f2[i])
        .count();
    let glv_3out_joint_b2_acc = (joint_ok as f64) / tot_f;

    // 1-variable restrictions: non-affine & non-deg2 survival.
    let mut r1_tot = 0usize;
    let mut r1_na_s = 0usize;
    let mut r1_na_any = 0usize;
    let mut r1_na_all = 0usize;
    let mut r1_nd2_s = 0usize;
    let mut r1_nd2_any = 0usize;
    for bit in 0..m {
        for val in 0u64..2 {
            let mut su = Vec::new();
            let mut sf0 = Vec::new();
            let mut sf1 = Vec::new();
            let mut sf2 = Vec::new();
            for i in 0..num_glv_points {
                if ((us[i] >> bit) & 1) == val {
                    su.push(us[i]);
                    sf0.push(f0[i]);
                    sf1.push(f1[i]);
                    sf2.push(f2[i]);
                }
            }
            if su.len() < 4 {
                continue;
            }
            r1_tot += 1;
            let na0 = !is_consistent_deg1(&su, &sf0, m);
            let na1 = !is_consistent_deg1(&su, &sf1, m);
            let na2 = !is_consistent_deg1(&su, &sf2, m);
            if na0 {
                r1_na_s += 1;
            }
            if na0 || na1 || na2 {
                r1_na_any += 1;
            }
            if na0 && na1 && na2 {
                r1_na_all += 1;
            }
            let nd0 = !is_consistent_deg2(&su, &sf0, m);
            let nd1 = !is_consistent_deg2(&su, &sf1, m);
            let nd2 = !is_consistent_deg2(&su, &sf2, m);
            if nd0 {
                r1_nd2_s += 1;
            }
            if nd0 || nd1 || nd2 {
                r1_nd2_any += 1;
            }
        }
    }

    // 2-variable restrictions: non-affine survival.
    let mut r2_tot = 0usize;
    let mut r2_na_s = 0usize;
    let mut r2_na_any = 0usize;
    let mut r2_na_all = 0usize;
    for b1 in 0..m {
        for b2 in (b1 + 1)..m {
            for v1 in 0u64..2 {
                for v2 in 0u64..2 {
                    let mut su = Vec::new();
                    let mut sf0 = Vec::new();
                    let mut sf1 = Vec::new();
                    let mut sf2 = Vec::new();
                    for i in 0..num_glv_points {
                        if ((us[i] >> b1) & 1) == v1 && ((us[i] >> b2) & 1) == v2 {
                            su.push(us[i]);
                            sf0.push(f0[i]);
                            sf1.push(f1[i]);
                            sf2.push(f2[i]);
                        }
                    }
                    if su.len() < 4 {
                        continue;
                    }
                    r2_tot += 1;
                    let na0 = !is_consistent_deg1(&su, &sf0, m);
                    let na1 = !is_consistent_deg1(&su, &sf1, m);
                    let na2 = !is_consistent_deg1(&su, &sf2, m);
                    if na0 {
                        r2_na_s += 1;
                    }
                    if na0 || na1 || na2 {
                        r2_na_any += 1;
                    }
                    if na0 && na1 && na2 {
                        r2_na_all += 1;
                    }
                }
            }
        }
    }

    // Oracle test: give f0(P) as an extra free input bit (m + 1 bits total), try to predict f1(P) = LSB(D(phi(P))).
    let us_plus_f0: Vec<u64> = (0..num_glv_points)
        .map(|i| us[i] | (u64::from(f0[i]) << m))
        .collect();
    let oracle_fp_helps_phi_affine_bias = max_affine_bias_fwht(&us_plus_f0, &f1, m + 1);
    let oracle_fp_deg2_exact = if 1 + (m + 1) + (m + 1) * m / 2 <= 64 {
        is_consistent_deg2(&us_plus_f0, &f1, m + 1)
    } else {
        has_exact_anf_of_degree(&us_plus_f0, &f1, m + 1, 2)
    };

    let ratio = |num: usize, den: usize| {
        if den == 0 {
            0.0
        } else {
            (num as f64) / (den as f64)
        }
    };

    GlvTripleReport {
        bitwidth: b,
        p,
        n,
        beta,
        lam,
        num_glv_points,
        num_triples,
        lsb_pair_mi,
        lsb_cond_mi,
        lsb_total_corr,
        lsb_parity_bias,
        glv_xbit_max_mi,
        rank_3b_glv,
        rank_3b_max_possible: n_cols,
        rank_3b_indep_mean,
        single_min_anf_deg,
        glv_xor_min_anf_deg,
        single_best_affine_bias,
        glv_7parities_max_affine_bias,
        single_best_b2_acc,
        glv_3out_joint_b2_acc,
        restr1_non_affine_single: ratio(r1_na_s, r1_tot),
        restr1_non_affine_glv_any: ratio(r1_na_any, r1_tot),
        restr1_non_affine_glv_all: ratio(r1_na_all, r1_tot),
        restr2_non_affine_single: ratio(r2_na_s, r2_tot),
        restr2_non_affine_glv_any: ratio(r2_na_any, r2_tot),
        restr2_non_affine_glv_all: ratio(r2_na_all, r2_tot),
        restr1_non_deg2_single: ratio(r1_nd2_s, r1_tot),
        restr1_non_deg2_glv_any: ratio(r1_nd2_any, r1_tot),
        oracle_fp_helps_phi_affine_bias,
        oracle_fp_deg2_exact,
    }
}

fn run_equiv_bitwidth(
    prime: &ToyCurve,
    smooth: &ToyCurve,
    rand_seeds: usize,
    threads: usize,
) -> EquivBitwidthRow {
    let b = prime.bitwidth;
    let prime_coords: Vec<(u64, u64)> = (0..prime.n as usize).map(|k| prime.xy_of(k)).collect();
    let smooth_coords: Vec<(u64, u64)> = (0..smooth.n as usize).map(|k| smooth.xy_of(k)).collect();

    let prime_stats = eval_equiv_observables(&prime_coords, b, false, threads);
    let smooth_stats = eval_equiv_observables(&smooth_coords, b, true, threads);

    // Random permutation controls:
    // (1) Unstructured random permutation of the n-1 non-zero coordinates of prime E_p.
    // (2) Negation-symmetric random permutation preserving {+k, -k} <-> {(x, y), (x, p-y)}
    //     so x(-P) = x(P) even-function symmetry is isolated from elliptic addition.
    let mut rand_stats: Vec<Option<EquivObsStats>> = vec![None; rand_seeds];
    let mut rand_sym_stats: Vec<Option<EquivObsStats>> = vec![None; rand_seeds];
    let inner_threads = if rand_seeds * 2 >= threads {
        1
    } else {
        (threads / (rand_seeds * 2)).max(1)
    };
    let n_ord = prime.n as usize;
    let half_n = (n_ord - 1) / 2;
    let sym_pairs: Vec<((u64, u64), (u64, u64))> = (1..=half_n)
        .map(|k| (prime_coords[k], prime_coords[n_ord - k]))
        .collect();

    std::thread::scope(|sc| {
        for (s_idx, slot) in rand_stats.iter_mut().enumerate() {
            let base = &prime_coords;
            sc.spawn(move || {
                let mut perm_coords = base.clone();
                let mut rng = SplitMix64::new(0xE01F_CAFE ^ ((b as u64) << 16) ^ (s_idx as u64));
                rng.shuffle(&mut perm_coords[1..]);
                *slot = Some(eval_equiv_observables(&perm_coords, b, false, inner_threads));
            });
        }
        for (s_idx, slot) in rand_sym_stats.iter_mut().enumerate() {
            let pairs_ref = &sym_pairs;
            sc.spawn(move || {
                let mut shuffled = pairs_ref.clone();
                let mut rng = SplitMix64::new(0x5A1E_7710 ^ ((b as u64) << 16) ^ (s_idx as u64));
                rng.shuffle(&mut shuffled);
                let mut sym_coords = vec![(0u64, 0u64); n_ord];
                for (idx, &(pt_pos, pt_neg)) in shuffled.iter().enumerate() {
                    let k = idx + 1;
                    if rng.next_u64() & 1 == 0 {
                        sym_coords[k] = pt_pos;
                        sym_coords[n_ord - k] = pt_neg;
                    } else {
                        sym_coords[k] = pt_neg;
                        sym_coords[n_ord - k] = pt_pos;
                    }
                }
                *slot = Some(eval_equiv_observables(&sym_coords, b, false, inner_threads));
            });
        }
    });
    let rlist: Vec<EquivObsStats> = rand_stats.into_iter().map(|o| o.unwrap()).collect();
    let (rand_bit1_max_mean, rand_bit1_max_std) =
        mean_std(&rlist.iter().map(|r| r.bit1_max).collect::<Vec<_>>());
    let rand_bit1_mean_mean =
        rlist.iter().map(|r| r.bit1_mean).sum::<f64>() / (rlist.len() as f64);
    let (rand_bit2_max_mean, rand_bit2_max_std) =
        mean_std(&rlist.iter().map(|r| r.bit2_max).collect::<Vec<_>>());
    let rand_bit2_mean_mean =
        rlist.iter().map(|r| r.bit2_mean).sum::<f64>() / (rlist.len() as f64);

    let slist: Vec<EquivObsStats> = rand_sym_stats.into_iter().map(|o| o.unwrap()).collect();
    let (rand_sym_bit1_max_mean, rand_sym_bit1_max_std) =
        mean_std(&slist.iter().map(|r| r.bit1_max).collect::<Vec<_>>());
    let (rand_sym_bit2_max_mean, rand_sym_bit2_max_std) =
        mean_std(&slist.iter().map(|r| r.bit2_max).collect::<Vec<_>>());

    let glv = compute_glv_triple_report(prime, rand_seeds);

    EquivBitwidthRow {
        bitwidth: b,
        prime: prime_stats,
        smooth: smooth_stats,
        rand_bit1_max_mean,
        rand_bit1_max_std,
        rand_bit1_mean_mean,
        rand_bit2_max_mean,
        rand_bit2_max_std,
        rand_bit2_mean_mean,
        rand_sym_bit1_max_mean,
        rand_sym_bit1_max_std,
        rand_sym_bit2_max_mean,
        rand_sym_bit2_max_std,
        glv,
    }
}

// ---------------------------------------------------------------------------
// Eraser Test 3 — Sketch 03 (The Curve-Tensor Compression Law)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct RoutingSummary {
    pub label: String,
    pub dim: usize,
    pub pair_counts: Vec<usize>,
    pub matrix: Vec<Vec<f64>>,
    pub mean_entry: f64,
    pub min_entry: f64,
    pub max_entry: f64,
    pub min_max_ratio: f64,
    pub entropy_bits: f64,
    pub entropy_ratio: f64, // H(R) / log2(dim^2)
    pub per_key_entropy_ratio: f64,
    pub per_key_min_max_mean: f64,
    pub y_sign_to_x_max: Option<f64>,
    pub y_sign_to_y_parity: Option<f64>,
}

#[derive(Clone, Debug)]
pub struct TensorBitwidthRow {
    pub bitwidth: usize,
    pub p: u64,
    pub n: u64,
    pub num_valid_x: usize,
    // Curve tensor flattening ranks
    pub rank_ec_chord_lsb: usize,
    pub rank_ec_chord_half: usize,
    pub rank_ec_3d: usize,
    pub rank_ec_smul_lsb: usize,
    pub rank_ec_xcol_3d: usize,
    // Single-clock addition ranks
    pub rank_add_lsb: usize,
    pub rank_add_half: usize,
    pub rank_add_3d: usize,
    // Single-clock multiplication ranks (on Z_p and on Z_p*)
    pub rank_mul_lsb_zp: usize,
    pub rank_mul_half_zp: usize,
    pub rank_mul_lsb_zstar: usize,
    pub rank_mul_half_zstar: usize,
    pub rank_mul_3d: usize,
    // Routing demand matrices
    pub routing_ec: RoutingSummary,
    pub routing_mul: RoutingSummary,
    pub routing_rotl: RoutingSummary,
}

fn summarize_routing_matrix(
    label: &str,
    pair_counts: Vec<usize>,
    mat: Vec<Vec<f64>>,
    per_key_ent_ratios: &[f64],
    per_key_min_max: &[f64],
    y_sign_to_x_max: Option<f64>,
    y_sign_to_y_parity: Option<f64>,
) -> RoutingSummary {
    let dim = mat.len();
    let mut flat = Vec::with_capacity(dim * dim);
    for row in &mat {
        for &v in row {
            flat.push(v);
        }
    }
    let sum: f64 = flat.iter().sum();
    let mean_entry = sum / (flat.len() as f64);
    let min_entry = flat.iter().copied().fold(f64::INFINITY, f64::min);
    let max_entry = flat.iter().copied().fold(0.0f64, f64::max);
    let min_max_ratio = if max_entry > 0.0 {
        min_entry / max_entry
    } else {
        0.0
    };
    let probs: Vec<f64> = if sum > 0.0 {
        flat.iter().map(|&v| v / sum).collect()
    } else {
        vec![0.0; flat.len()]
    };
    let entropy_bits = shannon_entropy_bits(&probs);
    let max_ent = ((dim * dim) as f64).log2();
    let entropy_ratio = if max_ent > 0.0 {
        entropy_bits / max_ent
    } else {
        0.0
    };
    let per_key_entropy_ratio = if per_key_ent_ratios.is_empty() {
        0.0
    } else {
        per_key_ent_ratios.iter().sum::<f64>() / (per_key_ent_ratios.len() as f64)
    };
    let per_key_min_max_mean = if per_key_min_max.is_empty() {
        0.0
    } else {
        per_key_min_max.iter().sum::<f64>() / (per_key_min_max.len() as f64)
    };
    RoutingSummary {
        label: label.to_string(),
        dim,
        pair_counts,
        matrix: mat,
        mean_entry,
        min_entry,
        max_entry,
        min_max_ratio,
        entropy_bits,
        entropy_ratio,
        per_key_entropy_ratio,
        per_key_min_max_mean,
        y_sign_to_x_max,
        y_sign_to_y_parity,
    }
}

fn per_key_matrix_stats(inf_k: &[Vec<f64>]) -> (f64, f64) {
    let dim = inf_k.len();
    let mut sum = 0.0f64;
    let mut mn = f64::INFINITY;
    let mut mx = 0.0f64;
    for row in inf_k {
        for &v in row {
            sum += v;
            if v < mn {
                mn = v;
            }
            if v > mx {
                mx = v;
            }
        }
    }
    let max_ent = ((dim * dim) as f64).log2();
    let ent_ratio = if sum > 0.0 && max_ent > 0.0 {
        let mut h = 0.0f64;
        for row in inf_k {
            for &v in row {
                if v > 0.0 {
                    let p = v / sum;
                    h -= p * p.log2();
                }
            }
        }
        h / max_ent
    } else {
        0.0
    };
    let mm = if mx > 0.0 { mn / mx } else { 0.0 };
    (ent_ratio, mm)
}

fn run_tensor_bitwidth(curve: &ToyCurve, threads: usize) -> TensorBitwidthRow {
    let b = curve.bitwidth;
    let p = curve.p as usize;
    let n = curve.n as usize;
    let half_p = curve.p / 2;

    // 1. M_chord[P, Q] = bit_0(x(P+Q)) and M_half[P, Q] = 1[x(P+Q) < p/2] (n x n).
    let words_n = (n + 63) / 64;
    let mut m_chord = vec![vec![0u64; words_n]; n];
    let mut m_half = vec![vec![0u64; words_n]; n];
    for a in 0..n {
        for c in 0..n {
            let s = if a + c >= n { a + c - n } else { a + c };
            if s != 0 {
                let x = curve.x_of(s);
                if (x & 1) != 0 {
                    m_chord[a][c / 64] |= 1u64 << (c % 64);
                }
                if x < half_p {
                    m_half[a][c / 64] |= 1u64 << (c % 64);
                }
            }
        }
    }
    let rank_ec_chord_lsb = gf2_rank_rows(&mut m_chord, n);
    let rank_ec_chord_half = gf2_rank_rows(&mut m_half, n);

    // 2. 3D flattening M_3[P, (Q, R)] = 1[P + Q = R] (n x n^2, exact dense GE).
    let cols_n2 = n * n;
    let words_n2 = (cols_n2 + 63) / 64;
    let mut m3_ec = vec![vec![0u64; words_n2]; n];
    for a in 0..n {
        for q in 0..n {
            let r = if a + q >= n { a + q - n } else { a + q };
            let col = q * n + r;
            m3_ec[a][col / 64] |= 1u64 << (col % 64);
        }
    }
    let rank_ec_3d = gf2_rank_rows(&mut m3_ec, cols_n2);

    // 3. M_smul[k, P] = bit_0(x(k*P)) ((n-1) x (n-1)).
    let n1 = n - 1;
    let words_n1 = (n1 + 63) / 64;
    let mut m_smul = vec![vec![0u64; words_n1]; n1];
    for k in 1..n {
        for m_idx in 1..n {
            let prod = ((k as u64 * m_idx as u64) % (n as u64)) as usize;
            let x = curve.x_of(prod);
            if (x & 1) != 0 {
                m_smul[k - 1][(m_idx - 1) / 64] |= 1u64 << ((m_idx - 1) % 64);
            }
        }
    }
    let rank_ec_smul_lsb = gf2_rank_rows(&mut m_smul, n1);

    // 4. 3D affine x-collinearity flattening M_xcol[x1, (x2, x3)] (|X| x |X|^2).
    let mut valid_xs: Vec<(u64, usize)> = Vec::new();
    let mut x_to_idx: Vec<Option<usize>> = vec![None; p];
    for x in 0..p {
        if let Some((_, k)) = curve.x_to_pt[x] {
            let idx = valid_xs.len();
            valid_xs.push((x as u64, k));
            x_to_idx[x] = Some(idx);
        }
    }
    let nx = valid_xs.len();
    let cols_x2 = nx * nx;
    let words_x2 = (cols_x2 + 63) / 64;
    let mut m_xcol = vec![vec![0u64; words_x2]; nx];
    for i2 in 0..nx {
        let k2 = valid_xs[i2].1;
        for i3 in 0..nx {
            let k3 = valid_xs[i3].1;
            // Collinear iff (+/- k2) + (+/- k3) + k1 ≡ 0 (mod n), so k1 = +/-(k2 +/- k3).
            let s_plus = (k2 + k3) % n;
            let s_minus = (k2 + n - k3) % n;
            for s in [s_plus, s_minus] {
                if s != 0 {
                    let x1 = curve.x_of(s) as usize;
                    let i1 = x_to_idx[x1].unwrap();
                    let col = i2 * nx + i3;
                    m_xcol[i1][col / 64] |= 1u64 << (col % 64);
                }
            }
        }
    }
    let rank_ec_xcol_3d = gf2_rank_rows(&mut m_xcol, cols_x2);

    // 5. Single-clock modular addition (Z_p, +).
    let words_p = (p + 63) / 64;
    let mut m_add_lsb = vec![vec![0u64; words_p]; p];
    let mut m_add_half = vec![vec![0u64; words_p]; p];
    for a in 0..p {
        for c in 0..p {
            let s = if a + c >= p { a + c - p } else { a + c };
            if (s & 1) != 0 {
                m_add_lsb[a][c / 64] |= 1u64 << (c % 64);
            }
            if (s as u64) < half_p {
                m_add_half[a][c / 64] |= 1u64 << (c % 64);
            }
        }
    }
    let rank_add_lsb = gf2_rank_rows(&mut m_add_lsb, p);
    let rank_add_half = gf2_rank_rows(&mut m_add_half, p);

    let cols_p2 = p * p;
    let words_p2 = (cols_p2 + 63) / 64;
    let mut m3_add = vec![vec![0u64; words_p2]; p];
    for a in 0..p {
        for q in 0..p {
            let r = if a + q >= p { a + q - p } else { a + q };
            let col = q * p + r;
            m3_add[a][col / 64] |= 1u64 << (col % 64);
        }
    }
    let rank_add_3d = gf2_rank_rows(&mut m3_add, cols_p2);

    // 6. Single-clock modular multiplication (Z_p, *) and (Z_p*, *).
    let mut m_mul_lsb_zp = vec![vec![0u64; words_p]; p];
    let mut m_mul_half_zp = vec![vec![0u64; words_p]; p];
    for a in 0..p {
        for c in 0..p {
            let prod = (a * c) % p;
            if (prod & 1) != 0 {
                m_mul_lsb_zp[a][c / 64] |= 1u64 << (c % 64);
            }
            if (prod as u64) < half_p {
                m_mul_half_zp[a][c / 64] |= 1u64 << (c % 64);
            }
        }
    }
    let rank_mul_lsb_zp = gf2_rank_rows(&mut m_mul_lsb_zp, p);
    let rank_mul_half_zp = gf2_rank_rows(&mut m_mul_half_zp, p);

    let p1 = p - 1;
    let words_p1 = (p1 + 63) / 64;
    let mut m_mul_lsb_zs = vec![vec![0u64; words_p1]; p1];
    let mut m_mul_half_zs = vec![vec![0u64; words_p1]; p1];
    for a in 1..p {
        for c in 1..p {
            let prod = (a * c) % p;
            if (prod & 1) != 0 {
                m_mul_lsb_zs[a - 1][(c - 1) / 64] |= 1u64 << ((c - 1) % 64);
            }
            if (prod as u64) < half_p {
                m_mul_half_zs[a - 1][(c - 1) / 64] |= 1u64 << ((c - 1) % 64);
            }
        }
    }
    let rank_mul_lsb_zstar = gf2_rank_rows(&mut m_mul_lsb_zs, p1);
    let rank_mul_half_zstar = gf2_rank_rows(&mut m_mul_half_zs, p1);

    let mut m3_mul = vec![vec![0u64; words_p2]; p];
    for a in 0..p {
        for q in 0..p {
            let r = (a * q) % p;
            let col = q * p + r;
            m3_mul[a][col / 64] |= 1u64 << (col % 64);
        }
    }
    let rank_mul_3d = gf2_rank_rows(&mut m3_mul, cols_p2);

    // 7. Variable-Base Scalar-Mul Bit-Routing Demand Matrix R_{ij}.
    // 7a. Elliptic curve F(k, P) = x(k*P) across k in 1..n-1.
    let mut ec_pairs: Vec<Vec<(usize, usize)>> = vec![Vec::new(); b];
    for i in 0..b {
        let mask = 1usize << i;
        for x in 0..p {
            let x2 = x ^ mask;
            if x < x2 && x2 < p {
                if let (Some((_, k1)), Some((_, k2))) = (curve.x_to_pt[x], curve.x_to_pt[x2]) {
                    ec_pairs[i].push((k1, k2));
                }
            }
        }
    }

    let n_threads = threads.max(1).min(n1.max(1));
    let chunk_k = (n1 + n_threads - 1) / n_threads;
    let mut ec_partials = vec![(vec![vec![0.0f64; b]; b], Vec::new(), Vec::new()); n_threads];
    std::thread::scope(|sc| {
        for (tid, slot) in ec_partials.iter_mut().enumerate() {
            let k_start = 1 + tid * chunk_k;
            let k_end = (k_start + chunk_k).min(n);
            let pairs_ref = &ec_pairs;
            sc.spawn(move || {
                let mut sum_mat = vec![vec![0.0f64; b]; b];
                let mut pk_ent = Vec::with_capacity(k_end.saturating_sub(k_start));
                let mut pk_mm = Vec::with_capacity(k_end.saturating_sub(k_start));
                let mut cur_mat = vec![vec![0.0f64; b]; b];
                for k in k_start..k_end {
                    for i in 0..b {
                        let ps = &pairs_ref[i];
                        if ps.is_empty() {
                            for j in 0..b {
                                cur_mat[i][j] = 0.0;
                            }
                            continue;
                        }
                        let mut counts = [0u64; 16];
                        for &(k1, k2) in ps {
                            let x1 = curve.x_of(((k as u64 * k1 as u64) % (n as u64)) as usize);
                            let x2 = curve.x_of(((k as u64 * k2 as u64) % (n as u64)) as usize);
                            let diff = x1 ^ x2;
                            for j in 0..b {
                                counts[j] += (diff >> j) & 1;
                            }
                        }
                        let inv_ps = 1.0 / (ps.len() as f64);
                        for j in 0..b {
                            let v = (counts[j] as f64) * inv_ps;
                            cur_mat[i][j] = v;
                            sum_mat[i][j] += v;
                        }
                    }
                    let (er, mm) = per_key_matrix_stats(&cur_mat);
                    pk_ent.push(er);
                    pk_mm.push(mm);
                }
                *slot = (sum_mat, pk_ent, pk_mm);
            });
        }
    });
    let mut ec_mat = vec![vec![0.0f64; b]; b];
    let mut ec_pk_ent = Vec::with_capacity(n1);
    let mut ec_pk_mm = Vec::with_capacity(n1);
    for (sm, pe, pm) in ec_partials {
        for i in 0..b {
            for j in 0..b {
                ec_mat[i][j] += sm[i][j];
            }
        }
        ec_pk_ent.extend(pe);
        ec_pk_mm.extend(pm);
    }
    for i in 0..b {
        for j in 0..b {
            ec_mat[i][j] /= n1 as f64;
        }
    }

    // Explicitly verify y-sign bit influence on x(k*P) and on y_parity(k*P).
    let mut y_sign_x_flips = 0u64;
    let mut y_sign_y_flips = 0u64;
    let mut y_sign_tot = 0u64;
    for k in 1..n {
        for m_idx in 1..n {
            let p_plus = ((k as u64 * m_idx as u64) % (n as u64)) as usize;
            let p_minus = ((k as u64 * (n - m_idx) as u64) % (n as u64)) as usize;
            let (x1, y1) = curve.xy_of(p_plus);
            let (x2, y2) = curve.xy_of(p_minus);
            if x1 != x2 {
                y_sign_x_flips += 1;
            }
            if (y1 & 1) != (y2 & 1) {
                y_sign_y_flips += 1;
            }
            y_sign_tot += 1;
        }
    }
    let y_sign_to_x_max = (y_sign_x_flips as f64) / (y_sign_tot as f64);
    let y_sign_to_y_parity = (y_sign_y_flips as f64) / (y_sign_tot as f64);
    let ec_pair_counts: Vec<usize> = ec_pairs.iter().map(|v| v.len()).collect();
    let routing_ec = summarize_routing_matrix(
        "varbase_ec_x",
        ec_pair_counts,
        ec_mat,
        &ec_pk_ent,
        &ec_pk_mm,
        Some(y_sign_to_x_max),
        Some(y_sign_to_y_parity),
    );

    // 7b. Single-clock modular multiplication F_mul(k, x) = (k * x) mod p on k, x in 1..p-1.
    let mut mul_pairs: Vec<Vec<(usize, usize)>> = vec![Vec::new(); b];
    for i in 0..b {
        let mask = 1usize << i;
        for x in 1..p {
            let x2 = x ^ mask;
            if x < x2 && x2 < p {
                mul_pairs[i].push((x, x2));
            }
        }
    }
    let mut mul_mat = vec![vec![0.0f64; b]; b];
    let mut mul_pk_ent = Vec::with_capacity(p1);
    let mut mul_pk_mm = Vec::with_capacity(p1);
    let mut cur_mul = vec![vec![0.0f64; b]; b];
    for k in 1..p {
        for i in 0..b {
            let ps = &mul_pairs[i];
            if ps.is_empty() {
                for j in 0..b {
                    cur_mul[i][j] = 0.0;
                }
                continue;
            }
            let mut counts = [0u64; 16];
            for &(x1, x2) in ps {
                let y1 = (k * x1) % p;
                let y2 = (k * x2) % p;
                let diff = (y1 ^ y2) as u64;
                for j in 0..b {
                    counts[j] += (diff >> j) & 1;
                }
            }
            let inv_ps = 1.0 / (ps.len() as f64);
            for j in 0..b {
                let v = (counts[j] as f64) * inv_ps;
                cur_mul[i][j] = v;
                mul_mat[i][j] += v;
            }
        }
        let (er, mm) = per_key_matrix_stats(&cur_mul);
        mul_pk_ent.push(er);
        mul_pk_mm.push(mm);
    }
    for i in 0..b {
        for j in 0..b {
            mul_mat[i][j] /= p1 as f64;
        }
    }
    let mul_pair_counts: Vec<usize> = mul_pairs.iter().map(|v| v.len()).collect();
    let routing_mul = summarize_routing_matrix(
        "mod_mul_kx",
        mul_pair_counts,
        mul_mat,
        &mul_pk_ent,
        &mul_pk_mm,
        None,
        None,
    );

    // 7c. Cyclic bit-shift F_rot(k, x) = rotl_b(x, k) on k in 0..b, x in 0..2^b.
    let mut rot_mat = vec![vec![0.0f64; b]; b];
    let mut rot_pk_ent = Vec::with_capacity(b);
    let mut rot_pk_mm = Vec::with_capacity(b);
    for k in 0..b {
        let mut cur_rot = vec![vec![0.0f64; b]; b];
        for i in 0..b {
            let j = (i + k) % b;
            cur_rot[i][j] = 1.0;
            rot_mat[i][j] += 1.0 / (b as f64);
        }
        let (er, mm) = per_key_matrix_stats(&cur_rot);
        rot_pk_ent.push(er);
        rot_pk_mm.push(mm);
    }
    let routing_rotl = summarize_routing_matrix(
        "cyclic_rotl",
        vec![1usize << (b - 1); b],
        rot_mat,
        &rot_pk_ent,
        &rot_pk_mm,
        None,
        None,
    );

    TensorBitwidthRow {
        bitwidth: b,
        p: curve.p,
        n: curve.n,
        num_valid_x: nx,
        rank_ec_chord_lsb,
        rank_ec_chord_half,
        rank_ec_3d,
        rank_ec_smul_lsb,
        rank_ec_xcol_3d,
        rank_add_lsb,
        rank_add_half,
        rank_add_3d,
        rank_mul_lsb_zp,
        rank_mul_half_zp,
        rank_mul_lsb_zstar,
        rank_mul_half_zstar,
        rank_mul_3d,
        routing_ec,
        routing_mul,
        routing_rotl,
    }
}

// ---------------------------------------------------------------------------
// Eraser Test 4 — Sketch 04B (Algebraic-Skeleton Witness Compression)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct KillResult {
    pub kill_size: Option<usize>,
    pub seq_len: usize,
    pub final_rank: usize,
}

#[derive(Clone, Debug)]
pub struct SkeletonClassRow {
    pub degree: usize,
    pub dim: usize,
    pub full_curve_killable: bool,
    pub signed_glv_orbit: KillResult,
    pub unsigned_glv_orbit: KillResult,
    pub arith_prog: KillResult,
    pub rand_mean: f64,
    pub rand_std: f64,
    pub rand_min: usize,
    pub rand_median: f64,
    pub rand_max: usize,
    pub rand_kill_rate: f64,
}

#[derive(Clone, Debug)]
pub struct SkeletonBitwidthRow {
    pub bitwidth: usize,
    pub p: u64,
    pub n: u64,
    pub input_bits: usize,
    pub signed_orbit_size: usize,
    pub unsigned_orbit_size: usize,
    pub deg1: SkeletonClassRow,
    pub deg2: SkeletonClassRow,
}

fn eval_kill_sequence(
    curve: &ToyCurve,
    seq: &[usize],
    m: usize,
    deg: usize,
) -> KillResult {
    let mut sys = Gf2IncrementalSystem::new();
    for (step, &k) in seq.iter().enumerate() {
        let u = curve.compressed_of(k);
        let mask = if deg == 1 {
            monomial_mask_deg1(u, m)
        } else {
            monomial_mask_deg2(u, m)
        };
        let target = (k & 1) != 0;
        if sys.insert(mask, target) == BasisInsert::Inconsistent {
            return KillResult {
                kill_size: Some(step + 1),
                seq_len: seq.len(),
                final_rank: sys.rank,
            };
        }
    }
    KillResult {
        kill_size: None,
        seq_len: seq.len(),
        final_rank: sys.rank,
    }
}

fn build_signed_glv_doubling_orbit(n: u64, lam: u64) -> Vec<usize> {
    let mut seen = vec![false; n as usize];
    let mut seq = Vec::new();
    let lams = [1u64, lam, (lam * lam) % n];
    let mut cur = 1u64;
    loop {
        let mut added = false;
        for &l in &lams {
            let v_pos = (cur * l) % n;
            let v_neg = (n - v_pos) % n;
            for v in [v_pos, v_neg] {
                if v != 0 && !seen[v as usize] {
                    seen[v as usize] = true;
                    seq.push(v as usize);
                    added = true;
                }
            }
        }
        if !added {
            break;
        }
        cur = (cur * 2) % n;
    }
    seq
}

fn build_unsigned_glv_doubling_orbit(n: u64, lam: u64) -> Vec<usize> {
    let mut seen = vec![false; n as usize];
    let mut seq = Vec::new();
    let lams = [1u64, lam, (lam * lam) % n];
    let mut cur = 1u64;
    loop {
        let mut added = false;
        for &l in &lams {
            let v = (cur * l) % n;
            if v != 0 && !seen[v as usize] {
                seen[v as usize] = true;
                seq.push(v as usize);
                added = true;
            }
        }
        if !added {
            break;
        }
        cur = (cur * 2) % n;
    }
    seq
}

fn run_skeleton_bitwidth(curve: &ToyCurve, trials: usize) -> SkeletonBitwidthRow {
    let b = curve.bitwidth;
    let m = b + 1; // compressed point (x, y_parity)
    let (_, lam) = curve.glv.expect("PrimeGlv curve must have GLV");
    let signed_orb = build_signed_glv_doubling_orbit(curve.n, lam);
    let unsigned_orb = build_unsigned_glv_doubling_orbit(curve.n, lam);
    let arith_seq: Vec<usize> = (1..(curve.n as usize)).collect();

    let eval_class = |deg: usize| -> SkeletonClassRow {
        let dim = if deg == 1 {
            1 + m
        } else {
            1 + m + m * (m - 1) / 2
        };
        let full_res = eval_kill_sequence(curve, &arith_seq, m, deg);
        let full_curve_killable = full_res.kill_size.is_some();
        let signed_glv_orbit = eval_kill_sequence(curve, &signed_orb, m, deg);
        let unsigned_glv_orbit = eval_kill_sequence(curve, &unsigned_orb, m, deg);
        let arith_prog = full_res;

        let mut kills: Vec<usize> = Vec::new();
        for t in 0..trials {
            let mut perm = arith_seq.clone();
            let mut rng = SplitMix64::new(
                0x5CE1_E700 ^ ((b as u64) << 20) ^ ((deg as u64) << 12) ^ (t as u64),
            );
            rng.shuffle(&mut perm);
            let res = eval_kill_sequence(curve, &perm, m, deg);
            if let Some(ks) = res.kill_size {
                kills.push(ks);
            }
        }
        kills.sort_unstable();
        let rand_kill_rate = (kills.len() as f64) / (trials as f64);
        let (rand_mean, rand_std, rand_min, rand_median, rand_max) = if kills.is_empty() {
            (0.0, 0.0, 0, 0.0, 0)
        } else {
            let kf: Vec<f64> = kills.iter().map(|&v| v as f64).collect();
            let (mean, std) = mean_std(&kf);
            let mid = kills.len() / 2;
            let med = if kills.len() % 2 == 1 {
                kills[mid] as f64
            } else {
                0.5 * ((kills[mid - 1] + kills[mid]) as f64)
            };
            (mean, std, kills[0], med, *kills.last().unwrap())
        };

        SkeletonClassRow {
            degree: deg,
            dim,
            full_curve_killable,
            signed_glv_orbit,
            unsigned_glv_orbit,
            arith_prog,
            rand_mean,
            rand_std,
            rand_min,
            rand_median,
            rand_max,
            rand_kill_rate,
        }
    };

    SkeletonBitwidthRow {
        bitwidth: b,
        p: curve.p,
        n: curve.n,
        input_bits: m,
        signed_orbit_size: signed_orb.len(),
        unsigned_orbit_size: unsigned_orb.len(),
        deg1: eval_class(1),
        deg2: eval_class(2),
    }
}

// ---------------------------------------------------------------------------
// Full Report Orchestration, Terminal Printing, and JSON Export
// ---------------------------------------------------------------------------

pub struct ToyEraserReport {
    pub prime_ladder: Vec<ToyCurve>,     // b = 5..=11
    pub anomalous_ladder: Vec<ToyCurve>, // b = 5..=10
    pub smooth_ladder: Vec<ToyCurve>,    // b = 5..=10
    pub test1_two_clock: Vec<TwoClockBitwidthRow>,
    pub test2_equiv: Vec<EquivBitwidthRow>,
    pub test3_tensor: Vec<TensorBitwidthRow>,
    pub test4_skeleton: Vec<SkeletonBitwidthRow>,
    pub elapsed_ms: f64,
    pub threads_used: usize,
    pub rand_seeds: usize,
    pub skeleton_trials: usize,
}

pub fn run_toy_eraser(cfg: &ToyEraserConfig) -> ToyEraserReport {
    let t0 = Instant::now();

    // 1. Discover and verify the entire toy-curve ladder (b=5..=11 prime, b=5..=10 controls).
    let prime_ladder: Vec<ToyCurve> = (5..=11).map(discover_prime_glv_curve).collect();
    let anomalous_ladder: Vec<ToyCurve> = (5..=10).map(discover_anomalous_curve).collect();
    let smooth_ladder: Vec<ToyCurve> = (5..=10).map(discover_smooth_curve).collect();

    // 2. Eraser Test 1 (Sketch 01): b = 5..=10.
    let mut test1_two_clock = Vec::new();
    for idx in 0..6 {
        test1_two_clock.push(run_two_clock_bitwidth(
            &prime_ladder[idx],
            &anomalous_ladder[idx],
            &smooth_ladder[idx],
            cfg.rand_seeds,
            cfg.threads,
        ));
    }

    // 3. Eraser Test 2 (Sketch 02): b = 5..=9.
    let mut test2_equiv = Vec::new();
    for idx in 0..5 {
        test2_equiv.push(run_equiv_bitwidth(
            &prime_ladder[idx],
            &smooth_ladder[idx],
            cfg.rand_seeds,
            cfg.threads,
        ));
    }

    // 4. Eraser Test 3 (Sketch 03): b = 5..=9.
    let mut test3_tensor = Vec::new();
    for idx in 0..5 {
        test3_tensor.push(run_tensor_bitwidth(&prime_ladder[idx], cfg.threads));
    }

    // 5. Eraser Test 4 (Sketch 04B): b = 6, 7, 8, 9 (indices 1..=4 in prime_ladder).
    let mut test4_skeleton = Vec::new();
    for idx in 1..=4 {
        test4_skeleton.push(run_skeleton_bitwidth(
            &prime_ladder[idx],
            cfg.skeleton_trials,
        ));
    }

    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let rep = ToyEraserReport {
        prime_ladder,
        anomalous_ladder,
        smooth_ladder,
        test1_two_clock,
        test2_equiv,
        test3_tensor,
        test4_skeleton,
        elapsed_ms,
        threads_used: cfg.threads,
        rand_seeds: cfg.rand_seeds,
        skeleton_trials: cfg.skeleton_trials,
    };

    if let Some(ref path) = cfg.out_path {
        write_report_json(&rep, path).expect("failed to write toy_eraser JSON report");
    }
    rep
}

pub fn print_toy_eraser_report(rep: &ToyEraserReport) {
    println!("==============================================================================");
    println!(
        "rhofloor-miner toy-eraser — Empirical Eraser-Test Suite ({} threads, {:.1} ms)",
        rep.threads_used, rep.elapsed_ms
    );
    println!("==============================================================================\n");

    println!("## 0. Verified Toy-Curve Ladder");
    println!("### Prime-Order secp256k1-Shaped GLV Curves (b = 5..11)");
    println!(
        "{:<4} {:<26} {:<6} {:<10} {:<14} {:<8}",
        "b", "Curve", "n", "G", "(beta, lam)", "c=7?"
    );
    for c in &rep.prime_ladder {
        let (beta, lam) = c.glv.unwrap();
        println!(
            "{:<4} {:<26} {:<6} ({},{:<4}) ({},{:<6}) {}",
            c.bitwidth,
            c.eq_label(),
            c.n,
            c.generator.0,
            c.generator.1,
            beta,
            lam,
            if c.used_c7 { "yes" } else { "fallback" }
        );
    }
    println!("\n### Control A (Anomalous, n = p) & Control B (Smooth Cyclic, y^2 = x^3 + 7)");
    for i in 0..rep.anomalous_ladder.len() {
        let a = &rep.anomalous_ladder[i];
        let s = &rep.smooth_ladder[i];
        println!(
            "b={:<2} | Anom: {:<28} n={:<4} | Smooth: {:<24} n={:<4} factors={:?}",
            a.bitwidth,
            a.eq_label(),
            a.n,
            s.eq_label(),
            s.n,
            s.factors_n
        );
    }

    println!("\n## 1. Eraser Test 1 — Sketch 01 (The Two-Clock Law)");
    println!(
        "{:<3} | {:<15} | {:<15} | {:<15} | {:<15} | {:<15} | {:<19}",
        "b",
        "Prime F(k) cov",
        "Anom F(k) cov",
        "Prime D(P) cov",
        "Aff(full) cov",
        "Aff(a=1) cov",
        "RandPerm cov (16s)"
    );
    for r in &rep.test1_two_clock {
        println!(
            "{:<3} | {:<15.4} | {:<15.4} | {:<15.4} | {:<15.4} | {:<15.4} | {:.4} +/- {:.4}",
            r.bitwidth,
            r.prime_fwd.delta_clock_cov,
            r.anomalous_fwd.delta_clock_cov,
            r.prime_inv.delta_clock_cov,
            r.affine_full.delta_clock_cov,
            r.affine_shift.delta_clock_cov,
            r.rand_perm.delta_cov_mean,
            r.rand_perm.delta_cov_std,
        );
    }
    println!(
        "\n{:<3} | {:<12} | {:<12} | {:<12} | {:<12} | {:<12} | {:<15}",
        "b", "Prime raw", "Anom raw", "Smooth raw", "Aff(full) r", "Aff(a=1) r", "RandPerm raw"
    );
    for r in &rep.test1_two_clock {
        println!(
            "{:<3} | {:<12.4} | {:<12.4} | {:<12.4} | {:<12.4} | {:<12.4} | {:.4} +/- {:.4}",
            r.bitwidth,
            r.prime_fwd.delta_clock_raw,
            r.anomalous_fwd.delta_clock_raw,
            r.smooth_fwd.delta_clock_raw,
            r.affine_full.delta_clock_raw,
            r.affine_shift.delta_clock_raw,
            r.rand_perm.delta_raw_mean,
            r.rand_perm.delta_raw_std,
        );
    }
    println!(
        "\n{:<3} {:<5} | {:<14} | {:<14} | {:<14} | {:<14} | {:<14} | {:<16}",
        "b",
        "2^j",
        "Prime (rk/MNh)",
        "Anom (rk/MNh)",
        "D(P) (rk/MNh)",
        "AffF (rk/MNh)",
        "Aff1 (rk/MNh)",
        "Rand (rk/MNh)"
    );
    for r in &rep.test1_two_clock {
        println!(
            "{:<3} {:<5} | {:>3}/{:<3} (hi:{:<2}) | {:>3}/{:<3} (hi:{:<2}) | {:>3}/{:<3} (hi:{:<2}) | {:>3}/{:<3} (hi:{:<2}) | {:>3}/{:<3} (hi:{:<2}) | {:>4.1}/{:<4.1} (hi:{:<4.1})",
            r.bitwidth,
            r.prime_fwd.cut_max_rows,
            r.prime_fwd.cut_rank_lsb,
            r.prime_fwd.cut_rank_allbits,
            r.prime_fwd.mn_width_high,
            r.anomalous_fwd.cut_rank_lsb,
            r.anomalous_fwd.cut_rank_allbits,
            r.anomalous_fwd.mn_width_high,
            r.prime_inv.cut_rank_lsb,
            r.prime_inv.cut_rank_allbits,
            r.prime_inv.mn_width_high,
            r.affine_full.cut_rank_lsb,
            r.affine_full.cut_rank_allbits,
            r.affine_full.mn_width_high,
            r.affine_shift.cut_rank_lsb,
            r.affine_shift.cut_rank_allbits,
            r.affine_shift.mn_width_high,
            r.rand_perm.cut_rank_lsb_mean,
            r.rand_perm.cut_rank_allbits_mean,
            r.rand_perm.mn_high_mean,
        );
    }

    println!("\n## 2. Eraser Test 2 — Sketch 02 (The Equivariant Cut Law)");
    println!("### 2A. Group-Addition Mutual Information I(h(P+Q); h(P), h(Q)) [bits]");
    println!(
        "{:<3} | {:<19} | {:<19} | {:<19} | {:<19} | {:<10} | {:<10}",
        "b",
        "Prime 1b (max/mn)",
        "Smooth 1b (max/mn)",
        "RandPerm 1b max",
        "RandSym 1b max",
        "Prime dLSB",
        "Smooth q=2"
    );
    for r in &rep.test2_equiv {
        println!(
            "{:<3} | {:.5} / {:.5} | {:.5} / {:.5} | {:.5} +/- {:.5} | {:.5} +/- {:.5} | {:<10.5} | {:<10.5}",
            r.bitwidth,
            r.prime.bit1_max,
            r.prime.bit1_mean,
            r.smooth.bit1_max,
            r.smooth.bit1_mean,
            r.rand_bit1_max_mean,
            r.rand_bit1_max_std,
            r.rand_sym_bit1_max_mean,
            r.rand_sym_bit1_max_std,
            r.prime.dlog_lsb_mi,
            r.smooth.subgroup_q2_mi.unwrap_or(0.0),
        );
    }
    println!(
        "\n{:<3} | {:<19} | {:<19} | {:<19} | {:<19} | {:<10} | {:<10}",
        "b",
        "Prime 2b (max/mn)",
        "Smooth 2b (max/mn)",
        "RandPerm 2b max",
        "RandSym 2b max",
        "Smooth q3",
        "q3 full"
    );
    for r in &rep.test2_equiv {
        println!(
            "{:<3} | {:.5} / {:.5} | {:.5} / {:.5} | {:.5} +/- {:.5} | {:.5} +/- {:.5} | {:<10.5} | {:<10.5}",
            r.bitwidth,
            r.prime.bit2_max,
            r.prime.bit2_mean,
            r.smooth.bit2_max,
            r.smooth.bit2_mean,
            r.rand_bit2_max_mean,
            r.rand_bit2_max_std,
            r.rand_sym_bit2_max_mean,
            r.rand_sym_bit2_max_std,
            r.smooth.subgroup_q3_ind_mi.unwrap_or(0.0),
            r.smooth.subgroup_q3_full_mi.unwrap_or(0.0),
        );
    }

    println!("\n### 2B. GLV Fixed-y Triple Coordination & Low-Degree Elimination Survival");
    println!(
        "{:<3} {:<5} | {:<8} {:<8} {:<8} | {:<11} {:<9} | {:<7} {:<7} | {:<12} {:<12}",
        "b",
        "#tri",
        "I(0;1)",
        "I(2;01)",
        "TC(012)",
        "rk(3b)/max",
        "rk_indep",
        "deg(f)",
        "deg(xor)",
        "aff(f)/7p",
        "ora_aff/d2"
    );
    for r in &rep.test2_equiv {
        let g = &r.glv;
        println!(
            "{:<3} {:<5} | {:<8.5} {:<8.5} {:<8.5} | {:>2}/{:<8} {:<9.2} | {:<7} {:<7} | {:.3}/{:.3}  | {:.3}/{}",
            g.bitwidth,
            g.num_triples,
            g.lsb_pair_mi,
            g.lsb_cond_mi,
            g.lsb_total_corr,
            g.rank_3b_glv,
            g.rank_3b_max_possible,
            g.rank_3b_indep_mean,
            g.single_min_anf_deg,
            g.glv_xor_min_anf_deg,
            g.single_best_affine_bias,
            g.glv_7parities_max_affine_bias,
            g.oracle_fp_helps_phi_affine_bias,
            if g.oracle_fp_deg2_exact { "YES" } else { "NO" },
        );
    }
    println!(
        "\n{:<3} | {:<15} | {:<15} | {:<15} | {:<15}",
        "b",
        "R1 non-aff (s/a/A)",
        "R2 non-aff (s/a/A)",
        "R1 non-d2 (s/a)",
        "B2 acc (1b/3b)"
    );
    for r in &rep.test2_equiv {
        let g = &r.glv;
        println!(
            "{:<3} | {:.2}/{:.2}/{:.2}      | {:.2}/{:.2}/{:.2}      | {:.2}/{:.2}          | {:.3}/{:.3}",
            g.bitwidth,
            g.restr1_non_affine_single,
            g.restr1_non_affine_glv_any,
            g.restr1_non_affine_glv_all,
            g.restr2_non_affine_single,
            g.restr2_non_affine_glv_any,
            g.restr2_non_affine_glv_all,
            g.restr1_non_deg2_single,
            g.restr1_non_deg2_glv_any,
            g.single_best_b2_acc,
            g.glv_3out_joint_b2_acc,
        );
    }

    println!("\n## 3. Eraser Test 3 — Sketch 03 (The Curve-Tensor Compression Law)");
    println!("### 3A. Exact F_2-Ranks of Curve vs Single-Clock Tensor Flattenings");
    println!(
        "{:<3} {:<4} {:<4} | {:<11} {:<11} {:<8} {:<11} {:<11} | {:<10} {:<10} | {:<10} {:<10}",
        "b",
        "p",
        "n",
        "EC_lsb/n",
        "EC_hlf/n",
        "EC_3d",
        "EC_smul",
        "EC_xcol",
        "Add_lsb/p",
        "Add_hlf/p",
        "Mul*_lsb",
        "Mul*_hlf"
    );
    for r in &rep.test3_tensor {
        println!(
            "{:<3} {:<4} {:<4} | {:>3}/{:<7} {:>3}/{:<7} {:<8} {:>3}/{:<7} {:>3}/{:<7} | {:>3}/{:<6} {:>3}/{:<6} | {:>3}/{:<6} {:>3}/{:<6}",
            r.bitwidth,
            r.p,
            r.n,
            r.rank_ec_chord_lsb,
            r.n,
            r.rank_ec_chord_half,
            r.n,
            r.rank_ec_3d,
            r.rank_ec_smul_lsb,
            r.n - 1,
            r.rank_ec_xcol_3d,
            r.num_valid_x,
            r.rank_add_lsb,
            r.p,
            r.rank_add_half,
            r.p,
            r.rank_mul_lsb_zstar,
            r.p - 1,
            r.rank_mul_half_zstar,
            r.p - 1,
        );
    }

    println!("\n### 3B. Variable-Base Bit-Routing Demand Matrix R_ij");
    println!(
        "{:<3} | {:<26} | {:<26} | {:<26}",
        "b",
        "EC k*P (mn/H%/mM/pkH%)",
        "ModMul (mn/H%/mM/pkH%)",
        "RotL (mn/H%/mM/pkH%)"
    );
    for r in &rep.test3_tensor {
        let e = &r.routing_ec;
        let m = &r.routing_mul;
        let o = &r.routing_rotl;
        println!(
            "{:<3} | {:.3}/{:.3}/{:.3}/{:.3}   | {:.3}/{:.3}/{:.3}/{:.3}   | {:.3}/{:.3}/{:.3}/{:.3}",
            r.bitwidth,
            e.mean_entry,
            e.entropy_ratio,
            e.min_max_ratio,
            e.per_key_entropy_ratio,
            m.mean_entry,
            m.entropy_ratio,
            m.min_max_ratio,
            m.per_key_entropy_ratio,
            o.mean_entry,
            o.entropy_ratio,
            o.min_max_ratio,
            o.per_key_entropy_ratio,
        );
    }

    println!("\n## 4. Eraser Test 4 — Sketch 04B (Algebraic-Skeleton Witness Compression)");
    println!(
        "{:<3} {:<5} {:<4} {:<4} | {:<10} {:<10} {:<8} | {:<18} {:<11}",
        "b",
        "n-1",
        "deg",
        "dim",
        "SignedGLV",
        "UnsignGLV",
        "ArithP",
        "Random (50t m+/-s)",
        "Rand [min,max]"
    );
    for r in &rep.test4_skeleton {
        for cls in [&r.deg1, &r.deg2] {
            let fmt_k = |k: &KillResult| match k.kill_size {
                Some(s) => format!("{s}"),
                None => format!("FAIL({})", k.seq_len),
            };
            println!(
                "{:<3} {:<5} {:<4} {:<4} | {:<10} {:<10} {:<8} | {:>5.2} +/- {:<8.2} [{}, {}]",
                r.bitwidth,
                r.n - 1,
                cls.degree,
                cls.dim,
                fmt_k(&cls.signed_glv_orbit),
                fmt_k(&cls.unsigned_glv_orbit),
                fmt_k(&cls.arith_prog),
                cls.rand_mean,
                cls.rand_std,
                cls.rand_min,
                cls.rand_max,
            );
        }
    }
}

fn json_escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

fn write_two_clock_json(out: &mut String, m: &TwoClockMetrics) {
    out.push_str(&format!(
        "{{\"label\":\"{}\",\"domain_size\":{},\"in_bits\":{},\"out_bits\":{},\"delta_clock_raw\":{:.8},\"delta_clock_cov\":{:.8},\"cut_rank_lsb\":{},\"cut_rank_bit_mean\":{:.6},\"cut_rank_allbits\":{},\"cut_max_rows\":{},\"mn_width_full\":{},\"mn_width_high\":{},\"mn_width_lsb\":{}}}",
        json_escape(&m.label),
        m.domain_size,
        m.in_bits,
        m.out_bits,
        m.delta_clock_raw,
        m.delta_clock_cov,
        m.cut_rank_lsb,
        m.cut_rank_bit_mean,
        m.cut_rank_allbits,
        m.cut_max_rows,
        m.mn_width_full,
        m.mn_width_high,
        m.mn_width_lsb
    ));
}

fn write_routing_json(out: &mut String, r: &RoutingSummary) {
    out.push_str(&format!(
        "{{\"label\":\"{}\",\"dim\":{},\"pair_counts\":{:?},\"mean_entry\":{:.8},\"min_entry\":{:.8},\"max_entry\":{:.8},\"min_max_ratio\":{:.8},\"entropy_bits\":{:.8},\"entropy_ratio\":{:.8},\"per_key_entropy_ratio\":{:.8},\"per_key_min_max_mean\":{:.8},\"y_sign_to_x_max\":{},\"y_sign_to_y_parity\":{},\"matrix\":[",
        json_escape(&r.label),
        r.dim,
        r.pair_counts,
        r.mean_entry,
        r.min_entry,
        r.max_entry,
        r.min_max_ratio,
        r.entropy_bits,
        r.entropy_ratio,
        r.per_key_entropy_ratio,
        r.per_key_min_max_mean,
        r.y_sign_to_x_max
            .map(|v| format!("{v:.8}"))
            .unwrap_or_else(|| "null".to_string()),
        r.y_sign_to_y_parity
            .map(|v| format!("{v:.8}"))
            .unwrap_or_else(|| "null".to_string()),
    ));
    for (i, row) in r.matrix.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push('[');
        for (j, &v) in row.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            out.push_str(&format!("{v:.6}"));
        }
        out.push(']');
    }
    out.push_str("]}");
}

fn write_kill_json(out: &mut String, k: &KillResult) {
    let ks = k
        .kill_size
        .map(|v| v.to_string())
        .unwrap_or_else(|| "null".to_string());
    out.push_str(&format!(
        "{{\"kill_size\":{},\"seq_len\":{},\"final_rank\":{}}}",
        ks, k.seq_len, k.final_rank
    ));
}

fn write_skeleton_class_json(out: &mut String, c: &SkeletonClassRow) {
    out.push_str(&format!(
        "{{\"degree\":{},\"dim\":{},\"full_curve_killable\":{},\"signed_glv_orbit\":",
        c.degree, c.dim, c.full_curve_killable
    ));
    write_kill_json(out, &c.signed_glv_orbit);
    out.push_str(",\"unsigned_glv_orbit\":");
    write_kill_json(out, &c.unsigned_glv_orbit);
    out.push_str(",\"arith_prog\":");
    write_kill_json(out, &c.arith_prog);
    out.push_str(&format!(
        ",\"rand_mean\":{:.6},\"rand_std\":{:.6},\"rand_min\":{},\"rand_median\":{:.4},\"rand_max\":{},\"rand_kill_rate\":{:.6}}}",
        c.rand_mean, c.rand_std, c.rand_min, c.rand_median, c.rand_max, c.rand_kill_rate
    ));
}

fn write_report_json(rep: &ToyEraserReport, path: &str) -> std::io::Result<()> {
    if let Some(parent) = Path::new(path).parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)?;
        }
    }
    let mut s = String::with_capacity(64 * 1024);
    s.push_str("{\n");
    s.push_str(&format!(
        "  \"threads_used\": {}, \"elapsed_ms\": {:.3}, \"rand_seeds\": {}, \"skeleton_trials\": {},\n",
        rep.threads_used, rep.elapsed_ms, rep.rand_seeds, rep.skeleton_trials
    ));

    // Curve ladders
    s.push_str("  \"prime_ladder\": [\n");
    for (i, c) in rep.prime_ladder.iter().enumerate() {
        let (beta, lam) = c.glv.unwrap();
        s.push_str(&format!(
            "    {{\"b\":{},\"p\":{},\"a\":{},\"c\":{},\"n\":{},\"used_c7\":{},\"G\":[{},{}],\"beta\":{},\"lambda\":{}}}{}\n",
            c.bitwidth,
            c.p,
            c.a,
            c.c,
            c.n,
            c.used_c7,
            c.generator.0,
            c.generator.1,
            beta,
            lam,
            if i + 1 < rep.prime_ladder.len() { "," } else { "" }
        ));
    }
    s.push_str("  ],\n");

    s.push_str("  \"anomalous_ladder\": [\n");
    for (i, c) in rep.anomalous_ladder.iter().enumerate() {
        s.push_str(&format!(
            "    {{\"b\":{},\"p\":{},\"a\":{},\"c\":{},\"n\":{},\"G\":[{},{}]}}{}\n",
            c.bitwidth,
            c.p,
            c.a,
            c.c,
            c.n,
            c.generator.0,
            c.generator.1,
            if i + 1 < rep.anomalous_ladder.len() { "," } else { "" }
        ));
    }
    s.push_str("  ],\n");

    s.push_str("  \"smooth_ladder\": [\n");
    for (i, c) in rep.smooth_ladder.iter().enumerate() {
        s.push_str(&format!(
            "    {{\"b\":{},\"p\":{},\"a\":{},\"c\":{},\"n\":{},\"factors\":{:?},\"G\":[{},{}]}}{}\n",
            c.bitwidth,
            c.p,
            c.a,
            c.c,
            c.n,
            c.factors_n,
            c.generator.0,
            c.generator.1,
            if i + 1 < rep.smooth_ladder.len() { "," } else { "" }
        ));
    }
    s.push_str("  ],\n");

    // Test 1
    s.push_str("  \"test1_two_clock\": [\n");
    for (i, r) in rep.test1_two_clock.iter().enumerate() {
        s.push_str(&format!("    {{\"b\":{},\"prime_fwd\":", r.bitwidth));
        write_two_clock_json(&mut s, &r.prime_fwd);
        s.push_str(",\"prime_inv\":");
        write_two_clock_json(&mut s, &r.prime_inv);
        s.push_str(",\"anomalous_fwd\":");
        write_two_clock_json(&mut s, &r.anomalous_fwd);
        s.push_str(",\"anomalous_inv\":");
        write_two_clock_json(&mut s, &r.anomalous_inv);
        s.push_str(",\"smooth_fwd\":");
        write_two_clock_json(&mut s, &r.smooth_fwd);
        s.push_str(",\"affine_full\":");
        write_two_clock_json(&mut s, &r.affine_full);
        s.push_str(",\"affine_shift\":");
        write_two_clock_json(&mut s, &r.affine_shift);
        s.push_str(&format!(
            ",\"rand_perm\":{{\"delta_raw_mean\":{:.8},\"delta_raw_std\":{:.8},\"delta_cov_mean\":{:.8},\"delta_cov_std\":{:.8},\"cut_rank_lsb_mean\":{:.6},\"cut_rank_lsb_std\":{:.6},\"cut_rank_allbits_mean\":{:.6},\"mn_full_mean\":{:.6},\"mn_high_mean\":{:.6},\"mn_lsb_mean\":{:.6}}}}}{}\n",
            r.rand_perm.delta_raw_mean,
            r.rand_perm.delta_raw_std,
            r.rand_perm.delta_cov_mean,
            r.rand_perm.delta_cov_std,
            r.rand_perm.cut_rank_lsb_mean,
            r.rand_perm.cut_rank_lsb_std,
            r.rand_perm.cut_rank_allbits_mean,
            r.rand_perm.mn_full_mean,
            r.rand_perm.mn_high_mean,
            r.rand_perm.mn_lsb_mean,
            if i + 1 < rep.test1_two_clock.len() { "," } else { "" }
        ));
    }
    s.push_str("  ],\n");

    // Test 2
    s.push_str("  \"test2_equiv\": [\n");
    for (i, r) in rep.test2_equiv.iter().enumerate() {
        let g = &r.glv;
        s.push_str(&format!(
            "    {{\"b\":{},\"prime\":{{\"bit1_max\":{:.8},\"bit1_mean\":{:.8},\"bit1_best\":\"{}\",\"bit2_max\":{:.8},\"bit2_mean\":{:.8},\"dlog_lsb_mi\":{:.8}}},\"smooth\":{{\"bit1_max\":{:.8},\"bit1_mean\":{:.8},\"bit1_best\":\"{}\",\"bit2_max\":{:.8},\"bit2_mean\":{:.8},\"dlog_lsb_mi\":{:.8},\"q2_mi\":{},\"q3_ind_mi\":{},\"q3_full_mi\":{}}},\"rand_perm\":{{\"bit1_max_mean\":{:.8},\"bit1_max_std\":{:.8},\"bit1_mean_mean\":{:.8},\"bit2_max_mean\":{:.8},\"bit2_max_std\":{:.8},\"bit2_mean_mean\":{:.8}}},\"rand_sym_perm\":{{\"bit1_max_mean\":{:.8},\"bit1_max_std\":{:.8},\"bit2_max_mean\":{:.8},\"bit2_max_std\":{:.8}}},\"glv\":{{\"p\":{},\"n\":{},\"beta\":{},\"lambda\":{},\"num_glv_points\":{},\"num_triples\":{},\"lsb_pair_mi\":{:.8},\"lsb_cond_mi\":{:.8},\"lsb_total_corr\":{:.8},\"lsb_parity_bias\":{:.8},\"glv_xbit_max_mi\":{:.8},\"rank_3b_glv\":{},\"rank_3b_max_possible\":{},\"rank_3b_indep_mean\":{:.6},\"single_min_anf_deg\":{},\"glv_xor_min_anf_deg\":{},\"single_best_affine_bias\":{:.8},\"glv_7parities_max_affine_bias\":{:.8},\"single_best_b2_acc\":{:.8},\"glv_3out_joint_b2_acc\":{:.8},\"restr1_non_affine_single\":{:.6},\"restr1_non_affine_glv_any\":{:.6},\"restr1_non_affine_glv_all\":{:.6},\"restr2_non_affine_single\":{:.6},\"restr2_non_affine_glv_any\":{:.6},\"restr2_non_affine_glv_all\":{:.6},\"restr1_non_deg2_single\":{:.6},\"restr1_non_deg2_glv_any\":{:.6},\"oracle_fp_helps_phi_affine_bias\":{:.8},\"oracle_fp_deg2_exact\":{}}}}}{}\n",
            r.bitwidth,
            r.prime.bit1_max,
            r.prime.bit1_mean,
            json_escape(&r.prime.bit1_best_label),
            r.prime.bit2_max,
            r.prime.bit2_mean,
            r.prime.dlog_lsb_mi,
            r.smooth.bit1_max,
            r.smooth.bit1_mean,
            json_escape(&r.smooth.bit1_best_label),
            r.smooth.bit2_max,
            r.smooth.bit2_mean,
            r.smooth.dlog_lsb_mi,
            r.smooth.subgroup_q2_mi.map(|v| format!("{v:.8}")).unwrap_or_else(|| "null".to_string()),
            r.smooth.subgroup_q3_ind_mi.map(|v| format!("{v:.8}")).unwrap_or_else(|| "null".to_string()),
            r.smooth.subgroup_q3_full_mi.map(|v| format!("{v:.8}")).unwrap_or_else(|| "null".to_string()),
            r.rand_bit1_max_mean,
            r.rand_bit1_max_std,
            r.rand_bit1_mean_mean,
            r.rand_bit2_max_mean,
            r.rand_bit2_max_std,
            r.rand_bit2_mean_mean,
            r.rand_sym_bit1_max_mean,
            r.rand_sym_bit1_max_std,
            r.rand_sym_bit2_max_mean,
            r.rand_sym_bit2_max_std,
            g.p,
            g.n,
            g.beta,
            g.lam,
            g.num_glv_points,
            g.num_triples,
            g.lsb_pair_mi,
            g.lsb_cond_mi,
            g.lsb_total_corr,
            g.lsb_parity_bias,
            g.glv_xbit_max_mi,
            g.rank_3b_glv,
            g.rank_3b_max_possible,
            g.rank_3b_indep_mean,
            g.single_min_anf_deg,
            g.glv_xor_min_anf_deg,
            g.single_best_affine_bias,
            g.glv_7parities_max_affine_bias,
            g.single_best_b2_acc,
            g.glv_3out_joint_b2_acc,
            g.restr1_non_affine_single,
            g.restr1_non_affine_glv_any,
            g.restr1_non_affine_glv_all,
            g.restr2_non_affine_single,
            g.restr2_non_affine_glv_any,
            g.restr2_non_affine_glv_all,
            g.restr1_non_deg2_single,
            g.restr1_non_deg2_glv_any,
            g.oracle_fp_helps_phi_affine_bias,
            g.oracle_fp_deg2_exact,
            if i + 1 < rep.test2_equiv.len() { "," } else { "" }
        ));
    }
    s.push_str("  ],\n");

    // Test 3
    s.push_str("  \"test3_tensor\": [\n");
    for (i, r) in rep.test3_tensor.iter().enumerate() {
        s.push_str(&format!(
            "    {{\"b\":{},\"p\":{},\"n\":{},\"num_valid_x\":{},\"rank_ec_chord_lsb\":{},\"rank_ec_chord_half\":{},\"rank_ec_3d\":{},\"rank_ec_smul_lsb\":{},\"rank_ec_xcol_3d\":{},\"rank_add_lsb\":{},\"rank_add_half\":{},\"rank_add_3d\":{},\"rank_mul_lsb_zp\":{},\"rank_mul_half_zp\":{},\"rank_mul_lsb_zstar\":{},\"rank_mul_half_zstar\":{},\"rank_mul_3d\":{},\"routing_ec\":",
            r.bitwidth,
            r.p,
            r.n,
            r.num_valid_x,
            r.rank_ec_chord_lsb,
            r.rank_ec_chord_half,
            r.rank_ec_3d,
            r.rank_ec_smul_lsb,
            r.rank_ec_xcol_3d,
            r.rank_add_lsb,
            r.rank_add_half,
            r.rank_add_3d,
            r.rank_mul_lsb_zp,
            r.rank_mul_half_zp,
            r.rank_mul_lsb_zstar,
            r.rank_mul_half_zstar,
            r.rank_mul_3d,
        ));
        write_routing_json(&mut s, &r.routing_ec);
        s.push_str(",\"routing_mul\":");
        write_routing_json(&mut s, &r.routing_mul);
        s.push_str(",\"routing_rotl\":");
        write_routing_json(&mut s, &r.routing_rotl);
        s.push_str(&format!(
            "}}{}\n",
            if i + 1 < rep.test3_tensor.len() { "," } else { "" }
        ));
    }
    s.push_str("  ],\n");

    // Test 4
    s.push_str("  \"test4_skeleton\": [\n");
    for (i, r) in rep.test4_skeleton.iter().enumerate() {
        s.push_str(&format!(
            "    {{\"b\":{},\"p\":{},\"n\":{},\"input_bits\":{},\"signed_orbit_size\":{},\"unsigned_orbit_size\":{},\"deg1\":",
            r.bitwidth,
            r.p,
            r.n,
            r.input_bits,
            r.signed_orbit_size,
            r.unsigned_orbit_size,
        ));
        write_skeleton_class_json(&mut s, &r.deg1);
        s.push_str(",\"deg2\":");
        write_skeleton_class_json(&mut s, &r.deg2);
        s.push_str(&format!(
            "}}{}\n",
            if i + 1 < rep.test4_skeleton.len() { "," } else { "" }
        ));
    }
    s.push_str("  ]\n}\n");

    let mut f = fs::File::create(path)?;
    f.write_all(s.as_bytes())?;
    Ok(())
}

// ---------------------------------------------------------------------------
// Unit Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_toy_curve_ladder_and_glv_verification() {
        for b in 5..=11 {
            let c = discover_prime_glv_curve(b);
            assert_eq!(c.bitwidth, b);
            assert!(is_prime(c.p));
            assert!(is_prime(c.n));
            assert_ne!(c.p, c.n);
            assert_eq!(c.p % 3, 1);
            assert!(c.p > (1 << (b - 1)) && c.p < (1 << b));
            assert!(c.n < (1 << b));
            if b >= 6 {
                assert!(c.used_c7, "b={b} should use exact y^2=x^3+7");
            }
            let (beta, lam) = c.glv.expect("must have verified GLV");
            assert_ne!(beta, 1);
            assert_eq!(mod_pow(beta, 3, c.p), 1);
            assert_eq!((lam * lam + lam + 1) % c.n, 0);
            c.verify_all().expect("full curve + GLV verification must pass");
        }
        for b in 5..=10 {
            let a = discover_anomalous_curve(b);
            assert_eq!(a.p, a.n);
            assert!(is_prime(a.p));
            a.verify_all().expect("anomalous verification must pass");

            let s = discover_smooth_curve(b);
            assert_eq!(s.a, 0);
            assert_eq!(s.c, 7);
            assert!(!is_prime(s.n));
            s.verify_all().expect("smooth cyclic verification must pass");
        }
    }

    #[test]
    fn test_gf2_rank_exact_and_incremental() {
        // Identity matrix 5x5 -> rank 5
        let mut id = vec![vec![0u64; 1]; 5];
        for (i, row) in id.iter_mut().enumerate() {
            row[0] = 1u64 << i;
        }
        assert_eq!(gf2_rank_rows(&mut id, 5), 5);

        // Linearly dependent rows: r2 = r0 ^ r1
        let mut dep = vec![vec![0b10110], vec![0b01101], vec![0b11011], vec![0b00001]];
        assert_eq!(gf2_rank_rows(&mut dep, 5), 3);

        // Multi-word (70 cols)
        let mut wide = vec![vec![1u64 << 0, 1u64 << 5], vec![1u64 << 3, 0], vec![(1u64 << 0) | (1u64 << 3), 1u64 << 5]];
        assert_eq!(gf2_rank_rows(&mut wide, 70), 2);

        // u64 fast rank matches dense rank
        let mut u_rows = vec![0b10110u64, 0b01101, 0b11011, 0b00001];
        assert_eq!(gf2_rank_u64(&mut u_rows), 3);

        // Incremental system consistency & contradiction detection
        let mut sys = Gf2IncrementalSystem::new();
        assert_eq!(sys.insert(0b101, true), BasisInsert::Independent);
        assert_eq!(sys.insert(0b011, false), BasisInsert::Independent);
        assert_eq!(sys.insert(0b110, true), BasisInsert::Redundant);
        assert_eq!(sys.insert(0b110, false), BasisInsert::Inconsistent);
        assert_eq!(sys.rank, 2);
    }

    #[test]
    fn test_fwht_vs_naive_cross_clock() {
        let curve = discover_prime_glv_curve(6); // p=43, n=31
        let samples: Vec<(u64, u64)> = (1..curve.n as usize)
            .map(|k| (k as u64, curve.x_of(k)))
            .collect();
        let fast = compute_two_clock_metrics("fast", &samples, 6, 6, 4);

        // Naive O(N^2 * n) verification
        let m = samples.len() as f64;
        let mut naive_raw = 0.0f64;
        let mut naive_cov = 0.0f64;
        for alpha in 1u64..64 {
            let ea: f64 = samples
                .iter()
                .map(|&(x, _)| if (alpha & x).count_ones() & 1 == 0 { 1.0 } else { -1.0 })
                .sum::<f64>()
                / m;
            for beta in 1u64..64 {
                let mut sab = 0.0f64;
                let mut eb = 0.0f64;
                for &(x, y) in &samples {
                    let sx = if (alpha & x).count_ones() & 1 == 0 { 1.0 } else { -1.0 };
                    let sy = if (beta & y).count_ones() & 1 == 0 { 1.0 } else { -1.0 };
                    sab += sx * sy;
                    eb += sy;
                }
                let eab = sab / m;
                eb /= m;
                naive_raw = naive_raw.max(eab.abs());
                naive_cov = naive_cov.max((eab - ea * eb).abs());
            }
        }
        assert!((fast.delta_clock_raw - naive_raw).abs() < 1e-12);
        assert!((fast.delta_clock_cov - naive_cov).abs() < 1e-12);
    }

    #[test]
    fn test_mutual_information_exact() {
        // Uniform independent 2x2: I = 0
        assert!(mutual_info_bits(&[10, 10, 10, 10], 2, 2).abs() < 1e-12);
        // Perfectly correlated 2x2: I = 1.0 bit
        assert!((mutual_info_bits(&[50, 0, 0, 50], 2, 2) - 1.0).abs() < 1e-12);

        // Smooth cyclic curve (2 | n, 3 | n):
        // h_q2(k) = (k % 2 == 0) is an exact Z_2 homomorphism => I = 1.0 bit!
        // h_q3_full(k) = k % 3 is an exact Z_3 homomorphism => I = log2(3) bits!
        let smooth = discover_smooth_curve(6); // p=47, n=48
        let n = smooth.n as usize;
        assert_eq!(n % 6, 0);
        let h_q2: Vec<u8> = (0..n).map(|k| u8::from(k % 2 == 0)).collect();
        let h_q3_full: Vec<u8> = (0..n).map(|k| (k % 3) as u8).collect();
        assert!((exact_group_addition_mi(&h_q2, 2) - 1.0).abs() < 1e-12);
        assert!((exact_group_addition_mi(&h_q3_full, 3) - 3.0f64.log2()).abs() < 1e-12);
    }

    #[test]
    fn test_tensor_routing_and_skeleton_invariants() {
        // Test 3: y-sign invariance on x(k*P) and exact 3D group-tensor rank = |G|.
        let c7 = discover_prime_glv_curve(7);
        let t7 = run_tensor_bitwidth(&c7, 4);
        assert_eq!(t7.rank_ec_3d, c7.n as usize);
        assert_eq!(t7.rank_add_3d, c7.p as usize);
        assert_eq!(t7.rank_mul_3d, c7.p as usize);
        assert_eq!(t7.routing_ec.y_sign_to_x_max, Some(0.0));
        assert_eq!(t7.routing_ec.y_sign_to_y_parity, Some(1.0));
        assert!((t7.routing_rotl.per_key_entropy_ratio - 0.5).abs() < 1e-12);

        // Test 4: Signed GLV-doubling orbit on b=7..=8 hits exact b^2 + b + 3 deg-2 bound.
        let s7 = run_skeleton_bitwidth(&c7, 10);
        assert_eq!(s7.deg2.signed_glv_orbit.kill_size, Some(7 * 7 + 7 + 3));
        let c8 = discover_prime_glv_curve(8);
        let s8 = run_skeleton_bitwidth(&c8, 10);
        assert_eq!(s8.deg2.signed_glv_orbit.kill_size, Some(8 * 8 + 8 + 3));
    }
}
