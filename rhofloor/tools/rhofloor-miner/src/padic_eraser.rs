//! `padic-eraser` — 32-core Empirical Falsification Suite for `sketches/05-padic-two-clock-law.md`.
//!
//! Pure Rust `std` (zero external crates), parallelized with `std::thread::scope`.
//! Implements exact complete projective elliptic-curve arithmetic over `ℤ / p²ℤ`
//! (Bosma–Lenstra / Renes–Costello–Batina), Hensel lifting, exact formal-group
//! logarithm `ψ_log(Q̃) = (-X / Y) mod p²`, Smart's anomalous attack (`n = p`),
//! Schur–Zassenhaus splitting verification (`Ẽ(ℤ/p²ℤ) ≅ ℤ/pℤ × ℤ/nℤ`) for prime-order
//! curves (`n ≠ p`), and rigorous statistical leakage tests on the naive Hensel-lift
//! defect `δ(P) = ψ(n · P̃)` against both unstructured and odd-symmetric random maps.

use std::collections::HashSet;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::time::Instant;

use crate::toy_eraser::{
    ToyCurve, discover_anomalous_curve, discover_prime_glv_curve, fwht_i64, mutual_info_bits,
};

// ---------------------------------------------------------------------------
// Configuration
// ---------------------------------------------------------------------------

pub struct PadicEraserConfig {
    pub threads: usize,
    pub out_path: Option<String>,
    pub rand_seeds: usize,
    pub min_b: usize,
    pub max_b: usize,
}

impl Default for PadicEraserConfig {
    fn default() -> Self {
        Self {
            threads: num_threads(),
            out_path: Some("out/padic_eraser_report.json".to_string()),
            rand_seeds: 32,
            min_b: 5,
            max_b: 10,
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

    fn next_u64_mod(&mut self, bound: u64) -> u64 {
        self.next_u64() % bound
    }
}

// ---------------------------------------------------------------------------
// Exact arithmetic modulo `p` and `p²`
// ---------------------------------------------------------------------------

#[inline]
fn add_m(a: u128, b: u128, m: u128) -> u128 {
    let s = a + b;
    if s >= m { s - m } else { s }
}

#[inline]
fn sub_m(a: u128, b: u128, m: u128) -> u128 {
    if a >= b { a - b } else { a + m - b }
}

#[inline]
fn mul_m(a: u128, b: u128, m: u128) -> u128 {
    ((a % m) * (b % m)) % m
}

fn mod_pow_u128(mut base: u128, mut exp: u128, m: u128) -> u128 {
    let mut acc = 1u128 % m;
    base %= m;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = (acc * base) % m;
        }
        base = (base * base) % m;
        exp >>= 1;
    }
    acc
}

/// Modular inverse modulo prime `p` (`a % p != 0`).
pub fn inv_mod_p(a: u128, p: u128) -> u128 {
    debug_assert!(a % p != 0, "inv_mod_p called with multiple of p");
    mod_pow_u128(a % p, p - 2, p)
}

/// Exact modular inverse modulo `p²` via one Hensel–Newton step from `a⁻¹ mod p`.
pub fn inv_mod_p2(a: u128, p: u128, p2: u128) -> u128 {
    debug_assert!(a % p != 0, "inv_mod_p2 called with non-unit mod p");
    let v0 = inv_mod_p(a, p);
    let au = a % p2;
    let two_minus = sub_m(2 % p2, mul_m(au, v0, p2), p2);
    let inv = mul_m(v0, two_minus, p2);
    debug_assert_eq!(mul_m(au, inv, p2), 1);
    inv
}

/// Exact modular inverse modulo any `m` with `gcd(a, m) == 1` via extended GCD.
fn inv_mod_general(a: u64, m: u64) -> u64 {
    let mut t = 0i128;
    let mut new_t = 1i128;
    let mut r = m as i128;
    let mut new_r = (a % m) as i128;
    while new_r != 0 {
        let q = r / new_r;
        let tmp_t = t - q * new_t;
        t = new_t;
        new_t = tmp_t;
        let tmp_r = r - q * new_r;
        r = new_r;
        new_r = tmp_r;
    }
    assert_eq!(r, 1, "inv_mod_general: a and m not coprime");
    if t < 0 {
        t += m as i128;
    }
    t as u64
}

// ---------------------------------------------------------------------------
// Exact Projective Elliptic Curve Arithmetic over `ℤ / p²ℤ`
// ---------------------------------------------------------------------------

/// Canonical projective point `[X : Y : Z]` on `Ẽ : Y²Z = X³ + a X Z² + b̃ Z³ (mod p²)`.
///
/// Canonical normalization invariant:
/// - Affine chart (`Z % p != 0`): normalized to `(x, y, 1)` via `Z⁻¹ mod p²`.
/// - Formal-group kernel `Ẽ₁` (`Z % p == 0`): `Y % p != 0`, normalized to `(p*t, 1, 0)`
///   via `Y⁻¹ mod p²` (with `O = (0, 1, 0)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ProjP2 {
    pub x: u128,
    pub y: u128,
    pub z: u128,
}

impl ProjP2 {
    pub const IDENTITY: Self = Self { x: 0, y: 1, z: 0 };

    pub fn is_identity(self) -> bool {
        self == Self::IDENTITY
    }

    pub fn in_formal_group(self, p: u128) -> bool {
        self.z % p == 0
    }
}

/// Normalize `[X : Y : Z] ∈ ℙ²(ℤ/p²ℤ)` to its unique canonical representative.
pub fn normalize_p2(pt: ProjP2, p: u128, p2: u128) -> ProjP2 {
    let x = pt.x % p2;
    let y = pt.y % p2;
    let z = pt.z % p2;
    if z % p != 0 {
        let zinv = inv_mod_p2(z, p, p2);
        ProjP2 {
            x: mul_m(x, zinv, p2),
            y: mul_m(y, zinv, p2),
            z: 1,
        }
    } else {
        assert!(
            y % p != 0,
            "degenerate projective triple in Z/p^2Z: ({x}, {y}, {z}) mod {p}^2"
        );
        let yinv = inv_mod_p2(y, p, p2);
        let nx = mul_m(x, yinv, p2);
        let nz = mul_m(z, yinv, p2);
        debug_assert_eq!(nx % p, 0, "formal-group point must have X ≡ 0 (mod p)");
        debug_assert_eq!(nz, 0, "formal-group point must have Z ≡ 0 (mod p²)");
        ProjP2 { x: nx, y: 1, z: nz }
    }
}

/// Verify that `pt` is a valid non-degenerate point on `Y² Z ≡ X³ + a X Z² + b̃ Z³ (mod p²)`.
pub fn is_on_curve_p2(pt: ProjP2, a: u128, b_lift: u128, p: u128, p2: u128) -> bool {
    if pt.x % p == 0 && pt.y % p == 0 && pt.z % p == 0 {
        return false;
    }
    let x = pt.x % p2;
    let y = pt.y % p2;
    let z = pt.z % p2;
    let lhs = mul_m(mul_m(y, y, p2), z, p2);
    let x2 = mul_m(x, x, p2);
    let x3 = mul_m(x2, x, p2);
    let z2 = mul_m(z, z, p2);
    let z3 = mul_m(z2, z, p2);
    let axz2 = mul_m(mul_m(a, x, p2), z2, p2);
    let bz3 = mul_m(b_lift, z3, p2);
    let rhs = add_m(add_m(x3, axz2, p2), bz3, p2);
    lhs == rhs
}

/// Complete projective addition on `Ẽ : Y² Z = X³ + a X Z² + b̃ Z³ (mod p²)`
/// using the Bosma–Lenstra (1995) / Renes–Costello–Batina (2016) complete law.
///
/// Exact and exception-free for all pairs `(P₁, P₂)` whenever `E(𝔽_p)` has odd order
/// (no 2-torsion) and `p ≥ 5`. Handles `P₁ = P₂`, `P₁ = -P₂`, `P₁ ≡ ±P₂ (mod p)`,
/// and `P₁, P₂ ∈ Ẽ₁(ℤ/p²ℤ)` uniformly without any division by non-units.
pub fn ec_add_p2(p1: ProjP2, p2: ProjP2, a: u128, b_lift: u128, p: u128, m: u128) -> ProjP2 {
    let b3 = mul_m(3, b_lift, m);
    let t0 = mul_m(p1.x, p2.x, m); // X1 X2
    let t1 = mul_m(p1.y, p2.y, m); // Y1 Y2
    let t2 = mul_m(p1.z, p2.z, m); // Z1 Z2
    let t3 = add_m(mul_m(p1.x, p2.y, m), mul_m(p2.x, p1.y, m), m); // X1 Y2 + X2 Y1
    let t4 = add_m(mul_m(p1.y, p2.z, m), mul_m(p2.y, p1.z, m), m); // Y1 Z2 + Y2 Z1
    let t5 = add_m(mul_m(p1.x, p2.z, m), mul_m(p2.x, p1.z, m), m); // X1 Z2 + X2 Z1

    let a_t5 = mul_m(a, t5, m);
    let b3_t2 = mul_m(b3, t2, m);
    let u_minus = sub_m(sub_m(t1, a_t5, m), b3_t2, m); // Y1 Y2 - a(X1 Z2 + X2 Z1) - 3b Z1 Z2
    let u_plus = add_m(add_m(t1, a_t5, m), b3_t2, m); // Y1 Y2 + a(X1 Z2 + X2 Z1) + 3b Z1 Z2

    let a_sq = mul_m(a, a, m);
    let v = sub_m(
        add_m(mul_m(a, t0, m), mul_m(b3, t5, m), m),
        mul_m(a_sq, t2, m),
        m,
    ); // a X1 X2 + 3b(X1 Z2 + X2 Z1) - a^2 Z1 Z2
    let w = add_m(mul_m(3, t0, m), mul_m(a, t2, m), m); // 3 X1 X2 + a Z1 Z2

    let x3 = sub_m(mul_m(t3, u_minus, m), mul_m(t4, v, m), m);
    let y3 = add_m(mul_m(w, v, m), mul_m(u_plus, u_minus, m), m);
    let z3 = add_m(mul_m(t4, u_plus, m), mul_m(t3, w, m), m);

    normalize_p2(ProjP2 { x: x3, y: y3, z: z3 }, p, m)
}

/// Negation `-[X : Y : Z] = [X : -Y : Z]` in `Ẽ(ℤ/p²ℤ)`.
#[cfg(test)]
pub fn ec_neg_p2(pt: ProjP2, p: u128, p2: u128) -> ProjP2 {
    normalize_p2(
        ProjP2 {
            x: pt.x,
            y: sub_m(0, pt.y % p2, p2),
            z: pt.z,
        },
        p,
        p2,
    )
}

/// Exact scalar multiplication `k · P` in `Ẽ(ℤ/p²ℤ)`.
pub fn ec_smul_p2(mut k: u64, mut base: ProjP2, a: u128, b_lift: u128, p: u128, p2: u128) -> ProjP2 {
    let mut acc = ProjP2::IDENTITY;
    while k > 0 {
        if k & 1 == 1 {
            acc = ec_add_p2(acc, base, a, b_lift, p, p2);
        }
        base = ec_add_p2(base, base, a, b_lift, p, p2);
        k >>= 1;
    }
    acc
}

/// Hensel lift of an affine point `(x, y) ∈ E(𝔽_p)` (`y != 0`) to `Ẽ(ℤ/p²ℤ)`
/// with `x̃ = x + x_shift * p` and unique `ỹ ≡ y (mod p)` on `y² = x³ + a x + b̃ (mod p²)`.
pub fn hensel_lift(
    x: u64,
    y: u64,
    x_shift: u64,
    a: u128,
    b_lift: u128,
    p: u128,
    p2: u128,
) -> ProjP2 {
    assert!(y % (p as u64) != 0, "cannot Hensel-lift 2-torsion point y=0");
    let x_tilde = ((x as u128) + (x_shift as u128 % p) * p) % p2;
    let y0 = (y as u128) % p;
    let rhs = add_m(
        add_m(
            mul_m(mul_m(x_tilde, x_tilde, p2), x_tilde, p2),
            mul_m(a, x_tilde, p2),
            p2,
        ),
        b_lift % p2,
        p2,
    );
    let y0_sq = mul_m(y0, y0, p2);
    let diff = sub_m(rhs, y0_sq, p2);
    assert_eq!(diff % p, 0, "base point ({x}, {y}) not on E(F_p)");
    let d = (diff / p) % p;
    let inv_2y = inv_mod_p((2 * y0) % p, p);
    let k = (d * inv_2y) % p;
    let y_tilde = (y0 + k * p) % p2;
    let pt = ProjP2 {
        x: x_tilde,
        y: y_tilde,
        z: 1,
    };
    debug_assert!(is_on_curve_p2(pt, a, b_lift, p, p2));
    pt
}

/// Exact formal-group logarithm `ψ(Q̃) = ((-X · Y⁻¹) mod p²) / p ∈ 𝔽_p` for `Q̃ ∈ Ẽ₁(ℤ/p²ℤ)`.
/// Returns `None` if `Q̃ ∉ Ẽ₁(ℤ/p²ℤ)` (i.e. `Z % p != 0`).
pub fn formal_log_p2(q: ProjP2, p: u128, p2: u128) -> Option<u64> {
    if q.z % p != 0 {
        return None;
    }
    assert!(q.y % p != 0, "formal_log_p2: Y must be a unit mod p");
    let neg_x = sub_m(0, q.x % p2, p2);
    let y_inv = inv_mod_p2(q.y, p, p2);
    let ratio = mul_m(neg_x, y_inv, p2);
    assert_eq!(ratio % p, 0, "formal_log_p2: -X/Y must be a multiple of p");
    Some((ratio / p) as u64)
}

// ---------------------------------------------------------------------------
// Statistical & Walsh–Hadamard Leakage Metrics for `f: {1..n-1} -> F_p`
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct LeakageStats {
    pub pearson_abs: f64,
    pub mi_lsb: f64,
    pub mi_msb: f64,
    pub mi_bin8: f64,
    pub wht_cov: f64,
    pub wht_cov_norm: f64,
    pub smart_ratio_acc: f64,
    pub hom_pair_rate: f64,
    pub odd_sym_rate: f64,
    pub distinct_vals: usize,
}

#[derive(Clone, Debug)]
pub struct MeanStd {
    pub mean: f64,
    pub std: f64,
}

#[derive(Clone, Debug)]
pub struct BaselineSummary {
    pub pearson_abs: MeanStd,
    pub mi_lsb: MeanStd,
    pub mi_msb: MeanStd,
    pub mi_bin8: MeanStd,
    pub wht_cov: MeanStd,
}

fn mean_std(vals: &[f64]) -> MeanStd {
    if vals.is_empty() {
        return MeanStd { mean: 0.0, std: 0.0 };
    }
    let m = vals.iter().sum::<f64>() / (vals.len() as f64);
    let v = vals.iter().map(|&x| (x - m) * (x - m)).sum::<f64>() / (vals.len() as f64);
    MeanStd {
        mean: m,
        std: v.sqrt(),
    }
}

fn bit_len_u64(v: u64) -> usize {
    if v == 0 {
        0
    } else {
        (64 - v.leading_zeros()) as usize
    }
}

/// Exact debiased Walsh–Hadamard cross-covariance
/// `max_{α != 0, β != 0} |E[(-1)^{<α, k> ^ <β, f(k)>}] - E[(-1)^{<α, k>}] E[(-1)^{<β, f(k)>}]|`.
fn exact_wht_cross_cov(vals: &[u64], n: u64, p: u64) -> f64 {
    let m = (n - 1) as usize;
    debug_assert_eq!(vals.len(), n as usize);
    let b_k = bit_len_u64(n - 1).max(1);
    let b_v = bit_len_u64(p - 1).max(1);
    let sz_k = 1usize << b_k;
    let sz_v = 1usize << b_v;
    let total_sz = sz_k * sz_v;

    // 2D Walsh–Hadamard transform over (k, v) packed as (k << b_v) | v.
    let mut table = vec![0i64; total_sz];
    for k in 1..=(m) {
        let v = vals[k] as usize;
        table[(k << b_v) | v] += 1;
    }
    fwht_i64(&mut table);

    let mf = m as f64;
    let mut max_cov = 0.0f64;
    for alpha in 1..sz_k {
        let e_alpha = (table[alpha << b_v] as f64) / mf;
        let row_off = alpha << b_v;
        for beta in 1..sz_v {
            let e_beta = (table[beta] as f64) / mf;
            let e_joint = (table[row_off | beta] as f64) / mf;
            let cov = (e_joint - e_alpha * e_beta).abs();
            if cov > max_cov {
                max_cov = cov;
            }
        }
    }
    max_cov
}

/// Compute exact correlation, MI, WHT, homomorphism rate, and Smart-ratio recovery
/// for a map `vals[k] ∈ 𝔽_p` indexed by `k = 1..n-1` (`vals[0]` unused).
fn evaluate_leakage(vals: &[u64], n: u64, p: u64, compute_hom_pairs: bool) -> LeakageStats {
    let m = (n - 1) as usize;
    let mf = m as f64;

    // Pearson |r(vals[k], k)|
    let mean_k = (1..=m).map(|k| k as f64).sum::<f64>() / mf;
    let mean_v = (1..=m).map(|k| vals[k] as f64).sum::<f64>() / mf;
    let mut num = 0.0f64;
    let mut den_k = 0.0f64;
    let mut den_v = 0.0f64;
    for k in 1..=m {
        let dk = (k as f64) - mean_k;
        let dv = (vals[k] as f64) - mean_v;
        num += dk * dv;
        den_k += dk * dk;
        den_v += dv * dv;
    }
    let pearson_abs = if den_k > 0.0 && den_v > 0.0 {
        (num / (den_k * den_v).sqrt()).abs()
    } else {
        0.0
    };

    // LSB MI, MSB half-split MI, 8-bin quantile/uniform MI
    let mut j_lsb = [0u64; 4];
    let mut j_msb = [0u64; 4];
    let mut j_bin8 = [0u64; 64];
    let half_n = n / 2;
    let half_p = p / 2;
    let mut odd_ok = 0usize;
    let mut distinct = HashSet::with_capacity(m);

    for k in 1..=m {
        let v = vals[k];
        distinct.insert(v);
        if (v + vals[m + 1 - k]) % p == 0 {
            odd_ok += 1;
        }
        let kl = k & 1;
        let vl = (v & 1) as usize;
        j_lsb[kl * 2 + vl] += 1;

        let km = usize::from((k as u64) > half_n);
        let vm = usize::from(v > half_p);
        j_msb[km * 2 + vm] += 1;

        let kb = (((k as u64 - 1) * 8) / (m as u64)).min(7) as usize;
        let vb = ((v * 8) / p).min(7) as usize;
        j_bin8[kb * 8 + vb] += 1;
    }

    let mi_lsb = mutual_info_bits(&j_lsb, 2, 2);
    let mi_msb = mutual_info_bits(&j_msb, 2, 2);
    let mi_bin8 = mutual_info_bits(&j_bin8, 8, 8);
    let wht_cov = exact_wht_cross_cov(vals, n, p);
    let wht_cov_norm = wht_cov * mf.sqrt();

    // Smart-style ratio recovery: pick base k0 = 1 if vals[1] != 0, else first nonzero
    let smart_ratio_acc = if let Some(k0) = (1..=m).find(|&k| vals[k] != 0) {
        let inv_v0 = inv_mod_p(vals[k0] as u128, p as u128) as u64;
        let mut hits = 0usize;
        for k in 1..=m {
            let k_hat = ((vals[k] as u128 * inv_v0 as u128 * k0 as u128) % (p as u128)) as u64;
            if k_hat == (k as u64 % p) {
                hits += 1;
            }
        }
        (hits as f64) / mf
    } else {
        0.0
    };

    // Exact homomorphism fraction over all non-canceling pairs (j, k) with j + k != n
    let hom_pair_rate = if compute_hom_pairs {
        let mut total_pairs = 0u64;
        let mut hom_hits = 0u64;
        let nu = n as usize;
        for j in 1..=m {
            let vj = vals[j];
            for k in 1..=m {
                let s = (j + k) % nu;
                if s == 0 {
                    continue;
                }
                total_pairs += 1;
                if (vj + vals[k]) % p == vals[s] {
                    hom_hits += 1;
                }
            }
        }
        (hom_hits as f64) / (total_pairs as f64)
    } else {
        0.0
    };

    LeakageStats {
        pearson_abs,
        mi_lsb,
        mi_msb,
        mi_bin8,
        wht_cov,
        wht_cov_norm,
        smart_ratio_acc,
        hom_pair_rate,
        odd_sym_rate: (odd_ok as f64) / mf,
        distinct_vals: distinct.len(),
    }
}

fn evaluate_random_baselines(
    n: u64,
    p: u64,
    seeds: usize,
    seed_salt: u64,
) -> (BaselineSummary, BaselineSummary) {
    let m = (n - 1) as usize;
    let mut r_pearson = Vec::with_capacity(seeds);
    let mut r_lsb = Vec::with_capacity(seeds);
    let mut r_msb = Vec::with_capacity(seeds);
    let mut r_bin8 = Vec::with_capacity(seeds);
    let mut r_wht = Vec::with_capacity(seeds);

    let mut o_pearson = Vec::with_capacity(seeds);
    let mut o_lsb = Vec::with_capacity(seeds);
    let mut o_msb = Vec::with_capacity(seeds);
    let mut o_bin8 = Vec::with_capacity(seeds);
    let mut o_wht = Vec::with_capacity(seeds);

    for s in 0..seeds {
        // Unstructured random map {1..n-1} -> F_p
        let mut rng = SplitMix64::new(0xA5A5_1111_u64 ^ seed_salt ^ ((s as u64) << 17));
        let mut v_rand = vec![0u64; n as usize];
        for k in 1..=m {
            v_rand[k] = rng.next_u64_mod(p);
        }
        let st = evaluate_leakage(&v_rand, n, p, false);
        r_pearson.push(st.pearson_abs);
        r_lsb.push(st.mi_lsb);
        r_msb.push(st.mi_msb);
        r_bin8.push(st.mi_bin8);
        r_wht.push(st.wht_cov);

        // Odd-symmetric random map f(n-k) = (-f(k)) mod p
        let mut rng_o = SplitMix64::new(0x5A5A_2222_u64 ^ seed_salt ^ ((s as u64) << 17));
        let mut v_odd = vec![0u64; n as usize];
        let half = m / 2;
        for k in 1..=half {
            let v = rng_o.next_u64_mod(p);
            v_odd[k] = v;
            v_odd[m + 1 - k] = if v == 0 { 0 } else { p - v };
        }
        let st_o = evaluate_leakage(&v_odd, n, p, false);
        o_pearson.push(st_o.pearson_abs);
        o_lsb.push(st_o.mi_lsb);
        o_msb.push(st_o.mi_msb);
        o_bin8.push(st_o.mi_bin8);
        o_wht.push(st_o.wht_cov);
    }

    (
        BaselineSummary {
            pearson_abs: mean_std(&r_pearson),
            mi_lsb: mean_std(&r_lsb),
            mi_msb: mean_std(&r_msb),
            mi_bin8: mean_std(&r_bin8),
            wht_cov: mean_std(&r_wht),
        },
        BaselineSummary {
            pearson_abs: mean_std(&o_pearson),
            mi_lsb: mean_std(&o_lsb),
            mi_msb: mean_std(&o_msb),
            mi_bin8: mean_std(&o_bin8),
            wht_cov: mean_std(&o_wht),
        },
    )
}

// ---------------------------------------------------------------------------
// Per-Curve Evaluation: Anomalous (`n = p`) and Prime-Order (`n ≠ p`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct AnomalousCurveResult {
    pub bitwidth: usize,
    pub eq_label: String,
    pub p: u64,
    pub a: u64,
    pub n: u64,
    pub total_lifts: u64,
    /// Canonical lift count when varying ONLY `b̃ = b + s*p` (with `ã = a`).
    /// For `j = 0` (`a = 0`), ALL `p` lifts keep `j(Ẽ) = 0` (Deuring canonical CM lift)!
    pub b_canonical_lift_count: u64,
    /// Canonical lift count when varying `ã = a + c*p` (with `b̃ = b`).
    /// Always EXACTLY `1` out of `p` (`c = 0` for `j = 0`), leaving `p - 1` attackable lifts!
    pub a_canonical_lift_count: u64,
    pub a_canonical_shifts: Vec<u64>,
    pub default_lift_is_canonical: bool,
    pub used_a_shift: u64,
    pub used_b_shift: u64,
    pub psi_pg: u64,
    pub formal_group_land_count: usize,
    pub exact_recovered_count: usize,
    pub total_points: usize,
    pub lift_invariance_verified: bool,
    pub canonical_zero_signal_verified: bool,
    pub stats: LeakageStats,
}

#[derive(Clone, Debug)]
pub struct PrimeCurveResult {
    pub bitwidth: usize,
    pub eq_label: String,
    pub p: u64,
    pub n: u64,
    pub trace_t: i64,
    pub total_lifts: u64,
    /// Number of `b̃ = b + s*p` lifts where `p·G̃` has exact order `n` (expect `p/p`).
    pub b_split_verified_lifts: u64,
    /// Number of `ã = a + c*p` lifts where `p·G̃` has exact order `n` (expect `p/p`).
    pub a_split_verified_lifts: u64,
    /// Number of `ã = a + c*p` lifts where naive `n·G̃ == O`.
    pub accidental_zero_ng_lifts: u64,
    /// Points `P != O` where `p·P̃` lands in `Ẽ₁` (expect `0` out of `n-1`!).
    pub p_smul_in_formal_group_count: usize,
    /// Points `P != O` where `n·P̃` lands in `Ẽ₁` (expect `n-1` out of `n-1`!).
    pub n_smul_in_formal_group_count: usize,
    /// Canonical lift `P̃_can = (p⁻¹ mod n)·(p·P̃)` checks:
    pub canonical_mod_p_match_count: usize,
    pub canonical_n_zero_count: usize,
    pub canonical_hom_match_count: usize,
    /// Under varying `x_shift ∈ 0..p` for fixed `P = G`, how many distinct `ψ(n·P̃) ∈ 𝔽_p` appear (expect `p`!).
    pub lift_perturbation_image_size: usize,
    pub total_points: usize,
    /// Naive Hensel-lift defect `δ(P) = ψ(n·P̃)` on default lift `(ã = a, b̃ = b)`:
    pub defect_stats: LeakageStats,
    /// Naive Hensel-lift defect `δ_noncm(P) = ψ(n·P̃)` on non-CM lift `(ã = a + p, b̃ = b)`:
    pub defect_noncm_stats: LeakageStats,
    pub rand_map_baseline: BaselineSummary,
    pub rand_odd_baseline: BaselineSummary,
}

#[derive(Clone, Debug)]
pub struct PadicEraserReport {
    pub elapsed_ms: f64,
    pub threads: usize,
    pub rand_seeds: usize,
    pub anomalous: Vec<AnomalousCurveResult>,
    pub prime: Vec<PrimeCurveResult>,
}

fn evaluate_anomalous_curve(curve: &ToyCurve) -> AnomalousCurveResult {
    let p = curve.p as u128;
    let p2 = p * p;
    let a0 = curve.a as u128;
    let b0 = curve.c as u128;
    let (gx, gy) = curve.generator;
    let total_points = (curve.n - 1) as usize;

    // 1a. Scan all p b̃-lifts (ã = a, b̃ = b + s*p mod p²).
    //     For j = 0 (a = 0), keeping ã = 0 preserves CM by Z[ω], making ALL p lifts canonical!
    //     For j != 0 (a != 0, e.g. b = 8), exactly 1 of p lifts is canonical!
    let mut b_canonical_count = 0u64;
    for s in 0..curve.p {
        let b_lift = (b0 + (s as u128) * p) % p2;
        let g_tilde = hensel_lift(gx, gy, 0, a0, b_lift, p, p2);
        let pg = ec_smul_p2(curve.p, g_tilde, a0, b_lift, p, p2);
        let psi_g = formal_log_p2(pg, p, p2)
            .expect("anomalous curve: p*G_tilde MUST land in formal group E_1");
        if psi_g == 0 {
            b_canonical_count += 1;
        }
    }

    // 1b. Scan all p ã-lifts (ã = a + c*p mod p², b̃ = b).
    //     Breaks j = 0 CM for all c != 0 (mod p): ALWAYS exactly 1 canonical lift out of p!
    let mut a_canonical_shifts = Vec::new();
    let mut first_non_canonical: Option<(u64, u64)> = None;
    for c in 0..curve.p {
        let a_lift = (a0 + (c as u128) * p) % p2;
        let g_tilde = hensel_lift(gx, gy, 0, a_lift, b0, p, p2);
        let pg = ec_smul_p2(curve.p, g_tilde, a_lift, b0, p, p2);
        let psi_g = formal_log_p2(pg, p, p2)
            .expect("anomalous curve: p*G_tilde MUST land in formal group E_1");
        if psi_g == 0 {
            a_canonical_shifts.push(c);
        } else if first_non_canonical.is_none() {
            first_non_canonical = Some((c, psi_g));
        }
    }

    let default_lift_is_canonical = a_canonical_shifts.contains(&0);
    let (used_a_shift, psi_pg) =
        first_non_canonical.expect("anomalous curve must have non-canonical a-lifts");
    let used_b_shift = 0u64;
    let a_used = (a0 + (used_a_shift as u128) * p) % p2;
    let b_used = b0;
    let inv_psi_pg = inv_mod_p(psi_pg as u128, p) as u64;

    // 2. Run Smart's exact attack on EVERY non-identity point P_k = k*G.
    let mut formal_land = 0usize;
    let mut recovered = 0usize;
    let mut psi_vals = vec![0u64; curve.n as usize];
    for k in 1..=(total_points) {
        let (px, py) = curve.points[k].unwrap();
        let p_tilde = hensel_lift(px, py, 0, a_used, b_used, p, p2);
        let pp = ec_smul_p2(curve.p, p_tilde, a_used, b_used, p, p2);
        if let Some(psi_p) = formal_log_p2(pp, p, p2) {
            formal_land += 1;
            psi_vals[k] = psi_p;
            let k_hat = ((psi_p as u128 * inv_psi_pg as u128) % p) as u64;
            if k_hat == (k as u64) {
                recovered += 1;
            }
        }
    }

    // 3. Verify lift-invariance: perturbing x̃ = x + r*p leaves ψ(p*P̃) unchanged for all r.
    let mut lift_invariance_verified = true;
    for r in 0..curve.p.min(32) {
        let g_pert = hensel_lift(gx, gy, r, a_used, b_used, p, p2);
        let pg_pert = ec_smul_p2(curve.p, g_pert, a_used, b_used, p, p2);
        let psi_pert = formal_log_p2(pg_pert, p, p2).unwrap_or(u64::MAX);
        if psi_pert != psi_pg {
            lift_invariance_verified = false;
            break;
        }
    }

    // 4. Verify canonical lift produces ψ(p*P̃) = 0 for 100% of points.
    let canonical_zero_signal_verified = if let Some(&c_can) = a_canonical_shifts.first() {
        let a_can = (a0 + (c_can as u128) * p) % p2;
        (1..=total_points).all(|k| {
            let (px, py) = curve.points[k].unwrap();
            let pt = hensel_lift(px, py, 0, a_can, b0, p, p2);
            let pp = ec_smul_p2(curve.p, pt, a_can, b0, p, p2);
            formal_log_p2(pp, p, p2) == Some(0)
        })
    } else {
        false
    };

    let stats = evaluate_leakage(&psi_vals, curve.n, curve.p, true);

    AnomalousCurveResult {
        bitwidth: curve.bitwidth,
        eq_label: curve.eq_label(),
        p: curve.p,
        a: curve.a,
        n: curve.n,
        total_lifts: curve.p,
        b_canonical_lift_count: b_canonical_count,
        a_canonical_lift_count: a_canonical_shifts.len() as u64,
        a_canonical_shifts,
        default_lift_is_canonical,
        used_a_shift,
        used_b_shift,
        psi_pg,
        formal_group_land_count: formal_land,
        exact_recovered_count: recovered,
        total_points,
        lift_invariance_verified,
        canonical_zero_signal_verified,
        stats,
    }
}

fn evaluate_prime_curve(curve: &ToyCurve, rand_seeds: usize) -> PrimeCurveResult {
    let p = curve.p as u128;
    let p2 = p * p;
    let a0 = curve.a as u128;
    let b0 = curve.c as u128;
    let (gx, gy) = curve.generator;
    let total_points = (curve.n - 1) as usize;
    let trace_t = (curve.p as i64) + 1 - (curve.n as i64);

    // 1a. Scan all p b̃-lifts (ã = a, b̃ = b + s*p) to verify Schur–Zassenhaus splitting.
    let mut b_split_verified_lifts = 0u64;
    for s in 0..curve.p {
        let b_lift = (b0 + (s as u128) * p) % p2;
        let g_tilde = hensel_lift(gx, gy, 0, a0, b_lift, p, p2);
        let ng = ec_smul_p2(curve.n, g_tilde, a0, b_lift, p, p2);
        let _ = formal_log_p2(ng, p, p2)
            .expect("prime curve: n*G_tilde MUST land in formal group E_1");
        let pg = ec_smul_p2(curve.p, g_tilde, a0, b_lift, p, p2);
        let npg = ec_smul_p2(curve.n, pg, a0, b_lift, p, p2);
        if !pg.is_identity() && !pg.in_formal_group(p) && npg.is_identity() {
            b_split_verified_lifts += 1;
        }
    }

    // 1b. Scan all p ã-lifts (ã = a + c*p, b̃ = b) — breaking j=0 CM — to verify 100% split!
    let mut a_split_verified_lifts = 0u64;
    let mut accidental_zero_ng_lifts = 0u64;
    for c in 0..curve.p {
        let a_lift = (a0 + (c as u128) * p) % p2;
        let g_tilde = hensel_lift(gx, gy, 0, a_lift, b0, p, p2);
        let ng = ec_smul_p2(curve.n, g_tilde, a_lift, b0, p, p2);
        let ng_psi = formal_log_p2(ng, p, p2)
            .expect("prime curve: n*G_tilde MUST land in formal group E_1");
        if ng_psi == 0 {
            accidental_zero_ng_lifts += 1;
        }
        let pg = ec_smul_p2(curve.p, g_tilde, a_lift, b0, p, p2);
        let npg = ec_smul_p2(curve.n, pg, a_lift, b0, p, p2);
        if !pg.is_identity() && !pg.in_formal_group(p) && npg.is_identity() {
            a_split_verified_lifts += 1;
        }
    }

    // 2. Test every non-identity point P_k = k*G on BOTH default lift (a0, b0) AND non-CM lift (a0+p, b0):
    let p_inv_n = inv_mod_general(curve.p % curve.n, curve.n);
    let a_noncm = (a0 + p) % p2;
    let g_tilde0 = hensel_lift(gx, gy, 0, a0, b0, p, p2);
    let g_can = ec_smul_p2(
        p_inv_n,
        ec_smul_p2(curve.p, g_tilde0, a0, b0, p, p2),
        a0,
        b0,
        p,
        p2,
    );

    let mut p_smul_in_fg = 0usize;
    let mut n_smul_in_fg = 0usize;
    let mut can_mod_p_ok = 0usize;
    let mut can_n_zero_ok = 0usize;
    let mut can_hom_ok = 0usize;
    let mut delta_vals = vec![0u64; curve.n as usize];
    let mut delta_noncm_vals = vec![0u64; curve.n as usize];

    let mut cur_k_gcan = ProjP2::IDENTITY;
    for k in 1..=(total_points) {
        cur_k_gcan = ec_add_p2(cur_k_gcan, g_can, a0, b0, p, p2);
        let (px, py) = curve.points[k].unwrap();
        let p_tilde = hensel_lift(px, py, 0, a0, b0, p, p2);

        let pp = ec_smul_p2(curve.p, p_tilde, a0, b0, p, p2);
        if pp.in_formal_group(p) {
            p_smul_in_fg += 1;
        }

        let np = ec_smul_p2(curve.n, p_tilde, a0, b0, p, p2);
        if let Some(psi_np) = formal_log_p2(np, p, p2) {
            n_smul_in_fg += 1;
            delta_vals[k] = psi_np;
        }

        // Also compute naive defect on non-CM lift (ã = a + p, b̃ = b)
        let p_tilde_ncm = hensel_lift(px, py, 0, a_noncm, b0, p, p2);
        let np_ncm = ec_smul_p2(curve.n, p_tilde_ncm, a_noncm, b0, p, p2);
        delta_noncm_vals[k] = formal_log_p2(np_ncm, p, p2)
            .expect("prime non-CM: n*P_tilde must land in E_1");

        let p_can = ec_smul_p2(p_inv_n, pp, a0, b0, p, p2);
        if p_can.z == 1 && (p_can.x % p) as u64 == px && (p_can.y % p) as u64 == py {
            can_mod_p_ok += 1;
        }
        let n_pcan = ec_smul_p2(curve.n, p_can, a0, b0, p, p2);
        if n_pcan.is_identity() && formal_log_p2(n_pcan, p, p2) == Some(0) {
            can_n_zero_ok += 1;
        }
        if p_can == cur_k_gcan {
            can_hom_ok += 1;
        }
    }

    // 3. Lift-perturbation arbitrariness: varying x̃_G = gx + r*p over r ∈ 0..p
    //    sweeps ψ(n * G̃_r) across ALL p elements of F_p!
    let mut pert_imgs = HashSet::with_capacity(curve.p as usize);
    for r in 0..curve.p {
        let g_pert = hensel_lift(gx, gy, r, a_noncm, b0, p, p2);
        let ng_pert = ec_smul_p2(curve.n, g_pert, a_noncm, b0, p, p2);
        if let Some(psi_v) = formal_log_p2(ng_pert, p, p2) {
            pert_imgs.insert(psi_v);
        }
    }

    // 4. Statistical honesty check on naive Hensel-lift defect δ(P) = ψ(n*P̃) vs D(P).
    let defect_stats = evaluate_leakage(&delta_vals, curve.n, curve.p, true);
    let defect_noncm_stats = evaluate_leakage(&delta_noncm_vals, curve.n, curve.p, true);
    let (rand_map_baseline, rand_odd_baseline) = evaluate_random_baselines(
        curve.n,
        curve.p,
        rand_seeds,
        (curve.p << 32) ^ curve.n,
    );

    PrimeCurveResult {
        bitwidth: curve.bitwidth,
        eq_label: curve.eq_label(),
        p: curve.p,
        n: curve.n,
        trace_t,
        total_lifts: curve.p,
        b_split_verified_lifts,
        a_split_verified_lifts,
        accidental_zero_ng_lifts,
        p_smul_in_formal_group_count: p_smul_in_fg,
        n_smul_in_formal_group_count: n_smul_in_fg,
        canonical_mod_p_match_count: can_mod_p_ok,
        canonical_n_zero_count: can_n_zero_ok,
        canonical_hom_match_count: can_hom_ok,
        lift_perturbation_image_size: pert_imgs.len(),
        total_points,
        defect_stats,
        defect_noncm_stats,
        rand_map_baseline,
        rand_odd_baseline,
    }
}

// ---------------------------------------------------------------------------
// Parallel Driver, Reporting & JSON Export
// ---------------------------------------------------------------------------

pub fn run_padic_eraser(cfg: &PadicEraserConfig) -> PadicEraserReport {
    let t0 = Instant::now();
    let bs: Vec<usize> = (cfg.min_b..=cfg.max_b).collect();
    let prime_curves: Vec<ToyCurve> = bs.iter().map(|&b| discover_prime_glv_curve(b)).collect();
    let anom_curves: Vec<ToyCurve> = bs.iter().map(|&b| discover_anomalous_curve(b)).collect();

    // Run all anomalous & prime evaluations concurrently using std::thread::scope!
    let mut anom_results: Vec<Option<AnomalousCurveResult>> = vec![None; anom_curves.len()];
    let mut prime_results: Vec<Option<PrimeCurveResult>> = vec![None; prime_curves.len()];

    std::thread::scope(|s| {
        let mut a_handles = Vec::with_capacity(anom_curves.len());
        for c in &anom_curves {
            a_handles.push(s.spawn(move || evaluate_anomalous_curve(c)));
        }
        let mut p_handles = Vec::with_capacity(prime_curves.len());
        let rand_seeds = cfg.rand_seeds;
        for c in &prime_curves {
            p_handles.push(s.spawn(move || evaluate_prime_curve(c, rand_seeds)));
        }
        for (i, h) in a_handles.into_iter().enumerate() {
            anom_results[i] = Some(h.join().expect("anomalous worker panicked"));
        }
        for (i, h) in p_handles.into_iter().enumerate() {
            prime_results[i] = Some(h.join().expect("prime worker panicked"));
        }
    });

    let report = PadicEraserReport {
        elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
        threads: cfg.threads,
        rand_seeds: cfg.rand_seeds,
        anomalous: anom_results.into_iter().map(Option::unwrap).collect(),
        prime: prime_results.into_iter().map(Option::unwrap).collect(),
    };

    if let Some(ref path) = cfg.out_path {
        write_padic_json(&report, path);
    }

    report
}

pub fn print_padic_eraser_report(rep: &PadicEraserReport) {
    println!("====================================================================================================");
    println!(
        "  padic-eraser — Sketch 05 (p-adic Two-Clock Law)  [{:.1} ms, {} threads, {} rand seeds]",
        rep.elapsed_ms, rep.threads, rep.rand_seeds
    );
    println!("====================================================================================================");
    println!();
    println!("--- PART A: Anomalous Controls (n = p, Smart's Attack over Z/p^2Z) ---");
    println!(
        "{:<3} | {:<28} | {:>4} | {:>9} | {:>9} | {:>14} | {:>8} | {:>7} | {:>7} | {:>7}",
        "b", "Curve", "p=n", "b-CanLift", "a-CanLift", "SmartRecov", "HomRate", "LiftInv", "CanZero", "WHT_cov"
    );
    println!("{}", "-".repeat(118));
    for a in &rep.anomalous {
        let pct = 100.0 * (a.exact_recovered_count as f64) / (a.total_points as f64);
        println!(
            "{:<3} | {:<28} | {:>4} | {:>4}/{:<4} | {:>4}/{:<4} | {:>3}/{:<3} ({:>5.1}%) | {:>7.2}% | {:>7} | {:>7} | {:>7.4}",
            a.bitwidth,
            a.eq_label,
            a.p,
            a.b_canonical_lift_count,
            a.total_lifts,
            a.a_canonical_lift_count,
            a.total_lifts,
            a.exact_recovered_count,
            a.total_points,
            pct,
            a.stats.hom_pair_rate * 100.0,
            if a.lift_invariance_verified { "YES" } else { "NO" },
            if a.canonical_zero_signal_verified { "YES" } else { "NO" },
            a.stats.wht_cov
        );
    }

    println!();
    println!("--- PART B: Prime-Order GLV Curves (n != p, Schur-Zassenhaus Split Z/pZ x Z/nZ) ---");
    println!(
        "{:<3} | {:<26} | {:>4} | {:>4} | {:>4} | {:>9} | {:>9} | {:>7} | {:>9} | {:>9} | {:>9}",
        "b", "Curve", "p", "n", "t", "b-Split", "a-Split", "p*P∈E1", "CanZero", "CanHom", "PertImg"
    );
    println!("{}", "-".repeat(120));
    for r in &rep.prime {
        println!(
            "{:<3} | {:<26} | {:>4} | {:>4} | {:>4} | {:>4}/{:<4} | {:>4}/{:<4} | {:>3}/{:<3} | {:>4}/{:<4} | {:>4}/{:<4} | {:>4}/{:<4}",
            r.bitwidth,
            r.eq_label,
            r.p,
            r.n,
            r.trace_t,
            r.b_split_verified_lifts,
            r.total_lifts,
            r.a_split_verified_lifts,
            r.total_lifts,
            r.p_smul_in_formal_group_count,
            r.total_points,
            r.canonical_n_zero_count,
            r.total_points,
            r.canonical_hom_match_count,
            r.total_points,
            r.lift_perturbation_image_size,
            r.p
        );
    }

    println!();
    println!("--- PART C: Naive Hensel-Lift Defect delta(P) = psi(n*P_tilde) (Default CM & Non-CM a+p) vs. Baselines ---");
    println!(
        "{:<3} | {:>7} | {:>7} | {:>7} | {:>15} | {:>15} | {:>17} | {:>8} | {:>8} | {:>17}",
        "b", "OddSym", "Hom%", "Recov%", "WHT(def/norm)", "WHT(nonCM)", "WHT(RandOdd)", "MI8(def)", "MI8(nCM)", "MI8(RandOdd)"
    );
    println!("{}", "-".repeat(134));
    for r in &rep.prime {
        println!(
            "{:<3} | {:>6.1}% | {:>6.2}% | {:>6.2}% | {:>6.4} ({:>5.2}) | {:>15.4} | {:>7.4} ± {:<7.4} | {:>8.4} | {:>8.4} | {:>7.4} ± {:<7.4}",
            r.bitwidth,
            r.defect_stats.odd_sym_rate * 100.0,
            r.defect_stats.hom_pair_rate * 100.0,
            r.defect_stats.smart_ratio_acc * 100.0,
            r.defect_stats.wht_cov,
            r.defect_stats.wht_cov_norm,
            r.defect_noncm_stats.wht_cov,
            r.rand_odd_baseline.wht_cov.mean,
            r.rand_odd_baseline.wht_cov.std,
            r.defect_stats.mi_bin8,
            r.defect_noncm_stats.mi_bin8,
            r.rand_odd_baseline.mi_bin8.mean,
            r.rand_odd_baseline.mi_bin8.std,
        );
    }

    println!();
    println!("--- PART D: Detail (Pearson |r|, LSB MI, MSB MI) for Naive Defect vs. RandOdd & RandMap ---");
    println!(
        "{:<3} | {:>7} | {:>17} | {:>8} | {:>17} | {:>8} | {:>17} | {:>17} | {:>9}",
        "b", "|r|", "|r| (RandOdd)", "MI_lsb", "MI_lsb (RandOdd)", "MI_msb", "MI_msb (RandOdd)", "MI8 (RandMap)", "Distinct"
    );
    println!("{}", "-".repeat(130));
    for r in &rep.prime {
        println!(
            "{:<3} | {:>7.4} | {:>7.4} ± {:<7.4} | {:>8.5} | {:>7.5} ± {:<7.5} | {:>8.5} | {:>7.5} ± {:<7.5} | {:>7.4} ± {:<7.4} | {:>4}/{:<4}",
            r.bitwidth,
            r.defect_stats.pearson_abs,
            r.rand_odd_baseline.pearson_abs.mean,
            r.rand_odd_baseline.pearson_abs.std,
            r.defect_stats.mi_lsb,
            r.rand_odd_baseline.mi_lsb.mean,
            r.rand_odd_baseline.mi_lsb.std,
            r.defect_stats.mi_msb,
            r.rand_odd_baseline.mi_msb.mean,
            r.rand_odd_baseline.mi_msb.std,
            r.rand_map_baseline.mi_bin8.mean,
            r.rand_map_baseline.mi_bin8.std,
            r.defect_stats.distinct_vals,
            r.p
        );
    }
}

fn json_escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

fn write_padic_json(rep: &PadicEraserReport, path: &str) {
    if let Some(parent) = Path::new(path).parent() {
        let _ = fs::create_dir_all(parent);
    }
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!("  \"elapsed_ms\": {:.3},\n", rep.elapsed_ms));
    out.push_str(&format!("  \"threads\": {},\n", rep.threads));
    out.push_str(&format!("  \"rand_seeds\": {},\n", rep.rand_seeds));

    out.push_str("  \"anomalous\": [\n");
    for (i, a) in rep.anomalous.iter().enumerate() {
        let comma = if i + 1 < rep.anomalous.len() { "," } else { "" };
        out.push_str(&format!(
            "    {{\"b\": {}, \"eq\": \"{}\", \"p\": {}, \"a\": {}, \"n\": {}, \"b_canonical_lifts\": {}, \"a_canonical_lifts\": {}, \"total_lifts\": {}, \"a_canonical_shifts\": {:?}, \"default_canonical\": {}, \"used_a_shift\": {}, \"used_b_shift\": {}, \"psi_pg\": {}, \"formal_group_land\": {}, \"recovered\": {}, \"total_points\": {}, \"hom_pair_rate\": {:.6}, \"lift_invariant\": {}, \"canonical_zero\": {}, \"wht_cov\": {:.6}, \"wht_cov_norm\": {:.4}, \"mi_bin8\": {:.6}}}{}\n",
            a.bitwidth,
            json_escape(&a.eq_label),
            a.p,
            a.a,
            a.n,
            a.b_canonical_lift_count,
            a.a_canonical_lift_count,
            a.total_lifts,
            a.a_canonical_shifts,
            a.default_lift_is_canonical,
            a.used_a_shift,
            a.used_b_shift,
            a.psi_pg,
            a.formal_group_land_count,
            a.exact_recovered_count,
            a.total_points,
            a.stats.hom_pair_rate,
            a.lift_invariance_verified,
            a.canonical_zero_signal_verified,
            a.stats.wht_cov,
            a.stats.wht_cov_norm,
            a.stats.mi_bin8,
            comma
        ));
    }
    out.push_str("  ],\n");

    out.push_str("  \"prime\": [\n");
    for (i, r) in rep.prime.iter().enumerate() {
        let comma = if i + 1 < rep.prime.len() { "," } else { "" };
        out.push_str(&format!(
            "    {{\"b\": {}, \"eq\": \"{}\", \"p\": {}, \"n\": {}, \"t\": {}, \"b_split_verified\": {}, \"a_split_verified\": {}, \"total_lifts\": {}, \"accidental_zero_ng_lifts\": {}, \"p_smul_in_fg\": {}, \"n_smul_in_fg\": {}, \"canonical_mod_p_ok\": {}, \"canonical_n_zero_ok\": {}, \"canonical_hom_ok\": {}, \"lift_pert_image\": {}, \"total_points\": {}, \"defect_odd_sym\": {:.6}, \"defect_hom_rate\": {:.6}, \"defect_smart_acc\": {:.6}, \"defect_pearson\": {:.6}, \"defect_mi_lsb\": {:.6}, \"defect_mi_msb\": {:.6}, \"defect_mi_bin8\": {:.6}, \"defect_wht_cov\": {:.6}, \"defect_wht_norm\": {:.4}, \"defect_noncm_wht_cov\": {:.6}, \"defect_noncm_mi_bin8\": {:.6}, \"defect_noncm_hom_rate\": {:.6}, \"rand_odd_wht_mean\": {:.6}, \"rand_odd_wht_std\": {:.6}, \"rand_odd_mi8_mean\": {:.6}, \"rand_odd_mi8_std\": {:.6}, \"rand_map_wht_mean\": {:.6}, \"rand_map_wht_std\": {:.6}, \"rand_map_mi8_mean\": {:.6}, \"rand_map_mi8_std\": {:.6}}}{}\n",
            r.bitwidth,
            json_escape(&r.eq_label),
            r.p,
            r.n,
            r.trace_t,
            r.b_split_verified_lifts,
            r.a_split_verified_lifts,
            r.total_lifts,
            r.accidental_zero_ng_lifts,
            r.p_smul_in_formal_group_count,
            r.n_smul_in_formal_group_count,
            r.canonical_mod_p_match_count,
            r.canonical_n_zero_count,
            r.canonical_hom_match_count,
            r.lift_perturbation_image_size,
            r.total_points,
            r.defect_stats.odd_sym_rate,
            r.defect_stats.hom_pair_rate,
            r.defect_stats.smart_ratio_acc,
            r.defect_stats.pearson_abs,
            r.defect_stats.mi_lsb,
            r.defect_stats.mi_msb,
            r.defect_stats.mi_bin8,
            r.defect_stats.wht_cov,
            r.defect_stats.wht_cov_norm,
            r.defect_noncm_stats.wht_cov,
            r.defect_noncm_stats.mi_bin8,
            r.defect_noncm_stats.hom_pair_rate,
            r.rand_odd_baseline.wht_cov.mean,
            r.rand_odd_baseline.wht_cov.std,
            r.rand_odd_baseline.mi_bin8.mean,
            r.rand_odd_baseline.mi_bin8.std,
            r.rand_map_baseline.wht_cov.mean,
            r.rand_map_baseline.wht_cov.std,
            r.rand_map_baseline.mi_bin8.mean,
            r.rand_map_baseline.mi_bin8.std,
            comma
        ));
    }
    out.push_str("  ]\n");
    out.push_str("}\n");

    if let Ok(mut f) = fs::File::create(path) {
        let _ = f.write_all(out.as_bytes());
    }
}

// ---------------------------------------------------------------------------
// Unit Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_proj_p2_group_laws_prime_and_anomalous_including_nonzero_a() {
        // Test prime curve b=6 (a=0, p=43, n=31) AND anomalous curves b=5 (a=0) & b=8 (a=1, p=251)
        let curves = [
            discover_prime_glv_curve(6),
            discover_anomalous_curve(5),
            discover_anomalous_curve(8), // a = 1, c = 48, p = 251!
        ];
        for c in &curves {
            let p = c.p as u128;
            let p2 = p * p;
            let a_lift = (c.a as u128 + 2 * p) % p2;
            let b_lift = (c.c as u128 + 3 * p) % p2;
            let (gx, gy) = c.generator;
            let g = hensel_lift(gx, gy, 0, a_lift, b_lift, p, p2);
            assert!(is_on_curve_p2(g, a_lift, b_lift, p, p2));

            // Verify additive distributivity: (u + v) * G == u * G + v * G across many pairs,
            // including u + v == n (landing in E_1) and u == v (doubling).
            let test_scalars = [0u64, 1, 2, 3, 5, c.n - 1, c.n, c.n + 1, 2 * c.n - 1];
            for &u in &test_scalars {
                let ug = ec_smul_p2(u, g, a_lift, b_lift, p, p2);
                assert!(is_on_curve_p2(ug, a_lift, b_lift, p, p2));
                // Verify negation: ug + (-ug) == O
                let neg_ug = ec_neg_p2(ug, p, p2);
                assert_eq!(
                    ec_add_p2(ug, neg_ug, a_lift, b_lift, p, p2),
                    ProjP2::IDENTITY
                );
                for &v in &test_scalars {
                    let vg = ec_smul_p2(v, g, a_lift, b_lift, p, p2);
                    let lhs = ec_smul_p2(u + v, g, a_lift, b_lift, p, p2);
                    let rhs = ec_add_p2(ug, vg, a_lift, b_lift, p, p2);
                    assert_eq!(
                        lhs, rhs,
                        "distributivity failed on {} for u={u}, v={v}",
                        c.eq_label()
                    );
                }
            }

            // Verify formal-group addition law directly: [p*t1 : 1 : 0] + [p*t2 : 1 : 0] == [p*(t1+t2) : 1 : 0]
            let q1 = ProjP2 { x: 3 * p, y: 1, z: 0 };
            let q2 = ProjP2 { x: 7 * p, y: 1, z: 0 };
            let q12 = ec_add_p2(q1, q2, a_lift, b_lift, p, p2);
            assert_eq!(q12, ProjP2 { x: ((3 + 7) % p) * p, y: 1, z: 0 });
            let l1 = formal_log_p2(q1, p, p2).unwrap();
            let l2 = formal_log_p2(q2, p, p2).unwrap();
            let l12 = formal_log_p2(q12, p, p2).unwrap();
            assert_eq!((l1 + l2) % c.p, l12);
        }
    }

    #[test]
    fn test_smarts_attack_exact_and_schur_zassenhaus_split() {
        // Anomalous b=5 (j=0, p=n=19), b=6 (j=0, p=n=61), and b=8 (j!=0, a=1, p=n=251):
        // - Exact 100% recovery via Smart's attack
        // - For j=0 (a=0): ALL p b̃-lifts are Deuring canonical, while EXACTLY 1 of p ã-lifts is canonical!
        // - For j!=0 (a=1): EXACTLY 1 of p b̃-lifts AND 1 of p ã-lifts is canonical!
        for b in [5, 6, 8] {
            let anom = discover_anomalous_curve(b);
            let res = evaluate_anomalous_curve(&anom);
            assert_eq!(res.exact_recovered_count, res.total_points);
            assert_eq!(res.a_canonical_lift_count, 1);
            if anom.a == 0 {
                assert_eq!(res.b_canonical_lift_count, anom.p);
            } else {
                assert_eq!(res.b_canonical_lift_count, 1);
            }
            assert!(res.lift_invariance_verified);
            assert!(res.canonical_zero_signal_verified);
            assert!((res.stats.hom_pair_rate - 1.0).abs() < 1e-12);
        }

        // Prime-order b=5 (p=19, n=13) and b=6 (p=43, n=31): 100% split on ALL b̃ & ã lifts,
        // 0% p-landing, 100% canonical zero, full p-size lift perturbation image.
        for b in [5, 6] {
            let prime = discover_prime_glv_curve(b);
            let res = evaluate_prime_curve(&prime, 4);
            assert_eq!(res.b_split_verified_lifts, res.total_lifts);
            assert_eq!(res.a_split_verified_lifts, res.total_lifts);
            assert_eq!(res.p_smul_in_formal_group_count, 0);
            assert_eq!(res.n_smul_in_formal_group_count, res.total_points);
            assert_eq!(res.canonical_mod_p_match_count, res.total_points);
            assert_eq!(res.canonical_n_zero_count, res.total_points);
            assert_eq!(res.canonical_hom_match_count, res.total_points);
            assert_eq!(res.lift_perturbation_image_size, prime.p as usize);
        }
    }
}
