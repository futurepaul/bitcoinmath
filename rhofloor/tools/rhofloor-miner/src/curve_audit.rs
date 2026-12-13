//! `curve-audit` — 32-Core Exact Multi-Precision Security Auditor for `j = 0` GLV Curves
//! (`secp256k1` vs `callebtc/secp384k1` vs `Roasbeef/secp384k1` Main & Alternates).
//!
//! Pure Rust `std` (zero external crates), parallelized across CPU cores via `std::thread::scope`.
//! Implements exact `U512`, `U1024`, signed `I512`/`I1024`, CIOS Montgomery arithmetic,
//! 25-round deterministic Miller–Rabin primality testing, exact `j = 0` CM norm verification
//! (`4p = t² + 3s²`), Jacobian elliptic-curve verification over `𝔽_p`, parallel factorization
//! (trial division ≤ 10⁶ + Pollard `p - 1` + Brent batched Pollard-rho), all 6 twists audit,
//! Cheon `n ± 1` smoothness audit, MOV embedding degree check, and exact 2D Gauss–Lagrange
//! GLV lattice basis reduction.

use std::cmp::Ordering;
use std::fmt;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering as AtomicOrdering};
use std::time::Instant;

// ---------------------------------------------------------------------------
// Configuration
// ---------------------------------------------------------------------------

pub struct CurveAuditConfig {
    pub threads: usize,
    pub out_path: Option<String>,
    pub trial_limit: u64,
    pub p1_b1: u64,
    pub rho_iters_per_seed: u64,
    pub rho_seeds: usize,
    pub mov_scan_limit: u64,
}

impl Default for CurveAuditConfig {
    fn default() -> Self {
        Self {
            threads: num_threads(),
            out_path: Some("out/curve_audit_report.json".to_string()),
            trial_limit: 1_000_000,
            p1_b1: 250_000,
            rho_iters_per_seed: 1_500_000,
            rho_seeds: 8,
            mov_scan_limit: 100_000,
        }
    }
}

fn num_threads() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
}

// ---------------------------------------------------------------------------
// Exact Unsigned Multi-Precision Integers: `U512` (8 limbs) & `U1024` (16 limbs)
// ---------------------------------------------------------------------------

#[derive(Copy, Clone, Eq, PartialEq, Hash, Default)]
pub struct U512(pub [u64; 8]);

#[derive(Copy, Clone, Eq, PartialEq, Hash, Default, Debug)]
pub struct U1024(pub [u64; 16]);

impl Ord for U512 {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        for i in (0..8).rev() {
            if self.0[i] != other.0[i] {
                return self.0[i].cmp(&other.0[i]);
            }
        }
        Ordering::Equal
    }
}

impl PartialOrd for U512 {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for U1024 {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        for i in (0..16).rev() {
            if self.0[i] != other.0[i] {
                return self.0[i].cmp(&other.0[i]);
            }
        }
        Ordering::Equal
    }
}

impl PartialOrd for U1024 {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Debug for U512 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_hex_compact())
    }
}

impl fmt::Display for U512 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_hex_compact())
    }
}

impl U512 {
    pub const ZERO: Self = Self([0; 8]);
    pub const ONE: Self = Self([1, 0, 0, 0, 0, 0, 0, 0]);

    #[inline]
    pub const fn from_u64(v: u64) -> Self {
        Self([v, 0, 0, 0, 0, 0, 0, 0])
    }

    pub fn from_hex(s: &str) -> Self {
        let hex = s
            .trim()
            .strip_prefix("0x")
            .or_else(|| s.trim().strip_prefix("0X"))
            .unwrap_or(s.trim());
        assert!(hex.len() <= 128, "hex too wide for U512: {hex}");
        let mut padded = [b'0'; 128];
        let start = 128 - hex.len();
        padded[start..].copy_from_slice(hex.as_bytes());
        let mut limbs = [0u64; 8];
        for i in 0..8 {
            let chunk = std::str::from_utf8(&padded[(7 - i) * 16..(8 - i) * 16]).unwrap();
            limbs[i] = u64::from_str_radix(chunk, 16).expect("invalid hex");
        }
        Self(limbs)
    }

    pub fn to_hex_compact(&self) -> String {
        if self.is_zero() {
            return "0x0".to_string();
        }
        let mut top = 7usize;
        while top > 0 && self.0[top] == 0 {
            top -= 1;
        }
        let mut s = format!("0x{:x}", self.0[top]);
        for i in (0..top).rev() {
            s.push_str(&format!("{:016x}", self.0[i]));
        }
        s
    }

    pub fn to_dec(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let mut tmp = *self;
        let mut chunks = Vec::new();
        while !tmp.is_zero() {
            let (q, r) = tmp.div_rem_u64(1_000_000_000_000_000_000);
            chunks.push(r);
            tmp = q;
        }
        let mut s = format!("{}", chunks.pop().unwrap());
        while let Some(c) = chunks.pop() {
            s.push_str(&format!("{:018}", c));
        }
        s
    }

    #[inline]
    pub const fn is_zero(&self) -> bool {
        (self.0[0]
            | self.0[1]
            | self.0[2]
            | self.0[3]
            | self.0[4]
            | self.0[5]
            | self.0[6]
            | self.0[7])
            == 0
    }

    #[inline]
    pub const fn is_one(&self) -> bool {
        self.0[0] == 1
            && (self.0[1] | self.0[2] | self.0[3] | self.0[4] | self.0[5] | self.0[6] | self.0[7])
                == 0
    }

    #[inline]
    pub const fn is_even(&self) -> bool {
        (self.0[0] & 1) == 0
    }

    #[inline]
    pub fn bit_len(&self) -> usize {
        for i in (0..8).rev() {
            if self.0[i] != 0 {
                return i * 64 + (64 - self.0[i].leading_zeros() as usize);
            }
        }
        0
    }

    #[inline]
    pub fn limb_len(&self) -> usize {
        for i in (0..8).rev() {
            if self.0[i] != 0 {
                return i + 1;
            }
        }
        0
    }

    #[inline]
    pub fn trailing_zeros(&self) -> u32 {
        for i in 0..8 {
            if self.0[i] != 0 {
                return (i as u32) * 64 + self.0[i].trailing_zeros();
            }
        }
        512
    }

    #[inline]
    pub const fn test_bit(&self, bit: usize) -> bool {
        if bit >= 512 {
            false
        } else {
            ((self.0[bit >> 6] >> (bit & 63)) & 1) != 0
        }
    }

    #[inline]
    pub fn set_bit(&mut self, bit: usize) {
        self.0[bit >> 6] |= 1u64 << (bit & 63);
    }

    #[inline]
    pub fn adc(self, rhs: Self) -> (Self, bool) {
        let mut out = [0u64; 8];
        let mut carry = 0u128;
        for i in 0..8 {
            let sum = (self.0[i] as u128) + (rhs.0[i] as u128) + carry;
            out[i] = sum as u64;
            carry = sum >> 64;
        }
        (Self(out), carry != 0)
    }

    #[inline]
    pub fn sbb(self, rhs: Self) -> (Self, bool) {
        let mut out = [0u64; 8];
        let mut borrow = 0u64;
        for i in 0..8 {
            let (d1, b1) = self.0[i].overflowing_sub(rhs.0[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            out[i] = d2;
            borrow = (b1 as u64) + (b2 as u64);
        }
        (Self(out), borrow != 0)
    }

    #[inline]
    pub fn add_checked(self, rhs: Self) -> Self {
        let (res, carry) = self.adc(rhs);
        assert!(!carry, "U512::add_checked overflow");
        res
    }

    #[inline]
    pub fn sub_checked(self, rhs: Self) -> Self {
        let (res, borrow) = self.sbb(rhs);
        assert!(!borrow, "U512::sub_checked underflow");
        res
    }

    #[inline]
    pub fn wrapping_sub(self, rhs: Self) -> Self {
        self.sbb(rhs).0
    }

    #[inline]
    pub fn shl1(self) -> (Self, bool) {
        let mut out = [0u64; 8];
        let mut carry = 0u64;
        for i in 0..8 {
            out[i] = (self.0[i] << 1) | carry;
            carry = self.0[i] >> 63;
        }
        (Self(out), carry != 0)
    }

    #[inline]
    pub fn shr1(self) -> Self {
        let mut out = [0u64; 8];
        let mut carry = 0u64;
        for i in (0..8).rev() {
            out[i] = (self.0[i] >> 1) | carry;
            carry = self.0[i] << 63;
        }
        Self(out)
    }

    pub fn shr(self, shift: u32) -> Self {
        if shift == 0 {
            return self;
        }
        if shift >= 512 {
            return Self::ZERO;
        }
        let ws = (shift >> 6) as usize;
        let bs = shift & 63;
        let mut out = [0u64; 8];
        if bs == 0 {
            for i in 0..(8 - ws) {
                out[i] = self.0[i + ws];
            }
        } else {
            let inv = 64 - bs;
            for i in 0..(8 - ws) {
                let lo = self.0[i + ws] >> bs;
                let hi = if i + ws + 1 < 8 {
                    self.0[i + ws + 1] << inv
                } else {
                    0
                };
                out[i] = lo | hi;
            }
        }
        Self(out)
    }

    pub fn mul_u64(self, rhs: u64) -> Self {
        let r = rhs as u128;
        let mut out = [0u64; 8];
        let mut carry = 0u128;
        for i in 0..8 {
            let prod = (self.0[i] as u128) * r + carry;
            out[i] = prod as u64;
            carry = prod >> 64;
        }
        assert_eq!(carry, 0, "U512::mul_u64 overflow");
        Self(out)
    }

    #[inline]
    pub fn div_rem_u64(self, d: u64) -> (Self, u64) {
        let d128 = d as u128;
        let mut q = [0u64; 8];
        let mut rem = 0u128;
        for i in (0..8).rev() {
            let cur = (rem << 64) | (self.0[i] as u128);
            q[i] = (cur / d128) as u64;
            rem = cur % d128;
        }
        (Self(q), rem as u64)
    }

    #[inline]
    pub fn rem_u64(self, d: u64) -> u64 {
        let d128 = d as u128;
        let mut rem = 0u128;
        for i in (0..8).rev() {
            let cur = (rem << 64) | (self.0[i] as u128);
            rem = cur % d128;
        }
        rem as u64
    }

    pub fn mul_wide(self, rhs: Self) -> U1024 {
        let mut t = [0u64; 16];
        for i in 0..8 {
            let ai = self.0[i] as u128;
            if ai == 0 {
                continue;
            }
            let mut carry = 0u128;
            for j in 0..8 {
                let prod = ai * (rhs.0[j] as u128) + (t[i + j] as u128) + carry;
                t[i + j] = prod as u64;
                carry = prod >> 64;
            }
            t[i + 8] = carry as u64;
        }
        U1024(t)
    }

    pub fn mul_checked(self, rhs: Self) -> Self {
        let wide = self.mul_wide(rhs);
        wide.to_u512_checked()
    }

    pub fn div_rem(self, rhs: Self) -> (Self, Self) {
        assert!(!rhs.is_zero(), "U512 division by zero");
        if self < rhs {
            return (Self::ZERO, self);
        }
        let mut q = Self::ZERO;
        let mut r = Self::ZERO;
        let nbits = self.bit_len();
        for bit in (0..nbits).rev() {
            let (mut r2, ov) = r.shl1();
            if self.test_bit(bit) {
                r2.0[0] |= 1;
            }
            if ov || r2 >= rhs {
                r = r2.wrapping_sub(rhs);
                q.set_bit(bit);
            } else {
                r = r2;
            }
        }
        (q, r)
    }

    pub fn isqrt(self) -> Self {
        if self.is_zero() {
            return Self::ZERO;
        }
        let bits = self.bit_len();
        let mut x = Self::ZERO;
        let shift = (bits + 1) / 2;
        if shift < 512 {
            x.set_bit(shift);
        } else {
            x = Self([u64::MAX; 8]);
        }
        loop {
            let (q, _) = self.div_rem(x);
            let (sum, ov) = x.adc(q);
            let mut next = sum.shr1();
            if ov {
                next.0[7] |= 1u64 << 63;
            }
            if next >= x {
                // Exactness check
                debug_assert!(x.mul_wide(x) <= U1024::from_u512(self));
                let xp1 = x.adc(Self::ONE);
                if !xp1.1 {
                    debug_assert!(xp1.0.mul_wide(xp1.0) > U1024::from_u512(self));
                }
                return x;
            }
            x = next;
        }
    }

    /// Binary Stein's GCD.
    pub fn gcd(mut u: Self, mut v: Self) -> Self {
        if u.is_zero() {
            return v;
        }
        if v.is_zero() {
            return u;
        }
        let shift = u.trailing_zeros().min(v.trailing_zeros());
        u = u.shr(u.trailing_zeros());
        loop {
            v = v.shr(v.trailing_zeros());
            if u > v {
                std::mem::swap(&mut u, &mut v);
            }
            v = v.wrapping_sub(u);
            if v.is_zero() {
                break;
            }
        }
        // Shift left by `shift`
        for _ in 0..shift {
            u = u.shl1().0;
        }
        u
    }

    /// Approximate `log2(self)` accurate to ~53 bits (IEEE-754 f64 mantissa).
    pub fn log2_approx(&self) -> f64 {
        let bits = self.bit_len();
        if bits == 0 {
            return f64::NEG_INFINITY;
        }
        if bits <= 64 {
            return (self.0[0] as f64).log2();
        }
        let shift = (bits - 64) as u32;
        let top64 = self.shr(shift).0[0];
        (top64 as f64).log2() + (shift as f64)
    }

    pub fn to_f64(&self) -> f64 {
        let bits = self.bit_len();
        if bits == 0 {
            return 0.0;
        }
        if bits <= 64 {
            return self.0[0] as f64;
        }
        let shift = (bits - 64) as u32;
        let top64 = self.shr(shift).0[0];
        (top64 as f64) * (2.0f64).powi(shift as i32)
    }
}

impl U1024 {
    pub const ZERO: Self = Self([0; 16]);

    pub fn from_u512(v: U512) -> Self {
        let mut limbs = [0u64; 16];
        limbs[..8].copy_from_slice(&v.0);
        Self(limbs)
    }

    pub fn to_u512_checked(self) -> U512 {
        for i in 8..16 {
            assert_eq!(self.0[i], 0, "U1024 -> U512 overflow");
        }
        let mut limbs = [0u64; 8];
        limbs.copy_from_slice(&self.0[..8]);
        U512(limbs)
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.0.iter().all(|&w| w == 0)
    }

    #[inline]
    pub fn bit_len(&self) -> usize {
        for i in (0..16).rev() {
            if self.0[i] != 0 {
                return i * 64 + (64 - self.0[i].leading_zeros() as usize);
            }
        }
        0
    }

    #[inline]
    pub fn test_bit(&self, bit: usize) -> bool {
        if bit >= 1024 {
            false
        } else {
            ((self.0[bit >> 6] >> (bit & 63)) & 1) != 0
        }
    }

    #[inline]
    pub fn set_bit(&mut self, bit: usize) {
        self.0[bit >> 6] |= 1u64 << (bit & 63);
    }

    pub fn adc(self, rhs: Self) -> (Self, bool) {
        let mut out = [0u64; 16];
        let mut carry = 0u128;
        for i in 0..16 {
            let sum = (self.0[i] as u128) + (rhs.0[i] as u128) + carry;
            out[i] = sum as u64;
            carry = sum >> 64;
        }
        (Self(out), carry != 0)
    }

    pub fn sbb(self, rhs: Self) -> (Self, bool) {
        let mut out = [0u64; 16];
        let mut borrow = 0u64;
        for i in 0..16 {
            let (d1, b1) = self.0[i].overflowing_sub(rhs.0[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            out[i] = d2;
            borrow = (b1 as u64) + (b2 as u64);
        }
        (Self(out), borrow != 0)
    }

    pub fn shl1(self) -> (Self, bool) {
        let mut out = [0u64; 16];
        let mut carry = 0u64;
        for i in 0..16 {
            out[i] = (self.0[i] << 1) | carry;
            carry = self.0[i] >> 63;
        }
        (Self(out), carry != 0)
    }

    pub fn shr(self, shift: u32) -> Self {
        if shift == 0 {
            return self;
        }
        if shift >= 1024 {
            return Self::ZERO;
        }
        let ws = (shift >> 6) as usize;
        let bs = shift & 63;
        let mut out = [0u64; 16];
        if bs == 0 {
            for i in 0..(16 - ws) {
                out[i] = self.0[i + ws];
            }
        } else {
            let inv = 64 - bs;
            for i in 0..(16 - ws) {
                let lo = self.0[i + ws] >> bs;
                let hi = if i + ws + 1 < 16 {
                    self.0[i + ws + 1] << inv
                } else {
                    0
                };
                out[i] = lo | hi;
            }
        }
        Self(out)
    }

    pub fn mul_checked(self, rhs: Self) -> Self {
        let mut t = [0u64; 16];
        for i in 0..16 {
            let ai = self.0[i] as u128;
            if ai == 0 {
                continue;
            }
            let mut carry = 0u128;
            for j in 0..16 {
                let bj = rhs.0[j] as u128;
                if i + j < 16 {
                    let prod = ai * bj + (t[i + j] as u128) + carry;
                    t[i + j] = prod as u64;
                    carry = prod >> 64;
                } else {
                    assert_eq!(ai * bj + carry, 0, "U1024::mul_checked overflow");
                    carry = 0;
                }
            }
            assert_eq!(carry, 0, "U1024::mul_checked carry overflow");
        }
        Self(t)
    }

    pub fn div_rem(self, rhs: Self) -> (Self, Self) {
        assert!(!rhs.is_zero(), "U1024 division by zero");
        if self < rhs {
            return (Self::ZERO, self);
        }
        let mut q = Self::ZERO;
        let mut r = Self::ZERO;
        let nbits = self.bit_len();
        for bit in (0..nbits).rev() {
            let (mut r2, ov) = r.shl1();
            if self.test_bit(bit) {
                r2.0[0] |= 1;
            }
            if ov || r2 >= rhs {
                r = r2.sbb(rhs).0;
                q.set_bit(bit);
            } else {
                r = r2;
            }
        }
        (q, r)
    }

    pub fn log2_approx(&self) -> f64 {
        let bits = self.bit_len();
        if bits == 0 {
            return f64::NEG_INFINITY;
        }
        if bits <= 64 {
            return (self.0[0] as f64).log2();
        }
        let shift = (bits - 64) as u32;
        let top64 = self.shr(shift).0[0];
        (top64 as f64).log2() + (shift as f64)
    }
}

// ---------------------------------------------------------------------------
// Signed Multi-Precision Integers: `I512` & `I1024`
// ---------------------------------------------------------------------------

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct I512 {
    pub neg: bool,
    pub mag: U512,
}

impl I512 {
    pub fn from_u512(mag: U512) -> Self {
        Self { neg: false, mag }
    }

    pub fn signed_diff(a: U512, b: U512) -> Self {
        if a >= b {
            Self {
                neg: false,
                mag: a.sub_checked(b),
            }
        } else {
            Self {
                neg: true,
                mag: b.sub_checked(a),
            }
        }
    }

    pub fn add(self, rhs: Self) -> Self {
        if self.neg == rhs.neg {
            let mag = self.mag.add_checked(rhs.mag);
            Self {
                neg: self.neg && !mag.is_zero(),
                mag,
            }
        } else if self.mag >= rhs.mag {
            let mag = self.mag.sub_checked(rhs.mag);
            Self {
                neg: self.neg && !mag.is_zero(),
                mag,
            }
        } else {
            let mag = rhs.mag.sub_checked(self.mag);
            Self {
                neg: rhs.neg && !mag.is_zero(),
                mag,
            }
        }
    }

    pub fn neg(self) -> Self {
        Self {
            neg: !self.neg && !self.mag.is_zero(),
            mag: self.mag,
        }
    }

    pub fn sub(self, rhs: Self) -> Self {
        self.add(rhs.neg())
    }

    pub fn div_exact_2(self) -> Self {
        assert!(self.mag.is_even(), "I512::div_exact_2 on odd integer");
        Self {
            neg: self.neg && !self.mag.is_zero(),
            mag: self.mag.shr1(),
        }
    }

    pub fn to_signed_hex(&self) -> String {
        if self.neg {
            format!("-{}", self.mag.to_hex_compact())
        } else {
            format!("+{}", self.mag.to_hex_compact())
        }
    }
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct I1024 {
    pub neg: bool,
    pub mag: U1024,
}

impl I1024 {
    pub const ZERO: Self = Self {
        neg: false,
        mag: U1024::ZERO,
    };

    pub fn from_u512(v: U512) -> Self {
        Self {
            neg: false,
            mag: U1024::from_u512(v),
        }
    }

    pub fn neg(self) -> Self {
        Self {
            neg: !self.neg && !self.mag.is_zero(),
            mag: self.mag,
        }
    }

    pub fn add(self, rhs: Self) -> Self {
        if self.neg == rhs.neg {
            let (mag, ov) = self.mag.adc(rhs.mag);
            assert!(!ov, "I1024::add overflow");
            Self {
                neg: self.neg && !mag.is_zero(),
                mag,
            }
        } else if self.mag >= rhs.mag {
            let (mag, _) = self.mag.sbb(rhs.mag);
            Self {
                neg: self.neg && !mag.is_zero(),
                mag,
            }
        } else {
            let (mag, _) = rhs.mag.sbb(self.mag);
            Self {
                neg: rhs.neg && !mag.is_zero(),
                mag,
            }
        }
    }

    pub fn sub(self, rhs: Self) -> Self {
        self.add(rhs.neg())
    }

    pub fn mul(self, rhs: Self) -> Self {
        let mag = self.mag.mul_checked(rhs.mag);
        Self {
            neg: (self.neg ^ rhs.neg) && !mag.is_zero(),
            mag,
        }
    }

    pub fn to_signed_hex(&self) -> String {
        let u = self.mag.to_u512_checked();
        if self.neg {
            format!("-{}", u.to_hex_compact())
        } else {
            format!("+{}", u.to_hex_compact())
        }
    }
}

// ---------------------------------------------------------------------------
// Fast Montgomery Context for Odd Moduli `M < 2^512`
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct MontCtx {
    pub m: U512,
    pub k: usize,       // active limbs: 1..=8
    pub n0_inv: u64,    // -m[0]^{-1} mod 2^64
    pub r_mod_m: U512,  // R mod m (Montgomery representation of 1)
    pub r2_mod_m: U512, // R^2 mod m
}

impl MontCtx {
    pub fn new(m: U512) -> Self {
        assert!(!m.is_zero() && !m.is_even(), "MontCtx requires odd m > 0");
        let k = m.limb_len();
        let m0 = m.0[0];
        let mut inv = 1u64;
        for _ in 0..6 {
            inv = inv.wrapping_mul(2u64.wrapping_sub(m0.wrapping_mul(inv)));
        }
        let n0_inv = inv.wrapping_neg();
        debug_assert_eq!(m0.wrapping_mul(n0_inv), u64::MAX);

        // Compute R mod m and R^2 mod m by repeated doubling mod m.
        let mut cur = U512::ONE;
        if cur >= m {
            cur = cur.wrapping_sub(m);
        }
        let bits = 64 * k;
        for _ in 0..bits {
            let (mut d, ov) = cur.shl1();
            if ov || d >= m {
                d = d.wrapping_sub(m);
            }
            cur = d;
        }
        let r_mod_m = cur;
        for _ in 0..bits {
            let (mut d, ov) = cur.shl1();
            if ov || d >= m {
                d = d.wrapping_sub(m);
            }
            cur = d;
        }
        let r2_mod_m = cur;

        Self {
            m,
            k,
            n0_inv,
            r_mod_m,
            r2_mod_m,
        }
    }

    #[inline]
    pub fn one(&self) -> U512 {
        self.r_mod_m
    }

    #[inline]
    pub fn add(&self, a: U512, b: U512) -> U512 {
        let (s, ov) = a.adc(b);
        if ov || s >= self.m {
            s.wrapping_sub(self.m)
        } else {
            s
        }
    }

    #[inline]
    pub fn sub(&self, a: U512, b: U512) -> U512 {
        if a >= b {
            a.wrapping_sub(b)
        } else {
            let (s, _) = a.adc(self.m.wrapping_sub(b));
            s
        }
    }

    #[inline]
    pub fn neg(&self, a: U512) -> U512 {
        if a.is_zero() {
            U512::ZERO
        } else {
            self.m.wrapping_sub(a)
        }
    }

    #[inline]
    fn reduce(&self, mut t: [u64; 17]) -> U512 {
        let k = self.k;
        for i in 0..k {
            let u = t[i].wrapping_mul(self.n0_inv);
            let mut carry = 0u128;
            for j in 0..k {
                let sum = (t[i + j] as u128) + (u as u128) * (self.m.0[j] as u128) + carry;
                t[i + j] = sum as u64;
                carry = sum >> 64;
            }
            let mut idx = i + k;
            while carry > 0 {
                let sum = (t[idx] as u128) + carry;
                t[idx] = sum as u64;
                carry = sum >> 64;
                idx += 1;
            }
        }
        let mut out = [0u64; 8];
        out[..k].copy_from_slice(&t[k..(2 * k)]);
        let res = U512(out);
        if t[2 * k] != 0 || res >= self.m {
            let mut sub = res.wrapping_sub(self.m);
            for limb in &mut sub.0[k..8] {
                *limb = 0;
            }
            sub
        } else {
            res
        }
    }

    #[inline]
    pub fn mul(&self, a: U512, b: U512) -> U512 {
        let k = self.k;
        let mut t = [0u64; 17];
        for i in 0..k {
            let ai = a.0[i] as u128;
            let mut carry = 0u128;
            for j in 0..k {
                let prod = ai * (b.0[j] as u128) + (t[i + j] as u128) + carry;
                t[i + j] = prod as u64;
                carry = prod >> 64;
            }
            t[i + k] = carry as u64;
        }
        self.reduce(t)
    }

    #[inline]
    pub fn sqr(&self, a: U512) -> U512 {
        self.mul(a, a)
    }

    #[inline]
    pub fn to_mont(&self, x: U512) -> U512 {
        let xr = if x >= self.m { x.div_rem(self.m).1 } else { x };
        self.mul(xr, self.r2_mod_m)
    }

    #[inline]
    pub fn from_mont(&self, x_m: U512) -> U512 {
        let mut t = [0u64; 17];
        t[..self.k].copy_from_slice(&x_m.0[..self.k]);
        self.reduce(t)
    }

    pub fn pow(&self, mut base_m: U512, exp: U512) -> U512 {
        let mut acc = self.one();
        let bits = exp.bit_len();
        for i in 0..bits {
            if exp.test_bit(i) {
                acc = self.mul(acc, base_m);
            }
            base_m = self.sqr(base_m);
        }
        acc
    }

    pub fn pow_u64(&self, mut base_m: U512, mut exp: u64) -> U512 {
        let mut acc = self.one();
        while exp > 0 {
            if exp & 1 == 1 {
                acc = self.mul(acc, base_m);
            }
            base_m = self.sqr(base_m);
            exp >>= 1;
        }
        acc
    }

    /// Modular inverse for prime modulus `m` via Fermat (`a^{m-2} mod m`).
    pub fn inv_prime(&self, a_m: U512) -> U512 {
        let exp = self.m.sub_checked(U512::from_u64(2));
        self.pow(a_m, exp)
    }
}

#[cfg(test)]
pub fn mod_pow_odd(base: U512, exp: U512, m: U512) -> U512 {
    if m.is_one() {
        return U512::ZERO;
    }
    let ctx = MontCtx::new(m);
    let bm = ctx.to_mont(base);
    ctx.from_mont(ctx.pow(bm, exp))
}

// ---------------------------------------------------------------------------
// 25-Round Deterministic Miller–Rabin Primality Test
// ---------------------------------------------------------------------------

const MR_BASES_25: [u64; 25] = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
];

pub fn is_probable_prime_25(n: U512) -> bool {
    if n < U512::from_u64(2) {
        return false;
    }
    for &p in &MR_BASES_25 {
        let pu = U512::from_u64(p);
        if n == pu {
            return true;
        }
        if n.rem_u64(p) == 0 {
            return false;
        }
    }
    if n.is_even() {
        return false;
    }

    let n_minus_1 = n.sub_checked(U512::ONE);
    let s = n_minus_1.trailing_zeros();
    let d = n_minus_1.shr(s);

    let ctx = MontCtx::new(n);
    let one_m = ctx.one();
    let neg_one_m = ctx.neg(one_m);

    for &a in &MR_BASES_25 {
        let a_m = ctx.to_mont(U512::from_u64(a));
        let mut x = ctx.pow(a_m, d);
        if x == one_m || x == neg_one_m {
            continue;
        }
        let mut composite = true;
        for _ in 1..s {
            x = ctx.sqr(x);
            if x == neg_one_m {
                composite = false;
                break;
            }
        }
        if composite {
            return false;
        }
    }
    true
}

// ---------------------------------------------------------------------------
// Sieve + Parallel Factorization (Trial Division + Pollard p-1 + Brent Rho)
// ---------------------------------------------------------------------------

fn sieve_primes(limit: u64) -> Vec<u64> {
    let lim = limit as usize;
    let mut is_comp = vec![false; lim + 1];
    let mut primes = Vec::new();
    let mut i = 2usize;
    while i * i <= lim {
        if !is_comp[i] {
            let mut j = i * i;
            while j <= lim {
                is_comp[j] = true;
                j += i;
            }
        }
        i += 1;
    }
    for k in 2..=lim {
        if !is_comp[k] {
            primes.push(k as u64);
        }
    }
    primes
}

fn pollard_p_minus_1(m: U512, primes: &[u64], b1: u64, base: u64) -> Option<U512> {
    let ctx = MontCtx::new(m);
    let one_m = ctx.one();
    let mut a = ctx.to_mont(U512::from_u64(base));
    let mut count = 0usize;
    for &q in primes {
        if q > b1 {
            break;
        }
        let mut qe = q;
        while qe <= b1 / q {
            qe *= q;
        }
        a = ctx.pow_u64(a, qe);
        count += 1;
        if count % 256 == 0 {
            let diff = ctx.sub(a, one_m);
            let g = U512::gcd(ctx.from_mont(diff), m);
            if !g.is_one() {
                if g < m {
                    return Some(g);
                } else {
                    return None;
                }
            }
        }
    }
    let diff = ctx.sub(a, one_m);
    let g = U512::gcd(ctx.from_mont(diff), m);
    if !g.is_one() && g < m {
        Some(g)
    } else {
        None
    }
}

/// Montgomery ladder for Lucas sequence `V_k(p_m, 1) mod m` in Montgomery form.
fn lucas_v_u64(ctx: &MontCtx, p_m: U512, k: u64, two_m: U512) -> U512 {
    if k == 0 {
        return two_m;
    }
    if k == 1 {
        return p_m;
    }
    let mut u = p_m;
    let mut v = ctx.sub(ctx.sqr(p_m), two_m);
    let top_bit = 63 - k.leading_zeros();
    for bit in (0..top_bit).rev() {
        if ((k >> bit) & 1) == 1 {
            u = ctx.sub(ctx.mul(u, v), p_m);
            v = ctx.sub(ctx.sqr(v), two_m);
        } else {
            v = ctx.sub(ctx.mul(u, v), p_m);
            u = ctx.sub(ctx.sqr(u), two_m);
        }
    }
    u
}

/// Williams `p + 1` factoring (Stage 1) with Lucas sequences `V_k(P, 1) mod m`.
fn williams_p_plus_1(m: U512, primes: &[u64], b1: u64, start_p: u64) -> Option<U512> {
    let ctx = MontCtx::new(m);
    let two_m = ctx.add(ctx.one(), ctx.one());
    let mut v = ctx.to_mont(U512::from_u64(start_p));
    let mut count = 0usize;
    for &q in primes {
        if q > b1 {
            break;
        }
        let mut qe = q;
        while qe <= b1 / q {
            qe *= q;
        }
        v = lucas_v_u64(&ctx, v, qe, two_m);
        count += 1;
        if count % 256 == 0 {
            let diff = ctx.sub(v, two_m);
            let g = U512::gcd(ctx.from_mont(diff), m);
            if !g.is_one() {
                if g < m {
                    return Some(g);
                } else {
                    return None;
                }
            }
        }
    }
    let diff = ctx.sub(v, two_m);
    let g = U512::gcd(ctx.from_mont(diff), m);
    if !g.is_one() && g < m {
        Some(g)
    } else {
        None
    }
}

fn brent_pollard_rho(m: U512, iters_per_seed: u64, seeds: usize) -> Option<U512> {
    let ctx = MontCtx::new(m);
    let seed_cs: [u64; 10] = [1, 2, 3, 5, 7, 11, 13, 17, 19, 23];
    let n_seeds = seeds.min(seed_cs.len());

    for &c in &seed_cs[..n_seeds] {
        let c_m = ctx.to_mont(U512::from_u64(c));
        let mut y = ctx.to_mont(U512::from_u64(2 + c));
        let mut r = 1u64;
        let mut q = ctx.one();
        let mut steps = 0u64;

        'seed: while steps < iters_per_seed {
            let x = y;
            let adv = r.min(iters_per_seed - steps);
            for _ in 0..adv {
                y = ctx.add(ctx.sqr(y), c_m);
            }
            steps += adv;
            let mut k = 0u64;
            while k < r && steps < iters_per_seed {
                let ys = y;
                let lim = 128u64.min(r - k).min(iters_per_seed - steps);
                for _ in 0..lim {
                    y = ctx.add(ctx.sqr(y), c_m);
                    let diff = ctx.sub(x, y);
                    q = ctx.mul(q, diff);
                }
                steps += lim;
                k += lim;
                let g = U512::gcd(ctx.from_mont(q), m);
                if !g.is_one() {
                    if g == m {
                        let mut yy = ys;
                        for _ in 0..lim {
                            yy = ctx.add(ctx.sqr(yy), c_m);
                            let d = ctx.sub(x, yy);
                            let gg = U512::gcd(ctx.from_mont(d), m);
                            if !gg.is_one() {
                                if gg < m {
                                    return Some(gg);
                                }
                                break 'seed;
                            }
                        }
                        break 'seed;
                    } else {
                        return Some(g);
                    }
                }
            }
            r <<= 1;
        }
    }
    None
}

#[derive(Clone, Debug)]
pub struct Factorization {
    pub target: U512,
    /// Sorted list of `(prime_factor, exponent)` where every factor passed 25-round Miller–Rabin.
    pub primes: Vec<(U512, u32)>,
    /// Sorted list of `(composite_cofactor, exponent)` that resisted trial div + p-1 + Brent Rho.
    pub composites: Vec<(U512, u32)>,
}

impl Factorization {
    pub fn is_complete(&self) -> bool {
        self.composites.is_empty()
    }

    pub fn verify_product(&self) -> bool {
        let mut acc = U512::ONE;
        for &(p, e) in &self.primes {
            for _ in 0..e {
                acc = acc.mul_checked(p);
            }
        }
        for &(c, e) in &self.composites {
            for _ in 0..e {
                acc = acc.mul_checked(c);
            }
        }
        acc == self.target
    }

    /// Format compact factorization string (e.g. `2^2 · 3 · 13441 · P240` or `... · C180`).
    pub fn summary_str(&self) -> String {
        let mut parts = Vec::new();
        for &(p, e) in &self.primes {
            let label = if p.bit_len() <= 54 {
                p.to_dec()
            } else {
                format!("P{}", p.bit_len())
            };
            if e == 1 {
                parts.push(label);
            } else {
                parts.push(format!("{label}^{e}"));
            }
        }
        for &(c, e) in &self.composites {
            let label = format!("C{}", c.bit_len());
            if e == 1 {
                parts.push(label);
            } else {
                parts.push(format!("{label}^{e}"));
            }
        }
        if parts.is_empty() {
            "1".to_string()
        } else {
            parts.join(" * ")
        }
    }
}

pub fn factor_u512(
    target: U512,
    primes_table: &[u64],
    p1_b1: u64,
    rho_iters_per_seed: u64,
    rho_seeds: usize,
) -> Factorization {
    let mut rem = target;
    let mut raw_primes: Vec<U512> = Vec::new();
    let mut raw_composites: Vec<U512> = Vec::new();

    // Stage 0: Trial division up to trial_limit (primes_table).
    for &q in primes_table {
        if rem.is_one() {
            break;
        }
        let mut div_any = false;
        while rem.rem_u64(q) == 0 {
            raw_primes.push(U512::from_u64(q));
            rem = rem.div_rem_u64(q).0;
            div_any = true;
        }
        if div_any && !rem.is_one() {
            // Quick stop if rem < q^2 -> rem must be prime!
            let q2 = (q as u128) * (q as u128);
            if rem.bit_len() <= 128 && (((rem.0[1] as u128) << 64) | (rem.0[0] as u128)) < q2 {
                raw_primes.push(rem);
                rem = U512::ONE;
                break;
            }
            if is_probable_prime_25(rem) {
                raw_primes.push(rem);
                rem = U512::ONE;
                break;
            }
        }
    }

    // Stage 1 & 2: Recursive worklist using Miller–Rabin + isqrt + Pollard p-1 + Brent Rho.
    let mut todo = Vec::new();
    if !rem.is_one() {
        todo.push(rem);
    }

    while let Some(m) = todo.pop() {
        if m.is_one() {
            continue;
        }
        if is_probable_prime_25(m) {
            raw_primes.push(m);
            continue;
        }
        // Check perfect square
        let rt = m.isqrt();
        if rt.mul_wide(rt) == U1024::from_u512(m) {
            todo.push(rt);
            todo.push(rt);
            continue;
        }
        // Try Pollard p - 1, Williams p + 1, then Brent's batched Pollard-rho.
        let split = pollard_p_minus_1(m, primes_table, p1_b1, 2)
            .or_else(|| pollard_p_minus_1(m, primes_table, (p1_b1 / 10).max(5_000), 3))
            .or_else(|| williams_p_plus_1(m, primes_table, (p1_b1 / 2).max(10_000), 5))
            .or_else(|| williams_p_plus_1(m, primes_table, (p1_b1 / 2).max(10_000), 7))
            .or_else(|| williams_p_plus_1(m, primes_table, (p1_b1 / 2).max(10_000), 11))
            .or_else(|| brent_pollard_rho(m, rho_iters_per_seed, rho_seeds));

        if let Some(g) = split {
            let (q, r) = m.div_rem(g);
            assert!(r.is_zero() && !g.is_one() && g < m);
            todo.push(g);
            todo.push(q);
        } else {
            raw_composites.push(m);
        }
    }

    raw_primes.sort();
    let mut primes_out: Vec<(U512, u32)> = Vec::new();
    for p in raw_primes {
        if let Some(last) = primes_out.last_mut() {
            if last.0 == p {
                last.1 += 1;
                continue;
            }
        }
        primes_out.push((p, 1));
    }

    raw_composites.sort();
    let mut comp_out: Vec<(U512, u32)> = Vec::new();
    for c in raw_composites {
        if let Some(last) = comp_out.last_mut() {
            if last.0 == c {
                last.1 += 1;
                continue;
            }
        }
        comp_out.push((c, 1));
    }

    let fac = Factorization {
        target,
        primes: primes_out,
        composites: comp_out,
    };
    assert!(fac.verify_product(), "factorization product mismatch!");
    fac
}

// ---------------------------------------------------------------------------
// Exact Elliptic Curve Arithmetic over `𝔽_p` (`y² = x³ + b`, Jacobian Mont)
// ---------------------------------------------------------------------------

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
struct JacPoint {
    x: U512,
    y: U512,
    z: U512,
}

impl JacPoint {
    const INFINITY: Self = Self {
        x: U512::ZERO,
        y: U512::ONE,
        z: U512::ZERO,
    };

    fn is_infinity(&self) -> bool {
        self.z.is_zero()
    }
}

fn jac_dbl_a0(p: JacPoint, ctx: &MontCtx) -> JacPoint {
    if p.z.is_zero() || p.y.is_zero() {
        return JacPoint::INFINITY;
    }
    let a = ctx.sqr(p.x);
    let b = ctx.sqr(p.y);
    let c = ctx.sqr(b);
    let xb = ctx.add(p.x, b);
    let xb2 = ctx.sqr(xb);
    let d0 = ctx.sub(ctx.sub(xb2, a), c);
    let d = ctx.add(d0, d0);
    let e = ctx.add(ctx.add(a, a), a);
    let f = ctx.sqr(e);
    let x3 = ctx.sub(f, ctx.add(d, d));
    let c2 = ctx.add(c, c);
    let c4 = ctx.add(c2, c2);
    let c8 = ctx.add(c4, c4);
    let y3 = ctx.sub(ctx.mul(e, ctx.sub(d, x3)), c8);
    let yz = ctx.mul(p.y, p.z);
    let z3 = ctx.add(yz, yz);
    JacPoint { x: x3, y: y3, z: z3 }
}

fn jac_add_a0(p1: JacPoint, p2: JacPoint, ctx: &MontCtx) -> JacPoint {
    if p1.z.is_zero() {
        return p2;
    }
    if p2.z.is_zero() {
        return p1;
    }
    let z1z1 = ctx.sqr(p1.z);
    let z2z2 = ctx.sqr(p2.z);
    let u1 = ctx.mul(p1.x, z2z2);
    let u2 = ctx.mul(p2.x, z1z1);
    let s1 = ctx.mul(p1.y, ctx.mul(p2.z, z2z2));
    let s2 = ctx.mul(p2.y, ctx.mul(p1.z, z1z1));
    if u1 == u2 {
        if s1 == s2 {
            return jac_dbl_a0(p1, ctx);
        } else {
            return JacPoint::INFINITY;
        }
    }
    let h = ctx.sub(u2, u1);
    let h2 = ctx.add(h, h);
    let i = ctx.sqr(h2);
    let j = ctx.mul(h, i);
    let ds = ctx.sub(s2, s1);
    let r = ctx.add(ds, ds);
    let v = ctx.mul(u1, i);
    let x3 = ctx.sub(ctx.sub(ctx.sqr(r), j), ctx.add(v, v));
    let s1j = ctx.mul(s1, j);
    let y3 = ctx.sub(ctx.mul(r, ctx.sub(v, x3)), ctx.add(s1j, s1j));
    let z12 = ctx.add(p1.z, p2.z);
    let z3 = ctx.mul(ctx.sub(ctx.sub(ctx.sqr(z12), z1z1), z2z2), h);
    JacPoint { x: x3, y: y3, z: z3 }
}

fn jac_smul_a0(k: U512, base: JacPoint, ctx: &MontCtx) -> JacPoint {
    let mut acc = JacPoint::INFINITY;
    let bits = k.bit_len();
    for i in (0..bits).rev() {
        acc = jac_dbl_a0(acc, ctx);
        if k.test_bit(i) {
            acc = jac_add_a0(acc, base, ctx);
        }
    }
    acc
}

fn jac_to_affine(p: JacPoint, ctx: &MontCtx) -> Option<(U512, U512)> {
    if p.z.is_zero() {
        return None;
    }
    let zinv = ctx.inv_prime(p.z);
    let zinv2 = ctx.sqr(zinv);
    let zinv3 = ctx.mul(zinv2, zinv);
    let x = ctx.from_mont(ctx.mul(p.x, zinv2));
    let y = ctx.from_mont(ctx.mul(p.y, zinv3));
    Some((x, y))
}

/// Find smallest valid affine point `(x, y)` on `y² = x³ + b (mod p)` (`p ≡ 3 mod 4`).
fn find_point_on_curve_a0(p: U512, b_val: U512, ctx: &MontCtx) -> (U512, U512) {
    let p_plus_1_div_4 = p.add_checked(U512::ONE).shr(2);
    let b_m = ctx.to_mont(b_val);
    for x_u64 in 1u64..10_000 {
        let x_m = ctx.to_mont(U512::from_u64(x_u64));
        let rhs_m = ctx.add(ctx.mul(ctx.sqr(x_m), x_m), b_m);
        if rhs_m.is_zero() {
            continue;
        }
        let y_m = ctx.pow(rhs_m, p_plus_1_div_4);
        if ctx.sqr(y_m) == rhs_m {
            return (U512::from_u64(x_u64), ctx.from_mont(y_m));
        }
    }
    panic!("failed to find point on y^2 = x^3 + b mod p");
}

// ---------------------------------------------------------------------------
// Exact 2D Gauss–Lagrange Lattice Basis Reduction for GLV (`I1024`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct GlvLatticeAudit {
    pub beta: U512,
    pub lambda: U512,
    pub generator: (U512, U512),
    pub v1: (I1024, I1024),
    pub v2: (I1024, I1024),
    pub log2_norm_v1: f64,
    pub log2_norm_v2: f64,
    pub aspect_ratio: f64,
    pub orthogonality_defect: f64,
    pub babai_linf_bound: U512,
    pub babai_linf_log2: f64,
    pub babai_fits_half_bits: bool,
    pub half_bits: usize,
}

fn vec_dot(a: (I1024, I1024), b: (I1024, I1024)) -> I1024 {
    a.0.mul(b.0).add(a.1.mul(b.1))
}

fn vec_norm2(a: (I1024, I1024)) -> U1024 {
    let d = vec_dot(a, a);
    assert!(!d.neg);
    d.mag
}

fn round_div_i1024(num: I1024, den: U1024) -> I1024 {
    let (two_mag, ov1) = num.mag.shl1();
    assert!(!ov1);
    let (numer, ov2) = two_mag.adc(den);
    assert!(!ov2);
    let (two_den, ov3) = den.shl1();
    assert!(!ov3);
    let (q, _) = numer.div_rem(two_den);
    I1024 {
        neg: num.neg && !q.is_zero(),
        mag: q,
    }
}

pub fn gauss_lagrange_glv(n: U512, lambda: U512) -> ((I1024, I1024), (I1024, I1024)) {
    // Lattice L = { (a, b) ∈ Z^2 : a + b * lambda ≡ 0 (mod n) }
    // Initial basis: v1 = (n, 0), v2 = (-lambda, 1).
    let mut v1 = (I1024::from_u512(n), I1024::ZERO);
    let mut v2 = (I1024::from_u512(lambda).neg(), I1024::from_u512(U512::ONE));

    for _ in 0..2000 {
        let n1 = vec_norm2(v1);
        let n2 = vec_norm2(v2);
        if n2 < n1 {
            std::mem::swap(&mut v1, &mut v2);
        }
        let n1 = vec_norm2(v1);
        let dot = vec_dot(v1, v2);
        let mu = round_div_i1024(dot, n1);
        if mu.mag.is_zero() {
            break;
        }
        v2 = (v2.0.sub(mu.mul(v1.0)), v2.1.sub(mu.mul(v1.1)));
    }

    // Final order: ||v1|| <= ||v2||
    if vec_norm2(v2) < vec_norm2(v1) {
        std::mem::swap(&mut v1, &mut v2);
    }

    // Certify Gauss–Lagrange optimality: ||v1||^2 <= ||v2||^2 and 2*|<v1, v2>| <= ||v1||^2.
    let n1 = vec_norm2(v1);
    let n2 = vec_norm2(v2);
    assert!(n1 <= n2, "Gauss–Lagrange norm ordering violated");
    let dot = vec_dot(v1, v2);
    let (two_dot, ov) = dot.mag.shl1();
    assert!(!ov && two_dot <= n1, "Gauss–Lagrange angle condition violated");

    // Certify unimodularity: |det(v1, v2)| == n.
    let det = v1.0.mul(v2.1).sub(v1.1.mul(v2.0));
    assert_eq!(det.mag, U1024::from_u512(n), "Gauss–Lagrange determinant != n");

    // Certify lattice membership: v.0 + v.1 * lambda ≡ 0 (mod n).
    let n1024 = U1024::from_u512(n);
    let lam_i = I1024::from_u512(lambda);
    for v in [v1, v2] {
        let comb = v.0.add(v.1.mul(lam_i));
        let (_, rem) = comb.mag.div_rem(n1024);
        assert!(rem.is_zero(), "Gauss–Lagrange vector not in GLV lattice");
    }

    (v1, v2)
}

fn audit_glv_curve(p: U512, b_val: u64, n: U512, bits: usize) -> GlvLatticeAudit {
    let ctx_p = MontCtx::new(p);
    let ctx_n = MontCtx::new(n);

    // 1. Canonical non-trivial cube root beta of 1 mod p (choose smaller of {beta, beta^2}).
    let (pm1_div_3, rem3) = p.sub_checked(U512::ONE).div_rem_u64(3);
    assert_eq!(rem3, 0);
    let mut beta_cand = U512::ZERO;
    for g in 2u64..1000 {
        let cand = ctx_p.from_mont(ctx_p.pow(ctx_p.to_mont(U512::from_u64(g)), pm1_div_3));
        if !cand.is_one() && !cand.is_zero() {
            let other = p.sub_checked(U512::ONE).sub_checked(cand);
            beta_cand = cand.min(other);
            break;
        }
    }
    assert!(!beta_cand.is_zero());
    // Verify beta^2 + beta + 1 ≡ 0 (mod p)
    let bm = ctx_p.to_mont(beta_cand);
    let check_b = ctx_p.add(ctx_p.add(ctx_p.sqr(bm), bm), ctx_p.one());
    assert!(check_b.is_zero(), "invalid beta mod p");

    // 2. Find verified generator G on y^2 = x^3 + b (mod p) and verify n * G == O!
    let (gx, gy) = find_point_on_curve_a0(p, U512::from_u64(b_val), &ctx_p);
    let g_jac = JacPoint {
        x: ctx_p.to_mont(gx),
        y: ctx_p.to_mont(gy),
        z: ctx_p.one(),
    };
    let ng = jac_smul_a0(n, g_jac, &ctx_p);
    assert!(
        ng.is_infinity(),
        "CRITICAL: n * G != O on y^2 = x^3 + {b_val} (mod p)!"
    );

    // 3. Find lambda root of lam^2 + lam + 1 ≡ 0 (mod n) matching lam * G == (beta*gx, gy).
    let (nm1_div_3, nrem3) = n.sub_checked(U512::ONE).div_rem_u64(3);
    assert_eq!(nrem3, 0);
    let mut lam1 = U512::ZERO;
    for h in 2u64..1000 {
        let cand = ctx_n.from_mont(ctx_n.pow(ctx_n.to_mont(U512::from_u64(h)), nm1_div_3));
        if !cand.is_one() && !cand.is_zero() {
            lam1 = cand;
            break;
        }
    }
    let lam2 = n.sub_checked(U512::ONE).sub_checked(lam1);
    let target_x = ctx_p.from_mont(ctx_p.mul(bm, ctx_p.to_mont(gx)));
    let p_lam1 = jac_to_affine(jac_smul_a0(lam1, g_jac, &ctx_p), &ctx_p).unwrap();
    let p_lam2 = jac_to_affine(jac_smul_a0(lam2, g_jac, &ctx_p), &ctx_p).unwrap();
    let lambda = if p_lam1 == (target_x, gy) {
        assert_ne!(p_lam2, (target_x, gy));
        lam1
    } else {
        assert_eq!(p_lam2, (target_x, gy), "neither lambda matched (beta*gx, gy)");
        lam2
    };

    // 4. Exact 2D Gauss–Lagrange reduction.
    let (v1, v2) = gauss_lagrange_glv(n, lambda);
    let log2_norm_v1 = 0.5 * vec_norm2(v1).log2_approx();
    let log2_norm_v2 = 0.5 * vec_norm2(v2).log2_approx();
    let aspect_ratio = (2.0f64).powf(log2_norm_v2 - log2_norm_v1);
    let log2_n = n.log2_approx();
    let orthogonality_defect = (2.0f64).powf(log2_norm_v1 + log2_norm_v2 - log2_n);

    // Babai nearest-plane L_inf half-bound: max(|v1.0|+|v2.0|, |v1.1|+|v2.1|) / 2.
    let sum_a = v1.0.mag.to_u512_checked().add_checked(v2.0.mag.to_u512_checked());
    let sum_b = v1.1.mag.to_u512_checked().add_checked(v2.1.mag.to_u512_checked());
    let babai_linf_bound = sum_a.max(sum_b).shr1();
    let babai_linf_log2 = babai_linf_bound.log2_approx();
    let half_bits = bits / 2;
    let babai_fits_half_bits = babai_linf_bound.bit_len() <= half_bits;

    GlvLatticeAudit {
        beta: beta_cand,
        lambda,
        generator: (gx, gy),
        v1,
        v2,
        log2_norm_v1,
        log2_norm_v2,
        aspect_ratio,
        orthogonality_defect,
        babai_linf_bound,
        babai_linf_log2,
        babai_fits_half_bits,
        half_bits,
    }
}

// ---------------------------------------------------------------------------
// Cheon `n ± 1` Security & MOV Embedding Degree
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct CheonAudit {
    pub label: String, // "n - 1" or "n + 1"
    pub fac: Factorization,
    pub best_d_sqrt: U512,
    pub best_d_sqrt_bits: f64,
    pub sec_sqrt_bits: f64, // min_d log2(sqrt(n/d) + sqrt(d))
    pub drop_sqrt_bits: f64,
    pub best_d_sdh: U512,
    pub best_d_sdh_bits: f64,
    pub sec_sdh_bits: f64, // min_d log2(sqrt(n/d) + d)
    pub drop_sdh_bits: f64,
    pub flagged: bool,
}

fn log2_sum_exp2(a: f64, b: f64) -> f64 {
    let hi = a.max(b);
    let lo = a.min(b);
    hi + (1.0 + (2.0f64).powf(lo - hi)).log2()
}

fn compute_cheon_audit(label: &str, n: U512, fac: Factorization) -> CheonAudit {
    let log2_n = n.log2_approx();
    let raw_rho = 0.5 * log2_n;

    // Collect all known prime-power (and unfactored composite) factors.
    let mut factors: Vec<(U512, u32)> = Vec::new();
    factors.extend_from_slice(&fac.primes);
    factors.extend_from_slice(&fac.composites);

    // Count total divisors of the known factorization.
    let mut total_divs: u128 = 1;
    for &(_, e) in &factors {
        total_divs = total_divs.saturating_mul((e + 1) as u128);
    }

    let mut best_d_sqrt = U512::ONE;
    let mut best_cost_sqrt = raw_rho;
    let mut best_d_sdh = U512::ONE;
    let mut best_cost_sdh = raw_rho;

    // Enumerate divisors via DFS (if total_divs <= 500_000, exact exhaustive over ALL divisors!).
    // All 6 real curves' n±1 have well under 50,000 divisors.
    fn dfs_divs(
        idx: usize,
        cur: U512,
        factors: &[(U512, u32)],
        log2_n: f64,
        best_d_sqrt: &mut U512,
        best_cost_sqrt: &mut f64,
        best_d_sdh: &mut U512,
        best_cost_sdh: &mut f64,
        visited: &mut usize,
        cap: usize,
    ) {
        if *visited >= cap {
            return;
        }
        if idx == factors.len() {
            *visited += 1;
            let ld = cur.log2_approx();
            let c_sqrt = log2_sum_exp2(0.5 * (log2_n - ld), 0.5 * ld);
            if c_sqrt < *best_cost_sqrt - 1e-12
                || ((c_sqrt - *best_cost_sqrt).abs() <= 1e-12 && cur < *best_d_sqrt)
            {
                *best_cost_sqrt = c_sqrt;
                *best_d_sqrt = cur;
            }
            let c_sdh = log2_sum_exp2(0.5 * (log2_n - ld), ld);
            if c_sdh < *best_cost_sdh - 1e-12
                || ((c_sdh - *best_cost_sdh).abs() <= 1e-12 && cur < *best_d_sdh)
            {
                *best_cost_sdh = c_sdh;
                *best_d_sdh = cur;
            }
            return;
        }
        let (f, e) = factors[idx];
        let mut val = cur;
        for power in 0..=e {
            if power > 0 {
                val = val.mul_checked(f);
            }
            dfs_divs(
                idx + 1,
                val,
                factors,
                log2_n,
                best_d_sqrt,
                best_cost_sqrt,
                best_d_sdh,
                best_cost_sdh,
                visited,
                cap,
            );
        }
    }

    let mut visited = 0usize;
    let cap = if total_divs <= 500_000 { 600_000 } else { 500_000 };
    dfs_divs(
        0,
        U512::ONE,
        &factors,
        log2_n,
        &mut best_d_sqrt,
        &mut best_cost_sqrt,
        &mut best_d_sdh,
        &mut best_cost_sdh,
        &mut visited,
        cap,
    );

    let drop_sqrt = raw_rho - best_cost_sqrt;
    let drop_sdh = raw_rho - best_cost_sdh;

    CheonAudit {
        label: label.to_string(),
        fac,
        best_d_sqrt,
        best_d_sqrt_bits: best_d_sqrt.log2_approx(),
        sec_sqrt_bits: best_cost_sqrt,
        drop_sqrt_bits: drop_sqrt,
        best_d_sdh,
        best_d_sdh_bits: best_d_sdh.log2_approx(),
        sec_sdh_bits: best_cost_sdh,
        drop_sdh_bits: drop_sdh,
        flagged: drop_sqrt > 2.0 || drop_sdh > 2.0,
    }
}

#[derive(Clone, Debug)]
pub struct MovAudit {
    pub scan_limit: u64,
    pub passed_small_k_scan: bool,
    pub small_k_found: Option<u64>,
    pub exact_order_known: bool,
    pub order_or_multiple: U512,
    pub index_n_minus_1_div_ord: U512,
    pub log2_order_or_multiple: f64,
}

fn audit_mov(p: U512, n: U512, nm1_fac: &Factorization, scan_limit: u64) -> MovAudit {
    let ctx = MontCtx::new(n);
    let one_m = ctx.one();
    let base_m = ctx.to_mont(p);
    let mut cur = base_m;
    let mut small_k_found = None;
    for k in 1..=scan_limit {
        if cur == one_m {
            small_k_found = Some(k);
            break;
        }
        cur = ctx.mul(cur, base_m);
    }

    // Divide out every prime factor q of n-1 where p^{ord/q} ≡ 1 (mod n).
    let mut ord = n.sub_checked(U512::ONE);
    for &(q, e) in &nm1_fac.primes {
        for _ in 0..e {
            let (cand, r) = ord.div_rem(q);
            if !r.is_zero() {
                break;
            }
            if ctx.pow(base_m, cand) == one_m {
                ord = cand;
            } else {
                break;
            }
        }
    }
    // Also check if an unfactored composite C_rem divides out wholly (usually not).
    let mut all_composites_div_out = true;
    for &(c, e) in &nm1_fac.composites {
        for _ in 0..e {
            let (cand, r) = ord.div_rem(c);
            if !r.is_zero() {
                break;
            }
            if ctx.pow(base_m, cand) == one_m {
                ord = cand;
            } else {
                all_composites_div_out = false;
                break;
            }
        }
    }

    let exact_order_known = nm1_fac.is_complete() || all_composites_div_out;
    let (index, rem) = n.sub_checked(U512::ONE).div_rem(ord);
    assert!(rem.is_zero());

    MovAudit {
        scan_limit,
        passed_small_k_scan: small_k_found.is_none(),
        small_k_found,
        exact_order_known,
        order_or_multiple: ord,
        index_n_minus_1_div_ord: index,
        log2_order_or_multiple: ord.log2_approx(),
    }
}

// ---------------------------------------------------------------------------
// Curve Specification & All-6-Twists Audit
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct CurveSpec {
    pub id: &'static str,
    pub name: &'static str,
    pub bits: usize,
    pub p_hex: &'static str,
    pub b: u64,
    pub n_hex: &'static str,
    pub p_formula_desc: &'static str,
}

pub const AUDIT_CURVES: [CurveSpec; 6] = [
    CurveSpec {
        id: "secp256k1",
        name: "Bitcoin secp256k1",
        bits: 256,
        p_hex: "0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f",
        b: 7,
        n_hex: "0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141",
        p_formula_desc: "2^256 - 2^32 - 977",
    },
    CurveSpec {
        id: "callebtc-384k1",
        name: "callebtc/secp384k1",
        bits: 384,
        p_hex: "0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7b984b",
        b: 10,
        n_hex: "0xfffffffffffffffffffffffffffffffffffffffffffffffe86e734718d057d608e6711619496b4993b7dddc71b3d1467",
        p_formula_desc: "2^384 - 25454517",
    },
    CurveSpec {
        id: "roasbeef-main",
        name: "Roasbeef/secp384k1 (Main)",
        bits: 384,
        p_hex: "0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff29506ff",
        b: 7,
        n_hex: "0xfffffffffffffffffffffffffffffffffffffffffffffffe267ad6b9071c17330362ea374cbd1d5136432c91592e0c71",
        p_formula_desc: "2^384 - 225114369",
    },
    CurveSpec {
        id: "roasbeef-smallc",
        name: "Roasbeef Smallest-c",
        bits: 384,
        p_hex: "0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ea5f",
        b: 7,
        n_hex: "0xffffffffffffffffffffffffffffffffffffffffffffffffb9507b9c95e5c43bdca695014908513bac3f5f316d7b5103",
        p_formula_desc: "2^384 - 464289",
    },
    CurveSpec {
        id: "roasbeef-twistopt",
        name: "Roasbeef Twist-Optimal b=11",
        bits: 384,
        p_hex: "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcafa0b",
        b: 11,
        n_hex: "0xffffffffffffffffffffffffffffffffffffffffffffffff543c2d2ad7e2c5dbde01406eb73896c9be6b508b0374d0d1",
        p_formula_desc: "2^384 - 3474933",
    },
    CurveSpec {
        id: "roasbeef-lean",
        name: "Roasbeef Lean-Certified",
        bits: 384,
        p_hex: "0xfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffff94a177",
        b: 7,
        n_hex: "0xffffffffffffffffffffffffffffffffffffffffffffffff1232a9eb53d369b8824641ec31fa9028ab47ea7b46f762dd",
        p_formula_desc: "2^384 - 2^192 - 7036553",
    },
];

#[derive(Clone, Debug)]
pub struct TwistAudit {
    pub code: String,     // E0, E3, E1, E5, E2, E4
    pub kind: String,     // Curve, Quadratic, Sextic+, Sextic-, Cubic+, Cubic-
    pub order: U512,
    pub concrete_b: U512,
    pub ec_verified: bool,
    pub fac: Factorization,
    pub largest_known_prime: U512,
    pub largest_factor_is_proven_prime: bool,
    pub largest_factor_bits: f64,
    /// Exact `log2(q_max)` when largest factor is proven prime; otherwise proven strict upper bound
    /// `max(log2(max_prime), log2(C_max) - log2(trial_limit))` since `C_max` is composite with no factor `<= trial_limit`.
    pub q_max_upper_bound_bits: f64,
    pub cofactor: U512,
    pub rho_sec_bits: f64,
    pub rho_sec_upper_bound_bits: f64,
}

#[derive(Clone, Debug)]
pub struct CurveAuditResult {
    pub id: String,
    pub name: String,
    pub bits: usize,
    pub p_formula_desc: String,
    pub p: U512,
    pub b: u64,
    pub n: U512,
    pub p_prime: bool,
    pub n_prime: bool,
    pub p_mod_12: u64,
    pub trace_t: I512,
    pub hasse_ratio: f64,
    pub anomalous_gap_bits: f64,
    pub cm_s: U512,
    pub cm_verified: bool,
    pub raw_rho_bits: f64,
    pub glv6_rho_bits: f64,
    pub twists: Vec<TwistAudit>,
    pub quad_twist_idx: usize,
    pub worst_twist_idx: usize,
    pub cheon_nm1: CheonAudit,
    pub cheon_np1: CheonAudit,
    pub mov: MovAudit,
    pub glv: GlvLatticeAudit,
    pub flags: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct CurveAuditReport {
    pub elapsed_ms: f64,
    pub threads: usize,
    pub trial_limit: u64,
    pub p1_b1: u64,
    pub rho_budget_per_composite: u64,
    pub curves: Vec<CurveAuditResult>,
}

/// Find smallest non-square, non-cube `g` in `F_p*` (`p ≡ 7 mod 12`), generating all 6 twist classes `b*g^d`.
fn find_sextic_nonresidue(p: U512, ctx: &MontCtx) -> U512 {
    let pm1 = p.sub_checked(U512::ONE);
    let exp2 = pm1.shr1();
    let (exp3, r3) = pm1.div_rem_u64(3);
    assert_eq!(r3, 0);
    let one_m = ctx.one();
    for g in 2u64..10_000 {
        let gm = ctx.to_mont(U512::from_u64(g));
        if ctx.pow(gm, exp2) != one_m && ctx.pow(gm, exp3) != one_m {
            return U512::from_u64(g);
        }
    }
    panic!("no sextic nonresidue found");
}

fn verify_twist_order_on_concrete_b(p: U512, b_twist: U512, order: U512, ctx: &MontCtx) -> bool {
    let (gx, gy) = find_point_on_curve_a0(p, b_twist, ctx);
    let g_jac = JacPoint {
        x: ctx.to_mont(gx),
        y: ctx.to_mont(gy),
        z: ctx.one(),
    };
    jac_smul_a0(order, g_jac, ctx).is_infinity()
}

fn verify_p_formula(spec: &CurveSpec, p: U512) {
    let pow2 = |exp: usize| -> U512 {
        let mut v = U512::ZERO;
        v.set_bit(exp);
        v
    };
    let expected = match spec.id {
        "secp256k1" => pow2(256).sub_checked(U512::from_u64((1u64 << 32) + 977)),
        "callebtc-384k1" => pow2(384).sub_checked(U512::from_u64(25_454_517)),
        "roasbeef-main" => pow2(384).sub_checked(U512::from_u64(225_114_369)),
        "roasbeef-smallc" => pow2(384).sub_checked(U512::from_u64(464_289)),
        "roasbeef-twistopt" => pow2(384).sub_checked(U512::from_u64(3_474_933)),
        "roasbeef-lean" => pow2(384)
            .sub_checked(pow2(192))
            .sub_checked(U512::from_u64(7_036_553)),
        _ => p,
    };
    assert_eq!(p, expected, "formula mismatch for {}", spec.id);
}

// ---------------------------------------------------------------------------
// Parallel 32-Core Audit Runner
// ---------------------------------------------------------------------------

struct PreCurveData {
    spec: CurveSpec,
    p: U512,
    n: U512,
    p_prime: bool,
    n_prime: bool,
    p_mod_12: u64,
    trace_t: I512,
    hasse_ratio: f64,
    anomalous_gap_bits: f64,
    cm_s: U512,
    cm_verified: bool,
    twist_meta: Vec<(String, String, U512, U512, bool)>, // (code, kind, order, b_d, verified)
    glv: GlvLatticeAudit,
}

#[derive(Clone)]
struct FactorJob {
    curve_idx: usize,
    slot: usize, // 0..6 => twists[slot], 6 => n-1, 7 => n+1
    target: U512,
    known_prime: bool,
}

pub fn run_curve_audit(cfg: &CurveAuditConfig) -> CurveAuditReport {
    let t0 = Instant::now();
    let primes_table = sieve_primes(cfg.trial_limit);

    // Phase 1: Algebraic core, CM norm, concrete 6-twist verification, and GLV lattice (parallel across 6 curves).
    let mut pre_data: Vec<Option<PreCurveData>> = (0..AUDIT_CURVES.len()).map(|_| None).collect();
    std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(AUDIT_CURVES.len());
        for spec in &AUDIT_CURVES {
            handles.push(scope.spawn(move || {
                let p = U512::from_hex(spec.p_hex);
                let n = U512::from_hex(spec.n_hex);
                verify_p_formula(spec, p);

                let p_prime = is_probable_prime_25(p);
                let n_prime = is_probable_prime_25(n);
                assert!(p_prime, "{} p is not prime!", spec.id);
                assert!(n_prime, "{} n is not prime!", spec.id);
                let p_mod_12 = p.rem_u64(12);
                assert_eq!(p_mod_12, 7, "{} p mod 12 != 7", spec.id);

                let p_plus_1 = p.add_checked(U512::ONE);
                let trace_t = I512::signed_diff(p_plus_1, n);
                let four_p = p.mul_u64(4);
                let two_sqrt_p = four_p.isqrt();
                assert!(trace_t.mag <= two_sqrt_p, "Hasse bound violated for {}", spec.id);
                let hasse_ratio = trace_t.mag.to_f64() / (4.0 * p.to_f64()).sqrt();
                let anom_gap = I512::signed_diff(p, n).mag;
                let anomalous_gap_bits = anom_gap.log2_approx();

                // Exact j = 0 CM norm verification: 4p = t^2 + 3 s^2.
                let t_sq = trace_t.mag.mul_checked(trace_t.mag);
                let diff = four_p.sub_checked(t_sq);
                let (s_sq, rem3) = diff.div_rem_u64(3);
                assert_eq!(rem3, 0, "4p - t^2 not divisible by 3 for {}", spec.id);
                let cm_s = s_sq.isqrt();
                let cm_verified = cm_s.mul_checked(cm_s) == s_sq
                    && t_sq.add_checked(s_sq.mul_u64(3)) == four_p;
                assert!(cm_verified, "4p != t^2 + 3s^2 for {}", spec.id);

                // All 6 twist orders:
                // E0: p + 1 - t
                // E3 (Quad): p + 1 + t
                // E1, E5 (Sextic): p + 1 - (t + 3s)/2, p + 1 - (t - 3s)/2
                // E2, E4 (Cubic):  p + 1 + (t + 3s)/2, p + 1 + (t - 3s)/2
                let three_s = I512::from_u512(cm_s.mul_u64(3));
                let half_t_plus_3s = trace_t.add(three_s).div_exact_2();
                let half_t_minus_3s = trace_t.sub(three_s).div_exact_2();
                let p1_i = I512::from_u512(p_plus_1);

                let ord_e0 = n;
                let ord_e3 = p1_i.add(trace_t).mag;
                let ord_sex_a = p1_i.sub(half_t_plus_3s).mag;
                let ord_sex_b = p1_i.sub(half_t_minus_3s).mag;
                let ord_cub_a = p1_i.add(half_t_plus_3s).mag;
                let ord_cub_b = p1_i.add(half_t_minus_3s).mag;

                // Verify EVERY twist order on concrete twist curve y^2 = x^3 + b * g^d (mod p)!
                let ctx_p = MontCtx::new(p);
                let g = find_sextic_nonresidue(p, &ctx_p);
                let g_m = ctx_p.to_mont(g);
                let b0_m = ctx_p.to_mont(U512::from_u64(spec.b));
                let mut bd = [U512::ZERO; 6];
                let mut cur_b = b0_m;
                for d in 0..6 {
                    bd[d] = ctx_p.from_mont(cur_b);
                    cur_b = ctx_p.mul(cur_b, g_m);
                }

                let v_e0 = verify_twist_order_on_concrete_b(p, bd[0], ord_e0, &ctx_p);
                let v_e3 = verify_twist_order_on_concrete_b(p, bd[3], ord_e3, &ctx_p);
                assert!(v_e0 && v_e3, "E0/E3 EC verification failed for {}", spec.id);

                // Match concrete b*g^1 and b*g^5 to sextic pair, and b*g^2 and b*g^4 to cubic pair.
                let (b_sex_a, b_sex_b, v_sa, v_sb) =
                    if verify_twist_order_on_concrete_b(p, bd[1], ord_sex_a, &ctx_p)
                        && verify_twist_order_on_concrete_b(p, bd[5], ord_sex_b, &ctx_p)
                    {
                        (bd[1], bd[5], true, true)
                    } else {
                        let ok1 = verify_twist_order_on_concrete_b(p, bd[5], ord_sex_a, &ctx_p);
                        let ok2 = verify_twist_order_on_concrete_b(p, bd[1], ord_sex_b, &ctx_p);
                        assert!(ok1 && ok2, "sextic twist EC verify failed for {}", spec.id);
                        (bd[5], bd[1], ok1, ok2)
                    };

                let (b_cub_a, b_cub_b, v_ca, v_cb) =
                    if verify_twist_order_on_concrete_b(p, bd[2], ord_cub_a, &ctx_p)
                        && verify_twist_order_on_concrete_b(p, bd[4], ord_cub_b, &ctx_p)
                    {
                        (bd[2], bd[4], true, true)
                    } else {
                        let ok1 = verify_twist_order_on_concrete_b(p, bd[4], ord_cub_a, &ctx_p);
                        let ok2 = verify_twist_order_on_concrete_b(p, bd[2], ord_cub_b, &ctx_p);
                        assert!(ok1 && ok2, "cubic twist EC verify failed for {}", spec.id);
                        (bd[4], bd[2], ok1, ok2)
                    };

                let twist_meta = vec![
                    ("E0".to_string(), "Curve (d=0)".to_string(), ord_e0, bd[0], v_e0),
                    ("E3".to_string(), "Quadratic (d=3)".to_string(), ord_e3, bd[3], v_e3),
                    ("E1".to_string(), "Sextic (-(t+3s)/2)".to_string(), ord_sex_a, b_sex_a, v_sa),
                    ("E5".to_string(), "Sextic (-(t-3s)/2)".to_string(), ord_sex_b, b_sex_b, v_sb),
                    ("E2".to_string(), "Cubic (+(t+3s)/2)".to_string(), ord_cub_a, b_cub_a, v_ca),
                    ("E4".to_string(), "Cubic (+(t-3s)/2)".to_string(), ord_cub_b, b_cub_b, v_cb),
                ];

                let glv = audit_glv_curve(p, spec.b, n, spec.bits);

                PreCurveData {
                    spec: spec.clone(),
                    p,
                    n,
                    p_prime,
                    n_prime,
                    p_mod_12,
                    trace_t,
                    hasse_ratio,
                    anomalous_gap_bits,
                    cm_s,
                    cm_verified,
                    twist_meta,
                    glv,
                }
            }));
        }
        for (i, h) in handles.into_iter().enumerate() {
            pre_data[i] = Some(h.join().expect("pre_data worker panicked"));
        }
    });
    let pre_data: Vec<PreCurveData> = pre_data.into_iter().map(Option::unwrap).collect();

    // Phase 2: Build all 48 factoring jobs (6 curves * (6 twists + n-1 + n+1)) and work-steal on 32 cores!
    let mut jobs = Vec::with_capacity(pre_data.len() * 8);
    for (ci, pd) in pre_data.iter().enumerate() {
        for (ti, (_, _, ord, _, _)) in pd.twist_meta.iter().enumerate() {
            jobs.push(FactorJob {
                curve_idx: ci,
                slot: ti,
                target: *ord,
                known_prime: ti == 0,
            });
        }
        jobs.push(FactorJob {
            curve_idx: ci,
            slot: 6,
            target: pd.n.sub_checked(U512::ONE),
            known_prime: false,
        });
        jobs.push(FactorJob {
            curve_idx: ci,
            slot: 7,
            target: pd.n.add_checked(U512::ONE),
            known_prime: false,
        });
    }

    let n_jobs = jobs.len();
    let job_results: Vec<std::sync::Mutex<Option<Factorization>>> =
        (0..n_jobs).map(|_| std::sync::Mutex::new(None)).collect();
    let next_idx = AtomicUsize::new(0);
    let n_workers = cfg.threads.min(n_jobs).max(1);

    std::thread::scope(|scope| {
        for _ in 0..n_workers {
            let jobs_ref = &jobs;
            let res_ref = &job_results;
            let idx_ref = &next_idx;
            let primes_ref = &primes_table;
            let p1_b1 = cfg.p1_b1;
            let rho_iters = cfg.rho_iters_per_seed;
            let rho_seeds = cfg.rho_seeds;
            scope.spawn(move || loop {
                let idx = idx_ref.fetch_add(1, AtomicOrdering::Relaxed);
                if idx >= jobs_ref.len() {
                    break;
                }
                let job = &jobs_ref[idx];
                let fac = if job.known_prime {
                    Factorization {
                        target: job.target,
                        primes: vec![(job.target, 1)],
                        composites: Vec::new(),
                    }
                } else {
                    factor_u512(job.target, primes_ref, p1_b1, rho_iters, rho_seeds)
                };
                *res_ref[idx].lock().unwrap() = Some(fac);
            });
        }
    });

    // Organize factorizations by [curve_idx][slot]
    let mut facs: Vec<Vec<Option<Factorization>>> = (0..pre_data.len())
        .map(|_| (0..8).map(|_| None).collect())
        .collect();
    for (idx, job) in jobs.iter().enumerate() {
        facs[job.curve_idx][job.slot] = job_results[idx].lock().unwrap().take();
    }

    // Phase 3: Assemble TwistAudit, CheonAudit, MOVAudit, and security flags per curve.
    let mut curves_out = Vec::with_capacity(pre_data.len());
    for (ci, pd) in pre_data.into_iter().enumerate() {
        let mut twists = Vec::with_capacity(6);
        for ti in 0..6 {
            let (code, kind, order, concrete_b, ec_verified) = pd.twist_meta[ti].clone();
            let fac = facs[ci][ti].take().unwrap();

            // Determine largest factor and exact cofactor:
            // If there is an unfactored composite larger than all known primes, note it explicitly!
            let max_prime = fac.primes.iter().map(|&(q, _)| q).max().unwrap_or(U512::ONE);
            let max_comp = fac
                .composites
                .iter()
                .map(|&(c, _)| c)
                .max()
                .unwrap_or(U512::ZERO);

            let trial_bits = (cfg.trial_limit as f64).log2();
            let (largest_factor, is_proven_prime, q_max_ub_bits) = if max_prime >= max_comp {
                (max_prime, true, max_prime.log2_approx())
            } else {
                // Proven composite C_max with no prime factor <= trial_limit:
                // its largest prime factor strictly satisfies q_max < C_max / trial_limit.
                let ub = (max_comp.log2_approx() - trial_bits).max(max_prime.log2_approx());
                (max_comp, false, ub)
            };

            let (cofactor, rem) = order.div_rem(largest_factor);
            assert!(rem.is_zero());
            let largest_factor_bits = largest_factor.log2_approx();
            let rho_sec_bits = 0.5 * largest_factor_bits;
            let rho_sec_upper_bound_bits = 0.5 * q_max_ub_bits;

            twists.push(TwistAudit {
                code,
                kind,
                order,
                concrete_b,
                ec_verified,
                fac,
                largest_known_prime: largest_factor,
                largest_factor_is_proven_prime: is_proven_prime,
                largest_factor_bits,
                q_max_upper_bound_bits: q_max_ub_bits,
                cofactor,
                rho_sec_bits,
                rho_sec_upper_bound_bits,
            });
        }

        let nm1_fac = facs[ci][6].take().unwrap();
        let np1_fac = facs[ci][7].take().unwrap();
        let mov = audit_mov(pd.p, pd.n, &nm1_fac, cfg.mov_scan_limit);
        let cheon_nm1 = compute_cheon_audit("n - 1", pd.n, nm1_fac);
        let cheon_np1 = compute_cheon_audit("n + 1", pd.n, np1_fac);

        let raw_rho_bits = 0.5 * pd.n.log2_approx();
        let glv6_rho_bits = raw_rho_bits - 0.5 * (6.0f64).log2();

        // Worst twist among all 6 by proven exact rho (prime) or proven strict upper bound (composite).
        let mut worst_twist_idx = 0usize;
        let mut worst_sec = f64::INFINITY;
        for (ti, tw) in twists.iter().enumerate() {
            let s = tw.rho_sec_upper_bound_bits;
            if s < worst_sec {
                worst_sec = s;
                worst_twist_idx = ti;
            }
        }

        // Security flags & anomaly detector
        let mut flags = Vec::new();
        let quad = &twists[1];
        let safe_twist_floor = (pd.spec.bits as f64) / 2.0 - 28.0; // 100 bits for 256-bit (SafeCurves), 164 bits for 384-bit
        if quad.rho_sec_upper_bound_bits < safe_twist_floor {
            flags.push(format!(
                "WEAK QUAD TWIST (E3): {:.2}b (< {:.0}b threshold, cofactor={})",
                quad.rho_sec_upper_bound_bits,
                safe_twist_floor,
                quad.cofactor.to_dec()
            ));
        } else if quad.cofactor > U512::from_u64(1000) {
            flags.push(format!(
                "LARGE QUAD TWIST COFACTOR (E3): h3={} ({:.2}b rho, -{:.2}b vs curve)",
                quad.cofactor.to_dec(),
                quad.rho_sec_bits,
                raw_rho_bits - quad.rho_sec_bits
            ));
        }

        let worst_tw = &twists[worst_twist_idx];
        let worst_tag = if worst_tw.largest_factor_is_proven_prime {
            format!("={:.2}b", worst_tw.rho_sec_upper_bound_bits)
        } else {
            format!("<{:.2}b", worst_tw.rho_sec_upper_bound_bits)
        };
        if worst_tw.rho_sec_upper_bound_bits < safe_twist_floor {
            flags.push(format!(
                "WEAK {} TWIST ({}): {} [{}]",
                worst_tw.code,
                worst_tw.kind,
                worst_tag,
                worst_tw.fac.summary_str()
            ));
        } else if raw_rho_bits - worst_tw.rho_sec_upper_bound_bits > 15.0 {
            flags.push(format!(
                "SMOOTH {} TWIST ({}): {} [{}]",
                worst_tw.code,
                worst_tw.kind,
                worst_tag,
                worst_tw.fac.summary_str()
            ));
        }

        if cheon_nm1.flagged {
            flags.push(format!(
                "CHEON n-1 DROP: -{:.2}b (sqrt) / -{:.2}b (SDH) [d≈2^{:.1}]",
                cheon_nm1.drop_sqrt_bits, cheon_nm1.drop_sdh_bits, cheon_nm1.best_d_sqrt_bits
            ));
        }
        if cheon_np1.flagged {
            flags.push(format!(
                "CHEON n+1 DROP: -{:.2}b (sqrt) / -{:.2}b (SDH) [d≈2^{:.1}]",
                cheon_np1.drop_sqrt_bits, cheon_np1.drop_sdh_bits, cheon_np1.best_d_sqrt_bits
            ));
        }
        if !mov.passed_small_k_scan {
            flags.push(format!("LOW MOV EMBEDDING DEGREE k={:?}", mov.small_k_found));
        }
        if !pd.glv.babai_fits_half_bits {
            flags.push(format!(
                "GLV BABAI BOUND EXCEEDS 2^{}: 2^{:.2}",
                pd.glv.half_bits, pd.glv.babai_linf_log2
            ));
        }
        if flags.is_empty() {
            flags.push("CLEAN (no threshold violations)".to_string());
        }

        curves_out.push(CurveAuditResult {
            id: pd.spec.id.to_string(),
            name: pd.spec.name.to_string(),
            bits: pd.spec.bits,
            p_formula_desc: pd.spec.p_formula_desc.to_string(),
            p: pd.p,
            b: pd.spec.b,
            n: pd.n,
            p_prime: pd.p_prime,
            n_prime: pd.n_prime,
            p_mod_12: pd.p_mod_12,
            trace_t: pd.trace_t,
            hasse_ratio: pd.hasse_ratio,
            anomalous_gap_bits: pd.anomalous_gap_bits,
            cm_s: pd.cm_s,
            cm_verified: pd.cm_verified,
            raw_rho_bits,
            glv6_rho_bits,
            twists,
            quad_twist_idx: 1,
            worst_twist_idx,
            cheon_nm1,
            cheon_np1,
            mov,
            glv: pd.glv,
            flags,
        });
    }

    let report = CurveAuditReport {
        elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
        threads: cfg.threads,
        trial_limit: cfg.trial_limit,
        p1_b1: cfg.p1_b1,
        rho_budget_per_composite: cfg.rho_iters_per_seed * (cfg.rho_seeds as u64),
        curves: curves_out,
    };

    if let Some(ref path) = cfg.out_path {
        write_audit_json(&report, path);
    }

    report
}

// ---------------------------------------------------------------------------
// Console Printing & JSON Export
// ---------------------------------------------------------------------------

pub fn print_curve_audit_report(rep: &CurveAuditReport) {
    println!("==============================================================================================================");
    println!(
        "  curve-audit — Exact 384-Bit Security Auditor [{:.1} ms, {} threads, trial<={}, p-1 B1={}, rho={}M]",
        rep.elapsed_ms,
        rep.threads,
        rep.trial_limit,
        rep.p1_b1,
        rep.rho_budget_per_composite / 1_000_000
    );
    println!("==============================================================================================================");

    println!();
    println!("--- 1. Algebraic Core, CM Norm (4p = t^2 + 3s^2) & Frobenius Margin ---");
    println!(
        "{:<27} | {:>3} | {:>2} | {:>5} | {:>7} | {:>8} | {:>9} | {:>8}",
        "Curve", "b", "b0", "Prime", "p%12=7", "4p=t2+3s2", "|t|/2√p", "log2|p-n|"
    );
    println!("{}", "-".repeat(90));
    for c in &rep.curves {
        println!(
            "{:<27} | {:>3} | {:>2} | {:>5} | {:>7} | {:>9} | {:>9.6} | {:>8.2}",
            c.name,
            c.bits,
            c.b,
            if c.p_prime && c.n_prime { "OK" } else { "FAIL" },
            if c.p_mod_12 == 7 { "YES" } else { "NO" },
            if c.cm_verified { "EXACT" } else { "FAIL" },
            c.hasse_ratio,
            c.anomalous_gap_bits
        );
    }

    println!();
    println!("--- 2. ALL SIX j=0 Twists Audit (EC-Verified on Concrete y^2 = x^3 + b*g^d mod p) ---");
    for c in &rep.curves {
        println!();
        println!("  >> {}  [p = {}, b = {}]", c.name, c.p_formula_desc, c.b);
        println!(
            "     {:<4} | {:<18} | {:>4} | {:>7} | {:>8} | {:>12} | {}",
            "Code", "Twist", "EC", "q_max_b", "Rho(b)", "Cofactor", "Factorization"
        );
        for tw in &c.twists {
            let cof_str = if tw.cofactor.bit_len() <= 38 {
                tw.cofactor.to_dec()
            } else {
                format!("~2^{:.1}", tw.cofactor.log2_approx())
            };
            let rho_str = if tw.largest_factor_is_proven_prime {
                format!("={:.2}", tw.rho_sec_upper_bound_bits)
            } else {
                format!("<{:.2}", tw.rho_sec_upper_bound_bits)
            };
            println!(
                "     {:<4} | {:<18} | {:>4} | {:>7.2} | {:>8} | {:>12} | {}",
                tw.code,
                tw.kind,
                if tw.ec_verified { "OK" } else { "FAIL" },
                tw.largest_factor_bits,
                rho_str,
                cof_str,
                tw.fac.summary_str()
            );
        }
    }

    println!();
    println!("--- 3. Cheon's Attack Audit (n - 1 & n + 1 Smoothness) ---");
    println!(
        "{:<27} | {:>5} | {:>8} | {:>10} | {:>10} | {:>10} | {:>4} | {}",
        "Curve", "Kind", "RawRho", "Cheon(√)", "Drop(√)", "Cheon(SDH)", "Comp", "Factorization"
    );
    println!("{}", "-".repeat(120));
    for c in &rep.curves {
        for ch in [&c.cheon_nm1, &c.cheon_np1] {
            println!(
                "{:<27} | {:>5} | {:>8.2} | {:>10.2} | {:>+10.2} | {:>10.2} | {:>4} | {}",
                c.name,
                ch.label,
                c.raw_rho_bits,
                ch.sec_sqrt_bits,
                -ch.drop_sqrt_bits,
                ch.sec_sdh_bits,
                if ch.fac.is_complete() { "FULL" } else { "PART" },
                ch.fac.summary_str()
            );
        }
    }

    println!();
    println!("--- 4. MOV Embedding Degree & GLV 2D Lattice Geometry ---");
    println!(
        "{:<27} | {:>8} | {:>9} | {:>9} | {:>7} | {:>7} | {:>7} | {:>9} | {:>9}",
        "Curve", "MOV>100k", "ord_n(p)b", "Index", "log2|v1|", "log2|v2|", "v2/v1", "OrthDef", "BabaiLinf"
    );
    println!("{}", "-".repeat(116));
    for c in &rep.curves {
        let idx_str = if c.mov.index_n_minus_1_div_ord.bit_len() <= 28 {
            c.mov.index_n_minus_1_div_ord.to_dec()
        } else {
            format!("2^{:.1}", c.mov.index_n_minus_1_div_ord.log2_approx())
        };
        let ord_tag = if c.mov.exact_order_known {
            format!("{:.2}=", c.mov.log2_order_or_multiple)
        } else {
            format!("{:.2}*", c.mov.log2_order_or_multiple)
        };
        println!(
            "{:<27} | {:>8} | {:>9} | {:>9} | {:>7.2} | {:>7.2} | {:>7.4} | {:>9.6} | 2^{:<6.2}{}",
            c.name,
            if c.mov.passed_small_k_scan { "PASS" } else { "FAIL" },
            ord_tag,
            idx_str,
            c.glv.log2_norm_v1,
            c.glv.log2_norm_v2,
            c.glv.aspect_ratio,
            c.glv.orthogonality_defect,
            c.glv.babai_linf_log2,
            if c.glv.babai_fits_half_bits { "" } else { "!" }
        );
    }

    println!();
    println!("--- 5. Automated Security Flags & Warnings ---");
    for c in &rep.curves {
        println!("  * {:<28}: {}", c.name, c.flags.join(" | "));
    }
}

fn json_escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

fn write_audit_json(rep: &CurveAuditReport, path: &str) {
    if let Some(parent) = Path::new(path).parent() {
        let _ = fs::create_dir_all(parent);
    }
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!("  \"elapsed_ms\": {:.3},\n", rep.elapsed_ms));
    out.push_str(&format!("  \"threads\": {},\n", rep.threads));
    out.push_str(&format!("  \"trial_limit\": {},\n", rep.trial_limit));
    out.push_str(&format!("  \"p1_b1\": {},\n", rep.p1_b1));
    out.push_str(&format!(
        "  \"rho_budget_per_composite\": {},\n",
        rep.rho_budget_per_composite
    ));
    out.push_str("  \"curves\": [\n");
    for (ci, c) in rep.curves.iter().enumerate() {
        let c_comma = if ci + 1 < rep.curves.len() { "," } else { "" };
        out.push_str("    {\n");
        out.push_str(&format!("      \"id\": \"{}\",\n", json_escape(&c.id)));
        out.push_str(&format!("      \"name\": \"{}\",\n", json_escape(&c.name)));
        out.push_str(&format!("      \"bits\": {},\n", c.bits));
        out.push_str(&format!("      \"b\": {},\n", c.b));
        out.push_str(&format!("      \"p\": \"{}\",\n", c.p.to_hex_compact()));
        out.push_str(&format!("      \"n\": \"{}\",\n", c.n.to_hex_compact()));
        out.push_str(&format!("      \"trace_t\": \"{}\",\n", c.trace_t.to_signed_hex()));
        out.push_str(&format!("      \"cm_s\": \"{}\",\n", c.cm_s.to_hex_compact()));
        out.push_str(&format!("      \"cm_verified\": {},\n", c.cm_verified));
        out.push_str(&format!("      \"hasse_ratio\": {:.6},\n", c.hasse_ratio));
        out.push_str(&format!("      \"anomalous_gap_bits\": {:.4},\n", c.anomalous_gap_bits));
        out.push_str(&format!("      \"raw_rho_bits\": {:.4},\n", c.raw_rho_bits));
        out.push_str(&format!("      \"glv6_rho_bits\": {:.4},\n", c.glv6_rho_bits));
        out.push_str(&format!("      \"quad_twist_idx\": {},\n", c.quad_twist_idx));
        out.push_str(&format!("      \"worst_twist_idx\": {},\n", c.worst_twist_idx));

        out.push_str("      \"twists\": [\n");
        for (ti, tw) in c.twists.iter().enumerate() {
            let t_comma = if ti + 1 < c.twists.len() { "," } else { "" };
            out.push_str(&format!(
                "        {{\"code\": \"{}\", \"kind\": \"{}\", \"order\": \"{}\", \"concrete_b\": \"{}\", \"ec_verified\": {}, \"largest_factor\": \"{}\", \"largest_bits\": {:.4}, \"q_max_ub_bits\": {:.4}, \"proven_prime\": {}, \"rho_sec_bits\": {:.4}, \"rho_ub_bits\": {:.4}, \"cofactor\": \"{}\", \"factorization\": \"{}\"}}{}\n",
                json_escape(&tw.code),
                json_escape(&tw.kind),
                tw.order.to_hex_compact(),
                tw.concrete_b.to_hex_compact(),
                tw.ec_verified,
                tw.largest_known_prime.to_hex_compact(),
                tw.largest_factor_bits,
                tw.q_max_upper_bound_bits,
                tw.largest_factor_is_proven_prime,
                tw.rho_sec_bits,
                tw.rho_sec_upper_bound_bits,
                tw.cofactor.to_dec(),
                json_escape(&tw.fac.summary_str()),
                t_comma
            ));
        }
        out.push_str("      ],\n");

        out.push_str(&format!(
            "      \"cheon_nm1\": {{\"complete\": {}, \"sec_sqrt\": {:.4}, \"drop_sqrt\": {:.4}, \"best_d_sqrt\": \"{}\", \"best_d_sqrt_bits\": {:.4}, \"sec_sdh\": {:.4}, \"drop_sdh\": {:.4}, \"best_d_sdh\": \"{}\", \"best_d_sdh_bits\": {:.4}, \"factorization\": \"{}\"}},\n",
            c.cheon_nm1.fac.is_complete(),
            c.cheon_nm1.sec_sqrt_bits,
            c.cheon_nm1.drop_sqrt_bits,
            c.cheon_nm1.best_d_sqrt.to_hex_compact(),
            c.cheon_nm1.best_d_sqrt_bits,
            c.cheon_nm1.sec_sdh_bits,
            c.cheon_nm1.drop_sdh_bits,
            c.cheon_nm1.best_d_sdh.to_hex_compact(),
            c.cheon_nm1.best_d_sdh_bits,
            json_escape(&c.cheon_nm1.fac.summary_str()),
        ));
        out.push_str(&format!(
            "      \"cheon_np1\": {{\"complete\": {}, \"sec_sqrt\": {:.4}, \"drop_sqrt\": {:.4}, \"best_d_sqrt\": \"{}\", \"best_d_sqrt_bits\": {:.4}, \"sec_sdh\": {:.4}, \"drop_sdh\": {:.4}, \"best_d_sdh\": \"{}\", \"best_d_sdh_bits\": {:.4}, \"factorization\": \"{}\"}},\n",
            c.cheon_np1.fac.is_complete(),
            c.cheon_np1.sec_sqrt_bits,
            c.cheon_np1.drop_sqrt_bits,
            c.cheon_np1.best_d_sqrt.to_hex_compact(),
            c.cheon_np1.best_d_sqrt_bits,
            c.cheon_np1.sec_sdh_bits,
            c.cheon_np1.drop_sdh_bits,
            c.cheon_np1.best_d_sdh.to_hex_compact(),
            c.cheon_np1.best_d_sdh_bits,
            json_escape(&c.cheon_np1.fac.summary_str()),
        ));
        out.push_str(&format!(
            "      \"mov\": {{\"scan_limit\": {}, \"passed_small_k\": {}, \"exact\": {}, \"order\": \"{}\", \"log2_ord\": {:.4}, \"index\": \"{}\"}},\n",
            c.mov.scan_limit,
            c.mov.passed_small_k_scan,
            c.mov.exact_order_known,
            c.mov.order_or_multiple.to_hex_compact(),
            c.mov.log2_order_or_multiple,
            c.mov.index_n_minus_1_div_ord.to_dec(),
        ));
        out.push_str(&format!(
            "      \"glv\": {{\"beta\": \"{}\", \"lambda\": \"{}\", \"generator\": [\"{}\", \"{}\"], \"v1\": [\"{}\", \"{}\"], \"v2\": [\"{}\", \"{}\"], \"log2_v1\": {:.4}, \"log2_v2\": {:.4}, \"aspect\": {:.6}, \"orth_defect\": {:.6}, \"babai_linf\": \"{}\", \"babai_linf_log2\": {:.4}, \"babai_fits_half\": {}}},\n",
            c.glv.beta.to_hex_compact(),
            c.glv.lambda.to_hex_compact(),
            c.glv.generator.0.to_hex_compact(),
            c.glv.generator.1.to_hex_compact(),
            c.glv.v1.0.to_signed_hex(),
            c.glv.v1.1.to_signed_hex(),
            c.glv.v2.0.to_signed_hex(),
            c.glv.v2.1.to_signed_hex(),
            c.glv.log2_norm_v1,
            c.glv.log2_norm_v2,
            c.glv.aspect_ratio,
            c.glv.orthogonality_defect,
            c.glv.babai_linf_bound.to_hex_compact(),
            c.glv.babai_linf_log2,
            c.glv.babai_fits_half_bits,
        ));
        let flag_json: Vec<String> = c
            .flags
            .iter()
            .map(|f| format!("\"{}\"", json_escape(f)))
            .collect();
        out.push_str(&format!("      \"flags\": [{}]\n", flag_json.join(", ")));
        out.push_str(&format!("    }}{}\n", c_comma));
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
    use crate::secp;

    #[test]
    fn test_u512_montgomery_and_miller_rabin_exact() {
        let p256 = U512::from_hex(AUDIT_CURVES[0].p_hex);
        let n256 = U512::from_hex(AUDIT_CURVES[0].n_hex);
        let p384 = U512::from_hex(AUDIT_CURVES[2].p_hex);

        // Verify Montgomery multiplication against exact U1024 div_rem on 256-bit and 384-bit moduli.
        for &m in &[p256, n256, p384] {
            let ctx = MontCtx::new(m);
            let a = U512::from_hex(
                "0x123456789abcdef0fedcba98765432100123456789abcdef01122334455667788",
            );
            let b = U512::from_hex(
                "0xfedcba9876543210112233445566778899aabbccddeeff00123456789abcdef1",
            );
            let prod_mont = ctx.from_mont(ctx.mul(ctx.to_mont(a), ctx.to_mont(b)));
            let (_, prod_exact) = a.mul_wide(b).div_rem(U1024::from_u512(m));
            assert_eq!(prod_mont, prod_exact.to_u512_checked());

            // Verify Fermat's little theorem a^(m-1) == 1 mod m for prime m.
            let fermat = mod_pow_odd(a, m.sub_checked(U512::ONE), m);
            assert_eq!(fermat, U512::ONE);
            assert!(is_probable_prime_25(m));
        }

        // Composite checks (including Carmichael numbers 561, 1729, 341550071728321)
        assert!(!is_probable_prime_25(U512::from_u64(561)));
        assert!(!is_probable_prime_25(U512::from_u64(1729)));
        assert!(!is_probable_prime_25(U512::from_u64(341_550_071_728_321)));
        assert!(!is_probable_prime_25(p256.add_checked(U512::from_u64(2))));
    }

    #[test]
    fn test_secp256k1_cm_norm_glv_and_gauss_lagrange_match_secp_constants() {
        let spec = &AUDIT_CURVES[0];
        let p = U512::from_hex(spec.p_hex);
        let n = U512::from_hex(spec.n_hex);
        let p_plus_1 = p.add_checked(U512::ONE);
        let t = I512::signed_diff(p_plus_1, n);
        let four_p = p.mul_u64(4);
        let (s_sq, rem3) = four_p.sub_checked(t.mag.mul_checked(t.mag)).div_rem_u64(3);
        assert_eq!(rem3, 0);
        let s = s_sq.isqrt();
        assert_eq!(s.mul_checked(s), s_sq);
        assert_eq!(t.mag.mul_checked(t.mag).add_checked(s_sq.mul_u64(3)), four_p);

        // Verify GLV (beta, lambda) matches secp::BETA and secp::LAM bit-for-bit!
        let glv = audit_glv_curve(p, spec.b, n, spec.bits);
        let expected_beta = U512::from_hex(&secp::BETA.to_hex());
        let expected_lam = U512::from_hex(&secp::LAM.to_hex());
        assert_eq!(glv.beta, expected_beta);
        assert_eq!(glv.lambda, expected_lam);
        // Standard secp256k1 shortest GLV vector has norm ~2^128.0 and Babai bound < 2^128.
        assert!(glv.log2_norm_v1 > 127.5 && glv.log2_norm_v1 < 128.5);
        assert!(glv.aspect_ratio >= 1.0 && glv.aspect_ratio < 1.25);
        assert!(glv.orthogonality_defect >= 1.0 && glv.orthogonality_defect <= 1.155);
    }

    #[test]
    fn test_factorization_trial_p1_and_brent_rho() {
        let primes = sieve_primes(10_000);
        // Product of 3 primes: 10007 * 1_000_003 * 1_000_033 (exceeds trial limit 10_000!)
        let q1 = U512::from_u64(10_007);
        let q2 = U512::from_u64(1_000_003);
        let q3 = U512::from_u64(1_000_033);
        let prod = q1.mul_checked(q2).mul_checked(q3);
        let fac = factor_u512(prod, &primes, 10_000, 50_000, 4);
        assert!(fac.is_complete());
        assert!(fac.verify_product());
        assert_eq!(fac.primes, vec![(q1, 1), (q2, 1), (q3, 1)]);
    }
}
