use std::fmt;

/// Exact 256-bit unsigned integer stored in little-endian 64-bit limbs.
/// Bit `i` (0 <= i < 256) is `(self.0[i / 64] >> (i % 64)) & 1`, matching Lean's `Nat.testBit`.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Default)]
pub struct U256(pub [u64; 4]);

/// `p = 2^256 - 2^32 - 977`
pub const P: U256 = U256([
    0xFFFF_FFFE_FFFF_FC2F,
    0xFFFF_FFFF_FFFF_FFFF,
    0xFFFF_FFFF_FFFF_FFFF,
    0xFFFF_FFFF_FFFF_FFFF,
]);

/// `2^256 - p = 2^32 + 977`
pub const C_P: u64 = 0x0000_0001_0000_03D1;

/// `n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141`
pub const N: U256 = U256([
    0xBFD2_5E8C_D036_4141,
    0xBAAE_DCE6_AF48_A03B,
    0xFFFF_FFFF_FFFF_FFFE,
    0xFFFF_FFFF_FFFF_FFFF,
]);

/// `2^256 - n = 0x14551231950B75FC4402DA1732FC9BEBF` (also the lower bound of the unique recovery range)
pub const C_N: U256 = U256([
    0x402D_A173_2FC9_BEBF,
    0x4551_2319_50B7_5FC4,
    0x0000_0000_0000_0001,
    0x0000_0000_0000_0000,
]);

/// Generator `G` x-coordinate
pub const GX: U256 = U256([
    0x59F2_815B_16F8_1798,
    0x029B_FCDB_2DCE_28D9,
    0x55A0_6295_CE87_0B07,
    0x79BE_667E_F9DC_BBAC,
]);

/// Generator `G` y-coordinate
pub const GY: U256 = U256([
    0x9C47_D08F_FB10_D4B8,
    0xFD17_B448_A685_5419,
    0x5DA4_FBFC_0E11_08A8,
    0x483A_DA77_26A3_C465,
]);

/// GLV cube root of unity `beta` in `F_p`
pub const BETA: U256 = U256([
    0xC139_6C28_7195_01EE,
    0x9CF0_4975_12F5_8995,
    0x6E64_479E_AC34_34E9,
    0x7AE9_6A2B_657C_0710,
]);

/// GLV eigenvalue `lam` in `F_n` (`lam * G = (beta * Gx, Gy)`)
pub const LAM: U256 = U256([
    0xDF02_967C_1B23_BD72,
    0x122E_22EA_2081_6678,
    0xA526_1C02_8812_645A,
    0x5363_AD4C_C05C_30E0,
]);

/// `(p - 1) / 2` for Euler's criterion
#[allow(dead_code)]
pub const P_MINUS_1_DIV_2: U256 = U256([
    0xFFFF_FFFF_7FFF_FE17,
    0xFFFF_FFFF_FFFF_FFFF,
    0xFFFF_FFFF_FFFF_FFFF,
    0x7FFF_FFFF_FFFF_FFFF,
]);

/// `(p + 1) / 4` for square root mod `p` (since `p ≡ 3 (mod 4)`)
#[allow(dead_code)]
pub const P_PLUS_1_DIV_4: U256 = U256([
    0xFFFF_FFFF_BFFF_FF0C,
    0xFFFF_FFFF_FFFF_FFFF,
    0xFFFF_FFFF_FFFF_FFFF,
    0x3FFF_FFFF_FFFF_FFFF,
]);

impl Ord for U256 {
    #[inline]
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        for i in (0..4).rev() {
            if self.0[i] != other.0[i] {
                return self.0[i].cmp(&other.0[i]);
            }
        }
        std::cmp::Ordering::Equal
    }
}

impl PartialOrd for U256 {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Debug for U256 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "0x{:016x}{:016x}{:016x}{:016x}",
            self.0[3], self.0[2], self.0[1], self.0[0]
        )
    }
}

impl fmt::Display for U256 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self, f)
    }
}

impl U256 {
    pub const ZERO: U256 = U256([0, 0, 0, 0]);
    pub const ONE: U256 = U256([1, 0, 0, 0]);
    pub const SEVEN: U256 = U256([7, 0, 0, 0]);

    #[inline]
    pub const fn from_u64(v: u64) -> Self {
        U256([v, 0, 0, 0])
    }

    #[allow(dead_code)]
    pub fn from_hex(s: &str) -> Self {
        let hex = s.trim().strip_prefix("0x").or_else(|| s.trim().strip_prefix("0X")).unwrap_or(s.trim());
        assert!(hex.len() <= 64, "hex string too long for U256");
        let mut padded = [b'0'; 64];
        let start = 64 - hex.len();
        padded[start..].copy_from_slice(hex.as_bytes());
        let mut limbs = [0u64; 4];
        for i in 0..4 {
            let chunk = std::str::from_utf8(&padded[(3 - i) * 16..(4 - i) * 16]).unwrap();
            limbs[i] = u64::from_str_radix(chunk, 16).expect("invalid hex");
        }
        U256(limbs)
    }

    pub fn to_hex(&self) -> String {
        format!(
            "0x{:016x}{:016x}{:016x}{:016x}",
            self.0[3], self.0[2], self.0[1], self.0[0]
        )
    }

    #[inline]
    pub const fn is_zero(&self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0
    }

    #[inline]
    pub const fn test_bit(&self, bit: usize) -> bool {
        ((self.0[bit >> 6] >> (bit & 63)) & 1) != 0
    }

    #[inline]
    pub fn trailing_zeros(&self) -> u32 {
        if self.0[0] != 0 {
            return self.0[0].trailing_zeros();
        }
        if self.0[1] != 0 {
            return 64 + self.0[1].trailing_zeros();
        }
        if self.0[2] != 0 {
            return 128 + self.0[2].trailing_zeros();
        }
        if self.0[3] != 0 {
            return 192 + self.0[3].trailing_zeros();
        }
        256
    }

    #[inline]
    pub fn shr_assign(&mut self, shift: u32) {
        if shift == 0 {
            return;
        }
        if shift >= 256 {
            self.0 = [0; 4];
            return;
        }
        let word_shift = (shift >> 6) as usize;
        let bit_shift = shift & 63;
        if bit_shift == 0 {
            for i in 0..(4 - word_shift) {
                self.0[i] = self.0[i + word_shift];
            }
            for i in (4 - word_shift)..4 {
                self.0[i] = 0;
            }
        } else {
            let inv = 64 - bit_shift;
            for i in 0..(4 - word_shift) {
                let lo = self.0[i + word_shift] >> bit_shift;
                let hi = if i + word_shift + 1 < 4 {
                    self.0[i + word_shift + 1] << inv
                } else {
                    0
                };
                self.0[i] = lo | hi;
            }
            for i in (4 - word_shift)..4 {
                self.0[i] = 0;
            }
        }
    }

    #[inline]
    pub fn adc(self, rhs: Self) -> (Self, bool) {
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        for i in 0..4 {
            let sum = (self.0[i] as u128) + (rhs.0[i] as u128) + carry;
            out[i] = sum as u64;
            carry = sum >> 64;
        }
        (U256(out), carry != 0)
    }

    #[inline]
    pub fn sbb(self, rhs: Self) -> (Self, bool) {
        let mut out = [0u64; 4];
        let mut borrow = 0u64;
        for i in 0..4 {
            let (d1, b1) = self.0[i].overflowing_sub(rhs.0[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            out[i] = d2;
            borrow = (b1 as u64) + (b2 as u64);
        }
        (U256(out), borrow != 0)
    }

    #[inline]
    pub fn wrapping_sub(self, rhs: Self) -> Self {
        self.sbb(rhs).0
    }

    /// Exact bitwise partial order `a ≤_bit b` (`(a & b) == a`).
    #[inline]
    pub const fn bit_le(self, rhs: Self) -> bool {
        (self.0[0] & rhs.0[0]) == self.0[0]
            && (self.0[1] & rhs.0[1]) == self.0[1]
            && (self.0[2] & rhs.0[2]) == self.0[2]
            && (self.0[3] & rhs.0[3]) == self.0[3]
    }

    /// True iff `2^256 - n <= self < n` (the unique 256-bit recovery range for `SolvesSecpExact`).
    #[inline]
    pub fn in_unique_range(&self) -> bool {
        *self >= C_N && *self < N
    }

    /// Divide `self` by small `d`, returning `(quotient, remainder)`.
    pub fn div_rem_u64(self, d: u64) -> (Self, u64) {
        let d128 = d as u128;
        let mut q = [0u64; 4];
        let mut rem = 0u128;
        for i in (0..4).rev() {
            let cur = (rem << 64) | (self.0[i] as u128);
            q[i] = (cur / d128) as u64;
            rem = cur % d128;
        }
        (U256(q), rem as u64)
    }

    /// Full 256x256 -> 512-bit unsigned multiplication.
    #[inline]
    pub fn mul_wide(self, rhs: Self) -> [u64; 8] {
        let mut t = [0u64; 8];
        for i in 0..4 {
            let ai = self.0[i] as u128;
            let mut carry = 0u128;
            for j in 0..4 {
                let prod = ai * (rhs.0[j] as u128) + (t[i + j] as u128) + carry;
                t[i + j] = prod as u64;
                carry = prod >> 64;
            }
            t[i + 4] = carry as u64;
        }
        t
    }

    /// Fast pseudo-Mersenne reduction of 512-bit `t` modulo `p = 2^256 - C_P`.
    #[inline]
    pub fn reduce_mod_p(t: [u64; 8]) -> Self {
        let c = C_P as u128;
        let mut r = [0u64; 4];
        let mut carry = 0u128;
        for i in 0..4 {
            let sum = (t[i] as u128) + (t[i + 4] as u128) * c + carry;
            r[i] = sum as u64;
            carry = sum >> 64;
        }
        // `carry < 2^34`, fold `carry * C_P` (< 2^67) back into `r`
        let fold = carry * c;
        let s0 = (r[0] as u128) + (fold as u64 as u128);
        r[0] = s0 as u64;
        let s1 = (r[1] as u128) + (fold >> 64) + (s0 >> 64);
        r[1] = s1 as u64;
        let s2 = (r[2] as u128) + (s1 >> 64);
        r[2] = s2 as u64;
        let s3 = (r[3] as u128) + (s2 >> 64);
        r[3] = s3 as u64;
        let overflow = (s3 >> 64) as u64;

        let mut res = U256(r);
        if overflow != 0 {
            // `overflow <= 1`, add `overflow * C_P` (equivalent to subtracting `p`)
            let (added, _) = res.adc(U256::from_u64(overflow * C_P));
            res = added;
        }
        if res >= P {
            res = res.wrapping_sub(P);
        }
        res
    }

    #[inline]
    pub fn add_mod_p(self, rhs: Self) -> Self {
        let (mut sum, carry) = self.adc(rhs);
        if carry || sum >= P {
            let (s2, _) = sum.adc(U256::from_u64(C_P));
            sum = s2;
        }
        sum
    }

    #[inline]
    pub fn sub_mod_p(self, rhs: Self) -> Self {
        let (diff, borrow) = self.sbb(rhs);
        if borrow {
            diff.wrapping_sub(U256::from_u64(C_P))
        } else {
            diff
        }
    }

    #[inline]
    pub fn neg_mod_p(self) -> Self {
        if self.is_zero() {
            U256::ZERO
        } else {
            P.wrapping_sub(self)
        }
    }

    #[inline]
    pub fn mul_mod_p(self, rhs: Self) -> Self {
        Self::reduce_mod_p(self.mul_wide(rhs))
    }

    #[inline]
    pub fn sqr_mod_p(self) -> Self {
        // Symmetric squaring: 6 off-diagonal muls + 4 diagonal muls.
        let a = self.0;
        let mut t = [0u64; 8];

        // Off-diagonal pairs (i < j)
        let p01 = (a[0] as u128) * (a[1] as u128);
        t[1] = p01 as u64;
        let carry = p01 >> 64;
        let p02 = (a[0] as u128) * (a[2] as u128) + carry;
        t[2] = p02 as u64;
        let carry = p02 >> 64;
        let p03 = (a[0] as u128) * (a[3] as u128) + carry;
        t[3] = p03 as u64;
        t[4] = (p03 >> 64) as u64;

        let p12 = (a[1] as u128) * (a[2] as u128) + (t[3] as u128);
        t[3] = p12 as u64;
        let carry = p12 >> 64;
        let p13 = (a[1] as u128) * (a[3] as u128) + (t[4] as u128) + carry;
        t[4] = p13 as u64;
        t[5] = (p13 >> 64) as u64;

        let p23 = (a[2] as u128) * (a[3] as u128) + (t[5] as u128);
        t[5] = p23 as u64;
        t[6] = (p23 >> 64) as u64;

        // Double off-diagonal sum
        t[7] = t[6] >> 63;
        t[6] = (t[6] << 1) | (t[5] >> 63);
        t[5] = (t[5] << 1) | (t[4] >> 63);
        t[4] = (t[4] << 1) | (t[3] >> 63);
        t[3] = (t[3] << 1) | (t[2] >> 63);
        t[2] = (t[2] << 1) | (t[1] >> 63);
        t[1] <<= 1;

        // Add diagonal squares a[i]^2
        let mut c = 0u128;
        for i in 0..4 {
            let sq = (a[i] as u128) * (a[i] as u128);
            let s0 = (t[2 * i] as u128) + (sq as u64 as u128) + c;
            t[2 * i] = s0 as u64;
            let s1 = (t[2 * i + 1] as u128) + (sq >> 64) + (s0 >> 64);
            t[2 * i + 1] = s1 as u64;
            c = s1 >> 64;
        }
        Self::reduce_mod_p(t)
    }

    /// Modular exponentiation `self^exp mod p`.
    pub fn pow_mod_p(self, exp: U256) -> Self {
        let mut res = U256::ONE;
        let mut base = self;
        for limb in exp.0 {
            let mut e = limb;
            for _ in 0..64 {
                if (e & 1) != 0 {
                    res = res.mul_mod_p(base);
                }
                base = base.sqr_mod_p();
                e >>= 1;
            }
        }
        res
    }

    /// Fast addition-chain inversion `self^(p - 2) mod p` (255 squarings + 15 muls).
    pub fn inv_mod_p(self) -> Self {
        if self.is_zero() {
            return U256::ZERO;
        }
        let sqr_n = |mut v: U256, n: usize| {
            for _ in 0..n {
                v = v.sqr_mod_p();
            }
            v
        };
        let x2 = self.sqr_mod_p().mul_mod_p(self); // 2^2 - 1
        let x3 = x2.sqr_mod_p().mul_mod_p(self); // 2^3 - 1
        let x6 = sqr_n(x3, 3).mul_mod_p(x3); // 2^6 - 1
        let x9 = sqr_n(x6, 3).mul_mod_p(x3); // 2^9 - 1
        let x11 = sqr_n(x9, 2).mul_mod_p(x2); // 2^11 - 1
        let x22 = sqr_n(x11, 11).mul_mod_p(x11); // 2^22 - 1
        let x44 = sqr_n(x22, 22).mul_mod_p(x22); // 2^44 - 1
        let x88 = sqr_n(x44, 44).mul_mod_p(x44); // 2^88 - 1
        let x176 = sqr_n(x88, 88).mul_mod_p(x88); // 2^176 - 1
        let x220 = sqr_n(x176, 44).mul_mod_p(x44); // 2^220 - 1
        let x223 = sqr_n(x220, 3).mul_mod_p(x3); // 2^223 - 1

        // p - 2 = (2^223 - 1)*2^33 + (2^22 - 1)*2^10 + 0b00_0010_1101
        // Wait: 0xFFFF_FFFE_FFFF_FC2D = 0b...1111_1110_1111_1111_1111_1111_1111_1100_0010_1101
        // Bit 32 is 0! Above bit 32 are 223 ones (bits 33..255).
        // Bits 31..10 are 22 ones (bits 10..31).
        // Bits 9..0 are 0x02D = 0b00_0010_1101 (bits 5, 3, 2, 0).
        let mut t = sqr_n(x223, 23); // shifts 223 ones to bits 23..245, bit 22 is 0
        t = t.mul_mod_p(x22); // sets bits 0..21
        t = sqr_n(t, 5); // bits 0..4 are 0 (so bits 9..5 are 0000_0 -> wait: need bit 5 = 1!)
        // Wait: after x22 (22 bits), total remaining bits are 10 (bits 9..0 = 0b0000101101).
        // Shift by 5 -> 5 zeros (bits 9..5? No: 0b0000_1 is 4 zeros then a 1!)
        t = t.mul_mod_p(self); // bit 5 (of 9..0) = 1
        t = sqr_n(t, 3); // bits 4,3,2 -> 0, 1, 1 -> add x2? Wait: 0b011 = 3 = x2!
        t = t.mul_mod_p(x2); // sets bits 3, 2
        t = sqr_n(t, 2); // bits 1, 0 -> 0, 1
        t.mul_mod_p(self)
    }

    /// Square root mod `p` (returns `Some(r)` with `r^2 ≡ self (mod p)` if QR, else `None`).
    #[allow(dead_code)]
    pub fn sqrt_mod_p(self) -> Option<Self> {
        let r = self.pow_mod_p(P_PLUS_1_DIV_4);
        if r.sqr_mod_p() == self {
            Some(r)
        } else {
            None
        }
    }

    /// Cube root mod `p` (since `p ≡ 7 (mod 9)`, `c^((p+2)/9)` is a cube root iff `c` is a cube).
    pub fn cbrt_mod_p(self) -> Option<Self> {
        let (exp, rem) = P.adc(U256::from_u64(2)).0.div_rem_u64(9);
        debug_assert_eq!(rem, 0);
        let r = self.pow_mod_p(exp);
        if r.sqr_mod_p().mul_mod_p(r) == self {
            Some(r)
        } else {
            None
        }
    }

    // ---- Modulo n arithmetic ----

    #[inline]
    pub fn add_mod_n(self, rhs: Self) -> Self {
        let (mut sum, carry) = self.adc(rhs);
        if carry || sum >= N {
            let (s2, _) = sum.adc(C_N);
            sum = s2;
        }
        sum
    }

    #[inline]
    #[allow(dead_code)]
    pub fn sub_mod_n(self, rhs: Self) -> Self {
        let (diff, borrow) = self.sbb(rhs);
        if borrow {
            diff.wrapping_sub(C_N)
        } else {
            diff
        }
    }

    #[inline]
    pub fn neg_mod_n(self) -> Self {
        if self.is_zero() {
            U256::ZERO
        } else {
            N.wrapping_sub(self)
        }
    }

    /// Exact multiplication modulo `n` using `2^256 ≡ C_N (mod n)`.
    pub fn mul_mod_n(self, rhs: Self) -> Self {
        let t = self.mul_wide(rhs);
        // Step 1: r = t[0..4] + t[4..8] * C_N (C_N has 3 non-zero limbs: [c0, c1, 1])
        let mut r = [0u64; 7];
        r[..4].copy_from_slice(&t[..4]);
        for i in 0..4 {
            let hi = t[4 + i] as u128;
            let mut carry = 0u128;
            for j in 0..3 {
                let prod = hi * (C_N.0[j] as u128) + (r[i + j] as u128) + carry;
                r[i + j] = prod as u64;
                carry = prod >> 64;
            }
            let mut k = i + 3;
            while carry != 0 {
                let s = (r[k] as u128) + carry;
                r[k] = s as u64;
                carry = s >> 64;
                k += 1;
            }
        }
        // Step 2: q = r[0..4] + r[4..7] * C_N (r[4..7] < 2^130, C_N < 2^129 => prod < 2^259)
        let mut q = [0u64; 6];
        q[..4].copy_from_slice(&r[..4]);
        for i in 0..3 {
            let hi = r[4 + i] as u128;
            let mut carry = 0u128;
            for j in 0..3 {
                let prod = hi * (C_N.0[j] as u128) + (q[i + j] as u128) + carry;
                q[i + j] = prod as u64;
                carry = prod >> 64;
            }
            let mut k = i + 3;
            while carry != 0 {
                let s = (q[k] as u128) + carry;
                q[k] = s as u64;
                carry = s >> 64;
                k += 1;
            }
        }
        debug_assert_eq!(q[5], 0);
        // Step 3: fold q[4] (< 16) * C_N into q[0..4]
        let mut top = q[4] as u128;
        let mut out = [q[0], q[1], q[2], q[3]];
        while top != 0 {
            let mut carry = 0u128;
            for j in 0..3 {
                let s = (out[j] as u128) + top * (C_N.0[j] as u128) + carry;
                out[j] = s as u64;
                carry = s >> 64;
            }
            let s3 = (out[3] as u128) + carry;
            out[3] = s3 as u64;
            top = s3 >> 64;
        }
        let mut res = U256(out);
        while res >= N {
            res = res.wrapping_sub(N);
        }
        res
    }
}

/// Montgomery batch inversion modulo `p`.
pub fn batch_inv_mod_p(xs: &[U256]) -> Vec<U256> {
    if xs.is_empty() {
        return Vec::new();
    }
    let n = xs.len();
    let mut prefix = Vec::with_capacity(n);
    let mut acc = U256::ONE;
    for &x in xs {
        prefix.push(acc);
        if !x.is_zero() {
            acc = acc.mul_mod_p(x);
        }
    }
    let mut inv_all = acc.inv_mod_p();
    let mut out = vec![U256::ZERO; n];
    for i in (0..n).rev() {
        if !xs[i].is_zero() {
            out[i] = inv_all.mul_mod_p(prefix[i]);
            inv_all = inv_all.mul_mod_p(xs[i]);
        }
    }
    out
}

#[inline]
fn jacobi_u64_tail(mut a: u64, mut m: u64, mut t: i8) -> i8 {
    while a != 0 {
        let tz = a.trailing_zeros();
        if tz > 0 {
            a >>= tz;
            if (tz & 1) == 1 {
                let m8 = m & 7;
                if m8 == 3 || m8 == 5 {
                    t = -t;
                }
            }
        }
        if a < m {
            core::mem::swap(&mut a, &mut m);
            if (a & 3) == 3 && (m & 3) == 3 {
                t = -t;
            }
        }
        a -= m;
    }
    if m == 1 { t } else { 0 }
}

#[inline]
fn jacobi_u128_tail(mut a: u128, mut m: u128, mut t: i8) -> i8 {
    loop {
        if (a | m) <= u64::MAX as u128 {
            return jacobi_u64_tail(a as u64, m as u64, t);
        }
        if a == 0 {
            return if m == 1 { t } else { 0 };
        }
        let tz = a.trailing_zeros();
        if tz > 0 {
            a >>= tz;
            if (tz & 1) == 1 {
                let m8 = (m as u64) & 7;
                if m8 == 3 || m8 == 5 {
                    t = -t;
                }
            }
        }
        if a < m {
            core::mem::swap(&mut a, &mut m);
            if ((a as u64) & 3) == 3 && ((m as u64) & 3) == 3 {
                t = -t;
            }
        }
        a -= m;
    }
}

/// Binary Euclidean Jacobi symbol `(a / m)` for `0 <= a < m`, odd `m > 0`.
/// ~10x faster than Euler modular exponentiation on `U256`!
#[inline]
pub fn jacobi_u256(mut a: U256, mut m: U256) -> i8 {
    let mut t: i8 = 1;
    loop {
        if (a.0[2] | a.0[3] | m.0[2] | m.0[3]) == 0 {
            let aa = (a.0[0] as u128) | ((a.0[1] as u128) << 64);
            let mm = (m.0[0] as u128) | ((m.0[1] as u128) << 64);
            return jacobi_u128_tail(aa, mm, t);
        }
        if a.is_zero() {
            return if m == U256::ONE { t } else { 0 };
        }
        let tz = a.trailing_zeros();
        if tz > 0 {
            a.shr_assign(tz);
            if (tz & 1) == 1 {
                let m8 = m.0[0] & 7;
                if m8 == 3 || m8 == 5 {
                    t = -t;
                }
            }
        }
        if a < m {
            core::mem::swap(&mut a, &mut m);
            if (a.0[0] & 3) == 3 && (m.0[0] & 3) == 3 {
                t = -t;
            }
        }
        a = a.wrapping_sub(m);
    }
}

/// Fast Legendre symbol `((x^3 + 7) / p)` in `{-1, 0, +1}` via binary Jacobi.
#[inline]
pub fn legendre_x3_plus_7(x: U256) -> i8 {
    let x2 = x.sqr_mod_p();
    let x3 = x2.mul_mod_p(x);
    let rhs = x3.add_mod_p(U256::SEVEN);
    if rhs.is_zero() {
        return 0;
    }
    jacobi_u256(rhs, P)
}

/// Reference Legendre symbol `((x^3 + 7) / p)` via Euler's criterion `(x^3 + 7)^((p-1)/2) mod p`.
#[allow(dead_code)]
pub fn legendre_x3_plus_7_euler(x: U256) -> i8 {
    let x2 = x.sqr_mod_p();
    let x3 = x2.mul_mod_p(x);
    let rhs = x3.add_mod_p(U256::SEVEN);
    if rhs.is_zero() {
        return 0;
    }
    let e = rhs.pow_mod_p(P_MINUS_1_DIV_2);
    if e == U256::ONE {
        1
    } else if e == P.wrapping_sub(U256::ONE) {
        -1
    } else {
        0
    }
}

/// Returns `true` iff `x < p` and `x^3 + 7` is a quadratic residue mod `p` (matching `isValidSecpX`).
#[inline]
pub fn is_valid_secp_x(x: U256) -> bool {
    x < P && legendre_x3_plus_7(x) >= 0
}

// ============================================================================
// Affine secp256k1 points & precomputed-slope addition-tree witnesses
// ============================================================================

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct CurvePoint {
    pub x: U256,
    pub y: U256,
    pub k: U256,
}

impl CurvePoint {
    pub const G: CurvePoint = CurvePoint {
        x: GX,
        y: GY,
        k: U256::ONE,
    };

    /// Checks `x < p`, `y < p`, and `y^2 ≡ x^3 + 7 (mod p)`.
    pub fn is_on_curve(&self) -> bool {
        if self.x >= P || self.y >= P {
            return false;
        }
        let lhs = self.y.sqr_mod_p();
        let rhs = self.x.sqr_mod_p().mul_mod_p(self.x).add_mod_p(U256::SEVEN);
        lhs == rhs
    }

    /// Coordinate bit `a ∈ 0..512`: `0..256` = `x.test_bit(a)`, `256..512` = `y.test_bit(a - 256)`.
    #[inline]
    #[allow(dead_code)]
    pub const fn coord_bit(&self, a: usize) -> bool {
        if a < 256 {
            self.x.test_bit(a)
        } else {
            self.y.test_bit(a - 256)
        }
    }

    /// Output bit `j ∈ 0..256`: `k.test_bit(j)`.
    #[inline]
    #[allow(dead_code)]
    pub const fn key_bit(&self, j: usize) -> bool {
        self.k.test_bit(j)
    }

    /// Pack 512 coordinate bits into `[u64; 8]` (`[x0..x3, y0..y3]`).
    #[inline]
    pub const fn coords_u64x8(&self) -> [u64; 8] {
        [
            self.x.0[0],
            self.x.0[1],
            self.x.0[2],
            self.x.0[3],
            self.y.0[0],
            self.y.0[1],
            self.y.0[2],
            self.y.0[3],
        ]
    }
}

/// Precomputed-slope addition-tree witness step for Lean kernel verification (3 `Nat` mults per step!).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum WitnessStep {
    Gen,
    Dbl {
        parent: usize,
        slope: U256,
        x: U256,
        y: U256,
    },
    Add {
        left: usize,
        right: usize,
        slope: U256,
        x: U256,
        y: U256,
    },
    Glv {
        parent: usize,
        x: U256,
        y: U256,
    },
    Neg {
        parent: usize,
    },
}

/// Affine doubling returning `(2*P, slope)`.
pub fn ec_dbl(p: CurvePoint) -> Option<(CurvePoint, U256)> {
    if p.y.is_zero() {
        return None;
    }
    let x2 = p.x.sqr_mod_p();
    let num = x2.add_mod_p(x2).add_mod_p(x2); // 3 * x^2
    let den = p.y.add_mod_p(p.y); // 2 * y
    let slope = num.mul_mod_p(den.inv_mod_p());
    let x3 = slope.sqr_mod_p().sub_mod_p(p.x).sub_mod_p(p.x);
    let y3 = slope.mul_mod_p(p.x.sub_mod_p(x3)).sub_mod_p(p.y);
    let k3 = p.k.add_mod_n(p.k);
    Some((CurvePoint { x: x3, y: y3, k: k3 }, slope))
}

/// Affine addition returning `(P + Q, slope)` for `P.x != Q.x`.
pub fn ec_add(p: CurvePoint, q: CurvePoint) -> Option<(CurvePoint, U256)> {
    if p.x == q.x {
        return None;
    }
    let num = q.y.sub_mod_p(p.y);
    let den = q.x.sub_mod_p(p.x);
    let slope = num.mul_mod_p(den.inv_mod_p());
    let x3 = slope.sqr_mod_p().sub_mod_p(p.x).sub_mod_p(q.x);
    let y3 = slope.mul_mod_p(p.x.sub_mod_p(x3)).sub_mod_p(p.y);
    let k3 = p.k.add_mod_n(q.k);
    Some((CurvePoint { x: x3, y: y3, k: k3 }, slope))
}

/// Affine addition using a precomputed inverse of `(Q.x - P.x)` (for Montgomery batching).
pub fn ec_add_with_inv(p: CurvePoint, q: CurvePoint, inv_dx: U256) -> (CurvePoint, U256) {
    let num = q.y.sub_mod_p(p.y);
    let slope = num.mul_mod_p(inv_dx);
    let x3 = slope.sqr_mod_p().sub_mod_p(p.x).sub_mod_p(q.x);
    let y3 = slope.mul_mod_p(p.x.sub_mod_p(x3)).sub_mod_p(p.y);
    let k3 = p.k.add_mod_n(q.k);
    (CurvePoint { x: x3, y: y3, k: k3 }, slope)
}

/// GLV endomorphism `(x, y) ↦ (beta * x, y)` with `k ↦ lam * k mod n`.
#[inline]
pub fn ec_glv(p: CurvePoint) -> CurvePoint {
    CurvePoint {
        x: BETA.mul_mod_p(p.x),
        y: p.y,
        k: LAM.mul_mod_n(p.k),
    }
}

/// Curve negation `(x, y) ↦ (x, p - y)` with `k ↦ n - k`.
#[inline]
pub fn ec_neg(p: CurvePoint) -> CurvePoint {
    CurvePoint {
        x: p.x,
        y: p.y.neg_mod_p(),
        k: p.k.neg_mod_n(),
    }
}

/// Reference double-and-add scalar multiplication `k • G` (for unit tests).
#[allow(dead_code)]
pub fn ec_scalar_mul_g(k: U256) -> Option<CurvePoint> {
    if k.is_zero() || k >= N {
        return None;
    }
    let mut acc: Option<CurvePoint> = None;
    let mut cur = CurvePoint::G;
    for bit in 0..256 {
        if k.test_bit(bit) {
            acc = match acc {
                None => Some(cur),
                Some(a) => Some(ec_add(a, cur)?.0),
            };
        }
        if bit < 255 {
            cur = ec_dbl(cur)?.0;
        }
    }
    acc
}

/// Verifies a full addition-tree witness using ONLY the Lean-kernel 3-multiplication equations!
pub fn verify_witness_tree(points: &[CurvePoint], steps: &[WitnessStep]) -> bool {
    if points.len() != steps.len() {
        return false;
    }
    for (idx, (&pt, &step)) in points.iter().zip(steps.iter()).enumerate() {
        if !pt.is_on_curve() {
            return false;
        }
        match step {
            WitnessStep::Gen => {
                if pt != CurvePoint::G {
                    return false;
                }
            }
            WitnessStep::Dbl { parent, slope, x, y } => {
                if parent >= idx || pt.x != x || pt.y != y || slope >= P {
                    return false;
                }
                let p1 = points[parent];
                if p1.y.is_zero() {
                    return false;
                }
                // 3 field mults:
                // (1) (2 * y1) * slope == 3 * x1^2
                let lhs1 = p1.y.add_mod_p(p1.y).mul_mod_p(slope);
                let x1sq = p1.x.sqr_mod_p();
                let rhs1 = x1sq.add_mod_p(x1sq).add_mod_p(x1sq);
                // (2) x + 2*x1 == slope^2
                let lhs2 = x.add_mod_p(p1.x).add_mod_p(p1.x);
                let rhs2 = slope.sqr_mod_p();
                // (3) y + y1 == slope * (x1 - x)
                let lhs3 = y.add_mod_p(p1.y);
                let rhs3 = slope.mul_mod_p(p1.x.sub_mod_p(x));
                if lhs1 != rhs1 || lhs2 != rhs2 || lhs3 != rhs3 {
                    return false;
                }
                if pt.k != p1.k.add_mod_n(p1.k) {
                    return false;
                }
            }
            WitnessStep::Add {
                left,
                right,
                slope,
                x,
                y,
            } => {
                if left >= idx || right >= idx || pt.x != x || pt.y != y || slope >= P {
                    return false;
                }
                let p1 = points[left];
                let p2 = points[right];
                if p1.x == p2.x {
                    return false;
                }
                // 3 field mults:
                // (1) (x2 - x1) * slope == y2 - y1
                let lhs1 = p2.x.sub_mod_p(p1.x).mul_mod_p(slope);
                let rhs1 = p2.y.sub_mod_p(p1.y);
                // (2) x + x1 + x2 == slope^2
                let lhs2 = x.add_mod_p(p1.x).add_mod_p(p2.x);
                let rhs2 = slope.sqr_mod_p();
                // (3) y + y1 == slope * (x1 - x)
                let lhs3 = y.add_mod_p(p1.y);
                let rhs3 = slope.mul_mod_p(p1.x.sub_mod_p(x));
                if lhs1 != rhs1 || lhs2 != rhs2 || lhs3 != rhs3 {
                    return false;
                }
                if pt.k != p1.k.add_mod_n(p2.k) {
                    return false;
                }
            }
            WitnessStep::Glv { parent, x, y } => {
                if parent >= idx || pt.x != x || pt.y != y {
                    return false;
                }
                let p1 = points[parent];
                if x != BETA.mul_mod_p(p1.x) || y != p1.y || pt.k != LAM.mul_mod_n(p1.k) {
                    return false;
                }
            }
            WitnessStep::Neg { parent } => {
                if parent >= idx {
                    return false;
                }
                let p1 = points[parent];
                if pt.x != p1.x || pt.y != p1.y.neg_mod_p() || pt.k != p1.k.neg_mod_n() {
                    return false;
                }
            }
        }
    }
    true
}

/// Prunes an addition tree to ONLY the transitive ancestors of `selected` indices,
/// remapping parent pointers and returning `(pruned_points, pruned_steps, remapped_selected, max_depth)`.
pub fn prune_witness_tree(
    points: &[CurvePoint],
    steps: &[WitnessStep],
    selected: &[usize],
) -> (Vec<CurvePoint>, Vec<WitnessStep>, Vec<usize>, usize) {
    let mut needed = vec![false; points.len()];
    let mut stack: Vec<usize> = selected.to_vec();
    while let Some(u) = stack.pop() {
        if needed[u] {
            continue;
        }
        needed[u] = true;
        match steps[u] {
            WitnessStep::Gen => {}
            WitnessStep::Dbl { parent, .. }
            | WitnessStep::Glv { parent, .. }
            | WitnessStep::Neg { parent } => stack.push(parent),
            WitnessStep::Add { left, right, .. } => {
                stack.push(left);
                stack.push(right);
            }
        }
    }
    let mut map = vec![usize::MAX; points.len()];
    let mut new_pts = Vec::new();
    let mut new_steps = Vec::new();
    let mut depths: Vec<usize> = Vec::new();
    for i in 0..points.len() {
        if !needed[i] {
            continue;
        }
        let ni = new_pts.len();
        map[i] = ni;
        new_pts.push(points[i]);
        let (st, d) = match steps[i] {
            WitnessStep::Gen => (WitnessStep::Gen, 0),
            WitnessStep::Dbl { parent, slope, x, y } => {
                let p = map[parent];
                (WitnessStep::Dbl { parent: p, slope, x, y }, depths[p] + 1)
            }
            WitnessStep::Add {
                left,
                right,
                slope,
                x,
                y,
            } => {
                let l = map[left];
                let r = map[right];
                (
                    WitnessStep::Add {
                        left: l,
                        right: r,
                        slope,
                        x,
                        y,
                    },
                    depths[l].max(depths[r]) + 1,
                )
            }
            WitnessStep::Glv { parent, x, y } => {
                let p = map[parent];
                (WitnessStep::Glv { parent: p, x, y }, depths[p] + 1)
            }
            WitnessStep::Neg { parent } => {
                let p = map[parent];
                (WitnessStep::Neg { parent: p }, depths[p] + 1)
            }
        };
        new_steps.push(st);
        depths.push(d);
    }
    let new_sel: Vec<usize> = selected.iter().map(|&i| map[i]).collect();
    let max_depth = depths.into_iter().max().unwrap_or(0);
    (new_pts, new_steps, new_sel, max_depth)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_field_and_scalar_identities() {
        // beta^3 == 1 (mod p), 1 + beta + beta^2 == 0 (mod p)
        let b2 = BETA.sqr_mod_p();
        let b3 = b2.mul_mod_p(BETA);
        assert_eq!(b3, U256::ONE);
        assert_eq!(U256::ONE.add_mod_p(BETA).add_mod_p(b2), U256::ZERO);

        // lam^3 == 1 (mod n), 1 + lam + lam^2 == 0 (mod n)
        let l2 = LAM.mul_mod_n(LAM);
        let l3 = l2.mul_mod_n(LAM);
        assert_eq!(l3, U256::ONE);
        assert_eq!(U256::ONE.add_mod_n(LAM).add_mod_n(l2), U256::ZERO);

        // Inversion check on several values
        for &v in &[U256::ONE, U256::SEVEN, GX, GY, BETA, P.wrapping_sub(U256::ONE)] {
            let inv = v.inv_mod_p();
            assert_eq!(v.mul_mod_p(inv), U256::ONE);
        }

        // Batch inversion check
        let vals = vec![U256::from_u64(3), U256::SEVEN, GX, GY, BETA];
        let binvs = batch_inv_mod_p(&vals);
        for (v, iv) in vals.iter().zip(binvs.iter()) {
            assert_eq!(v.mul_mod_p(*iv), U256::ONE);
        }

        // Cube root check on y = 48 (matches ConcreteCircuitPush6.lean x48P6!)
        let y48 = U256::from_u64(48);
        assert!(y48.bit_le(P.wrapping_sub(y48)));
        let rhs48 = y48.sqr_mod_p().sub_mod_p(U256::SEVEN);
        let cbrt48 = rhs48.cbrt_mod_p().expect("48^2 - 7 must be a cube mod p");
        let x48_lean = U256::from_hex("0xdea65c9e6afe092a7b1a289ea0f8eb3f867cd01c80d0482bc4526a14b68eb6d0");
        assert!(
            cbrt48 == x48_lean
                || cbrt48 == BETA.mul_mod_p(x48_lean)
                || cbrt48 == BETA.sqr_mod_p().mul_mod_p(x48_lean)
        );
    }

    #[test]
    fn test_secp_points_g_2g_3g_glv() {
        let g = CurvePoint::G;
        assert!(g.is_on_curve());

        // 2G standard SEC 2 test vector
        let (g2, s2) = ec_dbl(g).unwrap();
        assert!(g2.is_on_curve());
        assert_eq!(g2.k, U256::from_u64(2));
        assert_eq!(
            g2.x,
            U256::from_hex("0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5")
        );
        assert_eq!(
            g2.y,
            U256::from_hex("0x1ae168fea63dc339a3c58419466ceaeef7f632653266d0e1236431a950cfe52a")
        );

        // 3G standard SEC 2 test vector
        let (g3, s3) = ec_add(g2, g).unwrap();
        assert!(g3.is_on_curve());
        assert_eq!(g3.k, U256::from_u64(3));
        assert_eq!(
            g3.x,
            U256::from_hex("0xf9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9")
        );
        assert_eq!(
            g3.y,
            U256::from_hex("0x388f7b0f632de8140fe337e62a37f3566500a99934c2231b6cb9fd7584b8e672")
        );

        // lam * G == (beta * Gx, Gy)
        let glv_g = ec_glv(g);
        let mul_lam_g = ec_scalar_mul_g(LAM).unwrap();
        assert_eq!(glv_g, mul_lam_g);
        assert!(glv_g.k.in_unique_range());

        // Verify witness tree for [G, 2G, 3G, lam*G, -G]
        let neg_g = ec_neg(g);
        let pts = vec![g, g2, g3, glv_g, neg_g];
        let steps = vec![
            WitnessStep::Gen,
            WitnessStep::Dbl {
                parent: 0,
                slope: s2,
                x: g2.x,
                y: g2.y,
            },
            WitnessStep::Add {
                left: 1,
                right: 0,
                slope: s3,
                x: g3.x,
                y: g3.y,
            },
            WitnessStep::Glv {
                parent: 0,
                x: glv_g.x,
                y: glv_g.y,
            },
            WitnessStep::Neg { parent: 0 },
        ];
        assert!(verify_witness_tree(&pts, &steps));
    }

    #[test]
    fn test_jacobi_vs_euler_1000_points() {
        // 500 small x values + 500 large 256-bit x values
        for i in 0..500u64 {
            let x = U256::from_u64(i);
            assert_eq!(legendre_x3_plus_7(x), legendre_x3_plus_7_euler(x), "mismatch at x={i}");
        }
        let mut cur = GX;
        for i in 0..500u64 {
            assert_eq!(
                legendre_x3_plus_7(cur),
                legendre_x3_plus_7_euler(cur),
                "mismatch at large iter {i}"
            );
            cur = cur.mul_mod_p(BETA).add_mod_p(U256::from_u64(i + 13));
        }
        // Near-p edge cases
        for d in 1..=16u64 {
            let x = P.wrapping_sub(U256::from_u64(d));
            assert_eq!(legendre_x3_plus_7(x), legendre_x3_plus_7_euler(x));
        }
    }

    #[test]
    fn test_low16_cert_counts_and_low64_bits() {
        let mut valid = 0usize;
        let mut invalid = 0usize;
        let mut low64 = 0u64;
        for t in 0..65536u64 {
            let ok = is_valid_secp_x(U256::from_u64(t));
            if ok {
                valid += 1;
                if t < 64 {
                    low64 |= 1u64 << t;
                }
            } else {
                invalid += 1;
            }
        }
        assert_eq!(valid, 32_704);
        assert_eq!(invalid, 32_832);
        // Exact match with the low 64 bits of `RhoFloor.Low16Cert.tt16LowVal`!
        assert_eq!(low64, 0xab11_b8c3_0a51_715e);
    }
}
