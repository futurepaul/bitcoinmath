module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

/-!
# Challenge Interface for `bitcoin-riesz-weil-mc-bip340`

Standalone pure-Mathlib4 statement interface (zero internal proof witnesses, zero placeholders in
all shared definitions and all field-primality / curve-setup theorems; placeholders ONLY on the
62 exported headline theorems):
1. Short Weierstrass elliptic curves, Pocklington field-primality verifier, and exact literal
   Bitcoin `secp256k1` and `NIST P-521` curve & base-point certificates.
2. Unrestricted arbitrary-depth `MCCircuit` (`AND/XOR/1`), full 16-gate `B2Circuit`, `signRank`,
   `UPPProtocol`, `MAJ ∘ Poly_d`, discrete Walsh–Riesz sums, reproducing kernels, and literal
   `secp256k1` / `NIST P-521` target predicates.
3. All 62 exported headline theorems covering the finite-sum trapezoidal kernel, uniform subset
   and full-cube Riesz `L¹` bounds, discrete Dirichlet `L¹`, affine-subspace collapse, `MAJ ∘ XOR`,
   log-free minorants, smooth cubic shift-product non-squareness, zero-hypothesis `NIST P-521`
   full `E1` sharp Weil, all 22 concrete zero-hypothesis `secp256k1` & `NIST P-521` lower bounds,
   and the 20-conjunct master capstone.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

namespace RieszWeilMC

open scoped BigOperators

/-! ## 1. Short Weierstrass Curves & Affine Coordinates -/

/-- Short Weierstrass curve `y² = x³ + a x + b` over any commutative ring `R`. -/
def shortWeierstrass {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, a, b⟩

/-- Affine `x`-coordinate of a point on `W.toAffine.Point` (`0` at the point at infinity). -/
def affPointX {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} : W.Point → R
  | .zero => 0
  | .some x _ _ => x

/-- Affine `y`-coordinate of a point on `W.toAffine.Point` (`0` at the point at infinity). -/
def affPointY {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} : W.Point → R
  | .zero => 0
  | .some _ y _ => y


lemma shortWeierstrass_equation_iff {R : Type*} [CommRing R] (a b x y : R) :
    (shortWeierstrass a b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + a * x + b ↔ _
  constructor <;> intro h <;> linear_combination h


/-! ## 2. Kernel-verified Pocklington primality verifier -/

/-- Structurally recursive binary modular exponentiation `a ^ e mod m` with explicit bit-budget
`fuel` (exact whenever `e < 2 ^ fuel`). -/
def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuel fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * (a % m)) % m

/-- `powModFuel fuel a e m = a ^ e % m` whenever `e < 2 ^ fuel`. -/
theorem powModFuel_eq (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    powModFuel fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0; simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    split_ifs with he0 hpar
    · subst he0; simp
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (e / 2) hlt]
      calc ((a ^ (e / 2) % m) * (a ^ (e / 2) % m)) % m
          = (a ^ (e / 2) * a ^ (e / 2)) % m := by simp [Nat.mul_mod]
        _ = a ^ (e / 2 + e / 2) % m := by rw [pow_add]
        _ = a ^ e % m := by congr 2; omega
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (e / 2) hlt]
      calc (((a ^ (e / 2) % m) * (a ^ (e / 2) % m)) % m * (a % m)) % m
          = (a ^ (e / 2) * a ^ (e / 2) * a) % m := by simp [Nat.mul_mod]
        _ = a ^ (e / 2 + e / 2 + 1) % m := by rw [← pow_add, ← pow_succ]
        _ = a ^ e % m := by congr 2; omega

/-- Cast of `powModFuel fuel a e m` into `ZMod r` when `r ∣ m` and `e < 2 ^ fuel`. -/
theorem powModFuel_cast_zmod {fuel a e m r : ℕ} (he : e < 2 ^ fuel) (hrm : r ∣ m) :
    ((powModFuel fuel a e m : ℕ) : ZMod r) = ((a : ZMod r) ^ e) := by
  rw [powModFuel_eq fuel a e m he]
  have hmod : a ^ e % m % r = a ^ e % r := Nat.mod_mod_of_dvd (a ^ e) hrm
  rw [← ZMod.natCast_mod (a ^ e % m) r, hmod, ZMod.natCast_mod, Nat.cast_pow]

/-- Product of prime powers in a Pocklington certificate list. -/
def factorProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: rest => q ^ e * factorProd rest

theorem factorProd_pos {qs : List (ℕ × ℕ)} (h : ∀ p ∈ qs, 0 < p.1) : 0 < factorProd qs := by
  induction qs with
  | nil => simp [factorProd]
  | cons hd tl ih =>
    simp only [factorProd]
    exact Nat.mul_pos (Nat.pow_pos (h hd (by simp))) (ih (fun p hp => h p (by simp [hp])))

theorem prime_dvd_factorProd {qs : List (ℕ × ℕ)} {q : ℕ}
    (hq : q.Prime) (hdvd : q ∣ factorProd qs)
    (hall : ∀ p ∈ qs, p.1.Prime) :
    ∃ e, (q, e) ∈ qs := by
  induction qs with
  | nil =>
    simp only [factorProd] at hdvd
    exact absurd (Nat.le_of_dvd one_pos hdvd) (by have := hq.two_le; omega)
  | cons hd tl ih =>
    rcases hd with ⟨p, e⟩
    simp only [factorProd] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hp : p.Prime := hall (p, e) (by simp)
      have hqp : q ∣ p := hq.dvd_of_dvd_pow h1
      have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      subst heq
      exact ⟨e, by simp⟩
    · rcases ih h2 (fun x hx => hall x (by simp [hx])) with ⟨e', he'⟩
      exact ⟨e', by simp [he']⟩

/-- Pocklington's primality theorem using structurally recursive `powModFuel`. -/
theorem pocklington_prime (fuel m a : ℕ) (qs : List (ℕ × ℕ))
    (hm : 1 < m)
    (hfuel : m - 1 < 2 ^ fuel)
    (hF_dvd : factorProd qs ∣ m - 1)
    (hF_sq : m < factorProd qs * factorProd qs)
    (hprimes : ∀ p ∈ qs, p.1.Prime)
    (hfermat : powModFuel fuel a (m - 1) m = 1)
    (hgcd : ∀ p ∈ qs,
      let v := powModFuel fuel a ((m - 1) / p.1) m
      0 < v ∧ Nat.gcd (v - 1) m = 1) :
    m.Prime := by
  by_contra hnotprime
  let r := m.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ m := Nat.minFac_dvd m
  have hr_sq : r * r ≤ m := by
    have h := Nat.minFac_sq_le_self (by omega) hnotprime
    simpa [r, sq] using h
  have : Fact r.Prime := ⟨hr_prime⟩
  let x : ZMod r := (a : ZMod r)
  have hx_pow : x ^ (m - 1) = 1 := by
    have h1 := powModFuel_cast_zmod (fuel := fuel) (a := a) (e := m - 1) (m := m) hfuel hr_dvd
    rw [hfermat] at h1
    simpa [x] using h1.symm
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow (by omega : m - 1 ≠ 0)] at hx_pow
    exact zero_ne_one hx_pow
  have hord_dvd_m1 : orderOf x ∣ m - 1 := orderOf_dvd_of_pow_eq_one hx_pow
  have hord_dvd_r1 : orderOf x ∣ r - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    exact ZMod.pow_card_sub_one_eq_one hx_ne
  have hord_pos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hord_dvd_m1 (by omega)
  have hF_pos : 0 < factorProd qs := factorProd_pos (fun p hp => (hprimes p hp).pos)
  have hF_dvd_ord : factorProd qs ∣ orderOf x := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
    intro q
    by_cases hqF : (factorProd qs).factorization q = 0
    · simp [hqF]
    · have hq_mem : q ∈ (factorProd qs).primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact hqF
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hq_dvd_F : q ∣ factorProd qs := Nat.dvd_of_mem_primeFactors hq_mem
      have hq_dvd_m1 : q ∣ m - 1 := dvd_trans hq_dvd_F hF_dvd
      have hle_m1 : (factorProd qs).factorization q ≤ (m - 1).factorization q :=
        (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hF_dvd q
      have hord_ge : (m - 1).factorization q ≤ (orderOf x).factorization q := by
        by_contra hlt
        push Not at hlt
        have hdvd_div : orderOf x ∣ (m - 1) / q := by
          have hdiv_ne : (m - 1) / q ≠ 0 := by
            have := Nat.le_of_dvd (by omega) hq_dvd_m1
            exact Nat.ne_of_gt (Nat.div_pos this hq_prime.pos)
          rw [← Nat.factorization_le_iff_dvd (by omega) hdiv_ne]
          intro t
          have ht_le : (orderOf x).factorization t ≤ (m - 1).factorization t :=
            (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hord_dvd_m1 t
          rw [Nat.factorization_div hq_dvd_m1]
          simp only [Finsupp.tsub_apply, hq_prime.factorization]
          by_cases htq : t = q
          · subst htq; simp; omega
          · rw [Finsupp.single_eq_of_ne htq]; simpa using ht_le
        have hx_div : x ^ ((m - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_div
        obtain ⟨e, hmem⟩ := prime_dvd_factorProd hq_prime hq_dvd_F hprimes
        obtain ⟨hv_pos, hv_gcd⟩ := hgcd (q, e) hmem
        let v := powModFuel fuel a ((m - 1) / q) m
        have hfuel_div : (m - 1) / q < 2 ^ fuel :=
          lt_of_le_of_lt (Nat.div_le_self (m - 1) q) hfuel
        have hv_zmod : ((v : ℕ) : ZMod r) = 1 := by
          have h1 := powModFuel_cast_zmod (fuel := fuel) (a := a) (e := (m - 1) / q)
            (m := m) hfuel_div hr_dvd
          simpa [v, x, hx_div] using h1
        have hr_dvd_vsub : r ∣ v - 1 := by
          have h0 : (((v - 1 : ℕ) : ZMod r)) = 0 := by
            rw [Nat.cast_sub hv_pos, hv_zmod, Nat.cast_one, sub_self]
          exact (ZMod.natCast_eq_zero_iff (v - 1) r).mp h0
        have hr_dvd_one : r ∣ 1 := hv_gcd ▸ Nat.dvd_gcd hr_dvd_vsub hr_dvd
        exact hr_prime.not_dvd_one hr_dvd_one
      exact le_trans hle_m1 hord_ge
  have hF_dvd_r1 : factorProd qs ∣ r - 1 := dvd_trans hF_dvd_ord hord_dvd_r1
  have hr1_pos : 0 < r - 1 := by have := hr_prime.two_le; omega
  have hF_lt_r : factorProd qs < r := by
    have := Nat.le_of_dvd hr1_pos hF_dvd_r1
    omega
  have hsq : factorProd qs * factorProd qs < r * r :=
    Nat.mul_lt_mul_of_lt_of_lt hF_lt_r hF_lt_r
  omega

/-- Convenience wrapper for single-prime-factor Pocklington certificates (`q^e > √m`). -/
theorem pocklington_single (fuel m a q e : ℕ)
    (hm : 1 < m)
    (hfuel : m - 1 < 2 ^ fuel)
    (hq : q.Prime)
    (hdvd : q ^ e ∣ m - 1)
    (hsq : m < q ^ e * q ^ e)
    (hfermat : powModFuel fuel a (m - 1) m = 1)
    (hv_pos : 0 < powModFuel fuel a ((m - 1) / q) m)
    (hgcd : Nat.gcd (powModFuel fuel a ((m - 1) / q) m - 1) m = 1) :
    m.Prime := by
  apply pocklington_prime fuel m a [(q, e)] hm hfuel
  · simpa [factorProd] using hdvd
  · simpa [factorProd] using hsq
  · intro p hp; simp at hp; subst hp; exact hq
  · exact hfermat
  · intro p hp; simp at hp; subst hp; exact ⟨hv_pos, hgcd⟩

/-! ## 3. Bitcoin's `secp256k1` exact curve and base point -/

/-- The 256-bit field prime `p = 2^256 - 2^32 - 977` of `secp256k1`. -/
def secp256k1_p : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

/-- The 256-bit prime subgroup order `n` of `secp256k1`. -/
def secp256k1_n : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- The `x`-coordinate of the `secp256k1` base point `G`. -/
def secp256k1_Gx : ℕ := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798

/-- The `y`-coordinate of the `secp256k1` base point `G`. -/
def secp256k1_Gy : ℕ := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8


private theorem secp256k1_prime_41201 : Nat.Prime 41201 := by
  apply pocklington_prime 16 41201 3 [(2, 4), (5, 2)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem secp256k1_prime_96557 : Nat.Prime 96557 := by
  apply pocklington_prime 18 96557 2 [(2, 2), (101, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem secp256k1_prime_q2 : Nat.Prime 255515944373312847190720520512484175977 := by
  apply pocklington_prime 132 255515944373312847190720520512484175977 3
    [(2, 3), (7, 2), (11, 1), (1627, 1), (2657, 1), (4423, 1), (41201, 1), (96557, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact secp256k1_prime_41201
    · exact secp256k1_prime_96557
  · decide
  · intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem secp256k1_prime_q1 :
    Nat.Prime 205115282021455665897114700593932402728804164701536103180137503955397371 := by
  apply pocklington_single 240
    205115282021455665897114700593932402728804164701536103180137503955397371 2
    255515944373312847190720520512484175977 1
    (by decide) (by decide) secp256k1_prime_q2
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Kernel-verified Pocklington primality of Bitcoin's `secp256k1` field modulus `p`. -/
theorem secp256k1_p_prime : Nat.Prime secp256k1_p := by
  apply pocklington_single 256 secp256k1_p 2
    205115282021455665897114700593932402728804164701536103180137503955397371 1
    (by decide) (by decide) secp256k1_prime_q1
    (by decide) (by decide) (by decide) (by decide) (by decide)

instance instFactSecp256k1PPrime : Fact secp256k1_p.Prime := ⟨secp256k1_p_prime⟩

theorem secp256k1_n_ne_zero : secp256k1_n ≠ 0 := by decide

instance instNeZeroSecp256k1N : NeZero secp256k1_n := ⟨secp256k1_n_ne_zero⟩

/-- The `secp256k1` Weierstrass curve `y² = x³ + 7` over `ZMod secp256k1_p`. -/
def secp256k1_curve : WeierstrassCurve (ZMod secp256k1_p) :=
  shortWeierstrass (0 : ZMod secp256k1_p) 7

/-- The affine chart of `secp256k1`. -/
abbrev secp256k1_affCurve : WeierstrassCurve.Affine (ZMod secp256k1_p) :=
  secp256k1_curve.toAffine

/-- The discriminant of `secp256k1` is `-21168 ≠ 0` in `ZMod secp256k1_p`. -/
theorem secp256k1_curve_Δ_ne_zero : secp256k1_curve.Δ ≠ 0 := by
  have hΔ : secp256k1_curve.Δ = -(21168 : ZMod secp256k1_p) := by
    simp [secp256k1_curve, shortWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  rw [hΔ]
  intro h
  have h0 : (21168 : ZMod secp256k1_p) = 0 := neg_eq_zero.mp h
  have hdvd : secp256k1_p ∣ 21168 := (ZMod.natCast_eq_zero_iff 21168 secp256k1_p).mp h0
  have hle : secp256k1_p ≤ 21168 := Nat.le_of_dvd (by decide) hdvd
  have hgt : 21168 < secp256k1_p := by decide
  omega

theorem secp256k1_G_equation :
    secp256k1_affCurve.Equation (secp256k1_Gx : ZMod secp256k1_p) (secp256k1_Gy : ZMod secp256k1_p) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change (secp256k1_Gy : ZMod secp256k1_p) ^ 2 + 0 * _ * _ + 0 * _ =
    (secp256k1_Gx : ZMod secp256k1_p) ^ 3 + 0 * _ ^ 2 + 0 * _ + 7
  simp only [zero_mul, add_zero]
  have h : (secp256k1_Gy ^ 2) % secp256k1_p = (secp256k1_Gx ^ 3 + 7) % secp256k1_p := by decide
  have hc : ((secp256k1_Gy ^ 2 : ℕ) : ZMod secp256k1_p) =
      ((secp256k1_Gx ^ 3 + 7 : ℕ) : ZMod secp256k1_p) := by
    rw [← ZMod.natCast_mod, ← ZMod.natCast_mod (secp256k1_Gx ^ 3 + 7), h]
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hc

theorem secp256k1_G_nonsingular :
    secp256k1_affCurve.Nonsingular (secp256k1_Gx : ZMod secp256k1_p) (secp256k1_Gy : ZMod secp256k1_p) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero secp256k1_curve_Δ_ne_zero).mp
    secp256k1_G_equation

/-- The `secp256k1` base point `G` as a Mathlib nonsingular affine point. -/
def secp256k1_G : secp256k1_affCurve.Point :=
  .some (secp256k1_Gx : ZMod secp256k1_p) (secp256k1_Gy : ZMod secp256k1_p) secp256k1_G_nonsingular

theorem secp256k1_G_ne_zero : secp256k1_G ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero secp256k1_G_nonsingular

/-! ## 4. `NIST P-521` (`secp521r1`) exact curve and base point -/

/-- Exact `NIST P-521` (`secp521r1`) Mersenne prime field modulus `p = 2^521 - 1`. -/
def p521_p : ℕ := 2 ^ 521 - 1

/-- Exact `NIST P-521` short Weierstrass coefficient `a = -3 mod p = 2^521 - 4`. -/
def p521_a : ℕ := p521_p - 3

/-- Exact `NIST P-521` short Weierstrass coefficient `b` (FIPS 186-4 / SEC 2). -/
def p521_b : ℕ :=
  0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00

/-- Exact `NIST P-521` base-point subgroup order `n` (FIPS 186-4 / SEC 2). -/
def p521_n : ℕ :=
  0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409

/-- Exact `NIST P-521` base point `G` `x`-coordinate (FIPS 186-4 / SEC 2). -/
def p521_Gx : ℕ :=
  0x00C6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66

/-- Exact `NIST P-521` base point `G` `y`-coordinate (FIPS 186-4 / SEC 2). -/
def p521_Gy : ℕ :=
  0x011839296A789A3BC0045C8A5FB42C7D1BD998F54449579B446817AFBD17273E662C97EE72995EF42640C550B9013FAD0761353C7086A272C24088BE94769FD16650

/-- Kernel-verified Lucas–Lehmer primality of `NIST P-521`'s Mersenne field prime `2^521 - 1`. -/
theorem p521_p_prime : Nat.Prime p521_p := by
  change Nat.Prime (mersenne 521)
  exact lucas_lehmer_sufficiency 521 (by norm_num) (by norm_num)

instance instFactP521PPrime : Fact p521_p.Prime := ⟨p521_p_prime⟩

theorem p521_n_ne_zero : p521_n ≠ 0 := by decide

instance instNeZeroP521N : NeZero p521_n := ⟨p521_n_ne_zero⟩

/-- The `NIST P-521` Weierstrass curve `y² = x³ - 3 x + b₅₂₁` over `ZMod (2^521 - 1)`. -/
def p521_curve : WeierstrassCurve (ZMod p521_p) :=
  shortWeierstrass (-3 : ZMod p521_p) (p521_b : ZMod p521_p)

/-- The affine chart of `NIST P-521`. -/
abbrev p521_affCurve : WeierstrassCurve.Affine (ZMod p521_p) :=
  p521_curve.toAffine

/-- Exact nonsingularity of `NIST P-521`: `Δ = -16 (4 a³ + 27 b²) ≢ 0 (mod p₅₂₁)`. -/
theorem p521_curve_Δ_ne_zero : p521_curve.Δ ≠ 0 := by
  have hΔ : p521_curve.Δ = -((16 * (4 * p521_a ^ 3 + 27 * p521_b ^ 2) : ℕ) : ZMod p521_p) := by
    have ha : (p521_a : ZMod p521_p) = (-3 : ZMod p521_p) := by
      have h1 : (p521_a + 3) % p521_p = 0 := by decide
      have h2 : ((p521_a + 3 : ℕ) : ZMod p521_p) = 0 :=
        (ZMod.natCast_eq_zero_iff (p521_a + 3) p521_p).mpr (Nat.dvd_of_mod_eq_zero h1)
      rw [Nat.cast_add, Nat.cast_ofNat] at h2
      linear_combination h2
    simp only [p521_curve, shortWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, Nat.cast_mul, Nat.cast_add,
      Nat.cast_pow, Nat.cast_ofNat, ha]
    ring
  rw [hΔ]
  apply neg_ne_zero.mpr
  intro h0
  have hmod : (16 * (4 * p521_a ^ 3 + 27 * p521_b ^ 2)) % p521_p ≠ 0 := by decide
  exact hmod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p521_p).mp h0))

theorem p521_G_equation :
    p521_affCurve.Equation (p521_Gx : ZMod p521_p) (p521_Gy : ZMod p521_p) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change (p521_Gy : ZMod p521_p) ^ 2 + 0 * _ * _ + 0 * _ =
    (p521_Gx : ZMod p521_p) ^ 3 + 0 * _ ^ 2 + (-3 : ZMod p521_p) * _ + (p521_b : ZMod p521_p)
  have hmod : (p521_Gy ^ 2 + 3 * p521_Gx) % p521_p = (p521_Gx ^ 3 + p521_b) % p521_p := by decide
  have hcast : ((p521_Gy ^ 2 + 3 * p521_Gx : ℕ) : ZMod p521_p) =
      ((p521_Gx ^ 3 + p521_b : ℕ) : ZMod p521_p) := by
    rw [← ZMod.natCast_mod, ← ZMod.natCast_mod (p521_Gx ^ 3 + p521_b), hmod]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at hcast
  linear_combination hcast

theorem p521_G_nonsingular :
    p521_affCurve.Nonsingular (p521_Gx : ZMod p521_p) (p521_Gy : ZMod p521_p) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero p521_curve_Δ_ne_zero).mp
    p521_G_equation

/-- The exact `NIST P-521` base point `G` as a Mathlib nonsingular affine point. -/
def p521_G : p521_affCurve.Point :=
  .some (p521_Gx : ZMod p521_p) (p521_Gy : ZMod p521_p) p521_G_nonsingular

theorem p521_G_ne_zero : p521_G ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero p521_G_nonsingular



open scoped Classical

/-! ## 5. Boolean / `𝔽₂`, `MCCircuit`, & `B2Circuit` Models -/

/-- Convert a Boolean bit to `𝔽₂ = ZMod 2`. -/
def boolToZ2 : Bool → ZMod 2
  | false => 0
  | true => 1

/-- Convert an element of `𝔽₂ = ZMod 2` back to `Bool`. -/
def z2ToBool (a : ZMod 2) : Bool :=
  a == 1

/-- Canonical coordinate equivalence between `(Fin N → Bool)` and `(Fin N → ZMod 2)`. -/
def boolVecToZ2 (N : ℕ) : (Fin N → Bool) ≃ (Fin N → ZMod 2) where
  toFun x i := boolToZ2 (x i)
  invFun v i := z2ToBool (v i)
  left_inv x := by
    funext i
    dsimp only
    cases x i <;> rfl
  right_inv v := by
    funext i
    dsimp only
    match v i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

/-! ### Unrestricted Arbitrary-Depth Multiplicative-Complexity Circuit Model (`MCCircuit`) -/

/-- An `𝔽₂`-affine linear form `const ⊕ ⨁_i (mask i ∧ v i)` over `k` Boolean wires. -/
structure MCAffine (k : ℕ) : Type where
  const : Bool
  mask : Fin k → Bool

/-- Evaluate an `𝔽₂`-affine form on `k` Boolean wires. -/
def MCAffine.eval {k : ℕ} (L : MCAffine k) (v : Fin k → Bool) : Bool :=
  (List.finRange k).foldl (fun acc i => xor acc (L.mask i && v i)) L.const

/-- One `AND` gate multiplying two arbitrary `𝔽₂`-affine combinations of the `k` existing wires. -/
structure MCGate (k : ℕ) : Type where
  left : MCAffine k
  right : MCAffine k

/-- A straight-line program of `g` `AND` gates over `n` primary Boolean inputs. -/
inductive MCProgram (n : ℕ) : ℕ → Type where
  | nil : MCProgram n 0
  | snoc {k : ℕ} (prev : MCProgram n k) (gate : MCGate (n + k)) : MCProgram n (k + 1)

/-- Evaluate all `n + k` wires (inputs followed by gate outputs) of an `MCProgram`. -/
def MCProgram.evalWires {n : ℕ} : {k : ℕ} → MCProgram n k → (Fin n → Bool) → Fin (n + k) → Bool
  | 0, .nil, x => fun i => x (Fin.cast (Nat.add_zero n) i)
  | _ + 1, .snoc prev gate, x =>
      let w := prev.evalWires x
      let out := gate.left.eval w && gate.right.eval w
      Fin.snoc (α := fun _ => Bool) w out

/-- An unrestricted arbitrary-depth `AND/XOR/1` circuit with `mcSize` `AND` gates and `m` outputs. -/
structure MCCircuit (n m : ℕ) : Type where
  mcSize : ℕ
  prog : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)

/-- Evaluate an `MCCircuit` on an `n`-bit input vector. -/
def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.outputs j).eval (C.prog.evalWires x)

/-- Predicate stating that `C` computes the vector-valued Boolean map `F`. -/
def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

/-! ### Full 16-Gate Binary Basis `B₂` Circuit Model (`B2Circuit`) -/

/-- An arbitrary two-input Boolean gate operation over `B₂`. -/
abbrev B2Op : Type := Bool → Bool → Bool

/-- Whether a two-input Boolean gate depends nontrivially on both inputs. -/
def isEssentialB2Op (op : B2Op) : Bool :=
  (!(op false false == op false true && op true false == op true true)) &&
  (!(op false false == op true false && op false true == op true true))

/-- Whether a two-input Boolean gate is `XOR` or `XNOR`. -/
def isLinearB2Op (op : B2Op) : Bool :=
  (op false false == op true true) &&
  (op false true == op true false) &&
  (op false false != op false true)

/-- Whether a two-input Boolean gate is one of the 8 nonlinear (`AND`-type) gates in `B₂`. -/
def isAndTypeB2Op (op : B2Op) : Bool :=
  isEssentialB2Op op && !isLinearB2Op op

/-- Wire reference in a `B₂` straight-line program with `n` inputs and `g` preceding gates. -/
inductive B2Wire (n g : ℕ) : Type where
  | input (i : Fin n) : B2Wire n g
  | gate (u : Fin g) : B2Wire n g
deriving DecidableEq

/-- Lift a wire reference across one additional gate. -/
def B2Wire.castSucc {n g : ℕ} : B2Wire n g → B2Wire n (g + 1)
  | .input i => .input i
  | .gate u => .gate u.castSucc

/-- Single gate in a `B₂` straight-line program. -/
structure B2Gate (n g : ℕ) : Type where
  op : B2Op
  left : B2Wire n g
  right : B2Wire n g

/-- Remap wire references inside a `B2Gate`. -/
def B2Gate.mapWires {n g n' g' : ℕ} (f : B2Wire n g → B2Wire n' g') (line : B2Gate n g) :
    B2Gate n' g' :=
  ⟨line.op, f line.left, f line.right⟩

/-- Straight-line program over the full 16-gate binary basis `B₂`. -/
inductive B2Program (n : ℕ) : ℕ → Type where
  | empty : B2Program n 0
  | gate {g : ℕ} (prev : B2Program n g) (line : B2Gate n g) : B2Program n (g + 1)

/-- Multi-output circuit over the full 16-gate binary basis `B₂`. -/
structure B2Circuit (n m : ℕ) : Type where
  size : ℕ
  program : B2Program n size
  outputs : Fin m → B2Wire n size

/-- Evaluate all gate outputs of a `B2Program`. -/
def B2Program.eval {n : ℕ} : ∀ {g : ℕ}, B2Program n g → (Fin n → Bool) → Fin g → Bool
  | 0, .empty, _ => Fin.elim0
  | _ + 1, .gate prev line, x =>
      let prevEval := prev.eval x
      let tracePrev : B2Wire n _ → Bool := fun w =>
        match w with | .input i => x i | .gate u => prevEval u
      Fin.lastCases (line.op (tracePrev line.left) (tracePrev line.right)) prevEval

/-- Evaluate any wire reference in a `B2Program`. -/
def B2Program.trace {n g : ℕ} (P : B2Program n g) (x : Fin n → Bool) : B2Wire n g → Bool
  | .input i => x i
  | .gate u => P.eval x u

/-- Evaluate a `B2Circuit` on an `n`-bit input vector. -/
def B2Circuit.eval {n m : ℕ} (C : B2Circuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => C.program.trace x (C.outputs j)

/-- Predicate stating that a `B2Circuit` computes the vector-valued Boolean map `F`. -/
def B2Circuit.computes {n m : ℕ} (C : B2Circuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

/-- Extract all gates of a `B2Program` indexed by `Fin g`. -/
def B2Program.lines {n : ℕ} : ∀ {g : ℕ}, B2Program n g → Fin g → B2Gate n g
  | 0, .empty => Fin.elim0
  | _ + 1, .gate prev line =>
      Fin.lastCases (line.mapWires B2Wire.castSucc) (fun u => (prev.lines u).mapWires B2Wire.castSucc)

/-- Number of nonlinear (`AND`-type) gates in a `B2Program`. -/
def B2Program.nonlinearGateCount {n g : ℕ} (P : B2Program n g) : ℕ :=
  (Finset.univ.filter fun u : Fin g => isAndTypeB2Op (P.lines u).op = true).card

/-- Number of nonlinear (`AND`-type) gates in a `B2Circuit`. -/
def B2Circuit.nonlinearGateCount {n m : ℕ} (C : B2Circuit n m) : ℕ :=
  C.program.nonlinearGateCount


/-- Pointwise `𝔽₂`-linear combination `∑ j : Fin h, c j • g j` in `X → ZMod 2`. -/
def linComb {X : Type*} {h : ℕ} (c : Fin h → ZMod 2) (g : Fin h → (X → ZMod 2)) : X → ZMod 2 :=
  ∑ j : Fin h, c j • g j


/-- The `𝔽₂`-subspace of all affine Boolean functions on `Fin n → Bool`. -/
def affSubspace (n : ℕ) : Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2) :=
  Submodule.span (ZMod 2)
    ({(fun _ => (1 : ZMod 2))} ∪ Set.range (fun i : Fin n => fun x : Fin n → Bool => boolToZ2 (x i)))

/-- Sign character `(-1)^b` in `ℚ`. -/
def chi (b : ZMod 2) : ℚ := if b = 0 then 1 else -1


/-! ## 6. Sign-Rank & Unbounded-Error `UPP` Communication Protocol Models -/

/-- Map `false ↦ 1`, `true ↦ -1` in `ℤ`. -/
def boolSign (b : Bool) : ℤ :=
  if b then -1 else 1

/-- The real `±1` sign matrix associated with a Boolean function `f : X → Y → Bool`. -/
def boolSignMatrix {X Y : Type*} (f : X → Y → Bool) : Matrix X Y ℝ :=
  Matrix.of fun x y => (boolSign (f x y) : ℝ)


/-- A `d`-dimensional real sign-realizing arrangement for `M`. -/
def SignRealizes {X Y : Type*} (d : ℕ) (M : Matrix X Y ℝ)
    (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ) : Prop :=
  ∀ x y, 0 < M x y * (∑ i : Fin d, u x i * v y i)

/-- The sign-rank of a real matrix `M`: minimal dimension `d` supporting a `SignRealizes` embedding. -/
noncomputable def signRank {X Y : Type*} (M : Matrix X Y ℝ) : ℕ :=
  sInf {d : ℕ | ∃ (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ), SignRealizes d M u v}

/-- Private-coin unbounded-error communication protocol (`UPP`) between Alice (`X`) and Bob (`Y`).
At each internal node, Alice or Bob sends one bit drawn from an input-dependent Bernoulli
distribution; each leaf outputs `true` with probability `r ∈ [0, 1]`. -/
inductive UPPProtocol (X Y : Type*) where
  | leaf (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) : UPPProtocol X Y
  | alice (p : X → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
      (L R : UPPProtocol X Y) : UPPProtocol X Y
  | bob (q : Y → ℝ) (hq : ∀ y, 0 ≤ q y ∧ q y ≤ 1)
      (L R : UPPProtocol X Y) : UPPProtocol X Y

namespace UPPProtocol

/-- Probability that the protocol outputs `true` on input pair `(x, y)`. -/
def acceptProb {X Y : Type*} : UPPProtocol X Y → X → Y → ℝ
  | .leaf r _, _, _ => r
  | .alice p _ L R, x, y => p x * L.acceptProb x y + (1 - p x) * R.acceptProb x y
  | .bob q _ L R, x, y => q y * L.acceptProb x y + (1 - q y) * R.acceptProb x y

/-- Probability that the protocol agrees with `f x y`. -/
def successProb {X Y : Type*} (P : UPPProtocol X Y) (f : X → Y → Bool) (x : X) (y : Y) : ℝ :=
  if f x y then P.acceptProb x y else 1 - P.acceptProb x y

/-- Unbounded-error computation (`UPP`): strictly better than `1 / 2` on every input pair `(x, y)`
with no uniform advantage gap required. -/
def Computes {X Y : Type*} (P : UPPProtocol X Y) (f : X → Y → Bool) : Prop :=
  ∀ x y, (1 / 2 : ℝ) < P.successProb f x y

/-- Communication depth (worst-case number of transmitted bits). -/
def depth {X Y : Type*} : UPPProtocol X Y → ℕ
  | .leaf _ _ => 0
  | .alice _ _ L R | .bob _ _ L R => max L.depth R.depth + 1

/-- Number of leaves in the protocol tree. -/
def leafCount {X Y : Type*} : UPPProtocol X Y → ℕ
  | .leaf _ _ => 1
  | .alice _ _ L R | .bob _ _ L R => L.leafCount + R.leafCount

end UPPProtocol

/-! ## 7. Finite-Sum Walsh–Riesz Sums, Reproducing Kernels, `MAJ ∘ Poly_d`, & `sineMask` -/

/-- Complex unit-circle additive character `e(θ) = exp(2πi θ)`. -/
noncomputable def eCircle (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))

/-- Little-endian natural decoding of an `m`-bit Boolean vector `x : Fin m → Bool`. -/
def bitDecode {m : ℕ} (x : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if x j then 2 ^ j.val else 0

/-- Binary inner product `⟨a, x⟩ mod 2` for `a, x : Fin m → Bool`. -/
def bitInner {m : ℕ} (a x : Fin m → Bool) : ZMod 2 :=
  ∑ j : Fin m, boolToZ2 (a j) * boolToZ2 (x j)

/-- Real sign `(-1)^z ∈ {-1, +1}` for `z : ZMod 2`. -/
def z2SignR (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

/-- Binary Walsh–Riesz exponential sum on `[0, 2^m)`:
`F_a(θ) = ∑_{x ∈ {0,1}^m} (-1)^{⟨a, x⟩} e(x θ)`. -/
noncomputable def walshRieszSum {m : ℕ} (a : Fin m → Bool) (θ : ℝ) : ℂ :=
  ∑ x : Fin m → Bool, (z2SignR (bitInner a x) : ℂ) * eCircle ((bitDecode x : ℝ) * θ)

/-- Subset Riesz product for an arbitrary bit subset `S ⊆ Fin m` and mask `a : Fin m → Bool`:
`R_{S, a}(θ) = ∏_{j ∈ S} (1 + (-1)^{a_j} e(2^j θ))`. -/
noncomputable def subsetRieszProd {m : ℕ} (S : Finset (Fin m)) (a : Fin m → Bool) (θ : ℝ) : ℂ :=
  ∏ j ∈ S, (1 + (z2SignR (boolToZ2 (a j)) : ℂ) * eCircle (((2 ^ j.val : ℕ) : ℝ) * θ))

/-- Discrete Fejér kernel `K_R(φ) = ∑_{|k| < R} (1 - |k|/R) e(k φ) ≥ 0`. -/
noncomputable def fejerKernel (R : ℕ) (φ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ),
    (((1 - (Int.natAbs k : ℝ) / (R : ℝ)) : ℝ) : ℂ) * eCircle ((k : ℝ) * φ)

/-- Shifted trapezoidal (generalized de la Vallée Poussin) reproducing kernel:
`T_{A, B, c}(φ) = e(c φ) · (A K_A(φ) - B K_B(φ)) / (A - B)`. -/
noncomputable def trapKernel (A B c : ℕ) (φ : ℝ) : ℂ :=
  eCircle ((c : ℝ) * φ) *
    (((A : ℂ) * fejerKernel A φ - (B : ℂ) * fejerKernel B φ) / ((A - B : ℕ) : ℂ))

/-- Boolean degree `≤ d` predicate on `(Fin m → Bool) → ZMod 2` via `(d + 1)`-st discrete derivative. -/
def HasBoolDegLe {m : ℕ} : ℕ → ((Fin m → Bool) → ZMod 2) → Prop
  | 0, f => ∃ c : ZMod 2, ∀ x, f x = c
  | d + 1, f => ∀ h : Fin m → Bool,
      HasBoolDegLe d (fun x => f (fun i => xor (x i) (h i)) + f x)

/-- Depth-2 majority of `s` arbitrary Boolean polynomials of `𝔽₂`-degree `≤ d` (`MAJ_s ∘ Poly_d`). -/
def ComputedByMajOfPolyDeg {m : ℕ} (d s : ℕ) (target : (Fin m → Bool) → ℝ) : Prop :=
  ∃ (polys : Fin s → (Fin m → Bool) → ZMod 2),
    (∀ i, HasBoolDegLe d (polys i)) ∧
    (∀ x, target x ≠ 0 → 0 < target x * ∑ i : Fin s, z2SignR (polys i x))

/-- Convert an `𝔽₂`-vector `Fin m → ZMod 2` to a Boolean vector `Fin m → Bool`. -/
def vecToBool {m : ℕ} (v : Fin m → ZMod 2) : Fin m → Bool := fun i => z2ToBool (v i)

/-- Anti-aliased sine parity mask `s_q(t) = -sin(2π ((q-1)/2) t / q)` on `ZMod q`. -/
noncomputable def sineMask (q : ℕ) (t : ZMod q) : ℝ :=
  -Real.sin (2 * Real.pi * (((q - 1) / 2 : ℕ) : ℝ) * (t.val : ℝ) / (q : ℝ))

/-- Half-frequency `h_q = (q - 1) / 2` in `ZMod q`. -/
def halfFreq (q : ℕ) : ZMod q := (((q - 1) / 2 : ℕ) : ZMod q)

/-! ## 8. Literal Bitcoin `secp256k1` & `NIST P-521` Target Predicates -/

/-- Canonical little-endian `m`-bit representation of a natural number `v < 2^m`. -/
def decodeFinBits {m : ℕ} (v : ℕ) (_hlt : v < 2 ^ m) : Fin m → Bool :=
  fun i => decide ((v / 2 ^ i.val) % 2 = 1)

/-- Taproot symmetric ECDLP bit `1_{n/4 < k < 3n/4}`: invariant under `k ↔ -k`. -/
def taprootMidScalarBit (n : ℕ) (k : ZMod n) : Bool :=
  decide (n < 4 * k.val ∧ 4 * k.val < 3 * n)

/-- Classical Boolean indicator for `IsSquare y` (avoids `Fintype.decidableExistsFintype`
over 256-bit / 521-bit `ZMod p` moduli). -/
noncomputable def isSquareBool {α : Type*} [Mul α] (y : α) : Bool :=
  @decide (IsSquare y) (Classical.propDecidable _)

/-- Curve membership predicate `isValidSecpX`: whether `x³ + 7` is a square in `𝔽_{secp256k1_p}`
on the 255-bit lower half-cube `[0, 2^255) ⊂ [0, p)`. -/
noncomputable def isValidSecpX (x : Fin 255 → Bool) : Bool :=
  isSquareBool ((bitDecode x : ZMod secp256k1_p) ^ 3 + ((7 : ℕ) : ZMod secp256k1_p))

/-- Signed curve membership `χ₂(x³ + 7) ∈ {-1, +1}` on `[0, 2^255)` for literal `secp256k1`. -/
noncomputable def secpValidSign (x : Fin 255 → Bool) : ℝ :=
  (quadraticChar (ZMod secp256k1_p) ((bitDecode x : ZMod secp256k1_p) ^ 3 + ((7 : ℕ) : ZMod secp256k1_p)) : ℝ)

/-- Curve membership predicate `isValidP521X`: whether `x³ - 3x + b₅₂₁` is a square in `𝔽_{p521_p}`
on the 520-bit lower half-cube `[0, 2^520) ⊂ [0, p)`. -/
noncomputable def isValidP521X (x : Fin 520 → Bool) : Bool :=
  isSquareBool ((bitDecode x : ZMod p521_p) ^ 3 + (-((3 : ℕ) : ZMod p521_p)) * (bitDecode x : ZMod p521_p) +
    (p521_b : ZMod p521_p))

/-- Signed curve membership `χ₂(x³ - 3x + b₅₂₁) ∈ {-1, +1}` on `[0, 2^520)` for literal `NIST P-521`. -/
noncomputable def p521ValidSign (x : Fin 520 → Bool) : ℝ :=
  (quadraticChar (ZMod p521_p)
    ((bitDecode x : ZMod p521_p) ^ 3 + (-((3 : ℕ) : ZMod p521_p)) * (bitDecode x : ZMod p521_p) +
      (p521_b : ZMod p521_p)) : ℝ)

/-- Left-player bit-vector type for an arbitrary subset `S ⊆ Fin m` of bit coordinates:
supported strictly inside `S` (zero outside `S`), of cardinality `2 ^ S.card`. -/
def PartitionLeft {m : ℕ} (S : Finset (Fin m)) : Type :=
  {u : Fin m → Bool // ∀ j : Fin m, j ∉ S → u j = false}

/-- Right-player bit-vector type for the complement `Sᶜ`:
supported strictly outside `S` (zero inside `S`), of cardinality `2 ^ (m - S.card)`. -/
def PartitionRight {m : ℕ} (S : Finset (Fin m)) : Type :=
  {v : Fin m → Bool // ∀ j : Fin m, j ∈ S → v j = false}

noncomputable instance instFintypePartitionLeft {m : ℕ} (S : Finset (Fin m)) :
    Fintype (PartitionLeft S) := by
  unfold PartitionLeft; infer_instance

noncomputable instance instFintypePartitionRight {m : ℕ} (S : Finset (Fin m)) :
    Fintype (PartitionRight S) := by
  unfold PartitionRight; infer_instance

/-- Merge Alice's bit vector on `S` with Bob's bit vector on `Sᶜ`. -/
def mergePartitionBits {m : ℕ} (S : Finset (Fin m))
    (u : PartitionLeft S) (v : PartitionRight S) : Fin m → Bool :=
  fun j => if j ∈ S then u.1 j else v.1 j

/-- Truncated 22-bit scalar multiplication output `k ↦ x_{0..21}(kG)` on literal Bitcoin `secp256k1`. -/
def secp256k1SmulLow22 (k : Fin 255 → Bool) (i : Fin 22) : Bool :=
  decide (((affPointX (bitDecode k • secp256k1_G)).val / 2 ^ i.val) % 2 = 1)

/-- Truncated 81-bit scalar multiplication output `k ↦ x_{0..80}(kG)` on literal `NIST P-521`. -/
def p521SmulLow81 (k : Fin 520 → Bool) (i : Fin 81) : Bool :=
  decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ i.val) % 2 = 1)


/-! ## 9. Exported Headline Theorems (62 Statements) -/

/-- Exact Riesz product factorization of `walshRieszSum`:
`walshRieszSum a θ = subsetRieszProd Finset.univ a θ`. -/
theorem walshRieszSum_eq_subsetRieszProd_univ {m : ℕ} (a : Fin m → Bool) (θ : ℝ) :
    walshRieszSum a θ = subsetRieszProd Finset.univ a θ := by
  sorry

/-- Subset Riesz product expressed as an explicit trigonometric polynomial over `[0, 2^m)`. -/
theorem subsetRieszProd_eq_trigPoly {m : ℕ} (S : Finset (Fin m)) (a : Fin m → Bool) (θ : ℝ) :
    subsetRieszProd S a θ =
      ∑ x : Fin m → Bool,
        (if ∀ j : Fin m, j ∉ S → x j = false then (z2SignR (bitInner a x) : ℂ) else 0) *
          eCircle ((bitDecode x : ℝ) * θ) := by
  sorry

/-- Exact norm-squared identity for `fejerKernel`:
`K_R(φ) = (1/R) ‖∑_{j < R} e(j φ)‖²`, proving `K_R(φ) ∈ ℝ≥0` everywhere with zero `MeasureTheory`. -/
theorem fejerKernel_eq_normSq_div (R : ℕ) (hR : 0 < R) (φ : ℝ) :
    fejerKernel R φ =
      (((R : ℝ)⁻¹ * ‖∑ j : Fin R, eCircle ((j.val : ℝ) * φ)‖ ^ 2 : ℝ) : ℂ) := by
  sorry

/-- `fejerKernel R φ` is real and nonnegative, so `‖fejerKernel R φ‖ = (fejerKernel R φ).re`. -/
theorem norm_fejerKernel_eq_re (R : ℕ) (hR : 0 < R) (φ : ℝ) :
    ‖fejerKernel R φ‖ = (fejerKernel R φ).re := by
  sorry

/-- Exact modulus-`p` average of `‖fejerKernel R (ξ/p - φ)‖` (`R ≤ p` gives `= 1`, `R < 2p` gives
`≤ 1 + 2 max(0, 1 - p/R)`). -/
theorem fejerKernel_prime_avg_le {p R : ℕ} (hp : 0 < p) (hR : 0 < R) (hR2p : R < 2 * p) (φ : ℝ) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖fejerKernel R ((ξ.val : ℝ) / (p : ℝ) - φ)‖ ≤
      1 + 2 * max 0 (1 - (p : ℝ) / (R : ℝ)) := by
  sorry

/-- **[A1.1b]** Exact finite modulus-`p` `L¹` bound for `trapKernel A B c`. -/
theorem trapezoidal_prime_L1_bound
    {p A B c : ℕ} (hp : 0 < p) (hB : 0 < B) (hBp : B ≤ p) (hBA : B < A) (hA2p : A < 2 * p)
    (φ : ℝ) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖trapKernel A B c ((ξ.val : ℝ) / (p : ℝ) - φ)‖ ≤
      ((A : ℝ) / ((A - B : ℕ) : ℝ)) * (1 + 2 * max 0 (1 - (p : ℝ) / (A : ℝ))) +
        ((B : ℝ) / ((A - B : ℕ) : ℝ)) := by
  sorry

/-- **[A1.1a — General]** Exact zero-aliasing finite-sum reproduction for ANY degree-`< N`
trigonometric polynomial `∑_{x < N} coeff x * e(x θ)` on `Fin M` by `trapKernel A B c`. -/
theorem trapezoidal_exact_reproduction_general
    {N A B c M : ℕ} (hB : 0 < B) (hBA : B < A) (hM : 0 < M)
    (hCovL : c ≤ B) (hCovR : N ≤ c + B + 1)
    (hAliasU : c + A ≤ M) (hAliasL : A + N ≤ M + c + 1)
    (coeff : Fin N → ℂ) (θ : ℝ) :
    (∑ x : Fin N, coeff x * eCircle ((x.val : ℝ) * θ)) =
      ((M : ℝ) : ℂ)⁻¹ *
        ∑ t : Fin M,
          (∑ x : Fin N, coeff x * eCircle ((x.val : ℝ) * ((t.val : ℝ) / (M : ℝ)))) *
            trapKernel A B c (θ - (t.val : ℝ) / (M : ℝ)) := by
  sorry

/-- **[A1.1a — Subset Riesz]** Exact zero-aliasing reproduction for every `subsetRieszProd S a`
(and hence every `walshRieszSum a`) on `Fin M` when `B = 2^(m-1)`, `B < A`, `A + 2^(m-1) ≤ M`. -/
theorem trapezoidal_exact_reproduction_subset
    {m A B M : ℕ} (hm : 1 ≤ m) (hB : B = 2 ^ (m - 1)) (hBA : B < A)
    (hAlias : A + 2 ^ (m - 1) ≤ M) (hM : 0 < M)
    (S : Finset (Fin m)) (a : Fin m → Bool) (θ : ℝ) :
    subsetRieszProd S a θ =
      ((M : ℝ) : ℂ)⁻¹ *
        ∑ t : Fin M, subsetRieszProd S a ((t.val : ℝ) / (M : ℝ)) *
          trapKernel A B (2 ^ (m - 1)) (θ - (t.val : ℝ) / (M : ℝ)) := by
  sorry

/-- Universal prime/modulus `L¹` transfer for ANY degree-`< N` trigonometric polynomial:
`(1/p) ∑_{ξ < p} ‖P(ξ/p)‖ ≤ K(p, A, B) * (1/M) ∑_{t < M} ‖P(t/M)‖`. -/
theorem trigPoly_modulus_L1_le_grid_L1
    {N p A B c M : ℕ} (hp : 0 < p) (hB : 0 < B) (hBp : B ≤ p) (hBA : B < A) (hA2p : A < 2 * p)
    (hM : 0 < M) (hCovL : c ≤ B) (hCovR : N ≤ c + B + 1)
    (hAliasU : c + A ≤ M) (hAliasL : A + N ≤ M + c + 1)
    (coeff : Fin N → ℂ) :
    let P : ℝ → ℂ := fun θ => ∑ x : Fin N, coeff x * eCircle ((x.val : ℝ) * θ)
    (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖P ((ξ.val : ℝ) / (p : ℝ))‖ ≤
      (((A : ℝ) / ((A - B : ℕ) : ℝ)) * (1 + 2 * max 0 (1 - (p : ℝ) / (A : ℝ))) +
        ((B : ℝ) / ((A - B : ℕ) : ℝ))) *
      ((M : ℝ)⁻¹ * ∑ t : Fin M, ‖P ((t.val : ℝ) / (M : ℝ))‖) := by
  sorry

/-- **[A1.2b — Shifted Uniform Subset]** For EVERY subset `S ⊆ Fin m`, EVERY mask `a`,
EVERY `q ≥ 1`, and EVERY real shift `α : ℝ`:
`(1 / (q * 2^m)) ∑_{t < q * 2^m} ‖subsetRieszProd S a ((α + t) / (q * 2^m))‖ ≤ (9/7) * (53/40)^|S|`. -/
theorem subset_riesz_shifted_dyadic_L1_le
    {m q : ℕ} (hq : 1 ≤ q) (S : Finset (Fin m)) (a : Fin m → Bool) (α : ℝ) :
    ((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (q * 2 ^ m), ‖subsetRieszProd S a ((α + (t.val : ℝ)) / ((q * 2 ^ m : ℕ) : ℝ))‖ ≤
        (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ S.card := by
  sorry

/-- **[A1.2b — Unshifted Uniform Subset]** Standard unshifted form (`α = 0`). -/
theorem subset_riesz_dyadic_L1_le
    {m q : ℕ} (hq : 1 ≤ q) (S : Finset (Fin m)) (a : Fin m → Bool) :
    ((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (q * 2 ^ m), ‖subsetRieszProd S a ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ ≤
        (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ S.card := by
  sorry

/-- Tight full-cube (`q = 4`) dyadic `L¹` bound for `walshRieszSum`: `≤ (164143 / 140000) * (53/40)^m`. -/
theorem walsh_riesz_q4_dyadic_L1_le {m : ℕ} (a : Fin m → Bool) :
    ((4 * 2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (4 * 2 ^ m), ‖walshRieszSum a ((t.val : ℝ) / ((4 * 2 ^ m : ℕ) : ℝ))‖ ≤
        (164143 / 140000 : ℝ) * (53 / 40 : ℝ) ^ m := by
  sorry

/-- **[A1.2c — Half-Cube Tight Modulus `L¹` Bound]** For ANY modulus `p` with `2^m < p < 2^(m+1)`
and ANY mask `a : Fin m → Bool` (ZERO `MeasureTheory`!):
`(1/p) ∑_{ξ < p} ‖walshRieszSum a (ξ/p)‖ ≤ K_half * (164143 / 140000) * (53/40)^m`. -/
theorem modulus_walsh_riesz_L1_le_tight
    {m p : ℕ} (hm : 1 ≤ m) (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1)) (a : Fin m → Bool) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum a ((ξ.val : ℝ) / (p : ℝ))‖ ≤
      ((5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
        (164143 / 140000 : ℝ) * (53 / 40 : ℝ) ^ m := by
  sorry

/-- **[A1.2c — Arbitrary Subset Half-Cube Modulus `L¹` Bound]** For ANY `S ⊆ Fin m` and `2^m < p < 2^(m+1)`. -/
theorem modulus_subset_riesz_L1_le
    {m p : ℕ} (hm : 1 ≤ m) (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1))
    (S : Finset (Fin m)) (a : Fin m → Bool) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖subsetRieszProd S a ((ξ.val : ℝ) / (p : ℝ))‖ ≤
      ((5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
        (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ S.card := by
  sorry

/-- Sharp discrete Dirichlet `L¹` bound on an even grid `Fin (2 * H)` (`H ≥ 1`, `Q ≤ 2 * H`):
`(1 / (2 * H)) ∑_{t < 2 * H} ‖∑_{v < Q} e(v t / (2 * H))‖ ≤ (2 / π) ln (2 * H) + 2`. -/
theorem discrete_dirichlet_even_grid_L1_le {H Q : ℕ} (hH : 1 ≤ H) (hQH : Q ≤ 2 * H) :
    ((2 * H : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (2 * H), ‖∑ v ∈ Finset.range Q, eCircle ((v : ℝ) * ((t.val : ℝ) / ((2 * H : ℕ) : ℝ)))‖ ≤
        (2 / Real.pi) * Real.log ((2 * H : ℕ) : ℝ) + 2 := by
  sorry

/-- Prime/odd-modulus shifted geometric-sum `L¹` bound for arbitrary frequency `θ : ℝ`:
`(1/p) ∑_{ξ < p} ‖∑_{x < p} e(x (θ - ξ/p))‖ ≤ Real.log p + 3` for every odd `p ≥ 3`. -/
theorem shifted_geometric_modulus_L1_le {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p) (θ : ℝ) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖∑ x ∈ Finset.range p, eCircle ((x : ℝ) * (θ - (ξ.val : ℝ) / (p : ℝ)))‖ ≤
      Real.log (p : ℝ) + 3 := by
  sorry

/-- **[A1.3a]** Schnorr / Boyar–Peralta–Pochuev Affine-Subspace Collapse for EVERY arbitrary-depth
`MCCircuit m 1`: there exists a linear subspace `K ≤ (Fin m → ZMod 2)` of dimension `cV ≤ C.mcSize`
and an affine function `⟨a, x⟩ + b` such that `C` agrees with `⟨a, x⟩ + b` on `K^⊥` (size `2^{m - cV}`). -/
theorem mc_affine_subspace_collapse {m : ℕ} (C : MCCircuit m 1) :
    ∃ (K : Submodule (ZMod 2) (Fin m → ZMod 2))
      (a : Fin m → Bool) (b : ZMod 2),
      Module.finrank (ZMod 2) K ≤ C.mcSize ∧
      Fintype.card K = 2 ^ (Module.finrank (ZMod 2) K) ∧
      ∀ (x : Fin m → Bool), (∀ w ∈ K, bitInner (vecToBool w) x = 0) →
        boolToZ2 (C.eval x ⟨0, Nat.zero_lt_one⟩) = bitInner a x + b := by
  sorry

/-- Universal `MC` lower bound from uniform Walsh flatness on total `±1` targets:
if `∀ a, |∑ x, target x * (-1)^{⟨a, x⟩}| ≤ B`, then `2^m ≤ 2^{C.mcSize} * B`. -/
theorem mc_lower_of_walsh_flat {m : ℕ} {target : (Fin m → Bool) → ℝ} {B : ℝ}
    (hpm : ∀ x, target x = 1 ∨ target x = -1)
    (hflat : ∀ a : Fin m → Bool, |∑ x : Fin m → Bool, target x * z2SignR (bitInner a x)| ≤ B)
    (C : MCCircuit m 1)
    (hC : ∀ x : Fin m → Bool, z2SignR (boolToZ2 (C.eval x ⟨0, Nat.zero_lt_one⟩)) = target x) :
    (2 ^ m : ℝ) ≤ (2 ^ C.mcSize : ℝ) * B := by
  sorry

/-- Universal weighted-minorant `MC` lower bound on arbitrary index set `S_idx` with map
`proj : ι → (Fin m → Bool)`. Powers Taproot symmetric ECDLP, BIP-340 `lift_x`, and `k ↦ x_j(kG)`
simultaneously with zero duplication! -/
theorem mc_lower_of_weighted_minorant {m : ℕ} {ι : Type*} (S_idx : Finset ι)
    (proj : ι → (Fin m → Bool)) (C : MCCircuit m 1)
    (W_agree W_minor : ι → ℝ) (DC_coeff E_agree E_minor : ℝ)
    (hE_nn : 0 ≤ E_agree + E_minor)
    (hmin_pt : ∀ i ∈ S_idx, W_minor i ≤ z2SignR (boolToZ2 (C.eval (proj i) ⟨0, Nat.zero_lt_one⟩)) * W_agree i)
    (hagree_ub : ∀ u : Fin m → Bool, |∑ i ∈ S_idx, z2SignR (bitInner u (proj i)) * W_agree i| ≤ E_agree)
    (hminor_lb : ∀ (K : Submodule (ZMod 2) (Fin m → ZMod 2)),
      let indV : (Fin m → Bool) → ℝ := fun x =>
        ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, z2SignR (bitInner (vecToBool w.1) x)
      DC_coeff * (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) - E_minor ≤
        ∑ i ∈ S_idx, indV (proj i) * W_minor i) :
    DC_coeff * (2 ^ m : ℝ) ≤ (2 ^ C.mcSize : ℝ) * (E_agree + E_minor) := by
  sorry

/-- Universal `MAJ_s ∘ Poly_1` (`MAJ ∘ XOR`) lower bound from uniform Walsh flatness:
`2^m ≤ s * B`. -/
theorem maj_poly1_lower_of_walsh_flat {m s : ℕ} {target : (Fin m → Bool) → ℝ} {B : ℝ}
    (hpm : ∀ x, target x = 1 ∨ target x = -1)
    (hflat : ∀ a : Fin m → Bool, |∑ x : Fin m → Bool, target x * z2SignR (bitInner a x)| ≤ B)
    (hmaj : ComputedByMajOfPolyDeg 1 s target) :
    (2 ^ m : ℝ) ≤ (s : ℝ) * B := by
  sorry

/-- Exact 2-mode Fourier decomposition of `sineMask q` (`L¹ = 1`, zero DC mode!). -/
theorem sineMask_eq_stdAddChar {q : ℕ} [NeZero q] (t : ZMod q) :
    ((sineMask q t : ℝ) : ℂ) =
      (Complex.I / 2) * (ZMod.stdAddChar (halfFreq q * t) : ℂ) +
      (-(Complex.I / 2)) * (ZMod.stdAddChar (-(halfFreq q) * t) : ℂ) := by
  sorry

/-- Exact sign alignment of `sineMask q t` with `(-1)^{t.val % 2}` for odd `q ≥ 3`. -/
theorem sineMask_mul_lsb_eq_sin {q : ℕ} [NeZero q] (hodd : Odd q) (t : ZMod q) :
    sineMask q t * (if t.val % 2 = 0 then (1 : ℝ) else -1) =
      Real.sin (Real.pi * (t.val : ℝ) / (q : ℝ)) := by
  sorry

/-- **[A1.3b]** Paired-sine `sin²` minorant and exact 3-mode Fourier identity:
for `1 ≤ t < q`, `sin²(π t / q) ≤ sin(π t / q)` and
`sin²(π t / q) = 1/2 - (1/4) e(t/q) - (1/4) e(-t/q)`. -/
theorem sin_sq_le_sin_and_eCircle {q t : ℕ} (ht : 1 ≤ t) (htq : t < q) :
    (Real.sin (Real.pi * (t : ℝ) / (q : ℝ))) ^ 2 ≤ Real.sin (Real.pi * (t : ℝ) / (q : ℝ)) ∧
    0 ≤ Real.sin (Real.pi * (t : ℝ) / (q : ℝ)) ∧
    (((Real.sin (Real.pi * (t : ℝ) / (q : ℝ))) ^ 2 : ℝ) : ℂ) =
      (1 / 2 : ℂ) - (1 / 4 : ℂ) * eCircle ((t : ℝ) / (q : ℝ)) -
        (1 / 4 : ℂ) * eCircle (-(t : ℝ) / (q : ℝ)) := by
  sorry

/-- Symmetric cosine `cos²` minorant for Taproot symmetric ECDLP (`1_{n/4 < k < 3n/4}`):
for every `n ≥ 5`, `k ∈ [1, n - 1]`,
`(-cos(2π k / n)) * (if n < 4 * k ∧ 4 * k < 3 * n then 1 else -1) = |cos(2π k / n)| ≥ cos²(2π k / n)`
and `cos²(2π k / n) = 1/2 + (1/4) e(2k/n) + (1/4) e(-2k/n)`. -/
theorem taproot_cos_sq_minorant {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))) ^ 2 ≤
      (-Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))) *
        (if n < 4 * k ∧ 4 * k < 3 * n then (1 : ℝ) else -1) ∧
    ((-Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) =
      -(1 / 2 : ℂ) * eCircle ((k : ℝ) / (n : ℝ)) - (1 / 2 : ℂ) * eCircle (-(k : ℝ) / (n : ℝ)) ∧
    (((Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))) ^ 2 : ℝ) : ℂ) =
      (1 / 2 : ℂ) + (1 / 4 : ℂ) * eCircle ((2 * (k : ℝ)) / (n : ℝ)) +
        (1 / 4 : ℂ) * eCircle (-(2 * (k : ℝ)) / (n : ℝ)) := by
  sorry

/-- Shifted-sine bit-`j` minorant: for EVERY bit index `j : ℕ` and EVERY natural `x : ℕ`,
`s_j(x) = sin(π (x + 1/2) / 2^j)` agrees in sign with `(-1)^{(x / 2^j) % 2}` EVERYWHERE,
satisfies `s_j(x)² ≤ |s_j(x)|`, and has exact 2-mode / 3-mode `eCircle` expansions! -/
theorem bit_j_shifted_sin_minorant (j x : ℕ) :
    let s : ℝ := Real.sin (Real.pi * ((x : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))
    s ^ 2 ≤ (if (x / 2 ^ j) % 2 = 0 then (1 : ℝ) else -1) * s ∧
    ((s : ℝ) : ℂ) =
      (-Complex.I / 2) * eCircle (((x : ℝ) + 1 / 2) / ((2 ^ (j + 1) : ℕ) : ℝ)) +
      (Complex.I / 2) * eCircle (-(((x : ℝ) + 1 / 2) / ((2 ^ (j + 1) : ℕ) : ℝ))) ∧
    ((s ^ 2 : ℝ) : ℂ) =
      (1 / 2 : ℂ) -
      (1 / 4 : ℂ) * eCircle (((x : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ)) -
      (1 / 4 : ℂ) * eCircle (-(((x : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))) := by
  sorry

/-- Universal smooth elliptic cubic pair non-squareness (`p ≥ 5`):
for EVERY prime `p ≥ 5`, EVERY smooth cubic `H(X) = X³ + a X + b` (`4 a³ + 27 b² ≠ 0`),
and EVERY pair of distinct shifts `c₁ ≠ c₂ : ZMod p`, `H(X + c₁) * H(X + c₂)` is monic of degree `6`
and NOT a square in `(ZMod p)[X]`. -/
theorem smooth_cubic_shift_prod_not_isSquare
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b c₁ c₂ : ZMod p} (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hc : c₁ ≠ c₂) :
    let g₁ : Polynomial (ZMod p) :=
      (Polynomial.X + Polynomial.C c₁) ^ 3 + Polynomial.C a * (Polynomial.X + Polynomial.C c₁) + Polynomial.C b
    let g₂ : Polynomial (ZMod p) :=
      (Polynomial.X + Polynomial.C c₂) ^ 3 + Polynomial.C a * (Polynomial.X + Polynomial.C c₂) + Polynomial.C b
    (g₁ * g₂).Monic ∧ (g₁ * g₂).natDegree = 6 ∧ ¬ IsSquare (g₁ * g₂) := by
  sorry

/-- **100% Unconditional Full `E1` Sharp Weil Bound on Literal `NIST P-521`** (`secp521r1`,
`y² = x³ - 3x + b₅₂₁` over `𝔽_{2^521 - 1}`), for EVERY `α ∈ ℤ/p521_n ℤ` and `(ξ, η) ≠ (0, 0)`.
Combines Ben Carman's 27-step ECPP `NIST P-521` primality with the full `E1` Lang–Weil
`nist_type_a_neg3_full_E1_sharp_weil_impl` — ZERO unproved hypotheses! -/
theorem p521_full_E1_sharp_weil
    (α : ZMod p521_n) {ξ η : ZMod p521_p} (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod p521_n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (p521_n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • p521_G) + η * affPointY (k.val • p521_G)).val : ℂ) /
          (p521_p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (p521_p : ℝ) else 3 * Real.sqrt (p521_p : ℝ) := by
  sorry

/-- Pure Lang twist (`ξ = η = 0, α ≠ 0`) on literal `NIST P-521`: exact `= -1`. -/
theorem p521_pure_lang_eq_neg_one {α : ZMod p521_n} (hα : α ≠ 0) :
    (∑ k ∈ (Finset.univ : Finset (ZMod p521_n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (p521_n : ℂ))) = -1 := by
  sorry

/-- Universal curve-membership Walsh flatness:
`|∑_{x < 2^m} χ₂(x³ + ax + b) (-1)^{⟨u, x⟩}| ≤ 3 √p * L1p`. -/
theorem cofactor_one_validX_walsh_flat
    {p m : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (a b : ZMod p)
    (h2m : 2 ^ m ≤ p) {L1p : ℝ} (hL1p : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1p)
    (u : Fin m → Bool) :
    |∑ x : Fin m → Bool,
      (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
        z2SignR (bitInner u x)| ≤
      3 * Real.sqrt (p : ℝ) * L1p := by
  sorry

/-- Universal Taproot Symmetric ECDLP `MC` floor (`2^m ≤ 2^{C.mcSize} * (12 √p L1p + 3)`),
using the zero-log symmetric cosine `cos²` minorant and full `E1` Lang–Weil! -/
theorem cofactor_one_taproot_sym_mc_bound
    {p n m : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p) (hn3 : 3 ≤ n)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (h2m : 2 ^ m < p) {L1p : ℝ} (hL1p_nn : 0 ≤ L1p) (hL1p : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1p)
    (C : MCCircuit m 1)
    (hC : ∀ (k : ZMod n), k ≠ 0 → ∀ (hlt : (affPointX (k.val • G)).val < 2 ^ m),
      C.eval (decodeFinBits (affPointX (k.val • G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
        taprootMidScalarBit n k) :
    (2 ^ m : ℝ) ≤ (2 ^ C.mcSize : ℝ) * (12 * Real.sqrt (p : ℝ) * L1p + 3) := by
  sorry

/-- Universal BIP-340 `lift_x(x) ↦ lsb(k)` (`y` even!) arbitrary-depth `MC` floor:
`2^m ≤ 2^{C.mcSize} * (30 √p L1p + 1)` — 100% unconditional from full `E1` Lang–Weil + Paired-Sine `sin²`
minorant (ZERO log factors, ZERO `G4`)! -/
theorem cofactor_one_bip340_lift_x_mc_bound
    {p n m : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p) (hn3 : 3 ≤ n)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (h2m : 2 ^ m < p) {L1p : ℝ} (hL1p_nn : 0 ≤ L1p) (hL1p : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1p)
    (C : MCCircuit m 1)
    (hC : ∀ (k : ZMod n), k ≠ 0 → (affPointY (k.val • G)).val % 2 = 0 →
      ∀ (hlt : (affPointX (k.val • G)).val < 2 ^ m),
        C.eval (decodeFinBits (affPointX (k.val • G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          decide (k.val % 2 = 1)) :
    (2 ^ m : ℝ) ≤ (2 ^ C.mcSize : ℝ) * (30 * Real.sqrt (p : ℝ) * L1p + 1) := by
  sorry

/-- Universal Scalar Multiplication LSB `k ↦ x_0(kG)` arbitrary-depth `MC` floor:
`2^m ≤ 2^{C.mcSize} * (9 √p L1n + 1)` (zero log factor via `sineMask` + `sin²` minorant)! -/
theorem cofactor_one_smul_x_lsb_mc_bound
    {p n m : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (h2m : 2 ^ m < n) {L1n : ℝ} (hL1n_nn : 0 ≤ L1n) (hL1n : ∀ u : Fin m → Bool,
      (n : ℝ)⁻¹ * ∑ α : Fin n, ‖walshRieszSum u ((α.val : ℝ) / (n : ℝ))‖ ≤ L1n)
    (C : MCCircuit m 1)
    (hC : ∀ k : Fin m → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide ((affPointX (bitDecode k • G)).val % 2 = 1)) :
    (2 ^ m : ℝ) ≤ (2 ^ C.mcSize : ℝ) * (9 * Real.sqrt (p : ℝ) * L1n + 1) := by
  sorry

/-- Universal Scalar Multiplication MSB `k ↦ x_m(kG)` (`2^m < p < 2^{m+1}`) arbitrary-depth `MC` floor:
`2^m ≤ 2^{C.mcSize} * (9 √p L1n + 1 + 8 * (2^{m+1} - p))` (zero log factor via `sin(2π x / p)`!). -/
theorem cofactor_one_smul_x_msb_mc_bound
    {p n m : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p) (hn3 : 3 ≤ n)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (hp2m1 : p < 2 ^ (m + 1)) (h2mn : 2 ^ m < n)
    {L1n : ℝ} (hL1n_nn : 0 ≤ L1n) (hL1n : ∀ u : Fin m → Bool,
      (n : ℝ)⁻¹ * ∑ α : Fin n, ‖walshRieszSum u ((α.val : ℝ) / (n : ℝ))‖ ≤ L1n)
    (C : MCCircuit m 1)
    (hC : ∀ k : Fin m → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • G)).val / 2 ^ m) % 2 = 1)) :
    (2 ^ m : ℝ) ≤ (2 ^ C.mcSize : ℝ) *
      (9 * Real.sqrt (p : ℝ) * L1n + 1 + 8 * ((2 ^ (m + 1) - p : ℕ) : ℝ)) := by
  sorry

/-- Universal Scalar Multiplication EVERY bit `j` (`1 ≤ j ≤ m`) arbitrary-depth `MC` floor:
`(1/2 - (1/2) * ((2^{m+1} - p) / p)) * 2^m ≤ 2^{C.mcSize} * ((9/2) √p L1n (ln p + 3) + (2^{m+1} - p) + 1/2)`.
Uses the shifted-sine `sin(π (x + 1/2) / 2^j)` minorant + `shifted_geometric_modulus_L1_le` (SINGLE `ln p`!) -/
theorem cofactor_one_smul_x_any_bit_mc_bound
    {p n m j : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (h2mp : 2 ^ m < p) (hp2m1 : p < 2 ^ (m + 1)) (h2mn : 2 ^ m < n)
    (hj1 : 1 ≤ j) (hjm : j ≤ m)
    {L1n : ℝ} (hL1n_nn : 0 ≤ L1n) (hL1n : ∀ u : Fin m → Bool,
      (n : ℝ)⁻¹ * ∑ α : Fin n, ‖walshRieszSum u ((α.val : ℝ) / (n : ℝ))‖ ≤ L1n)
    (C : MCCircuit m 1)
    (hC : ∀ k : Fin m → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • G)).val / 2 ^ j) % 2 = 1)) :
    (1 / 2 - (1 / 2) * (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ))) * (2 ^ m : ℝ) ≤
      (2 ^ C.mcSize : ℝ) *
        ((9 / 2 : ℝ) * Real.sqrt (p : ℝ) * L1n * (Real.log (p : ℝ) + 3) +
          ((2 ^ (m + 1) - p : ℕ) : ℝ) + 1 / 2) := by
  sorry

/-- **Zero-Hypothesis Uniform Walsh Flatness of Literal `secp256k1` Curve Membership:**
for EVERY 255-bit mask `u`, `1984197 * |∑_{x < 2^255} χ₂(x³ + 7) (-1)^{⟨u, x⟩}| < 2^255`. -/
theorem secp256k1_isValidX_walsh_flat (u : Fin 255 → Bool) :
    (1984197 : ℝ) * |∑ x : Fin 255 → Bool, secpValidSign x * z2SignR (bitInner u x)| < (2 : ℝ) ^ 255 := by
  sorry

/-- **Zero-Hypothesis Uniform Walsh Flatness of Literal `NIST P-521` Curve Membership:**
for EVERY 520-bit mask `u`, `62620208638354 * |∑_{x < 2^520} χ₂(x³ - 3x + b₅₂₁) (-1)^{⟨u, x⟩}| < 2^520`. -/
theorem p521_isValidX_walsh_flat (u : Fin 520 → Bool) :
    (62620208638354 : ℝ) * |∑ x : Fin 520 → Bool, p521ValidSign x * z2SignR (bitInner u x)| < (2 : ℝ) ^ 520 := by
  sorry

theorem secp256k1_isValidX_mc_ge_21 (C : MCCircuit 255 1)
    (hC : ∀ x : Fin 255 → Bool, C.eval x ⟨0, Nat.zero_lt_one⟩ = isValidSecpX x) :
    21 ≤ C.mcSize := by
  sorry

/-- **[FLAGSHIP A1.4a' — Bitcoin `secp256k1` `isValidSecpX` `MAJ ∘ XOR > 1,984,197 > 2^{20.92}`]:**
Every `MAJ_s ∘ Poly_1` (`MAJ ∘ XOR`) circuit computing literal `secp256k1` curve membership has
`1,984,197 < s`, `2^20 < s`, and `2^2092 < s^100` (`s > 2^{20.92}`) — ZERO unproved hypotheses! -/
theorem secp256k1_isValidX_maj_xor_gt {s : ℕ}
    (hmaj : ComputedByMajOfPolyDeg 1 s secpValidSign) :
    1984197 < s ∧ 2 ^ 20 < s ∧ 2 ^ 2092 < s ^ 100 := by
  sorry

/-- **[FLAGSHIP A1.4b — `NIST P-521` `isValidP521X` `MC ≥ 46`]:**
Every arbitrary-depth `XOR/AND/1` circuit computing literal `NIST P-521` curve membership on `[0, 2^520)`
uses at least **46 AND gates** — ZERO unproved hypotheses! -/
theorem p521_isValidX_mc_ge_46 (C : MCCircuit 520 1)
    (hC : ∀ x : Fin 520 → Bool, C.eval x ⟨0, Nat.zero_lt_one⟩ = isValidP521X x) :
    46 ≤ C.mcSize := by
  sorry

/-- **[FLAGSHIP A1.4b' — `NIST P-521` `isValidP521X` `MAJ ∘ XOR > 6.26 × 10^{13} > 2^{45.83}`]:**
Every `MAJ_s ∘ Poly_1` (`MAJ ∘ XOR`) circuit computing literal `NIST P-521` curve membership has
`62,620,208,638,354 < s`, `2^45 < s`, and `2^4583 < s^100` (`s > 2^{45.83}`) — ZERO unproved hypotheses! -/
theorem p521_isValidX_maj_xor_gt {s : ℕ}
    (hmaj : ComputedByMajOfPolyDeg 1 s p521ValidSign) :
    62620208638354 < s ∧ 2 ^ 45 < s ∧ 2 ^ 4583 < s ^ 100 := by
  sorry

/-- **[FLAGSHIP A1.4c — Bitcoin `secp256k1` Taproot Symmetric ECDLP `MC ≥ 19` (beats Blueprint `15`!)]:**
Computing `1_{n/4 < k < 3n/4}` from the x-only Taproot pubkey `x(kG) < 2^255` alone requires at least
**19 AND gates** at arbitrary depth — ZERO unproved hypotheses! -/
theorem secp256k1_taproot_sym_ecdlp_mc_ge_19 (C : MCCircuit 255 1)
    (hC : ∀ (k : ZMod secp256k1_n), k ≠ 0 →
      ∀ (hlt : (affPointX (k.val • secp256k1_G)).val < 2 ^ 255),
        C.eval (decodeFinBits (affPointX (k.val • secp256k1_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          taprootMidScalarBit secp256k1_n k) :
    19 ≤ C.mcSize := by
  sorry

/-- **[FLAGSHIP A1.4d — `NIST P-521` Taproot Symmetric ECDLP `MC ≥ 44` (beats Blueprint `38`!)]:**
Computing `1_{n/4 < k < 3n/4}` from `x(kG) < 2^520` alone requires at least **44 AND gates** at
arbitrary depth — ZERO unproved hypotheses! -/
theorem p521_taproot_sym_ecdlp_mc_ge_44 (C : MCCircuit 520 1)
    (hC : ∀ (k : ZMod p521_n), k ≠ 0 →
      ∀ (hlt : (affPointX (k.val • p521_G)).val < 2 ^ 520),
        C.eval (decodeFinBits (affPointX (k.val • p521_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          taprootMidScalarBit p521_n k) :
    44 ≤ C.mcSize := by
  sorry

/-- **[FLAGSHIP A1.4e — Bitcoin `secp256k1` BIP-340 `lift_x(x) ↦ lsb(k)` `MC ≥ 18`]:**
Every arbitrary-depth `XOR/AND/1` circuit inverting literal BIP-340 `lift_x(x)` (`y` even!) to `lsb(k)`
on `x < 2^255` uses at least **18 AND gates** — 100% unconditional from full `E1` Lang–Weil, ZERO `G4`! -/
theorem secp256k1_bip340_lift_x_mc_ge_18 (C : MCCircuit 255 1)
    (hC : ∀ (k : ZMod secp256k1_n), k ≠ 0 →
      (affPointY (k.val • secp256k1_G)).val % 2 = 0 →
      ∀ (hlt : (affPointX (k.val • secp256k1_G)).val < 2 ^ 255),
        C.eval (decodeFinBits (affPointX (k.val • secp256k1_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          decide (k.val % 2 = 1)) :
    18 ≤ C.mcSize := by
  sorry

/-- **[FLAGSHIP A1.4f — `NIST P-521` BIP-340 `lift_x(x) ↦ lsb(k)` `MC ≥ 43`]:**
Every arbitrary-depth `XOR/AND/1` circuit inverting literal `NIST P-521` `lift_x(x)` (`y` even!) to `lsb(k)`
on `x < 2^520` uses at least **43 AND gates** — 100% unconditional from full `E1` Lang–Weil, ZERO `G4`! -/
theorem p521_bip340_lift_x_mc_ge_43 (C : MCCircuit 520 1)
    (hC : ∀ (k : ZMod p521_n), k ≠ 0 →
      (affPointY (k.val • p521_G)).val % 2 = 0 →
      ∀ (hlt : (affPointX (k.val • p521_G)).val < 2 ^ 520),
        C.eval (decodeFinBits (affPointX (k.val • p521_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          decide (k.val % 2 = 1)) :
    43 ≤ C.mcSize := by
  sorry

/-- **[FLAGSHIP A1.4g — Bitcoin `secp256k1` Scalar Mult LSB `k ↦ x_0(kG)` `MC ≥ 20` (beats Blueprint `15`!)]:** -/
theorem secp256k1_smul_x_lsb_mc_ge_20 (C : MCCircuit 255 1)
    (hC : ∀ k : Fin 255 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide ((affPointX (bitDecode k • secp256k1_G)).val % 2 = 1)) :
    20 ≤ C.mcSize := by
  sorry

/-- **[FLAGSHIP A1.4h — Bitcoin `secp256k1` Scalar Mult MSB `k ↦ x_{255}(kG)` `MC ≥ 20` (beats Blueprint `15`!)]:** -/
theorem secp256k1_smul_x_msb_mc_ge_20 (C : MCCircuit 255 1)
    (hC : ∀ k : Fin 255 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ =
        decide (((affPointX (bitDecode k • secp256k1_G)).val / 2 ^ 255) % 2 = 1)) :
    20 ≤ C.mcSize := by
  sorry

/-- **[FLAGSHIP A1.4i — Bitcoin `secp256k1` Scalar Mult EVERY Bit `j < 256`, `k ↦ x_j(kG)` `MC ≥ 12` (beats Blueprint `9`!)]:** -/
theorem secp256k1_smul_x_any_bit_mc_ge_12 (j : ℕ) (hj : j < 256) (C : MCCircuit 255 1)
    (hC : ∀ k : Fin 255 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ =
        decide (((affPointX (bitDecode k • secp256k1_G)).val / 2 ^ j) % 2 = 1)) :
    12 ≤ C.mcSize := by
  sorry

/-- **[FLAGSHIP A1.4j — `NIST P-521` Scalar Mult LSB `k ↦ x_0(kG)` `MC ≥ 45` (beats Blueprint `38`!)]:** -/
theorem p521_smul_x_lsb_mc_ge_45 (C : MCCircuit 520 1)
    (hC : ∀ k : Fin 520 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide ((affPointX (bitDecode k • p521_G)).val % 2 = 1)) :
    45 ≤ C.mcSize := by
  sorry

/-- **[FLAGSHIP A1.4k — `NIST P-521` Scalar Mult MSB `k ↦ x_{520}(kG)` `MC ≥ 45` (beats Blueprint `38`!)]:** -/
theorem p521_smul_x_msb_mc_ge_45 (C : MCCircuit 520 1)
    (hC : ∀ k : Fin 520 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ =
        decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ 520) % 2 = 1)) :
    45 ≤ C.mcSize := by
  sorry

/-- **[FLAGSHIP A1.4l — `NIST P-521` Scalar Mult EVERY Bit `j < 521`, `k ↦ x_j(kG)` `MC ≥ 36` (beats Blueprint `32`!)]:** -/
theorem p521_smul_x_any_bit_mc_ge_36 (j : ℕ) (hj : j < 521) (C : MCCircuit 520 1)
    (hC : ∀ k : Fin 520 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ =
        decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ j) % 2 = 1)) :
    36 ≤ C.mcSize := by
  sorry

/-- **Universal Smooth-Cubic Arbitrary Bit-Partition Gram Off-Diagonal Bound:**
for EVERY smooth short Weierstrass cubic `H(X) = X³ + aX + b` over `𝔽_p` (`p ≥ 5`, `4a³ + 27b² ≠ 0`,
no `𝔽_p`-roots) with `2^m < p < 2^{m+1}`, EVERY bit-subset `S ⊆ Fin m`, and EVERY distinct pair
`v₁ ≠ v₂` supported on `Sᶜ`, the Gram off-diagonal entry is bounded via `smooth_cubic_shift_prod_not_isSquare`
+ `WeilCharSumEngine` (`6 √p`) + `modulus_subset_riesz_L1_le` (`(9/7)(53/40)^{|S|}`)! -/
theorem arbitrary_bit_partition_gram_offdiag_le
    {p m : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hm : 1 ≤ m)
    (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1))
    (a b : ZMod p) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hno_zero : ∀ x : ZMod p, x ^ 3 + a * x + b ≠ 0)
    (S : Finset (Fin m)) (v₁ v₂ : PartitionRight S) (hv : v₁ ≠ v₂) :
    let pred : (Fin m → Bool) → Bool := fun x =>
      isSquareBool ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b)
    let M := boolSignMatrix (fun (u : PartitionLeft S) (v : PartitionRight S) =>
      pred (mergePartitionBits S u v))
    |∑ u : PartitionLeft S, M u v₁ * M u v₂| ≤
      6 * Real.sqrt (p : ℝ) *
        ((5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
        (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ S.card := by
  sorry

/-- **[FLAGSHIP A2.1a — Bitcoin `secp256k1` Arbitrary `(242, 13)` Bit-Partition `signRank ≥ 54` (`> 2^{5.73}`)]:**
For EVERY subset `S ⊆ Fin 255` of size `|S| = 242` (NO contiguity / bit-ordering assumption!),
the `2^{242} × 2^{13}` sign matrix of `isValidSecpX` has `signRank ≥ 54`. -/
theorem secp256k1_isValidX_arbitrary_partition_signRank_ge_54
    (S : Finset (Fin 255)) (hS : S.card = 242) :
    54 ≤ signRank (boolSignMatrix (fun (u : PartitionLeft S) (v : PartitionRight S) =>
      isValidSecpX (mergePartitionBits S u v))) := by
  sorry

/-- **[FLAGSHIP A2.1b — Bitcoin `secp256k1` Arbitrary `(242, 13)` Bit-Partition `UPP ≥ 6`]:**
Every unbounded-error `UPPProtocol` computing `isValidSecpX` across ANY `(242, 13)` bit-partition
requires depth `≥ 6` (`= ⌈log₂ 54⌉`, Paturi–Simon `upp_ge_log_signRank`). -/
theorem secp256k1_isValidX_arbitrary_partition_upp_ge_6
    (S : Finset (Fin 255)) (hS : S.card = 242)
    (P : UPPProtocol (PartitionLeft S) (PartitionRight S))
    (hP : P.Computes (fun u v => isValidSecpX (mergePartitionBits S u v))) :
    6 ≤ P.depth := by
  sorry

/-- **[FLAGSHIP A2.1c — `NIST P-521` Arbitrary `(491, 29)` Bit-Partition `signRank ≥ 11760` (`> 2^{13.52}`)]:**
For EVERY subset `S ⊆ Fin 520` of size `|S| = 491`, the `2^{491} × 2^{29}` sign matrix of
`isValidP521X` has `signRank ≥ 11760`. -/
theorem p521_isValidX_arbitrary_partition_signRank_ge_11760
    (S : Finset (Fin 520)) (hS : S.card = 491) :
    11760 ≤ signRank (boolSignMatrix (fun (u : PartitionLeft S) (v : PartitionRight S) =>
      isValidP521X (mergePartitionBits S u v))) := by
  sorry

/-- **[FLAGSHIP A2.1d — `NIST P-521` Arbitrary `(491, 29)` Bit-Partition `UPP ≥ 14`]:**
Every unbounded-error `UPPProtocol` computing `isValidP521X` across ANY `(491, 29)` bit-partition
requires depth `≥ 14` (`= ⌈log₂ 11760⌉`). -/
theorem p521_isValidX_arbitrary_partition_upp_ge_14
    (S : Finset (Fin 520)) (hS : S.card = 491)
    (P : UPPProtocol (PartitionLeft S) (PartitionRight S))
    (hP : P.Computes (fun u v => isValidP521X (mergePartitionBits S u v))) :
    14 ≤ P.depth := by
  sorry

/-- Factorized `L¹` bound for the low-`d`-bit Walsh character `x ↦ (-1)^{⟨c, x_{0..d-1}⟩}` on
`[0, Q * 2^d)` evaluated at `ξ / p` (`2^m < p < 2^{m+1}`, `Q * 2^d ≤ 2^{m+1}`).
Uses `trigPoly_modulus_L1_le_grid_L1` (`A = 2^{m+1}, B = 2^m, M = 2^{m+2}`),
2D grid split `t = t₀ + r * L` (`L = 2^{m+2-d}`), `subset_riesz_shifted_dyadic_L1_le`,
and `discrete_dirichlet_even_grid_L1_le`! -/
theorem low_d_block_factorized_L1_le
    {m d p Q : ℕ} (hdm : d ≤ m)
    (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1)) (hQ_le : Q * 2 ^ d ≤ 2 ^ (m + 1))
    (c : Fin d → Bool) :
    let g_nat : ℕ → ℝ := fun x =>
      z2SignR (∑ i : Fin d, boolToZ2 (c i) * boolToZ2 (decide ((x / 2 ^ i.val) % 2 = 1)))
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ‖∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ ≤
      (3 + 4 * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
        ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d *
          ((2 / Real.pi) * Real.log ((2 ^ (m + 2 - d) : ℕ) : ℝ) + 2)) := by
  sorry

/-- **Universal Cofactor-1 Multi-Output `k ↦ x_{0..d-1}(kG)` Uniform Walsh-Bias & the unrestricted non-quadratic bias-sharing theorem Bridge:**
for EVERY nonzero `c : Fin d → ZMod 2` and EVERY affine function `w_aff ∈ affSubspace m`,
bounds `|∑_k chi((linComb c F + w_aff) k)| ≤ 1 + (Q*2^d - p) + 3 √p L1n * (gL1 + (Q*2^d - p))`,
simultaneously yielding BOTH `hFindep` AND `HasBiasBound` for `sharing_mcCircuit_ge_d_add_m`! -/
theorem cofactor_one_low_d_block_walsh_le
    {p n m d Q : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (hdm : d ≤ m)
    (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1)) (h2mn : 2 ^ m < n)
    (hpQ : p ≤ Q * 2 ^ d) (hQ_le : Q * 2 ^ d ≤ 2 ^ (m + 1))
    {L1n gL1 : ℝ} (hL1n_nn : 0 ≤ L1n)
    (hL1n : ∀ u : Fin m → Bool, (n : ℝ)⁻¹ * ∑ α : Fin n, ‖walshRieszSum u ((α.val : ℝ) / (n : ℝ))‖ ≤ L1n)
    (hgL1 : (3 + 4 * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
      ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d *
        ((2 / Real.pi) * Real.log ((2 ^ (m + 2 - d) : ℕ) : ℝ) + 2)) ≤ gL1)
    (c : Fin d → ZMod 2) (hc : c ≠ 0)
    (w_aff : (Fin m → Bool) → ZMod 2) (hw_aff : w_aff ∈ affSubspace m) :
    let F : (Fin m → Bool) → Fin d → Bool := fun k i =>
      decide (((affPointX (bitDecode k • G)).val / 2 ^ i.val) % 2 = 1)
    |∑ k : Fin m → Bool,
        (chi ((linComb c (fun i x => boolToZ2 (F x i)) + w_aff) k) : ℝ)| ≤
      1 + ((Q * 2 ^ d - p : ℕ) : ℝ) +
        3 * Real.sqrt (p : ℝ) * L1n * (gL1 + ((Q * 2 ^ d - p : ℕ) : ℝ)) := by
  sorry

/-- **[FLAGSHIP A2.2a — Bitcoin `secp256k1` Truncated Multi-Output `k ↦ x_{0..21}(kG)` `MC ≥ 25`]:**
Wired directly into `sharing_mcCircuit_ge_d_add_m` (`d = 22, m_bias = 3`). -/
theorem secp256k1_smul_low22_mc_ge_25 (C : MCCircuit 255 22)
    (hC : C.computes secp256k1SmulLow22) :
    25 ≤ C.mcSize := by
  sorry

/-- **[FLAGSHIP A2.2b — Bitcoin `secp256k1` Truncated Multi-Output `k ↦ x_{0..21}(kG)` Full-`B₂` `C_{B₂}^{nl} ≥ 25`]:** -/
theorem secp256k1_smul_low22_b2_nl_ge_25 (C : B2Circuit 255 22)
    (hC : C.computes secp256k1SmulLow22) :
    25 ≤ C.nonlinearGateCount := by
  sorry

/-- **[FLAGSHIP A2.2c — `NIST P-521` Truncated Multi-Output `k ↦ x_{0..80}(kG)` `MC ≥ 84`]:**
Wired directly into `sharing_mcCircuit_ge_d_add_m` (`d = 81, m_bias = 3`). -/
theorem p521_smul_low81_mc_ge_84 (C : MCCircuit 520 81)
    (hC : C.computes p521SmulLow81) :
    84 ≤ C.mcSize := by
  sorry

/-- **[FLAGSHIP A2.2d — `NIST P-521` Truncated Multi-Output `k ↦ x_{0..80}(kG)` Full-`B₂` `C_{B₂}^{nl} ≥ 84`]:** -/
theorem p521_smul_low81_b2_nl_ge_84 (C : B2Circuit 520 81)
    (hC : C.computes p521SmulLow81) :
    84 ≤ C.nonlinearGateCount := by
  sorry

/-- **[UNIFIED TRACK 33 MASTER CAPSTONE — Zero-Hypothesis Unconditional Arbitrary-Depth Bitcoin
`secp256k1` & `NIST P-521` Lower Bounds (Blueprint A Tier A-I + A-II)]:**
Bundles all 22 concrete zero-hypothesis unconditional lower-bound theorems (20 top-level conjuncts)
proved purely from the 1-term rational Lyapunov Riesz–Weil engine (transfer upper bound `λ = 53/40`)
with zero unproved primality, order, cofactor, Weil, or `G4` hypotheses:
1. Curve membership `isValidX` (255/520-bit domain): `MC ≥ 21` / `MAJ ∘ XOR > 2^{20.92}` (`secp256k1`),
   `MC ≥ 46` / `MAJ ∘ XOR > 2^{45.83}` (`NIST P-521`);
2. Taproot symmetric ECDLP (`1_{n/4 < k < 3n/4}` from `x(kG) < 2^255 / 2^520`): `MC ≥ 19` (`secp256k1`),
   `MC ≥ 44` (`NIST P-521`);
3. BIP-340 / even-`y` `lift_x(x) ↦ lsb(k)` (`x < 2^255 / 2^520`, zero `G4`): `MC ≥ 18` (`secp256k1`),
   `MC ≥ 43` (`NIST P-521`);
4. Scalar multiplication single output bits `k ↦ x_j(kG)` (`k ∈ [1, 2^255 / 2^520)`):
   LSB `MC ≥ 20`, MSB `MC ≥ 20`, EVERY bit `MC ≥ 12` (`secp256k1`);
   LSB `MC ≥ 45`, MSB `MC ≥ 45`, EVERY bit `MC ≥ 36` (`NIST P-521`);
5. Arbitrary `(242, 13)` / `(491, 29)` bit-partition `signRank(isValidX)` & `UPP`:
   `signRank ≥ 54`, `UPP ≥ 6` (`secp256k1`); `signRank ≥ 11760`, `UPP ≥ 14` (`NIST P-521`);
6. Truncated multi-output `k ↦ x_{0..d-1}(kG)` (`MCCircuit` & `B2Circuit`):
   `MC, C_{B₂}^{nl} ≥ 25` at `d = 22` (`secp256k1`); `MC, C_{B₂}^{nl} ≥ 84` at `d = 81` (`NIST P-521`). -/
theorem track33_unconditional_bitcoin_p521_master_capstone :
    -- 1. Curve membership `isValidX` (`MC` & `MAJ ∘ XOR`)
    (∀ C : MCCircuit 255 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = isValidSecpX x) → 21 ≤ C.mcSize) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s secpValidSign → 1984197 < s ∧ 2 ^ 2092 < s ^ 100) ∧
    (∀ C : MCCircuit 520 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = isValidP521X x) → 46 ≤ C.mcSize) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s p521ValidSign → 2 ^ 45 < s ∧ 2 ^ 4583 < s ^ 100) ∧
    -- 2. Taproot symmetric ECDLP (`1_{n/4 < k < 3n/4}` from `x(kG)`)
    (∀ C : MCCircuit 255 1,
      (∀ k : ZMod secp256k1_n, k ≠ 0 →
        ∀ hlt : (affPointX (k.val • secp256k1_G)).val < 2 ^ 255,
          C.eval (decodeFinBits (affPointX (k.val • secp256k1_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
            taprootMidScalarBit secp256k1_n k) → 19 ≤ C.mcSize) ∧
    (∀ C : MCCircuit 520 1,
      (∀ k : ZMod p521_n, k ≠ 0 →
        ∀ hlt : (affPointX (k.val • p521_G)).val < 2 ^ 520,
          C.eval (decodeFinBits (affPointX (k.val • p521_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
            taprootMidScalarBit p521_n k) → 44 ≤ C.mcSize) ∧
    -- 3. BIP-340 / even-`y` `lift_x(x) ↦ lsb(k)` (`y` even, zero `G4`!)
    (∀ C : MCCircuit 255 1,
      (∀ k : ZMod secp256k1_n, k ≠ 0 → (affPointY (k.val • secp256k1_G)).val % 2 = 0 →
        ∀ hlt : (affPointX (k.val • secp256k1_G)).val < 2 ^ 255,
          C.eval (decodeFinBits (affPointX (k.val • secp256k1_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
            decide (k.val % 2 = 1)) → 18 ≤ C.mcSize) ∧
    (∀ C : MCCircuit 520 1,
      (∀ k : ZMod p521_n, k ≠ 0 → (affPointY (k.val • p521_G)).val % 2 = 0 →
        ∀ hlt : (affPointX (k.val • p521_G)).val < 2 ^ 520,
          C.eval (decodeFinBits (affPointX (k.val • p521_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
            decide (k.val % 2 = 1)) → 43 ≤ C.mcSize) ∧
    -- 4. Scalar multiplication single output bits `k ↦ x_j(kG)` (LSB, MSB, & EVERY bit `j`)
    (∀ C : MCCircuit 255 1,
      (∀ k, k ≠ (fun _ => false) →
        C.eval k ⟨0, Nat.zero_lt_one⟩ = decide ((affPointX (bitDecode k • secp256k1_G)).val % 2 = 1)) →
      20 ≤ C.mcSize) ∧
    (∀ C : MCCircuit 255 1,
      (∀ k, k ≠ (fun _ => false) →
        C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • secp256k1_G)).val / 2 ^ 255) % 2 = 1)) →
      20 ≤ C.mcSize) ∧
    (∀ j < 256, ∀ C : MCCircuit 255 1,
      (∀ k, k ≠ (fun _ => false) →
        C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • secp256k1_G)).val / 2 ^ j) % 2 = 1)) →
      12 ≤ C.mcSize) ∧
    (∀ C : MCCircuit 520 1,
      (∀ k, k ≠ (fun _ => false) →
        C.eval k ⟨0, Nat.zero_lt_one⟩ = decide ((affPointX (bitDecode k • p521_G)).val % 2 = 1)) →
      45 ≤ C.mcSize) ∧
    (∀ C : MCCircuit 520 1,
      (∀ k, k ≠ (fun _ => false) →
        C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ 520) % 2 = 1)) →
      45 ≤ C.mcSize) ∧
    (∀ j < 521, ∀ C : MCCircuit 520 1,
      (∀ k, k ≠ (fun _ => false) →
        C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ j) % 2 = 1)) →
      36 ≤ C.mcSize) ∧
    -- 5. Arbitrary bit-partition `signRank` & `UPP`
    (∀ S : Finset (Fin 255), S.card = 242 →
      54 ≤ signRank (boolSignMatrix (fun u v => isValidSecpX (mergePartitionBits S u v))) ∧
      ∀ P : UPPProtocol (PartitionLeft S) (PartitionRight S),
        P.Computes (fun u v => isValidSecpX (mergePartitionBits S u v)) → 6 ≤ P.depth) ∧
    (∀ S : Finset (Fin 520), S.card = 491 →
      11760 ≤ signRank (boolSignMatrix (fun u v => isValidP521X (mergePartitionBits S u v))) ∧
      ∀ P : UPPProtocol (PartitionLeft S) (PartitionRight S),
        P.Computes (fun u v => isValidP521X (mergePartitionBits S u v)) → 14 ≤ P.depth) ∧
    -- 6. Truncated multi-output `k ↦ x_{0..d-1}(kG)` (`MCCircuit` & `B2Circuit`)
    (∀ C : MCCircuit 255 22, C.computes secp256k1SmulLow22 → 25 ≤ C.mcSize) ∧
    (∀ C : B2Circuit 255 22, C.computes secp256k1SmulLow22 → 25 ≤ C.nonlinearGateCount) ∧
    (∀ C : MCCircuit 520 81, C.computes p521SmulLow81 → 84 ≤ C.mcSize) ∧
    (∀ C : B2Circuit 520 81, C.computes p521SmulLow81 → 84 ≤ C.nonlinearGateCount) := by
  sorry

end RieszWeilMC
