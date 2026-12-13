module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

/-!
# Challenge Interface for `elliptic-weil-unconditional`

Standalone pure-Mathlib4 statement interface matching `EllipticWeil.Model` verbatim.
All shared definitions, instances, and curve-setup lemmas are proved with zero `sorry`s;
only the 8 headline theorems at the end of this file are stubbed with `sorry`.
Build `Solution` for the complete proofs and `Audit` to verify declaration and axiom parity.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

namespace EllipticWeil

open scoped BigOperators

/-! ## 1. Short Weierstrass curves, coordinates, and extension-degree character sums -/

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

/-- Frobenius trace `Tr_{K / 𝔽_p} : K → ZMod p` for any finite extension `K / ZMod p`
of cardinality `p^m`. -/
noncomputable def fieldFrobTrace {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod p) K] (m : ℕ) (x : K) : ZMod p :=
  open Classical in
  if h : ∃ c : ZMod p, algebraMap (ZMod p) K c = ∑ i ∈ Finset.range m, x ^ (p ^ i)
  then Classical.choose h else 0

/-- The twisted elliptic Artin–Schreier character sum over any finite extension `K / ZMod p`
of cardinality `p^m`:
`S_m(ξ, η) = ∑_{(x, y) ∈ E_aff(K)} ψ_p(Tr_{K/𝔽_p}(ξ x + η y))`. -/
noncomputable def twistedEllipticCharSum {p : ℕ} [Fact p.Prime]
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K]
    (m : ℕ) (a b ξ η : ZMod p) : ℂ :=
  let aK := algebraMap (ZMod p) K a
  let bK := algebraMap (ZMod p) K b
  let xiK := algebraMap (ZMod p) K ξ
  let etaK := algebraMap (ZMod p) K η
  ∑ xy ∈ Finset.univ.filter (fun xy : K × K => xy.2 ^ 2 = xy.1 ^ 3 + aK * xy.1 + bK),
    (ZMod.stdAddChar (fieldFrobTrace (p := p) m (xiK * xy.1 + etaK * xy.2)) : ℂ)

/-- Canonical extension-degree character sum `S_m(ξ, η)` over `GaloisField p m`
(using `ZMod p` directly at `m = 1`). -/
noncomputable def twistedEllipticSumSeq {p : ℕ} [Fact p.Prime] (a b ξ η : ZMod p) (m : ℕ) : ℂ :=
  open Classical in
  if m = 1 then
    twistedEllipticCharSum (ZMod p) 1 a b ξ η
  else if 1 ≤ m then
    let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
    twistedEllipticCharSum (GaloisField p m) m a b ξ η
  else 0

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

/-! ## 5. Headline Statements (Unconditional Sharp Weil Bounds) -/

/-- Unconditional sharp Weil bound (`η ≠ 0`, all `m ≥ 1` and `m = 1`): for every prime `p ≥ 5`,
every smooth short Weierstrass elliptic curve `y² = x³ + a x + b` over `𝔽_p`, and every
`(ξ, η) ∈ 𝔽_p²` with `η ≠ 0`, `‖S_m(ξ, η)‖ ≤ 4 p^{m/2}` for all `m ≥ 1` and
`‖∑_{(x,y) ∈ E_aff(𝔽_p)} ψ_p(ξ x + η y)‖ ≤ 4 √p`. -/
theorem elliptic_expSum_sharp_weil_eta_ne_zero
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b ξ η : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (hη : η ≠ 0) :
    (∀ m ≥ 1, ‖twistedEllipticSumSeq a b ξ η m‖ ≤ 4 * (Real.sqrt (p : ℝ)) ^ m) ∧
    ‖∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
        (ZMod.stdAddChar (ξ * xy.1 + η * xy.2) : ℂ)‖ ≤ 4 * Real.sqrt (p : ℝ) := by
  sorry

/-- Unconditional sharp Weil bound (`η = 0, ξ ≠ 0`, all `m ≥ 1` and `m = 1`): for every prime
`p ≥ 5`, every smooth short Weierstrass elliptic curve `y² = x³ + a x + b` over `𝔽_p`, and every
`ξ ∈ 𝔽_p \ {0}`, `‖S_m(ξ, 0)‖ ≤ 3 p^{m/2}` for all `m ≥ 1` and
`‖∑_{(x,y) ∈ E_aff(𝔽_p)} ψ_p(ξ x)‖ ≤ 3 √p`. -/
theorem elliptic_expSum_sharp_weil_eta_eq_zero
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b ξ : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (hξ : ξ ≠ 0) :
    (∀ m ≥ 1, ‖twistedEllipticSumSeq a b ξ 0 m‖ ≤ 3 * (Real.sqrt (p : ℝ)) ^ m) ∧
    ‖∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
        (ZMod.stdAddChar (ξ * xy.1) : ℂ)‖ ≤ 3 * Real.sqrt (p : ℝ) := by
  sorry

/-- Unconditional sharp Weil bound for cofactor-1 prime-order smooth curves satisfying the explicit
Hasse upper-margin inequalities `p + 1 ≤ 2 n` and `4 p < (2 n - (p + 1))²`. -/
theorem cofactor_one_expSum_sharp_weil
    {p n : ℕ} [Fact p.Prime] [Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (ξ η : ZMod p) (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • G) + η * affPointY (k.val • G)).val : ℂ) / (p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (p : ℝ) else 3 * Real.sqrt (p : ℝ) := by
  sorry

/-- Specialization of `cofactor_one_expSum_sharp_weil` to general NIST-type `a = -3` curves
(`y² = x³ - 3 x + b`). -/
theorem nist_type_a_neg3_expSum_sharp_weil
    {p n : ℕ} [Fact p.Prime] [Fact n.Prime] (hp5 : 5 ≤ p)
    (b : ZMod p) (hΔ : (shortWeierstrass (-3 : ZMod p) b).Δ ≠ 0)
    (G : (shortWeierstrass (-3 : ZMod p) b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (ξ η : ZMod p) (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • G) + η * affPointY (k.val • G)).val : ℂ) / (p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (p : ℝ) else 3 * Real.sqrt (p : ℝ) := by
  sorry

/-- Unconditional sharp Weil bound (`≤ 4 √p`) on Bitcoin's literal `secp256k1` (`η ≠ 0`,
summed over `k ∈ Icc 1 (secp256k1_n - 1)`). -/
theorem secp256k1_expSum_sharp_weil_eta_ne_zero
    {ξ η : ZMod secp256k1_p} (hη : η ≠ 0) :
    ‖∑ k ∈ Finset.Icc 1 (secp256k1_n - 1),
        (ZMod.stdAddChar (ξ * affPointX (k • secp256k1_G) + η * affPointY (k • secp256k1_G)) : ℂ)‖ ≤
      4 * Real.sqrt (secp256k1_p : ℝ) := by
  sorry

/-- Unconditional sharp Weil bound (`≤ 3 √p`) on Bitcoin's literal `secp256k1` (`η = 0, ξ ≠ 0`,
summed over `k ∈ Icc 1 (secp256k1_n - 1)`). -/
theorem secp256k1_expSum_sharp_weil_eta_eq_zero
    {ξ : ZMod secp256k1_p} (hξ : ξ ≠ 0) :
    ‖∑ k ∈ Finset.Icc 1 (secp256k1_n - 1),
        (ZMod.stdAddChar (ξ * affPointX (k • secp256k1_G)) : ℂ)‖ ≤
      3 * Real.sqrt (secp256k1_p : ℝ) := by
  sorry

/-- Unified unconditional sharp Weil bound on Bitcoin's literal `secp256k1` in explicit
`Complex.exp (2 π i (ξ x(k G) + η y(k G)) / p)` form over `k ∈ (ℤ / n ℤ) \ {0}`. -/
theorem secp256k1_expSum_sharp_weil
    {ξ η : ZMod secp256k1_p} (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod secp256k1_n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • secp256k1_G) + η * affPointY (k.val • secp256k1_G)).val : ℂ) /
          (secp256k1_p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (secp256k1_p : ℝ) else 3 * Real.sqrt (secp256k1_p : ℝ) := by
  sorry

/-- Unified unconditional sharp Weil bound on literal `NIST P-521` (`p = 2^521 - 1`, `a = -3`,
group order `p521_n` unconditionally ECPP-prime in Lean's kernel) in explicit
`Complex.exp (2 π i (ξ x(k G) + η y(k G)) / p)` form over `k ∈ (ℤ / p521_n ℤ) \ {0}`. -/
theorem p521_expSum_sharp_weil
    {ξ η : ZMod p521_p} (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod p521_n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • p521_G) + η * affPointY (k.val • p521_G)).val : ℂ) /
          (p521_p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (p521_p : ℝ) else 3 * Real.sqrt (p521_p : ℝ) := by
  sorry

end EllipticWeil
