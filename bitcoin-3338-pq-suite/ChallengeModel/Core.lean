module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.Jordan
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

/-!
# Models for the standalone Challenge

These are the model declarations and supporting facts used by the Challenge
statements, extracted from the corresponding proof modules.
-/

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

open scoped BigOperators Matrix ComplexConjugate Polynomial

/-! ## Primality certificates -/

namespace RhoFloor.Primality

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
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he; omega
      rw [ih (e / 2) hlt]
      calc ((a ^ (e / 2) % m) * (a ^ (e / 2) % m)) % m
          = (a ^ (e / 2) * a ^ (e / 2)) % m := by simp [Nat.mul_mod]
        _ = a ^ (e / 2 + e / 2) % m := by rw [pow_add]
        _ = a ^ e % m := by congr 2; omega
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he; omega
      rw [ih (e / 2) hlt]
      calc (((a ^ (e / 2) % m) * (a ^ (e / 2) % m)) % m * (a % m)) % m
          = (a ^ (e / 2) * a ^ (e / 2) * a) % m := by simp [Nat.mul_mod]
        _ = a ^ (e / 2 + e / 2 + 1) % m := by rw [← pow_add, ← pow_succ]
        _ = a ^ e % m := by congr 2; omega

theorem powModFuel_cast_zmod {fuel a e m r : ℕ} (he : e < 2 ^ fuel) (hrm : r ∣ m) :
    ((powModFuel fuel a e m : ℕ) : ZMod r) = ((a : ZMod r) ^ e) := by
  rw [powModFuel_eq fuel a e m he]
  have hmod : a ^ e % m % r = a ^ e % r := Nat.mod_mod_of_dvd (a ^ e) hrm
  rw [← ZMod.natCast_mod (a ^ e % m) r, hmod, ZMod.natCast_mod, Nat.cast_pow]

/-- Product of prime powers in a certificate list. -/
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

end RhoFloor.Primality

/-! ## secp256k1 parameters and instances -/

namespace RhoFloor.Secp256k1

open RhoFloor.Primality

/-- The 256-bit field prime `p = 2^256 - 2^32 - 977`. -/
def p : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

/-- The 256-bit prime order `n` of the `secp256k1` base point `G`. -/
def n : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- Primitive cube root of unity `β ∈ 𝔽_p` for the Gallant–Lambert–Vanstone (GLV) endomorphism. -/
def beta : ℕ := 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE

/-- Eigenvalue `λ ∈ 𝔽_n` of the GLV endomorphism `(x, y) ↦ (βx, y)` on `⟨G⟩`. -/
def lam : ℕ := 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

private theorem prime_16699 : Nat.Prime 16699 := by
  apply pocklington_prime 16 16699 3 [(2, 1), (3, 1), (11, 2)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> decide

private theorem prime_41201 : Nat.Prime 41201 := by
  apply pocklington_prime 16 41201 3 [(2, 4), (5, 2)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem prime_85831 : Nat.Prime 85831 := by
  apply pocklington_single 18 85831 2 2861 1 (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_96557 : Nat.Prime 96557 := by
  apply pocklington_prime 18 96557 2 [(2, 2), (101, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem prime_120233 : Nat.Prime 120233 := by
  apply pocklington_prime 18 120233 3 [(2, 3), (7, 1), (19, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> decide

private theorem prime_r1 : Nat.Prime 107361793816595537 := by
  apply pocklington_prime 60 107361793816595537 3 [(2, 4), (16699, 1), (85831, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · exact prime_16699
    · exact prime_85831
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> decide

private theorem prime_r2 : Nat.Prime 174723607534414371449 := by
  apply pocklington_prime 72 174723607534414371449 3
    [(2, 3), (17, 1), (59, 1), (4051, 1), (120233, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_120233
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prime_q2 : Nat.Prime 255515944373312847190720520512484175977 := by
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
    · exact prime_41201
    · exact prime_96557
  · decide
  · intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prime_q1 :
    Nat.Prime 205115282021455665897114700593932402728804164701536103180137503955397371 := by
  apply pocklington_single 240
    205115282021455665897114700593932402728804164701536103180137503955397371 2
    255515944373312847190720520512484175977 1
    (by decide) (by decide) prime_q2 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem p_prime : Nat.Prime p := by
  apply pocklington_single 256 p 2
    205115282021455665897114700593932402728804164701536103180137503955397371 1
    (by decide) (by decide) prime_q1 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem n_prime : Nat.Prime n := by
  apply pocklington_prime 256 n 7
    [(2, 6), (3, 1), (149, 1), (631, 1),
     (107361793816595537, 1), (174723607534414371449, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_r1
    · exact prime_r2
  · decide
  · intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

instance instFactPPrime : Fact p.Prime := ⟨p_prime⟩

instance instFactNPrime : Fact n.Prime := ⟨n_prime⟩

end RhoFloor.Secp256k1

/-! ## Curve certificates, BBBV, and Fourier period finding -/

namespace RhoFloor.BitcoinPQShrincsVsP521Floor

/-- Exact NIST `P-521` (`secp521r1`) Mersenne prime field modulus `p = 2^521 - 1`. -/
def p521_p : ℕ := 2 ^ 521 - 1

/-- Exact NIST `P-521` short Weierstrass coefficient `a = -3 mod p = 2^521 - 4`. -/
def p521_a : ℕ := p521_p - 3

/-- Exact NIST `P-521` short Weierstrass coefficient `b` (FIPS 186-4 / SEC 2). -/
def p521_b : ℕ :=
  0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00

/-- Exact NIST `P-521` base-point subgroup order `n` (FIPS 186-4 / SEC 2). -/
def p521_n : ℕ :=
  0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409

/-- Exact NIST `P-521` base point `G` `x`-coordinate (FIPS 186-4 / SEC 2). -/
def p521_Gx : ℕ :=
  0x00C6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66

/-- Exact NIST `P-521` base point `G` `y`-coordinate (FIPS 186-4 / SEC 2). -/
def p521_Gy : ℕ :=
  0x011839296A789A3BC0045C8A5FB42C7D1BD998F54449579B446817AFBD17273E662C97EE72995EF42640C550B9013FAD0761353C7086A272C24088BE94769FD16650

theorem p521_p_prime : Nat.Prime p521_p := by
  change Nat.Prime (mersenne 521)
  exact lucas_lehmer_sufficiency 521 (by norm_num) (by norm_num)

instance instFactP521PPrime : Fact p521_p.Prime := ⟨p521_p_prime⟩

private theorem zmod521_eq_of_mod_eq {a b : ℕ} (h : a % p521_p = b % p521_p) :
    (a : ZMod p521_p) = (b : ZMod p521_p) := by
  rw [← ZMod.natCast_mod a p521_p, ← ZMod.natCast_mod b p521_p, h]

private theorem zmod521_ne_zero_of_mod_ne_zero {a : ℕ} (h : a % p521_p ≠ 0) :
    (a : ZMod p521_p) ≠ 0 := by
  intro h0
  exact h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a p521_p).mp h0))

/-- The exact NIST `P-521` Weierstrass curve `y² = x³ - 3 x + b₅₂₁` over `𝔽_{2^521 - 1}`. -/
def p521_curve : WeierstrassCurve (ZMod p521_p) := ⟨0, 0, 0, (-3 : ZMod p521_p), (p521_b : ZMod p521_p)⟩

/-- The affine chart of `NIST P-521`. -/
abbrev p521_affCurve : WeierstrassCurve.Affine (ZMod p521_p) := p521_curve.toAffine

private theorem p521_affCurve_a₁ : p521_affCurve.a₁ = 0 := rfl

private theorem p521_affCurve_a₂ : p521_affCurve.a₂ = 0 := rfl

private theorem p521_affCurve_a₃ : p521_affCurve.a₃ = 0 := rfl

private theorem p521_affCurve_a₄ : p521_affCurve.a₄ = (-3 : ZMod p521_p) := rfl

private theorem p521_affCurve_a₆ : p521_affCurve.a₆ = (p521_b : ZMod p521_p) := rfl

theorem p521_curve_Δ_ne_zero : p521_curve.Δ ≠ 0 := by
  have hΔ : p521_curve.Δ = -((16 * (4 * p521_a ^ 3 + 27 * p521_b ^ 2) : ℕ) : ZMod p521_p) := by
    have ha : (p521_a : ZMod p521_p) = (-3 : ZMod p521_p) := by
      have h1 : (p521_a + 3) % p521_p = 0 := by decide
      have h2 : ((p521_a + 3 : ℕ) : ZMod p521_p) = 0 :=
        (ZMod.natCast_eq_zero_iff (p521_a + 3) p521_p).mpr (Nat.dvd_of_mod_eq_zero h1)
      rw [Nat.cast_add, Nat.cast_ofNat] at h2
      linear_combination h2
    simp only [p521_curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, ha]
    ring
  rw [hΔ]
  exact neg_ne_zero.mpr (zmod521_ne_zero_of_mod_ne_zero (by decide))

theorem p521_G_equation : p521_affCurve.Equation (p521_Gx : ZMod p521_p) (p521_Gy : ZMod p521_p) := by
  rw [WeierstrassCurve.Affine.equation_iff, p521_affCurve_a₁, p521_affCurve_a₂, p521_affCurve_a₃,
    p521_affCurve_a₄, p521_affCurve_a₆]
  have hmod : (p521_Gy ^ 2 + 3 * p521_Gx) % p521_p = (p521_Gx ^ 3 + p521_b) % p521_p := by decide
  have hcast : ((p521_Gy ^ 2 + 3 * p521_Gx : ℕ) : ZMod p521_p) =
      ((p521_Gx ^ 3 + p521_b : ℕ) : ZMod p521_p) := zmod521_eq_of_mod_eq hmod
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at hcast
  linear_combination hcast

theorem p521_G_nonsingular :
    p521_affCurve.Nonsingular (p521_Gx : ZMod p521_p) (p521_Gy : ZMod p521_p) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero p521_curve_Δ_ne_zero).mp
    p521_G_equation

/-- The exact `NIST P-521` base point `G_P521` as a Mathlib nonsingular affine point. -/
def p521_G : p521_affCurve.Point :=
  .some (p521_Gx : ZMod p521_p) (p521_Gy : ZMod p521_p) p521_G_nonsingular

/-- Exact quadratic-twist group order `n_twist = 2p + 2 - n` for `secp256k1`. -/
def secp256k1_n_twist : ℕ := 2 * Secp256k1.p + 2 - Secp256k1.n

/-- Exact 220-bit prime cofactor `q_twist` of `secp256k1`'s quadratic twist. -/
def secp256k1_q_twist : ℕ :=
  1013176677300131846900870239606035638738100997248092069256697437031

/-- Exact quadratic-twist group order `n_twist = 2p + 2 - n` for `NIST P-521`. -/
def p521_n_twist : ℕ := 2 * p521_p + 2 - p521_n

/-- Exact 461-bit largest prime cofactor `q_twist` of `NIST P-521`'s quadratic twist. -/
def p521_q_twist : ℕ :=
  4425519345383052063960940216361212373866754693415047924167660586115655637650866586571630996155993224198113180285273286296779187895872675299

/-- A general `T`-query quantum algorithm over query domain `Fin N` with arbitrary workspace
ancilla dimension `Fin A`, normalized initial state `init`, and arbitrary unitary steps `U t`. -/
structure BBBVAlgo (N A T : ℕ) where
  init : Fin N × Fin A → ℂ
  init_norm : ∑ s : Fin N × Fin A, ‖init s‖ ^ 2 = 1
  U : Fin T → Matrix (Fin N × Fin A) (Fin N × Fin A) ℂ
  unitary : ∀ t : Fin T, (U t)ᴴ * U t = 1

/-- Phase oracle `O_y` marking index `y : Fin N` by phase flip `-1` (unitarily equivalent to
the standard XOR oracle `|x, b⟩ ↦ |x, b ⊕ 1_{x=y}⟩` in the Hadamard `|-⟩` ancilla basis). -/
def markedPhase {N A : ℕ} (y : Fin N) (s : Fin N × Fin A) : ℂ :=
  if s.1 = y then -1 else 1

/-- Pointwise application of the marked phase oracle `O_y` to a state vector `v`. -/
def applyMarkedOracle {N A : ℕ} (y : Fin N) (v : Fin N × Fin A → ℂ) : Fin N × Fin A → ℂ :=
  fun s => markedPhase y s * v s

/-- State of `alg` after `t ≤ T` steps under the empty oracle `O_∅ = I`. -/
noncomputable def BBBVAlgo.emptyState {N A T : ℕ} (alg : BBBVAlgo N A T) :
    (t : ℕ) → t ≤ T → (Fin N × Fin A → ℂ)
  | 0, _ => alg.init
  | t + 1, ht => (alg.U ⟨t, by omega⟩).mulVec (alg.emptyState t (by omega))

/-- State of `alg` after `t ≤ T` steps under the marked phase oracle `O_y`. -/
noncomputable def BBBVAlgo.markedState {N A T : ℕ} (alg : BBBVAlgo N A T) (y : Fin N) :
    (t : ℕ) → t ≤ T → (Fin N × Fin A → ℂ)
  | 0, _ => alg.init
  | t + 1, ht => (alg.U ⟨t, by omega⟩).mulVec (applyMarkedOracle y (alg.markedState y t (by omega)))

/-- Squared Euclidean `L²` norm on `Fin N × Fin A → ℂ`. -/
noncomputable def l2Sq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ s : ι, ‖v s‖ ^ 2

/-- Primitive `n`-th root of unity character `e_n(x) = exp(2πi · x.val / n)` on `ZMod n`. -/
noncomputable def zmodChar (n : ℕ) [NeZero n] (x : ZMod n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (n : ℂ))

/-- Exact 2D QFT amplitude of the post-measurement coset state
`|L_{k, r}⟩ = n^{-1/2} ∑_{b : ZMod n} |r - b·k, b⟩` at dual frequency `(c, d) : ZMod n × ZMod n`. -/
noncomputable def shorCosetQft2D (n : ℕ) [NeZero n] (k r c d : ZMod n) : ℂ :=
  ((n : ℝ) * Real.sqrt (n : ℝ) : ℂ)⁻¹ *
    ∑ b : ZMod n, zmodChar n (c * (r - b * k) + d * b)

end RhoFloor.BitcoinPQShrincsVsP521Floor

/-! ## Compressed oracles and lattices -/

namespace RhoFloor.ZhandryCollisionAndLatticePQFloor

/-- Squared `ℓ₂` norm of a finite-dimensional complex state vector. -/
noncomputable def l2Sq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i : ι, ‖v i‖ ^ 2

/-- Orthogonal character matrix for a finite abelian phase oracle of codomain size `N`.
Satisfied by BOTH cyclic `ℤ/Nℤ` (`ω^{u y}`) and bitwise XOR `𝔽₂ⁿ` (`(-1)^{⟨u, y⟩}`, e.g. `SHA-256`). -/
structure PhaseOracleChar (N : ℕ) where
  χ : Fin N → Fin N → ℂ
  norm_eq_one : ∀ u y : Fin N, ‖χ u y‖ = 1
  zero_eq_one : ∀ u y : Fin N, u.val = 0 → χ u y = 1
  sum_eq_zero : ∀ u : Fin N, u.val ≠ 0 → ∑ y : Fin N, χ u y = 0

/-- Exact single-slot decompression matrix `StdDecomp` on `Option (Fin N)`:
swaps `|⊥⟩` (`none`) with the uniform superposition `|+_N⟩ = N^{-1/2} ∑_y |some y⟩`
and acts as the identity on `(|+_N⟩)^⊥ ∩ span(Fin N)`. -/
noncomputable def stdDecompMat (N : ℕ) : Option (Fin N) → Option (Fin N) → ℂ
  | none, none => 0
  | none, some _ => (1 : ℂ) / (Real.sqrt (N : ℝ) : ℂ)
  | some _, none => (1 : ℂ) / (Real.sqrt (N : ℝ) : ℂ)
  | some y', some y => (if y' = y then (1 : ℂ) else 0) - (1 : ℂ) / (N : ℂ)

/-- Apply `StdDecomp` to a single-slot complex vector `v : Option (Fin N) → ℂ`. -/
noncomputable def stdDecompApply {N : ℕ} (v : Option (Fin N) → ℂ) : Option (Fin N) → ℂ :=
  fun a => ∑ b : Option (Fin N), stdDecompMat N a b * v b

/-- Single-slot diagonal phase oracle `PhO'_u` on `Option (Fin N)` (identity on `none`,
phase `C.χ u y` on `some y`). -/
def phOSlot {N : ℕ} (C : PhaseOracleChar N) (u : Fin N) (v : Option (Fin N) → ℂ) :
    Option (Fin N) → ℂ
  | none => v none
  | some y => C.χ u y * v (some y)

/-- Zhandry's exact single-slot compressed-oracle query unitary:
`cOSlot C u := StdDecomp ∘ PhO'_u ∘ StdDecomp`. -/
noncomputable def cOSlot {N : ℕ} (C : PhaseOracleChar N) (u : Fin N)
    (v : Option (Fin N) → ℂ) : Option (Fin N) → ℂ :=
  stdDecompApply (phOSlot C u (stdDecompApply v))

/-- Compressed-oracle database register `D : Fin X → Option (Fin N)`. -/
abbrev DB (X N : ℕ) := Fin X → Option (Fin N)

/-- Joint algorithm + database quantum state space `(x, u, a, D)`. -/
abbrev AlgReg (X N A : ℕ) := Fin X × Fin N × Fin A

abbrev FullState (X N A : ℕ) := AlgReg X N A × DB X N → ℂ

/-- Empty initial database `D_∅(x) = none` for all `x`. -/
def emptyDB (X N : ℕ) : DB X N := fun _ => none

/-- Multiplicity of output `y` in database `D`. -/
def dbMult {X N : ℕ} (D : DB X N) (y : Fin N) : ℕ :=
  (Finset.univ.filter fun x : Fin X => D x = some y).card

/-- Database `D` contains a `k`-collision (`∃ y`, at least `k` inputs map to `some y`). -/
def dbHasKCollision {X N : ℕ} (k : ℕ) (D : DB X N) : Prop :=
  ∃ y : Fin N, k ≤ dbMult D y

instance {X N : ℕ} (k : ℕ) (D : DB X N) : Decidable (dbHasKCollision k D) := by
  unfold dbHasKCollision; infer_instance

/-- Lift a single-slot linear operator `op` to act on slot `x` of a database vector `ψ : DB X N → ℂ`. -/
def applySlotOp {X N : ℕ} (x : Fin X)
    (op : (Option (Fin N) → ℂ) → (Option (Fin N) → ℂ))
    (ψ : DB X N → ℂ) : DB X N → ℂ :=
  fun D => op (fun v => ψ (Function.update D x v)) (D x)

/-- Apply `StdDecomp` sequentially across all database slots listed in `L`. -/
noncomputable def compList {X N : ℕ} : List (Fin X) → (DB X N → ℂ) → (DB X N → ℂ)
  | [], ψ => ψ
  | x :: xs, ψ => applySlotOp x stdDecompApply (compList xs ψ)

/-- Global decompression unitary `Comp_all = ⨂_{x : Fin X} StdDecomp_x` on `DB X N`. -/
noncomputable def compAll {X N : ℕ} (ψ : DB X N → ℂ) : DB X N → ℂ :=
  compList (List.finRange X) ψ

/-- `Comp_all` lifted to full algorithm+database states (acting trivially on `(x, u, a)`). -/
noncomputable def compAllState {X N A : ℕ} (ψ : FullState X N A) : FullState X N A :=
  fun (r, D) => compAll (fun D' => ψ (r, D')) D

/-- Empty-database basis state `|D_∅⟩`. -/
def emptyDBVec (X N : ℕ) : DB X N → ℂ :=
  fun D => if D = emptyDB X N then 1 else 0

/-- Uniform superposition `|unif⟩ = N^{-X/2} ∑_{H : Fin X → Fin N} |some ∘ H⟩` (zero whenever any slot is `none`). -/
noncomputable def unifDBVec (X N : ℕ) : DB X N → ℂ :=
  fun D => if ∀ x : Fin X, (D x).isSome then ((1 : ℂ) / (Real.sqrt (N : ℝ) : ℂ)) ^ X else 0

/-- Full compressed-oracle query unitary `cO` on `(x, u, a, D)`. -/
noncomputable def cO {X N A : ℕ} (C : PhaseOracleChar N) (ψ : FullState X N A) :
    FullState X N A :=
  fun ((x, u, a), D) => applySlotOp x (cOSlot C u) (fun D' => ψ ((x, u, a), D')) D

/-- Full standard purified phase-oracle query unitary `phO'` on `(x, u, a, D)`. -/
def phO' {X N A : ℕ} (C : PhaseOracleChar N) (ψ : FullState X N A) : FullState X N A :=
  fun ((x, u, a), D) => applySlotOp x (phOSlot C u) (fun D' => ψ ((x, u, a), D')) D

/-- Lift an algorithm-only linear unitary `U : (AlgReg → ℂ) → (AlgReg → ℂ)` to act on `FullState`
(leaving the database `D` untouched!). Represented explicitly by a unitary matrix `M` on `AlgReg`. -/
def algMatrixStep {X N A : ℕ} (M : AlgReg X N A → AlgReg X N A → ℂ) (ψ : FullState X N A) :
    FullState X N A :=
  fun (r, D) => ∑ r' : AlgReg X N A, M r r' * ψ (r', D)

/-- A `T`-query quantum algorithm interacting with a random oracle `Fin X → Fin N` via character `C`,
with arbitrary workspace dimension `A`, arbitrary initial state `initAlg`, and arbitrary algorithm
unitaries `stepMat t`. -/
structure CompressedOracleAlgo (X N A T : ℕ) where
  initAlg : AlgReg X N A → ℂ
  initAlg_l2Sq : l2Sq initAlg = 1
  stepMat : Fin T → AlgReg X N A → AlgReg X N A → ℂ
  stepMat_unitary : ∀ (t : Fin T) (v : AlgReg X N A → ℂ),
    l2Sq (fun r => ∑ r', stepMat t r r' * v r') = l2Sq v

/-- State of `alg` at step `t ≤ T` in Zhandry's Compressed Oracle model. -/
noncomputable def CompressedOracleAlgo.compState {X N A T : ℕ} (C : PhaseOracleChar N)
    (alg : CompressedOracleAlgo X N A T) : (t : ℕ) → t ≤ T → FullState X N A
  | 0, _ => fun (r, D) => alg.initAlg r * emptyDBVec X N D
  | t + 1, ht =>
    algMatrixStep (alg.stepMat ⟨t, by omega⟩) (cO C (alg.compState C t (by omega)))

/-- State of `alg` at step `t ≤ T` in the Genuine Purified Random Oracle model. -/
noncomputable def CompressedOracleAlgo.purifiedState {X N A T : ℕ} (C : PhaseOracleChar N)
    (alg : CompressedOracleAlgo X N A T) : (t : ℕ) → t ≤ T → FullState X N A
  | 0, _ => fun (r, D) => alg.initAlg r * unifDBVec X N D
  | t + 1, ht =>
    algMatrixStep (alg.stepMat ⟨t, by omega⟩) (phO' C (alg.purifiedState C t (by omega)))

/-- Orthogonal projector onto databases satisfying predicate `P : DB X N → Prop`. -/
def projDB {X N A : ℕ} (P : DB X N → Prop) [DecidablePred P] (ψ : FullState X N A) :
    FullState X N A :=
  fun (r, D) => if P D then ψ (r, D) else 0

/-- Projector onto `k`-collision databases `Π_{≥ k}`. -/
def projKColl {X N A : ℕ} (k : ℕ) (ψ : FullState X N A) : FullState X N A :=
  projDB (dbHasKCollision k) ψ

/-- Predicate: database `D` exhibits a concrete collision at the specific pair `(x₁, x₂)`
(`x₁ ≠ x₂` and `∃ y, D x₁ = some y ∧ D x₂ = some y`). -/
def dbValidPairCollision {X N : ℕ} (x₁ x₂ : Fin X) (D : DB X N) : Prop :=
  x₁ ≠ x₂ ∧ ∃ y : Fin N, D x₁ = some y ∧ D x₂ = some y

instance {X N : ℕ} (x₁ x₂ : Fin X) (D : DB X N) : Decidable (dbValidPairCollision x₁ x₂ D) := by
  unfold dbValidPairCollision; infer_instance

/-- **TRUE RANDOM-ORACLE COLLISION PROBABILITY:**
For ANY algorithm `alg` and ANY classical output-extraction map `outPair : AlgReg → Fin X × Fin X`,
the exact probability that measuring the genuine purified random-oracle state `alg.purifiedState T`
yields `(r, H)` with `(outPair r).1 ≠ (outPair r).2` and `H (outPair r).1 = H (outPair r).2`! -/
noncomputable def trueCollisionProb {X N A T : ℕ} (C : PhaseOracleChar N)
    (alg : CompressedOracleAlgo X N A T) (outPair : AlgReg X N A → Fin X × Fin X) : ℝ :=
  ∑ p : AlgReg X N A × DB X N,
    if dbValidPairCollision (outPair p.1).1 (outPair p.1).2 p.2
    then ‖alg.purifiedState C T le_rfl p‖ ^ 2 else 0

/-- True random-oracle probability that `alg` outputs `x = outX r` with `H(x) ∈ tgt x`. -/
noncomputable def trueTargetMapProb {X N A T : ℕ} (C : PhaseOracleChar N)
    (alg : CompressedOracleAlgo X N A T) (outX : AlgReg X N A → Fin X)
    (tgt : Fin X → Finset (Fin N)) : ℝ :=
  ∑ p : AlgReg X N A × DB X N,
    if ∃ y ∈ tgt (outX p.1), p.2 (outX p.1) = some y
    then ‖alg.purifiedState C T le_rfl p‖ ^ 2 else 0

/-- Per-input salted target map for `M` targets `(salt_i, y_i)` with domain-separation tag `tag : Fin X → Fin K`. -/
def saltedTargetMap {X N K M : ℕ} (tag : Fin X → Fin K) (salt : Fin M → Fin K)
    (y_target : Fin M → Fin N) (x : Fin X) : Finset (Fin N) :=
  (Finset.univ.filter fun i : Fin M => salt i = tag x).image y_target

/-- Ajtai lattice hash function `f_A(x) := A · (x mod q)` for `A ∈ (ℤ/qℤ)^{n × m}` and `x ∈ ℤ^m`. -/
def ajtaiHash {q n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q)) (x : Fin m → ℤ) :
    Fin n → ZMod q :=
  A *ᵥ (fun j => (x j : ZMod q))

/-- Symmetric `ℓ_∞`-box of radius `B`: `∀ j, |x j| ≤ B`. -/
def InSymBox {m : ℕ} (B : ℕ) (x : Fin m → ℤ) : Prop :=
  ∀ j : Fin m, |x j| ≤ (B : ℤ)

/-- Short Integer Solution (`SIS_{q, n, m, β}`) witness: nonzero integer vector `z ∈ ℤ^m \ {0}`
in the modular kernel `A z ≡ 0 (mod q)` with `‖z‖_∞ ≤ β`. -/
def IsSISSolution {q n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q)) (β : ℕ)
    (z : Fin m → ℤ) : Prop :=
  z ≠ 0 ∧ ajtaiHash A z = 0 ∧ ∀ j : Fin m, |z j| ≤ (β : ℤ)

/-- Exact `N × N` negacyclic Toeplitz matrix representing multiplication by `a ∈ ℤ_q[X]/(X^N + 1)`:
`(negacyclicMat a)_{i, j} = a(i - j)` if `j ≤ i`, and `-a(N + i - j)` if `i < j`. -/
def negacyclicMat {q N : ℕ} (a : Fin N → ZMod q) : Matrix (Fin N) (Fin N) (ZMod q) :=
  fun i j =>
    if h : j.val ≤ i.val then
      a ⟨i.val - j.val, by omega⟩
    else
      -a ⟨N + i.val - j.val, by omega⟩

/-- Multiplication in the negacyclic ideal-lattice ring `R_{N, q} = ℤ_q[X]/(X^N + 1)`. -/
def negacyclicMul {q N : ℕ} (a b : Fin N → ZMod q) : Fin N → ZMod q :=
  negacyclicMat a *ᵥ b

/-- Module-SIS evaluation `A ·_mod z ∈ R_{N, q}^k` for `A ∈ R_{N, q}^{k × ℓ}` and integer vector
`z : Fin ℓ → Fin N → ℤ`. -/
def moduleSisEval {q N k ℓ : ℕ} (A : Fin k → Fin ℓ → (Fin N → ZMod q))
    (z : Fin ℓ → Fin N → ℤ) : Fin k → Fin N → ZMod q :=
  fun r i => ∑ c : Fin ℓ, negacyclicMul (A r c) (fun j => (z c j : ZMod q)) i

/-- Flattened `(k N) × (ℓ N)` integer-lattice Ajtai matrix of a Module-SIS matrix `A ∈ R_{N, q}^{k × ℓ}`. -/
def moduleSisFlattenMat {q N k ℓ : ℕ} (A : Fin k → Fin ℓ → (Fin N → ZMod q)) :
    Matrix (Fin k × Fin N) (Fin ℓ × Fin N) (ZMod q) :=
  fun (r, i) (c, j) => negacyclicMat (A r c) i j

/-- Official NIST FIPS 204 (`ML-DSA` / Dilithium) prime modulus `q = 2^23 - 2^13 + 1 = 8380417`. -/
def mldsa_q : ℕ := 8380417

/-- Official NIST FN-DSA (`Falcon`) prime modulus `q = 3 · 2^12 + 1 = 12289`. -/
def falcon_q : ℕ := 12289

end RhoFloor.ZhandryCollisionAndLatticePQFloor

/-! ## Hybrid signatures, threshold identities, and migration -/

namespace RhoFloor.BitcoinHybridAndThresholdSchnorrFloor

/-- Exact `secp256k1` base-point subgroup prime order `n` (SEC 2 / Bitcoin Core). -/
def secp256k1_n : ℕ :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- Abstract deterministic-signing signature scheme over public keys `PK`, secret keys `SK`,
messages `Msg`, and signatures `Sig`, parameterized by a key-generation seed space `Seed`. -/
structure SigScheme (PK SK Msg Sig : Type) where
  Seed : Type
  keygen : Seed → PK × SK
  sign : SK → Msg → Sig
  verify : PK → Msg → Sig → Bool
  correct : ∀ (s : Seed) (m : Msg),
    verify (keygen s).1 m (sign (keygen s).2 m) = true

/-- Fully adaptive interactive oracle adversary (finite decision tree of queries of type `Q`
receiving answers of type `A` and terminating with output `Out`). Completely total (zero
non-terminating recursion), capturing arbitrary adaptive chosen-message attacks (`EUF-CMA`). -/
inductive OracleAdv (Q A Out : Type) where
  | done (out : Out) : OracleAdv Q A Out
  | query (q : Q) (next : A → OracleAdv Q A Out) : OracleAdv Q A Out

/-- Execute an adaptive oracle adversary against oracle `O`, returning its final output. -/
def OracleAdv.runOut {Q A Out : Type} (O : Q → A) : OracleAdv Q A Out → Out
  | .done out => out
  | .query q next => OracleAdv.runOut O (next (O q))

/-- Execute an adaptive oracle adversary against oracle `O`, returning the exact chronological
list of messages queried to `O`. -/
def OracleAdv.runLog {Q A Out : Type} (O : Q → A) : OracleAdv Q A Out → List Q
  | .done _ => []
  | .query q next => q :: OracleAdv.runLog O (next (O q))

/-- An adaptive EUF-CMA adversary against `S` receives the target public key `pk : PK` and makes
adaptive chosen-message queries to `S.sign sk`, finally outputting a candidate forgery `(m*, σ*)`. -/
abbrev EUFCMAAdv (PK Msg Sig : Type) := PK → OracleAdv Msg Sig (Msg × Sig)

/-- Exact EUF-CMA winning condition for adversary `adv` on keypair `(pk, sk)`:
the output `(m*, σ*)` verifies under `pk`, AND `m*` was NEVER queried to the signing oracle. -/
def IsEUFCMAForgery {PK SK Msg Sig : Type} (S : SigScheme PK SK Msg Sig)
    (pk : PK) (sk : SK) (adv : EUFCMAAdv PK Msg Sig) : Prop :=
  let out := (adv pk).runOut (S.sign sk)
  let log := (adv pk).runLog (S.sign sk)
  S.verify pk out.1 out.2 = true ∧ out.1 ∉ log

/-- Exact number of key-generation seeds on which `adv` succeeds in EUF-CMA against `S`. -/
noncomputable def eufCmaWinCount {PK SK Msg Sig : Type} (S : SigScheme PK SK Msg Sig)
    [Fintype S.Seed] (adv : EUFCMAAdv PK Msg Sig) : ℕ :=
  letI := Classical.decPred (fun s : S.Seed => IsEUFCMAForgery S (S.keygen s).1 (S.keygen s).2 adv)
  (Finset.univ.filter (fun s : S.Seed => IsEUFCMAForgery S (S.keygen s).1 (S.keygen s).2 adv)).card

/-- Exact rational EUF-CMA forging advantage over a finite uniform seed space `S.Seed`. -/
noncomputable def eufCmaAdv {PK SK Msg Sig : Type} (S : SigScheme PK SK Msg Sig)
    [Fintype S.Seed] (adv : EUFCMAAdv PK Msg Sig) : ℚ :=
  (eufCmaWinCount S adv : ℚ) / (Fintype.card S.Seed : ℚ)

/-- **Dual-Signature Hybrid AND-Combiner (`hybridAndScheme S₁ S₂`):**
Requires BOTH `S₁.verify pk₁ m σ₁` AND `S₂.verify pk₂ m σ₂` to accept (`&&`). -/
def hybridAndScheme {PK₁ SK₁ Sig₁ PK₂ SK₂ Sig₂ Msg : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (S₂ : SigScheme PK₂ SK₂ Msg Sig₂) :
    SigScheme (PK₁ × PK₂) (SK₁ × SK₂) Msg (Sig₁ × Sig₂) where
  Seed := S₁.Seed × S₂.Seed
  keygen s := (((S₁.keygen s.1).1, (S₂.keygen s.2).1), ((S₁.keygen s.1).2, (S₂.keygen s.2).2))
  sign sk m := (S₁.sign sk.1 m, S₂.sign sk.2 m)
  verify pk m sig := S₁.verify pk.1 m sig.1 && S₂.verify pk.2 m sig.2
  correct s m := by
    simp [S₁.correct s.1 m, S₂.correct s.2 m]

instance instFintypeHybridAndSeed {PK₁ SK₁ Sig₁ PK₂ SK₂ Sig₂ Msg : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (S₂ : SigScheme PK₂ SK₂ Msg Sig₂)
    [Fintype S₁.Seed] [Fintype S₂.Seed] : Fintype (hybridAndScheme S₁ S₂).Seed :=
  inferInstanceAs (Fintype (S₁.Seed × S₂.Seed))

/-- Black-box adaptive oracle wrapper reducing a `hybridAndScheme S₁ S₂` adversary to `S₁` by
simulating `S₂`'s signing oracle internally with `sk₂`. -/
def reduceAdvLeft {PK₂ SK₂ Msg Sig₁ Sig₂ : Type}
    (S₂ : SigScheme PK₂ SK₂ Msg Sig₂) (sk₂ : SK₂) :
    OracleAdv Msg (Sig₁ × Sig₂) (Msg × (Sig₁ × Sig₂)) → OracleAdv Msg Sig₁ (Msg × Sig₁)
  | .done (m, (σ₁, _)) => .done (m, σ₁)
  | .query m next => .query m (fun σ₁ => reduceAdvLeft S₂ sk₂ (next (σ₁, S₂.sign sk₂ m)))

/-- Black-box adaptive oracle wrapper reducing a `hybridAndScheme S₁ S₂` adversary to `S₂` by
simulating `S₁`'s signing oracle internally with `sk₁`. -/
def reduceAdvRight {PK₁ SK₁ Msg Sig₁ Sig₂ : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (sk₁ : SK₁) :
    OracleAdv Msg (Sig₁ × Sig₂) (Msg × (Sig₁ × Sig₂)) → OracleAdv Msg Sig₂ (Msg × Sig₂)
  | .done (m, (_, σ₂)) => .done (m, σ₂)
  | .query m next => .query m (fun σ₂ => reduceAdvRight S₁ sk₁ (next (S₁.sign sk₁ m, σ₂)))

/-- Full EUF-CMA reduction from `hybridAndScheme S₁ S₂` to `S₁` parameterized by `(pk₂, sk₂)`. -/
def reduceAndToLeft {PK₁ PK₂ SK₂ Msg Sig₁ Sig₂ : Type}
    (S₂ : SigScheme PK₂ SK₂ Msg Sig₂) (pk₂ : PK₂) (sk₂ : SK₂)
    (adv : EUFCMAAdv (PK₁ × PK₂) Msg (Sig₁ × Sig₂)) : EUFCMAAdv PK₁ Msg Sig₁ :=
  fun pk₁ => reduceAdvLeft S₂ sk₂ (adv (pk₁, pk₂))

/-- Full EUF-CMA reduction from `hybridAndScheme S₁ S₂` to `S₂` parameterized by `(pk₁, sk₁)`. -/
def reduceAndToRight {PK₁ SK₁ PK₂ Msg Sig₁ Sig₂ : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (pk₁ : PK₁) (sk₁ : SK₁)
    (adv : EUFCMAAdv (PK₁ × PK₂) Msg (Sig₁ × Sig₂)) : EUFCMAAdv PK₂ Msg Sig₂ :=
  fun pk₂ => reduceAdvRight S₁ sk₁ (adv (pk₁, pk₂))

/-- A universal 0-cost forgery oracle (e.g. a quantum Shor oracle completely breaking `secp256k1`
or `NIST P-521`, or an unforeseen classical cryptanalytic break of a PQ scheme). -/
structure UniversalForgerOracle {PK SK Msg Sig : Type} (S : SigScheme PK SK Msg Sig) where
  forge : PK → Msg → Sig
  valid : ∀ (pk : PK) (m : Msg), S.verify pk m (forge pk m) = true

/-- Pair-OR combiner (`S₁.verify || S₂.verify`): accepts if EITHER signature verifies. -/
def hybridOrScheme {PK₁ SK₁ Sig₁ PK₂ SK₂ Sig₂ Msg : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (S₂ : SigScheme PK₂ SK₂ Msg Sig₂) :
    SigScheme (PK₁ × PK₂) (SK₁ × SK₂) Msg (Sig₁ × Sig₂) where
  Seed := S₁.Seed × S₂.Seed
  keygen s := (((S₁.keygen s.1).1, (S₂.keygen s.2).1), ((S₁.keygen s.1).2, (S₂.keygen s.2).2))
  sign sk m := (S₁.sign sk.1 m, S₂.sign sk.2 m)
  verify pk m sig := S₁.verify pk.1 m sig.1 || S₂.verify pk.2 m sig.2
  correct s m := by
    simp [S₁.correct s.1 m]

/-- Tagged-OR combiner (`Sum Sig₁ Sig₂`, e.g. Taproot script-tree with classical OR PQ branch):
accepts a signature from EITHER `S₁` (`Sum.inl`) OR `S₂` (`Sum.inr`). -/
def hybridTaggedOrScheme {PK₁ SK₁ Sig₁ PK₂ SK₂ Sig₂ Msg : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (S₂ : SigScheme PK₂ SK₂ Msg Sig₂) :
    SigScheme (PK₁ × PK₂) (SK₁ × SK₂) Msg (Sum Sig₁ Sig₂) where
  Seed := S₁.Seed × S₂.Seed
  keygen s := (((S₁.keygen s.1).1, (S₂.keygen s.2).1), ((S₁.keygen s.1).2, (S₂.keygen s.2).2))
  sign sk m := Sum.inl (S₁.sign sk.1 m)
  verify pk m sig :=
    match sig with
    | Sum.inl σ₁ => S₁.verify pk.1 m σ₁
    | Sum.inr σ₂ => S₂.verify pk.2 m σ₂
  correct s m := by
    simp [S₁.correct s.1 m]

def IsHashCollision {α β : Type} (H : α → β) (x₁ x₂ : α) : Prop :=
  x₁ ≠ x₂ ∧ H x₁ = H x₂

def IsHashPreimage {α β : Type} (H : α → β) (y : β) (x : α) : Prop :=
  H x = y

/-- Signature scheme equipped with a deterministic public-key derivation `pkOf : SK → PK`
matching `keygen` (e.g. `pkOf d = d • G` on `secp256k1` or `NIST P-521`). -/
structure KeyDerivedSigScheme (PK SK Msg Sig : Type) extends SigScheme PK SK Msg Sig where
  pkOf : SK → PK
  keygen_pk : ∀ s : Seed, (keygen s).1 = pkOf (keygen s).2
  sign_verify_of_pkOf : ∀ (sk : SK) (m : Msg), verify (pkOf sk) m (sign sk m) = true

/-- **Instantaneous Shor Oracle (`InstantShorOracle`):**
Takes ANY revealed public key `pk` and immediately outputs a matching secret key `sk`
satisfying `pkOf sk = pk` (hence forging valid signatures on ANY transaction `txBody'`). -/
structure InstantShorOracle {PK SK Msg Sig : Type} (S : KeyDerivedSigScheme PK SK Msg Sig) where
  recoverSK : PK → SK
  recover_spec : ∀ pk : PK, S.pkOf (recoverSK pk) = pk

/-- **2-Phase Quantum-Safe Commit-Reveal Protocol (`BIP-360` / `#3338` Hash-Locked Spend):**
- Hash-committed UTXO locks funds to `pkHash = H_pk(pk)` without revealing `pk` on-chain.
- Phase 1 (Commit Tx confirmed at block height `h₁`): publishes `C = H_commit (txBody, salt, pk)`.
- Phase 2 (Reveal Tx confirmed at height `h₂ ≥ h₁ + confirmDelay`, `confirmDelay ≥ 1`):
  reveals `(txBody, salt, pk)` matching both `H_pk(pk) = pkHash` and
  `H_commit(txBody, salt, pk) = C` (optionally alongside a classical EC signature). -/
structure CommitRevealProtocol (PK PKHash TxBody Salt CommitDigest : Type) where
  H_pk : PK → PKHash
  H_commit : TxBody × Salt × PK → CommitDigest
  confirmDelay : ℕ
  confirmDelay_pos : 0 < confirmDelay

/-- A confirmed Phase-1 commitment recorded on-chain at block height `commitHeight`. -/
structure Phase1Commit (CommitDigest : Type) where
  digest : CommitDigest
  commitHeight : ℕ

/-- A Phase-2 reveal transaction broadcast/confirmed at block height `revealHeight`. -/
structure Phase2Reveal (PK TxBody Salt : Type) where
  txBody : TxBody
  salt : Salt
  pk : PK
  revealHeight : ℕ

/-- Consensus validity of a Phase-2 reveal spending a UTXO locked to `pkHash` using confirmed
Phase-1 commitment `c1` under protocol `P`. -/
def ValidCommitRevealSpend {PK PKHash TxBody Salt CommitDigest : Type}
    (P : CommitRevealProtocol PK PKHash TxBody Salt CommitDigest)
    (pkHash : PKHash) (c1 : Phase1Commit CommitDigest)
    (r2 : Phase2Reveal PK TxBody Salt) : Prop :=
  c1.commitHeight + P.confirmDelay ≤ r2.revealHeight ∧
  P.H_pk r2.pk = pkHash ∧
  P.H_commit (r2.txBody, r2.salt, r2.pk) = c1.digest

/-- Consensus validity of a Phase-2 reveal ALSO requiring a classical EC signature `σ`
(`BIP-340` / `ECDSA` defense-in-depth layer alongside hash commit-reveal). -/
def ValidCommitRevealSpendWithSig {PK SK TxBody Sig PKHash Salt CommitDigest : Type}
    (S : KeyDerivedSigScheme PK SK TxBody Sig)
    (P : CommitRevealProtocol PK PKHash TxBody Salt CommitDigest)
    (pkHash : PKHash) (c1 : Phase1Commit CommitDigest)
    (r2 : Phase2Reveal PK TxBody Salt) (σ : Sig) : Prop :=
  ValidCommitRevealSpend P pkHash c1 r2 ∧ S.verify r2.pk r2.txBody σ = true

/-- Exhaustive provenance of an adversary's Phase-1 commitment `cAdv` in a front-running attempt
confirming at height `≤ rHonest.revealHeight`:
- `reuseHonest`: the adversary reuses the honest spender's already-confirmed commitment `cHonest`,
- `preRevealCommit`: the adversary committed `cAdv` from a pre-reveal preimage `(txPre, saltPre, pkPre)`
  strictly before Phase 2 revealed `pk`, or
- `postRevealCommit`: the adversary waited until Phase 2 revealed `pk` at `rHonest.revealHeight` and
  then posted a fresh commitment at height `≥ rHonest.revealHeight`. -/
inductive AdvCommitOrigin {PK PKHash TxBody Salt CommitDigest : Type}
    (P : CommitRevealProtocol PK PKHash TxBody Salt CommitDigest)
    (cHonest cAdv : Phase1Commit CommitDigest) (honestRevealHeight : ℕ) where
  | reuseHonest (hEq : cAdv = cHonest)
  | preRevealCommit (txPre : TxBody) (saltPre : Salt) (pkPre : PK)
      (hPre : P.H_commit (txPre, saltPre, pkPre) = cAdv.digest)
  | postRevealCommit (hAfter : honestRevealHeight ≤ cAdv.commitHeight)

/-- Exact `FROST` / Shamir Lagrange coefficient at `0` for participant `i ∈ S`:
`λ_{i, S}(0) = ∏_{j ∈ S \ {i}} (-x_j) / (x_i - x_j)`. -/
noncomputable def lagrangeCoeffZero {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x : ι → K) (i : ι) : K :=
  ∏ j ∈ S.erase i, (-x j) / (x i - x j)

/-- Coefficient-vector representation of all degree-`< t` polynomials `Fin t → K`. -/
noncomputable def polyOfCoeffs {K : Type*} [CommSemiring K] {t : ℕ} (c : Fin t → K) : K[X] :=
  ∑ j : Fin t, Polynomial.C (c j) * Polynomial.X ^ j.val

/-- Bitcoin consensus maximum block weight (`BIP-141`): `4,000,000` weight units (`WU`). -/
def maxBlockWeight : ℕ := 4_000_000

/-- Expected Bitcoin blocks per day (`6 blocks/hr × 24 hr = 144`). -/
def blocksPerDay : ℕ := 144

def baseBytesMigration1in1out : ℕ := 94

/-- Exact Bitcoin SegWit (`BIP-141`) transaction weight in weight units (`WU`):
non-witness base bytes count `4 WU/byte`; witness bytes receive the `4×` SegWit discount (`1 WU/byte`). -/
def txWeight (baseBytes witnessBytes : ℕ) : ℕ :=
  4 * baseBytes + witnessBytes

/-- Counterfactual legacy (non-SegWit) transaction weight where witness bytes would count `4 WU/byte`. -/
def txWeightNoDiscount (baseBytes witnessBytes : ℕ) : ℕ :=
  4 * (baseBytes + witnessBytes)

/-- Identical spends or marginal inputs of positive weight per full budget, ignoring block overhead -/
def txPerBlock (baseBytes witnessBytes : ℕ) : ℕ :=
  maxBlockWeight / txWeight baseBytes witnessBytes

/-- Exact integer ceiling division `⌈a / b⌉` for `b > 0`. -/
def ceilDiv (a b : ℕ) : ℕ :=
  (a + b - 1) / b

/-- Whole days for `utxos` spends at positive capacity `perBlock`
and `144` blocks per day (`100%` dedicated blockspace) -/
def migrationDays (utxos perBlock : ℕ) : ℕ :=
  ceilDiv utxos (perBlock * blocksPerDay)

/-- Payload assumption counting only a public key and a raw signature -/
structure SigSizeSpec where
  pkBytes : ℕ
  sigBytes : ℕ

/-- Total witness payload bytes (`pkBytes + sigBytes`) of a `SigSizeSpec`. -/
def SigSizeSpec.witnessBytes (s : SigSizeSpec) : ℕ :=
  s.pkBytes + s.sigBytes

def specFalcon512 : SigSizeSpec := ⟨897, 666⟩

def specMldsa44 : SigSizeSpec := ⟨1312, 2420⟩

/-- Historical Sketch 73 stateless proxy (SLH-DSA-SHA2-128s) used by the original challenge -/
def specShrincsStateless : SigSizeSpec := ⟨32, 7856⟩

end RhoFloor.BitcoinHybridAndThresholdSchnorrFloor
