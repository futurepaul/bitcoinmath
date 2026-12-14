module

public import Secp384k1Fortress.Primality
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Bitcoin's `secp256k1` curve: kernel-verified parameters and prime-order group

This file formalizes Bitcoin's exact elliptic curve `secp256k1` (`y² = x³ + 7` over `𝔽_p`)
on top of Mathlib's `WeierstrassCurve.Affine.Point`, with **zero placeholders**:

* Exact SEC 2 parameters (`p`, `n`, `Gx`, `Gy`) and GLV endomorphism constants (`beta`, `lam`).
* Kernel-verified primality of the 256-bit field prime `p` (`p_prime`) and 256-bit group
  order `n` (`n_prime`) via Pocklington certificates (`Secp384k1Fortress.Primality`).
* Non-anomalousness (`n_ne_p`), ruling out the Smart / Semaev / Satoh–Araki attack.
* Exact 254-bit embedding degree `orderOf (p : ZMod n) = (n - 1) / 6 > 2^253`
  (`embedding_degree_eq`, `embedding_degree_gt`), ruling out MOV / Frey–Rück pairing attacks.
* Curve nonsingularity (`curve_isElliptic`), generator membership (`G`), and exact order
  `n • G = 0` (`n_nsmul_G`) plus GLV endomorphism `lam • G = (β·Gx, Gy)` (`glv_on_G`),
  proved via a verified zero-inversion Jacobian scalar multiplication.
* The prime-order cyclic subgroup `Subgroup := AddSubgroup.zmultiples G` equipped with
  `Module (ZMod n) Subgroup`, `Fintype Subgroup`, `Fintype.card Subgroup = n`, and
  `Function.Bijective (fun x : ZMod n => x • gen)` — ready to plug directly into `VCVio`
  (Shoup's Generic Group Model and Pointcheval–Stern Schnorr EUF-CMA security) and `Cslib`
  Boolean circuit formalizations.
-/

@[expose] public section

set_option maxRecDepth 16384

namespace Secp384k1Fortress.Secp256k1

open Secp384k1Fortress.Primality

/-! ## 1. SEC 2 / Bitcoin `secp256k1` constants -/

/-- The 256-bit field prime `p = 2^256 - 2^32 - 977`. -/
def p : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

/-- The 256-bit prime order `n` of the `secp256k1` base point `G`. -/
def n : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- The `X`-coordinate of the `secp256k1` base point `G`. -/
def Gx : ℕ := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798

/-- The `Y`-coordinate of the `secp256k1` base point `G`. -/
def Gy : ℕ := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

/-- Primitive cube root of unity `β ∈ 𝔽_p` for the Gallant–Lambert–Vanstone (GLV) endomorphism. -/
def beta : ℕ := 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE

/-- Eigenvalue `λ ∈ 𝔽_n` of the GLV endomorphism `(x, y) ↦ (βx, y)` on `⟨G⟩`. -/
def lam : ℕ := 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

theorem p_eq : p = 2 ^ 256 - 2 ^ 32 - 977 := by decide
theorem p_bit_bounds : 2 ^ 255 ≤ p ∧ p < 2 ^ 256 := by decide
theorem n_bit_bounds : 2 ^ 255 ≤ n ∧ n < 2 ^ 256 := by decide
theorem n_ne_p : n ≠ p := by decide

/-! ## 2. Kernel-verified Pocklington primality proofs for `p`, `n`, and factors of `n - 1` -/

private theorem prime_16699 : Nat.Prime 16699 := by
  apply pocklington_prime 16 16699 3 [(2, 1), (3, 1), (11, 2)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> decide

private theorem prime_28181 : Nat.Prime 28181 := by
  apply pocklington_single 16 28181 2 1409 1 (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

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

private theorem prime_305873 : Nat.Prime 305873 := by
  apply pocklington_single 20 305873 2 2731 1 (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_545358713 : Nat.Prime 545358713 := by
  apply pocklington_single 32 545358713 2 28181 1 (by decide) (by decide) prime_28181
    (by decide) (by decide) (by decide) (by decide) (by decide)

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

private theorem prime_r3_sub : Nat.Prime 29047611873442575647497758179 := by
  apply pocklington_prime 100 29047611873442575647497758179 2
    [(2, 1), (293, 1), (305873, 1), (545358713, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_305873
    · exact prime_545358713
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide

private theorem prime_r3 : Nat.Prime 341948486974166000522343609283189 := by
  apply pocklington_single 112 341948486974166000522343609283189 2
    29047611873442575647497758179 1
    (by decide) (by decide) prime_r3_sub (by decide) (by decide) (by decide) (by decide) (by decide)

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

/-- Bitcoin's `secp256k1` field modulus `p = 2^256 - 2^32 - 977` is prime. -/
theorem p_prime : Nat.Prime p := by
  apply pocklington_single 256 p 2
    205115282021455665897114700593932402728804164701536103180137503955397371 1
    (by decide) (by decide) prime_q1 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Bitcoin's `secp256k1` group order `n` is prime. -/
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

/-! ## 3. Exact embedding degree (rules out MOV / Frey–Rück pairing attacks) -/

/-- Exact embedding degree of `secp256k1`: the multiplicative order of `p` modulo `n` is
`(n - 1) / 6`, a 254-bit integer. -/
theorem embedding_degree_eq : orderOf (p : ZMod n) = (n - 1) / 6 := by
  set k := (n - 1) / 6 with hk_def
  have hk_pow : (p : ZMod n) ^ k = 1 := by
    have h1 := powModFuel_cast_zmod (fuel := 256) (a := p) (e := k) (m := n)
      (by decide) (dvd_refl n)
    have h2 : powModFuel 256 p k n = 1 := by decide
    rw [h2] at h1
    simpa using h1.symm
  apply orderOf_eq_of_pow_and_pow_div_prime hk_pow
  intro q hq hqk
  have hk_fac : k =
      2 ^ 5 * 149 * 631 * 107361793816595537 * 174723607534414371449 *
        341948486974166000522343609283189 := by decide
  rw [hk_fac] at hqk
  have hmem : q = 2 ∨ q = 149 ∨ q = 631 ∨ q = 107361793816595537 ∨
      q = 174723607534414371449 ∨ q = 341948486974166000522343609283189 := by
    rcases hq.dvd_mul.mp hqk with h1 | h6
    · rcases hq.dvd_mul.mp h1 with h2 | h5
      · rcases hq.dvd_mul.mp h2 with h3 | h4
        · rcases hq.dvd_mul.mp h3 with h3a | h3b
          · rcases hq.dvd_mul.mp h3a with h2p | h149
            · left
              exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2p)
            · right; left
              exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h149
          · right; right; left
            exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3b
        · right; right; right; left
          exact (Nat.prime_dvd_prime_iff_eq hq prime_r1).mp h4
      · right; right; right; right; left
        exact (Nat.prime_dvd_prime_iff_eq hq prime_r2).mp h5
    · right; right; right; right; right
      exact (Nat.prime_dvd_prime_iff_eq hq prime_r3).mp h6
  have hne : ∀ d : ℕ, d < 2 ^ 256 → powModFuel 256 p d n ≠ 1 → powModFuel 256 p d n < n →
      (p : ZMod n) ^ d ≠ 1 := by
    intro d hd hne1 hlt heq
    have hcast := powModFuel_cast_zmod (fuel := 256) (a := p) (e := d) (m := n) hd (dvd_refl n)
    rw [heq] at hcast
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at hval
    exact hne1 hval
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hne (k / 2) (by decide) (by decide) (by decide)
  · exact hne (k / 149) (by decide) (by decide) (by decide)
  · exact hne (k / 631) (by decide) (by decide) (by decide)
  · exact hne (k / 107361793816595537) (by decide) (by decide) (by decide)
  · exact hne (k / 174723607534414371449) (by decide) (by decide) (by decide)
  · exact hne (k / 341948486974166000522343609283189) (by decide) (by decide) (by decide)

theorem embedding_degree_gt : 2 ^ 253 < orderOf (p : ZMod n) := by
  rw [embedding_degree_eq]
  decide

/-! ## 4. Mathlib `WeierstrassCurve` for `secp256k1` and its base point `G` -/

/-- The `secp256k1` Weierstrass curve `y² = x³ + 7` over `ZMod p`. -/
def curve : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, 0, 7⟩

/-- The affine chart of `secp256k1`. -/
abbrev affCurve : WeierstrassCurve.Affine (ZMod p) := curve.toAffine

private theorem affCurve_a₁ : affCurve.a₁ = 0 := rfl
private theorem affCurve_a₂ : affCurve.a₂ = 0 := rfl
private theorem affCurve_a₃ : affCurve.a₃ = 0 := rfl
private theorem affCurve_a₄ : affCurve.a₄ = 0 := rfl
private theorem affCurve_a₆ : affCurve.a₆ = 7 := rfl

/-- The discriminant of `secp256k1` is `-21168 ≠ 0` in `ZMod p`, so `secp256k1` is elliptic. -/
theorem curve_Δ_ne_zero : curve.Δ ≠ 0 := by
  have hΔ : curve.Δ = -(21168 : ZMod p) := by
    simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  rw [hΔ]
  intro h
  have h0 : (21168 : ZMod p) = 0 := neg_eq_zero.mp h
  have hdvd : p ∣ 21168 := (ZMod.natCast_eq_zero_iff 21168 p).mp h0
  have hle : p ≤ 21168 := Nat.le_of_dvd (by decide) hdvd
  have hgt : 21168 < p := by decide
  omega

instance curve_isElliptic : curve.IsElliptic := ⟨isUnit_iff_ne_zero.mpr curve_Δ_ne_zero⟩

/-- Helper: reduce a `ZMod p` equality of natural casts to `Nat` modulo `p`. -/
private theorem zmod_eq_of_mod_eq {a b : ℕ} (h : a % p = b % p) :
    (a : ZMod p) = (b : ZMod p) := by
  rw [← ZMod.natCast_mod a p, ← ZMod.natCast_mod b p, h]

/-- Helper: `(a : ZMod p) ≠ 0` whenever `a % p ≠ 0`. -/
private theorem zmod_ne_zero_of_mod_ne_zero {a : ℕ} (h : a % p ≠ 0) :
    (a : ZMod p) ≠ 0 := by
  intro h0
  exact h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a p).mp h0))

theorem G_equation : affCurve.Equation (Gx : ZMod p) (Gy : ZMod p) := by
  rw [WeierstrassCurve.Affine.equation_iff, affCurve_a₁, affCurve_a₂, affCurve_a₃,
    affCurve_a₄, affCurve_a₆]
  simp only [zero_mul, add_zero]
  have h : (Gy ^ 2) % p = (Gx ^ 3 + 7) % p := by decide
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using zmod_eq_of_mod_eq h

theorem G_nonsingular : affCurve.Nonsingular (Gx : ZMod p) (Gy : ZMod p) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero curve_Δ_ne_zero).mp G_equation

/-- The `secp256k1` base point `G` as a Mathlib nonsingular affine point. -/
def G : affCurve.Point := .some (Gx : ZMod p) (Gy : ZMod p) G_nonsingular

theorem G_ne_zero : G ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero G_nonsingular

/-- The GLV image `φ(G) = (β·Gx, Gy)` also lies on `secp256k1`. -/
theorem glvG_equation : affCurve.Equation ((beta * Gx : ℕ) : ZMod p) (Gy : ZMod p) := by
  rw [WeierstrassCurve.Affine.equation_iff, affCurve_a₁, affCurve_a₂, affCurve_a₃,
    affCurve_a₄, affCurve_a₆]
  simp only [zero_mul, add_zero]
  have h : (Gy ^ 2) % p = ((beta * Gx) ^ 3 + 7) % p := by decide
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using zmod_eq_of_mod_eq h

theorem glvG_nonsingular : affCurve.Nonsingular ((beta * Gx : ℕ) : ZMod p) (Gy : ZMod p) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero curve_Δ_ne_zero).mp glvG_equation

/-- The point `φ(G) = (β·Gx, Gy)` on `secp256k1`. -/
def glvG : affCurve.Point := .some ((beta * Gx : ℕ) : ZMod p) (Gy : ZMod p) glvG_nonsingular

/-! ## 5. Verified zero-inversion Jacobian scalar multiplication (`n • G = 0` and `lam • G = φ(G)`) -/

/-- Modular subtraction in `ℕ` modulo `p`. -/
def msub (a b : ℕ) : ℕ := (a % p + p - b % p) % p

private theorem msub_cast (a b : ℕ) :
    ((msub a b : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  unfold msub
  have hbp : b % p ≤ p := le_of_lt (Nat.mod_lt b p_prime.pos)
  have hle : b % p ≤ a % p + p := le_trans hbp (Nat.le_add_left p (a % p))
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
    ZMod.natCast_self, add_zero]

/-- Pure-`ℕ` Jacobian point doubling for `y² = x³ + 7 (mod p)`. -/
def jacDbl (P : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (X, Y, Z) := P
  if Z % p = 0 ∨ Y % p = 0 then (1, 1, 0)
  else
    let Y2 := (Y * Y) % p
    let S := (4 * X * Y2) % p
    let M := (3 * X * X) % p
    let X3 := msub (M * M) (2 * S)
    let Y3 := msub (M * msub S X3) (8 * Y2 * Y2)
    let Z3 := (2 * Y * Z) % p
    (X3, Y3, Z3)

/-- Pure-`ℕ` Jacobian point addition for `y² = x³ + 7 (mod p)`. -/
def jacAdd (P1 P2 : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (X1, Y1, Z1) := P1
  let (X2, Y2, Z2) := P2
  if Z1 % p = 0 then P2
  else if Z2 % p = 0 then P1
  else
    let Z1_2 := (Z1 * Z1) % p
    let Z2_2 := (Z2 * Z2) % p
    let U1 := (X1 * Z2_2) % p
    let U2 := (X2 * Z1_2) % p
    let S1 := ((Y1 * Z2_2) % p * Z2) % p
    let S2 := ((Y2 * Z1_2) % p * Z1) % p
    if U1 = U2 then
      if S1 = S2 then jacDbl P1 else (1, 1, 0)
    else
      let H := msub U2 U1
      let R := msub S2 S1
      let H2 := (H * H) % p
      let H3 := (H2 * H) % p
      let U1H2 := (U1 * H2) % p
      let X3 := msub (msub (R * R) H3) (2 * U1H2)
      let Y3 := msub (R * msub U1H2 X3) (S1 * H3)
      let Z3 := ((H * Z1) % p * Z2) % p
      (X3, Y3, Z3)

/-- Structurally recursive binary double-and-add scalar multiplication in pure-`ℕ` Jacobian
coordinates (exact whenever `k < 2 ^ fuel`). -/
def jacSMulFuel : ℕ → ℕ → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ)
  | 0, _, acc, _ => acc
  | fuel + 1, k, acc, cur =>
    if k = 0 then acc
    else
      let acc' := if k % 2 = 1 then jacAdd acc cur else acc
      let cur' := jacDbl cur
      jacSMulFuel fuel (k / 2) acc' cur'

def jacSMul (fuel k : ℕ) (P : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  jacSMulFuel fuel k (1, 1, 0) P

/-- Representation relation between a `ℕ × ℕ × ℕ` Jacobian triple and an `affCurve.Point`. -/
def JacRep (J : ℕ × ℕ × ℕ) (P : affCurve.Point) : Prop :=
  ((J.2.2 : ZMod p) = 0 ∧ P = 0) ∨
  ∃ (x y : ZMod p) (h : affCurve.Nonsingular x y),
    (J.2.2 : ZMod p) ≠ 0 ∧ P = .some x y h ∧
    (J.1 : ZMod p) = x * (J.2.2 : ZMod p) ^ 2 ∧
    (J.2.1 : ZMod p) = y * (J.2.2 : ZMod p) ^ 3

private theorem two_ne_zero_zmod_p : (2 : ZMod p) ≠ 0 :=
  zmod_ne_zero_of_mod_ne_zero (by decide)

private theorem affCurve_negY (x y : ZMod p) : affCurve.negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY, affCurve_a₁, affCurve_a₃]
  ring

private theorem affCurve_addX (x₁ x₂ ℓ : ZMod p) : affCurve.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  rw [WeierstrassCurve.Affine.addX, affCurve_a₁, affCurve_a₂]
  ring

private theorem affCurve_addY (x₁ x₂ y₁ ℓ : ZMod p) :
    affCurve.addY x₁ x₂ y₁ ℓ = -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, affCurve_negY, affCurve_addX]

private theorem jacRep_dbl {J : ℕ × ℕ × ℕ} {P : affCurve.Point} (h : JacRep J P) :
    JacRep (jacDbl J) (P + P) := by
  rcases J with ⟨X, Y, Z⟩
  rcases h with ⟨hZ0, rfl⟩ | ⟨x, y, hns, hZne, rfl, hX, hY⟩
  · have hZm : Z % p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff Z p).mp hZ0)
    simp only [jacDbl, hZm, true_or, ↓reduceIte, add_zero]
    left; exact ⟨by simp, rfl⟩
  · have hZmn : Z % p ≠ 0 := by
      intro h0
      exact hZne ((ZMod.natCast_eq_zero_iff Z p).mpr (Nat.dvd_of_mod_eq_zero h0))
    by_cases hYm : Y % p = 0
    · have hY0 : (Y : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff Y p).mpr (Nat.dvd_of_mod_eq_zero hYm)
      have hy0 : y = 0 := by
        rw [hY0] at hY
        rcases mul_eq_zero.mp hY.symm with hy | hz
        · exact hy
        · exact absurd hz (pow_ne_zero 3 hZne)
      simp only [jacDbl, hYm, or_true, ↓reduceIte]
      left
      refine ⟨by simp, ?_⟩
      apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
      rw [affCurve_negY, hy0, neg_zero]
    · have hYne : (Y : ZMod p) ≠ 0 := zmod_ne_zero_of_mod_ne_zero hYm
      have hyne : y ≠ 0 := by
        intro hy0; rw [hy0, zero_mul] at hY; exact hYne hY
      have hyneg : y ≠ affCurve.negY x y := by
        rw [affCurve_negY]
        intro heq
        have h2y : (2 : ZMod p) * y = 0 := by linear_combination heq
        rcases mul_eq_zero.mp h2y with h2 | hy
        · exact two_ne_zero_zmod_p h2
        · exact hyne hy
      have hadd := WeierstrassCurve.Affine.Point.add_of_Y_ne hyneg (h₁ := hns) (h₂ := hns)
      rw [hadd]
      have hsl : affCurve.slope x x y y = 3 * x ^ 2 / (2 * y) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg, affCurve_negY,
          affCurve_a₁, affCurve_a₂, affCurve_a₄]
        congr 1 <;> ring
      simp only [jacDbl, hZmn, hYm, or_self, ↓reduceIte]
      right
      refine ⟨_, _, _, ?_, rfl, ?_, ?_⟩
      · simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat]
        exact mul_ne_zero (mul_ne_zero two_ne_zero_zmod_p hYne) hZne
      · rw [affCurve_addX, hsl]
        simp only [msub_cast, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hX, hY]
        field_simp [two_ne_zero_zmod_p, hyne, hZne]
        ring
      · rw [affCurve_addY, hsl]
        simp only [msub_cast, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hX, hY]
        field_simp [two_ne_zero_zmod_p, hyne, hZne]
        ring

private theorem jacRep_add {J1 J2 : ℕ × ℕ × ℕ} {P1 P2 : affCurve.Point}
    (h1 : JacRep J1 P1) (h2 : JacRep J2 P2) :
    JacRep (jacAdd J1 J2) (P1 + P2) := by
  rcases J1 with ⟨X1, Y1, Z1⟩
  rcases J2 with ⟨X2, Y2, Z2⟩
  rcases h1 with ⟨hZ1_0, rfl⟩ | ⟨x1, y1, hns1, hZ1ne, rfl, hX1, hY1⟩
  · have hZ1m : Z1 % p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff Z1 p).mp hZ1_0)
    simp only [jacAdd, hZ1m, ↓reduceIte, zero_add]
    exact h2
  · have hZ1mn : Z1 % p ≠ 0 := by
      intro h0
      exact hZ1ne ((ZMod.natCast_eq_zero_iff Z1 p).mpr (Nat.dvd_of_mod_eq_zero h0))
    rcases h2 with ⟨hZ2_0, rfl⟩ | ⟨x2, y2, hns2, hZ2ne, rfl, hX2, hY2⟩
    · have hZ2m : Z2 % p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff Z2 p).mp hZ2_0)
      simp only [jacAdd, hZ1mn, hZ2m, ↓reduceIte, add_zero]
      right; exact ⟨x1, y1, hns1, hZ1ne, rfl, hX1, hY1⟩
    · have hZ2mn : Z2 % p ≠ 0 := by
        intro h0
        exact hZ2ne ((ZMod.natCast_eq_zero_iff Z2 p).mpr (Nat.dvd_of_mod_eq_zero h0))
      simp only [jacAdd, hZ1mn, hZ2mn, ↓reduceIte]
      set Z1_2 := (Z1 * Z1) % p
      set Z2_2 := (Z2 * Z2) % p
      set U1 := (X1 * Z2_2) % p
      set U2 := (X2 * Z1_2) % p
      set S1 := ((Y1 * Z2_2) % p * Z2) % p
      set S2 := ((Y2 * Z1_2) % p * Z1) % p
      have hU1c : (U1 : ZMod p) = x1 * (Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2 := by
        simp only [U1, Z2_2, ZMod.natCast_mod, Nat.cast_mul, hX1]; ring
      have hU2c : (U2 : ZMod p) = x2 * (Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2 := by
        simp only [U2, Z1_2, ZMod.natCast_mod, Nat.cast_mul, hX2]; ring
      have hS1c : (S1 : ZMod p) = y1 * (Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3 := by
        simp only [S1, Z2_2, ZMod.natCast_mod, Nat.cast_mul, hY1]; ring
      have hS2c : (S2 : ZMod p) = y2 * (Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3 := by
        simp only [S2, Z1_2, ZMod.natCast_mod, Nat.cast_mul, hY2]; ring
      have hZ12_sq_ne : (Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hZ1ne) (pow_ne_zero 2 hZ2ne)
      have hZ12_cu_ne : (Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 3 hZ1ne) (pow_ne_zero 3 hZ2ne)
      by_cases hU : U1 = U2
      · simp only [hU, ↓reduceIte]
        have hx_eq : x1 = x2 := by
          have hUc : (U1 : ZMod p) = (U2 : ZMod p) := congrArg Nat.cast hU
          rw [hU1c, hU2c] at hUc
          exact mul_right_cancel₀ hZ12_sq_ne (by linear_combination hUc)
        by_cases hS : S1 = S2
        · simp only [hS, ↓reduceIte]
          have hy_eq : y1 = y2 := by
            have hSc : (S1 : ZMod p) = (S2 : ZMod p) := congrArg Nat.cast hS
            rw [hS1c, hS2c] at hSc
            exact mul_right_cancel₀ hZ12_cu_ne (by linear_combination hSc)
          have hpt : WeierstrassCurve.Affine.Point.some x2 y2 hns2 =
              WeierstrassCurve.Affine.Point.some x1 y1 hns1 := by
            subst hx_eq; subst hy_eq; rfl
          rw [hpt]
          exact jacRep_dbl (Or.inr ⟨x1, y1, hns1, hZ1ne, rfl, hX1, hY1⟩)
        · simp only [hS, ↓reduceIte]
          have hy_ne : y1 ≠ y2 := by
            intro hy_eq
            have hSc : (S1 : ZMod p) = (S2 : ZMod p) := by rw [hS1c, hS2c, hy_eq]
            have hval := congrArg ZMod.val hSc
            rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ p_prime.pos),
                ZMod.val_natCast_of_lt (Nat.mod_lt _ p_prime.pos)] at hval
            exact hS hval
          have hy_neg : y1 = affCurve.negY x2 y2 := by
            rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hns1.1 hns2.1 hx_eq with heq | hneg
            · exact absurd heq hy_ne
            · exact hneg
          left
          exact ⟨by simp, WeierstrassCurve.Affine.Point.add_of_Y_eq hx_eq hy_neg⟩
      · simp only [hU, ↓reduceIte]
        have hx_ne : x1 ≠ x2 := by
          intro hx_eq
          have hUc : (U1 : ZMod p) = (U2 : ZMod p) := by rw [hU1c, hU2c, hx_eq]
          have hval := congrArg ZMod.val hUc
          rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ p_prime.pos),
              ZMod.val_natCast_of_lt (Nat.mod_lt _ p_prime.pos)] at hval
          exact hU hval
        have hadd := WeierstrassCurve.Affine.Point.add_some (fun hxy => hx_ne hxy.1)
          (h₁ := hns1) (h₂ := hns2)
        rw [hadd]
        have hxsub_ne : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx_ne
        have hH_cast : ((msub U2 U1 : ℕ) : ZMod p) =
            (x2 - x1) * (Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2 := by
          rw [msub_cast, hU2c, hU1c]; ring
        have hR_cast : ((msub S2 S1 : ℕ) : ZMod p) =
            (y2 - y1) * (Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3 := by
          rw [msub_cast, hS2c, hS1c]; ring
        have hsl : affCurve.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) :=
          WeierstrassCurve.Affine.slope_of_X_ne hx_ne
        right
        refine ⟨_, _, _, ?_, rfl, ?_, ?_⟩
        · simp only [ZMod.natCast_mod, Nat.cast_mul, hH_cast]
          have hx21_ne : x2 - x1 ≠ 0 := sub_ne_zero.mpr hx_ne.symm
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx21_ne (pow_ne_zero 2 hZ1ne))
            (pow_ne_zero 2 hZ2ne)) hZ1ne) hZ2ne
        · rw [affCurve_addX, hsl]
          simp only [msub_cast, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hH_cast, hR_cast,
            hU1c]
          field_simp [hxsub_ne, hZ1ne, hZ2ne]
          ring
        · rw [affCurve_addY, hsl]
          simp only [msub_cast, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hH_cast, hR_cast,
            hU1c, hS1c]
          field_simp [hxsub_ne, hZ1ne, hZ2ne]
          ring

private theorem jacRep_smulFuel (fuel k : ℕ) (hk : k < 2 ^ fuel)
    (Jacc Jcur : ℕ × ℕ × ℕ) (A C : affCurve.Point)
    (hA : JacRep Jacc A) (hC : JacRep Jcur C) :
    JacRep (jacSMulFuel fuel k Jacc Jcur) (A + k • C) := by
  induction fuel generalizing k Jacc Jcur A C with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simpa [jacSMulFuel] using hA
  | succ fuel ih =>
    unfold jacSMulFuel
    by_cases hk0 : k = 0
    · subst hk0; simpa using hA
    · simp only [hk0, ↓reduceIte]
      have hlt : k / 2 < 2 ^ fuel := by rw [pow_succ] at hk; omega
      have hC2 : JacRep (jacDbl Jcur) (C + C) := jacRep_dbl hC
      by_cases hodd : k % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hA' : JacRep (jacAdd Jacc Jcur) (A + C) := jacRep_add hA hC
        have hrec := ih (k / 2) hlt (jacAdd Jacc Jcur) (jacDbl Jcur) (A + C) (C + C) hA' hC2
        have heq : (A + C) + (k / 2) • (C + C) = A + k • C := by
          rw [← two_nsmul, smul_smul, add_assoc, ← succ_nsmul']
          congr 2
          omega
        rwa [heq] at hrec
      · simp only [hodd, ↓reduceIte]
        have hrec := ih (k / 2) hlt Jacc (jacDbl Jcur) A (C + C) hA hC2
        have heq : A + (k / 2) • (C + C) = A + k • C := by
          rw [← two_nsmul, smul_smul]
          congr 2
          omega
        rwa [heq] at hrec

theorem jacRep_smul_G (fuel k : ℕ) (hk : k < 2 ^ fuel) :
    JacRep (jacSMul fuel k (Gx, Gy, 1)) (k • G) := by
  have h0 : JacRep (1, 1, 0) (0 : affCurve.Point) := Or.inl ⟨by simp, rfl⟩
  have hG : JacRep (Gx, Gy, 1) G := Or.inr ⟨(Gx : ZMod p), (Gy : ZMod p), G_nonsingular,
    by simp, rfl, by simp, by simp⟩
  simpa [jacSMul] using jacRep_smulFuel fuel k hk (1, 1, 0) (Gx, Gy, 1) 0 G h0 hG

/-- Exact order relation on Bitcoin's `secp256k1`: `n • G = 0`. -/
theorem n_nsmul_G : n • G = 0 := by
  have hrep := jacRep_smul_G 256 n (by decide)
  have hZ : (jacSMul 256 n (Gx, Gy, 1)).2.2 % p = 0 := by decide
  have hZ0 : ((jacSMul 256 n (Gx, Gy, 1)).2.2 : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero hZ)
  rcases hrep with ⟨_, h0⟩ | ⟨_, _, _, hne, _⟩
  · exact h0
  · exact absurd hZ0 hne

/-- The GLV endomorphism identity on `G`: `lam • G = (β·Gx, Gy)`. -/
theorem glv_on_G : lam • G = glvG := by
  have hrep := jacRep_smul_G 256 lam (by decide)
  set J := jacSMul 256 lam (Gx, Gy, 1) with hJ_def
  have hZne_m : J.2.2 % p ≠ 0 := by decide
  have hZne : (J.2.2 : ZMod p) ≠ 0 := zmod_ne_zero_of_mod_ne_zero hZne_m
  rcases hrep with ⟨hZ0, _⟩ | ⟨x, y, hns, _, hpt, hX, hY⟩
  · exact absurd hZ0 hZne
  · have hX_m : J.1 % p = (beta * Gx * J.2.2 ^ 2) % p := by decide
    have hY_m : J.2.1 % p = (Gy * J.2.2 ^ 3) % p := by decide
    have hXc : (J.1 : ZMod p) = ((beta * Gx : ℕ) : ZMod p) * (J.2.2 : ZMod p) ^ 2 := by
      simpa only [Nat.cast_mul, Nat.cast_pow] using zmod_eq_of_mod_eq hX_m
    have hYc : (J.2.1 : ZMod p) = (Gy : ZMod p) * (J.2.2 : ZMod p) ^ 3 := by
      simpa only [Nat.cast_mul, Nat.cast_pow] using zmod_eq_of_mod_eq hY_m
    have hx : x = ((beta * Gx : ℕ) : ZMod p) :=
      mul_right_cancel₀ (pow_ne_zero 2 hZne) (hX.symm.trans hXc)
    have hy : y = (Gy : ZMod p) :=
      mul_right_cancel₀ (pow_ne_zero 3 hZne) (hY.symm.trans hYc)
    rw [hpt]
    subst hx; subst hy
    rfl

/-! ## 6. The prime-order cyclic subgroup `⟨G⟩` as a 1-dimensional `ZMod n`-vector space -/

/-- The prime-order-`n` subgroup `⟨G⟩ ⊆ secp256k1(𝔽_p)` used by Bitcoin. -/
abbrev Subgroup : Type := AddSubgroup.zmultiples G

/-- The base point `G` viewed as a generator of `Subgroup`. -/
def gen : Subgroup := ⟨G, AddSubgroup.mem_zmultiples G⟩

theorem gen_ne_zero : gen ≠ 0 := by
  intro h
  exact G_ne_zero (congrArg Subtype.val h)

theorem n_nsmul_subgroup (P : Subgroup) : n • P = 0 := by
  rcases P with ⟨Q, hQ⟩
  rcases AddSubgroup.mem_zmultiples_iff.mp hQ with ⟨k, rfl⟩
  ext
  change n • (k • G) = 0
  rw [← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul, n_nsmul_G, zsmul_zero]

private theorem smul_val_mod (a : ℕ) (P : Subgroup) : (a % n) • P = a • P := by
  conv_rhs => rw [← Nat.div_add_mod a n]
  rw [add_nsmul, mul_nsmul', n_nsmul_subgroup, zero_add]

instance instModuleZModN : Module (ZMod n) Subgroup where
  smul a P := a.val • P
  one_smul P := by
    change (1 : ZMod n).val • P = P
    rw [ZMod.val_one, one_nsmul]
  mul_smul a b P := by
    change (a * b).val • P = a.val • (b.val • P)
    rw [ZMod.val_mul, smul_val_mod, mul_nsmul']
  smul_zero a := smul_zero a.val
  smul_add a P Q := smul_add a.val P Q
  add_smul a b P := by
    change (a + b).val • P = a.val • P + b.val • P
    rw [ZMod.val_add, smul_val_mod, add_nsmul]
  zero_smul P := by
    change (0 : ZMod n).val • P = 0
    rw [ZMod.val_zero, zero_nsmul]

theorem zmod_smul_def (a : ZMod n) (P : Subgroup) : a • P = a.val • P := rfl

theorem zmod_smul_gen_val (a : ZMod n) : (a • gen).1 = a.val • G := rfl

/-- Scalar multiplication `x ↦ x • gen` is a bijection `ZMod n ≃ Subgroup`. -/
theorem smul_gen_bijective : Function.Bijective (fun x : ZMod n => x • gen) := by
  constructor
  · intro a b hab
    dsimp only at hab
    have hsub : (a - b) • gen = 0 := by rw [sub_smul, hab, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | hgen0
    · exact sub_eq_zero.mp h0
    · exact absurd hgen0 gen_ne_zero
  · rintro ⟨Q, hQ⟩
    rcases AddSubgroup.mem_zmultiples_iff.mp hQ with ⟨k, rfl⟩
    refine ⟨(k : ZMod n), ?_⟩
    ext
    change ((k : ZMod n).val) • G = k • G
    have hmod : ((k : ZMod n).val : ℤ) ≡ k [ZMOD (n : ℤ)] := by
      have h := ZMod.intCast_zmod_eq_zero_iff_dvd (((k : ZMod n).val : ℤ) - k) n
      rw [Int.modEq_iff_dvd, dvd_sub_comm]
      exact h.mp (by simp)
    rcases Int.modEq_iff_dvd.mp hmod with ⟨t, ht⟩
    have hk : k = ((k : ZMod n).val : ℤ) + t * (n : ℤ) := by
      have : (n : ℤ) * t = t * (n : ℤ) := mul_comm _ _
      omega
    conv_rhs => rw [hk, add_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul, n_nsmul_G, zsmul_zero,
      add_zero]

/-- Explicit equivalence `ZMod n ≃ Subgroup`. -/
noncomputable def scalarEquiv : ZMod n ≃ Subgroup :=
  Equiv.ofBijective (fun x : ZMod n => x • gen) smul_gen_bijective

noncomputable instance instFintypeSubgroup : Fintype Subgroup :=
  Fintype.ofEquiv (ZMod n) scalarEquiv

theorem card_subgroup : Fintype.card Subgroup = n := by
  rw [Fintype.card_congr scalarEquiv.symm, ZMod.card]

end Secp384k1Fortress.Secp256k1
