module

public import Secp384k1Fortress.Model
public import Secp384k1Fortress.Secp256k1Base
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fintype.Option
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-!
# Unconditional Proof of Hasse's Bound for `y² = x³ + B` (`p ≡ 1 (mod 3)`)

Pure-Mathlib4 port of `HasseEdge` and `HasseProof` via Eisenstein integers `ℤ[ω]` and Jacobi sums.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384


namespace Secp384k1Fortress.HasseEdge

open Secp384k1Fortress.Secp256k1

/-! ## 1. Unconditional edge: no small subgroups inside `⟨G⟩` -/

/-- Every nonzero point in Bitcoin's `secp256k1` subgroup `⟨G⟩` has exact additive order `n`. -/
theorem secp256k1_addOrderOf_eq_n (P : Secp256k1.Subgroup) (hP : P ≠ 0) :
    addOrderOf P = Secp256k1.n := by
  have hdvd : addOrderOf P ∣ Secp256k1.n :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (Secp256k1.n_nsmul_subgroup P)
  rcases Secp256k1.n_prime.eq_one_or_self_of_dvd (addOrderOf P) hdvd with h1 | hn
  · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hP
  · exact hn

/-- Every nonzero point in `Secp256k1.Subgroup` generates the entire subgroup `⟨G⟩`. -/
theorem secp256k1_zmultiples_eq_top (P : Secp256k1.Subgroup) (hP : P ≠ 0) :
    AddSubgroup.zmultiples P = ⊤ := by
  ext Q
  simp only [AddSubgroup.mem_top, iff_true]
  obtain ⟨a, ha⟩ := Secp256k1.smul_gen_bijective.2 P
  obtain ⟨b, hb⟩ := Secp256k1.smul_gen_bijective.2 Q
  dsimp only at ha hb
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at ha
    exact hP ha.symm
  rw [AddSubgroup.mem_zmultiples_iff]
  refine ⟨((b * a⁻¹).val : ℤ), ?_⟩
  rw [natCast_zsmul, ← Secp256k1.zmod_smul_def, ← ha, smul_smul, mul_assoc,
    inv_mul_cancel₀ ha0, mul_one, hb]

/-- **Unconditional small-subgroup immunity on `secp256k1`:**
Every nonzero element `P ∈ ⟨G⟩` has exact prime order `n` and generates all of `⟨G⟩`,
formally ruling out small-subgroup confinement and Pohlig–Hellman decomposition inside `⟨G⟩`. -/
theorem secp256k1_no_small_subgroups (P : Secp256k1.Subgroup) (hP : P ≠ 0) :
    addOrderOf P = Secp256k1.n ∧ AddSubgroup.zmultiples P = ⊤ :=
  ⟨secp256k1_addOrderOf_eq_n P hP, secp256k1_zmultiples_eq_top P hP⟩

/-- Every additive subgroup of `Secp256k1.Subgroup` is either trivial (`⊥`) or the whole
subgroup (`⊤`). -/
theorem secp256k1_subgroup_dichotomy (H : AddSubgroup Secp256k1.Subgroup) :
    H = ⊥ ∨ H = ⊤ := by
  by_cases hbot : H = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ P ∈ H, P ≠ 0 := by
      by_contra hall
      apply hbot
      rw [AddSubgroup.eq_bot_iff_forall]
      intro P hPH
      by_contra hP0
      exact hall ⟨P, hPH, hP0⟩
    rcases hex with ⟨P, hPH, hP0⟩
    ext Q
    simp only [AddSubgroup.mem_top, iff_true]
    have hmem : Q ∈ AddSubgroup.zmultiples P := by
      rw [secp256k1_zmultiples_eq_top P hP0]
      exact AddSubgroup.mem_top Q
    rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨k, rfl⟩
    exact zsmul_mem hPH k

/-! ## 2. Hasse's bound and cofactor `h = 1` on `secp256k1` -/

/-- **Hasse's bound** over `ℤ` for a Weierstrass curve `W` over a prime field `ZMod q`:
`|#W(𝔽_q) - (q + 1)| ≤ 2√q`, written squarely without radicals as
`(#W(𝔽_q) - (q + 1))² ≤ 4q`. -/
def HasseBound {q : ℕ} [Fact q.Prime] (W : WeierstrassCurve (ZMod q))
    [Fintype W.toAffine.Point] : Prop :=
  ((Fintype.card W.toAffine.Point : ℤ) - (q + 1 : ℤ)) ^ 2 ≤ 4 * (q : ℤ)

/-- `Fintype` structure on the affine nonsingular points of any Weierstrass curve over `ZMod q`. -/
@[instance_reducible]
noncomputable def weierstrassPointFintype {q : ℕ} [Fact q.Prime]
    (W : WeierstrassCurve (ZMod q)) : Fintype W.toAffine.Point :=
  open Classical in
  letI : Fintype (WithZero {xy : ZMod q × ZMod q // W.toAffine.Nonsingular xy.1 xy.2}) :=
    inferInstanceAs (Fintype (Option {xy : ZMod q × ZMod q // W.toAffine.Nonsingular xy.1 xy.2}))
  Fintype.ofEquiv _ W.toAffine.nonsingularPointEquiv.symm


/-- Assuming Hasse's bound for `secp256k1`, the subgroup `⟨G⟩` has index (cofactor) `h = 1`
in the full curve group `secp256k1(𝔽_p)`. -/
theorem secp256k1_cofactor_one_of_hasse (hHasse : HasseBound Secp256k1.curve) :
    (AddSubgroup.zmultiples Secp256k1.G).index = 1 := by
  let H : AddSubgroup Secp256k1.affCurve.Point := AddSubgroup.zmultiples Secp256k1.G
  have hlag : H.index * Nat.card H = Nat.card Secp256k1.affCurve.Point :=
    AddSubgroup.index_mul_card H
  have hcardH : Nat.card H = Secp256k1.n :=
    (@Nat.card_eq_fintype_card Secp256k1.Subgroup Secp256k1.instFintypeSubgroup).trans
      Secp256k1.card_subgroup
  have hcardE : Nat.card Secp256k1.affCurve.Point = Fintype.card Secp256k1.affCurve.Point :=
    @Nat.card_eq_fintype_card Secp256k1.affCurve.Point inferInstance
  have hmul : H.index * Secp256k1.n = Fintype.card Secp256k1.affCurve.Point := by
    rw [← hcardH, ← hcardE]
    exact hlag
  have hpos : 0 < Fintype.card Secp256k1.affCurve.Point :=
    Fintype.card_pos_iff.mpr ⟨0⟩
  have hkne0 : H.index ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    omega
  have hklt2 : H.index < 2 := by
    by_contra hge
    have hk2 : 2 ≤ H.index := by omega
    have h1 : Secp256k1.p + 1 ≤ 2 * Secp256k1.n := by decide
    have h2 : 4 * Secp256k1.p < (2 * Secp256k1.n - (Secp256k1.p + 1)) ^ 2 := by decide
    have hkn : 2 * Secp256k1.n ≤ H.index * Secp256k1.n :=
      Nat.mul_le_mul_right Secp256k1.n hk2
    set a : ℤ := ((2 * Secp256k1.n - (Secp256k1.p + 1) : ℕ) : ℤ)
    set b : ℤ := (H.index : ℤ) * (Secp256k1.n : ℤ) - ((Secp256k1.p : ℤ) + 1)
    have ha0 : 0 ≤ a := Int.natCast_nonneg _
    have ha_eq : a = 2 * (Secp256k1.n : ℤ) - ((Secp256k1.p : ℤ) + 1) := by
      dsimp only [a]
      rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    have hkn_z : 2 * (Secp256k1.n : ℤ) ≤ (H.index : ℤ) * (Secp256k1.n : ℤ) := by
      have h : ((2 * Secp256k1.n : ℕ) : ℤ) ≤ ((H.index * Secp256k1.n : ℕ) : ℤ) :=
        Int.ofNat_le.mpr hkn
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
    have hab : a ≤ b := by
      dsimp only [b]
      rw [ha_eq]
      exact sub_le_sub_right hkn_z ((Secp256k1.p : ℤ) + 1)
    have hsq : a ^ 2 ≤ b ^ 2 := by
      have hdiff : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
      have hnonneg : 0 ≤ (b - a) * (b + a) :=
        mul_nonneg (sub_nonneg.mpr hab) (add_nonneg (le_trans ha0 hab) ha0)
      exact sub_nonneg.mp (hdiff ▸ hnonneg)
    have hlt : 4 * (Secp256k1.p : ℤ) < a ^ 2 := by
      have h : ((4 * Secp256k1.p : ℕ) : ℤ) <
          (((2 * Secp256k1.n - (Secp256k1.p + 1)) ^ 2 : ℕ) : ℤ) := Int.ofNat_lt.mpr h2
      simpa only [a, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
    have hHasse' : b ^ 2 ≤ 4 * (Secp256k1.p : ℤ) := by
      unfold HasseBound at hHasse
      change ((Fintype.card Secp256k1.affCurve.Point : ℤ) - ((Secp256k1.p : ℤ) + 1)) ^ 2 ≤
        4 * (Secp256k1.p : ℤ) at hHasse
      rw [← hmul, Nat.cast_mul] at hHasse
      exact hHasse
    exact not_lt_of_ge (le_trans hsq hHasse') hlt
  change H.index = 1
  omega

/-- Assuming Hasse's bound for `secp256k1`, the full curve group `E(𝔽_p)` (`affCurve.Point`,
all `n - 1` affine points plus `𝒪`) of `y² = x³ + 7 (mod p)` has cardinality exactly `Secp256k1.n`
(zero points outside `⟨G⟩`). -/
theorem secp256k1_card_eq_n_of_hasse (hHasse : HasseBound Secp256k1.curve) :
    Fintype.card Secp256k1.affCurve.Point = Secp256k1.n := by
  let H : AddSubgroup Secp256k1.affCurve.Point := AddSubgroup.zmultiples Secp256k1.G
  have hlag : H.index * Nat.card H = Nat.card Secp256k1.affCurve.Point :=
    AddSubgroup.index_mul_card H
  have hcardH : Nat.card H = Secp256k1.n :=
    (@Nat.card_eq_fintype_card Secp256k1.Subgroup Secp256k1.instFintypeSubgroup).trans
      Secp256k1.card_subgroup
  have hcardE : Nat.card Secp256k1.affCurve.Point = Fintype.card Secp256k1.affCurve.Point :=
    @Nat.card_eq_fintype_card Secp256k1.affCurve.Point inferInstance
  have hidx : H.index = 1 := secp256k1_cofactor_one_of_hasse hHasse
  rw [hidx, one_mul, hcardH, hcardE] at hlag
  exact hlag.symm

/-- Assuming Hasse's bound for `secp256k1`, Bitcoin's cyclic subgroup `⟨G⟩` equals the entire
group `⊤` of affine points on `y² = x³ + 7 (mod p)` (cofactor `h = 1`). -/
theorem secp256k1_subgroup_eq_top_of_hasse (hHasse : HasseBound Secp256k1.curve) :
    AddSubgroup.zmultiples Secp256k1.G = ⊤ :=
  AddSubgroup.index_eq_one.mp (secp256k1_cofactor_one_of_hasse hHasse)

/-- Equivalent point-wise statement of cofactor `h = 1`: assuming Hasse's bound for `secp256k1`,
every point `P` on `y² = x³ + 7 (mod p)` is a scalar multiple `x • G` for some `x : ZMod n`. -/
theorem secp256k1_every_point_in_subgroup_of_hasse (hHasse : HasseBound Secp256k1.curve)
    (P : Secp256k1.affCurve.Point) :
    ∃ x : ZMod Secp256k1.n, x.val • Secp256k1.G = P := by
  have hmem : P ∈ AddSubgroup.zmultiples Secp256k1.G := by
    rw [secp256k1_subgroup_eq_top_of_hasse hHasse]
    exact AddSubgroup.mem_top P
  obtain ⟨x, hx⟩ := Secp256k1.smul_gen_bijective.2 ⟨P, hmem⟩
  exact ⟨x, congrArg Subtype.val hx⟩

end Secp384k1Fortress.HasseEdge

namespace Secp384k1Fortress.HasseProof

open Secp384k1Fortress.Secp256k1
open Secp384k1Fortress.HasseEdge

/-! ## 1. Eisenstein integers `ℤ[ω]` (`ω² + ω + 1 = 0`) -/

/-- An Eisenstein integer `a + bω ∈ ℤ[ω]` where `ω² + ω + 1 = 0`. -/
@[ext]
structure Eisenstein where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

namespace Eisenstein

/-- Zero element `0 + 0ω`. -/
def zero : Eisenstein := ⟨0, 0⟩

/-- Multiplicative identity `1 + 0ω`. -/
def one : Eisenstein := ⟨1, 0⟩

/-- Primitive cube root of unity `ω = 0 + 1·ω`. -/
def ω : Eisenstein := ⟨0, 1⟩

/-- Addition in `ℤ[ω]`. -/
def add (z w : Eisenstein) : Eisenstein := ⟨z.a + w.a, z.b + w.b⟩

/-- Negation in `ℤ[ω]`. -/
def neg (z : Eisenstein) : Eisenstein := ⟨-z.a, -z.b⟩

/-- Subtraction in `ℤ[ω]`. -/
def sub (z w : Eisenstein) : Eisenstein := ⟨z.a - w.a, z.b - w.b⟩

/-- Multiplication in `ℤ[ω]`, using `ω² = -1 - ω`. -/
def mul (z w : Eisenstein) : Eisenstein :=
  ⟨z.a * w.a - z.b * w.b, z.a * w.b + z.b * w.a - z.b * w.b⟩

/-- Complex conjugation in `ℤ[ω]`: `conj (a + bω) = a + b(-1 - ω) = (a - b) - bω`. -/
def conj (z : Eisenstein) : Eisenstein := ⟨z.a - z.b, -z.b⟩

/-- Integer norm `N(a + bω) = a² - ab + b²`. -/
def norm (z : Eisenstein) : ℤ := z.a ^ 2 - z.a * z.b + z.b ^ 2

instance : Zero Eisenstein := ⟨zero⟩
instance : One Eisenstein := ⟨one⟩
instance : Add Eisenstein := ⟨add⟩
instance : Neg Eisenstein := ⟨neg⟩
instance : Sub Eisenstein := ⟨sub⟩
instance : Mul Eisenstein := ⟨mul⟩
instance : NatCast Eisenstein := ⟨fun n => ⟨(n : ℤ), 0⟩⟩
instance : IntCast Eisenstein := ⟨fun n => ⟨n, 0⟩⟩

@[simp] theorem zero_a : (0 : Eisenstein).a = 0 := rfl
@[simp] theorem zero_b : (0 : Eisenstein).b = 0 := rfl
@[simp] theorem one_a : (1 : Eisenstein).a = 1 := rfl
@[simp] theorem one_b : (1 : Eisenstein).b = 0 := rfl
@[simp] theorem ω_a : ω.a = 0 := rfl
@[simp] theorem ω_b : ω.b = 1 := rfl
@[simp] theorem add_a (z w : Eisenstein) : (z + w).a = z.a + w.a := rfl
@[simp] theorem add_b (z w : Eisenstein) : (z + w).b = z.b + w.b := rfl
@[simp] theorem neg_a (z : Eisenstein) : (-z).a = -z.a := rfl
@[simp] theorem neg_b (z : Eisenstein) : (-z).b = -z.b := rfl
@[simp] theorem sub_a (z w : Eisenstein) : (z - w).a = z.a - w.a := rfl
@[simp] theorem sub_b (z w : Eisenstein) : (z - w).b = z.b - w.b := rfl
@[simp] theorem mul_a (z w : Eisenstein) : (z * w).a = z.a * w.a - z.b * w.b := rfl
@[simp] theorem mul_b (z w : Eisenstein) : (z * w).b = z.a * w.b + z.b * w.a - z.b * w.b := rfl
@[simp] theorem conj_a (z : Eisenstein) : (conj z).a = z.a - z.b := rfl
@[simp] theorem conj_b (z : Eisenstein) : (conj z).b = -z.b := rfl
@[simp] theorem natCast_a (n : ℕ) : (n : Eisenstein).a = (n : ℤ) := rfl
@[simp] theorem natCast_b (n : ℕ) : (n : Eisenstein).b = 0 := rfl
@[simp] theorem intCast_a (n : ℤ) : (n : Eisenstein).a = n := rfl
@[simp] theorem intCast_b (n : ℤ) : (n : Eisenstein).b = 0 := rfl

instance : CommRing Eisenstein where
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp <;> ring
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by
    ext
    · simp; omega
    · simp

@[simp] theorem ofNat_a (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Eisenstein).a = (n : ℤ) := rfl
@[simp] theorem ofNat_b (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Eisenstein).b = 0 := rfl

theorem mk_zero_eq_intCast (n : ℤ) : (⟨n, 0⟩ : Eisenstein) = (n : Eisenstein) := rfl

theorem intCast_injective : Function.Injective (Int.cast : ℤ → Eisenstein) :=
  fun _ _ h => congrArg Eisenstein.a h

/-- Conjugation as a ring endomorphism of `ℤ[ω]`. -/
def conjHom : Eisenstein →+* Eisenstein where
  toFun := conj
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring

@[simp] theorem conjHom_apply (z : Eisenstein) : conjHom z = conj z := rfl
@[simp] theorem conj_zero : conj 0 = 0 := conjHom.map_zero
@[simp] theorem conj_one : conj 1 = 1 := conjHom.map_one
@[simp] theorem conj_add (z w : Eisenstein) : conj (z + w) = conj z + conj w := conjHom.map_add z w
@[simp] theorem conj_neg (z : Eisenstein) : conj (-z) = -conj z := conjHom.map_neg z
@[simp] theorem conj_sub (z w : Eisenstein) : conj (z - w) = conj z - conj w := conjHom.map_sub z w
@[simp] theorem conj_mul (z w : Eisenstein) : conj (z * w) = conj z * conj w := conjHom.map_mul z w
@[simp] theorem conj_pow (z : Eisenstein) (n : ℕ) : conj (z ^ n) = (conj z) ^ n := conjHom.map_pow z n
@[simp] theorem conj_natCast (n : ℕ) : conj (n : Eisenstein) = (n : Eisenstein) := map_natCast conjHom n
@[simp] theorem conj_intCast (n : ℤ) : conj (n : Eisenstein) = (n : Eisenstein) := map_intCast conjHom n

@[simp] theorem conj_conj (z : Eisenstein) : conj (conj z) = z := by
  ext <;> simp

theorem conj_sum {ι : Type*} (s : Finset ι) (f : ι → Eisenstein) :
    conj (∑ i ∈ s, f i) = ∑ i ∈ s, conj (f i) :=
  map_sum conjHom f s

theorem ω_sq : ω ^ 2 = ⟨-1, -1⟩ := by
  rw [sq]
  ext <;> simp

theorem ω_sq_add_ω_add_one : ω ^ 2 + ω + 1 = 0 := by
  rw [ω_sq]
  ext <;> simp

theorem ω_cube : ω ^ 3 = 1 := by
  calc ω ^ 3 = ω ^ 2 * ω := by ring
    _ = ⟨-1, -1⟩ * ω := by rw [ω_sq]
    _ = 1 := by ext <;> simp

theorem conj_ω : conj ω = ω ^ 2 := by
  rw [ω_sq]
  ext <;> simp

theorem ω_ne_one : ω ≠ 1 := by
  intro h
  have := congrArg Eisenstein.a h
  simp at this

theorem ω_sq_ne_one : ω ^ 2 ≠ 1 := by
  rw [ω_sq]
  intro h
  have := congrArg Eisenstein.a h
  simp at this

theorem neg_ω_ne_one : -ω ≠ 1 := by
  intro h
  have := congrArg Eisenstein.a h
  simp at this

theorem neg_one_ne_one : (-1 : Eisenstein) ≠ 1 := by
  intro h
  have := congrArg Eisenstein.a h
  simp at this

theorem ω_pow_mod_three (k : ℕ) : ω ^ k = ω ^ (k % 3) := by
  conv_lhs => rw [← Nat.div_add_mod k 3]
  rw [pow_add, pow_mul, ω_cube, one_pow, one_mul]

theorem neg_one_pow_mod_two (k : ℕ) : (-1 : Eisenstein) ^ k = (-1 : Eisenstein) ^ (k % 2) := by
  conv_lhs => rw [← Nat.div_add_mod k 2]
  rw [pow_add, pow_mul]
  have hsq : (-1 : Eisenstein) ^ 2 = 1 := by ring
  rw [hsq, one_pow, one_mul]

/-- `z * conj z = ⟨norm z, 0⟩`. -/
theorem mul_conj (z : Eisenstein) : z * conj z = ⟨norm z, 0⟩ := by
  ext <;> simp [norm] <;> ring

/-- `z * conj z = (norm z : Eisenstein)`. -/
theorem mul_conj_eq_intCast (z : Eisenstein) : z * conj z = (norm z : Eisenstein) :=
  mul_conj z

/-- `z + conj z = ⟨2 * z.a - z.b, 0⟩`. -/
theorem add_conj (z : Eisenstein) : z + conj z = ⟨2 * z.a - z.b, 0⟩ := by
  ext
  · simp; ring
  · simp

/-- `z + conj z = ((2 * z.a - z.b : ℤ) : Eisenstein)`. -/
theorem add_conj_eq_intCast (z : Eisenstein) : z + conj z = ((2 * z.a - z.b : ℤ) : Eisenstein) :=
  add_conj z

/-- Multiplicativity of the Eisenstein norm: `norm (z * w) = norm z * norm w`. -/
theorem norm_mul (z w : Eisenstein) : norm (z * w) = norm z * norm w := by
  simp only [norm, mul_a, mul_b]
  ring

@[simp] theorem norm_zero : norm 0 = 0 := by simp [norm]
@[simp] theorem norm_one : norm 1 = 1 := by simp [norm]
@[simp] theorem norm_neg_one : norm (-1) = 1 := by simp [norm]
@[simp] theorem norm_ω : norm ω = 1 := by simp [norm]

theorem four_mul_norm (z : Eisenstein) : 4 * norm z = (2 * z.a - z.b) ^ 2 + 3 * z.b ^ 2 := by
  simp only [norm]
  ring

/-- `norm z = 0 ↔ z = 0`. -/
theorem norm_eq_zero_iff (z : Eisenstein) : norm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h4 := four_mul_norm z
    rw [h, mul_zero] at h4
    have hsq1 : 0 ≤ (2 * z.a - z.b) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ z.b ^ 2 := sq_nonneg _
    have hb2 : z.b ^ 2 = 0 := by nlinarith
    have hb : z.b = 0 := sq_eq_zero_iff.mp hb2
    have ha2 : (2 * z.a - z.b) ^ 2 = 0 := by nlinarith
    have ha : 2 * z.a - z.b = 0 := sq_eq_zero_iff.mp ha2
    ext
    · simp; omega
    · simp [hb]
  · rintro rfl
    exact norm_zero

/-- Key trace inequality in `ℤ[ω]`: `(2a - b)² ≤ 4 · norm (a + bω)`. -/
theorem trace_sq_le_four_mul_norm (z : Eisenstein) : (2 * z.a - z.b) ^ 2 ≤ 4 * norm z := by
  have h4 := four_mul_norm z
  have hsq : 0 ≤ z.b ^ 2 := sq_nonneg _
  nlinarith

/-- Zero-divisor freedom (cancellation) in `ℤ[ω]`: `z ≠ 0 → w ≠ 0 → z * w ≠ 0`. -/
theorem mul_ne_zero {z w : Eisenstein} (hz : z ≠ 0) (hw : w ≠ 0) : z * w ≠ 0 := by
  intro hzw
  have hn : norm z * norm w = 0 := by
    rw [← norm_mul, hzw, norm_zero]
  rcases _root_.mul_eq_zero.mp hn with hzn | hwn
  · exact hz ((norm_eq_zero_iff z).mp hzn)
  · exact hw ((norm_eq_zero_iff w).mp hwn)

instance : NoZeroDivisors Eisenstein where
  eq_zero_or_eq_zero_of_mul_eq_zero {z w} hzw := by
    by_contra h
    push Not at h
    exact Eisenstein.mul_ne_zero h.1 h.2 hzw

end Eisenstein

/-! ## 2. Quadratic character `χ` and cubic character `ψ` on `ZMod p` (`p % 6 = 1`) -/

section Characters

variable {p : ℕ} [Fact p.Prime]

/-- Every prime `p ≡ 1 (mod 3)` automatically satisfies `p ≡ 1 (mod 6)`. -/
theorem prime_mod_six_eq_one_of_mod_three (hp : p % 3 = 1) : p % 6 = 1 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hodd
  · omega
  · omega

/-- A chosen cyclic generator of `(ZMod p)ˣ`. -/
noncomputable def primRoot (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ :=
  Classical.choose (IsCyclic.exists_generator (α := (ZMod p)ˣ))

private theorem primRoot_mem_zpowers (u : (ZMod p)ˣ) : u ∈ Subgroup.zpowers (primRoot p) :=
  Classical.choose_spec (IsCyclic.exists_generator (α := (ZMod p)ˣ)) u

private theorem orderOf_primRoot : orderOf (primRoot p) = p - 1 := by
  have h1 : orderOf (primRoot p) = Nat.card (ZMod p)ˣ :=
    orderOf_eq_card_of_forall_mem_zpowers primRoot_mem_zpowers
  rw [h1, Nat.card_eq_fintype_card, ZMod.card_units p]

theorem exists_primRoot_pow (u : (ZMod p)ˣ) : ∃ k : ℕ, primRoot p ^ k = u := by
  rcases Subgroup.mem_zpowers_iff.mp (primRoot_mem_zpowers u) with ⟨m, hm⟩
  set d : ℕ := orderOf (primRoot p)
  have hd_pos : 0 < d := orderOf_pos (primRoot p)
  have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  have hmod_nonneg : 0 ≤ m % (d : ℤ) := Int.emod_nonneg m hd_ne
  refine ⟨(m % (d : ℤ)).toNat, ?_⟩
  have hpow_d : (primRoot p) ^ (d : ℤ) = 1 := by
    rw [zpow_natCast]
    exact pow_orderOf_eq_one (primRoot p)
  have hEq : (primRoot p) ^ (m % (d : ℤ)) = (primRoot p) ^ m := by
    conv_rhs => rw [← Int.mul_ediv_add_emod m (d : ℤ)]
    rw [zpow_add, zpow_mul, hpow_d, one_zpow, one_mul]
  rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nonneg, hEq, hm]

/-- Discrete logarithm of `u ∈ (ZMod p)ˣ` with respect to `primRoot p`. -/
noncomputable def dlog (u : (ZMod p)ˣ) : ℕ :=
  Classical.choose (exists_primRoot_pow u)

private theorem primRoot_pow_dlog (u : (ZMod p)ˣ) : primRoot p ^ dlog u = u :=
  Classical.choose_spec (exists_primRoot_pow u)

private theorem dlog_primRoot_pow_modEq (k : ℕ) : dlog (primRoot p ^ k) ≡ k [MOD (p - 1)] := by
  rw [← orderOf_primRoot (p := p), ← pow_eq_pow_iff_modEq]
  exact primRoot_pow_dlog (primRoot p ^ k)

/-- Quadratic character `χ : ZMod p → ℤ[ω]`, mapping `0 ↦ 0` and `g^k ↦ (-1)^k`. -/
noncomputable def χ (x : ZMod p) : Eisenstein :=
  if hx : x = 0 then 0 else (-1 : Eisenstein) ^ dlog (Units.mk0 x hx)

/-- Cubic character `ψ : ZMod p → ℤ[ω]`, mapping `0 ↦ 0` and `g^k ↦ ω^(k % 3)`. -/
noncomputable def ψ (x : ZMod p) : Eisenstein :=
  if hx : x = 0 then 0 else Eisenstein.ω ^ (dlog (Units.mk0 x hx) % 3)

@[simp] theorem χ_zero : χ (0 : ZMod p) = 0 := by simp [χ]
@[simp] theorem ψ_zero : ψ (0 : ZMod p) = 0 := by simp [ψ]

theorem χ_primRoot_pow (hp6 : p % 6 = 1) (k : ℕ) :
    χ (((primRoot p ^ k : (ZMod p)ˣ) : ZMod p)) = (-1 : Eisenstein) ^ k := by
  have hne : (((primRoot p ^ k : (ZMod p)ˣ) : ZMod p)) ≠ 0 := Units.ne_zero _
  simp only [χ, hne, ↓reduceDIte]
  have hmk : Units.mk0 (((primRoot p ^ k : (ZMod p)ˣ) : ZMod p)) hne = primRoot p ^ k := by
    ext; rfl
  rw [hmk]
  have hmod : dlog (primRoot p ^ k) ≡ k [MOD (p - 1)] := dlog_primRoot_pow_modEq k
  have h2 : 2 ∣ p - 1 := by omega
  have hmod2 : dlog (primRoot p ^ k) ≡ k [MOD 2] := hmod.of_dvd h2
  rw [Eisenstein.neg_one_pow_mod_two, Eisenstein.neg_one_pow_mod_two k, hmod2]

theorem ψ_primRoot_pow (hp6 : p % 6 = 1) (k : ℕ) :
    ψ (((primRoot p ^ k : (ZMod p)ˣ) : ZMod p)) = Eisenstein.ω ^ k := by
  have hne : (((primRoot p ^ k : (ZMod p)ˣ) : ZMod p)) ≠ 0 := Units.ne_zero _
  simp only [ψ, hne, ↓reduceDIte]
  have hmk : Units.mk0 (((primRoot p ^ k : (ZMod p)ˣ) : ZMod p)) hne = primRoot p ^ k := by
    ext; rfl
  rw [hmk]
  have hmod : dlog (primRoot p ^ k) ≡ k [MOD (p - 1)] := dlog_primRoot_pow_modEq k
  have h3 : 3 ∣ p - 1 := by omega
  have hmod3 : dlog (primRoot p ^ k) ≡ k [MOD 3] := hmod.of_dvd h3
  rw [hmod3, ← Eisenstein.ω_pow_mod_three]

theorem χ_one (hp6 : p % 6 = 1) : χ (1 : ZMod p) = 1 := by
  have h := χ_primRoot_pow (p := p) hp6 0
  simpa using h

theorem ψ_one (hp6 : p % 6 = 1) : ψ (1 : ZMod p) = 1 := by
  have h := ψ_primRoot_pow (p := p) hp6 0
  simpa using h

theorem χ_mul (hp6 : p % 6 = 1) (x y : ZMod p) : χ (x * y) = χ x * χ y := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  obtain ⟨a, ha⟩ := exists_primRoot_pow (Units.mk0 x hx)
  obtain ⟨b, hb⟩ := exists_primRoot_pow (Units.mk0 y hy)
  have hxa : x = ((primRoot p ^ a : (ZMod p)ˣ) : ZMod p) := by
    rw [ha]; rfl
  have hyb : y = ((primRoot p ^ b : (ZMod p)ˣ) : ZMod p) := by
    rw [hb]; rfl
  have hxy : x * y = ((primRoot p ^ (a + b) : (ZMod p)ˣ) : ZMod p) := by
    rw [pow_add, Units.val_mul, ← hxa, ← hyb]
  rw [hxy, hxa, hyb, χ_primRoot_pow hp6, χ_primRoot_pow hp6, χ_primRoot_pow hp6, pow_add]

theorem ψ_mul (hp6 : p % 6 = 1) (x y : ZMod p) : ψ (x * y) = ψ x * ψ y := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  obtain ⟨a, ha⟩ := exists_primRoot_pow (Units.mk0 x hx)
  obtain ⟨b, hb⟩ := exists_primRoot_pow (Units.mk0 y hy)
  have hxa : x = ((primRoot p ^ a : (ZMod p)ˣ) : ZMod p) := by
    rw [ha]; rfl
  have hyb : y = ((primRoot p ^ b : (ZMod p)ˣ) : ZMod p) := by
    rw [hb]; rfl
  have hxy : x * y = ((primRoot p ^ (a + b) : (ZMod p)ˣ) : ZMod p) := by
    rw [pow_add, Units.val_mul, ← hxa, ← hyb]
  rw [hxy, hxa, hyb, ψ_primRoot_pow hp6, ψ_primRoot_pow hp6, ψ_primRoot_pow hp6, pow_add]

theorem conj_χ (x : ZMod p) : Eisenstein.conj (χ x) = χ x := by
  unfold χ
  split_ifs with hx
  · simp
  · rw [Eisenstein.conj_pow, Eisenstein.conj_neg, Eisenstein.conj_one]

theorem conj_ψ (x : ZMod p) : Eisenstein.conj (ψ x) = ψ x * ψ x := by
  unfold ψ
  split_ifs with hx
  · simp
  · rw [Eisenstein.conj_pow, Eisenstein.conj_ω, sq, mul_pow]

theorem χ_mul_self {x : ZMod p} (hx : x ≠ 0) : χ x * χ x = 1 := by
  simp only [χ, hx, ↓reduceDIte]
  rw [← mul_pow]
  have h : (-1 : Eisenstein) * (-1) = 1 := by ring
  rw [h, one_pow]

theorem ψ_cube {x : ZMod p} (hx : x ≠ 0) : ψ x ^ 3 = 1 := by
  simp only [ψ, hx, ↓reduceDIte]
  rw [← pow_mul, mul_comm, pow_mul, Eisenstein.ω_cube, one_pow]

theorem ψ_mul_conj {x : ZMod p} (hx : x ≠ 0) : ψ x * Eisenstein.conj (ψ x) = 1 := by
  rw [conj_ψ]
  have h : ψ x * (ψ x * ψ x) = ψ x ^ 3 := by ring
  rw [h, ψ_cube hx]

theorem norm_χ {x : ZMod p} (hx : x ≠ 0) : Eisenstein.norm (χ x) = 1 := by
  apply Eisenstein.intCast_injective
  rw [← Eisenstein.mul_conj_eq_intCast, conj_χ, χ_mul_self hx]
  rfl

theorem norm_ψ {x : ZMod p} (hx : x ≠ 0) : Eisenstein.norm (ψ x) = 1 := by
  apply Eisenstein.intCast_injective
  rw [← Eisenstein.mul_conj_eq_intCast, ψ_mul_conj hx]
  rfl

theorem χ_inv (hp6 : p % 6 = 1) {x : ZMod p} (hx : x ≠ 0) : χ x⁻¹ = χ x := by
  have h1 : χ x * χ x⁻¹ = 1 := by rw [← χ_mul hp6, mul_inv_cancel₀ hx, χ_one hp6]
  calc χ x⁻¹ = 1 * χ x⁻¹ := (one_mul _).symm
    _ = (χ x * χ x) * χ x⁻¹ := by rw [χ_mul_self hx]
    _ = χ x * (χ x * χ x⁻¹) := by ring
    _ = χ x * 1 := by rw [h1]
    _ = χ x := mul_one _

theorem ψ_inv (hp6 : p % 6 = 1) {x : ZMod p} (hx : x ≠ 0) : ψ x⁻¹ = Eisenstein.conj (ψ x) := by
  have h1 : ψ x * ψ x⁻¹ = 1 := by rw [← ψ_mul hp6, mul_inv_cancel₀ hx, ψ_one hp6]
  calc ψ x⁻¹ = 1 * ψ x⁻¹ := (one_mul _).symm
    _ = (Eisenstein.conj (ψ x) * ψ x) * ψ x⁻¹ := by
        rw [mul_comm (Eisenstein.conj (ψ x)), ψ_mul_conj hx]
    _ = Eisenstein.conj (ψ x) * (ψ x * ψ x⁻¹) := by ring
    _ = Eisenstein.conj (ψ x) * 1 := by rw [h1]
    _ = Eisenstein.conj (ψ x) := mul_one _

theorem χ_div (hp6 : p % 6 = 1) (x : ZMod p) {y : ZMod p} (hy : y ≠ 0) :
    χ (x / y) = χ x * χ y := by
  rw [div_eq_mul_inv, χ_mul hp6, χ_inv hp6 hy]

theorem ψ_div (hp6 : p % 6 = 1) (x : ZMod p) {y : ZMod p} (hy : y ≠ 0) :
    ψ (x / y) = ψ x * Eisenstein.conj (ψ y) := by
  rw [div_eq_mul_inv, ψ_mul hp6, ψ_inv hp6 hy]

theorem ψ_neg_one (hp6 : p % 6 = 1) : ψ (-1 : ZMod p) = 1 := by
  have hne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h3 : (-1 : ZMod p) = (-1 : ZMod p) * (-1 : ZMod p) * (-1 : ZMod p) := by ring
  calc ψ (-1 : ZMod p) = ψ ((-1 : ZMod p) * (-1 : ZMod p) * (-1 : ZMod p)) := by rw [← h3]
    _ = ψ (-1 : ZMod p) * ψ (-1 : ZMod p) * ψ (-1 : ZMod p) := by rw [ψ_mul hp6, ψ_mul hp6]
    _ = ψ (-1 : ZMod p) ^ 3 := by ring
    _ = 1 := ψ_cube hne

theorem ψ_neg (hp6 : p % 6 = 1) (x : ZMod p) : ψ (-x) = ψ x := by
  rw [show -x = (-1 : ZMod p) * x by ring, ψ_mul hp6, ψ_neg_one hp6, one_mul]

/-- General orthogonality lemma: any nontrivial multiplicative map `ZMod p → ℤ[ω]` sums to `0`. -/
private theorem sum_eq_zero_of_mul_nontriv (f : ZMod p → Eisenstein)
    (hmul : ∀ x y, f (x * y) = f x * f y)
    {c : ZMod p} (hc : c ≠ 0) (hfc : f c ≠ 1) :
    ∑ x : ZMod p, f x = 0 := by
  set S : Eisenstein := ∑ x : ZMod p, f x
  have hS : f c * S = S := by
    calc f c * S = ∑ x : ZMod p, f c * f x := Finset.mul_sum Finset.univ f (f c)
      _ = ∑ x : ZMod p, f (c * x) := by
        refine Finset.sum_congr rfl fun x _ => (hmul c x).symm
      _ = ∑ x : ZMod p, f x :=
        Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ (fun _ => rfl)
  have hzero : (f c - 1) * S = 0 := by
    calc (f c - 1) * S = f c * S - S := by ring
      _ = 0 := sub_eq_zero.mpr hS
  have hne : f c - 1 ≠ 0 := sub_ne_zero.mpr hfc
  rcases mul_eq_zero.mp hzero with h1 | h2
  · exact absurd h1 hne
  · exact h2

theorem sum_χ (hp6 : p % 6 = 1) : ∑ x : ZMod p, χ x = 0 := by
  refine sum_eq_zero_of_mul_nontriv χ (χ_mul hp6) (c := (primRoot p : ZMod p))
    (Units.ne_zero _) ?_
  have h := χ_primRoot_pow (p := p) hp6 1
  simp only [pow_one] at h
  rw [h]
  exact Eisenstein.neg_one_ne_one

theorem sum_ψ (hp6 : p % 6 = 1) : ∑ x : ZMod p, ψ x = 0 := by
  refine sum_eq_zero_of_mul_nontriv ψ (ψ_mul hp6) (c := (primRoot p : ZMod p))
    (Units.ne_zero _) ?_
  have h := ψ_primRoot_pow (p := p) hp6 1
  simp only [pow_one] at h
  rw [h]
  exact Eisenstein.ω_ne_one

theorem sum_ψ_mul_χ (hp6 : p % 6 = 1) : ∑ x : ZMod p, ψ x * χ x = 0 := by
  refine sum_eq_zero_of_mul_nontriv (fun x => ψ x * χ x)
    (fun x y => by rw [ψ_mul hp6, χ_mul hp6]; ring)
    (c := (primRoot p : ZMod p)) (Units.ne_zero _) ?_
  have h1 := ψ_primRoot_pow (p := p) hp6 1
  have h2 := χ_primRoot_pow (p := p) hp6 1
  simp only [pow_one] at h1 h2
  rw [h1, h2]
  have hneg : Eisenstein.ω * (-1 : Eisenstein) = -Eisenstein.ω := by ring
  rw [hneg]
  exact Eisenstein.neg_ω_ne_one

private theorem two_ne_zero_zmod (hp6 : p % 6 = 1) : (2 : ZMod p) ≠ 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private theorem three_ne_zero_zmod (hp6 : p % 6 = 1) : (3 : ZMod p) ≠ 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  intro h
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
  have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Exact square fiber count: `#{y ∈ 𝔽_p | y² = c} = 1 + χ(c)` in `ℤ[ω]`. -/
theorem card_sq_eq (hp6 : p % 6 = 1) (c : ZMod p) :
    ((Finset.univ.filter fun y : ZMod p => y ^ 2 = c).card : Eisenstein) = 1 + χ c := by
  by_cases hc : c = 0
  · subst hc
    have hfilt : (Finset.univ.filter fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y
      simp
    rw [hfilt, Finset.card_singleton, χ_zero, add_zero, Nat.cast_one]
  · obtain ⟨k, hk⟩ := exists_primRoot_pow (Units.mk0 c hc)
    have hck : c = ((primRoot p ^ k : (ZMod p)ˣ) : ZMod p) := by rw [hk]; rfl
    have hχc : χ c = (-1 : Eisenstein) ^ k := by rw [hck, χ_primRoot_pow hp6]
    by_cases hpar : k % 2 = 0
    · set m := k / 2
      have hkm : k = 2 * m := by omega
      have hχ1 : χ c = 1 := by
        rw [hχc, Eisenstein.neg_one_pow_mod_two, hpar, pow_zero]
      set r : ZMod p := ((primRoot p ^ m : (ZMod p)ˣ) : ZMod p)
      have hrne : r ≠ 0 := Units.ne_zero _
      have hr2 : r ^ 2 = c := by
        rw [hck, hkm]
        change (((primRoot p ^ m : (ZMod p)ˣ) : ZMod p)) ^ 2 =
          (((primRoot p ^ (2 * m) : (ZMod p)ˣ) : ZMod p))
        rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]
      have hne_neg : r ≠ -r := by
        intro heq
        have h2r : (2 : ZMod p) * r = 0 := by linear_combination heq
        rcases mul_eq_zero.mp h2r with h2 | hr0
        · exact two_ne_zero_zmod hp6 h2
        · exact hrne hr0
      have hfilt : (Finset.univ.filter fun y : ZMod p => y ^ 2 = c) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [← hr2]
        constructor
        · intro hy
          have h0 : (y - r) * (y + r) = 0 := by linear_combination hy
          rcases mul_eq_zero.mp h0 with h1 | h2
          · left; exact sub_eq_zero.mp h1
          · right; exact eq_neg_of_add_eq_zero_left h2
        · rintro (rfl | rfl) <;> ring
      rw [hfilt, Finset.card_pair hne_neg, hχ1, Nat.cast_ofNat]
      ring
    · have hpar1 : k % 2 = 1 := by omega
      have hχm1 : χ c = -1 := by
        rw [hχc, Eisenstein.neg_one_pow_mod_two, hpar1, pow_one]
      have hfilt : (Finset.univ.filter fun y : ZMod p => y ^ 2 = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ hy
        have hyne : y ≠ 0 := by
          intro h0; subst h0; simp at hy; exact hc hy.symm
        have h1 : χ c = 1 := by
          rw [← hy, sq, χ_mul hp6, χ_mul_self hyne]
        rw [hχm1] at h1
        exact Eisenstein.neg_one_ne_one h1
      rw [hfilt, Finset.card_empty, hχm1]
      ext <;> simp

/-- Exact cube fiber count: `#{x ∈ 𝔽_p | x³ = u} = 1 + ψ(u) + conj (ψ(u))` in `ℤ[ω]`. -/
theorem card_cube_eq (hp6 : p % 6 = 1) (u : ZMod p) :
    ((Finset.univ.filter fun x : ZMod p => x ^ 3 = u).card : Eisenstein) =
      1 + ψ u + Eisenstein.conj (ψ u) := by
  by_cases hu : u = 0
  · subst hu
    have hfilt : (Finset.univ.filter fun x : ZMod p => x ^ 3 = 0) = {0} := by
      ext x
      simp [pow_eq_zero_iff (by decide : 3 ≠ 0)]
    rw [hfilt, Finset.card_singleton, ψ_zero, Eisenstein.conj_zero, add_zero, add_zero, Nat.cast_one]
  · obtain ⟨k, hk⟩ := exists_primRoot_pow (Units.mk0 u hu)
    have huk : u = ((primRoot p ^ k : (ZMod p)ˣ) : ZMod p) := by rw [hk]; rfl
    have hψu : ψ u = Eisenstein.ω ^ k := by rw [huk, ψ_primRoot_pow hp6]
    have hmod_cases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod_cases with h0 | h1 | h2
    · have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      let m := k / 3
      have hkm : k = 3 * m := by dsimp only [m]; omega
      have hψ1 : ψ u = 1 := by
        rw [hψu, Eisenstein.ω_pow_mod_three, h0, pow_zero]
      -- Construct primitive cube root of unity `z = g^((p-1)/3)` in `ZMod p`.
      let q3 := (p - 1) / 3
      have hq3_mul : 3 * q3 = p - 1 := by dsimp only [q3]; omega
      have hq3_pos : 0 < q3 := by dsimp only [q3]; omega
      set ζ : (ZMod p)ˣ := primRoot p ^ q3
      set z : ZMod p := (ζ : ZMod p)
      have hz_cube : z ^ 3 = 1 := by
        change (((primRoot p ^ q3 : (ZMod p)ˣ) : ZMod p)) ^ 3 = 1
        rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, hq3_mul,
          ← orderOf_primRoot (p := p), pow_orderOf_eq_one, Units.val_one]
      have hz_ne_one : z ≠ 1 := by
        intro h
        have hζ1 : ζ = 1 := Units.ext h
        have hdvd : orderOf (primRoot p) ∣ q3 := orderOf_dvd_of_pow_eq_one hζ1
        rw [orderOf_primRoot] at hdvd
        have hle : p - 1 ≤ q3 := Nat.le_of_dvd hq3_pos hdvd
        omega
      have hz_ne_zero : z ≠ 0 := Units.ne_zero ζ
      have hz_sq_add : z ^ 2 + z + 1 = 0 := by
        have hfac : (z - 1) * (z ^ 2 + z + 1) = 0 := by linear_combination hz_cube
        rcases mul_eq_zero.mp hfac with hsub | hquad
        · exact absurd (sub_eq_zero.mp hsub) hz_ne_one
        · exact hquad
      have hz_sq_ne_one : z ^ 2 ≠ 1 := by
        intro h
        have h1' : z + 2 = 0 := by linear_combination hz_sq_add - h
        have h2' : z * z = 1 := by simpa [sq] using h
        have h3' : z = -2 := by linear_combination h1'
        rw [h3'] at h2'
        have h3z : (3 : ZMod p) = 0 := by linear_combination h2'
        exact three_ne_zero_zmod hp6 h3z
      have hz_ne_sq : z ≠ z ^ 2 := by
        intro h
        have hfac : z * (z - 1) = 0 := by linear_combination -h
        rcases mul_eq_zero.mp hfac with h0' | h1'
        · exact hz_ne_zero h0'
        · exact hz_ne_one (sub_eq_zero.mp h1')
      set r : ZMod p := ((primRoot p ^ m : (ZMod p)ˣ) : ZMod p)
      have hrne : r ≠ 0 := Units.ne_zero _
      have hr3 : r ^ 3 = u := by
        rw [huk, hkm]
        change (((primRoot p ^ m : (ZMod p)ˣ) : ZMod p)) ^ 3 =
          (((primRoot p ^ (3 * m) : (ZMod p)ˣ) : ZMod p))
        rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]
      have hfilt : (Finset.univ.filter fun x : ZMod p => x ^ 3 = u) = {r, z * r, z ^ 2 * r} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [← hr3]
        constructor
        · intro hx
          have hfac : (x - r) * ((x - z * r) * (x - z ^ 2 * r)) = 0 := by
            linear_combination hx - (x - r) * r * x * hz_sq_add + (x - r) * r ^ 2 * hz_cube
          rcases mul_eq_zero.mp hfac with ha | hbc
          · left; exact sub_eq_zero.mp ha
          · rcases mul_eq_zero.mp hbc with hb | hc'
            · right; left; exact sub_eq_zero.mp hb
            · right; right; exact sub_eq_zero.mp hc'
        · rintro (rfl | rfl | rfl)
          · rfl
          · calc (z * r) ^ 3 = z ^ 3 * r ^ 3 := by ring
              _ = r ^ 3 := by rw [hz_cube, one_mul]
          · calc (z ^ 2 * r) ^ 3 = (z ^ 3) ^ 2 * r ^ 3 := by ring
              _ = r ^ 3 := by rw [hz_cube, one_pow, one_mul]
      have hd1 : r ≠ z * r := fun h => hz_ne_one (mul_right_cancel₀ hrne (by linear_combination -h))
      have hd2 : r ≠ z ^ 2 * r := fun h => hz_sq_ne_one (mul_right_cancel₀ hrne (by linear_combination -h))
      have hd3 : z * r ≠ z ^ 2 * r := fun h => hz_ne_sq (mul_right_cancel₀ hrne h)
      have hcard : ({r, z * r, z ^ 2 * r} : Finset (ZMod p)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hd3]
        simp [hd1, hd2]
      rw [hfilt, hcard, hψ1, Eisenstein.conj_one, Nat.cast_ofNat]
      ring
    · have hψω : ψ u = Eisenstein.ω := by
        rw [hψu, Eisenstein.ω_pow_mod_three, h1, pow_one]
      have hfilt : (Finset.univ.filter fun x : ZMod p => x ^ 3 = u) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        have hxne : x ≠ 0 := by
          intro h0'; subst h0'; simp at hx; exact hu hx.symm
        have h1' : ψ u = 1 := by
          rw [← hx, show x ^ 3 = x * x * x by ring, ψ_mul hp6, ψ_mul hp6]
          have hpow : ψ x * ψ x * ψ x = ψ x ^ 3 := by ring
          rw [hpow, ψ_cube hxne]
        rw [hψω] at h1'
        exact Eisenstein.ω_ne_one h1'
      rw [hfilt, Finset.card_empty, hψω, Eisenstein.conj_ω]
      calc (0 : Eisenstein) = Eisenstein.ω ^ 2 + Eisenstein.ω + 1 :=
            Eisenstein.ω_sq_add_ω_add_one.symm
        _ = 1 + Eisenstein.ω + Eisenstein.ω ^ 2 := by ring
    · have hψω2 : ψ u = Eisenstein.ω ^ 2 := by
        rw [hψu, Eisenstein.ω_pow_mod_three, h2]
      have hfilt : (Finset.univ.filter fun x : ZMod p => x ^ 3 = u) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        have hxne : x ≠ 0 := by
          intro h0'; subst h0'; simp at hx; exact hu hx.symm
        have h1' : ψ u = 1 := by
          rw [← hx, show x ^ 3 = x * x * x by ring, ψ_mul hp6, ψ_mul hp6]
          have hpow : ψ x * ψ x * ψ x = ψ x ^ 3 := by ring
          rw [hpow, ψ_cube hxne]
        rw [hψω2] at h1'
        exact Eisenstein.ω_sq_ne_one h1'
      rw [hfilt, Finset.card_empty, hψω2, Eisenstein.conj_pow, Eisenstein.conj_ω]
      have hω4 : (Eisenstein.ω ^ 2) ^ 2 = Eisenstein.ω := by
        calc (Eisenstein.ω ^ 2) ^ 2 = Eisenstein.ω ^ 3 * Eisenstein.ω := by ring
          _ = Eisenstein.ω := by rw [Eisenstein.ω_cube, one_mul]
      rw [hω4]
      calc (0 : Eisenstein) = Eisenstein.ω ^ 2 + Eisenstein.ω + 1 :=
            Eisenstein.ω_sq_add_ω_add_one.symm
        _ = 1 + Eisenstein.ω ^ 2 + Eisenstein.ω := by ring

/-! ## 3. Exact Jacobi sum norm `J * conj J = p` -/

/-- The cubic-quadratic Jacobi sum `J(ψ, χ) = ∑ a ∈ 𝔽_p, ψ(a) · χ(1 - a) ∈ ℤ[ω]`. -/
noncomputable def jacobiSum (p : ℕ) [Fact p.Prime] : Eisenstein :=
  ∑ a : ZMod p, ψ a * χ (1 - a)

/-- Helper: for a map `f : ZMod p → ℤ[ω]` with `f 0 = 0`, `f 1 = 1`, and `∑ f = 0`,
summing over `S = Finset.univ \ {0, 1}` gives `-1`. -/
private theorem sum_sdiff_zero_one (f : ZMod p → Eisenstein)
    (h0 : f 0 = 0) (h1 : f 1 = 1) (hsum : ∑ x : ZMod p, f x = 0) :
    ∑ x ∈ (Finset.univ : Finset (ZMod p)) \ {0, 1}, f x = -1 := by
  have hsub : ({0, 1} : Finset (ZMod p)) ⊆ Finset.univ := Finset.subset_univ _
  have hsplit := Finset.sum_sdiff hsub (f := f)
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  rw [Finset.sum_pair h01, h0, h1, zero_add, hsum] at hsplit
  linear_combination hsplit

/-- Exact Jacobi sum norm identity `J * conj J = p` in `ℤ[ω]`. -/
theorem jacobiSum_mul_conj (hp6 : p % 6 = 1) :
    jacobiSum p * Eisenstein.conj (jacobiSum p) = (p : Eisenstein) := by
  set S : Finset (ZMod p) := Finset.univ \ {0, 1}
  have hmemS : ∀ x : ZMod p, x ∈ S ↔ x ≠ 0 ∧ x ≠ 1 := by
    intro x
    simp [S]
  -- Restrict `jacobiSum p` to `S`, since `a = 0` and `a = 1` contribute `0`.
  have hJ_S : jacobiSum p = ∑ a ∈ S, ψ a * χ (1 - a) := by
    unfold jacobiSum
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro a _ ha
    rw [hmemS] at ha
    push Not at ha
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have ha1 : a = 1 := ha ha0
      subst ha1; simp
  -- Expand `J * conj J` over `S × S`.
  have hprod :
      jacobiSum p * Eisenstein.conj (jacobiSum p) =
        ∑ ab ∈ S ×ˢ S, ψ (ab.1 / ab.2) * χ ((1 - ab.1) / (1 - ab.2)) := by
    rw [hJ_S, Eisenstein.conj_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ab hab => ?_
    rcases Finset.mem_product.mp hab with ⟨_, hbS⟩
    rcases (hmemS ab.2).mp hbS with ⟨hb0, hb1⟩
    have h1b : (1 : ZMod p) - ab.2 ≠ 0 := sub_ne_zero.mpr hb1.symm
    rw [Eisenstein.conj_mul, conj_χ, ψ_div hp6 ab.1 hb0, χ_div hp6 (1 - ab.1) h1b]
    ring
  -- Split `S × S` into diagonal `a = b` and off-diagonal `P = {(a, b) ∈ S × S | a ≠ b}`.
  set P : Finset (ZMod p × ZMod p) := (S ×ˢ S).filter (fun ab => ab.1 ≠ ab.2)
  set D : Finset (ZMod p × ZMod p) := (S ×ˢ S).filter (fun ab => ab.1 = ab.2)
  have hsplit :
      ∑ ab ∈ S ×ˢ S, ψ (ab.1 / ab.2) * χ ((1 - ab.1) / (1 - ab.2)) =
        (∑ ab ∈ D, ψ (ab.1 / ab.2) * χ ((1 - ab.1) / (1 - ab.2))) +
        (∑ ab ∈ P, ψ (ab.1 / ab.2) * χ ((1 - ab.1) / (1 - ab.2))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun ab => ab.1 = ab.2)]
  -- Evaluate the diagonal sum: `D.card = S.card = p - 2`.
  have hD_card : D.card = p - 2 := by
    have hbij : D.card = S.card := by
      refine Finset.card_nbij (fun ab => ab.1) ?_ ?_ ?_
      · intro ab hab
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
      · intro x hx y hy hxy
        dsimp only at hxy
        have hxeq := (Finset.mem_filter.mp hx).2
        have hyeq := (Finset.mem_filter.mp hy).2
        ext
        · exact hxy
        · rw [← hxeq, ← hyeq, hxy]
      · intro a ha
        exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
    rw [hbij]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
      Finset.card_pair zero_ne_one]
  have hD_sum :
      ∑ ab ∈ D, ψ (ab.1 / ab.2) * χ ((1 - ab.1) / (1 - ab.2)) = (p : Eisenstein) - 2 := by
    have hterm : ∀ ab ∈ D, ψ (ab.1 / ab.2) * χ ((1 - ab.1) / (1 - ab.2)) = 1 := by
      intro ab hab
      rcases Finset.mem_filter.mp hab with ⟨hprod_ab, heq⟩
      rcases (hmemS ab.2).mp (Finset.mem_product.mp hprod_ab).2 with ⟨hb0, hb1⟩
      have h1b : (1 : ZMod p) - ab.2 ≠ 0 := sub_ne_zero.mpr hb1.symm
      rw [heq, div_self hb0, div_self h1b, ψ_one hp6, χ_one hp6, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, hD_card]
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    rw [Nat.cast_sub hp2, Nat.cast_ofNat]
  -- Bijection on off-diagonal pairs `P`: `(a, b) ↦ (a / b, (1 - a) / (1 - b))`.
  have hP_bij :
      ∑ ab ∈ P, ψ (ab.1 / ab.2) * χ ((1 - ab.1) / (1 - ab.2)) =
        ∑ ts ∈ P, ψ ts.1 * χ ts.2 := by
    refine Finset.sum_nbij (fun ab => (ab.1 / ab.2, (1 - ab.1) / (1 - ab.2))) ?_ ?_ ?_ ?_
    · -- Maps `P` into `P`
      intro ab hab
      rcases Finset.mem_filter.mp hab with ⟨hprod_ab, hne⟩
      rcases Finset.mem_product.mp hprod_ab with ⟨haS, hbS⟩
      rcases (hmemS ab.1).mp haS with ⟨ha0, ha1⟩
      rcases (hmemS ab.2).mp hbS with ⟨hb0, hb1⟩
      have h1a : (1 : ZMod p) - ab.1 ≠ 0 := sub_ne_zero.mpr ha1.symm
      have h1b : (1 : ZMod p) - ab.2 ≠ 0 := sub_ne_zero.mpr hb1.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [hmemS]
        refine ⟨div_ne_zero ha0 hb0, ?_⟩
        intro h1
        exact hne ((div_eq_one_iff_eq hb0).mp h1)
      · rw [hmemS]
        refine ⟨div_ne_zero h1a h1b, ?_⟩
        intro h1
        have h1eq : 1 - ab.1 = 1 - ab.2 := (div_eq_one_iff_eq h1b).mp h1
        exact hne (by linear_combination -h1eq)
      · intro heq
        have hcross : ab.1 * (1 - ab.2) = (1 - ab.1) * ab.2 := by
          have hmul := congrArg (fun z => z * (ab.2 * (1 - ab.2))) heq
          field_simp [hb0, h1b] at hmul
          linear_combination hmul
        exact hne (by linear_combination hcross)
    · -- Injective on `P`
      intro x hx y hy hxy
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      rcases (hmemS x.2).mp (Finset.mem_product.mp hx'.1).2 with ⟨hx2_0, hx2_1⟩
      rcases (hmemS y.2).mp (Finset.mem_product.mp hy'.1).2 with ⟨hy2_0, hy2_1⟩
      have hx1b : (1 : ZMod p) - x.2 ≠ 0 := sub_ne_zero.mpr hx2_1.symm
      have hy1b : (1 : ZMod p) - y.2 ≠ 0 := sub_ne_zero.mpr hy2_1.symm
      have h1 : x.1 / x.2 = y.1 / y.2 := congrArg Prod.fst hxy
      have h2 : (1 - x.1) / (1 - x.2) = (1 - y.1) / (1 - y.2) := congrArg Prod.snd hxy
      have hx2_eq : x.2 = (1 - (1 - x.1) / (1 - x.2)) / (x.1 / x.2 - (1 - x.1) / (1 - x.2)) := by
        have hsub : x.1 - x.2 ≠ 0 := sub_ne_zero.mpr hx'.2
        have hnum : 1 - (1 - x.1) / (1 - x.2) = (x.1 - x.2) / (1 - x.2) := by
          field_simp [hx1b]; ring
        have hden : x.1 / x.2 - (1 - x.1) / (1 - x.2) = (x.1 - x.2) / (x.2 * (1 - x.2)) := by
          field_simp [hx2_0, hx1b]; ring
        rw [hnum, hden]
        field_simp [hx2_0, hx1b, hsub]
      have hy2_eq : y.2 = (1 - (1 - y.1) / (1 - y.2)) / (y.1 / y.2 - (1 - y.1) / (1 - y.2)) := by
        have hsub : y.1 - y.2 ≠ 0 := sub_ne_zero.mpr hy'.2
        have hnum : 1 - (1 - y.1) / (1 - y.2) = (y.1 - y.2) / (1 - y.2) := by
          field_simp [hy1b]; ring
        have hden : y.1 / y.2 - (1 - y.1) / (1 - y.2) = (y.1 - y.2) / (y.2 * (1 - y.2)) := by
          field_simp [hy2_0, hy1b]; ring
        rw [hnum, hden]
        field_simp [hy2_0, hy1b, hsub]
      have h2_eq : x.2 = y.2 := by rw [hx2_eq, hy2_eq, h1, h2]
      have h1_eq : x.1 = y.1 := by
        rw [h2_eq] at h1
        exact (div_left_inj₀ hy2_0).mp h1
      exact Prod.ext h1_eq h2_eq
    · -- Surjective onto `P` via `(t, s) ↦ (t * (1 - s) / (t - s), (1 - s) / (t - s))`
      intro ts hts
      rcases Finset.mem_filter.mp hts with ⟨hprod_ts, hts_ne⟩
      rcases Finset.mem_product.mp hprod_ts with ⟨htS, hsS⟩
      rcases (hmemS ts.1).mp htS with ⟨ht0, ht1⟩
      rcases (hmemS ts.2).mp hsS with ⟨hs0, hs1⟩
      have hts_sub : ts.1 - ts.2 ≠ 0 := sub_ne_zero.mpr hts_ne
      have h1s : (1 : ZMod p) - ts.2 ≠ 0 := sub_ne_zero.mpr hs1.symm
      have ht1' : ts.1 - 1 ≠ 0 := sub_ne_zero.mpr ht1
      set b : ZMod p := (1 - ts.2) / (ts.1 - ts.2)
      set a : ZMod p := ts.1 * (1 - ts.2) / (ts.1 - ts.2)
      have hb0 : b ≠ 0 := div_ne_zero h1s hts_sub
      have hb1 : b ≠ 1 := by
        intro h
        have heq : 1 - ts.2 = ts.1 - ts.2 := (div_eq_one_iff_eq hts_sub).mp h
        exact ht1 (by linear_combination -heq)
      have ha0 : a ≠ 0 := div_ne_zero (mul_ne_zero ht0 h1s) hts_sub
      have h1a_eq : 1 - a = ts.2 * (ts.1 - 1) / (ts.1 - ts.2) := by
        dsimp only [a]
        field_simp [hts_sub]
        ring
      have ha1 : a ≠ 1 := by
        intro h
        have h0 : 1 - a = 0 := by rw [h, sub_self]
        rw [h1a_eq] at h0
        exact div_ne_zero (mul_ne_zero hs0 ht1') hts_sub h0
      have hab_ne : a ≠ b := by
        intro h
        have hsub : a - b = (ts.1 - 1) * (1 - ts.2) / (ts.1 - ts.2) := by
          dsimp only [a, b]
          field_simp [hts_sub]
        rw [h, sub_self] at hsub
        exact div_ne_zero (mul_ne_zero ht1' h1s) hts_sub hsub.symm
      refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hmemS a).mpr ⟨ha0, ha1⟩,
        (hmemS b).mpr ⟨hb0, hb1⟩⟩, hab_ne⟩, ?_⟩
      have h1b_eq : 1 - b = (ts.1 - 1) / (ts.1 - ts.2) := by
        dsimp only [b]
        field_simp [hts_sub]
        ring
      ext
      · dsimp only [a, b]
        field_simp [hts_sub, h1s]
      · dsimp only
        rw [h1a_eq, h1b_eq]
        field_simp [hts_sub, ht1']
    · -- Summand agrees
      intro _ _; rfl
  -- Evaluate `∑ ts ∈ P, ψ ts.1 * χ ts.2 = (∑ S ψ) * (∑ S χ) - ∑ S (ψ * χ) = (-1)*(-1) - (-1) = 2`.
  have hP_sum : ∑ ts ∈ P, ψ ts.1 * χ ts.2 = 2 := by
    have hsplit2 :
        ∑ ts ∈ S ×ˢ S, ψ ts.1 * χ ts.2 =
          (∑ ts ∈ D, ψ ts.1 * χ ts.2) + (∑ ts ∈ P, ψ ts.1 * χ ts.2) := by
      rw [← Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun ts => ts.1 = ts.2)]
    have hS_prod : ∑ ts ∈ S ×ˢ S, ψ ts.1 * χ ts.2 = (∑ t ∈ S, ψ t) * (∑ s ∈ S, χ s) := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
    have hD_diag : ∑ ts ∈ D, ψ ts.1 * χ ts.2 = ∑ t ∈ S, ψ t * χ t := by
      refine Finset.sum_nbij (fun ts => ts.1) ?_ ?_ ?_ ?_
      · intro ts hts; exact (Finset.mem_product.mp (Finset.mem_filter.mp hts).1).1
      · intro x hx y hy hxy
        dsimp only at hxy
        have hxeq := (Finset.mem_filter.mp hx).2
        have hyeq := (Finset.mem_filter.mp hy).2
        ext
        · exact hxy
        · rw [← hxeq, ← hyeq, hxy]
      · intro t ht
        exact ⟨(t, t), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht, ht⟩, rfl⟩, rfl⟩
      · intro ts hts
        rw [(Finset.mem_filter.mp hts).2]
    have hsum_ψ_S : ∑ t ∈ S, ψ t = -1 :=
      sum_sdiff_zero_one ψ ψ_zero (ψ_one hp6) (sum_ψ hp6)
    have hsum_χ_S : ∑ s ∈ S, χ s = -1 :=
      sum_sdiff_zero_one χ χ_zero (χ_one hp6) (sum_χ hp6)
    have hsum_ψχ_S : ∑ t ∈ S, ψ t * χ t = -1 :=
      sum_sdiff_zero_one (fun x => ψ x * χ x) (by simp) (by rw [ψ_one hp6, χ_one hp6, mul_one])
        (sum_ψ_mul_χ hp6)
    rw [hS_prod, hD_diag, hsum_ψ_S, hsum_χ_S, hsum_ψχ_S] at hsplit2
    linear_combination -hsplit2
  rw [hprod, hsplit, hD_sum, hP_bij, hP_sum]
  ring

/-- The Eisenstein norm of the cubic-quadratic Jacobi sum is exactly `p`. -/
theorem norm_jacobiSum (hp6 : p % 6 = 1) :
    Eisenstein.norm (jacobiSum p) = (p : ℤ) := by
  apply Eisenstein.intCast_injective
  rw [← Eisenstein.mul_conj_eq_intCast, jacobiSum_mul_conj hp6]
  rfl

/-! ## 4. Exact point count and Hasse's bound for `y² = x³ + B` (`B ≠ 0`, `p ≡ 1 (mod 3)`) -/

/-- Exact character-sum formula for the affine solution count of `y² = x³ + B` (`B ≠ 0`). -/
theorem card_solutions_j0_eq (hp6 : p % 6 = 1) {B : ZMod p} (hB : B ≠ 0) :
    ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + B).card : Eisenstein) =
      (p : Eisenstein) + (ψ B * χ B * jacobiSum p) + Eisenstein.conj (ψ B * χ B * jacobiSum p) := by
  -- Step 1: Sum over `x`, counting `y` with `y² = x³ + B` via `card_sq_eq`.
  have h1 :
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + B).card =
        ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + B).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  have h2 :
      ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + B).card : Eisenstein) =
        (p : Eisenstein) + ∑ x : ZMod p, χ (x ^ 3 + B) := by
    rw [h1, Nat.cast_sum]
    have hterm : ∀ x : ZMod p,
        ((Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + B).card : Eisenstein) =
          1 + χ (x ^ 3 + B) := fun x => card_sq_eq hp6 (x ^ 3 + B)
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  -- Step 2: Reindex `∑ x, χ(x³ + B)` by fiber `u = x³`, using `card_cube_eq`.
  have h3 :
      ∑ x : ZMod p, χ (x ^ 3 + B) =
        ∑ u : ZMod p, (1 + ψ u + Eisenstein.conj (ψ u)) * χ (u + B) := by
    have hfib :
        ∑ u : ZMod p, ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 3 = u), χ (x ^ 3 + B) =
          ∑ x : ZMod p, χ (x ^ 3 + B) :=
      Finset.sum_fiberwise Finset.univ (fun x : ZMod p => x ^ 3) (fun x => χ (x ^ 3 + B))
    rw [← hfib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hconst :
        ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 3 = u), χ (x ^ 3 + B) =
          ((Finset.univ.filter fun x : ZMod p => x ^ 3 = u).card : Eisenstein) * χ (u + B) := by
      calc ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 3 = u), χ (x ^ 3 + B)
          = ∑ _x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 3 = u), χ (u + B) :=
            Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
        _ = ((Finset.univ.filter fun x : ZMod p => x ^ 3 = u).card : Eisenstein) * χ (u + B) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst, card_cube_eq hp6 u]
  -- Step 3: Split into three sums and evaluate each.
  have hsum1 : ∑ u : ZMod p, χ (u + B) = 0 := by
    calc ∑ u : ZMod p, χ (u + B) = ∑ v : ZMod p, χ v :=
          Fintype.sum_equiv (Equiv.addRight B) _ _ (fun _ => rfl)
      _ = 0 := sum_χ hp6
  have hsum2 : ∑ u : ZMod p, ψ u * χ (u + B) = ψ B * χ B * jacobiSum p := by
    have hnegB : -B ≠ 0 := neg_ne_zero.mpr hB
    calc ∑ u : ZMod p, ψ u * χ (u + B)
        = ∑ a : ZMod p, ψ (-B * a) * χ (-B * a + B) :=
          (Fintype.sum_equiv (Equiv.mulLeft₀ (-B) hnegB) _ _ (fun _ => rfl)).symm
      _ = ∑ a : ZMod p, (ψ B * χ B) * (ψ a * χ (1 - a)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have h1a : -B * a + B = B * (1 - a) := by ring
          rw [h1a, show -B * a = -(B * a) by ring, ψ_neg hp6, ψ_mul hp6, χ_mul hp6]
          ring
      _ = (ψ B * χ B) * ∑ a : ZMod p, ψ a * χ (1 - a) := (Finset.mul_sum _ _ _).symm
      _ = ψ B * χ B * jacobiSum p := rfl
  have hsum3 : ∑ u : ZMod p, Eisenstein.conj (ψ u) * χ (u + B) =
      Eisenstein.conj (ψ B * χ B * jacobiSum p) := by
    calc ∑ u : ZMod p, Eisenstein.conj (ψ u) * χ (u + B)
        = ∑ u : ZMod p, Eisenstein.conj (ψ u * χ (u + B)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Eisenstein.conj_mul, conj_χ]
      _ = Eisenstein.conj (∑ u : ZMod p, ψ u * χ (u + B)) := (Eisenstein.conj_sum _ _).symm
      _ = Eisenstein.conj (ψ B * χ B * jacobiSum p) := by rw [hsum2]
  rw [h2, h3]
  have hexp :
      ∑ u : ZMod p, (1 + ψ u + Eisenstein.conj (ψ u)) * χ (u + B) =
        (∑ u : ZMod p, χ (u + B)) + (∑ u : ZMod p, ψ u * χ (u + B)) +
          (∑ u : ZMod p, Eisenstein.conj (ψ u) * χ (u + B)) := by
    simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
  rw [hexp, hsum1, hsum2, hsum3, zero_add, add_assoc]

end Characters

/-- **Unconditional Hasse bound for every `j = 0` curve `y² = x³ + B` (`B ≠ 0`) over any prime
`p ≡ 1 (mod 3)`:** `(#E(𝔽_p) - (p + 1))² ≤ 4p`. -/
theorem hasse_bound_j0 {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1)
    (W : WeierstrassCurve (ZMod p))
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0)
    (ha₆ : W.a₆ ≠ 0) [Fintype W.toAffine.Point] :
    HasseBound W := by
  have hp6 : p % 6 = 1 := prime_mod_six_eq_one_of_mod_three hp
  set B : ZMod p := W.a₆
  -- Every point on `y² = x³ + B` is nonsingular when `B ≠ 0` and `p % 6 = 1`.
  have hns_iff : ∀ x y : ZMod p, W.toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 + B := by
    intro x y
    have heq : W.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + B := by
      rw [WeierstrassCurve.Affine.equation_iff]
      change y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ ↔ _
      rw [ha₁, ha₂, ha₃, ha₄]
      simp [B]
    rw [WeierstrassCurve.Affine.nonsingular_iff', heq]
    constructor
    · exact And.left
    · intro hxy
      refine ⟨hxy, ?_⟩
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨hX, hY⟩
      have hX' : -(3 : ZMod p) * x ^ 2 = 0 := by
        change W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 0 at hX
        rw [ha₁, ha₂, ha₄] at hX
        linear_combination hX
      have hY' : (2 : ZMod p) * y = 0 := by
        change 2 * y + W.a₁ * x + W.a₃ = 0 at hY
        rw [ha₁, ha₃] at hY
        linear_combination hY
      have hx0 : x = 0 := by
        have h3x : (3 : ZMod p) * x ^ 2 = 0 := by linear_combination -hX'
        rcases mul_eq_zero.mp h3x with h3 | hx2
        · exact absurd h3 (three_ne_zero_zmod hp6)
        · exact sq_eq_zero_iff.mp hx2
      have hy0 : y = 0 := by
        rcases mul_eq_zero.mp hY' with h2 | hy
        · exact absurd h2 (two_ne_zero_zmod hp6)
        · exact hy
      rw [hx0, hy0] at hxy
      simp at hxy
      exact ha₆ hxy.symm
  -- Relate `Fintype.card W.toAffine.Point` to the affine solution count `+ 1`.
  have hcard :
      Fintype.card W.toAffine.Point =
        (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + B).card + 1 := by
    let e : W.toAffine.Point ≃ Option {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + B} :=
      W.toAffine.nonsingularPointEquiv.trans
        (Equiv.optionCongr (Equiv.subtypeEquivRight fun xy => hns_iff xy.1 xy.2))
    calc Fintype.card W.toAffine.Point
        = Fintype.card (Option {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + B}) :=
          Fintype.card_congr e
      _ = Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + B} + 1 :=
          Fintype.card_option
      _ = (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + B).card + 1 := by
          rw [Fintype.card_subtype]
  -- Express `#E(𝔽_p) - (p + 1)` as `z + conj z = 2 z.a - z.b` for `z = ψ B * χ B * jacobiSum p`.
  set z : Eisenstein := ψ B * χ B * jacobiSum p
  have htrace_eq : ((((Fintype.card W.toAffine.Point : ℤ) - (p + 1 : ℤ)) : ℤ) : Eisenstein) =
      z + Eisenstein.conj z := by
    have hsol := card_solutions_j0_eq hp6 ha₆
    rw [hcard]
    push_cast
    rw [hsol]
    ring
  have hdiff : (Fintype.card W.toAffine.Point : ℤ) - (p + 1 : ℤ) = 2 * z.a - z.b := by
    apply Eisenstein.intCast_injective
    rw [htrace_eq, Eisenstein.add_conj_eq_intCast]
  have hnorm_z : Eisenstein.norm z = (p : ℤ) := by
    dsimp only [z]
    rw [Eisenstein.norm_mul, Eisenstein.norm_mul, norm_ψ ha₆, norm_χ ha₆, norm_jacobiSum hp6]
    ring
  unfold HasseBound
  rw [hdiff, ← hnorm_z]
  exact Eisenstein.trace_sq_le_four_mul_norm z

/-! ## 5. Unconditional `secp256k1` headlines (cofactor `h = 1`, `#E(𝔽_p) = n`, `⟨G⟩ = ⊤`) -/

/-- Unconditional Hasse bound for Bitcoin's `secp256k1` curve `y² = x³ + 7 (mod p)`. -/
theorem secp256k1_hasse_bound : HasseBound Secp256k1.curve := by
  have hp3 : Secp256k1.p % 3 = 1 := by decide
  have h7 : (7 : ZMod Secp256k1.p) ≠ 0 := by
    intro h
    have hdvd : Secp256k1.p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 Secp256k1.p).mp h
    have hle : Secp256k1.p ≤ 7 := Nat.le_of_dvd (by decide) hdvd
    have hgt : 7 < Secp256k1.p := by decide
    omega
  exact hasse_bound_j0 hp3 Secp256k1.curve rfl rfl rfl rfl h7

/-- **Unconditional cofactor `h = 1` on `secp256k1`:** Bitcoin's subgroup `⟨G⟩` has index `1`
in the full curve group `E(𝔽_p)` (`affCurve.Point`, all `n - 1` affine points plus `𝒪`) of
`y² = x³ + 7 (mod p)`. -/
theorem secp256k1_cofactor_one : (AddSubgroup.zmultiples Secp256k1.G).index = 1 :=
  secp256k1_cofactor_one_of_hasse secp256k1_hasse_bound

/-- **Unconditional group order of `secp256k1`:** `#E(𝔽_p) = Secp256k1.n`. -/
theorem secp256k1_card_eq_n : Fintype.card Secp256k1.affCurve.Point = Secp256k1.n :=
  secp256k1_card_eq_n_of_hasse secp256k1_hasse_bound

/-- **Unconditional completeness of Bitcoin's subgroup:** `AddSubgroup.zmultiples G = ⊤`. -/
theorem secp256k1_subgroup_eq_top : AddSubgroup.zmultiples Secp256k1.G = ⊤ :=
  secp256k1_subgroup_eq_top_of_hasse secp256k1_hasse_bound

/-- **Unconditional point-wise generation:** every point `P ∈ E(𝔽_p)` (including `𝒪`) on
`secp256k1` is `x • G` for some `x : ZMod n`. -/
theorem secp256k1_every_point_in_subgroup (P : Secp256k1.affCurve.Point) :
    ∃ x : ZMod Secp256k1.n, x.val • Secp256k1.G = P :=
  secp256k1_every_point_in_subgroup_of_hasse secp256k1_hasse_bound P

end Secp384k1Fortress.HasseProof
