module

public import RhoFloor.Secp256k1
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fintype.Option

/-!
# Haystack-Shrinking Algebra Edges on Bitcoin's `secp256k1`

This module formalizes two concrete algebraic edges on Bitcoin's `secp256k1` curve
(`y² = x³ + 7` over `𝔽_p`), ruling out subgroup-reduction attacks:

1. **Unconditional small-subgroup immunity inside `⟨G⟩`** (`secp256k1_no_small_subgroups`,
   `secp256k1_subgroup_dichotomy`, zero extra hypotheses):
   Every nonzero point `P : Secp256k1.Subgroup` has exact additive order `n` and generates the
   entire subgroup `AddSubgroup.zmultiples P = ⊤`. Consequently, the only subgroups of `⟨G⟩` are
   `⊥` and `⊤`, formally ruling out small-subgroup confinement and Pohlig–Hellman decomposition
   inside `⟨G⟩`.
2. **Cofactor `h = 1` from Hasse's bound** (`HasseBound`, `secp256k1_cofactor_one_of_hasse`,
   `secp256k1_card_eq_n_of_hasse`, `secp256k1_subgroup_eq_top_of_hasse`):
   Assuming Hasse's bound `(#E(𝔽_p) - (p + 1))² ≤ 4p` for `Secp256k1.curve`, Lagrange's theorem
   forces `#E(𝔽_p) = k · n` with `k = 1`, proving that Bitcoin's subgroup `⟨G⟩` has cofactor
   `h = 1` and equals the entire curve group `E(𝔽_p)` (all `n - 1` affine points plus `𝒪`) on
   `y² = x³ + 7 (mod p)`.
-/

@[expose] public section

namespace RhoFloor.HasseEdge

open RhoFloor.Secp256k1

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

/-- `Fintype` instance for all affine points on Bitcoin's `secp256k1` curve `y² = x³ + 7 (mod p)`,
derived via `WeierstrassCurve.Affine.pointEquiv`. -/
noncomputable instance instFintypeSecp256k1Point : Fintype Secp256k1.affCurve.Point :=
  open Classical in
  letI : Fintype (WithZero {xy : ZMod Secp256k1.p × ZMod Secp256k1.p //
      Secp256k1.affCurve.Equation xy.1 xy.2}) :=
    inferInstanceAs (Fintype (Option {xy : ZMod Secp256k1.p × ZMod Secp256k1.p //
      Secp256k1.affCurve.Equation xy.1 xy.2}))
  Fintype.ofEquiv _ (WeierstrassCurve.Affine.pointEquiv Secp256k1.affCurve).symm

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
    @Nat.card_eq_fintype_card Secp256k1.affCurve.Point instFintypeSecp256k1Point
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
    @Nat.card_eq_fintype_card Secp256k1.affCurve.Point instFintypeSecp256k1Point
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

end RhoFloor.HasseEdge
