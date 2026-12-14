module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

@[expose] public section
namespace RhoFloor.Track66
open Matrix Finset
open scoped Matrix
noncomputable section

abbrev Vec (ι : Type) := ι → ℚ
abbrev Mat (ι : Type) := Matrix ι ι ℚ

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R A B : Mat ι}

def cross (a b : Vec ι) := vecMulVec a b + vecMulVec b a
def cov (a b : Vec ι) := vecMulVec a a + vecMulVec b b
def reg {J : Type} [Fintype J] (a b : J → Vec ι) : Mat ι := 1 + ∑ i, cov (a i) (b i)
def phi (D R : Mat ι) : ℚ := (D * R⁻¹).trace

omit [DecidableEq ι] in
theorem qnn (h : R.PosSemidef) (x : Vec ι) : 0 ≤ x ⬝ᵥ R *ᵥ x := by
  simpa using h.dotProduct_mulVec_nonneg x

omit [DecidableEq ι] in
theorem qpos (h : R.PosDef) {x : Vec ι} (hx : x ≠ 0) : 0 < x ⬝ᵥ R *ᵥ x := by
  simpa using h.dotProduct_mulVec_pos hx

theorem solve (h : R.PosDef) (x : Vec ι) : R *ᵥ R⁻¹ *ᵥ x = x := by
  rw [mulVec_mulVec, mul_nonsing_inv R ((isUnit_iff_isUnit_det _).mp h.isUnit), one_mulVec]

omit [DecidableEq ι] in
theorem move (h : R.IsHermitian) (x y : Vec ι) :
    (R *ᵥ x) ⬝ᵥ y = x ⬝ᵥ R *ᵥ y := by
  rw [dotProduct_comm, h.isSymm.dotProduct_mulVec_comm]

omit [DecidableEq ι] in
theorem cross_mv (a b x : Vec ι) : cross a b *ᵥ x = (b ⬝ᵥ x) • a + (a ⬝ᵥ x) • b := by
  simp only [cross, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul]

omit [Fintype ι] [DecidableEq ι] in
theorem cross_symm (a b : Vec ι) : (cross a b).IsHermitian := by
  simp [IsHermitian, cross, conjTranspose_eq_transpose_of_trivial, add_comm]

omit [DecidableEq ι] in
theorem cov_q (a b x : Vec ι) :
    x ⬝ᵥ cov a b *ᵥ x = (a ⬝ᵥ x)^2 + (b ⬝ᵥ x)^2 := by
  simp only [cov, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul, add_dotProduct,
    smul_dotProduct, smul_eq_mul, dotProduct_comm x, sq]

omit [DecidableEq ι] in
theorem cov_trace (A : Mat ι) (a b : Vec ι) :
    (A * cov a b).trace = a ⬝ᵥ A *ᵥ a + b ⬝ᵥ A *ᵥ b := by
  rw [cov, mul_add, mul_vecMulVec, mul_vecMulVec, trace_add, trace_vecMulVec,
    trace_vecMulVec, dotProduct_comm a, dotProduct_comm b]

omit [Fintype ι] in
theorem regularized_cov_posDef {J : Type} [Fintype J] (a b : J → Vec ι) :
    (reg a b).PosDef := by
  apply PosDef.one.add_posSemidef
  apply posSemidef_sum
  intro i _
  simpa [cov] using (posSemidef_vecMulVec_self_star (a i)).add
    (posSemidef_vecMulVec_self_star (b i))

omit [DecidableEq ι] in
theorem gram_cs (h : R.PosDef) (x y : Vec ι) :
    (x ⬝ᵥ R *ᵥ y)^2 ≤ (x ⬝ᵥ R *ᵥ x) * (y ⬝ᵥ R *ᵥ y) := by
  by_cases hx : x = 0
  · simp [hx]
  apply le_of_mul_le_mul_left _ (qpos h hx)
  have hu := qnn h.posSemidef ((x ⬝ᵥ R *ᵥ x) • y - (x ⬝ᵥ R *ᵥ y) • x)
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, h.1.isSymm.dotProduct_mulVec_comm (x := y) (y := x)] at hu
  linarith only [hu]

theorem inverse_cs (h : R.PosDef) (a x : Vec ι) :
    (a ⬝ᵥ x)^2 ≤ (a ⬝ᵥ R⁻¹ *ᵥ a) * (x ⬝ᵥ R *ᵥ x) := by
  have hh := gram_cs h x (R⁻¹ *ᵥ a)
  rw [solve h, dotProduct_comm x a, dotProduct_comm _ a, mul_comm] at hh
  exact hh

theorem res_variational (h : R.PosDef) (v x : Vec ι) :
    2 * (v ⬝ᵥ x) - x ⬝ᵥ R *ᵥ x ≤ v ⬝ᵥ R⁻¹ *ᵥ v := by
  have ht := qnn h.posSemidef (x - R⁻¹ *ᵥ v)
  rw [mulVec_sub, solve h, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    h.1.isSymm.dotProduct_mulVec_comm (x := R⁻¹ *ᵥ v) (y := x), solve h,
    dotProduct_comm x v, dotProduct_comm _ v] at ht
  linarith only [ht]

/-- Positivity via the change of variable x ↦ x - (bᵀx)Q a. -/
theorem downdate_pd (h : R.PosDef) (a b : Vec ι)
    (hd : (a ⬝ᵥ R⁻¹ *ᵥ a) * (b ⬝ᵥ R⁻¹ *ᵥ b) < (1 - a ⬝ᵥ R⁻¹ *ᵥ b)^2) :
    (R - cross a b).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨h.1.sub (cross_symm a b), fun x hx => ?_⟩
  rw [star_trivial, sub_mulVec, cross_mv, dotProduct_sub, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm x a,
    dotProduct_comm x b]
  by_cases hb : b ⬝ᵥ x = 0
  · simpa [hb] using qpos h hx
  have bp := qpos h.inv (show b ≠ 0 by rintro rfl; simp at hb)
  have hc := inverse_cs h b (x - (b ⬝ᵥ x) • R⁻¹ *ᵥ a)
  simp only [mulVec_sub, mulVec_smul, solve h, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul,
    h.inv.1.isSymm.dotProduct_mulVec_comm (x := b) (y := a),
    h.1.isSymm.dotProduct_mulVec_comm (x := R⁻¹ *ᵥ a) (y := x),
    dotProduct_comm x a, dotProduct_comm (R⁻¹ *ᵥ a) a] at hc
  apply pos_of_mul_pos_left _ bp.le
  linarith only [hc, mul_lt_mul_of_pos_right hd (sq_pos_of_ne_zero hb)]


def det2 (R : Mat ι) (a b : Vec ι) :=
  (1 - a ⬝ᵥ R⁻¹ *ᵥ b)^2 - (a ⬝ᵥ R⁻¹ *ᵥ a) * (b ⬝ᵥ R⁻¹ *ᵥ b)

def numerator (R : Mat ι) (a b : Vec ι) :=
  (1 - a ⬝ᵥ R⁻¹ *ᵥ b) • (R⁻¹ *ᵥ b) + (b ⬝ᵥ R⁻¹ *ᵥ b) • (R⁻¹ *ᵥ a)

theorem pivot_eq (h : R.PosDef) (a b : Vec ι) :
    (R - cross a b) *ᵥ numerator R a b = det2 R a b • b := by
  rw [sub_mulVec, cross_mv]
  simp only [numerator, det2, mulVec_add, mulVec_smul, solve h, dotProduct_add,
    dotProduct_smul, smul_eq_mul, h.inv.1.isSymm.dotProduct_mulVec_comm (x := b) (y := a)]
  module

theorem pd_iff_det2 (h : R.PosDef) (a b : Vec ι) :
    (R - cross a b).PosDef ↔ 0 < det2 R a b := by
  refine ⟨fun hp => ?_, fun hd => downdate_pd h a b (sub_pos.mp hd)⟩
  by_cases hb : b = 0
  · simp [hb, det2]
  have bp := qpos h.inv hb
  have he : b ⬝ᵥ numerator R a b = b ⬝ᵥ R⁻¹ *ᵥ b := by
    rw [numerator, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      h.inv.1.isSymm.dotProduct_mulVec_comm (x := b) (y := a)]
    ring
  have hn : numerator R a b ≠ 0 := by
    intro hz
    rw [hz, dotProduct_zero] at he
    exact bp.ne he
  have ht := qpos hp hn
  rw [pivot_eq h, dotProduct_smul, smul_eq_mul, dotProduct_comm, he] at ht
  exact pos_of_mul_pos_left ht bp.le

omit [Fintype ι] [DecidableEq ι] in
theorem signed_cross (s : ℚ) (a b : Vec ι) : cross a (s • b) = s • cross a b := by
  ext i j
  simp [cross, vecMulVec]
  ring

theorem rank2_posDef_iff (h : R.PosDef) (a b : Vec ι) {s : ℚ} (hs : s^2 = 1) :
    (R - s • cross a b).PosDef ↔
      0 < 1 - s * (a ⬝ᵥ R⁻¹ *ᵥ b) ∧
      (a ⬝ᵥ R⁻¹ *ᵥ a) * (b ⬝ᵥ R⁻¹ *ᵥ b) < (1 - s * (a ⬝ᵥ R⁻¹ *ᵥ b))^2 := by
  rw [← signed_cross, pd_iff_det2 h, det2, mulVec_smul, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc s s, ← sq, hs, one_mul, sub_pos]
  refine ⟨fun hd => ⟨?_, hd⟩, And.right⟩
  have hc := gram_cs h.inv a b
  have he : (s * (a ⬝ᵥ R⁻¹ *ᵥ b))^2 = (a ⬝ᵥ R⁻¹ *ᵥ b)^2 := by rw [mul_pow, hs, one_mul]
  linarith only [he, hc, hd]

omit [DecidableEq ι] in
theorem trace_outer (D P : Mat ι) (hp : P.IsHermitian) (a b : Vec ι) :
    (D * vecMulVec a b * P).trace = P *ᵥ b ⬝ᵥ D *ᵥ a := by
  rw [mul_vecMulVec, vecMulVec_mul, trace_vecMulVec, ← mulVec_transpose, hp.isSymm.eq,
    dotProduct_comm]

theorem woodbury_core (h : R.PosDef) (hD : A.IsHermitian) (a b : Vec ι)
    (hp : (R - cross a b).PosDef) :
    let W := R⁻¹ * A * R⁻¹
    (phi A (R - cross a b) - phi A R) * det2 R a b =
      (b ⬝ᵥ R⁻¹ *ᵥ b) * (a ⬝ᵥ W *ᵥ a) +
      2 * (1 - a ⬝ᵥ R⁻¹ *ᵥ b) * (a ⬝ᵥ W *ᵥ b) +
      (a ⬝ᵥ R⁻¹ *ᵥ a) * (b ⬝ᵥ W *ᵥ b) := by
  intro W
  let P := (R - cross a b)⁻¹
  have hid : P - R⁻¹ = R⁻¹ * cross a b * P := by
    have eq := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hp.isUnit)
    have hh := congrArg (fun X => R⁻¹ * X) eq
    rw [sub_mul, mul_sub, ← mul_assoc, nonsing_inv_mul R ((isUnit_iff_isUnit_det _).mp h.isUnit),
      one_mul, ← mul_assoc, mul_one] at hh
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hh).trans (add_comm _ _))
  have ha : det2 R a b • (P *ᵥ a) = numerator R b a := by
    apply hp.mulVec_injective
    rw [mulVec_smul, show (R - cross a b) *ᵥ P *ᵥ a = a from solve hp _,
      show cross a b = cross b a by simp [cross, add_comm], pivot_eq h]
    simp only [det2, h.inv.1.isSymm.dotProduct_mulVec_comm (x := b) (y := a), mul_comm]
  have hb : det2 R a b • (P *ᵥ b) = numerator R a b := by
    apply hp.mulVec_injective
    rw [mulVec_smul, show (R - cross a b) *ᵥ P *ᵥ b = b from solve hp _, pivot_eq h]
  change ((A * P).trace - (A * R⁻¹).trace) * _ = _
  rw [← trace_sub, ← mul_sub, hid, ← mul_assoc, ← mul_assoc, cross, mul_add, add_mul,
    trace_add, trace_outer _ P hp.inv.1, trace_outer _ P hp.inv.1, mul_comm, mul_add,
    ← smul_eq_mul (det2 R a b), ← smul_dotProduct, hb, ← smul_eq_mul (det2 R a b), ← smul_dotProduct, ha]
  simp only [numerator, add_dotProduct, smul_dotProduct, smul_eq_mul, W,
    ← mulVec_mulVec, move h.inv.1, h.inv.1.isSymm.dotProduct_mulVec_comm (x := b) (y := a)]
  have he : b ⬝ᵥ R⁻¹ *ᵥ A *ᵥ R⁻¹ *ᵥ a = a ⬝ᵥ R⁻¹ *ᵥ A *ᵥ R⁻¹ *ᵥ b := by
    rw [← move h.inv.1, hD.isSymm.dotProduct_mulVec_comm, move h.inv.1]
  rw [he]
  ring


theorem rank2_woodbury_resolvent_eq (h : R.PosDef) (hD : A.IsHermitian) (a b : Vec ι)
    {s : ℚ} (hs : s^2 = 1) (hp : (R - s • cross a b).PosDef) :
    let W := R⁻¹ * A * R⁻¹
    phi A (R - s • cross a b) = phi A R +
      ((b ⬝ᵥ R⁻¹ *ᵥ b) * (a ⬝ᵥ W *ᵥ a) +
      2 * (s - a ⬝ᵥ R⁻¹ *ᵥ b) * (a ⬝ᵥ W *ᵥ b) +
      (a ⬝ᵥ R⁻¹ *ᵥ a) * (b ⬝ᵥ W *ᵥ b)) /
      ((1 - s * (a ⬝ᵥ R⁻¹ *ᵥ b))^2 - (a ⬝ᵥ R⁻¹ *ᵥ a) * (b ⬝ᵥ R⁻¹ *ᵥ b)) := by
  intro W
  have hd := sub_pos.mpr ((rank2_posDef_iff h a b hs).mp hp).2
  rw [add_comm, ← sub_eq_iff_eq_add, eq_div_iff hd.ne', ← signed_cross]
  rw [← signed_cross] at hp
  have hh := woodbury_core h hD a (s • b) hp
  dsimp only at hh
  simp only [det2, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    ← mul_assoc s s, ← sq s, hs, one_mul] at hh
  unfold W
  rw [hh]
  ring_nf
  rw [hs]
  ring

omit [DecidableEq ι] in
theorem signedRank2_traceAvg_cauchySchwarz_le (hA : A.PosDef) (hB : B.PosDef)
    (a b : Vec ι) : (A * cross a b * B * cross a b).trace ≤
      (A * cov a b).trace * (B * cov a b).trace := by
  have hm := mul_le_mul (gram_cs hA a b) (gram_cs hB a b) (sq_nonneg _)
    (mul_nonneg (qnn hA.posSemidef _) (qnn hA.posSemidef _))
  have he : 2 * (a ⬝ᵥ A *ᵥ b) * (a ⬝ᵥ B *ᵥ b) ≤
      (a ⬝ᵥ A *ᵥ a) * (a ⬝ᵥ B *ᵥ a) + (b ⬝ᵥ A *ᵥ b) * (b ⬝ᵥ B *ᵥ b) := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg (qnn hA.posSemidef _) (qnn hB.posSemidef _))
      (mul_nonneg (qnn hA.posSemidef _) (qnn hB.posSemidef _)))
    linarith only [hm, sq_nonneg ((a ⬝ᵥ A *ᵥ a) * (a ⬝ᵥ B *ᵥ a) -
      (b ⬝ᵥ A *ᵥ b) * (b ⬝ᵥ B *ᵥ b))]
  rw [cov_trace, cov_trace, cross, mul_add A, add_mul, add_mul, mul_add, mul_add]
  simp only [trace_add, mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, op_smul_eq_smul, trace_vecMulVec,
    smul_dotProduct, smul_eq_mul, ← mulVec_transpose, hB.1.isSymm.eq, move hA.1, move hB.1,
    hA.1.isSymm.dotProduct_mulVec_comm (x := b) (y := a),
    hB.1.isSymm.dotProduct_mulVec_comm (x := b) (y := a)]
  linarith only [he]
