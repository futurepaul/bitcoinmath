module

public import RhoFloor.Frontier.Track73Gershgorin

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S B E D : Mat ι} {c : ℚ}

omit [DecidableEq ι] in
theorem polarized (hb : B.PosSemidef) (he : E.IsHermitian)
    (hm : (B-E).PosSemidef) (hp : (B+E).PosSemidef) : Major B E := by
  refine ⟨hb, he, fun x y => ?_⟩
  have h := qnn hm (x+y)
  have k := qnn hp (x-y)
  simp only [add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, he.isSymm.dotProduct_mulVec_comm (x := y) (y := x)] at h k
  linarith only [h,k]

/-- Conjugation-free form of the leverage bound. -/
private theorem contract (h : S.PosDef) (b : Major B E) (hc : 0 ≤ c)
    (hq : (1-c^2) * (S⁻¹ * B).trace ≤ c) (v : Vec ι) :
    v ⬝ᵥ B *ᵥ v ≤ c * (v ⬝ᵥ (S + c • B) *ᵥ v) := by
  rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rcases le_total 0 (1-c^2) with hn|hn
  · linarith only [mul_le_mul_of_nonneg_left (cov_le h b.psd v) hn,
      mul_le_mul_of_nonneg_right hq (qnn h.posSemidef v)]
  linarith only [mul_nonpos_of_nonpos_of_nonneg hn (qnn b.psd v),
    mul_nonneg hc (qnn h.posSemidef v)]

private theorem schur_identity {R : Mat ι} (hr : R.PosDef) (hm : (R-E).PosDef)
    (hp : (R+E).PosDef) (hh : (R - E * R⁻¹ * E).PosDef) :
    (1/2 : ℚ) • ((R-E)⁻¹ + (R+E)⁻¹) = (R - E * R⁻¹ * E)⁻¹ := by
  have invR := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hr.isUnit)
  have hm' : R - E * R⁻¹ * E = (1 + E * R⁻¹) * (R-E) := by
    rw [add_mul, one_mul, mul_sub, mul_assoc E _ R, invR, mul_one]; abel
  have hp' : R - E * R⁻¹ * E = (1 - E * R⁻¹) * (R+E) := by
    rw [sub_mul, one_mul, mul_add, mul_assoc E _ R, invR, mul_one]; abel
  apply hh.isUnit.mul_right_inj.mp
  rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hh.isUnit), mul_smul_comm, mul_add]
  conv_lhs =>
    arg 2
    lhs
    rw [hm', mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hm.isUnit), mul_one]
  rw [hp', mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hp.isUnit), mul_one]
  module

theorem schur_drop (h : S.PosDef) (b : Major B E) (hc : 0 ≤ c) (hc' : c < 1)
    (hq : (1-c^2) * (S⁻¹ * B).trace ≤ c) :
    let R := S + c • B
    (R-E).PosDef ∧ (R+E).PosDef ∧
    (1/2 : ℚ) • ((R-E)⁻¹ + (R+E)⁻¹) = (R - E * R⁻¹ * E)⁻¹ ∧
    (S⁻¹ - (1/2 : ℚ) • ((R-E)⁻¹ + (R+E)⁻¹)).PosSemidef := by
  intro R
  have hr : R.PosDef := h.add_posSemidef (b.psd.smul hc)
  have bound := contract h b hc hq
  have both (x : Vec ι) (hx : x ≠ 0) :
      x ⬝ᵥ E *ᵥ x < x ⬝ᵥ R *ᵥ x ∧ -(x ⬝ᵥ E *ᵥ x) < x ⬝ᵥ R *ᵥ x := by
    have lt := (bound x).trans_lt (mul_lt_of_lt_one_left (qpos hr hx) hc')
    have hn := b.bound (-x) x
    simp only [neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg] at hn
    constructor <;> linarith only [lt, hn, b.bound x x]
  have hm : (R-E).PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨hr.1.sub b.sym, fun x hx => ?_⟩
    rw [star_trivial, sub_mulVec, dotProduct_sub]; exact sub_pos.mpr (both x hx).1
  have hp : (R+E).PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨hr.1.add b.sym, fun x hx => ?_⟩
    rw [star_trivial, add_mulVec, dotProduct_add]; linarith only [(both x hx).2]
  let H := R - E * R⁻¹ * E
  have hl (x : Vec ι) : x ⬝ᵥ S *ᵥ x ≤ x ⬝ᵥ H *ᵥ x := by
    let y := R⁻¹ *ᵥ E *ᵥ x
    have hy := bound y
    rw [show (S + c • B) *ᵥ y = E *ᵥ x from solve hr _, dotProduct_comm y (E *ᵥ x)] at hy
    rw [show H = S + c • B - E * R⁻¹ * E from rfl, sub_mulVec, add_mulVec, smul_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec,
      ← mulVec_mulVec, ← move b.sym]
    rcases hc.eq_or_lt with hz|hz
    · have ht := sandwich h b x
      have hq' : (S⁻¹ * B).trace ≤ 0 := by simpa [← hz] using hq
      have e : R = S := by simp [R,← hz]
      rw [e, ← hz]
      linarith only [ht, mul_nonpos_of_nonpos_of_nonneg hq' (qnn b.psd x)]
    have ht := b.bound (c • x) y
    rw [smul_dotProduct, smul_eq_mul, ← move b.sym, smul_dotProduct, mulVec_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul] at ht
    apply le_of_mul_le_mul_left _ hz
    dsimp only [y] at ht hy
    linarith only [ht,hy]
  have hh : H.PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨hr.1.sub ?_, fun x hx => ?_⟩
    · simp only [IsHermitian, conjTranspose_mul, b.sym.eq, hr.inv.1.eq, mul_assoc]
    rw [star_trivial]; exact (qpos h hx).trans_le (hl x)
  have he := schur_identity hr hm hp hh
  refine ⟨hm,hp,he,?_⟩
  rw [he]
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨h.inv.1.sub hh.inv.1,fun x => ?_⟩
  rw [star_trivial, sub_mulVec, dotProduct_sub]
  have hu := hl (H⁻¹ *ᵥ x)
  rw [solve hh,dotProduct_comm _ x] at hu
  linarith only [hu,res_variational h x (H⁻¹ *ᵥ x)]

def pick (D R E : Mat ι) : Bool := decide (phi D (R+E) < phi D (R-E))

theorem direct_drop (h : S.PosDef) (b : Major B E) (hd : D.PosSemidef)
    (hc : 0 ≤ c) (hc' : c < 1) (hq : (1-c^2) * (S⁻¹ * B).trace ≤ c) :
    let R := S + c • B
    let H := R - sign (pick D R E) • E
    H.PosDef ∧ phi D H ≤ phi (B+D) S - (S⁻¹ * B).trace := by
  intro R H
  obtain ⟨hm,hp,_,ha⟩ := schur_drop h b hc hc' hq
  have ht := weighted_nonneg hd (qnn ha)
  rw [mul_sub, mul_smul_comm, mul_add, trace_sub, trace_smul, smul_eq_mul, trace_add] at ht
  change 0 ≤ phi D S - 1/2 * (phi D (R-E) + phi D (R+E)) at ht
  have he : phi (B+D) S = (S⁻¹ * B).trace + phi D S := by
    rw [phi,add_mul,trace_add,trace_mul_comm B]; rfl
  rw [he]
  by_cases k : phi D (R+E) < phi D (R-E)
  · rw [show H = R+E by simp [H,sign,pick,k]]
    exact ⟨hp,by linarith only [ht,k]⟩
  rw [show H = R-E by simp [H,sign,pick,k]]
  exact ⟨hm,by linarith only [ht,k]⟩
