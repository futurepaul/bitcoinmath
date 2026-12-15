module

public import RhoFloor.Frontier.Track73Schedule

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

def charge (q c : ℚ) := q / (1 + (1+c)*q)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S B E D : Mat ι} {q c : ℚ}

private theorem cross_bound (hs : S.PosDef) (h : Major B E)
    (eq : (S⁻¹ * B).trace = q) (hc : 0 ≤ c) (hl : c < 1)
    (hq : (1-c^2)*q ≤ c) (x y : Vec ι) :
    2 * (x ⬝ᵥ E *ᵥ y) ≤ c*(x ⬝ᵥ B *ᵥ x) + y ⬝ᵥ S *ᵥ y + c*(y ⬝ᵥ B *ᵥ y) := by
  have hy := cov_le hs h.psd y
  rw [eq] at hy
  rcases hc.eq_or_lt with rfl | hp
  · have hx := cov_le hs h.psd x
    rw [eq] at hx
    norm_num at hq
    linarith only [h.bound x y,hx,hy,qnn hs.posSemidef y,
      mul_nonpos_of_nonpos_of_nonneg hq (qnn hs.posSemidef x),
      mul_nonpos_of_nonpos_of_nonneg hq (qnn hs.posSemidef y)]
  have ht := h.bound (c • x) y
  simp only [smul_dotProduct,mulVec_smul,dotProduct_smul,smul_eq_mul] at ht
  apply le_of_mul_le_mul_left _ hp
  linarith only [ht, mul_le_mul_of_nonneg_left hy (show 0 ≤ 1-c^2 by nlinarith),
    mul_le_mul_of_nonneg_right hq (qnn hs.posSemidef y)]

private theorem avg_bound (hs : S.PosDef) (h : Major B E)
    (eq : (S⁻¹ * B).trace = q) (hc : 0 ≤ c) (hl : c < 1)
    (hq : (1-c^2)*q ≤ c)
    (hm : (S+c • B-E).PosDef) (hp : (S+c • B+E).PosDef) (v : Vec ι) :
    v ⬝ᵥ ((S+c • B-E)⁻¹ + (S+c • B+E)⁻¹) *ᵥ v ≤ v ⬝ᵥ ((2:ℚ) • S⁻¹) *ᵥ v := by
  let p := (S+c • B-E)⁻¹ *ᵥ v
  let n := (S+c • B+E)⁻¹ *ᵥ v
  have e₁ : p ⬝ᵥ (S+c • B-E) *ᵥ p = v ⬝ᵥ p := by
    rw [show (S+c • B-E) *ᵥ p = v from solve hm _,dotProduct_comm]
  have e₂ : n ⬝ᵥ (S+c • B+E) *ᵥ n = v ⬝ᵥ n := by
    rw [show (S+c • B+E) *ᵥ n = v from solve hp _,dotProduct_comm]
  have hv := res_variational hs v ((1/2:ℚ) • (p+n))
  have ht := cross_bound hs h eq hc hl hq ((1/2:ℚ) • (p+n)) ((1/2:ℚ) • (p-n))
  simp only [smul_mulVec,mulVec_smul,add_mulVec,sub_mulVec,mulVec_add,mulVec_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,add_dotProduct,sub_dotProduct,
    dotProduct_add,dotProduct_sub,h.sym.isSymm.dotProduct_mulVec_comm (x := n) (y := p)]
    at e₁ e₂ hv ht ⊢
  change v ⬝ᵥ p + v ⬝ᵥ n ≤ _
  linarith only [e₁,e₂,hv,ht]

/-- A rational variational proof even gives the equal-weight mean bound. -/
theorem weighted_woodbury (hs : S.PosDef) (hd : D.PosSemidef) (h : Major B E)
    (eq : (S⁻¹ * B).trace = q) (hc : 0 ≤ c) (hl : c < 1)
    (hq : (1-c^2)*q ≤ c) :
    (S+c • B-E).PosDef ∧ (S+c • B+E).PosDef ∧
    phi D (S+c • B-E) + phi D (S+c • B+E) ≤ 2 * phi D S := by
  have hr := hs.add_posSemidef (h.psd.smul hc)
  have hh (x : Vec ι) (hx : x ≠ 0) :
      x ⬝ᵥ B *ᵥ x < x ⬝ᵥ (S+c • B) *ᵥ x := by
    have ht := cov_le hs h.psd x
    rw [eq] at ht
    have hq' : (1-c)*q < 1 := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+c by linarith)
      linarith
    rw [add_mulVec,dotProduct_add,smul_mulVec,dotProduct_smul,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hl.le),
      mul_lt_mul_of_pos_right hq' (qpos hs hx)]
  have hm : (S+c • B-E).PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨hr.1.sub h.sym, fun x hx => ?_⟩
    rw [star_trivial,sub_mulVec,dotProduct_sub]
    linarith only [hh x hx,h.bound x x]
  have hp : (S+c • B+E).PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨hr.1.add h.sym, fun x hx => ?_⟩
    have hn := h.bound (-x) x
    simp only [neg_dotProduct,mulVec_neg,dotProduct_neg,neg_neg] at hn
    rw [star_trivial,add_mulVec,dotProduct_add]
    linarith only [hh x hx,hn]
  refine ⟨hm,hp,?_⟩
  simpa only [phi,mul_add,trace_add,mul_smul_comm,trace_smul,smul_eq_mul] using
    weighted_mono hd (avg_bound hs h eq hc hl hq hm hp)

theorem charge_le (hs : S.PosDef) (h : Major B E) (eq : (S⁻¹ * B).trace = q)
    (hc : 0 ≤ c) {s : ℚ} (ht : s^2 = 1) (hr : (S+c • B-s • E).PosDef) :
    charge q c ≤ phi B (S+c • B-s • E) := by
  have hn : 0 ≤ q := eq ▸ weighted_nonneg hs.inv.posSemidef (qnn h.psd)
  let a := 1+(1+c)*q
  have ha : 0 < a := by unfold a; positivity
  have ub (x : Vec ι) :
      x ⬝ᵥ (S+c • B-s • E) *ᵥ x ≤ a * (x ⬝ᵥ S *ᵥ x) := by
    have ht' := h.bound ((-s) • x) x
    simp only [smul_dotProduct,mulVec_smul,dotProduct_smul,smul_eq_mul] at ht'
    have hb := cov_le hs h.psd x
    rw [eq] at hb
    simp only [sub_mulVec,add_mulVec,smul_mulVec,dotProduct_sub,dotProduct_add,
      dotProduct_smul,smul_eq_mul,a]
    linarith only [ht',congrArg (fun t : ℚ => t * (x ⬝ᵥ B *ᵥ x)) ht,
      mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+c by linarith)]
  have hw : (B * S⁻¹).trace ≤ (B * (a • (S+c • B-s • E)⁻¹)).trace := by
    apply weighted_mono h.psd
    intro v
    have ht' := res_variational hr (a • v) (S⁻¹ *ᵥ v)
    have he := ub (S⁻¹ *ᵥ v)
    rw [solve hs,dotProduct_comm _ v] at he
    simp only [smul_dotProduct,mulVec_smul,smul_mulVec,dotProduct_smul,smul_eq_mul] at ht' ⊢
    apply le_of_mul_le_mul_left _ ha
    linarith only [ht',he]
  rw [trace_mul_comm,eq,mul_smul_comm,trace_smul,smul_eq_mul,mul_comm] at hw
  exact (div_le_iff₀ ha).mpr hw
