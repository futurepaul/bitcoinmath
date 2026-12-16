module

public import RhoFloor.Frontier.Track96Prices

@[expose] public section
namespace RhoFloor.Track96
open Track73 Matrix
open scoped Matrix
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S D : Mat ι} {u v : Vec ι}

-- Bilinear expansion and Schur elimination adapted from Track 89.
def updateForm (S : Mat ι) (u v : Vec ι) (a b c : ℚ) : Mat ι :=
  S + a • vecMulVec u u + b • vecMulVec v v -
    c • (vecMulVec u v + vecMulVec v u)

omit [DecidableEq ι] in
theorem update_eval (S : Mat ι) (u v x y : Vec ι) (a b c : ℚ) :
    x ⬝ᵥ updateForm S u v a b c *ᵥ y =
    x ⬝ᵥ S *ᵥ y + (u ⬝ᵥ x)*(a*(u ⬝ᵥ y)-c*(v ⬝ᵥ y)) +
      (v ⬝ᵥ x)*(b*(v ⬝ᵥ y)-c*(u ⬝ᵥ y)) := by
  simp only [updateForm, sub_mulVec, add_mulVec, smul_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_comm x u, dotProduct_comm x v]
  ring

private theorem positive_block {e x y g f a b c : ℚ} (he : 0 < e)
    (hx : x^2 ≤ g*e) (hy : y^2 ≤ f*e) (hb : 0 < b)
    (hu : (c^2-a*b)*g ≤ b) (hv : (c^2-a*b)*f ≤ a) :
    0 < e+x*(a*x-c*y)+y*(b*y-c*x) := by
  let δ := c^2-a*b
  rcases le_or_gt δ 0 with hd|hd
  · apply lt_of_mul_lt_mul_left _ hb.le
    unfold δ at hd
    linarith only [mul_pos hb he, mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg x),
      sq_nonneg (b*y-c*x)]
  have h₁ : δ*x^2 ≤ b*e := by
    exact (mul_le_mul_of_nonneg_left hx hd.le).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hu he.le)
  have h₂ : δ*y^2 ≤ a*e :=
    (mul_le_mul_of_nonneg_left hy hd.le).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hv he.le)
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_left ((mul_nonneg hd.le (sq_nonneg _)).trans h₂) he
  by_contra! hn
  unfold δ at h₁ h₂
  have e₁ : b*y-c*x = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    linarith only [h₁,mul_nonpos_of_nonneg_of_nonpos hb.le hn,sq_nonneg (b*y-c*x)]
  have e₂ : a*x-c*y = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    linarith only [h₂,mul_nonpos_of_nonneg_of_nonpos ha hn,sq_nonneg (a*x-c*y)]
  rw [e₁,e₂] at hn
  linarith only [he,hn]

theorem update_pos (hs : S.PosDef) {a b c : ℚ} (hb : 0 < b)
    (h : (c^2-a*b)*(u ⬝ᵥ S⁻¹ *ᵥ u) ≤ b)
    (k : (c^2-a*b)*(v ⬝ᵥ S⁻¹ *ᵥ v) ≤ a) :
    (updateForm S u v a b c).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
  · unfold IsHermitian updateForm
    simp only [conjTranspose_sub,conjTranspose_add,conjTranspose_smul,star_trivial,
      conjTranspose_vecMulVec,hs.1.eq,add_comm (vecMulVec v u)]
  rw [star_trivial, update_eval]
  exact positive_block (qpos hs hx) (inverse_cs hs u x) (inverse_cs hs v x) hb h k

def denom (g j f a b c : ℚ) :=
  1+a*g+b*f-2*c*j-(c^2-a*b)*(g*f-j^2)

private theorem denom_pos (hs : S.PosDef) (hu : u ≠ 0) {a b c : ℚ}
    (h : (c^2-a*b)*(u ⬝ᵥ S⁻¹ *ᵥ u) ≤ b)
    (ht : (updateForm S u v a b c).PosDef) :
    0 < denom (u ⬝ᵥ S⁻¹ *ᵥ u) (u ⬝ᵥ S⁻¹ *ᵥ v) (v ⬝ᵥ S⁻¹ *ᵥ v) a b c := by
  have hx : S⁻¹ *ᵥ u ≠ 0 := by
    intro e
    apply hu
    rw [← solve hs u,e,mulVec_zero]
  have hk := qpos ht hx
  rw [update_eval,solve hs,dotProduct_comm _ u,
    hs.inv.1.isSymm.dotProduct_mulVec_comm (x := v) (y := u)] at hk
  apply lt_of_mul_lt_mul_left _ (qpos hs.inv hu).le
  unfold denom
  linarith only [hk, mul_nonneg (sub_nonneg.mpr (gram_cs hs.inv u v))
    (sub_nonneg.mpr h)]

theorem scalar_elim (g j f a b c x y X Y : ℚ)
    (hx : x = X + g*(a*X-c*Y)+j*(b*Y-c*X))
    (hy : y = Y + j*(a*X-c*Y)+f*(b*Y-c*X)) :
    denom g j f a b c * (x*(a*X-c*Y)+y*(b*Y-c*X)) =
    (a-(c^2-a*b)*f)*x^2 + (b-(c^2-a*b)*g)*y^2 +
    2*((c^2-a*b)*j-c)*x*y := by
  have h₁ : denom g j f a b c * (a*X-c*Y) =
      (a-(c^2-a*b)*f)*x+((c^2-a*b)*j-c)*y := by
    rw [hx,hy]
    unfold denom
    ring
  have h₂ : denom g j f a b c * (b*Y-c*X) =
      (b-(c^2-a*b)*g)*y+((c^2-a*b)*j-c)*x := by
    rw [hx,hy]
    unfold denom
    ring
  linear_combination x*h₁+y*h₂

theorem update_inverse (hs : S.PosDef) {a b c : ℚ}
    (ht : (updateForm S u v a b c).PosDef) (z : Vec ι) :
    let g := u ⬝ᵥ S⁻¹ *ᵥ u
    let f := v ⬝ᵥ S⁻¹ *ᵥ v
    let j := u ⬝ᵥ S⁻¹ *ᵥ v
    let x := u ⬝ᵥ S⁻¹ *ᵥ z
    let y := v ⬝ᵥ S⁻¹ *ᵥ z
    denom g j f a b c * (z ⬝ᵥ S⁻¹ *ᵥ z - z ⬝ᵥ (updateForm S u v a b c)⁻¹ *ᵥ z) =
      (a-(c^2-a*b)*f)*x^2 + (b-(c^2-a*b)*g)*y^2 +
      2*((c^2-a*b)*j-c)*x*y := by
  intro g f j x y
  let w := (updateForm S u v a b c)⁻¹ *ᵥ z
  have row (t : Vec ι) :
      t ⬝ᵥ S⁻¹ *ᵥ z = t ⬝ᵥ w + (t ⬝ᵥ S⁻¹ *ᵥ u)*(a*(u ⬝ᵥ w)-c*(v ⬝ᵥ w)) +
        (t ⬝ᵥ S⁻¹ *ᵥ v)*(b*(v ⬝ᵥ w)-c*(u ⬝ᵥ w)) := by
    have e := update_eval S u v (S⁻¹ *ᵥ t) w a b c
    rw [show updateForm S u v a b c *ᵥ w = z from solve ht z,
      move hs.inv.1, ← move hs.1, solve hs,
      hs.inv.1.isSymm.dotProduct_mulVec_comm (x := u) (y := t),
      hs.inv.1.isSymm.dotProduct_mulVec_comm (x := v) (y := t)] at e
    exact e
  have hv := row v
  rw [hs.inv.1.isSymm.dotProduct_mulVec_comm (x := v) (y := u)] at hv
  have hz := row z
  rw [hs.inv.1.isSymm.dotProduct_mulVec_comm (x := z) (y := u),
      hs.inv.1.isSymm.dotProduct_mulVec_comm (x := z) (y := v)] at hz
  rw [hz, add_assoc, add_sub_cancel_left]
  exact scalar_elim g j f a b c x y _ _ (row u) hv



theorem positive_det (hs : S.PosDef) {a b c : ℚ} (hb : 0 < b)
    (h : (c^2-a*b)*(u ⬝ᵥ S⁻¹ *ᵥ u) ≤ b)
    (ht : (updateForm S u v a b c).PosDef) :
    0 < denom (u ⬝ᵥ S⁻¹ *ᵥ u) (u ⬝ᵥ S⁻¹ *ᵥ v) (v ⬝ᵥ S⁻¹ *ᵥ v) a b c := by
  by_cases hu : u = 0
  · simp [denom,hu]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hb.le (qnn hs.inv.posSemidef _))
  exact denom_pos hs hu h ht

/-- The entries of the symmetric numerator solve (I + HG)K = H. -/
theorem inverse_block (g j f a b c : ℚ) :
    let δ := c^2-a*b
    let d := denom g j f a b c
    let x := a-δ*f
    let y := δ*j-c
    let z := b-δ*g
    (1+a*g-c*j)*x+(a*j-c*f)*y = d*a ∧
    (1+a*g-c*j)*y+(a*j-c*f)*z = -d*c ∧
    (b*j-c*g)*x+(1+b*f-c*j)*y = -d*c ∧
    (b*j-c*g)*y+(1+b*f-c*j)*z = d*b := by
  dsimp only [denom]
  refine ⟨?_,?_,?_,?_⟩ <;> ring
