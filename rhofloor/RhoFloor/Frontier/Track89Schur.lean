module

public import RhoFloor.Frontier.Track89Prices

@[expose] public section
namespace RhoFloor.Track89
open Track73 Matrix
open scoped Matrix
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S D : Mat ι} {u v : Vec ι}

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

theorem update_pos (hs : S.PosDef) {a b c : ℚ} (hb : 0 < b)
    (h : (c^2-a*b)*(u ⬝ᵥ S⁻¹ *ᵥ u) < b) (v : Vec ι) :
    (updateForm S u v a b c).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
  · unfold IsHermitian updateForm
    simp only [conjTranspose_sub,conjTranspose_add,conjTranspose_smul,star_trivial,
      conjTranspose_vecMulVec,hs.1.eq,add_comm (vecMulVec v u)]
  rw [star_trivial, update_eval]
  apply lt_of_mul_lt_mul_left _ hb.le
  have hp := qpos hs hx
  have hd : (c^2-a*b)*(u ⬝ᵥ x)^2 < b*(x ⬝ᵥ S *ᵥ x) := by
    rcases le_total 0 (c^2-a*b) with hn|hn
    · exact (mul_le_mul_of_nonneg_left (inverse_cs hs u x) hn).trans_lt
        (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right h hp)
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _)) (mul_pos hb hp)
  linarith only [hd,sq_nonneg (b*(v ⬝ᵥ x)-c*(u ⬝ᵥ x))]

def denom (g j f a b c : ℚ) :=
  1+a*g+b*f-2*c*j-(c^2-a*b)*(g*f-j^2)

private theorem denom_pos (hs : S.PosDef) (hu : u ≠ 0) {a b c : ℚ}
    (h : (c^2-a*b)*(u ⬝ᵥ S⁻¹ *ᵥ u) < b)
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
    (sub_nonneg.mpr h.le)]

private theorem scalar_elim (g j f a b c x y X Y : ℚ)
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

private theorem update_inverse (hs : S.PosDef) {a b c : ℚ}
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


private theorem inverse_trace (hs : S.PosDef) (hd : D.PosSemidef)
    (hu : u ≠ 0) {a b c : ℚ}
    (hg : (c^2-a*b)*(u ⬝ᵥ S⁻¹ *ᵥ u) < b)
    (hf : (c^2-a*b)*(v ⬝ᵥ S⁻¹ *ᵥ v) ≤ a)
    (ht : (updateForm S u v a b c).PosDef)
    (hcross : 0 ≤ ((c^2-a*b)*(u ⬝ᵥ S⁻¹ *ᵥ v)-c) *
      (D * vecMulVec (S⁻¹ *ᵥ u) (S⁻¹ *ᵥ v)).trace) :
    phi D (updateForm S u v a b c) ≤ phi D S := by
  let d := denom (u ⬝ᵥ S⁻¹ *ᵥ u) (u ⬝ᵥ S⁻¹ *ᵥ v) (v ⬝ᵥ S⁻¹ *ᵥ v) a b c
  let k := (c^2-a*b)*(u ⬝ᵥ S⁻¹ *ᵥ v)-c
  have h := weighted_nonneg hd (A :=
    d • (S⁻¹ - (updateForm S u v a b c)⁻¹) -
      (2*k) • vecMulVec (S⁻¹ *ᵥ u) (S⁻¹ *ᵥ v)) (by
    intro z
    simp only [sub_mulVec,smul_mulVec,vecMulVec_mulVec,op_smul_eq_smul,
      dotProduct_sub,dotProduct_smul,smul_eq_mul,move hs.inv.1,
      hs.inv.1.isSymm.dotProduct_mulVec_comm (x := z) (y := u)]
    unfold d k
    rw [update_inverse hs ht z]
    linarith only [mul_nonneg (sub_nonneg.mpr hf) (sq_nonneg (u ⬝ᵥ S⁻¹ *ᵥ z)),
      mul_nonneg (sub_nonneg.mpr hg.le) (sq_nonneg (v ⬝ᵥ S⁻¹ *ᵥ z))])
  simp only [mul_sub,mul_smul_comm,trace_sub,trace_smul,smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (show 0 < d from denom_pos hs hu hg ht)
  unfold phi
  change 0 ≤ k * _ at hcross
  linarith only [h,hcross]

private theorem cheap_update (hs : S.PosDef) (hd : D.PosSemidef)
    {a b c : ℚ} (hb : 0 < b) (h : c^2 ≤ a*b)
    (ht : (updateForm S u v a b c).PosDef) :
    phi D (updateForm S u v a b c) ≤ phi D S := by
  apply weighted_mono hd
  intro z
  let w := (updateForm S u v a b c)⁻¹ *ᵥ z
  have e := update_eval S u v w w a b c
  rw [show updateForm S u v a b c *ᵥ w = z from solve ht _, dotProduct_comm w z] at e
  have hw : w ⬝ᵥ S *ᵥ w ≤ z ⬝ᵥ w := by
    rw [e]
    apply le_of_mul_le_mul_left _ hb
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (u ⬝ᵥ w)),
      sq_nonneg (b*(v ⬝ᵥ w)-c*(u ⬝ᵥ w))]
  change z ⬝ᵥ w ≤ _
  linarith only [hw,res_variational hs z w]

/-- Both signs preserve positivity. Compare the two traces to select a sign. -/
theorem signing_step (hs : S.PosDef) (hd : D.PosSemidef) (hu : u ≠ 0) (hv : v ≠ 0)
    {q : ℚ} (eq : q = u ⬝ᵥ S⁻¹ *ᵥ u + pinPrice*(v ⬝ᵥ S⁻¹ *ᵥ v)) :
    let b := tailPrice q
    let a := grid (optimum b q)
    let T := fun s : ℚ => updateForm S u v a b (s*(2*(pinPrice+b)))
    (∀ s : ℚ, s^2 = 1 → (T s).PosDef) ∧
      ∃ s : ℚ, s^2 = 1 ∧ phi D (T s) ≤ phi D S := by
  intro b a T
  let g := u ⬝ᵥ S⁻¹ *ᵥ u
  let f := v ⬝ᵥ S⁻¹ *ᵥ v
  let j := u ⬝ᵥ S⁻¹ *ᵥ v
  let c := 2*(pinPrice+b)
  let δ := c^2-a*b
  have hg : 0 < g := qpos hs.inv hu
  have hf : 0 < f := qpos hs.inv hv
  have hp : 0 < pinPrice := by norm_num [pinPrice]
  change q = g + pinPrice*f at eq
  have hq : 0 < q := eq.symm ▸ add_pos hg (mul_pos hp hf)
  obtain ⟨hb,ha,h₁,h₂,_⟩ := directional_prices hq
  have hc : 0 < c := by unfold c b; positivity
  have he : c^2 = 4*(pinPrice+b)^2 := by unfold c; ring
  have h₃ : δ*q ≤ b ∧ δ*q ≤ a*pinPrice := by
    unfold δ
    rw [he]
    exact ⟨h₁,h₂⟩
  have h₄ : δ*g < b ∧ δ*f < a := by
    rcases le_or_gt δ 0 with hl|hl
    · exact ⟨lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hl hg.le) hb,
        lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hl hf.le) ha⟩
    refine ⟨?_,lt_of_mul_lt_mul_left ?_ hp.le⟩
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by rw [eq]; exact lt_add_of_pos_right _ (mul_pos hp hf)) hl) h₃.1
    rw [eq] at h₃
    linarith only [h₃.2,mul_pos hl hg]
  have pd (s : ℚ) (h : s^2 = 1) : (T s).PosDef := by
    apply update_pos hs hb
    rw [mul_pow,h,one_mul]
    exact h₄.1
  refine ⟨pd,?_⟩
  rcases le_or_gt δ 0 with hl|hl
  · refine ⟨1,by norm_num,cheap_update hs hd hb ?_ (pd 1 (by norm_num))⟩
    rw [one_mul]
    exact sub_nonpos.mp hl
  have hj : (δ*j)^2 ≤ c^2 := by
    rw [mul_pow]
    calc
      _ ≤ δ^2*(g*f) := mul_le_mul_of_nonneg_left (gram_cs hs.inv u v) (sq_nonneg _)
      _ = δ*f*(δ*g) := by ring
      _ ≤ a*b := mul_le_mul h₄.2.le h₄.1.le (mul_pos hl hg).le ha.le
      _ ≤ c^2 := (sub_pos.mp hl).le
  have lo : -c ≤ δ*j := by nlinarith
  have hi : δ*j ≤ c := by nlinarith
  let t := (D * vecMulVec (S⁻¹ *ᵥ u) (S⁻¹ *ᵥ v)).trace
  rcases le_total 0 t with ht|ht
  · refine ⟨-1,by norm_num,inverse_trace hs hd hu ?_ ?_ (pd (-1) (by norm_num)) ?_⟩
    · rw [neg_one_mul,neg_sq]; exact h₄.1
    · rw [neg_one_mul,neg_sq]; exact h₄.2.le
    · rw [neg_one_mul,neg_sq]; exact mul_nonneg (sub_nonneg.mpr lo) ht
  refine ⟨1,by norm_num,inverse_trace hs hd hu ?_ ?_ (pd 1 (by norm_num)) ?_⟩
  · rw [one_mul]; exact h₄.1
  · rw [one_mul]; exact h₄.2.le
  · rw [one_mul]; exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hi) ht
