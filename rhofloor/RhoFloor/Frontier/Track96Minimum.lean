module

public import RhoFloor.Frontier.Track96Schur

@[expose] public section
namespace RhoFloor.Track96
open Track73 Matrix Finset
open scoped Matrix
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- Write the linear term as -2 lᵀz. The physical gradient coefficient is -l.
abbrev Form (ι : Type) := Mat ι × Vec ι × ℚ

def valQ (F : Form ι) (z : Vec ι) := z ⬝ᵥ F.1 *ᵥ z - 2*(F.2.1 ⬝ᵥ z) + F.2.2
def center (F : Form ι) := F.1⁻¹ *ᵥ F.2.1
def minimumQ (F : Form ι) := F.2.2 - F.2.1 ⬝ᵥ center F
def potential (D : Mat ι) (F : Form ι) := rate * phi D F.1 - minimumQ F

def stepQ (F : Form ι) (u v : Vec ι) (p t a b c : ℚ) : Form ι :=
  (updateForm F.1 u v a b c, F.2.1 - (a*p-c*t) • u - (b*t-c*p) • v,
   F.2.2+a*p^2+b*t^2-2*c*p*t)

variable {F : Form ι} {D : Mat ι} {u v : Vec ι} {a b c : ℚ}

omit [DecidableEq ι] in
theorem step_eval (F : Form ι) (u v z : Vec ι) (p t a b c : ℚ) :
    let x := u ⬝ᵥ z + p
    let y := v ⬝ᵥ z + t
    valQ (stepQ F u v p t a b c) z = valQ F z + a*x^2+b*y^2-2*c*x*y := by
  simp only [valQ,stepQ,update_eval,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  ring

theorem square_completion (hs : F.1.PosDef) (z : Vec ι) :
    valQ F z - minimumQ F = (z-center F) ⬝ᵥ F.1 *ᵥ (z-center F) := by
  unfold valQ minimumQ center
  rw [mulVec_sub,solve hs,sub_dotProduct,dotProduct_sub,dotProduct_sub,← move hs.1 (F.1⁻¹ *ᵥ F.2.1),
    solve hs,dotProduct_comm z F.2.1,dotProduct_comm (F.1⁻¹ *ᵥ F.2.1) F.2.1]
  ring

theorem attained (hs : F.1.PosDef) :
    valQ F (center F) = minimumQ F ∧ ∀ z, minimumQ F ≤ valQ F z := by
  constructor
  · apply sub_eq_zero.mp
    rw [square_completion hs,sub_self,zero_dotProduct]
  intro z
  rw [← sub_nonneg,square_completion hs]
  exact qnn hs.posSemidef _

theorem minimum_change (hs : F.1.PosDef) (p t : ℚ)
    (ht : (updateForm F.1 u v a b c).PosDef) :
    let g := u ⬝ᵥ F.1⁻¹ *ᵥ u
    let f := v ⬝ᵥ F.1⁻¹ *ᵥ v
    let j := u ⬝ᵥ F.1⁻¹ *ᵥ v
    let x := u ⬝ᵥ center F + p
    let y := v ⬝ᵥ center F + t
    denom g j f a b c * (minimumQ (stepQ F u v p t a b c) - minimumQ F) =
      (a-(c^2-a*b)*f)*x^2 + (b-(c^2-a*b)*g)*y^2 + 2*((c^2-a*b)*j-c)*x*y := by
  intro g f j x y
  let T := stepQ F u v p t a b c
  let w := center T
  let X := u ⬝ᵥ w+p
  let Y := v ⬝ᵥ w+t
  have row (z : Vec ι) :
      z ⬝ᵥ F.2.1 = z ⬝ᵥ F.1 *ᵥ w + (u ⬝ᵥ z)*(a*X-c*Y) + (v ⬝ᵥ z)*(b*Y-c*X) := by
    have h := update_eval F.1 u v z w a b c
    rw [show updateForm F.1 u v a b c *ᵥ w = T.2.1 from solve ht _] at h
    simp only [T,stepQ,dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_comm z u,
      dotProduct_comm z v] at h
    unfold X Y
    linarith only [h]
  have aux (z : Vec ι) :
      z ⬝ᵥ center F = z ⬝ᵥ w + (z ⬝ᵥ F.1⁻¹ *ᵥ u)*(a*X-c*Y) +
        (z ⬝ᵥ F.1⁻¹ *ᵥ v)*(b*Y-c*X) := by
    have h := row (F.1⁻¹ *ᵥ z)
    rw [move hs.inv.1,← move hs.1,solve hs,
      hs.inv.1.isSymm.dotProduct_mulVec_comm (x := u) (y := z),
      hs.inv.1.isSymm.dotProduct_mulVec_comm (x := v) (y := z)] at h
    exact h
  have hu : x = X+g*(a*X-c*Y)+j*(b*Y-c*X) := by
    unfold x g j
    rw [aux]
    unfold X
    ring
  have hv : y = Y+j*(a*X-c*Y)+f*(b*Y-c*X) := by
    unfold y j f
    rw [aux,hs.inv.1.isSymm.dotProduct_mulVec_comm (x := v) (y := u)]
    unfold Y
    ring
  rw [← scalar_elim g j f a b c x y X Y hu hv]
  congr 1
  have hk := row (center F)
  rw [← move hs.1,show F.1 *ᵥ center F = F.2.1 from solve hs _,dotProduct_comm _ F.2.1] at hk
  change (F.2.2+a*p^2+b*t^2-2*c*p*t - (F.2.1-(a*p-c*t) • u-(b*t-c*p) • v) ⬝ᵥ w) -
    (F.2.2 - F.2.1 ⬝ᵥ center F) = _
  simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul,hk,x,y,X,Y]
  ring


def bracket (D : Mat ι) (F : Form ι) (u v : Vec ι) (p t : ℚ) :=
  rate*(D*vecMulVec (F.1⁻¹ *ᵥ u) (F.1⁻¹ *ᵥ v)).trace +
    (u ⬝ᵥ center F+p)*(v ⬝ᵥ center F+t)

theorem gain (hs : F.1.PosDef) (hd : D.PosSemidef) (p t : ℚ)
    (ht : (updateForm F.1 u v a b c).PosDef) :
    let g := u ⬝ᵥ F.1⁻¹ *ᵥ u
    let f := v ⬝ᵥ F.1⁻¹ *ᵥ v
    let j := u ⬝ᵥ F.1⁻¹ *ᵥ v
    let δ := c^2-a*b
    denom g j f a b c * (potential D F - potential D (stepQ F u v p t a b c)) =
      (a-δ*f)*bracket D F u u p p + (b-δ*g)*bracket D F v v t t +
      2*(δ*j-c)*bracket D F u v p t := by
  intro g f j δ
  let d := denom g j f a b c
  let U := F.1⁻¹ *ᵥ u
  let V := F.1⁻¹ *ᵥ v
  let M := d • (F.1⁻¹-(updateForm F.1 u v a b c)⁻¹)
  let N := (a-δ*f) • vecMulVec U U + (b-δ*g) • vecMulVec V V +
    (2*(δ*j-c)) • vecMulVec U V
  have eq (z : Vec ι) : z ⬝ᵥ M *ᵥ z = z ⬝ᵥ N *ᵥ z := by
    simp only [M,N,U,V,sub_mulVec,add_mulVec,smul_mulVec,vecMulVec_mulVec,op_smul_eq_smul,
      dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,move hs.inv.1,
      hs.inv.1.isSymm.dotProduct_mulVec_comm (x := z) (y := u),
      hs.inv.1.isSymm.dotProduct_mulVec_comm (x := z) (y := v)]
    unfold d g j f δ
    rw [update_inverse hs ht z]
    ring
  have he : (D*M).trace = (D*N).trace :=
    le_antisymm (weighted_mono hd (fun z => (eq z).le)) (weighted_mono hd (fun z => (eq z).ge))
  simp only [M,N,d,U,V,mul_sub,mul_add,mul_smul_comm,trace_sub,trace_add,trace_smul,smul_eq_mul] at he
  have hm := minimum_change hs p t ht
  simp only [potential,phi,bracket,stepQ,g,j,f,δ] at he hm ⊢
  linear_combination rate*he+hm

private theorem diagonal (hd : D.PosSemidef) (F : Form ι) (u : Vec ι) (p : ℚ) :
    0 ≤ bracket D F u u p p := by
  unfold bracket
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  exact add_nonneg (mul_nonneg (by norm_num [rate]) (qnn hd _)) (mul_self_nonneg _)

private theorem easy_sign (hs : F.1.PosDef) (hd : D.PosSemidef)
    (p t : ℚ) (hb : 0 < b) (hc : c^2 ≤ a*b) (ht : (updateForm F.1 u v a b c).PosDef) :
    potential D (stepQ F u v p t a b c) ≤ potential D F := by
  have mono (x y : ℚ) : 0 ≤ a*x^2+b*y^2-2*c*x*y := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg x),sq_nonneg (b*y-c*x)]
  let T := stepQ F u v p t a b c
  have hm : minimumQ F ≤ minimumQ T := by
    rw [← (attained (F := T) ht).1]
    apply ((attained hs).2 (center T)).trans
    rw [show T = stepQ F u v p t a b c from rfl,step_eval]
    linarith only [mono (u ⬝ᵥ center (stepQ F u v p t a b c)+p) (v ⬝ᵥ center (stepQ F u v p t a b c)+t)]
  refine sub_le_sub (mul_le_mul_of_nonneg_left (weighted_mono hd ?_) (by norm_num [rate])) hm
  intro z
  let w := T.1⁻¹ *ᵥ z
  have e := update_eval F.1 u v w w a b c
  rw [show updateForm F.1 u v a b c *ᵥ w = z from solve ht _,dotProduct_comm w z] at e
  change z ⬝ᵥ w ≤ _
  linarith only [e,mono (u ⬝ᵥ w) (v ⬝ᵥ w),res_variational hs z w]

theorem choose_sign (hs : F.1.PosDef) (hd : D.PosSemidef) (p t : ℚ)
    {r : ℚ} (hb : 0 < b) (hr : 0 < r) (ha : 0 ≤ a)
    (hu : (r^2-a*b)*(u ⬝ᵥ F.1⁻¹ *ᵥ u) ≤ b)
    (hv : (r^2-a*b)*(v ⬝ᵥ F.1⁻¹ *ᵥ v) ≤ a) :
    let T := fun i => stepQ F u v p t a b (sign i*r)
    (∀ i, (T i).1.PosDef) ∧ ∃ i, potential D (T i) ≤ potential D F := by
  intro T
  have sq (i) : (sign i*r)^2 = r^2 := by cases i <;> simp [sign]
  have pd (i) : (T i).1.PosDef := update_pos hs hb (by rw [sq]; exact hu) (by rw [sq]; exact hv)
  refine ⟨pd,?_⟩
  let δ := r^2-a*b
  rcases le_or_gt δ 0 with hl|hl
  · exact ⟨false,easy_sign hs hd p t hb (by rw [sq]; exact sub_nonpos.mp hl) (pd false)⟩
  let j := u ⬝ᵥ F.1⁻¹ *ᵥ v
  have hj : (δ*j)^2 ≤ r^2 := by
    rw [mul_pow]
    calc
      _ ≤ δ^2*((u ⬝ᵥ F.1⁻¹ *ᵥ u)*(v ⬝ᵥ F.1⁻¹ *ᵥ v)) :=
        mul_le_mul_of_nonneg_left (gram_cs hs.inv u v) (sq_nonneg _)
      _ = δ*(v ⬝ᵥ F.1⁻¹ *ᵥ v)*(δ*(u ⬝ᵥ F.1⁻¹ *ᵥ u)) := by ring
      _ ≤ a*b := mul_le_mul hv hu (mul_nonneg hl.le (qnn hs.inv.posSemidef _)) ha
      _ ≤ r^2 := (sub_pos.mp hl).le
  have good (i) (hi : 0 ≤ (δ*j-sign i*r)*bracket D F u v p t) :
      potential D (T i) ≤ potential D F := by
    have ht : (updateForm F.1 u v a b (sign i*r)).PosDef := pd i
    have h := gain hs hd p t ht
    have dp := positive_det hs hb (by rw [sq]; exact hu) ht
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ dp
    unfold T
    rw [h,sq,mul_assoc 2]
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hv) (diagonal hd _ _ _))
      (mul_nonneg (sub_nonneg.mpr hu) (diagonal hd _ _ _))) (mul_nonneg (by norm_num) hi)
  rcases le_total 0 (bracket D F u v p t) with h|h
  · exact ⟨true,good true (mul_nonneg (by norm_num [sign]; nlinarith) h)⟩
  exact ⟨false,good false (mul_nonneg_of_nonpos_of_nonpos (by norm_num [sign]; nlinarith) h)⟩
