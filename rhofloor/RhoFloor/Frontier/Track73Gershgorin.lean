module

public import RhoFloor.Frontier.Track73Schedule
public import Mathlib.Data.Fintype.Option

@[expose] public section
namespace RhoFloor.Track73
open Matrix Finset
open scoped Matrix
noncomputable section

variable {α ι J X : Type} [Fintype ι] [DecidableEq ι]

/-- The two slots may be equal. A slot pointing to the extra coordinate gives a
linear term, and two such slots give a constant. -/
abbrev Terms (α : Type) := List (ℚ × α × α)

def cost (p : Terms α) := (p.map fun t => |t.1|).sum

def value (p : Terms α) (v : Vec α) :=
  (p.map fun t => t.1 * v t.2.1 * v t.2.2).sum

def liftSign (x : α → Bool) : Vec (Option α) := fun i => i.elim 1 fun j => sign (x j)

def PTF (L : ℕ) (f : (α → Bool) → Bool) :=
  ∃ p : Terms (Option α), cost p ≤ L ∧ ∀ x, 1 ≤ sign (f x) * value p (liftSign x)

omit [DecidableEq ι] in
theorem major_zero : Major (0 : Mat ι) 0 :=
  ⟨.zero, isHermitian_zero, fun _ _ => by simp⟩

omit [DecidableEq ι] in
theorem Major.add {A B E F : Mat ι} (h : Major A E) (k : Major B F) :
    Major (A+B) (E+F) := by
  refine ⟨h.psd.add k.psd, h.sym.add k.sym, fun x y => ?_⟩
  simp only [add_mulVec,dotProduct_add]
  linarith only [h.bound x y,k.bound x y]

def unitV (i : ι) : Vec ι := Pi.single i 1

def atom (i j : ι) := vecMulVec (unitV i) (unitV j)

theorem atom_eval (i j : ι) (x y : Vec ι) : x ⬝ᵥ atom i j *ᵥ y = x i * y j := by
  rw [atom, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    dotProduct_comm x, unitV, unitV, single_one_dotProduct, single_one_dotProduct, mul_comm]

def energy (c : ℚ) (i j : ι) := (|c|/2) • (atom i i + atom j j)
def form (c : ℚ) (i j : ι) := (c/2) • (atom i j + atom j i)

private theorem pair_le (c a b : ℚ) : 2*c*a*b ≤ |c| *(a^2+b^2) := by
  rcases le_total 0 c with h|h
  · rw [abs_of_nonneg h]; linarith only [mul_nonneg h (sq_nonneg (a-b))]
  rw [abs_of_nonpos h]; linarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (a+b))]

theorem atom_major (c : ℚ) (i j : ι) : Major (energy c i j) (form c i j) := by
  have hp (a : ι) : (atom a a).PosSemidef := by
    simpa [atom] using posSemidef_vecMulVec_self_star (unitV a)
  have he : (atom i j + atom j i).IsHermitian := by
    simp [IsHermitian, atom, conjTranspose_eq_transpose_of_trivial,add_comm]
  refine ⟨((hp i).add (hp j)).smul (by positivity : 0 ≤ |c|/2),
    he.smul (star_trivial _), fun x y => ?_⟩
  simp only [form, energy, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add,
    smul_eq_mul, atom_eval]
  linarith only [pair_le c (x i) (y j),pair_le c (x j) (y i)]

/-- Form the diagonal majorant before combining repeated wires. -/
theorem realize (a : α → ι) (p : Terms α) :
    ∃ B E : Mat ι, Major B E ∧ ∀ v : Vec ι, (∀ i, v i ^ 2 = 1) →
      v ⬝ᵥ B *ᵥ v = cost p ∧ v ⬝ᵥ E *ᵥ v = value p (v ∘ a) := by
  induction p with
  | nil => exact ⟨0,0,major_zero,by simp [value,cost]⟩
  | cons t p ih =>
    obtain ⟨c,i,j⟩ := t
    obtain ⟨B,E,h,hv⟩ := ih
    refine ⟨_,_,(atom_major c (a i) (a j)).add h, fun v hs => ?_⟩
    simp only [form,energy,add_mulVec,dotProduct_add,smul_mulVec,dotProduct_smul,smul_eq_mul,
      atom_eval,(hv v hs).1,(hv v hs).2,cost,value,List.map_cons,List.sum_cons,Function.comp_apply]
    constructor
    · rw [← sq, ← sq, hs, hs]; ring
    ring

theorem sign_square (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

theorem lift_square (x : α → Bool) (i) : liftSign x i ^ 2 = 1 := by
  cases i <;> simp [liftSign,sign_square]

theorem gershgorin_avoid [Fintype J] {L : ℕ} (hl : 1 ≤ L)
    (f : J → (α → Bool) → Bool) (w : J → α → ι) (h : ∀ i, PTF L (f i))
    (hn : 54 * L^2 * (Fintype.card ι + 1) ≤ Fintype.card J) :
    Avoid (fun (x : ι → Bool) i => f i (x ∘ w i)) := by
  classical
  choose p hc hm using h
  choose B E hb hv using fun i => realize (Option.map (w i)) (p i)
  apply matrix_avoid B E _ liftSign hb hl
  · intro x
    simp only [dotProduct, ← sq, lift_square, sum_const, card_univ, nsmul_eq_mul, mul_one]
  · intro x i
    rw [(hv i _ (lift_square x)).2]
    have he : liftSign x ∘ Option.map (w i) = liftSign (x ∘ w i) := by
      funext j; cases j <;> rfl
    rw [he]
    exact hm i _
  · intro x i
    rw [(hv i _ (lift_square x)).1]
    exact hc i
  simpa only [Fintype.card_option] using hn
