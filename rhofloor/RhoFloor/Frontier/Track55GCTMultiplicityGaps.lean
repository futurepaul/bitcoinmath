module

public import RhoFloor.Frontier.Track55CommutatorKoszulAndAbsF
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Column alternants and integral evaluations. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track55
namespace GCT
open Matrix Finset
variable {n e r : ℕ} {R : Type} [CommRing R]

abbrev Word (n e : ℕ) := (Fin e → Fin n) × ℤ
abbrev Form (n e : ℕ) := List (Word n e)
abbrev Vec (n : ℕ) (R : Type) := Fin n → R
abbrev Rows (n e : ℕ) (R : Type) := Fin e → Vec n R
abbrev Cube (n : ℕ) (R : Type) := Tensor (Fin n) R

def weigh {α : Type} (L : List (α × ℤ)) (f : α → R) : R :=
  (L.map fun z => (z.2 : R) * f z.1).sum

def bracket (L : Form n e) (v : Rows n e R) := weigh L (fun w => ∏ i, v i (w i))

def hwvEval (A B C : Form n e) (T : Cube n R) :=
  weigh A fun a => weigh B fun b => bracket C fun i j => T (a i,b i,j)

lemma weigh_sum {α β : Type} [Fintype β] (L : List (α × ℤ)) (f : α → β → R) :
    weigh L (fun a => ∑ b, f a b) = ∑ b, weigh L (fun a => f a b) := by
  induction L with
  | nil => simp [weigh]
  | cons z L ih =>
    simp only [weigh,List.map_cons,List.sum_cons,mul_sum] at *
    rw [ih,sum_add_distrib]

lemma weigh_factor {α : Type} (L : List (α × ℤ)) (f : α → R) (c : R) :
    weigh L (fun a => c * f a) = c * weigh L f := by
  induction L with
  | nil => simp [weigh]
  | cons z L ih =>
    simp only [weigh,List.map_cons,List.sum_cons] at *
    rw [ih]; ring

def sumTensor (u v w : Rows n r R) : Cube n R := fun t =>
  ∑ j, u j t.1 * v j t.2.1 * w j t.2.2

lemma bracket_expand (C : Form n e) (m : Fin e → Fin r → R) (w : Rows n r R) :
    bracket C (fun i j => ∑ l, m i l * w l j) =
      ∑ z : Fin e → Fin r, (∏ i, m i (z i)) * bracket C (w ∘ z) := by
  simp only [bracket,Fintype.prod_sum,prod_mul_distrib,Function.comp_apply]
  rw [weigh_sum]
  simp_rw [weigh_factor]

lemma hwv_pure (A B C : Form n e) (u v w : Rows n r R) :
    hwvEval A B C (sumTensor u v w) =
      ∑ z : Fin e → Fin r, bracket A (u ∘ z) * bracket B (v ∘ z) * bracket C (w ∘ z) := by
  unfold hwvEval sumTensor
  simp only [bracket_expand C (r := r),prod_mul_distrib]
  simp_rw [weigh_sum]
  apply sum_congr rfl
  intro z _
  have he (x y t : R) : x*y*t = t * (x*y) := by ring
  simp only [he _ _ (bracket C (w ∘ z)),weigh_factor]
  have aux (f : (Fin e → Fin n) → R) (b) :
      weigh A (fun a => f a * b) = weigh A f * b := by
    simp_rw [mul_comm _ b,weigh_factor]
  rw [aux]; rfl

def transform (g : Mat n R) (u : Vec n R) := g *ᵥ u
def covariant (A : Form n e) (g : Mat n R) (c : R) :=
  ∀ v, bracket A (transform g ∘ v) = c * bracket A v

theorem hwvEval_gl3_equivariant {A B C : Form n e} {g h k : Mat n R} {a b c : R}
    (ha : covariant A g a) (hb : covariant B h b) (hc : covariant C k c)
    (u v w : Rows n r R) :
    hwvEval A B C (sumTensor (transform g ∘ u) (transform h ∘ v) (transform k ∘ w)) =
      a*b*c * hwvEval A B C (sumTensor u v w) := by
  rw [hwv_pure,hwv_pure,mul_sum]
  apply sum_congr rfl
  intro z _
  rw [Function.comp_assoc,Function.comp_assoc,Function.comp_assoc,ha,hb,hc]
  ring

def d2 (x y : Vec n R) (i j : Fin n) := x i*y j-x j*y i
def d3 (x y z : Vec n R) (i j k : Fin n) :=
  x i*d2 y z j k - x j*d2 y z i k + x k*d2 y z i j
def d4 (x y z u : Vec 4 R) :=
  x 0*d3 y z u 1 2 3 - x 1*d3 y z u 0 2 3 + x 2*d3 y z u 0 1 3 - x 3*d3 y z u 0 1 2


def permForm (L : Form n e) (p : Equiv.Perm (Fin e)) : Form n e :=
  L.map fun z => (z.1 ∘ p,z.2)

lemma bracket_perm (L : Form n e) (p : Equiv.Perm (Fin e)) (v : Rows n e R) :
    bracket (permForm L p) v = bracket L (v ∘ p.symm) := by
  simp only [bracket,permForm,weigh,List.map_map]
  congr 1
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply]
  congr 1
  exact Fintype.prod_equiv p _ _ fun i => by simp

def A5 : Form 3 5 :=
  [(![0,1,2,0,0],1),(![0,2,1,0,0],-1),(![1,0,2,0,0],-1),
   (![1,2,0,0,0],1),(![2,0,1,0,0],1),(![2,1,0,0,0],-1)]
def fA5 (v : Rows 3 5 R) := d3 (v 0) (v 1) (v 2) 0 1 2 * v 3 0 * v 4 0
lemma bracket_A5 (v : Rows 3 5 R) : bracket A5 v = fA5 v := by
  simp [bracket,weigh,A5,Fin.prod_univ_succ,fA5,d3,d2]
  ring

def C5 : Form 3 5 :=
  [(![0,1,2,0,1],1),(![0,1,2,1,0],-1),(![0,2,1,0,1],-1),
   (![0,2,1,1,0],1),(![1,0,2,0,1],-1),(![1,0,2,1,0],1),
   (![1,2,0,0,1],1),(![1,2,0,1,0],-1),(![2,0,1,0,1],1),
   (![2,0,1,1,0],-1),(![2,1,0,0,1],-1),(![2,1,0,1,0],1)]
def fC5 (v : Rows 3 5 R) := d3 (v 0) (v 1) (v 2) 0 1 2 * d2 (v 3) (v 4) 0 1
lemma bracket_C5 (v : Rows 3 5 R) : bracket C5 v = fC5 v := by
  simp [bracket,weigh,C5,Fin.prod_univ_succ,fC5,d3,d2]
  ring

def A6 : Form 4 6 :=
  [(![0,1,2,0,1,0],1),(![0,1,2,1,0,0],-1),(![0,2,1,0,1,0],-1),
   (![0,2,1,1,0,0],1),(![1,0,2,0,1,0],-1),(![1,0,2,1,0,0],1),
   (![1,2,0,0,1,0],1),(![1,2,0,1,0,0],-1),(![2,0,1,0,1,0],1),
   (![2,0,1,1,0,0],-1),(![2,1,0,0,1,0],-1),(![2,1,0,1,0,0],1)]
def fA6 (v : Rows 4 6 R) := d3 (v 0) (v 1) (v 2) 0 1 2 * d2 (v 3) (v 4) 0 1 * v 5 0
lemma bracket_A6 (v : Rows 4 6 R) : bracket A6 v = fA6 v := by
  simp [bracket,weigh,A6,Fin.prod_univ_succ,fA6,d3,d2]
  ring

def B6 : Form 4 6 :=
  [(![0,1,2,3,0,0],1),(![0,1,3,2,0,0],-1),(![0,2,1,3,0,0],-1),
   (![0,2,3,1,0,0],1),(![0,3,1,2,0,0],1),(![0,3,2,1,0,0],-1),
   (![1,0,2,3,0,0],-1),(![1,0,3,2,0,0],1),(![1,2,0,3,0,0],1),
   (![1,2,3,0,0,0],-1),(![1,3,0,2,0,0],-1),(![1,3,2,0,0,0],1),
   (![2,0,1,3,0,0],1),(![2,0,3,1,0,0],-1),(![2,1,0,3,0,0],-1),
   (![2,1,3,0,0,0],1),(![2,3,0,1,0,0],1),(![2,3,1,0,0,0],-1),
   (![3,0,1,2,0,0],-1),(![3,0,2,1,0,0],1),(![3,1,0,2,0,0],1),
   (![3,1,2,0,0,0],-1),(![3,2,0,1,0,0],-1),(![3,2,1,0,0,0],1)]
def fB6 (v : Rows 4 6 R) := d4 (v 0) (v 1) (v 2) (v 3) * v 4 0 * v 5 0
lemma bracket_B6 (v : Rows 4 6 R) : bracket B6 v = fB6 v := by
  simp [bracket,weigh,B6,Fin.prod_univ_succ,fB6,d4,d3,d2]
  ring

def A7 : Form 4 7 :=
  [(![0,1,2,3,0,1,0],1),(![0,1,2,3,1,0,0],-1),(![0,1,3,2,0,1,0],-1),
   (![0,1,3,2,1,0,0],1),(![0,2,1,3,0,1,0],-1),(![0,2,1,3,1,0,0],1),
   (![0,2,3,1,0,1,0],1),(![0,2,3,1,1,0,0],-1),(![0,3,1,2,0,1,0],1),
   (![0,3,1,2,1,0,0],-1),(![0,3,2,1,0,1,0],-1),(![0,3,2,1,1,0,0],1),
   (![1,0,2,3,0,1,0],-1),(![1,0,2,3,1,0,0],1),(![1,0,3,2,0,1,0],1),
   (![1,0,3,2,1,0,0],-1),(![1,2,0,3,0,1,0],1),(![1,2,0,3,1,0,0],-1),
   (![1,2,3,0,0,1,0],-1),(![1,2,3,0,1,0,0],1),(![1,3,0,2,0,1,0],-1),
   (![1,3,0,2,1,0,0],1),(![1,3,2,0,0,1,0],1),(![1,3,2,0,1,0,0],-1),
   (![2,0,1,3,0,1,0],1),(![2,0,1,3,1,0,0],-1),(![2,0,3,1,0,1,0],-1),
   (![2,0,3,1,1,0,0],1),(![2,1,0,3,0,1,0],-1),(![2,1,0,3,1,0,0],1),
   (![2,1,3,0,0,1,0],1),(![2,1,3,0,1,0,0],-1),(![2,3,0,1,0,1,0],1),
   (![2,3,0,1,1,0,0],-1),(![2,3,1,0,0,1,0],-1),(![2,3,1,0,1,0,0],1),
   (![3,0,1,2,0,1,0],-1),(![3,0,1,2,1,0,0],1),(![3,0,2,1,0,1,0],1),
   (![3,0,2,1,1,0,0],-1),(![3,1,0,2,0,1,0],1),(![3,1,0,2,1,0,0],-1),
   (![3,1,2,0,0,1,0],-1),(![3,1,2,0,1,0,0],1),(![3,2,0,1,0,1,0],-1),
   (![3,2,0,1,1,0,0],1),(![3,2,1,0,0,1,0],1),(![3,2,1,0,1,0,0],-1)]
def fA7 (v : Rows 4 7 R) := d4 (v 0) (v 1) (v 2) (v 3) * d2 (v 4) (v 5) 0 1 * v 6 0
lemma bracket_A7 (v : Rows 4 7 R) : bracket A7 v = fA7 v := by
  simp [bracket,weigh,A7,Fin.prod_univ_succ,fA7,d4,d3,d2]
  ring

def p50 : Equiv.Perm (Fin 5) := ⟨![4,1,0,2,3], ![2,1,3,4,0], by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩
def q50 : Equiv.Perm (Fin 5) := ⟨![1,3,2,4,0], ![4,0,2,1,3], by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩
def p51 : Equiv.Perm (Fin 5) := ⟨![1,3,0,2,4], ![2,0,3,1,4], by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩
def q51 : Equiv.Perm (Fin 5) := ⟨![1,3,4,2,0], ![4,0,3,1,2], by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩
def p60 : Equiv.Perm (Fin 6) := ⟨![5,2,4,1,0,3], ![4,3,1,5,2,0], by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩
def q60 : Equiv.Perm (Fin 6) := ⟨![2,3,1,0,4,5], ![3,2,0,1,4,5], by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩
def p61 : Equiv.Perm (Fin 6) := ⟨![5,1,2,0,4,3], ![3,1,2,5,4,0], by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩
def q61 : Equiv.Perm (Fin 6) := ⟨![3,1,4,5,2,0], ![5,1,4,0,2,3], by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩
def p70 : Equiv.Perm (Fin 7) := ⟨![0,5,4,2,6,1,3], ![0,5,3,6,2,1,4], by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩
def q70 : Equiv.Perm (Fin 7) := ⟨![2,3,4,5,6,0,1], ![5,6,0,1,2,3,4], by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩
def p71 : Equiv.Perm (Fin 7) := ⟨![4,2,1,6,0,5,3], ![4,2,1,6,0,5,3], by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩
def q71 : Equiv.Perm (Fin 7) := ⟨![1,4,3,5,0,2,6], ![4,0,5,2,1,3,6], by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩
def p72 : Equiv.Perm (Fin 7) := ⟨![1,5,4,6,0,2,3], ![4,0,5,6,2,1,3], by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩
def q72 : Equiv.Perm (Fin 7) := ⟨![2,0,6,4,3,5,1], ![1,6,0,4,3,5,2], by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩
def p73 : Equiv.Perm (Fin 7) := ⟨![6,5,0,1,2,3,4], ![2,3,4,5,6,1,0], by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩
def q73 : Equiv.Perm (Fin 7) := ⟨![5,0,6,1,2,4,3], ![1,3,4,6,5,0,2], by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩
def H5 (p q : Equiv.Perm (Fin 5)) (T : Cube 3 R) :=
  hwvEval A5 (permForm A5 p) (permForm C5 q) T
def fast5 (p q : Equiv.Perm (Fin 5)) (T : Cube 3 R) :=
  weigh A5 fun a => weigh A5 fun b => fC5 (fun j k => T (a (q.symm j),b (p (q.symm j)),k))
lemma H5_fast (p q : Equiv.Perm (Fin 5)) (T : Cube 3 R) : H5 p q T = fast5 p q T := by
  simp only [H5,hwvEval,bracket_perm,bracket_C5]
  simp only [fast5,permForm,weigh,List.map_map,Function.comp_def]
def H6 (p q : Equiv.Perm (Fin 6)) (T : Cube 4 R) :=
  hwvEval A6 (permForm B6 p) (permForm B6 q) T
def fast6 (p q : Equiv.Perm (Fin 6)) (T : Cube 4 R) :=
  weigh A6 fun a => weigh B6 fun b => fB6 (fun j k => T (a (q.symm j),b (p (q.symm j)),k))
lemma H6_fast (p q : Equiv.Perm (Fin 6)) (T : Cube 4 R) : H6 p q T = fast6 p q T := by
  simp only [H6,hwvEval,bracket_perm,bracket_B6]
  simp only [fast6,permForm,weigh,List.map_map,Function.comp_def]
def H7 (p q : Equiv.Perm (Fin 7)) (T : Cube 4 R) :=
  hwvEval A7 (permForm A7 p) (permForm A7 q) T
def fast7 (p q : Equiv.Perm (Fin 7)) (T : Cube 4 R) :=
  weigh A7 fun a => weigh A7 fun b => fA7 (fun j k => T (a (q.symm j),b (p (q.symm j)),k))
lemma H7_fast (p q : Equiv.Perm (Fin 7)) (T : Cube 4 R) : H7 p q T = fast7 p q T := by
  simp only [H7,hwvEval,bracket_perm,bracket_A7]
  simp only [fast7,permForm,weigh,List.map_map,Function.comp_def]

lemma d4_det (a b c d : Vec 4 R) :
    d4 a b c d = (of ![a,b,c,d]).det := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ,det_fin_three,submatrix_apply,Fin.succAbove,d4,d3,d2]
  ring

lemma three_det (a b c : Vec 3 R) :
    d3 a b c 0 1 2 = (of ![a,b,c]).det := by
  simp [det_fin_three,d3,d2]; ring

def lower (g : Mat n R) := ∀ i j, i < j → g i j = 0

lemma cov_1 [NeZero n] {g : Mat n R} (h : lower g) (x : Vec n R) :
    transform g x 0 = g 0 0 * x 0 := by
  apply Fintype.sum_eq_single (f := fun i => g 0 i * x i) 0
  exact fun i hi => by rw [h _ _ (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hi)),zero_mul]

lemma cov_4 (g : Mat 4 R) (a b c d : Vec 4 R) :
    d4 (transform g a) (transform g b) (transform g c) (transform g d) =
      g.det * d4 a b c d := by
  have e : of ![transform g a,transform g b,transform g c,transform g d] =
      of ![a,b,c,d] * gᵀ := by
    ext i j; fin_cases i <;> simp [transform,mulVec,dotProduct,Matrix.mul_apply,mul_comm]
  rw [d4_det,d4_det,e,det_mul,det_transpose,mul_comm]

lemma cov_3 (g : Mat 3 R) (a b c : Vec 3 R) :
    d3 (transform g a) (transform g b) (transform g c) 0 1 2 = g.det * d3 a b c 0 1 2 := by
  have e : of ![transform g a,transform g b,transform g c] = of ![a,b,c] * gᵀ := by
    ext i j; fin_cases i <;> simp [transform,mulVec,dotProduct,Matrix.mul_apply,mul_comm]
  rw [three_det,three_det,e,det_mul,det_transpose,mul_comm]

lemma cov_2_three {g : Mat 3 R} (h : lower g) (a b : Vec 3 R) :
    d2 (transform g a) (transform g b) 0 1 = g 0 0*g 1 1*d2 a b 0 1 := by
  simp [d2,transform,mulVec,dotProduct,Fin.sum_univ_three,h 0 1 (by decide),
    h 0 2 (by decide),h 1 2 (by decide)]
  ring

lemma cov_2_four {g : Mat 4 R} (h : lower g) (a b : Vec 4 R) :
    d2 (transform g a) (transform g b) 0 1 = g 0 0*g 1 1*d2 a b 0 1 := by
  simp [d2,transform,mulVec,dotProduct,Fin.sum_univ_four,h 0 1 (by decide),
    h 0 2 (by decide),h 1 2 (by decide),h 0 3 (by decide),h 1 3 (by decide)]
  ring

lemma cov_3_four {g : Mat 4 R} (h : lower g) (a b c : Vec 4 R) :
    d3 (transform g a) (transform g b) (transform g c) 0 1 2 =
      g 0 0*g 1 1*g 2 2*d3 a b c 0 1 2 := by
  simp [d3,d2,transform,mulVec,dotProduct,Fin.sum_univ_four,h 0 1 (by decide),
    h 0 2 (by decide),h 1 2 (by decide),h 0 3 (by decide),h 1 3 (by decide),h 2 3 (by decide)]
  ring

lemma perm_cov {L : Form n e} {g : Mat n R} {c : R} (h : covariant L g c)
    (p : Equiv.Perm (Fin e)) : covariant (permForm L p) g c := by
  intro v
  rw [bracket_perm,bracket_perm,Function.comp_assoc,h]

theorem weights_5 {g : Mat 3 R} (h : lower g) :
    covariant A5 g (g.det*g 0 0^2) ∧ covariant C5 g (g.det*g 0 0*g 1 1) := by
  constructor
  · intro v
    simp only [bracket_A5,fA5,Function.comp_apply,cov_3,cov_1 h]; ring
  · intro v
    simp only [bracket_C5,fC5,Function.comp_apply,cov_3,cov_2_three h]; ring

theorem weights_67 {g : Mat 4 R} (h : lower g) :
    covariant A6 g (g 0 0^3*g 1 1^2*g 2 2) ∧ covariant B6 g (g.det*g 0 0^2) ∧
      covariant A7 g (g.det*g 0 0^2*g 1 1) := by
  refine ⟨fun v => ?_,fun v => ?_,fun v => ?_⟩
  · simp only [bracket_A6,fA6,Function.comp_apply,cov_3_four h,cov_2_four h,cov_1 h]; ring
  · simp only [bracket_B6,fB6,Function.comp_apply,cov_4,cov_1 h]; ring
  · simp only [bracket_A7,fA7,Function.comp_apply,cov_4,cov_2_four h,cov_1 h]; ring


def skip7 (v : Rows 4 7 ℤ) : ℤ :=
  if v 6 0 = 0 then 0 else if d2 (v 4) (v 5) 0 1 = 0 then 0 else fA7 v
lemma skip7_eq : skip7 = @fA7 ℤ _ := by
  ext v
  unfold skip7 fA7
  split_ifs with a b <;> simp [*]

lemma dup301 (a c : Vec 3 R) :
    d3 a a c 0 1 2 = 0 := by
  rw [three_det]
  exact det_zero_of_row_eq (show (0 : Fin 3) ≠ 1 by decide) rfl
lemma dup302 (a b : Vec 3 R) :
    d3 a b a 0 1 2 = 0 := by
  rw [three_det]
  exact det_zero_of_row_eq (show (0 : Fin 3) ≠ 2 by decide) rfl
lemma dup312 (a b : Vec 3 R) :
    d3 a b b 0 1 2 = 0 := by
  rw [three_det]
  exact det_zero_of_row_eq (show (1 : Fin 3) ≠ 2 by decide) rfl
def order50 : (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) ≃ (Fin 5 → Fin 3) where
  toFun z := ![z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2]
  invFun z := (z 0,z 1,z 2,z 3,z 4)
  left_inv _ := rfl
  right_inv z := by ext i; fin_cases i <;> rfl
def order51 : (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) ≃ (Fin 5 → Fin 3) where
  toFun z := ![z.2.2.1,z.1,z.2.1,z.2.2.2.1,z.2.2.2.2]
  invFun z := (z 1,z 2,z 0,z 3,z 4)
  left_inv _ := rfl
  right_inv z := by ext i; fin_cases i <;> rfl
lemma dup401 (a c d : Vec 4 R) :
    d4 a a c d = 0 := by
  rw [d4_det]
  exact det_zero_of_row_eq (show (0 : Fin 4) ≠ 1 by decide) rfl
lemma dup402 (a b d : Vec 4 R) :
    d4 a b a d = 0 := by
  rw [d4_det]
  exact det_zero_of_row_eq (show (0 : Fin 4) ≠ 2 by decide) rfl
lemma dup403 (a b c : Vec 4 R) :
    d4 a b c a = 0 := by
  rw [d4_det]
  exact det_zero_of_row_eq (show (0 : Fin 4) ≠ 3 by decide) rfl
lemma dup412 (a b d : Vec 4 R) :
    d4 a b b d = 0 := by
  rw [d4_det]
  exact det_zero_of_row_eq (show (1 : Fin 4) ≠ 2 by decide) rfl
lemma dup413 (a b c : Vec 4 R) :
    d4 a b c b = 0 := by
  rw [d4_det]
  exact det_zero_of_row_eq (show (1 : Fin 4) ≠ 3 by decide) rfl
lemma dup423 (a b c : Vec 4 R) :
    d4 a b c c = 0 := by
  rw [d4_det]
  exact det_zero_of_row_eq (show (2 : Fin 4) ≠ 3 by decide) rfl
def order60 : (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 6 → Fin 4) where
  toFun z := ![z.2.2.2.2.1,z.2.2.1,z.2.2.2.2.2,z.2.2.2.1,z.1,z.2.1]
  invFun z := (z 4,z 5,z 1,z 3,z 0,z 2)
  left_inv _ := rfl
  right_inv z := by ext i; fin_cases i <;> rfl
def order61 : (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 6 → Fin 4) where
  toFun z := ![z.2.2.2.2.1,z.2.2.1,z.2.1,z.1,z.2.2.2.2.2,z.2.2.2.1]
  invFun z := (z 3,z 2,z 1,z 5,z 0,z 4)
  left_inv _ := rfl
  right_inv z := by ext i; fin_cases i <;> rfl

lemma split3 (a b c : Fin 3) (ha : a ≠ b) (hb : a ≠ c) (hc : b ≠ c)
    (f : Fin 3 → R) : ∑ i, f i = f a + f b + f c := by
  have hi : Function.Injective ![a,b,c] := by
    intro i j; fin_cases i <;> fin_cases j <;> simp <;> grind
  let p := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)
  rw [← Equiv.sum_comp p f, Fin.sum_univ_three]
  rfl

lemma rot3 {l : ℕ} (a b c : Vec l R) (i j k : Fin l) : d3 c a b i j k = d3 a b c i j k := by
  unfold d3 d2; ring
lemma flip3 {l : ℕ} (a b c : Vec l R) (i j k : Fin l) : d3 c b a i j k = -d3 a b c i j k := by
  unfold d3 d2; ring

def term50 (u v w : Rows 3 3 R) (a b c x y : Fin 3) :=
  d3 (u a) (u b) (u c) 0 1 2 * u x 0 * u y 0 *
  (d3 (v c) (v b) (v x) 0 1 2 * v y 0 * v a 0) *
  (d3 (w y) (w a) (w c) 0 1 2 * d2 (w b) (w x) 0 1)

def term51 (u v w : Rows 3 3 R) (a b c x y : Fin 3) :=
  d3 (u c) (u a) (u b) 0 1 2 * u x 0 * u y 0 *
  (d3 (v b) (v c) (v x) 0 1 2 * v a 0 * v y 0) *
  (d3 (w y) (w c) (w x) 0 1 2 * d2 (w a) (w b) 0 1)

lemma cancel5 (u v w : Rows 3 3 R) (a b c : Fin 3) :
    (∑ x, ∑ y, term50 u v w a b c x y) + (∑ x, ∑ y, term51 u v w a b c x y) = 0 := by
  by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · obtain ⟨ha,hb,hc⟩ := h
    simp only [split3 a b c ha hb hc,term50,term51,dup301,dup302,dup312,
      zero_mul,mul_zero,zero_add,add_zero]
    rw [rot3 (u a) (u b) (u c),flip3 (v a) (v b) (v c),rot3 (v c) (v a) (v b),
      rot3 (v a) (v b) (v c),flip3 (w c) (w a) (w b),rot3 (w c) (w a) (w b),rot3 (w a) (w b) (w c)]
    unfold d2; ring
  · simp only [ne_eq,not_and_or,not_not] at h
    rcases h with h|h|h <;> subst_vars <;> simp [term50,term51,dup301,dup302,dup312]

theorem gct_gap_G1_3x3x3_e5_exact_Z_vanish (u v w : Rows 3 3 R) :
    H5 p50 q50 (sumTensor u v w) + H5 p51 q51 (sumTensor u v w) = 0 := by
  simp only [H5,hwv_pure,bracket_perm,bracket_A5,bracket_C5]
  rw [← Equiv.sum_comp order50,← Equiv.sum_comp order51]
  simp only [Fintype.sum_prod_type]
  simp [order50,order51,p50,p51,q50,q51,fA5,fC5,Equiv.coe_fn_mk]
  rw [← sum_add_distrib]
  apply sum_eq_zero; intro a _
  rw [← sum_add_distrib]
  apply sum_eq_zero; intro b _
  rw [← sum_add_distrib]
  exact sum_eq_zero fun c _ => cancel5 u v w a b c


lemma split4 (a b c d : Fin 4) (h : Function.Injective ![a,b,c,d]) (f : Fin 4 → R) :
    ∑ i, f i = f a + f b + f c + f d := by
  let p := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h)
  rw [← Equiv.sum_comp p f, Fin.sum_univ_four]
  rfl

lemma rot4 (a b c d : Vec 4 R) : d4 a d b c = d4 a b c d := by
  unfold d4 d3 d2; ring

lemma mid4 (a b c d : Vec 4 R) : d4 a c b d = -d4 a b c d := by
  unfold d4 d3 d2; ring

lemma end4 (a b c d : Vec 4 R) : d4 d b c a = -d4 a b c d := by
  unfold d4 d3 d2; ring

lemma dup32 (a b : Vec 4 R) : d3 a b a 0 1 2 = 0 := by
  unfold d3 d2; ring

def term60 (u v w : Rows 4 4 R) (a b c d x y : Fin 4) :=
  d3 (u x) (u c) (u y) 0 1 2 * d2 (u d) (u a) 0 1 * u b 0 *
  (d4 (v a) (v d) (v c) (v b) * v y 0 * v x 0) *
  (d4 (w d) (w y) (w x) (w c) * w a 0 * w b 0)

def term61 (u v w : Rows 4 4 R) (a b c d x y : Fin 4) :=
  d3 (u x) (u c) (u b) 0 1 2 * d2 (u a) (u y) 0 1 * u d 0 *
  (d4 (v a) (v c) (v b) (v d) * v y 0 * v x 0) *
  (d4 (w d) (w c) (w y) (w x) * w b 0 * w a 0)

def common (u v w : Rows 4 4 R) (a b c d : Fin 4) :=
  d3 (u a) (u c) (u b) 0 1 2 * (d4 (v a) (v d) (v c) (v b) * v b 0 * v a 0) *
    (d4 (w d) (w b) (w a) (w c) * w a 0 * w b 0)

def pairSum (u v w : Rows 4 4 R) (a b c d : Fin 4) :=
  (∑ x, ∑ y, term60 u v w a b c d x y) + (∑ x, ∑ y, term61 u v w a b c d x y)

lemma reduce6 (u v w : Rows 4 4 R) (a b c d : Fin 4) :
    pairSum u v w a b c d = common u v w a b c d *
      (2 * d2 (u d) (u a) 0 1 * u b 0 + d2 (u a) (u b) 0 1 * u d 0) := by
  by_cases h : Function.Injective ![a,b,c,d]
  · simp only [pairSum,split4 a b c d h,term60,term61,common,dup401,dup402,dup403,
      dup412,dup413,dup423,dup32,mul_zero,zero_mul,add_zero,zero_add]
    rw [flip3 (u a) (u c) (u b),mid4 (w d) (w b) (w a) (w c),
      rot4 (v a) (v c) (v b) (v d),rot4 (w d) (w b) (w a) (w c)]
    ring
  · rw [four_distinct] at h
    simp only [ne_eq,not_and_or,not_not] at h
    rcases h with h|h|h|h|h|h <;> subst_vars <;>
      simp [pairSum,term60,term61,common,dup401,dup402,dup403,dup412,dup413,dup423]

lemma cramer (a b d : Vec 4 R) :
    d2 d a 0 1*b 0 - d2 d b 0 1*a 0 + d2 a b 0 1*d 0 = 0 := by
  unfold d2; ring

lemma cancel6 (u v w : Rows 4 4 R) (a b c d : Fin 4) :
    pairSum u v w a b c d + pairSum u v w b a c d = 0 := by
  have h : common u v w b a c d = -common u v w a b c d := by
    unfold common
    rw [flip3 (u a) (u c) (u b),end4 (v a) (v d) (v c) (v b),
      mid4 (w d) (w b) (w a) (w c)]
    ring
  have hd : d2 (u b) (u a) 0 1 = -d2 (u a) (u b) 0 1 := by unfold d2; ring
  rw [reduce6,reduce6,h,hd]
  linear_combination (2 * common u v w a b c d) * cramer (u a) (u b) (u d)

theorem gct_gap_G2_mm2_e6_cramer_vanish (u v w : Rows 4 4 R) :
    H6 p60 q60 (sumTensor u v w) + H6 p61 q61 (sumTensor u v w) = 0 := by
  have hs : (∑ a, ∑ b, ∑ c, ∑ d, pairSum u v w a b c d) = 0 := by
    rw [← sum_product']
    apply sum_involution (fun i _ => i.swap)
    · rintro ⟨a,b⟩ _; simp only [Prod.swap,← sum_add_distrib,cancel6,sum_const_zero]
    · rintro ⟨a,b⟩ _ h he
      have : a = b := (congrArg Prod.snd he)
      subst b
      exact h (by simp [reduce6,common,dup403])
    · simp
    · simp
  simp only [H6,hwv_pure,bracket_perm,bracket_A6,bracket_B6]
  rw [← Equiv.sum_comp order60,← Equiv.sum_comp order61]
  simp only [Fintype.sum_prod_type]
  have he (a b c d x y) : order60 (a,b,c,d,x,y) = ![x,c,y,d,a,b] := rfl
  have hf (a b c d x y) : order61 (a,b,c,d,x,y) = ![x,c,b,a,y,d] := rfl
  simp [he,hf,p60,p61,q60,q61,fA6,fB6,Equiv.coe_fn_mk]
  unfold pairSum at hs
  simpa only [sum_add_distrib,term60,term61] using hs


structure Change (n : ℕ) where
  a : Mat n ℤ
  b : Mat n ℤ
  c : Mat n ℤ
def good {n : ℕ} (g : Change n) : Prop := g.a.det ≠ 0 ∧ g.b.det ≠ 0 ∧ g.c.det ≠ 0

def unitSum (g : Change n) : Cube n ℤ := sumTensor g.aᵀ g.bᵀ g.cᵀ
def edges3 : Fin 11 → Coords (Fin 3) := ![(0,0,0),(1,1,0),(2,2,0),(0,1,1),(1,2,1),
  (2,0,1),(0,2,2),(1,0,2),(2,1,2),(0,0,1),(1,2,2)]
def edges4 : Fin 8 → Coords (Fin 4) := ![(0,0,0),(0,1,1),(1,2,0),(1,3,1),
  (2,0,2),(2,1,3),(3,2,2),(3,3,3)]
def edgeSum (g : Change n) (l : Fin r → Coords (Fin n)) :=
  sumTensor (fun i => g.aᵀ (l i).1) (fun i => g.bᵀ (l i).2.1) (fun i => g.cᵀ (l i).2.2)

def g30 : Change 3 := ⟨!![-1,0,0;-1,-1,-1;-1,1,-1],
  !![-1,-1,1;0,-1,0;0,-1,1],
  !![0,1,1;1,-1,1;-1,1,1]⟩
lemma good30 : good g30 := by
  unfold good
  decide +kernel
def pt30 : Cube 3 ℤ := fun x => ![![![1,-2,0],![1,-1,1],![0,-2,0]],![![2,-1,1],![2,1,1],![-1,-1,-1]],![![4,-5,5],![2,-1,3],![3,-3,5]]] x.1 x.2.1 x.2.2
lemma pt30_value : edgeSum g30 edges3 = pt30 := by
  funext x; revert x; decide +kernel
lemma v30_0 : H5 p50 q50 pt30 = -24 := by
  rw [H5_fast]; decide +kernel
lemma v30_1 : H5 p51 q51 pt30 = -104 := by
  rw [H5_fast]; decide +kernel
def g31 : Change 3 := ⟨!![1,0,-1;0,1,-1;-1,-1,1],
  !![0,1,1;1,-1,1;-1,0,1],
  !![1,1,1;0,1,0;0,0,1]⟩
lemma good31 : good g31 := by
  unfold good
  decide +kernel
def pt31 : Cube 3 ℤ := fun x => ![![![0,1,0],![1,-1,2],![-1,0,1]],![![1,1,0],![1,0,3],![1,2,0]],![![-3,-2,-1],![-3,0,-4],![0,-1,-1]]] x.1 x.2.1 x.2.2
lemma pt31_value : edgeSum g31 edges3 = pt31 := by
  funext x; revert x; decide +kernel
lemma v31_0 : H5 p50 q50 pt31 = 0 := by
  rw [H5_fast]; decide +kernel
lemma v31_1 : H5 p51 q51 pt31 = -24 := by
  rw [H5_fast]; decide +kernel
def g32 : Change 3 := ⟨!![-1,-1,-1;1,1,-1;1,-1,1],
  !![1,-1,-1;1,1,1;-1,0,-1],
  !![1,1,0;-1,0,1;-1,1,1]⟩
lemma good32 : good g32 := by
  unfold good
  decide +kernel
def pt32 : Cube 3 ℤ := fun x => ![![![0,2,3],![-2,0,-1],![1,0,0]],![![0,0,-1],![2,-2,-1],![-1,2,2]],![![2,-2,-1],![0,0,-1],![-1,0,0]]] x.1 x.2.1 x.2.2
lemma pt32_value : unitSum g32 = pt32 := by
  funext x; revert x; decide +kernel
lemma v32_0 : H5 p50 q50 pt32 = -16 := by
  rw [H5_fast]; decide +kernel
lemma v32_1 : H5 p51 q51 pt32 = 16 := by
  rw [H5_fast]; decide +kernel
def g40 : Change 4 := ⟨!![-1,-1,0,0;-1,0,1,0;-1,0,0,0;1,0,-1,1],
  !![-1,-1,-1,-1;-1,1,-1,-1;-1,1,0,1;1,1,0,0],
  !![-1,-1,0,1;0,1,-1,1;0,0,-1,-1;0,0,0,1]⟩
lemma good40 : good g40 := by
  unfold good
  decide +kernel
def pt40 : Cube 4 ℤ := fun x => ![![![-4,2,0,0],![-2,0,0,0],![1,-2,0,0],![2,-1,0,0]],![![-3,1,2,-1],![1,1,0,1],![1,1,0,1],![3,-1,-2,1]],![![-2,1,0,0],![0,-1,0,0],![0,-1,0,0],![2,-1,0,0]],![![2,-1,0,0],![-2,-1,2,-2],![0,0,-1,0],![-3,1,2,-1]]] x.1 x.2.1 x.2.2
lemma pt40_value : edgeSum g40 edges4 = pt40 := by
  funext x; revert x; decide +kernel
lemma v40_0 : H6 p60 q60 pt40 = 0 := by
  rw [H6_fast]; decide +kernel
lemma v40_1 : H6 p61 q61 pt40 = 16 := by
  rw [H6_fast]; decide +kernel
def g42 : Change 4 := ⟨!![1,1,0,1;-1,1,-1,0;0,0,-1,0;1,-1,1,-1],
  !![1,-1,1,1;0,-1,1,-1;-1,0,-1,0;-1,-1,-1,0],
  !![0,0,0,1;-1,-1,0,-1;-1,-1,1,1;1,0,0,0]⟩
lemma good42 : good g42 := by
  unfold good
  decide +kernel
def pt42 : Cube 4 ℤ := fun x => ![![![1,-3,0,2],![-1,2,1,1],![0,2,1,-2],![0,3,2,-2]],![![1,-3,-2,0],![1,-2,0,1],![0,0,1,0],![1,-2,1,0]],![![1,-1,0,0],![1,-1,1,0],![0,0,1,0],![1,-1,2,0]],![![-2,4,0,0],![0,1,0,-1],![0,0,0,0],![-1,2,0,0]]] x.1 x.2.1 x.2.2
lemma pt42_value : edgeSum g42 edges4 = pt42 := by
  funext x; revert x; decide +kernel
lemma v42_0 : H6 p60 q60 pt42 = 4 := by
  rw [H6_fast]; decide +kernel
lemma v42_1 : H6 p61 q61 pt42 = 0 := by
  rw [H6_fast]; decide +kernel
def g43 : Change 4 := ⟨!![-1,1,-1,0;1,1,-1,1;1,0,1,-1;-1,-1,1,0],
  !![0,0,-1,0;-1,1,1,1;1,0,1,-1;-1,1,1,0],
  !![-1,1,1,0;0,1,0,-1;1,1,1,1;0,-1,1,0]⟩
lemma good43 : good g43 := by
  unfold good
  decide +kernel
def pt43 : Cube 4 ℤ := fun x => ![![![1,0,-1,0],![-1,1,2,1],![-2,-1,-2,0],![-2,0,1,2]],![![0,0,-2,-1],![4,2,4,0],![-3,0,0,1],![3,2,2,1]],![![1,0,1,1],![0,1,-2,-3],![-1,-1,2,0],![0,0,-1,-3]],![![-1,0,1,0],![-3,-3,-2,1],![4,1,0,0],![-2,-2,-1,0]]] x.1 x.2.1 x.2.2
lemma pt43_value : edgeSum g43 edges4 = pt43 := by
  funext x; revert x; decide +kernel
def g44 : Change 4 := ⟨!![-1,-1,0,0;1,-1,-1,-1;0,-1,0,0;-1,0,1,-1],
  !![1,1,-1,1;0,1,-1,1;-1,-1,-1,0;-1,0,1,0],
  !![1,1,-1,-1;-1,1,0,1;1,1,1,0;0,0,0,-1]⟩
lemma good44 : good g44 := by
  unfold good
  decide +kernel
def pt44 : Cube 4 ℤ := fun x => ![![![-2,-2,-2,0],![-1,-3,-1,0],![3,-1,3,0],![0,0,0,0]],![![4,-4,2,2],![2,-3,2,2],![-4,0,1,-1],![-2,2,-2,0]],![![0,-2,0,0],![0,-2,0,0],![1,-1,1,0],![-1,1,-1,0]],![![-4,0,0,0],![-2,-1,0,0],![3,-1,2,1],![3,-1,-1,0]]] x.1 x.2.1 x.2.2
lemma pt44_value : edgeSum g44 edges4 = pt44 := by
  funext x; revert x; decide +kernel
def g45 : Change 4 := ⟨!![0,1,0,1;-1,1,-1,-1;0,0,-1,0;-1,1,0,0],
  !![0,1,1,-1;1,0,1,0;1,0,-1,-1;1,-1,1,0],
  !![1,0,-1,-1;-1,-1,-1,0;-1,0,-1,0;0,-1,1,1]⟩
lemma good45 : good g45 := by
  unfold good
  decide +kernel
def pt45 : Cube 4 ℤ := fun x => ![![![1,-1,0,-2],![0,0,0,0],![1,0,0,-1],![0,1,0,1]],![![0,0,1,-1],![0,2,2,-1],![-3,0,0,2],![0,3,2,0]],![![1,1,1,-1],![1,1,1,-1],![-1,-1,-1,1],![1,1,1,-1]],![![0,-1,0,-1],![-1,1,1,0],![-1,1,1,0],![-1,2,1,1]]] x.1 x.2.1 x.2.2
lemma pt45_value : unitSum g45 = pt45 := by
  funext x; revert x; decide +kernel
lemma v45_0 : H6 p60 q60 pt45 = -6 := by
  rw [H6_fast]; decide +kernel
lemma v45_1 : H6 p61 q61 pt45 = 6 := by
  rw [H6_fast]; decide +kernel
section Border
variable {S : Type} [CommRing S]
lemma weigh_map {α : Type} (g : R →+* S) (l : List (α × ℤ)) (f : α → R) :
    g (weigh l f) = weigh l (fun x => g (f x)) := by
  unfold weigh
  rw [← List.sum_map_hom]; simp [Function.comp_def]

lemma hwv_map (g : R →+* S) (A B C : Form n e) (T : Cube n R) :
    g (hwvEval A B C T) = hwvEval A B C (g ∘ T) := by
  simp only [hwvEval,bracket,weigh_map,map_prod,Function.comp_apply]

def act (g : Change n) (T : Cube n R) : Cube n R := fun i =>
  ∑ x : Coords (Fin n), (g.a i.1 x.1 : R) * g.b i.2.1 x.2.1 * g.c i.2.2 x.2.2 * T x

def changeVec (a : Mat n ℤ) (x : Vec n R) : Vec n R := fun i => ∑ j, (a i j : R) * x j

lemma act_sum (g : Change n) (u v w : Rows n r R) :
    act g (sumTensor u v w) =
      sumTensor (changeVec g.a ∘ u) (changeVec g.b ∘ v) (changeVec g.c ∘ w) := by
  funext i
  simp only [act,sumTensor,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [Fintype.sum_prod_type,Function.comp_apply,changeVec]
  rw [sum_mul,sum_mul]
  apply sum_congr rfl; intro _ _
  conv_rhs => lhs; rw [mul_sum]
  rw [sum_mul]
  apply sum_congr rfl; intro _ _
  rw [mul_sum]
  apply sum_congr rfl; intro _ _
  ring

def standard (i : Fin n) : Vec n R := Pi.single i 1
def onEdges (l : Fin r → Coords (Fin n)) : Cube n R :=
  sumTensor (fun i => standard (l i).1) (fun i => standard (l i).2.1)
    (fun i => standard (l i).2.2)

lemma act_edges (g : Change n) (l : Fin r → Coords (Fin n)) :
    act g (onEdges l) = edgeSum g l := by
  rw [onEdges,act_sum]
  have he (a : Mat n ℤ) (b : Fin r → Fin n) :
      changeVec a ∘ (fun i => standard (b i)) = fun j => aᵀ (b j) := by
    ext i j; simp [changeVec,standard,Pi.single_apply,mul_ite]
  unfold edgeSum
  rw [he _ (fun i => (l i).1),he _ (fun i => (l i).2.1),he _ (fun i => (l i).2.2)]

lemma to_sum4 {T : Cube 4 ℚ} (hr : r ≤ 4) (h : TensorSize r T) :
    ∃ u v w : Rows 4 4 ℚ, T = sumTensor u v w := by
  obtain ⟨a,b,c,rfl⟩ := h
  let pad (u : Rows 4 r ℚ) (j : Fin 4) := if h : j.val < r then u ⟨j.val,h⟩ else 0
  refine ⟨pad a,pad b,pad c,?_⟩
  funext x
  rw [Finset.sum_apply,sumTensor]
  let p : Fin r → Fin 4 := Fin.castLE hr
  have hi : Function.Injective p := Fin.castLE_injective hr
  rw [← sum_subset (subset_univ (univ.image p)) (f := fun j => pad a j x.1 *
    pad b j x.2.1 * pad c j x.2.2) (by
      intro i _ hn
      have hh : ¬ i.val < r := fun h' => hn (mem_image.mpr ⟨⟨i.val,h'⟩,mem_univ _,rfl⟩)
      simp [pad,hh]),sum_image hi.injOn]
  apply sum_congr rfl
  intro i _
  simp [pad,p,rankOne]

def T_MM2 : Cube 4 ℚ := Int.castRingHom ℚ ∘ (onEdges edges4 : Cube 4 ℤ)

def obstruction (T : Cube 4 R) :=
  H6 p60 q60 (act g40 T) + H6 p61 q61 (act g40 T)

lemma obstruction_map (g : R →+* S) (T : Cube 4 R) :
    g (obstruction T) = obstruction (g ∘ T) := by
  have h : g ∘ act g40 T = act g40 (g ∘ T) := by
    ext; simp [act]
  simp only [obstruction,H6,map_add,hwv_map,h]

theorem borderTensorRank_mm2_ge_five : 5 ≤ borderTensorRank T_MM2 := by
  refine le_iInf fun r => le_iInf fun hr => ?_
  suffices 5 ≤ r by exact_mod_cast this
  by_contra! h
  have ev (T : Cube 4 ℚ) : MvPolynomial.eval T (obstruction MvPolynomial.X) = obstruction T := by
    rw [obstruction_map,show MvPolynomial.eval T ∘ MvPolynomial.X = T by ext; simp]
  have hz := hr (obstruction MvPolynomial.X) (by
    intro U hu
    obtain ⟨u,v,w,rfl⟩ := to_sum4 (by omega) hu
    rw [ev,obstruction,act_sum]
    exact gct_gap_G2_mm2_e6_cramer_vanish ..)
  rw [ev,T_MM2,← obstruction_map,obstruction,act_edges,pt40_value,v40_0,v40_1] at hz
  norm_num at hz
end Border

section Gaps
open Module
def restricted (H : Fin e → Cube n ℤ → ℤ) (T : Change n → Cube n ℤ) :=
  Submodule.span ℚ {v : Fin e → ℚ | ∃ g, good g ∧ v = fun i => (H i (T g) : ℚ)}

def evalRank (H : Fin e → Cube n ℤ → ℤ) (T : Change n → Cube n ℤ) :=
  finrank ℚ (restricted H T)

def minor (H : Fin e → Cube n ℤ → ℤ) (T : Change n → Cube n ℤ) (g : Fin e → Change n) :=
  of fun i j => H j (T (g i))

lemma full_evalRank {H : Fin e → Cube n ℤ → ℤ} {T : Change n → Cube n ℤ}
    {g : Fin e → Change n} (hg : ∀ i, good (g i)) (hd : (minor H T g).det ≠ 0) :
    evalRank H T = e := by
  let A := (Int.castRingHom ℚ).mapMatrix (minor H T g)
  have e1 : A.det ≠ 0 := by rw [← RingHom.map_det]; simpa using hd
  have h : Submodule.span ℚ (Set.range A.row) ≤ restricted H T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨g i,hg i,rfl⟩
  have hi := Submodule.finrank_mono h
  rw [← rank_eq_finrank_span_row,rank_of_det_ne_zero e1,Fintype.card_fin] at hi
  exact le_antisymm (by simpa [evalRank] using (restricted H T).finrank_le) hi

lemma pair_rank {H : Fin 2 → Cube n ℤ → ℤ} (hz : ∀ g, H 0 (unitSum g) + H 1 (unitSum g) = 0)
    {g : Change n} (hg : good g) (hn : H 0 (unitSum g) ≠ 0) :
    evalRank H unitSum = 1 := by
  have h : restricted H unitSum ≤ ℚ ∙ (![1,-1] : Fin 2 → ℚ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,_,rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨(H 0 (unitSum z):ℚ),?_⟩
    funext i
    fin_cases i
    · simp
    · simp; exact_mod_cast neg_eq_of_add_eq_zero_right (hz z)
  apply le_antisymm ((Submodule.finrank_mono h).trans ((finrank_span_le_card _).trans (by simp)))
  let v := fun i => (H i (unitSum g):ℚ)
  have hv : v ∈ restricted H unitSum := Submodule.subset_span ⟨g,hg,rfl⟩
  exact finrank_pos_iff.mpr ⟨⟨⟨v,hv⟩,0,fun he => hn (by
    have := congrFun (congrArg Subtype.val he) 0; simpa [v] using this)⟩⟩


def pair5 : Fin 2 → Cube 3 ℤ → ℤ := ![H5 p50 q50,H5 p51 q51]
def pair6 : Fin 2 → Cube 4 ℤ → ℤ := ![H6 p60 q60,H6 p61 q61]
def four7 : Fin 4 → Cube 4 ℤ → ℤ := ![H7 p70 q70,H7 p71 q71,H7 p72 q72,H7 p73 q73]
def hard3 (g : Change 3) := edgeSum g edges3
def hard4 (g : Change 4) := edgeSum g edges4

lemma det_pair (f g : Cube n ℤ → ℤ) (T : Change n → Cube n ℤ) (x y : Change n)
    {a b c d : ℤ} (h1 : f (T x) = a) (h2 : g (T x) = b) (h3 : f (T y) = c) (h4 : g (T y) = d) :
    (minor ![f,g] T ![x,y]).det = a*d-b*c := by
  subst a b c d; exact det_fin_two _
lemma pair_rank' {f j : Cube n ℤ → ℤ} (hz : ∀ g, f (unitSum g) + j (unitSum g) = 0)
    {g : Change n} (hg : good g) (hn : f (unitSum g) ≠ 0) :
    evalRank ![f,j] unitSum = 1 := pair_rank (H := ![f,j]) hz hg hn

theorem gap_G1 :
    good g32 ∧ H5 p50 q50 (unitSum g32) = -16 ∧
    (minor pair5 hard3 ![g30,g31]).det = 576 ∧
    evalRank pair5 unitSum = 1 ∧ evalRank pair5 hard3 = 2 := by
  have he := (congrArg (H5 p50 q50) pt32_value).trans v32_0
  have hd : (minor pair5 hard3 ![g30,g31]).det = 576 :=
    (det_pair (H5 p50 q50) (H5 p51 q51) hard3 g30 g31
      ((congrArg (H5 p50 q50) pt30_value).trans v30_0)
      ((congrArg (H5 p51 q51) pt30_value).trans v30_1)
      ((congrArg (H5 p50 q50) pt31_value).trans v31_0)
      ((congrArg (H5 p51 q51) pt31_value).trans v31_1)).trans (by decide)
  have hz (g : Change 3) : H5 p50 q50 (unitSum g) + H5 p51 q51 (unitSum g) = 0 :=
    gct_gap_G1_3x3x3_e5_exact_Z_vanish g.aᵀ g.bᵀ g.cᵀ
  have hg (i : Fin 2) : good (![g30,g31] i) := by
    fin_cases i
    · exact good30
    · exact good31
  exact ⟨good32,he,hd,pair_rank' hz good32 (he.trans_ne (by decide)),
    full_evalRank hg (hd.trans_ne (by decide))⟩

theorem gap_G2 :
    good g45 ∧ H6 p60 q60 (unitSum g45) = -6 ∧
    (minor pair6 hard4 ![g40,g42]).det = -64 ∧
    evalRank pair6 unitSum = 1 ∧ evalRank pair6 hard4 = 2 ∧ 5 ≤ borderTensorRank T_MM2 := by
  have he := (congrArg (H6 p60 q60) pt45_value).trans v45_0
  have hd : (minor pair6 hard4 ![g40,g42]).det = -64 :=
    (det_pair (H6 p60 q60) (H6 p61 q61) hard4 g40 g42
      ((congrArg (H6 p60 q60) pt40_value).trans v40_0)
      ((congrArg (H6 p61 q61) pt40_value).trans v40_1)
      ((congrArg (H6 p60 q60) pt42_value).trans v42_0)
      ((congrArg (H6 p61 q61) pt42_value).trans v42_1)).trans (by decide)
  have hz (g : Change 4) : H6 p60 q60 (unitSum g) + H6 p61 q61 (unitSum g) = 0 :=
    gct_gap_G2_mm2_e6_cramer_vanish g.aᵀ g.bᵀ g.cᵀ
  have hg (i : Fin 2) : good (![g40,g42] i) := by
    fin_cases i
    · exact good40
    · exact good42
  exact ⟨good45,he,hd,pair_rank' hz good45 (he.trans_ne (by decide)),
    full_evalRank hg (hd.trans_ne (by decide)),borderTensorRank_mm2_ge_five⟩

def rows7 : Fin 4 → Change 4 := ![g40,g42,g43,g44]

lemma goodRows7 (i) : good (rows7 i) := by
  fin_cases i
  · exact good40
  · exact good42
  · exact good43
  · exact good44

def values7 : Mat 4 ℤ := !![480,-400,24,40;-128,60,0,20;40,0,0,-40;320,288,0,-224]
lemma values7_det : values7.det = -35389440 := by decide +kernel
end Gaps


section Column
open Equiv
/-- Alternation on a column of a tableau. -/
def alternate (f : Perm (Fin r) → R) :=
  ∑ σ, (↑(Perm.sign σ) : ℤ) • f σ

/-- Within one symmetric factor the two positions are interchangeable. -/
theorem row_length_pigeonhole {d : ℕ} [IsDomain R] [CharZero R]
    (slots : Fin r → Fin e × Fin d) (f : Perm (Fin r) → R)
    (h : ∀ i j, (slots i).1 = (slots j).1 → ∀ σ, f (swap i j * σ) = f σ)
    (ha : alternate f ≠ 0) : r ≤ e := by
  by_contra! hn
  have hi : ¬Function.Injective (fun i => (slots i).1) := by
    intro hinj
    have := Fintype.card_le_of_injective _ hinj
    simp at this
    omega
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hi
  have he : alternate f = -alternate f := by
    unfold alternate
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft (swap i j)) (fun σ => (↑(Perm.sign σ) : ℤ) • f σ)]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    simp [h i j hij,Perm.sign_swap hne]
  have hz : (2:R)*alternate f = 0 := by rw [two_mul,← sub_neg_eq_add,← he,sub_self]
  exact (mul_ne_zero (by norm_num : (2:R) ≠ 0) ha) hz
end Column

lemma values7_rank (he : minor four7 hard4 rows7 = values7) :
    (minor four7 hard4 rows7).det = -35389440 ∧ evalRank four7 hard4 = 4 := by
  have hd := (congrArg Matrix.det he).trans values7_det
  exact ⟨hd,full_evalRank goodRows7 (hd.trans_ne (by decide))⟩


lemma assemble7 (f0 f1 f2 f3 : Cube 4 ℤ → ℤ) (T : Change 4 → Cube 4 ℤ)
    (t0 t1 t2 t3 : Change 4)
    (h00 : f0 (T t0) = 480)
    (h01 : f1 (T t0) = -400)
    (h02 : f2 (T t0) = 24)
    (h03 : f3 (T t0) = 40)
    (h10 : f0 (T t1) = -128)
    (h11 : f1 (T t1) = 60)
    (h12 : f2 (T t1) = 0)
    (h13 : f3 (T t1) = 20)
    (h20 : f0 (T t2) = 40)
    (h21 : f1 (T t2) = 0)
    (h22 : f2 (T t2) = 0)
    (h23 : f3 (T t2) = -40)
    (h30 : f0 (T t3) = 320)
    (h31 : f1 (T t3) = 288)
    (h32 : f2 (T t3) = 0)
    (h33 : f3 (T t3) = -224)
    : minor ![f0,f1,f2,f3] T ![t0,t1,t2,t3] = values7 := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h02
  · exact h03
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h30
  · exact h31
  · exact h32
  · exact h33

lemma w0_0 : H7 p70 q70 pt40 = 480 := by
  rw [H7_fast,fast7,← skip7_eq]; decide +kernel
lemma w0_1 : H7 p71 q71 pt40 = -400 := by
  rw [H7_fast,fast7,← skip7_eq]; decide +kernel
lemma w0_2 : H7 p72 q72 pt40 = 24 := by
  rw [H7_fast,fast7,← skip7_eq]; decide +kernel
lemma w0_3 : H7 p73 q73 pt40 = 40 := by
  rw [H7_fast,fast7,← skip7_eq]; decide +kernel
lemma w2_0 : H7 p70 q70 pt42 = -128 := by
  rw [H7_fast,fast7,← skip7_eq]; decide +kernel
lemma w2_1 : H7 p71 q71 pt42 = 60 := by
  rw [H7_fast,fast7,← skip7_eq]; decide +kernel
lemma w2_2 : H7 p72 q72 pt42 = 0 := by
  rw [H7_fast,fast7,← skip7_eq]; decide +kernel
lemma w2_3 : H7 p73 q73 pt42 = 20 := by
  rw [H7_fast,fast7,← skip7_eq]; decide +kernel
lemma w3_0 : H7 p70 q70 pt43 = 40 := by
  rw [H7_fast,fast7,← skip7_eq]; decide +kernel
lemma w3_1 : H7 p71 q71 pt43 = 0 := by
  rw [H7_fast,fast7,← skip7_eq]; decide +kernel
lemma w3_2 : H7 p72 q72 pt43 = 0 := by
  rw [H7_fast,fast7,← skip7_eq]; decide +kernel
lemma w3_3 : H7 p73 q73 pt43 = -40 := by
  rw [H7_fast,fast7,← skip7_eq]; decide +kernel
lemma w4_0 : H7 p70 q70 pt44 = 320 := by
  rw [H7_fast,fast7,← skip7_eq]; decide +kernel
lemma w4_1 : H7 p71 q71 pt44 = 288 := by
  rw [H7_fast,fast7,← skip7_eq]; decide +kernel
lemma w4_2 : H7 p72 q72 pt44 = 0 := by
  rw [H7_fast,fast7,← skip7_eq]; decide +kernel
lemma w4_3 : H7 p73 q73 pt44 = -224 := by
  rw [H7_fast,fast7,← skip7_eq]; decide +kernel

theorem gct_gap_G3_mm2_e7_det4_nonzero :
    (minor four7 hard4 rows7).det = -35389440 ∧ evalRank four7 hard4 = 4 := by
  apply values7_rank
  exact assemble7 (H7 p70 q70) (H7 p71 q71) (H7 p72 q72) (H7 p73 q73) hard4 g40 g42 g43 g44
    ((congrArg (H7 p70 q70) pt40_value).trans w0_0)
    ((congrArg (H7 p71 q71) pt40_value).trans w0_1)
    ((congrArg (H7 p72 q72) pt40_value).trans w0_2)
    ((congrArg (H7 p73 q73) pt40_value).trans w0_3)
    ((congrArg (H7 p70 q70) pt42_value).trans w2_0)
    ((congrArg (H7 p71 q71) pt42_value).trans w2_1)
    ((congrArg (H7 p72 q72) pt42_value).trans w2_2)
    ((congrArg (H7 p73 q73) pt42_value).trans w2_3)
    ((congrArg (H7 p70 q70) pt43_value).trans w3_0)
    ((congrArg (H7 p71 q71) pt43_value).trans w3_1)
    ((congrArg (H7 p72 q72) pt43_value).trans w3_2)
    ((congrArg (H7 p73 q73) pt43_value).trans w3_3)
    ((congrArg (H7 p70 q70) pt44_value).trans w4_0)
    ((congrArg (H7 p71 q71) pt44_value).trans w4_1)
    ((congrArg (H7 p72 q72) pt44_value).trans w4_2)
    ((congrArg (H7 p73 q73) pt44_value).trans w4_3)

def unit40 : Cube 4 ℤ := fun x => ![![![-2,1,0,0],![0,-1,0,0],![0,-1,0,0],![2,-1,0,0]],![![-1,1,1,0],![-1,1,1,0],![-1,0,0,0],![1,0,0,0]],![![-1,0,0,0],![-1,0,0,0],![-1,0,0,0],![1,0,0,0]],![![0,-2,0,-1],![0,-2,0,-1],![2,1,-1,1],![-1,0,0,0]]] x.1 x.2.1 x.2.2
lemma unit40_value : unitSum g40 = unit40 := by
  funext x; revert x; decide +kernel

lemma unit40_eval : H7 p71 q71 unit40 = -4 := by
  rw [H7_fast,fast7,← skip7_eq]; decide +kernel

theorem G3_occurs : good g40 ∧ H7 p71 q71 (unitSum g40) = -4 :=
  ⟨good40,(congrArg (H7 p71 q71) unit40_value).trans unit40_eval⟩

section Pencil
variable {m h t : ℕ}

/-- Evaluation of the cofactor differential of a determinant pencil.
The selected directions are matrix units in the individual coefficients. -/
def jacSample (D : Fin m → Mat (h+1) ℤ) (x : Matrix (Fin t) (Fin m) ℤ)
    (sel : Fin t → Fin m × Fin (h+1) × Fin (h+1)) : Mat t ℤ :=
  of fun i j =>
    let p := sel j
    x i p.1 * (-1 : ℤ)^(p.2.1.val+p.2.2.val) *
      ((∑ u, x i u • D u).submatrix p.2.1.succAbove p.2.2.succAbove).det

lemma jac_full {J B : Mat t ℤ} {b : ℤ} (hb : b ≠ 0) (hv : J * B = b • (1 : Mat t ℤ)) :
    ((Int.castRingHom ℚ).mapMatrix J).rank = t := by
  have he := congrArg Matrix.det hv
  rw [det_mul,det_smul,det_one,mul_one] at he
  have hz : J.det ≠ 0 := left_ne_zero_of_mul (he.trans_ne (pow_ne_zero _ hb))
  have hn : ((Int.castRingHom ℚ).mapMatrix J).det ≠ 0 := by
    rw [← RingHom.map_det]
    simpa using hz
  exact (rank_of_det_ne_zero hn).trans (Fintype.card_fin t)

def pencil32 : Fin 2 → Mat 3 ℤ := ![!![-1,-1,0;
    0,-1,1;
    -1,0,-1],!![1,-1,-1;
    1,-1,0;
    1,-1,1]]
def inputs32 : Matrix (Fin 4) (Fin 2) ℤ :=
  !![0,3;
    1,2;
    2,1;
    3,0]
def directions32 : Fin 4 → Fin 2 × Fin 3 × Fin 3 :=
  ![(0,0,0),(0,0,1),(0,0,2),(1,0,0)]
def jac32 := jacSample (h := 2) pencil32 inputs32 directions32
def inv32 : Mat 4 ℤ :=
  !![2,-27,0,1;
    1,9,9,-3;
    1,-36,-9,2;
    -2,0,0,0]
lemma cert32 : jac32 * inv32 = (54:ℤ) • (1 : Mat 4 ℤ) := by
  unfold jac32 jacSample
  simp only [det_fin_two]
  ext i j
  revert j i
  decide +kernel

def pencil33 : Fin 3 → Mat 3 ℤ := ![!![1,0,1;
    -1,-1,-1;
    1,-1,0],!![1,0,-1;
    -1,0,0;
    1,-1,0],!![0,0,1;
    0,1,0;
    -1,0,1]]
def inputs33 : Matrix (Fin 10) (Fin 3) ℤ :=
  !![0,0,3;
    0,1,2;
    0,2,1;
    0,3,0;
    1,0,2;
    1,1,1;
    1,2,0;
    2,0,1;
    2,1,0;
    3,0,0]
def directions33 : Fin 10 → Fin 3 × Fin 3 × Fin 3 :=
  ![(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,2,0),(1,0,0),(1,0,1),(1,0,2),(2,0,0)]
def jac33 := jacSample (h := 2) pencil33 inputs33 directions33
def inv33 : Mat 10 ℤ :=
  !![-30,54,-189,57,108,162,0,-135,-81,54;
    -72,432,-540,54,-108,648,-54,-108,-54,18;
    -46,198,-207,-1,0,270,0,-81,-27,22;
    -30,162,-81,-57,-108,162,54,-27,-27,0;
    40,-252,396,-110,108,-432,162,108,-54,2;
    0,0,0,-54,0,0,162,0,-162,54;
    -60,216,-108,0,0,0,0,0,0,0;
    24,-108,216,-36,0,0,0,0,0,0;
    0,0,0,24,0,0,0,0,0,0;
    24,0,0,0,0,0,0,0,0,0]
lemma cert33 : jac33 * inv33 = (648:ℤ) • (1 : Mat 10 ℤ) := by
  unfold jac33 jacSample
  simp only [det_fin_two]
  ext i j
  revert j i
  decide +kernel

def pencil34 : Fin 4 → Mat 3 ℤ := ![!![1,1,1;
    -1,1,-1;
    0,0,1],!![1,1,0;
    1,1,1;
    -1,-1,1],!![0,0,-1;
    -1,0,0;
    1,-1,0],!![1,0,1;
    0,0,-1;
    0,0,0]]
def inputs34 : Matrix (Fin 20) (Fin 4) ℤ :=
  !![0,0,0,3;
    0,0,1,2;
    0,0,2,1;
    0,0,3,0;
    0,1,0,2;
    0,1,1,1;
    0,1,2,0;
    0,2,0,1;
    0,2,1,0;
    0,3,0,0;
    1,0,0,2;
    1,0,1,1;
    1,0,2,0;
    1,1,0,1;
    1,1,1,0;
    1,2,0,0;
    2,0,0,1;
    2,0,1,0;
    2,1,0,0;
    3,0,0,0]
def directions34 : Fin 20 → Fin 4 × Fin 3 × Fin 3 :=
  ![(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,1,2),(0,2,0),(0,2,1),(0,2,2),(1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,1,2),(1,2,1),(2,0,0),(2,0,2),(2,2,1),(3,2,1)]
def jac34 := jacSample (h := 2) pencil34 inputs34 directions34
def inv34 : Mat 20 ℤ :=
  !![-15793,-89415,-38763,4243,-15885,5670,-16821,-14859,20169,-6599,110259,100710,47187,69714,-23814,19107,-170163,-58167,-42669,77185;
    2223,68049,21933,-4533,4635,-45738,16947,23589,-22527,7881,-51381,-26730,-38997,-51678,60858,-28989,89397,5553,33651,-39247;
    9404,-14940,-2844,-2964,10548,-28728,13356,19188,-15588,3956,-24156,61128,-6804,-56808,36288,-16308,32004,-30564,28404,-11300;
    5098,31662,4446,-3530,5562,-17388,3150,9558,-2034,-1306,-33534,-32076,1638,-24516,12096,-414,51030,8226,4446,-17758;
    2858,-32346,-17226,3022,-16110,46116,-16506,-28746,17622,-2650,26442,-29052,36414,81324,-48384,16722,-67410,6714,-32850,29058;
    -5614,-68922,-29610,2674,-21798,-11340,-13230,-10458,13230,-2674,67410,106596,30618,74844,756,6426,-128394,-53298,-37422,59654;
    -4861,10341,2025,-109,351,34398,-6741,-13959,8973,-2619,13887,-67554,14931,19386,-36666,13095,-14679,33777,-9693,569;
    -12152,0,0,0,0,0,0,0,0,0,31248,0,0,0,0,0,-15624,0,0,3472;
    3044,53028,21276,-3240,16812,22680,3024,828,324,-2588,-45540,-106056,-6552,-42552,-24948,9468,84924,60840,13464,-40072;
    -8168,56592,18792,-3928,23256,-33264,8064,2952,-3600,3680,-37368,-19440,-22680,-37584,27216,-9720,65016,9720,18792,-27912;
    2223,68049,21933,-3665,4635,-45738,9135,23589,-6903,-799,-51381,-26730,-31185,-51678,37422,-13365,89397,13365,25839,-38379;
    11594,87606,40734,-8990,10602,-23436,35154,20646,-41850,11966,-96534,-50220,-58590,-97092,70308,-25110,167958,25110,48546,-72106;
    -6640,-47448,-15696,-976,-17928,24192,-3024,-15336,16416,-4976,62280,32400,37800,62640,-45360,16200,-108360,-16200,-31320,46520;
    1990,-24534,-9414,-450,-23922,-756,-882,10314,9810,-6990,34254,17820,20790,34452,-24948,8910,-59598,-8910,-17226,25586;
    -1915,-9837,-9,-339,1665,38178,-2331,-9729,99,1331,7785,4050,4725,7830,-5670,2025,-13545,-2025,-3915,5815;
    -12152,0,0,0,31248,0,0,-15624,0,3472,0,0,0,0,0,0,0,0,0,0;
    5208,-15624,-15624,5208,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
    5208,-31248,15624,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
    -5208,31248,-15624,3472,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
    3472,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
lemma cert34 : jac34 * inv34 = (93744:ℤ) • (1 : Mat 20 ℤ) := by
  unfold jac34 jacSample
  simp only [det_fin_two]
  ext i j
  revert j i
  decide +kernel

def pencil42 : Fin 2 → Mat 4 ℤ := ![!![-1,0,1,0;
    0,0,-1,-1;
    0,1,-1,-1;
    1,1,1,1],!![0,1,1,0;
    -1,0,-1,-1;
    -1,1,0,1;
    1,0,0,0]]
def inputs42 : Matrix (Fin 5) (Fin 2) ℤ :=
  !![0,4;
    1,3;
    2,2;
    3,1;
    4,0]
def directions42 : Fin 5 → Fin 2 × Fin 4 × Fin 4 :=
  ![(0,0,0),(0,0,1),(0,0,2),(0,0,3),(1,0,1)]
def jac42 := jacSample (h := 3) pencil42 inputs42 directions42
def inv42 : Mat 5 ℤ :=
  !![-13,32,0,-32,13;
    -16,48,-36,16,-6;
    13,-80,156,-112,23;
    13,-80,156,-112,20;
    3,0,0,0,0]
lemma cert42 : jac42 * inv42 = (768:ℤ) • (1 : Mat 5 ℤ) := by
  unfold jac42 jacSample
  simp only [det_fin_three]
  ext i j
  revert j i
  decide +kernel

def pencil43 : Fin 3 → Mat 4 ℤ := ![!![-1,-1,-1,0;
    0,-1,-1,-1;
    -1,0,-1,1;
    1,1,1,-1],!![-1,-1,-1,1;
    1,0,1,-1;
    1,1,-1,0;
    0,0,0,-1],!![1,-1,0,0;
    -1,0,1,1;
    0,-1,-1,1;
    1,1,0,0]]
def inputs43 : Matrix (Fin 15) (Fin 3) ℤ :=
  !![0,0,4;
    0,1,3;
    0,2,2;
    0,3,1;
    0,4,0;
    1,0,3;
    1,1,2;
    1,2,1;
    1,3,0;
    2,0,2;
    2,1,1;
    2,2,0;
    3,0,1;
    3,1,0;
    4,0,0]
def directions43 : Fin 15 → Fin 3 × Fin 4 × Fin 4 :=
  ![(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,1,3),(0,2,0),(0,2,1),(1,0,0),(1,0,1),(1,0,2),(1,0,3),(2,0,0)]
def jac43 := jacSample (h := 3) pencil43 inputs43 directions43
def inv43 : Mat 15 ℤ :=
  !![102861,-590112,169920,-102816,-249528,6240,1571328,135936,1072704,-622872,-963072,-1908864,500256,1587648,-499650;
    186252,-833664,349248,-102528,-299344,-99200,1740288,112128,1278592,-568416,-1030656,-2354784,496512,1949056,-591032;
    64185,-382368,99840,18144,-195688,55840,701184,79872,781888,-338664,-447744,-1411008,252000,1100992,-317390;
    185460,-346944,-275856,489024,-377860,-421760,675840,-95232,1102336,217824,-270336,-1783680,-14976,1166848,-252272;
    317460,-777984,-794784,601344,-651800,-600832,2542848,1120512,1976192,-364992,-2188032,-3624672,824832,2754944,-763984;
    170742,-272256,-627888,527616,-270428,-386944,920832,710400,549632,28416,-870144,-1168608,249984,823808,-202408;
    94017,-138336,-395472,148896,-95612,-211552,464640,979968,165440,77880,-1022208,-625152,294624,558272,-165814;
    -131439,277152,474960,-166752,241484,259360,-996864,-1083648,-741440,158424,1402368,1590240,-480672,-1297856,378754;
    -112068,179136,387216,-301248,143844,278976,-633600,-652032,-168576,-65808,1089792,386784,-404928,-311424,97212;
    103554,-505152,363456,-187200,-125040,-75840,1039104,-43776,655104,-246384,-582912,-1190880,203328,1044480,-309876;
    -8712,0,313632,-278784,52272,0,0,0,0,0,0,0,0,0,0;
    13068,-69696,261360,-209088,30492,0,0,0,0,0,0,0,0,0,0;
    -34848,139392,-209088,139392,-34848,0,0,0,0,0,0,0,0,0,0;
    -21780,139392,-418176,139392,-8712,0,0,0,0,0,0,0,0,0,0;
    13068,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
lemma cert43 : jac43 * inv43 = (6690816:ℤ) • (1 : Mat 15 ℤ) := by
  unfold jac43 jacSample
  simp only [det_fin_three]
  ext i j
  revert j i
  decide +kernel

theorem jacobian_full_rank :
    ((Int.castRingHom ℚ).mapMatrix jac32).rank = 4 ∧
    ((Int.castRingHom ℚ).mapMatrix jac33).rank = 10 ∧
    ((Int.castRingHom ℚ).mapMatrix jac34).rank = 20 ∧
    ((Int.castRingHom ℚ).mapMatrix jac42).rank = 5 ∧
    ((Int.castRingHom ℚ).mapMatrix jac43).rank = 15 :=
  ⟨jac_full (by decide) cert32,
    jac_full (by decide) cert33,
    jac_full (by decide) cert34,
    jac_full (by decide) cert42,
    jac_full (by decide) cert43⟩
end Pencil
end GCT
end RhoFloor.Frontier.Track55
