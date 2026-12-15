module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section
noncomputable section
namespace RhoFloor.Track76.KM
open Matrix Fintype

variable {E I J V F : Type} [Fintype E] [LinearOrder E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Field F]

def transfer (A : Matrix I E F) (D : Matrix E E F) (B : Matrix E I F) :=
  A * (1-D)⁻¹ * B

theorem schur (A : Matrix I E F) (D : Matrix E E F) (B : Matrix E I F)
    (dag : ∀ e f, e ≤ f → D e f = 0) :
    (fromBlocks (1-D) B (-A) (0 : Matrix I I F)).det = (transfer A D B).det := by
  have ht : (1-D).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [ne_of_lt hij,dag i j hij.le]
  have hd : (1-D).det = 1 := by
    rw [det_of_isLowerTriangular _ ht]
    simp [dag]
  let := invertibleOfIsUnitDet (1-D) (hd ▸ isUnit_one)
  rw [det_fromBlocks₁₁,hd,invOf_eq_nonsing_inv]
  simp [transfer]

omit [Fintype I] [DecidableEq I] in
theorem reverse (A : Matrix I E F) (D : Matrix E E F) (B : Matrix E I F) :
    transfer Bᵀ Dᵀ Aᵀ = (transfer A D B)ᵀ := by
  simp [transfer,transpose_nonsing_inv,Matrix.mul_assoc]

omit [Fintype I] [Fintype J] in
theorem principal (A : Matrix I E F) (D : Matrix E E F) (B : Matrix E I F)
    (j : J → I) (hj : Function.Injective j) (code : transfer A D B = 1) :
    transfer (A.submatrix j id) D (B.submatrix id j) = 1 := by
  have h := congrArg (fun M : Matrix I I F => M.submatrix j j) code
  dsimp [transfer] at h
  rw [submatrix_one j hj,submatrix_mul _ _ j id j Function.bijective_id,
    submatrix_mul _ _ j id id Function.bijective_id] at h
  exact h

private theorem matching {K : Type} [Fintype K] [DecidableEq K] (M : Matrix K K F)
    (h : M.det ≠ 0) (a b : K → ℕ) (support : ∀ i j, M i j ≠ 0 → a j ≤ b i) :
    ∑ i, a i ≤ ∑ i, b i := by
  rw [det_apply] at h
  obtain ⟨σ,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hn : ∏ i, M (σ i) i ≠ 0 := fun he => hs (by rw [he,smul_zero])
  rw [← Equiv.sum_comp σ b]
  exact Finset.sum_le_sum fun i hi => support _ _ (Finset.prod_ne_zero_iff.mp hn i hi)

/-- Columns are charged inside the cut, rows can pay on an entering
wire's diagonal or a wire beginning on the inside. -/
theorem algebraic_cut (A : Matrix I E F) (D : Matrix E E F) (B : Matrix E I F)
    (dag : ∀ e f, e ≤ f → D e f = 0) (code : transfer A D B = 1)
    (l r : E → V) (s t : I → V)
    (ha : ∀ i e, A i e ≠ 0 → r e = t i)
    (hb : ∀ e i, B e i ≠ 0 → l e = s i)
    (hd : ∀ e f, D e f ≠ 0 → l e = r f)
    (S : V → Bool) :
    (∑ i, if S (s i) ∧ ¬ S (t i) then 1 else 0 : ℕ) ≤
    ∑ e, if S (l e) ∧ ¬ S (r e) then 1 else 0 := by
  classical
  let J' := {i // S (s i) ∧ ¬ S (t i)}
  let j : J' → I := Subtype.val
  let M := fromBlocks (1-D) (B.submatrix id j) (-(A.submatrix j id)) (0 : Matrix J' J' F)
  have hm : M.det ≠ 0 := by
    unfold M
    rw [schur _ _ _ dag,principal A D B j Subtype.val_injective code,det_one]
    exact one_ne_zero
  let a : E ⊕ J' → ℕ := Sum.elim (fun e => if S (r e) then 1 else 0) (fun _ => 1)
  let b : E ⊕ J' → ℕ := Sum.elim (fun e => (if S (r e) then 1 else 0) +
    (if S (l e) ∧ ¬ S (r e) then 1 else 0)) (fun _ => 0)
  have h : ∑ i, a i ≤ ∑ i, b i := by
    apply matching M hm
    rintro (e | i) (f | k) hn
    · change (1-D) e f ≠ 0 at hn
      by_cases he : e = f
      · subst f; simp [a,b]
      have hne : D e f ≠ 0 := by simpa [one_apply,he] using hn
      simp only [a,b,Sum.elim_inl,hd e f hne]
      cases S (r e) <;> cases S (r f) <;> simp
    · change B e (j k) ≠ 0 at hn
      have hs : S (s (j k)) := k.property.1
      simp only [a,b,Sum.elim_inl,Sum.elim_inr,hb e _ hn,hs]
      cases S (r e) <;> simp
    · have hn' : A (j i) f ≠ 0 := by simpa [M] using hn
      have ht : ¬ S (t (j i)) := i.property.2
      simp [a,b,ha _ _ hn',ht]
    exact (hn rfl).elim
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at h
  simpa [a,b,Finset.sum_add_distrib,J',Fintype.card_subtype] using h

end RhoFloor.Track76.KM
