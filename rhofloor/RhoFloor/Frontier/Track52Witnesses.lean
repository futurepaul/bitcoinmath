module

public import RhoFloor.Frontier.Track52Affine

/-! Three upper-triangular pivot blocks. The kernel checks the remaining equations on the
bottom two rows after elimination at the pivot columns. -/

@[expose] public section

namespace RhoFloor.Frontier.Track52

noncomputable section

open Finset

open RhoFloor.Frontier.Track23 RhoFloor.Frontier.Track48
open Submodule
local notation "F" => ZMod 2

def ut44 (W : Mat48 2 4) : Mat48 2 4 :=
  !![1, W 0 0 + W 0 1 + W 0 2 + W 0 3 + W 1 1, W 0 0 + W 0 2 + W 1 0 + W 1 2, W 0 0 + W 0 2 + W 0 3;
     0, 1, W 0 2 + W 0 3 + W 1 0 + W 1 1 + W 1 2, W 0 1 + W 1 0 + W 1 3]

private def ut44Pred (W : Mat48 2 4) (i : Fin 2) :=
  let a := W i 0
  let b := W i 1 + a * (ut44 W) 0 1
  a • (ut44 W) 0 + b • (ut44 W) 1

private lemma ut44Cert : ∀ a b c d e f g h : F,
    let W : Mat48 2 4 := !![a,b,c,d;e,f,g,h]
    (∀ i : Fin 2, ∀ j : Fin 4, W i j = ut44Pred W i j) → ∀ i j, W i j = 0 := by
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  decide +kernel

theorem ut44_avoid :
    AffineRankAvoid (fun W => stack (ut44 W) W) 8 := by
  let col : Fin 2 → Fin 4 := Fin.castLE (by decide)
  have hp (W : Mat48 2 4) : (pivots (ut44 W) col).det ≠ 0 := by
    norm_num [pivots,col,Matrix.det_fin_two,ut44]
  refine stack_avoid _ col hp ?_ ?_
  · intro x y
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ut44] <;> ring
  intro W h
  have he (i : Fin 2) : W i = ut44Pred W i := by
    apply pivot_recover _ _ col (hp W) h
    · unfold ut44Pred
      dsimp only
      exact add_mem (smul_mem _ _ (subset_span ⟨0,rfl⟩)) (smul_mem _ _ (subset_span ⟨1,rfl⟩))
    · intro j
      fin_cases j <;> norm_num [ut44Pred,ut44,col]
      rw [add_comm _ (W i _ + _), add_assoc, zmod2_add_self, add_zero]
  have hc := ut44Cert (W 0 0) (W 0 1) (W 0 2) (W 0 3) (W 1 0) (W 1 1) (W 1 2) (W 1 3)
  have hd : (!![(W 0 0),(W 0 1),(W 0 2),(W 0 3);(W 1 0),(W 1 1),(W 1 2),(W 1 3)] : Mat48 2 4) = W := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hd] at hc
  exact Matrix.ext (hc fun i => congrFun (he i))

def ut45 (W : Mat48 2 5) : Mat48 2 5 :=
  !![1, W 0 2 + W 0 3 + W 0 4 + W 1 1 + W 1 3, W 0 1 + W 0 3 + W 0 4 + W 1 1 + W 1 2 + W 1 3,
       W 0 0 + W 0 1 + W 0 4 + W 1 1 + W 1 2 + W 1 3 + W 1 4, W 0 0 + W 0 1 + W 0 2 + W 0 3 + W 1 0 + W 1 4;
     0, 1, W 0 0 + W 0 1 + W 0 2 + W 1 3 + W 1 4, W 0 1 + W 0 2 + W 0 3 + W 1 0 + W 1 2, W 0 3 + W 0 4 + W 1 1]

private def ut45Pred (W : Mat48 2 5) (i : Fin 2) :=
  let a := W i 0
  let b := W i 1 + a * (ut45 W) 0 1
  a • (ut45 W) 0 + b • (ut45 W) 1

private lemma ut45Cert : ∀ a b c d e f g h i j : F,
    let W : Mat48 2 5 := !![a,b,c,d,e;f,g,h,i,j]
    (∀ i : Fin 2, ∀ j : Fin 5, W i j = ut45Pred W i j) → ∀ i j, W i j = 0 := by
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  decide +kernel

theorem ut45_avoid :
    AffineRankAvoid (fun W => stack (ut45 W) W) 10 := by
  let col : Fin 2 → Fin 5 := Fin.castLE (by decide)
  have hp (W : Mat48 2 5) : (pivots (ut45 W) col).det ≠ 0 := by
    norm_num [pivots,col,Matrix.det_fin_two,ut45]
  refine stack_avoid _ col hp ?_ ?_
  · intro x y
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ut45] <;> ring
  intro W h
  have he (i : Fin 2) : W i = ut45Pred W i := by
    apply pivot_recover _ _ col (hp W) h
    · unfold ut45Pred
      dsimp only
      exact add_mem (smul_mem _ _ (subset_span ⟨0,rfl⟩)) (smul_mem _ _ (subset_span ⟨1,rfl⟩))
    · intro j
      fin_cases j <;> norm_num [ut45Pred,ut45,col]
      rw [add_comm _ (W i _ + _), add_assoc, zmod2_add_self, add_zero]
  have hc := ut45Cert (W 0 0) (W 0 1) (W 0 2) (W 0 3) (W 0 4) (W 1 0) (W 1 1) (W 1 2) (W 1 3) (W 1 4)
  have hd : (!![(W 0 0),(W 0 1),(W 0 2),(W 0 3),(W 0 4);(W 1 0),(W 1 1),(W 1 2),(W 1 3),(W 1 4)] : Mat48 2 5) = W := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hd] at hc
  exact Matrix.ext (hc fun i => congrFun (he i))


def ut55 (W : Mat48 2 5) : Mat48 3 5 :=
  !![1, W 0 1 + W 0 3 + W 0 4, W 0 1 + W 0 4 + W 1 2 + W 1 3 + W 1 4, W 0 0 + W 0 1 + W 1 0 + W 1 1 + W 1 2 + W 1 3 + W 1 4,
       W 0 0 + W 0 4 + W 1 1 + W 1 2 + W 1 3 + W 1 4;
     0, 1, W 0 0 + W 0 1 + W 0 3 + W 1 0 + W 1 1 + W 1 2, W 0 0 + W 0 2 + W 1 2, W 0 1 + W 0 2 + W 0 3 + W 1 2 + W 1 3 + W 1 4;
     0, 0, 1, W 0 0 + W 0 1 + W 0 2 + W 0 3 + W 1 1 + W 1 2 + W 1 3, W 0 3 + W 0 4 + W 1 0 + W 1 2 + W 1 3]

private def ut55Pred (W : Mat48 2 5) (i : Fin 2) :=
  let a := W i 0
  let b := W i 1 + a * (ut55 W) 0 1
  let c := W i 2 + (a * (ut55 W) 0 2 + b * (ut55 W) 1 2)
  a • (ut55 W) 0 + b • (ut55 W) 1 + c • (ut55 W) 2

private lemma ut55Cert : ∀ a b c d e f g h i j : F,
    let W : Mat48 2 5 := !![a,b,c,d,e;f,g,h,i,j]
    (∀ i : Fin 2, ∀ j : Fin 5, W i j = ut55Pred W i j) → ∀ i j, W i j = 0 := by
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  decide +kernel

theorem ut55_avoid :
    AffineRankAvoid (fun W => stack (ut55 W) W) 10 := by
  let col : Fin 3 → Fin 5 := Fin.castLE (by decide)
  have hp (W : Mat48 2 5) : (pivots (ut55 W) col).det ≠ 0 := by
    norm_num [pivots,col,Matrix.det_fin_three,ut55]
  refine stack_avoid _ col hp ?_ ?_
  · intro x y
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ut55] <;> ring
  intro W h
  have he (i : Fin 2) : W i = ut55Pred W i := by
    apply pivot_recover _ _ col (hp W) h
    · unfold ut55Pred
      dsimp only
      apply add_mem
      · apply add_mem
        · exact smul_mem _ _ (subset_span ⟨0,rfl⟩)
        · exact smul_mem _ _ (subset_span ⟨1,rfl⟩)
      · exact smul_mem _ _ (subset_span ⟨2,rfl⟩)
    · intro j
      fin_cases j <;> norm_num [ut55Pred,ut55,col]
      all_goals rw [add_comm _ (W i _ + _), add_assoc, zmod2_add_self, add_zero]
  have hc := ut55Cert (W 0 0) (W 0 1) (W 0 2) (W 0 3) (W 0 4) (W 1 0) (W 1 1) (W 1 2) (W 1 3) (W 1 4)
  have hd : (!![(W 0 0),(W 0 1),(W 0 2),(W 0 3),(W 0 4);(W 1 0),(W 1 1),(W 1 2),(W 1 3),(W 1 4)] : Mat48 2 5) = W := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hd] at hc
  exact Matrix.ext (hc fun i => congrFun (he i))
