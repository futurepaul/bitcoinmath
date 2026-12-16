module
-- Shared finite lemmas adapted from Track 109. See the Track 113 proof draft.
public import RhoFloor.Frontier.Track113Tables
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace RhoFloor.Track113

open Matrix
open scoped Kronecker

def pairView (p : Fin 3) (a b c d : Bool) :=
  if p = 0 then target a b c d else if p = 1 then target a c b d else target a c d b

def singleView (p : Fin 4) (a d : Bool) :=
  if p = 0 then target a false false d else if p = 1 then target false a false d
  else if p = 2 then target false false a d else target false false d a

variable (K : Type) [Field K]

def singleMinor (p : Fin 4) : Matrix (Fin 2) (Fin 2) K :=
  !![1,0; if p = 0 then 1 else 0,1]

def firstPair : Matrix (Fin 4) (Fin 4) K :=
  !![1,0,0,1; 0,1,0,1; 1,1,1,0; 1,0,0,0]

def lastPair : Matrix (Fin 4) (Fin 4) K :=
  !![1,0,0,0; 0,1,1,1; 1,1,1,0; 1,0,0,0]

def pairMatrix (p : Fin 3) := if p = 2 then lastPair K else firstPair K

theorem single_entries (p : Fin 4) (i j : Fin 2) :
    singleMinor K p i j = ((singleView p (i == 1) (j == 1)).toNat : K) := by
  fin_cases p <;> fin_cases i <;> fin_cases j <;>
    norm_num [singleMinor,singleView,target,word4,Nat.testBit]

private theorem pair_codes : ∀ (p : Fin 3) (i j : Fin 4),
    (if p = 2 then !![1,0,0,0; 0,1,1,1; 1,1,1,0; 1,0,0,0] else
      !![1,0,0,1; 0,1,0,1; 1,1,1,0; 1,0,0,0] : Matrix (Fin 4) (Fin 4) ℕ) i j =
      (pairView p (i.val.testBit 1) (i.val.testBit 0) (j.val.testBit 1) (j.val.testBit 0)).toNat := by
  intro p i j
  fin_cases p <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem pair_entries (p : Fin 3) (i j : Fin 4) :
    pairMatrix K p i j =
      ((pairView p (i.val.testBit 1) (i.val.testBit 0) (j.val.testBit 1) (j.val.testBit 0)).toNat : K) := by
  rw [← pair_codes]
  unfold pairMatrix
  split <;> fin_cases i <;> fin_cases j <;> norm_num [firstPair,lastPair]

theorem single_det (p : Fin 4) : (singleMinor K p).det ≠ 0 := by
  simp [singleMinor,det_fin_two]

theorem first_det : (firstPair K).det ≠ 0 := by
  rw [det_succ_row_zero,Fin.sum_univ_four]
  norm_num [firstPair,det_fin_three,submatrix_apply,Fin.succAbove]

def smallPair (p : Fin 3) :=
  (pairMatrix K p).submatrix ![0,1,2] ![0,1,3]

theorem small_det [CharZero K] (p : Fin 3) : (smallPair K p).det ≠ 0 := by
  unfold smallPair pairMatrix
  rw [det_fin_three]
  split <;> norm_num [firstPair,lastPair,submatrix_apply]

theorem pair_ranks [CharZero K] :
    (pairMatrix K 0).rank = 4 ∧ (pairMatrix K 1).rank = 4 ∧ (pairMatrix K 2).rank = 3 := by
  have h := rank_of_det_ne_zero (first_det K)
  have m := rank_of_det_ne_zero (small_det K 2)
  rw [Fintype.card_fin] at h m
  refine ⟨h,h,le_antisymm ?_ (m.ge.trans (rank_submatrix_le _ _ _))⟩
  let A : Matrix (Fin 4) (Fin 3) K := !![1,0,0; 0,1,0; 0,0,1; 1,0,0]
  let B : Matrix (Fin 3) (Fin 4) K := !![1,0,0,0; 0,1,1,1; 1,1,1,0]
  have e : pairMatrix K 2 = A * B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pairMatrix,lastPair,A,B]
  rw [e]
  exact (rank_mul_le_left ..).trans (rank_le_card_width _ |>.trans_eq (Fintype.card_fin _))

theorem mixed_ranks [CharZero K] (p : Fin 3) (i j k : Fin 4) :
    (singleMinor K i ⊗ₖ singleMinor K j).rank = 4 ∧
    (smallPair K p ⊗ₖ singleMinor K i).rank = 6 ∧
    ((singleMinor K i ⊗ₖ singleMinor K j) ⊗ₖ singleMinor K k).rank = 8 := by
  have h (i j : Fin 4) : (singleMinor K i ⊗ₖ singleMinor K j).det ≠ 0 := by
    rw [det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ (single_det K _)) (pow_ne_zero _ (single_det K _))
  refine ⟨by simp [rank_of_det_ne_zero (h i j)], ?_, ?_⟩
  · rw [rank_of_det_ne_zero, Fintype.card_prod]
    · simp
    rw [det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ (small_det K _)) (pow_ne_zero _ (single_det K _))
  · rw [rank_of_det_ne_zero, Fintype.card_prod]
    · simp
    rw [det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ (h i j)) (pow_ne_zero _ (single_det K _))

def Factors {I J : Type} (k : ℕ) (M : Matrix I J K) :=
  ∃ L : Matrix I (Fin k → Bool) K, ∃ R : Matrix (Fin k → Bool) J K, M = L * R

theorem cut_rank {I J : Type} [Fintype J] {k : ℕ} {M : Matrix I J K} (h : Factors K k M) :
    M.rank ≤ 2^k := by
  obtain ⟨L,R,rfl⟩ := h
  apply (rank_mul_le_left ..).trans
  simpa using rank_le_card_width L

def PairCut (k : ℕ) :=
  (∃ p, Factors K k (pairMatrix K p)) ∨
  (∃ i j, Factors K k (singleMinor K i ⊗ₖ singleMinor K j))

def MixedCut (k : ℕ) :=
  (∃ p i, Factors K k (smallPair K p ⊗ₖ singleMinor K i)) ∨
  (∃ i j r, Factors K k ((singleMinor K i ⊗ₖ singleMinor K j) ⊗ₖ singleMinor K r))

theorem bridge_exclusion [CharZero K] (k : ℕ) (h : PairCut K k) : 2 ≤ k := by
  by_contra! hk
  have e : 2^k ≤ (2:ℕ) := Nat.pow_le_pow_right (by decide) (show k ≤ 1 by omega)
  rcases h with ⟨p,h⟩|⟨i,j,h⟩
  · have m := (cut_rank _ h).trans e
    obtain ⟨a,b,c⟩ := pair_ranks K
    fin_cases p <;> simp_all
  · have m := (cut_rank _ h).trans e
    rw [(mixed_ranks K 0 i j 0).1] at m
    omega

theorem mixed_exclusion [CharZero K] (k : ℕ) (h : MixedCut K k) : 3 ≤ k := by
  by_contra! hk
  have e : 2^k ≤ (4:ℕ) := Nat.pow_le_pow_right (by decide) (show k ≤ 2 by omega)
  rcases h with ⟨p,i,h⟩|⟨i,j,r,h⟩
  · have m := (cut_rank _ h).trans e
    rw [(mixed_ranks K p i 0 0).2.1] at m
    omega
  · have m := (cut_rank _ h).trans e
    rw [(mixed_ranks K 0 i j r).2.2] at m
    omega

end RhoFloor.Track113
