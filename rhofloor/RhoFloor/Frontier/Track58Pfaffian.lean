module

public import RhoFloor.Frontier.Track58Koszul

@[expose] public section

namespace RhoFloor.Track58
noncomputable section
open Module Submodule Finset

open Matrix

def P_wit (R : Type) [CommRing R] : Triple R :=
  ![!![1,0,0; -1,0,1; 1,0,1], !![0,1,1; 1,0,0; 1,0,0], !![0,0,1; 0,0,0; 0,1,0]]

def skipFirst (i : Fin 26) : Place :=
  let n := i.val+1
  (Fin.ofNat 3 (n/9),Fin.ofNat 3 (n/3),Fin.ofNat 3 n)

def principal {R : Type} [CommRing R] (f : Mat₃ R → R) (P : Triple R) :=
  (symK1 f P).submatrix skipFirst skipFirst

theorem principal_vanishes {F : Type} [RCLike F] (P : Triple F) {f : Mat₃ F → F}
    (hf : f ∈ closure (detOrbit F)) : (principal f P).det = 0 := by
  by_contra h
  have h₁ : (principal f P).rank = 26 := (rank_of_det_ne_zero h).trans (Fintype.card_fin 26)
  have h₂ : (principal f P).rank ≤ 24 :=
    ((symK1 f P).rank_submatrix_le skipFirst skipFirst).trans (symK1_det3_closure P hf)
  omega

namespace PfCert
abbrev Idx := Fin 26
abbrev Big := Matrix Idx Idx ℤ

def order : List ℕ := [0, 22, 1, 24, 2, 25, 4, 23, 8, 3, 10, 5, 6, 11, 14, 9, 12, 15, 18, 16, 19, 13, 20, 7, 17, 21]
def unorder : List ℕ := [0, 2, 4, 9, 6, 11, 12, 23, 8, 15, 10, 13, 16, 21, 14, 17, 19, 24, 18, 20, 22, 25, 1, 7, 3, 5]
def columns : List (List ℤ) := [
[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, -1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[-1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[1, 0, 0, 1, -1, 0, 1, 0, 0, -1, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[-1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[1, 1, -1, 0, 0, -1, 0, -2, -2, 0, -1, -1, 1, 0, -2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
[-1, 0, -1, 0, 0, 0, 0, 0, 1, 1, 2, 0, 2, 0, 0, 1, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
[-1, -1, 0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, -1, -1, 0, 1, -1, 1, 1, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0],
[-1, -1, 2, 0, 0, 1, 0, 2, 2, 0, 0, 2, -2, 0, 2, 0, -1, 1, 0, 0, 0, 0, 0, 2, 1, 0],
[1, 3, -4, -1, 2, -3, 0, -5, -4, 1, -2, -2, 5, 0, -4, 1, 4, -2, 1, 0, 1, 0, -1, -4, 0, 1]]

def permute : Equiv.Perm Idx where
  toFun i := Fin.ofNat 26 (order.getD i 0)
  invFun i := Fin.ofNat 26 (unorder.getD i 0)
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def swapPairs : Equiv.Perm Idx :=
  Equiv.swap 0 1 *
  Equiv.swap 2 3 *
  Equiv.swap 4 5 *
  Equiv.swap 6 7 *
  Equiv.swap 8 9 *
  Equiv.swap 10 11 *
  Equiv.swap 12 13 *
  Equiv.swap 14 15 *
  Equiv.swap 16 17 *
  Equiv.swap 18 19 *
  Equiv.swap 20 21 *
  Equiv.swap 22 23 *
  Equiv.swap 24 25

theorem swap_sign : Equiv.Perm.sign swapPairs = -1 := by
  simp only [swapPairs,Equiv.Perm.sign_mul,Equiv.Perm.sign_swap']
  norm_num

def U : Big := Matrix.of fun i j => (columns.getD j []).getD i 0
def M : Big := (principal perm₃ (P_wit ℤ)).submatrix permute permute

theorem U_tri : U.IsUpperTriangular := by
  have h : ∀ i j : Fin 26, (decide (i ≤ j) || (U i j == 0)) = true := by decide +kernel
  intro i j hij
  simpa [show ¬ i ≤ j from not_le.mpr hij] using h i j

theorem U_det : U.det = 1 := by
  have hd : ∀ i, U i i = 1 := by decide +kernel
  rw [det_of_isUpperTriangular U_tri]
  simp [hd]

def L : Big := (M * U).submatrix swapPairs id

def innerSum (i j : Idx) : ℕ → ℤ
  | 0 => 0
  | n+1 => innerSum i j n + M (swapPairs i) (Fin.ofNat 26 n) * U (Fin.ofNat 26 n) j

theorem innerSum_eq (i j : Idx) : innerSum i j 26 = L i j := by
  have aux (k : ℕ) : innerSum i j k = ∑ n ∈ range k,
      M (swapPairs i) (Fin.ofNat 26 n) * U (Fin.ofNat 26 n) j := by
    induction k with
    | zero => simp [innerSum]
    | succ k ih => rw [innerSum, ih, sum_range_succ]
  rw [aux,Finset.sum_range]
  simp [L,Matrix.mul_apply]

def diagonal : List ℤ := [1,-1,1,-1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1,1,-1,-1,1,1,-1,-1,1,2,-2]

theorem elimination :
    ∀ i j : Idx, i ≤ j → innerSum i j 26 = if i = j then diagonal.getD i 0 else 0 := by
  decide +kernel

theorem L_det : L.det = -4 := by
  have hl : L.IsLowerTriangular := by
    intro i j h
    have h' : i < j := h
    rw [← innerSum_eq, elimination i j h'.le,ite_eq_right h'.ne]
  have he (i : Idx) : L i i = diagonal.getD i 0 := by
    rw [← innerSum_eq, elimination i i le_rfl,ite_eq_left rfl]
  rw [det_of_isLowerTriangular _ hl]
  simp_rw [he]
  decide +kernel

theorem det_integer : (principal perm₃ (P_wit ℤ)).det = 4 := by
  have h := L_det
  rw [L,det_permute,swap_sign,Matrix.det_mul,U_det,M,det_submatrix_equiv_self] at h
  simpa using h

end PfCert


section Cast
variable {R : Type} [CommRing R]

theorem perm_cast (x : Mat₃ ℤ) :
    ((perm₃ x : ℤ) : R) = perm₃ ((Int.castRingHom R).mapMatrix x) := by
  simp [perm₃]

theorem tri_cast (x y z : Mat₃ ℤ) :
    ((tri perm₃ x y z : ℤ) : R) =
      tri perm₃ ((Int.castRingHom R).mapMatrix x) ((Int.castRingHom R).mapMatrix y)
        ((Int.castRingHom R).mapMatrix z) := by
  simp only [tri,Int.cast_add,Int.cast_sub,perm_cast,map_add]

theorem principal_cast :
    (Int.castRingHom R).mapMatrix (principal perm₃ (P_wit ℤ)) = principal perm₃ (P_wit R) := by
  have hp (i : Fin 3) : (Int.castRingHom R).mapMatrix (P_wit ℤ i) = P_wit R i := by
    ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [P_wit]
  have hu (i : Cell) : (Int.castRingHom R).mapMatrix (unitCell i) = unitCell i := by
    ext a b; by_cases h : i.1 = a ∧ i.2 = b <;> simp [unitCell,h]
  suffices (Int.castRingHom R).mapMatrix (symK1 perm₃ (P_wit ℤ)) =
      symK1 perm₃ (P_wit R) from congrArg (fun M => M.submatrix skipFirst skipFirst) this
  ext ⟨i,u⟩ ⟨j,v⟩
  change ((symK1 perm₃ (P_wit ℤ) (i,u) (j,v) : ℤ) : R) = _
  have hh (k : Fin 3) :
      ((tri perm₃ (P_wit ℤ k) (unitCell v) (unitCell u) : ℤ) : R) =
        tri perm₃ (P_wit R k) (unitCell v) (unitCell u) := by rw [tri_cast,hp,hu,hu]
  fin_cases i <;> fin_cases j <;> simp [symK1,skewBlock,hh]

theorem symK1_perm3_pfaffian26_deg13_cert :
    (principal perm₃ (P_wit R)).det = (2:R)^2 := by
  rw [← principal_cast, ← RingHom.map_det,PfCert.det_integer]
  norm_num

theorem symK1_perm3_nonzero {K : Type} [Field K] (h : (2:K) ≠ 0) :
    (principal perm₃ (P_wit K)).det ≠ 0 := by
  rw [symK1_perm3_pfaffian26_deg13_cert]
  exact pow_ne_zero _ h

theorem perm3_not_mem_det3_closure {K : Type} [RCLike K] :
    perm₃ ∉ closure (detOrbit K) := by
  intro h
  exact symK1_perm3_nonzero (by norm_num : (2:K) ≠ 0) (principal_vanishes _ h)

end Cast

end
end RhoFloor.Track58
