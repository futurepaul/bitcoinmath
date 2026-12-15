module

public import RhoFloor.Frontier.Track72Three

/-! A skew-symmetric (Koszul) flattening sends every simple tensor to
a matrix of rank at most two. Explicit inverses certify both lower bounds. -/
@[expose] public section
namespace RhoFloor.Track72
open Matrix Submodule
abbrev Nine := Fin 3 × Fin 3
abbrev Mat9 := Matrix Nine Nine ℚ

def skew (a : V ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0,-a 2,a 1; a 2,0,-a 0; -a 1,a 0,0]

def koszul (T : T3 ℚ) : Mat9 :=
  of fun i j => skew (fun p => T p i.2 j.2) i.1 j.1

theorem skew_bound (a : V ℚ) : (skew a).rank ≤ 2 := by
  by_cases ha : a = 0
  · have eq : skew a = 0 := by
      subst a
      ext i j
      revert i j
      simp [skew,Fin.forall_fin_succ]
    simp [eq]
  have h : a ∈ (skew a).mulVecLin.ker := by
    rw [LinearMap.mem_ker,mulVecLin_apply]
    funext i
    fin_cases i <;> simp [mulVec,dotProduct,skew,Fin.sum_univ_three] <;> ring
  have le := finrank_mono ((span_singleton_le_iff_mem _ _).mpr h)
  rw [finrank_span_singleton ha] at le
  have eq := (skew a).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at eq
  rw [rank]
  exact Nat.le_of_succ_le_succ ((Nat.add_le_add_left le _).trans eq.le)

theorem simple_bound (t : Term ℚ) : (koszul (atom t)).rank ≤ 2 := by
  let L : Matrix Nine (Fin 3) ℚ := of fun i k => if i.1 = k then t.2.1 i.2 else 0
  let R : Matrix (Fin 3) Nine ℚ := of fun k j => if j.1 = k then t.2.2 j.2 else 0
  have eq : koszul (atom t) = L * skew t.1 * R := by
    ext ⟨i,u⟩ ⟨j,v⟩
    simp [Matrix.mul_apply,L,R,koszul]
    fin_cases i <;> fin_cases j <;> simp [skew,atom,mul_comm,mul_assoc]
  rw [eq]
  exact (rank_mul_le_left ..).trans ((rank_mul_le_right ..).trans (skew_bound _))

theorem subadd_rank (A B : Mat9) : (A+B).rank ≤ A.rank + B.rank := by
  rw [rank,rank,rank,mulVecLin_add]
  have h := finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)
  have := finrank_sup_add_finrank_inf_eq A.mulVecLin.range B.mulVecLin.range
  omega

theorem koszul_add (S T : T3 ℚ) : koszul (S+T) = koszul S + koszul T := by
  ext ⟨i,u⟩ ⟨j,v⟩
  fin_cases i <;> fin_cases j <;> simp [koszul,skew,add_comm]

theorem koszul_bound {r : ℕ} (t : Fin r → Term ℚ) :
    (koszul (formula t)).rank ≤ 2*r := by
  induction r with
  | zero =>
    have hz : formula t = 0 := by ext; simp [formula]
    have he : koszul 0 = 0 := by ext ⟨i,_⟩ ⟨j,_⟩; fin_cases i <;> fin_cases j <;> simp [koszul,skew]
    simp [hz,he]
  | succ r ih =>
    have eq : formula t = atom (t 0) + formula (fun i : Fin r => t i.succ) := by
      ext i j k
      simp [formula,Fin.sum_univ_succ]
    rw [eq,koszul_add]
    exact (subadd_rank ..).trans ((Nat.add_le_add (simple_bound _) (ih _)).trans (by omega))

def detInv : Mat9 := of fun i j =>
  (if i.1 = j.2 ∧ i.2 = j.1 then 1 else 0) -
  (if i.1 = i.2 ∧ j.1 = j.2 then 1/2 else 0)

def corner : Nine → ℚ := fun i => if i = (0,0) then 1 else 0

def permInv : Mat9 := of fun i j =>
  if i.1 = i.2 ∧ j.1 = j.2 then (!![1,1,1;1,1,2;1,0,1] : Matrix (Fin 3) (Fin 3) ℚ) i.1 j.1
  else koszul perm3 j i

theorem det_inverse : detInv * koszul detQ = 1 := by
  ext ⟨i,u⟩ ⟨j,v⟩
  revert i u j v
  decide +kernel

theorem perm_inverse : permInv * (koszul perm3 + vecMulVec corner corner) = 1 := by
  ext ⟨i,u⟩ ⟨j,v⟩
  revert i u j v
  decide +kernel

theorem det_lower {r : ℕ} (h : Length detQ r) : 5 ≤ r := by
  have le := rank_mul_le_right detInv (koszul detQ)
  rw [det_inverse,rank_one,Fintype.card_prod,Fintype.card_fin] at le
  obtain ⟨t,ht⟩ := h
  rw [← ht] at le
  have := le.trans (koszul_bound t)
  omega

theorem perm_lower {r : ℕ} (h : Length perm3 r) : 4 ≤ r := by
  have le := rank_mul_le_right permInv (koszul perm3 + vecMulVec corner corner)
  rw [perm_inverse,rank_one,Fintype.card_prod,Fintype.card_fin] at le
  obtain ⟨t,ht⟩ := h
  rw [← ht] at le
  have := (le.trans (subadd_rank ..)).trans
    (Nat.add_le_add (koszul_bound t) (rank_vecMulVec_le ..))
  omega

def liftTerm (t : Term ℤ) : Term ℚ :=
  (fun i => t.1 i, fun j => t.2.1 j, fun k => t.2.2 k)

theorem integer_lift {r : ℕ} (h : Length det3 r) : Length detQ r := by
  obtain ⟨t,ht⟩ := h
  refine ⟨liftTerm ∘ t,?_⟩
  funext i j k
  rw [detQ,← ht]
  simp [formula,liftTerm,atom]

theorem rank_inversion :
    IsLeast {r | Length perm3 r} 4 ∧ IsLeast {r | Length det3 r} 5 ∧
    IsLeast {r | Length detQ r} 5 ∧ (4 : ℕ) < 5 :=
  ⟨⟨⟨glynn,glynn_exact⟩,fun _ h => perm_lower h⟩,
   ⟨⟨five,five_exact⟩,fun _ h => det_lower (integer_lift h)⟩,
   ⟨integer_lift ⟨five,five_exact⟩,fun _ h => det_lower h⟩,by decide⟩

end RhoFloor.Track72
