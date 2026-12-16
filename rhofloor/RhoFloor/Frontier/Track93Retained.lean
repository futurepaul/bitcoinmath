module

public import RhoFloor.Frontier.Track93Rank

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

variable {I : Type} {n : ℕ} {x : I → Cube n} {z : Cube n → ℝ}

private theorem short_sum (pos : ∀ v, 0 ≤ z v) (ret : Retained x z) (T : Finset I)
    (ht : T.Nonempty) (L : List (Cube n)) (nd : L.Nodup) (sub : L.toFinset ⊆ dirs x T) :
    (L.map z).sum ≤ ((T.card-1:ℕ):ℝ) := by
  classical
  rw [← List.sum_toFinset _ nd]
  exact (sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => pos v)).trans
    ((ret T).trans (by exact_mod_cast affine_size x T ht))

private theorem third {a b c : Cube n} (h : b ≠ c) : b+a ≠ a+c := by
  rw [add_comm b]; exact fun e => h (add_left_cancel e)

private theorem cross {a b c d : Cube n} (h : a+b ≠ c+d) : a+c ≠ b+d := by
  intro e
  apply h
  calc
    a+b = (a+c)+(b+c) := by rw [add_add_add_comm,double,add_zero]
    _ = c+d := by rw [e,add_add_add_comm,double,zero_add,add_comm]

theorem triangle_from_rank (hx : Function.Injective x) (hz : z 0 = 0)
    (pos : ∀ v, 0 ≤ z v) (ret : Retained x z) (i j k : I) :
    z (x i+x j) + z (x i+x k) + z (x j+x k) ≤ 2 := by
  classical
  have single (a b : I) : z (x a+x b) ≤ 1 := by
    have s := short_sum pos ret {a,b} (by simp) [x a+x b] (by simp)
      (by simp only [List.toFinset_cons,List.toFinset_nil,insert_subset_iff,empty_subset,and_true]
          exact dir_mem x (by simp) (by simp))
    have le : #{a,b} ≤ 2 := (card_insert_le ..).trans (by simp)
    have l : ((#{a,b}-1:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show #{a,b}-1 ≤ 1 by omega)
    simpa using s.trans l
  by_cases ij : i = j
  · subst j; rw [double,hz]; linarith [single i k]
  by_cases ik : i = k
  · subst k; rw [double,hz,add_comm (x j)]; linarith [single i j]
  by_cases jk : j = k
  · subst k; rw [double,hz]; linarith [single i j]
  have s := short_sum pos ret {i,j,k} (by simp) [x i+x j,x i+x k,x j+x k]
    (by simp [hx.eq_iff,jk,ij,third (a := x j) (hx.ne ik)])
    (by
      simp only [List.toFinset_cons,List.toFinset_nil,insert_subset_iff,empty_subset,and_true]
      exact ⟨dir_mem x (by simp) (by simp),dir_mem x (by simp) (by simp),
        dir_mem x (by simp) (by simp)⟩)
  simpa [ij,ik,jk,add_assoc] using s

theorem tetra_from_rank (hx : Function.Injective x) (pos : ∀ v, 0 ≤ z v)
    (ret : Retained x z) (i j k l : I) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (e : x i+x j ≠ x k+x l) :
    six (fun a b => z (x a+x b)) i j k l ≤ 3 := by
  classical
  have e' : x i+x j ≠ x l+x k := by rwa [add_comm (x l)]
  have nd : [x i+x j,x i+x k,x i+x l,x j+x k,x j+x l,x k+x l].Nodup := by
    simp [hx.eq_iff,ij,ik,jk,jl,kl,e,cross e,cross e',third (a := x j) (hx.ne ik),third (a := x j) (hx.ne il),third (a := x k) (hx.ne il),
      third (a := x k) (hx.ne jl)]
  have h := short_sum pos ret {i,j,k,l} (by simp) _ nd (by
    simp only [List.toFinset_cons,List.toFinset_nil,insert_subset_iff,empty_subset,and_true]
    refine ⟨dir_mem x ?_ ?_,dir_mem x ?_ ?_,dir_mem x ?_ ?_,dir_mem x ?_ ?_,
      dir_mem x ?_ ?_,dir_mem x ?_ ?_⟩ <;> simp)
  simpa [six,ij,ik,il,jk,jl,kl,add_assoc] using h

theorem referee_collision [Fintype I] (hx : Function.Injective x) (hz : z 0 = 0)
    (pos : ∀ v, 0 ≤ z v) (ret : Retained x z) {q : I → ℝ} (hq : prob q) :
    energy (fun i j => z (x i+x j)) q < 576/1000 := by
  classical
  exact weighted_collision x hx (fun i j => by rw [add_comm]) (fun i => by rw [double,hz])
    (fun _ _ => pos _) (set_bound x hx hz pos ret) (triangle_from_rank hx hz pos ret)
    (tetra_from_rank hx pos ret) hq

end RhoFloor.Track93
