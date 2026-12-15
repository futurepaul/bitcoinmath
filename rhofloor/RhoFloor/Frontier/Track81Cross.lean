module

public import RhoFloor.Frontier.Track81Heavy

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset
variable {I J : Type} [DecidableEq J]

def doubles (J : Type) [DecidableEq J] : Tags J (J × J) where
  lab e := {e.1,e.2}
  act e S := if e.1 = e.2 then toggle S e.1 else toggle (toggle S e.1) e.2
  width e S := by split <;> simp only [toggle_size] <;> split_ifs <;> omega
  loss e S := by split <;> simp only [toggle_size] <;> split_ifs <;> omega
  fresh := by
    rintro ⟨i,j⟩ S h
    simp at h
    by_cases he : i = j
    · simp [he, toggle_size,h]
    simp [he,h,toggle,Ne.symm he]
  eval := by
    rintro s ⟨i,j⟩ S
    by_cases h : i = j
    · simp only [h,↓reduceIte,phase_toggle]; simp [phase,mul_comm]
    simp only [h,↓reduceIte,phase_toggle]; simp [phase,h]
    ring

variable [DecidableEq I] [Fintype J]
def crossWeight (a : J → I) (w : J → ℚ) (k : I → ℚ) (e : J × J) :=
  if a e.1 = a e.2 ∧ e.1 ≠ e.2 then w e.1 * w e.2 / k (a e.1) else 0

def pairMap (b : J → I) (e : J × J) := (b e.1,b e.2)

omit [DecidableEq J] in
private theorem thin (a b : J → I) (w : J → ℚ) {τ : ℚ} (ht : 0 < τ)
    (hw : ∀ i, |w i| ≤ 1) (hl : ∀ i, w i ≠ 0 → deg (joint a b) (a i,b i) ≤ τ)
    (v : I × I) : pile (joint a b) v (fun i => |w i|) ≤ τ := by
  by_cases h : ∃ i, joint a b i = v ∧ w i ≠ 0
  · obtain ⟨i,rfl,hi⟩ := h
    exact (pile_mono _ _ (fun i _ => hw i)).trans (hl i hi)
  have he : pile (joint a b) v (fun i => |w i|) = 0 := by
    apply sum_eq_zero
    intro i _
    split
    · next hi => change |w i| = 0; rw [show w i = 0 from by_contra (fun hh => h ⟨i,hi,hh⟩),abs_zero]
    rfl
  exact he.le.trans ht.le

omit [Fintype J] in
private theorem cross_abs (a : J → I) (w : J → ℚ) (k : I → ℚ) {K : ℚ}
    (hk : ∀ v, K ≤ k v) (hp : 0 < K) (hw : ∀ i, |w i| ≤ 1)
    (i j : J) : |crossWeight a w k (i,j)| ≤ |w j| / K := by
  unfold crossWeight
  split
  · rw [abs_div,abs_of_pos (hp.trans_le (hk _)),abs_mul]
    exact div_le_div₀ (abs_nonneg _) (mul_le_of_le_one_left (abs_nonneg _) (hw i)) hp (hk _)
  rw [abs_zero]; positivity

theorem cross_load (a b : J → I) (w : J → ℚ) (k : I → ℚ) {K τ : ℚ}
    (hk : ∀ v, K ≤ k v) (hp : 0 < K) (ht : 0 < τ) (hw : ∀ i, |w i| ≤ 1)
    (hl : ∀ i, w i ≠ 0 → deg (joint a b) (a i,b i) ≤ τ) (v : I × I) (i : J) :
    pile (pairMap b) v (fun e => if i ∈ (doubles J).lab e then |crossWeight a w k e| else 0)
      ≤ τ / K + τ / K := by
  let f (u : I) (j : J) := if joint a b j = (a i,u) then |w j| / K else 0
  have hf (u j) : 0 ≤ f u j := by unfold f; split <;> positivity
  have hu (u) : ∑ j, f u j ≤ τ / K := by
    have h := div_le_div_of_nonneg_right (thin a b w ht hw hl (a i,u)) hp.le
    simpa only [pile,f,div_eq_mul_inv,Finset.sum_mul,ite_mul,zero_mul] using h
  calc
    _ ≤ ∑ e : J × J, ((if e.1 = i then f v.2 e.2 else 0) +
        (if e.2 = i then f v.1 e.1 else 0)) := by
      apply sum_le_sum
      rintro ⟨j,l⟩ _
      have h₁ : 0 ≤ (if j = i then f v.2 l else 0) := by split <;> simp [hf]
      have h₂ : 0 ≤ (if l = i then f v.1 j else 0) := by split <;> simp [hf]
      have h₃ := add_nonneg h₁ h₂
      split
      · next h =>
        dsimp only
        by_cases hj : i ∈ (doubles J).lab (j,l)
        · rw [ite_eq_left hj]
          have he : b j = v.1 ∧ b l = v.2 := ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
          by_cases ha : a j = a l ∧ j ≠ l
          · simp only [doubles,mem_insert,mem_singleton] at hj
            rcases hj with rfl|rfl
            · apply le_add_of_le_of_nonneg _ h₂
              simpa [f,joint,he.2,ha.1] using cross_abs a w k hk hp hw i l
            · apply le_add_of_nonneg_of_le h₁
              have eq : crossWeight a w k (j,i) = crossWeight a w k (i,j) := by
                simp [crossWeight,ha.1,ha.2,Ne.symm ha.2,mul_comm]
              rw [eq]
              simpa [f,joint,he.1,ha.1] using cross_abs a w k hk hp hw i j
          simpa [crossWeight,ha] using h₃
        simpa only [ite_eq_right hj] using h₃
      exact h₃
    _ ≤ _ := by
      rw [sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type]
      simpa only [← ite_sum_zero,sum_ite_eq',mem_univ,↓reduceIte] using add_le_add (hu v.2) (hu v.1)

theorem cross_volume (a : J → I) (w : J → ℚ) (k : I → ℚ)
    (hk : ∀ v, deg a v ≤ k v) (hp : ∀ v, 0 < k v) (hw : ∀ i, |w i| ≤ 1) :
    ∑ e, |crossWeight a w k e| ≤ Fintype.card J := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i : J, deg a (a i) / k (a i) := by
      apply sum_le_sum
      intro i _
      unfold deg pile
      rw [div_eq_mul_inv,Finset.sum_mul]
      apply sum_le_sum
      intro j _
      unfold crossWeight
      split
      · next h =>
        rw [abs_div,abs_of_pos (hp _),abs_mul,ite_eq_left h.1.symm,div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) (hw i)).trans (hw j))
          (inv_nonneg.mpr (hp _).le)
      rw [abs_zero]
      split <;> simp [(hp _).le]
    _ ≤ _ := by
      simpa using sum_le_sum (s := univ) (fun i _ => (div_le_one (hp (a i))).mpr (hk _))
