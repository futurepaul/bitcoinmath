module

public import RhoFloor.Frontier.Track88Local

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

open Module
variable {n d : ℕ}

abbrev Supports (n d : ℕ) := {s : Finset (Fin n) // s.card ≤ d}

def point (s : Finset (Fin n)) : Cube n := fun i => if i ∈ s then 1 else 0

def evaluateBall (n d : ℕ) : low n d →ₗ[F] (Supports n d → F) where
  toFun v s := v.val (point s.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluation_injective (n d : ℕ) : Function.Injective (evaluateBall n d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v h
  apply Subtype.ext
  apply ball_injective (show Deg d v.val from v.property)
  intro x hx
  let s : Supports n d := ⟨univ.filter fun i => x i ≠ 0,hx⟩
  have e : point s.val = x := by
    funext i
    rcases bit (x i) with hi|hi <;> simp [point,s,hi]
  rw [← e]
  exact congrFun h s

def synthesize (n d : ℕ) : (Supports n d → F) →ₗ[F] low n d where
  toFun c := ⟨fun x => ∑ s, c s * ∏ i ∈ s.val, x i,by
    refine Deg.sum univ (fun s (x : Cube n) => c s * ∏ i ∈ s.val, x i) fun s _ => ?_
    exact ((Deg.const _ 0).mul (product_degree s.val (fun i (x : Cube n) => x i)
      (fun i => Deg.coord i))).mono (by simpa using s.property)⟩
  map_add' a b := by apply Subtype.ext; funext x; simp [add_mul,sum_add_distrib]
  map_smul' a b := by apply Subtype.ext; funext x; simp [mul_sum,mul_assoc]

theorem synthesis_injective (n d : ℕ) : Function.Injective (synthesize n d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  by_contra hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  let S := univ.filter fun s => c s ≠ 0
  obtain ⟨s,hs,minimal⟩ := exists_min_image S (fun s => s.val.card)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have eq : ∑ t, c t * ∏ j ∈ t.val, point s.val j = 0 :=
    congrFun (congrArg Subtype.val hc) (point s.val)
  rw [sum_eq_single s] at eq
  · rw [prod_eq_one (fun i hi => show point s.val i = 1 from ite_eq_left hi),mul_one] at eq
    exact (mem_filter.mp hs).2 eq
  · intro t _ h
    by_cases hz : c t = 0
    · rw [hz,zero_mul]
    have hn : ¬t.val ⊆ s.val := fun sub =>
      h (Subtype.ext (eq_of_subset_of_card_le sub (minimal t (mem_filter.mpr ⟨mem_univ _,hz⟩))))
    obtain ⟨j,hj,hj'⟩ := not_subset.mp hn
    rw [prod_eq_zero hj (show point s.val j = 0 from ite_eq_right hj'),mul_zero]
  · simp

theorem ball_dimension (n d : ℕ) :
    finrank F (low n d) = ∑ j ∈ range (d+1), n.choose j := by
  have he := le_antisymm (LinearMap.finrank_le_finrank_of_injective (evaluation_injective n d))
    (LinearMap.finrank_le_finrank_of_injective (synthesis_injective n d))
  rw [he,finrank_pi,Fintype.card_subtype]
  have u : (univ : Finset (Finset (Fin n))) = univ.powerset := by ext; simp
  rw [u,card_filter,sum_powerset_apply_card (fun j => if j ≤ d then (1:ℕ) else 0),
    card_univ,Fintype.card_fin]
  simp only [smul_eq_mul,mul_ite,mul_one,mul_zero,← sum_filter]
  rcases le_total d n with h|h
  · rw [show (range (n+1)).filter (fun j => j ≤ d) = range (d+1) by ext; simp; omega]
  · apply sum_subset
    · intro j hj
      simp at hj ⊢; omega
    · intro j hj he
      simp at hj he
      exact Nat.choose_eq_zero_of_lt (by omega)

theorem quadratic_dimension (n : ℕ) : finrank F (low n 2) = 1+n+n.choose 2 ∧
    finrank F (low n 1) = n+1 := by
  simp [ball_dimension,sum_range_succ,add_comm]

end RhoFloor.Track88
