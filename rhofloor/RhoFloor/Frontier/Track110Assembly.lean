module
public import RhoFloor.Frontier.Track110Holder
public import RhoFloor.Frontier.Track110Weights
public import RhoFloor.Frontier.Track110Dispatch
public import RhoFloor.Frontier.Track110Unary

@[expose] public section
namespace RhoFloor.Track110
open Finset Module Track105
open scoped Classical
noncomputable section

theorem symbolic_count {s r : ℕ} {K : Type} [Fintype K]
    (E : Fin s → Cube s) (c d α : Cube s) (P : Finset (Cube s)) (f : Cube s → ℕ)
    (coords : Cube s ≃ (Fin r → Bit) × K)
    (feasible : ∀ x ∈ P, ∃ A, passes E c d α x A)
    (tree : MaskTree (fun x => #{i | (c+d+pushRow E x) i = 0}) f
      (fun x => #{i | (c+d+pushRow E x) i = 0 ∧ x i = 0})
      (fun x => #{A | passes E c d α x A}) s (2^s) 0 0 0 P)
    (pivot : ∀ x ∈ P, #{i | (coords x).1 i = 0} ≤ #{i | (c+d+pushRow E x) i = 0}) :
    (P.card:ℝ) ≤ (2:ℝ)^((s:ℝ)-973*r/10000) := by
  refine feasible_count P _ s r ?_ (rank_moment P coords _ pivot)
  apply weighted_masks _ _ _ _ s P tree
  intro x hx
  obtain ⟨A,ha⟩ := feasible x hx
  have eq := scan_dimension _ _ _ _ tree rfl _ hx
  rw [eq]
  exact Nat.pow_le_pow_right (by decide) (formal_fiber E c d α x A ha _ eq)

theorem formal_example :
    MaskTree (fun _ : Bool => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2)
      2 4 0 0 0 ({false} ∪ {true}) := by
  refine .fork (k := 2) (L := {false}) (R := {true}) 0 (Or.inl rfl) (by simp) ?_ ?_
  · apply MaskTree.forced 1; exact .leaf false
  apply MaskTree.forced 1; exact .leaf true

theorem rank_example :
    ∃ K W : Submodule Bit (Cube 1), Revealed K W 0 1 1 ∧ finrank Bit W = 1 := by
  let x : Cube 1 := fun _ => 1
  have h : x ∉ (⊥ : Submodule Bit (Cube 1)) := by
    intro e
    have : x = 0 := e
    exact one_ne_zero (congrFun this 0)
  have e := Revealed.dependent (Revealed.inactive .start x h) x h
    (by rw [bot_sup_eq]; exact Submodule.subset_span (by simp))
  exact ⟨_,_,e,(ranks e).2.2⟩

theorem exposure_example :
    ∃ x : ℝ, Exposure 2 x ∧ 0 < x ∧ x ≤ 1 := by
  have e := Exposure.two (.one .stop .stop) (.known .stop) (.idle .stop)
  exact ⟨_,e,by positivity,moment_induction e⟩

theorem low_example :
    (2:ℕ)^3 + 2^3 = 2^4 ∧ 2^3 + 2^3 < (2:ℕ)^5 := by decide

theorem count_pairs {I : Type} [Fintype I] (w : I → ℕ) (cap : ℕ) (h : ∀ i, w i ≤ cap) :
    #{z : I × Fin cap | z.2.val < w z.1} = ∑ i, w i := by
  rw [card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  change (∑ j : Fin cap, if j.val < w i then 1 else 0) = w i
  rw [← card_filter]
  have e : (univ.filter fun j : Fin cap => j.val < w i).image Fin.val = range (w i) := by
    ext j
    simp only [mem_image,mem_filter,mem_univ,true_and,mem_range]
    exact ⟨fun ⟨a,u,b⟩ => b ▸ u,fun a => ⟨⟨j,a.trans_le (h i)⟩,a,rfl⟩⟩
  rw [← card_image_of_injective _ Fin.val_injective,e,card_range]

theorem fixed_gap_example : (0:ℚ) < 1/2 ∧ 1/2 < (1:ℚ) ∧
    ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ k : ℕ, 1 ≤ (1-ε)*max 1 ((k:ℝ)/c) := by
  refine ⟨by norm_num,by norm_num,fun c hc ε _ he => ?_⟩
  obtain ⟨k,h⟩ := exists_nat_gt (c/(1-ε))
  refine ⟨k,le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))⟩
  rw [← mul_div_assoc,le_div_iff₀ hc]
  linarith [(div_lt_iff₀ (by linarith : 0 < 1-ε)).mp h]

end
end RhoFloor.Track110
