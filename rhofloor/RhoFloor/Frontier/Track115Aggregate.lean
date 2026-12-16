module
public import RhoFloor.Frontier.Track114

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

open Submodule
variable {X I : Type} [Fintype X]

def activeRows (M : X → X → ℚ) := univ.filter fun i => M i ≠ 0

theorem support_cover (M : X → X → ℚ) (symm : ∀ i j, M i j = M j i)
    (D : ℕ) (sparse : ∀ i, #{j | M i j ≠ 0} ≤ D) :
    let R := finrank ℚ (span ℚ (Set.range M))
    R ≤ (activeRows M).card ∧ (activeRows M).card ≤ D*R := by
  intro R
  obtain ⟨B,sub,count,basis,_⟩ := exists_finset_span_eq_linearIndepOn ℚ (Set.range M)
  constructor
  · let rows : activeRows M → X → ℚ := fun i => M i
    have e : span ℚ (Set.range M) ≤ span ℚ (Set.range rows) := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases h : M i = 0
      · rw [h]; exact zero_mem _
      exact subset_span ⟨⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩,rfl⟩
    exact (Submodule.finrank_mono e).trans
      ((finrank_range_le_card (R := ℚ) rows).trans (Fintype.card_coe _).le)
  let supp (r : X → ℚ) := univ.filter fun i => r i ≠ 0
  have cover : activeRows M ⊆ B.biUnion supp := by
    intro i hi
    by_contra miss
    have zero : span ℚ (B : Set (X → ℚ)) ≤ (LinearMap.proj i : (X → ℚ) →ₗ[ℚ] ℚ).ker := by
      apply span_le.mpr
      intro r hr
      change r i = 0
      exact by_contra fun ne => miss (mem_biUnion.mpr
        ⟨r,hr,mem_filter.mpr ⟨mem_univ _,ne⟩⟩)
    rw [basis] at zero
    apply (mem_filter.mp hi).2
    funext j
    rw [symm]
    exact zero (subset_span (Set.mem_range_self j))
  rw [mul_comm,show R = B.card from count.symm]
  apply (card_le_card cover).trans
  apply card_biUnion_le_card_mul
  intro r hr
  obtain ⟨i,rfl⟩ := sub hr
  exact sparse i

omit [Fintype X] in
theorem squared_prefix [Fintype I] (P : Finset X) (W : I → X → ℚ) :
    0 < ∑ i, ∑ x ∈ P, (W i x)^2 ↔ ∃ i, ∃ x ∈ P, W i x ≠ 0 := by
  constructor
  · intro h
    by_contra! bad
    have z (i : I) : ∑ x ∈ P, W i x^2 = 0 :=
      sum_eq_zero fun x hx => by rw [bad i x hx]; norm_num
    simp [z] at h
  rintro ⟨i,x,hx,e⟩
  exact (sq_pos_of_ne_zero e).trans_le
    ((single_le_sum (f := fun y => W i y^2) (fun _ _ => sq_nonneg _) hx).trans
      (single_le_sum (f := fun j => ∑ y ∈ P, W j y^2)
        (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ i)))

omit [Fintype X] in
theorem signed_intersections [Fintype I] (P : Finset X) (a : I → ℚ) (A : I → Finset X) :
    (∑ x ∈ P, (∑ i, if x ∈ A i then a i else 0)^2) =
      ∑ i, ∑ j, a i*a j*(({x ∈ P | x ∈ A i ∧ x ∈ A j}.card):ℚ) := by
  simp_rw [sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ A i <;> by_cases e : x ∈ A j <;> simp [h,e]

omit [Fintype X] in
theorem adaptive_extension {State : Type} (start : State) (ask : State → Finset X)
    (step : State → (X → Bit) → State)
    (locality : ∀ s u v, (∀ x ∈ ask s, u x = v x) → step s u = step s v)
    (states : ℕ → State) (answers : ℕ → X → Bit)
    (init : states 0 = start) (run : ∀ n, states (n+1) = step (states n) (answers n))
    (n : ℕ) (consistent : ∀ i < n, ∀ j < n, ∀ x ∈ ask (states i),
      x ∈ ask (states j) → answers i x = answers j x) :
    ∃ w : X → Bit, ∀ i ≤ n, states i = (fun s => step s w)^[i] start := by
  let used (x) := ∃ i < n, x ∈ ask (states i)
  let word (x) := if h : used x then answers (Classical.choose h) x else 0
  refine ⟨word,?_⟩
  intro i hi
  induction i with
  | zero => exact init
  | succ i ih =>
    rw [Function.iterate_succ_apply',run,← ih (by omega)]
    apply locality
    intro x hx
    have h : used x := ⟨i,hi,hx⟩
    simp only [word,dite_eq_left h]
    exact consistent i hi _ (Classical.choose_spec h).1 _ hx (Classical.choose_spec h).2

end
end RhoFloor.Track115
