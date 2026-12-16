module
public import RhoFloor.Frontier.Track115Extension

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

variable {s a : ℕ}

/-- Greedy elimination in a filtered row space. Skipped rows have a
representation using earlier pivots, even at the first use of a coordinate. -/
theorem greedy_rows {V : Type} [AddCommGroup V] [Module Bit V] (r : ℕ → V) (m : ℕ) :
    ∃ B ⊆ range m, LinearIndepOn Bit r (B : Set ℕ) ∧
      ∀ j < m, r j ∈ Submodule.span Bit (r '' {i | i ∈ B ∧ i ≤ j}) := by
  induction m with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨B,sub,ind,rep⟩ := ih
    by_cases h : r m ∈ Submodule.span Bit (r '' (B : Set ℕ))
    · refine ⟨B,sub.trans (range_mono (by omega)),ind,?_⟩
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact rep j lt
      refine Submodule.span_mono (Set.image_mono ?_) h
      exact fun i hi => ⟨hi,(mem_range.mp (sub hi)).le⟩
    refine ⟨insert m B,insert_subset (mem_range.mpr (by omega)) (sub.trans (range_mono (by omega))),
      ?_,?_⟩
    · rw [Finset.coe_insert]
      exact ind.insert h
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · refine Submodule.span_mono (Set.image_mono ?_) (rep j lt)
      exact fun i hi => ⟨mem_insert_of_mem hi.1,hi.2⟩
    exact Submodule.subset_span ⟨_,⟨mem_insert_self ..,le_rfl⟩,rfl⟩

theorem split_columns {G : Type} [Fintype G] (u : G → Finset (G × Bool)) (x : G) :
    let rest := if x ∈ shared u then u x else ∅
    (cut u x).card ≤ 1 ∧ Disjoint (cut u x) rest ∧ cut u x ∪ rest = u x := by
  by_cases h : x ∈ shared u
  · simp [cut,h]
  have small : (u x).card ≤ 1 := by simp [shared] at h; omega
  simp [cut,h,small]

/-- Fix a raw input. Coordinates are available at the indicated times.
A pin before time i cannot depend on a later coordinate. -/
def through (time : Fin a → Fin s) (i : Fin s) (y v : Cube a) :=
  ∀ j, time j ≤ i → y j = v j

theorem graph_equivalence (time : Fin a → Fin s) (row : Fin a → Cube s → Bit)
    (causal : ∀ j z v, (∀ i < time j, z i = v i) → row j z = row j v)
    (pinAt : Fin s → Cube a → Prop)
    (locality : ∀ i y v, through time i y v → pinAt i y → pinAt i v)
    (z : Cube s) (formal : Cube a → Cube s)
    (graph : Cube a) (definition : ∀ j, graph j = row j z)
    (graphStep : ∀ i y, through time i y graph →
      (∀ j < i, formal y j = z j) → (∀ j ≤ i, pinAt j graph) → formal y i = z i)
    (y : Cube a) (pins : ∀ i, pinAt i y) :
    (∀ j, y j = row j (formal y)) ↔ y = graph := by
  have run (h : (∀ j, y j = row j (formal y)) ∨ y = graph) : formal y = z := by
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have pre : through time i y graph := by
        intro j hj
        rcases h with h|h
        · rw [h,definition]
          exact causal _ _ _ (fun k hk => ih k (lt_of_lt_of_le hk hj))
        rw [h]
      apply graphStep _ _ pre ih
      intro j hj
      exact locality j y graph (fun r hr => pre r (hr.trans hj)) (pins j)
  constructor
  · intro h
    exact funext fun j => by rw [h,run (.inl h),definition]
  intro h j
  rw [run (.inr h),h,definition]

theorem bypass_on_graph : ∀ A B : Bit, (¬ A = 0) → A*B = B := by unfold Bit; decide

theorem graph_only_example :
    (∀ y : Bit, y = 1 → y*1 = 1) ∧ (∃ y : Bit, y*1 ≠ 1) := by unfold Bit; decide

theorem correction_rank {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module Bit X] [Module Bit Y] [FiniteDimensional Bit X] (p : X →ₗ[Bit] Y)
    (U : Submodule Bit X) (unique : ∀ x ∈ U, ∀ y ∈ U, p x = p y → x = y) :
    finrank Bit (p.comp U.subtype).range = finrank Bit U := by
  apply LinearMap.finrank_range_of_inj
  intro x y e
  exact Subtype.ext (unique x x.property y y.property e)

end
end RhoFloor.Track115
