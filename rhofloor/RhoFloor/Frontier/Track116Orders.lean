module
public import RhoFloor.Frontier.Track116Singleton

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

open Filter Topology

def bitOrder {M : ℕ} (w : Row M) :=
  (List.finRange M).filter w ++ (List.finRange M).filter fun x => !w x

theorem sorted_order {M : ℕ} (w : Row M) :
    (bitOrder w).Perm (List.finRange M) ∧
    ∃ t, ∀ i (h : i < (bitOrder w).length), w (bitOrder w)[i] = decide (i < t) := by
  refine ⟨List.filter_append_perm ..,((List.finRange M).filter w).length,?_⟩
  intro i h
  unfold bitOrder at *
  by_cases l : i < ((List.finRange M).filter w).length
  · rw [List.getElem_append_left l,decide_eq_true l]
    exact (List.mem_filter.mp (List.getElem_mem l)).2
  rw [List.getElem_append_right (le_of_not_gt l),decide_eq_false l]
  have r : i - ((List.finRange M).filter w).length <
      ((List.finRange M).filter fun x => !w x).length := by rw [List.length_append] at h; omega
  simpa using (List.mem_filter.mp (List.getElem_mem r)).2

def mixedBlock {M : ℕ} (w : Row M) (Q j : ℕ) :=
  ∃ (i k : ℕ) (hi : i < (bitOrder w).length) (hk : k < (bitOrder w).length),
    j*Q ≤ i ∧ i < (j+1)*Q ∧ j*Q ≤ k ∧ k < (j+1)*Q ∧
    w (bitOrder w)[i] ≠ w (bitOrder w)[k]

theorem only_mixed {M : ℕ} (w : Row M) (Q i j : ℕ) (a : mixedBlock w Q i)
    (b : mixedBlock w Q j) : i = j := by
  obtain ⟨t,h⟩ := (sorted_order w).2
  have cross (u : ℕ) (m : mixedBlock w Q u) : u*Q < t ∧ t < (u+1)*Q := by
    obtain ⟨x,y,hx,hy,l,r,s,p,ne⟩ := m
    rw [h x hx,h y hy] at ne
    by_cases left : x < t <;> by_cases right : y < t <;> simp [left,right] at ne <;> omega
  have := cross i a
  have := cross j b
  rcases lt_trichotomy i j with e|e|e
  · have := Nat.mul_le_mul_right Q (show i+1 ≤ j from e); omega
  · exact e
  have := Nat.mul_le_mul_right Q (show j+1 ≤ i from e); omega

theorem adaptive_zero {M : ℕ} {V : Type} (w : Row M) (Q P : ℕ) (G : Finset V)
    (use : ℕ → V → Prop) (stops : ∀ i v, use i v → mixedBlock w Q i) :
    extra G use P = 0 := by
  apply sum_eq_zero
  intro c _
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨_,⟨i,l,h⟩,j,r,k⟩ := mem_filter.mp hv
  have := only_mixed w Q i j (stops i v h) (stops j v k)
  omega

theorem power_ratio (sd qd : ℕ → ℝ) (leading : Tendsto sd atTop (𝓝 1))
    (scale : Tendsto qd atTop (𝓝 (10/11))) :
    Tendsto (fun n => sd n * qd n) atTop (𝓝 (10/11)) ∧
    ∀ᶠ n in atTop, sd n * qd n < 19/20 := by
  have h : Tendsto (fun n => sd n * qd n) atTop (𝓝 (10/11)) := by
    simpa using leading.mul scale
  exact ⟨h,h.eventually (gt_mem_nhds (by norm_num : (10:ℝ)/11 < 19/20))⟩

-- Quantifier reversal. Order generation can call a proposed printer
-- first, and the resulting permutation remains an order of the same rows.
theorem no_common_order (M : ℕ → ℕ) (print : ∀ N, Row (M N))
    (q P Q : ℕ → ℕ) (objects : ℕ → Finset ℕ)
    (use : ℕ → List ℕ → ℕ → ℕ → Prop)
    (stop : ∀ N i v, use N ((bitOrder (print N)).map Fin.val) i v → mixedBlock (print N) (Q N) i)
    (static : ∀ᶠ N in atTop, 20*#(objects N)*q N < 19*M N) :
    ∃ order : ∀ N, List (Fin (M N)), (∀ N, (order N).Perm (List.finRange (M N))) ∧
      ∀ᶠ N in atTop, 20*(#(objects N)+extra (objects N) (use N ((order N).map Fin.val)) (P N))*q N <
        19*M N := by
  refine ⟨fun N => bitOrder (print N),fun N => (sorted_order _).1,?_⟩
  filter_upwards [static] with N h
  rwa [adaptive_zero (print N) (Q N) _ _ _ (stop N),add_zero]

theorem strict_enlargement {X : Type} (half prior capped : Finset X) (r : ℕ)
    (large : 2 ≤ r) (free : 2^(8*r) ≤ #half) (old : #prior ≤ 2^(4*r))
    (light : #capped ≤ 2^(7*r)) : ∃ w ∈ half, w ∉ prior ∪ capped := by
  have le := (card_union_le prior capped).trans (Nat.add_le_add
    (old.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4*r ≤ 7*r))) light)
  rw [← two_mul,← pow_succ'] at le
  exact exists_mem_notMem_of_card_lt_card (le.trans_lt
    ((Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 7*r+1 < 8*r)).trans_le free))

end RhoFloor.Track116
