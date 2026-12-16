module
public import RhoFloor.Frontier.Track116Exposure

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

variable {s D : ℕ}
abbrev Records (s D : ℕ) := Fin s → Fin D
abbrev Parents (s D : ℕ) := Fin s → Fin D → Finset (Fin s)

def pending (need : Parents s D) (start seen : Finset (Fin s)) (x : Records s D) :=
  (start ∪ seen.biUnion fun i => need i (x i)) \ seen

def nextSlot (need : Parents s D) (start seen : Finset (Fin s)) (x : Records s D) :=
  let q := pending need start seen x
  if h : q.Nonempty then some (q.max' h) else none

theorem fresh_next (need : Parents s D) (start seen : Finset (Fin s)) (x : Records s D)
    (i : Fin s) (step : nextSlot need start seen x = some i) : i ∉ seen := by
  unfold nextSlot at step
  dsimp at step
  split at step
  · rename_i h
    exact Option.some.inj step ▸ (mem_sdiff.mp (max'_mem _ h)).2
  contradiction

theorem same_next (need : Parents s D) (start seen : Finset (Fin s)) (x y : Records s D)
    (agree : y ∈ cylinder seen x) : nextSlot need start seen y = nextSlot need start seen x := by
  have e : pending need start seen y = pending need start seen x := by
    unfold pending
    rw [biUnion_congr (s₂ := seen) rfl (t₂ := fun i => need i (x i)) (fun i hi =>
      congrArg (need i) ((mem_filter.mp agree).2 i hi))]
  unfold nextSlot
  simp only [e]

theorem closed_values {Y : Type} (need : Parents s D) (start seen : Finset (Fin s))
    (eval : Records s D → Fin s → Y)
    (locality : ∀ x y i, x i = y i → (∀ j ∈ need i (x i), j < i ∧ eval x j = eval y j) →
      eval x i = eval y i)
    (dag : ∀ i a j, j ∈ need i a → j < i)
    (x y : Records s D) (agree : y ∈ cylinder seen x)
    (done : nextSlot need start seen x = none) : ∀ i ∈ start, eval x i = eval y i := by
  have closed : start ∪ seen.biUnion (fun i => need i (x i)) ⊆ seen := by
    apply sdiff_eq_empty_iff_subset.mp
    unfold nextSlot at done
    dsimp at done
    split at done
    · contradiction
    exact not_nonempty_iff_eq_empty.mp (by assumption)
  suffices ∀ i ∈ seen, eval x i = eval y i from
    fun i hi => this i (closed (mem_union_left _ hi))
  intro i hi
  induction i using WellFounded.induction
      (show WellFounded ((· < ·) : Fin s → Fin s → Prop) from wellFounded_lt) with
  | h i ih =>
    apply locality _ _ _ ((mem_filter.mp agree).2 i hi).symm
    intro j hj
    exact ⟨dag _ _ _ hj,ih j (dag _ _ _ hj)
      (closed (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hj⟩)))⟩

-- A single execution on a complete string, cut off after the fuel runs out.
def finish (need : Parents s D) (start : Finset (Fin s)) (test : Records s D → Bool) :
    ℕ → Finset (Fin s) → Records s D → ℕ
  | 0, seen, x => if nextSlot need start seen x = none then (test x).toNat else 0
  | H+1, seen, x =>
    match nextSlot need start seen x with
    | none => (test x).toNat
    | some i => finish need start test H (insert i seen) x

-- Branch only on the fresh record. The representative x carries arbitrary
-- values in the untouched slots, which are never branched on at a leaf.
def estimate (need : Parents s D) (start : Finset (Fin s)) (test : Records s D → Bool) :
    ℕ → Finset (Fin s) → Records s D → ℕ
  | 0, seen, x => if nextSlot need start seen x = none then D^(s-#seen)*(test x).toNat else 0
  | H+1, seen, x =>
    match nextSlot need start seen x with
    | none => D^(s-#seen)*(test x).toNat
    | some i => ∑ a, estimate need start test H (insert i seen) (Function.update x i a)

theorem extend_cylinder (seen : Finset (Fin s)) (x : Records s D) (i : Fin s) (off : i ∉ seen)
    (a : Fin D) : cylinder (insert i seen) (Function.update x i a) =
      (cylinder seen x).filter fun y => y i = a := by
  ext y
  simp only [cylinder,mem_filter,mem_univ,true_and,forall_mem_insert,Function.update_self]
  have e : (∀ j ∈ seen, y j = Function.update x i a j) ↔ ∀ j ∈ seen, y j = x j := by
    apply forall_congr'
    intro j
    exact forall_congr' fun h => by rw [Function.update_of_ne (show j ≠ i from fun l => off (l ▸ h))]
  rw [e,and_comm]

theorem estimate_exact (need : Parents s D) (start : Finset (Fin s)) (test : Records s D → Bool)
    (pos : 0 < D) (localTest : ∀ seen x y, y ∈ cylinder seen x →
      nextSlot need start seen x = none → test y = test x)
    (H : ℕ) (seen : Finset (Fin s)) (x : Records s D) :
    estimate need start test H seen x =
    ∑ y ∈ cylinder seen x, finish need start test H seen y := by
  have size (I : Finset (Fin s)) (v : Records s D) : #(cylinder I v) = D^(s-#I) := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos pos #I)
    rw [memo_weight,Nat.pow_sub_mul_pow _ (by simpa using card_le_univ I)]
  induction H generalizing seen x with
  | zero =>
    rw [estimate]
    cases h : nextSlot need start seen x with
    | none =>
      rw [← size seen x,← smul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro y hy
      simp [finish,same_next need start seen x y hy,h,localTest _ _ _ hy h]
    | some i =>
      simp only [reduceCtorEq,ite_false]
      symm
      exact sum_eq_zero fun y hy => by simp [finish,same_next need start seen x y hy,h]
  | succ H ih =>
    rw [estimate]
    cases h : nextSlot need start seen x with
    | none =>
      simp only
      rw [← size seen x,← smul_eq_mul,← sum_const]
      exact sum_congr rfl fun y hy => by simp [finish,same_next need start seen x y hy,h,localTest _ _ _ hy h]
    | some i =>
      simp only
      simp_rw [ih,extend_cylinder seen x i (fresh_next need start seen x i h)]
      rw [sum_fiberwise (cylinder seen x) (fun y => y i)]
      exact sum_congr rfl fun y hy => by simp [finish,same_next need start seen x y hy,h]

theorem estimate_from_below (need : Parents s D) (start : Finset (Fin s)) (test : Records s D → Bool)
    (H : ℕ) (seen : Finset (Fin s)) (x : Records s D) :
    finish need start test H seen x ≤ (test x).toNat ∧
    (test x).toNat + finish need start (fun _ => true) H seen x ≤ finish need start test H seen x + 1 := by
  induction H generalizing seen with
  | zero => simp [finish]; split <;> cases test x <;> simp
  | succ H ih =>
    simp only [finish]
    cases nextSlot need start seen x with
    | none => simp
    | some i => exact ih _

end RhoFloor.Track116
