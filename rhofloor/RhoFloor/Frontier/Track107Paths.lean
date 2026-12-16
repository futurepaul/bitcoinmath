module
public import RhoFloor.Frontier.Track107Reuse

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

variable {A : Type} [Fintype A]

-- Compare the current suffix with the reversed partial word being built.
-- A is a type of paths, so equal output labels retain their multiplicity.
def survivors (label : A → List Bool) (p : List Bool) :=
  univ.filter fun x => (label x).take p.length = p.reverse

theorem path_split (M : ℕ) (label : A → List Bool) (full : ∀ x, (label x).length = M)
    (p : List Bool) (short : p.length < M) :
    #(survivors label (false::p)) + #(survivors label (true::p)) = #(survivors label p) := by
  have step (x : A) (b : Bool) :
      x ∈ survivors label (b::p) ↔ x ∈ survivors label p ∧
        (label x)[p.length]'(by rw [full]; exact short) = b := by
    simp only [survivors,mem_filter,mem_univ,true_and,List.length_cons,List.reverse_cons]
    rw [List.take_add_one,List.getElem?_eq_getElem (by rw [full]; exact short)]
    rw [Option.toList_some]
    constructor
    · intro h
      simpa only [List.cons.injEq,and_true] using List.append_inj' h rfl
    rintro ⟨a,c⟩; rw [a,c]
  have dis : Disjoint (survivors label (false::p)) (survivors label (true::p)) := by
    apply disjoint_left.mpr
    intro x h k
    exact Bool.false_ne_true (((step x _).mp h).2.symm.trans ((step x _).mp k).2)
  rw [← card_union_of_disjoint dis]
  congr 1
  ext x
  rw [mem_union,step,step]
  cases (label x)[p.length]'(by rw [full]; exact short) <;> simp

theorem path_escape (M : ℕ) (label : A → List Bool) (full : ∀ x, (label x).length = M)
    (few : Fintype.card A < 2^M) :
    ∃ y : List Bool, y.length = M ∧ ∀ x, label x ≠ y := by
  have pick (n : ℕ) (p : List Bool) (len : p.length+n = M)
      (small : #(survivors label p) < 2^n) :
      ∃ y : List Bool, y.length = M ∧ ∀ x, label x ≠ y := by
    induction n generalizing p with
    | zero =>
      simp only [pow_zero] at small
      refine ⟨p.reverse,by simpa using len,fun x eq => ?_⟩
      have h : x ∈ survivors label p := mem_filter.mpr ⟨mem_univ _,by simp [eq]⟩
      have := card_pos.mpr ⟨x,h⟩
      omega
    | succ n ih =>
      have e := path_split M label full p (by omega)
      rw [pow_succ] at small
      by_cases b : #(survivors label (false::p)) < 2^n
      · exact ih _ (by simp; omega) b
      exact ih (true::p) (by simp; omega) (by omega)
  exact pick M [] (by simp) ((card_le_univ _).trans_lt few)

theorem reuse_escape {σ : Type} (a s w P H M : ℕ)
    (order : A → Fin H) (frames : A → List (List Bool))
    (unique : ∀ x y, order x = order y → frames x = frames y → x = y)
    (init : Fin H → σ) (size : σ → List Bool → ℕ) (nextState : σ → List Bool → σ)
    (valid : ∀ x, framed (2*a+1) size nextState (frames x) (init (order x)))
    (layers : ∀ x, (frames x).length = P)
    (birth live : A → Fin P → ℕ)
    (budgeted : ∀ x, ∑ i, birth x i ≤ s) (carried : ∀ x, ∑ i, live x i ≤ w*(P-1))
    (paid : ∀ x, (frames x).flatten.length ≤ ∑ i, (2*a+1+(3*a+10)*birth x i+6*live x i))
    (label : A → List Bool) (full : ∀ x, (label x).length = M)
    (gap : bill a s w P H < M) :
    ∃ y : List Bool, y.length = M ∧ ∀ x, label x ≠ y := by
  let D := (3*a+10)*s + 6*w*(P-1) + (2*a+1)*P
  have fit (x) : (frames x).flatten.length ≤ D := by
    have e := payload_total a s w P H (birth x) (live x) (budgeted x) (carried x)
    exact (paid x).trans (Nat.le_of_add_le_add_right e)
  exact path_escape M label full ((path_count (2*a+1) P H D order frames unique init size
    nextState valid layers fit).trans_lt (Nat.pow_lt_pow_right (by decide) gap))

theorem memory_example :
    ∃ y : List Bool, y.length = 2 ∧ ∀ i : Fin 3, [decide (i = 1),decide (i = 2)] ≠ y := by
  exact path_escape 2 _ (by simp) (by decide)

end RhoFloor.Track107
