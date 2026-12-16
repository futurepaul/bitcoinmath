module
public import RhoFloor.Frontier.Track116Menu

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

variable {X I : Type} [DecidableEq X]
def weightOn (s u : Finset X) (b : Bool) (f : X → Bool) :=
  if ∀ x ∈ s, x ∉ u → f x = b then 2^#(u \ s) else (0 : ℕ)

theorem weight_split (s u : Finset X) (b : Bool) (f : X → Bool) (x : X) (h : x ∉ u) :
    weightOn s u b (Function.update f x false) + weightOn s u b (Function.update f x true) =
      weightOn s (insert x u) b f := by
  have eq (c : Bool) : (∀ y ∈ s, y ∉ u → Function.update f x c y = b) ↔
      (∀ y ∈ s, y ∉ insert x u → f y = b) ∧ (x ∈ s → c = b) := by
    constructor
    · intro e
      constructor
      · intro y hy hn
        simp only [mem_insert,not_or] at hn
        simpa [hn.1] using e y hy hn.2
      intro xs
      simpa using e x xs h
    rintro ⟨e,k⟩ y ys yu
    by_cases l : y = x
    · subst y; simp [k ys]
    simpa [l] using e y ys (by simp [l,yu])
  unfold weightOn
  simp only [eq]
  by_cases m : x ∈ s
  · have e : insert x u \ s = u \ s := by ext; simp; grind
    cases b <;> simp [m,e]
  have e : insert x u \ s = insert x (u \ s) := by ext; simp; grind
  rw [e,card_insert_of_notMem (by simp [h]),pow_succ]
  simp [m,mul_two]
  split <;> simp

variable [Fintype I]
def mass (s : I → Finset X) (k : ℕ) (u : Finset X) (f : X → Bool) :=
  ∑ i, if k ≤ #(s i) then ∑ b, weightOn (s i) u b f else 0

theorem mass_split (s : I → Finset X) (k : ℕ) (u : Finset X) (f : X → Bool) (x : X)
    (h : x ∉ u) :
    mass s k u (Function.update f x false) + mass s k u (Function.update f x true) =
    mass s k (insert x u) f := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun b _ => weight_split _ _ _ _ _ h
  simp

def label (s : I → Finset X) (k : ℕ) : List X → (X → Bool) → X → Bool
  | [], f => f
  | x::xs, f =>
    let g := Function.update f x
    let μ := mass s k xs.toFinset
    label s k xs (if μ (g true) < μ (g false) then g true else g false)

theorem label_correct (s : I → Finset X) (k : ℕ) (xs : List X) (distinct : xs.Nodup)
    (f : X → Bool) (cheap : mass s k xs.toFinset f < 2^xs.length) :
    mass s k ∅ (label s k xs f) = 0 := by
  induction xs generalizing f with
  | nil => simpa [label] using cheap
  | cons x xs ih =>
    obtain ⟨h,nd⟩ := List.nodup_cons.mp distinct
    rw [List.toFinset_cons,List.length_cons,pow_succ,← mass_split _ _ _ _ _ (by simpa)] at cheap
    rw [label]
    apply ih nd
    split <;> omega

variable [Fintype X]
variable (r : X → X → Prop) [DecidableRel r] [IsTrans X r] [Std.Antisymm r] [Std.Total r]
def splitAll (s : I → Finset X) (k : ℕ) := label s k (univ.sort r) (fun _ => false)

theorem avoids (s : I → Finset X) (k : ℕ) (few : Fintype.card I * 2 < 2^k)
    (i : I) (b : Bool) (large : k ≤ #(s i)) : ¬ ∀ x ∈ s i, splitAll r s k x = b := by
  let f : X → Bool := fun _ => false
  have start : mass s k univ f * 2^k ≤ Fintype.card I * 2 * 2^Fintype.card X := by
    rw [mul_assoc, show Fintype.card I * (2 * 2^Fintype.card X) = ∑ _ : I, 2 * 2^Fintype.card X by simp]
    unfold mass
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    split
    · rename_i h
      have sub := card_sdiff_add_card_eq_card (subset_univ (s j))
      rw [sum_mul,show 2 * 2^Fintype.card X = ∑ _ : Bool, 2^Fintype.card X by simp]
      apply sum_le_sum
      intro a _
      have fit : #(univ \ s j)+k ≤ Fintype.card X := by rw [card_univ] at sub; omega
      simp only [weightOn,mem_univ,not_true_eq_false,false_implies,implies_true,ite_true,← pow_add]
      exact Nat.pow_le_pow_right (by decide) fit
    simp
  have price : mass s k univ f < 2^Fintype.card X :=
    Nat.lt_of_mul_lt_mul_right (start.trans_lt (by
      rw [mul_comm (2^Fintype.card X)]
      exact Nat.mul_lt_mul_of_pos_right few (by positivity)))
  have zero := label_correct s k (univ.sort r) (sort_nodup _ _) f (by simpa)
  intro bad
  have pos : 0 < mass s k ∅ (splitAll r s k) := by
    unfold mass
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    refine ⟨i,mem_univ _,?_⟩
    rw [ite_eq_left large]
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨b,mem_univ _,by simp [weightOn]; rw [ite_eq_left bad]; decide⟩
  exact pos.ne' zero

end RhoFloor.Track116
