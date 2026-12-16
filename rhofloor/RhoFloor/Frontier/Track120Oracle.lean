module
public import RhoFloor.Frontier.Track117Separation

@[expose] public section
noncomputable section
namespace RhoFloor.Track120
open Track113 Finset
open scoped Classical

def block (d n : ℕ) := d+2+(d+1)*n
def rowSize (D l : ℕ) := 1+l+l^D

theorem increasing (D : ℕ) : StrictMono (rowSize D) := by
  intro x y h
  unfold rowSize
  have := Nat.pow_le_pow_left h.le D
  omega

theorem shrink_query (D l q : ℕ) (hd : 2 ≤ D) (le : q ≤ l) :
    q < rowSize D l ∧ 2*q < rowSize D l := by
  have p : l ≤ l^D := by
    by_cases z : l = 0
    · omega
    exact (pow_one l).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  unfold rowSize; omega

-- The call passes a closure evaluating only the rows permitted by the
-- description length. This includes negative as well as positive queries.
def answers (D : ℕ) (raw : Row → ℕ) (sat : Rule) (r : Row) (a : ℕ) : Bool :=
  decide (a = raw r ∧ sat r (fun s b =>
    if _h : rowSize D s.1 ≤ r.1 then answers D raw sat s b else false))
termination_by r.1
decreasing_by unfold rowSize at *; omega

def restrictRows (D l : ℕ) (t : Table) : Table :=
  fun s b => if rowSize D s.1 ≤ l then t s b else false

def active (D : ℕ) (raw : Row → ℕ) (sat : Rule) (r : Row) :=
  sat r (restrictRows D r.1 (answers D raw sat))

theorem answer_iff (D : ℕ) (raw : Row → ℕ) (sat : Rule) (r : Row) (a : ℕ) :
    answers D raw sat r a ↔ a = raw r ∧ active D raw sat r := by
  rw [answers]
  simp only [decide_eq_true_eq,active,dite_eq_ite]
  rfl

theorem unique_witness (D : ℕ) (raw : Row → ℕ) (sat : Rule) (r : Row)
    (bound : raw r < 2^(r.1^D)) :
    (∃! i : Fin (2^(r.1^D)), answers D raw sat r i) ↔ active D raw sat r := by
  constructor
  · rintro ⟨i,h,_⟩; exact ((answer_iff ..).mp h).2
  intro h
  exact ⟨⟨raw r,bound⟩,(answer_iff ..).mpr ⟨rfl,h⟩,
    fun i hi => Fin.ext ((answer_iff ..).mp hi).1⟩

theorem raw_fiber (D : ℕ) (raw other : Row → ℕ) (sat : Rule) :
    answers D raw sat = answers D other sat ↔ ∀ r, active D raw sat r → raw r = other r := by
  constructor
  · intro eq r h
    have a := (answer_iff D raw sat r (raw r)).mpr ⟨rfl,h⟩
    rw [eq,answer_iff] at a
    exact a.1
  intro agree
  suffices ∀ n, ∀ r : Row, r.1 = n → answers D raw sat r = answers D other sat r from
    funext fun r => this r.1 r rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr
    have same : active D raw sat r ↔ active D other sat r := by
      have t : restrictRows D r.1 (answers D raw sat) = restrictRows D r.1 (answers D other sat) := by
        funext s b
        unfold restrictRows
        split
        next h => unfold rowSize at h; rw [ih s.1 (by omega) s rfl]
        rfl
      unfold active; rw [t]
    funext j
    apply Bool.eq_iff_iff.mpr
    rw [answer_iff,answer_iff,← same]
    by_cases yes : active D raw sat r
    · rw [agree r yes]
    simp [yes]

theorem signed_literal (D : ℕ) (raw : Row → ℕ) (sat : Rule) (r : Row) (a : ℕ)
    (guess : Bool) :
    answers D raw sat r a = guess ↔
      if a = raw r then (if guess then active D raw sat r else ¬active D raw sat r)
      else guess = false := by
  cases guess <;> by_cases e : a = raw r <;> simp [e,← Bool.not_eq_true,answer_iff]

def Reach (D L : ℕ) : ℕ → ℕ → Prop
  | 0, q => L ≤ q
  | j+1, q => ∃ l, rowSize D l ≤ q ∧ ∃ inner ≤ l, Reach D L j inner

theorem floor_length (D L j q : ℕ) (h : Reach D L j q) : L^(D^j) ≤ q := by
  induction j generalizing q with
  | zero => simpa [Reach] using h
  | succ j ih =>
    obtain ⟨l,cap,x,le,r⟩ := h
    rw [pow_succ,pow_mul]
    have t := Nat.pow_le_pow_left ((ih x r).trans le) D
    unfold rowSize at cap; omega

theorem length_cap (D d n h j q : ℕ) (hd : 2 ≤ D)
    (path : Reach D (block d n) j q) (cap : q ≤ n^(D^(h+1))) : j ≤ h := by
  by_contra! gt
  have big : n < block d n := by unfold block; nlinarith
  have a := Nat.pow_lt_pow_left big (show D^(h+1) ≠ 0 by positivity)
  have b := Nat.pow_le_pow_right (show 0 < block d n by omega)
    (Nat.pow_le_pow_right (show 0 < D by omega) gt)
  exact (a.trans_le (b.trans (floor_length _ _ _ _ path))).not_ge cap

theorem expansion (s h : ℕ) (cost : ℕ → ℕ) (first : cost 0 ≤ s)
    (shrink : ∀ i, 2*cost (i+1) ≤ cost i) : ∑ i ∈ range h, cost i ≤ 2*s := by
  suffices (∑ i ∈ range h, cost i) + 2*cost h ≤ 2*s by omega
  induction h with
  | zero => simp; omega
  | succ h ih => rw [sum_range_succ]; have := shrink h; omega

theorem restart {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (pos : ∀ o, 0 ≤ w o)
    (success collision : Ω → Prop) (lists : Finset ℕ) (win : ℕ → Ω → Prop)
    (cover : ∀ o, success o → ¬collision o → ∃ i ∈ lists, win i o) :
    (∑ o, if success o then w o else 0) ≤
      (∑ o, if collision o then w o else 0) + ∑ i ∈ lists, ∑ o, if win i o then w o else 0 := by
  rw [sum_comm (s := lists),← sum_add_distrib]
  apply sum_le_sum
  intro o _
  have nn (i) (_ : i ∈ lists) : 0 ≤ if win i o then w o else 0 := by split <;> simp [pos]
  by_cases h : success o
  · rw [ite_eq_left h]
    by_cases c : collision o
    · rw [ite_eq_left c]; exact le_add_of_nonneg_right (sum_nonneg nn)
    obtain ⟨i,hi,e⟩ := cover o h c
    rw [ite_eq_right c,zero_add]
    simpa [e] using single_le_sum nn hi
  rw [ite_eq_right h]
  exact add_nonneg (by split <;> simp [pos]) (sum_nonneg nn)

theorem shared_list_failure (n : ℕ) (rows : Fin (2^n) → Row) (distinct : Function.Injective rows)
    (list : Finset Row) (preserve : ∀ i, rows i ∈ list) : 2^n ≤ list.card := by
  have h := card_le_card (show univ.image rows ⊆ list by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact preserve i)
  simpa [card_image_of_injective _ distinct] using h

end RhoFloor.Track120
