module

public import RhoFloor.Frontier.Track89Extraction

@[expose] public section
namespace RhoFloor.Track89
open Finset
noncomputable section

variable {m n r : ℕ} {C : Finset (Fin r)} {J : Finset (Label m n)}
    {p : Chain m n r} {s : ℤ} {i : Label m n}

def raiseMark (i : Label m n) (p : Chain m n r) : Chain m n r :=
  fun e => p (e-mark i)

theorem shift_raise (i : Label m n) (p : Chain m n r) : shift i (raiseMark i p) = p := by
  funext e
  have h : e+mark i-mark i = e := by funext j; simp
  simp only [shift,raiseMark,h]

def noMark (i : Label m n) (p : Chain m n r) : Chain m n r :=
  fun e S => if e i = 0 then p e S else 0

theorem diff_noMark (hi : i ∉ J) (p : Chain m n r) :
    diff (insert i J) (noMark i p) = noMark i (diff J p) := by
  funext e S
  rw [d_apply,sum_insert hi]
  have h0 : (∑ k : Fin r, if atomPair i k ⊆ S then
      noMark i p (e+mark i) (S \ atomPair i k) else 0) = 0 := by
    simp [noMark,mark]
  rw [h0,zero_add]
  unfold noMark
  split
  · rename_i h
    rw [d_apply]
    apply sum_congr rfl
    intro j hj
    have hn : i ≠ j := fun e => hi (e.symm ▸ hj)
    simp [h,mark,Pi.single_eq_of_ne hn]
  rename_i h
  apply sum_eq_zero
  intro j hj
  have hn : i ≠ j := fun e => hi (e.symm ▸ hj)
  simp [h,mark,Pi.single_eq_of_ne hn]

private theorem drop_cycle (hi : i ∉ J) (hp : localZero C (diff (insert i J) p))
    (hz : localZero C (shift i p)) : localZero C (diff J p) := by
  intro e S hs
  have he := hp e S hs
  rw [d_apply,sum_insert hi] at he
  have hh : (∑ k : Fin r, if atomPair i k ⊆ S then
      p (e+mark i) (S \ atomPair i k) else 0) = 0 := by
    apply sum_eq_zero
    intro k _
    split
    · exact hz e _ (fun x hx => hs x (sdiff_subset hx))
    rfl
  rw [hh,zero_add] at he
  rw [d_apply]
  exact he

private theorem keep_clear (hi : i ∉ J) (hz : localZero C (shift i p)) {v : Chain m n r}
    (h : ∀ j ∈ J, localZero C (shift j (p+diff J v))) :
    ∀ j ∈ insert i J, localZero C (shift j (p+diff (insert i J) (noMark i v))) := by
  intro j hj e S hs
  rw [diff_noMark hi]
  unfold shift
  rw [Pi.add_apply,Pi.add_apply]
  unfold noMark
  split
  · rename_i he
    have hn : j ≠ i := by rintro rfl; simp [mark] at he
    exact h j ((mem_insert.mp hj).resolve_left hn) e S hs
  rename_i he
  rw [add_zero]
  have eq : e+mark j = (e+mark j-mark i)+mark i := by
    funext k
    by_cases hk : k = i
    · subst k
      change _ = ((e+mark j) i - mark i i) + mark i i
      rw [show mark i i = 1 by simp [mark]]
      omega
    simp [mark,Pi.single_eq_of_ne hk]
  rw [eq]
  exact hz _ _ hs

/-- All positive divided-power degrees simultaneously, with arbitrary label subset. -/
theorem square_zero_exact (m n : ℕ) (C : Finset (Fin r)) : cycleExact m n C := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    intro J s p hs hp hc
    induction J using Finset.induction_on generalizing p with
    | empty => exact ⟨0,fun _ _ _ => rfl,by simp⟩
    | @insert i J hi step =>
      have hh (k) (hk : k ∈ C) :=
        extract_cycle hc i (mem_insert_self ..) k hk
      have hl : low s (shift i p) := fun e S h => hp _ _ h
      obtain ⟨v,hv,he⟩ := glue_faces ih hs hl (J := insert i J)
        (fun k hk => ⟨_,extract_low i k hp,hh k hk⟩)
      let w := raiseMark i v
      have hw : low (s-2) w := fun e S h => hv _ _ h
      let z := p + diff (insert i J) w
      have hz : localZero C (shift i z) := by
        unfold z w
        rw [shift_add,← d_shift,shift_raise]
        exact he
      have hc' : localZero C (diff (insert i J) z) := by
        unfold z
        rw [d_add,d_square,add_zero]
        exact hc
      have hzl : low s z := low_add hp (by simpa using d_low (insert i J) hw)
      obtain ⟨u,hu,huz⟩ := step z hzl (drop_cycle hi hc' hz)
      have hlow : low (s-2) (noMark i u) := fun e S h => by simp [noMark,hu e S h]
      refine ⟨w+noMark i u,low_add hw hlow,?_⟩
      rw [d_add,← add_assoc]
      exact keep_clear hi hz huz
