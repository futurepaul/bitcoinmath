module
public import RhoFloor.Frontier.Track119Density

@[expose] public section
namespace RhoFloor.Track119
open Finset Module Track105 Track114 Track115
open scoped Classical
noncomputable section

/-- Index both slots in row j after all rows strictly preceding it. -/
def slot (j i : ℕ) (side : Bool) := (j-1)*(j-2)+2*i+side.toNat

theorem row_end (j : ℕ) : slots (j+1) = slots j+2*(j-1) := by
  unfold slots
  cases j with
  | zero => decide
  | succ j =>
    simp only [Nat.add_sub_cancel]
    cases j <;> simp; ring

theorem slot_range (t j i : ℕ) (side : Bool) (e : i+1 < j) (h : j < t) :
    slots j ≤ slot j i side ∧ slot j i side < slots (j+1) ∧ slots (j+1) ≤ slots t := by
  rw [row_end]
  have k : slots (j+1) ≤ slots t :=
    Nat.mul_le_mul (Nat.sub_le_sub_right h 1) (Nat.sub_le_sub_right h 2)
  rw [row_end] at k
  unfold slot slots at *
  cases side <;> simp <;> omega

theorem slot_full (t : ℕ) (p : Fin (slots t)) :
    ∃ j < t, ∃ i, i+1 < j ∧ ∃ side, slot j i side = p.val := by
  induction t with
  | zero => exact False.elim (by have := p.isLt; unfold slots at this; omega)
  | succ t ih =>
    by_cases fit : p.val < slots t
    · obtain ⟨j,h,g⟩ := ih ⟨p,fit⟩
      exact ⟨j,by omega,g⟩
    have h := p.isLt.trans_eq (row_end t)
    refine ⟨t,by omega,(p.val-slots t)/2,by omega,?_⟩
    unfold slots at *
    rcases Nat.mod_two_eq_zero_or_one (p.val-(t-1)*(t-2)) with a|a
    · exact ⟨false,by simp [slot]; omega⟩
    exact ⟨true,by simp [slot]; omega⟩

abbrev Raw (N t : ℕ) := Fin t → Bool → Cube N × Bit

def operand {N t : ℕ} (p : Tape (Raw N t) t) (x : Cube N) (j : Fin t)
    (prev : (i : Fin t) → i < j → Bit) (side : Bool) :=
  let a := p.2 j side
  dot a.1 x + a.2 + ∑ i : Fin t, if h : i < j then
    if i.val+1 = j.val ∨ ∃ k ∈ p.1, k.val = slot j i side then prev i h else 0 else 0

def triangularGate {N t : ℕ} (p : Tape (Raw N t) t) (x : Cube N) (j : Fin t) : Bit :=
  wellFounded_lt.fix (C := fun _ : Fin t => Bit)
    (fun i prev => operand p x i prev false * operand p x i prev true) j

theorem plain_recurrence {N t : ℕ} (p : Tape (Raw N t) t) (x : Cube N) (j : Fin t) :
    triangularGate p x j =
      operand p x j (fun i _ => triangularGate p x i) false *
      operand p x j (fun i _ => triangularGate p x i) true := by
  unfold triangularGate
  rw [WellFounded.fix_eq]

def collapse {N t d : ℕ} (D : ℕ) (chart : Cube d → Cube N) :=
  univ.filter fun p : Tape (Raw N t) t =>
    ∀ j, Degree D (fun x => triangularGate p (chart x) j)

theorem plain_obstruction {F : Type} [Fintype F] (N d D t : ℕ)
    (big : 2*D+5 < d) (size : t = steps N d d (D+D+4) (D*d))
    (chart : F → Cube d → Cube N) (charts : Fintype.card F ≤ 2^((d+1)*N))
    (count : F → Finset (Fin t) → ℕ → ℕ)
    (start : ∀ a p, count a p 0 ≤ Fintype.card (Tape (Raw N t) t))
    (step : ∀ a p i, i < t-D*d → count a p (i+1)*2^(d-(D+D+4)) ≤ count a p i)
    (cover : ∀ a, (collapse (t := t) D (chart a)).card ≤ ∑ p, count a p (t-D*d)) :
    ∃ p : Tape (Raw N t) t, (t-1)*(t-2) ≤ 2*p.1.card ∧
      ∀ a, ∃ j, ¬ Degree D (fun x => triangularGate p (chart a x) j) := by
  have h₀ : height 0 d = d := by simp [height]
  have m₀ : margin 0 D = D+D+4 := by simp [margin]
  obtain ⟨p,h,ob⟩ := dense_construction (B := Raw N t) N d 0 D (by rw [h₀,m₀]; omega)
    charts t (by rwa [h₀,m₀]) (fun a => collapse D (chart a)) count start
    (by rwa [h₀,m₀]) (by rwa [h₀])
  exact ⟨p,h,fun a => by simpa [collapse] using ob a⟩

theorem leading_one (N d D L : ℕ)
    (large : 2*D+5+4*L*(2*D+6) < d) (small : 4*L*(D*d+1) ≤ N) :
    let t := steps N d (height 0 d) (margin 0 D) (D*height 0 d)
    N ≤ t ∧ L*t ≤ L*N+N := by
  intro t
  obtain ⟨h,e⟩ := plain_size N d D (by omega)
  refine ⟨h,?_⟩
  let r := d-(2*D+5)
  have pos : 1 ≤ r := by unfold r; omega
  have dr : d+1 = r+(2*D+6) := by unfold r; omega
  have k : 4*L*(2*D+6) ≤ r := by unfold r; omega
  have q : r*t ≤ (d+1)*N+D*d+r*(D*d+1) := by
    have a : t ≤ t-D*d-1+(D*d+1) := by omega
    apply (Nat.mul_le_mul_left r a).trans
    rw [mul_add]
    exact Nat.add_le_add_right e _
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [dr] at q
  have extra : 4*L*(D*d) ≤ r*N := by
    exact (show 4*L*(D*d) ≤ N by nlinarith).trans (Nat.le_mul_of_pos_left _ pos)
  nlinarith [Nat.mul_le_mul_left L q,Nat.mul_le_mul_left r small,Nat.mul_le_mul_right N k]

end
end RhoFloor.Track119
