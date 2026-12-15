module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Ring

/-! Batcher odd-even networks. A threshold cut is tracked exactly, including ties. -/
@[expose] public section
namespace RhoFloor.Track72

abbrev Rows (X A : Type) := ℕ → X → A
variable {X A : Type} (key : A → ℕ)

def low (u v : X → A) (x : X) := if key (v x) < key (u x) then v x else u x
def high (u v : X → A) (x : X) := if key (v x) < key (u x) then u x else v x

def finish (b : ℕ) (u v : Rows X A) : Rows X A := fun i =>
  if i = 0 then u 0
  else if i + 1 = 2*b then v (b-1)
  else if i % 2 = 1 then low key (v (i/2)) (u (i/2+1))
  else high key (v (i/2-1)) (u (i/2))

def merge : ℕ → Rows X A → Rows X A → Rows X A
  | 0, u, v => fun i => if i = 0 then low key (u 0) (v 0) else high key (u 0) (v 0)
  | r+1, u, v => finish key (2^(r+1))
      (merge r (fun i => u (2*i)) (fun i => v (2*i)))
      (merge r (fun i => u (2*i+1)) (fun i => v (2*i+1)))

def sortRows : ℕ → Rows X A → Rows X A
  | 0, u => u
  | r+1, u => merge key r (sortRows r u) (sortRows r (fun i => u (2^r+i)))

def Cut (u : Rows X A) (x : X) (t b a : ℕ) :=
  ∀ i < b, key (u i x) < t ↔ i < a

variable {key} {u v : Rows X A} {x : X} {t a b c d r : ℕ}

theorem low_lt (u v : X → A) :
    key (low key u v x) < t ↔ key (u x) < t ∨ key (v x) < t := by
  unfold low
  split <;> omega

theorem high_lt (u v : X → A) :
    key (high key u v x) < t ↔ key (u x) < t ∧ key (v x) < t := by
  unfold high
  split <;> omega

theorem finish_cut (hu : Cut key u x t b c) (hv : Cut key v x t b d)
    (hc : c ≤ b) (h₁ : d ≤ c) (h₂ : c ≤ d+2) :
    Cut key (finish key b u v) x t (2*b) (c+d) := by
  intro i hi
  unfold finish
  split
  · rw [hu _ (by omega)]
    omega
  split
  · rw [hv _ (by omega)]
    omega
  split
  · rw [low_lt, hv _ (by omega), hu _ (by omega)]
    omega
  · rw [high_lt, hv _ (by omega), hu _ (by omega)]
    omega

theorem merge_cut (ha : a ≤ 2^r) (hb : b ≤ 2^r)
    (hu : Cut key u x t (2^r) a) (hv : Cut key v x t (2^r) b) :
    Cut key (merge key r u v) x t (2*2^r) (a+b) := by
  induction r generalizing a b u v with
  | zero =>
    simp only [pow_zero] at ha hb hu hv ⊢
    intro i hi
    simp only [merge]
    split
    · rw [low_lt, hu 0 (by decide), hv 0 (by decide)]
      omega
    · rw [high_lt, hu 0 (by decide), hv 0 (by decide)]
      omega
  | succ r ih =>
    rw [pow_succ'] at ha hb hu hv
    rw [merge, show a + b = ((a+1)/2 + (b+1)/2) + (a/2+b/2) by omega]
    apply finish_cut
    · rw [pow_succ']
      apply ih (by omega) (by omega)
      · intro i hi
        rw [hu _ (by omega)]
        omega
      · intro i hi
        rw [hv _ (by omega)]
        omega
    · rw [pow_succ']
      apply ih (by omega) (by omega)
      · intro i hi
        rw [hu _ (by omega)]
        omega
      · intro i hi
        rw [hv _ (by omega)]
        omega
    · rw [pow_succ']
      omega
    · omega
    · omega

theorem sort_cut (key : A → ℕ) (r : ℕ) (u : Rows X A) (x : X) (t : ℕ) :
    ∃ a ≤ 2^r, Cut key (sortRows key r u) x t (2^r) a := by
  induction r generalizing u with
  | zero =>
    refine ⟨if key (u 0 x) < t then 1 else 0, by split <;> decide, ?_⟩
    intro i hi
    have : i = 0 := by simpa using hi
    subst i
    simp [sortRows]
    split <;> omega
  | succ r ih =>
    obtain ⟨a, ha, hu⟩ := ih u
    obtain ⟨b, hb, hv⟩ := ih (fun i => u (2^r+i))
    rw [sortRows, pow_succ' 2 r]
    exact ⟨_, by exact Nat.add_le_add ha hb |>.trans (by omega), merge_cut ha hb hu hv⟩

def comparators : ℕ → ℕ
  | 0 => 0
  | r+1 => 2 * comparators r + (r*2^r+1)

theorem sort_count (r : ℕ) :
    4 * (comparators r + 1) + 2^r*r = 2^r*(r^2+4) := by
  induction r with
  | zero => simp [comparators]
  | succ r ih =>
    rw [comparators, pow_succ]
    calc
      _ = 2 * (4 * (comparators r + 1) + 2^r*r) + 2*2^r*(2*r+1) := by ring
      _ = _ := by rw [ih]; ring

end RhoFloor.Track72
