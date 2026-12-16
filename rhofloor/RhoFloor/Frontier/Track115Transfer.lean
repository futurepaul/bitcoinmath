module
public import RhoFloor.Frontier.Track114

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

open Filter

theorem pair_clock (c : ℝ) (hc : 0 ≤ c) (small : c < 20000000000/19993991891) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n s : ℕ, s ≤ ⌊c*n⌋₊ →
      max (23210*(s:ℝ)/28371) (19993991891*(s:ℝ)/20000000000) ≤ (1-ε)*n := by
  refine ⟨1-19993991891*c/20000000000,by linarith,fun n s h => ?_⟩
  have b := (show (s:ℝ) ≤ ⌊c*n⌋₊ by exact_mod_cast h).trans (Nat.floor_le (by positivity))
  have := Nat.cast_nonneg (α := ℝ) s
  rw [max_le_iff]
  constructor <;> linarith

/-- The simulation interface is for the one fixed verifier, with the very same
description in every summand. The hierarchy rules out eventual agreement. -/
theorem conditional_williams (C : ℕ → Type) (size : ∀ n, C n → ℕ)
    (eval : ∀ n, C n → Cube n → Bit) (ENP : Set Language) (W : Language)
    (canonical : W ∈ ENP) (N : ℕ → ℕ) (pad : Tendsto N atTop atTop)
    (yes : ℕ → Prop) (score : ∀ m, (Cube (N m) → Bit) → ℝ)
    (benSassonViola_1_1 : ∀ᶠ m in atTop, (yes m → score m (W (N m)) = 0) ∧
      (¬yes m → ∀ word, 1/2 ≤ score m word))
    (fast : Set (ℕ → Prop))
    (williams_2_2 : ∀ q : ℚ, 0 ≤ q → (∃ ε : ℝ, 0 < ε ∧ ∀ n s : ℕ, s ≤ ⌊(q:ℝ)*n⌋₊ →
      max (23210*(s:ℝ)/28371) (19993991891*(s:ℝ)/20000000000) ≤ (1-ε)*n) →
      accepts C size eval N score q ∈ fast)
    (williams_2_1 : ∀ L ∈ fast, ¬ ∀ᶠ m in atTop, yes m ↔ L m) :
    ∀ c : ℝ, 0 ≤ c → c < 20000000000/19993991891 →
      ¬ ENP ⊆ {V | MCAt C size eval c V} := by
  intro c pos small whole
  obtain ⟨q,hq,lt⟩ := exists_rat_btwn small
  have nonneg : 0 ≤ (q:ℝ) := pos.trans hq.le
  have sim := williams_2_2 q (by exact_mod_cast nonneg) (pair_clock q nonneg lt)
  apply williams_2_1 _ sim
  have h : MCAt C size eval c W := whole canonical
  filter_upwards [pad.eventually h,benSassonViola_1_1] with m short gap
  constructor
  · intro y
    obtain ⟨d,cost,rep⟩ := short
    refine ⟨d,cost.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right hq.le (by positivity))),?_⟩
    rw [rep,gap.1 y]
    norm_num
  · rintro ⟨d,_,pass⟩
    by_contra no
    linarith [gap.2 no (eval (N m) d)]

def diagonal : Language := fun _ _ => 1

def exampleScore (m : ℕ) (word : Cube m → Bit) : ℝ :=
  if m % 2 = 0 ∧ word 0 = 1 then 0 else 1

/-- A one-description model with infinitely many positive and negative lengths.
The toy fast class contains the actual simulation for every cutoff. -/
theorem interface_instance (c : ℝ) (hc : 0 ≤ c) (cap : c < 20000000000/19993991891) :
    ¬ ({diagonal} : Set Language) ⊆
      {V | MCAt (fun _ => Unit) (fun _ _ => 0) (fun _ _ _ => 0) c V} := by
  apply conditional_williams _ _ _ _ diagonal (Set.mem_singleton _)
    id tendsto_id (fun m => m%2 = 0) exampleScore _ {fun _ => False} _ _ c hc cap
  · filter_upwards with m
    constructor
    · intro h
      simp [exampleScore,diagonal,h]
    intro h word
    norm_num [exampleScore,h]
  · intro q _ _
    apply Set.mem_singleton_iff.mpr
    funext m
    apply propext
    norm_num [accepts,exampleScore]
  rintro _ rfl' h
  obtain ⟨n,le⟩ := eventually_atTop.mp h
  have e := le (2*n) (by omega)
  rw [Set.mem_singleton_iff.mp rfl'] at e
  exact e.mp (by omega)

theorem finite_gap :
    exampleScore 2 (diagonal 2) = 0 ∧
    exampleScore 2 (fun _ => 0) = 1 ∧ ∀ w, exampleScore 3 w = 1 := by
  simp [exampleScore,diagonal]

end
end RhoFloor.Track115
