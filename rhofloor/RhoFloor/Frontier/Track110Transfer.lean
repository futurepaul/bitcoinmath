module
public import RhoFloor.Frontier.Track110Base

@[expose] public section
namespace RhoFloor.Track110
open Finset Module Track105
open scoped Classical
noncomputable section

open Filter

abbrev Language := ∀ N : ℕ, Cube N → Bit

def MCAt (C : ℕ → Type) (size : ∀ n, C n → ℕ) (eval : ∀ n, C n → Cube n → Bit)
    (c : ℝ) (W : Language) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ d : C n, size n d ≤ ⌊c*n⌋₊ ∧ eval n d = W n

def accepts (C : ℕ → Type) (size : ∀ n, C n → ℕ) (eval : ∀ n, C n → Cube n → Bit)
    (N : ℕ → ℕ) (score : ∀ m, (Cube (N m) → Bit) → ℝ) (q : ℚ) (m : ℕ) : Prop :=
  ∃ d : C (N m), size (N m) d ≤ ⌊(q:ℝ)*N m⌋₊ ∧ score m (eval (N m) d) < 1/4

theorem verifier_clock (c : ℝ) (hc : 0 ≤ c) (small : c < 2106926607/2106480000) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n s : ℕ, s ≤ ⌊c*n⌋₊ →
      max (2321*(s:ℝ)/2837) (2106480000*(s:ℝ)/2106926607) ≤ (1-ε)*n := by
  refine ⟨1-2106480000*c/2106926607,by linarith,fun n s h => ?_⟩
  have b := (show (s:ℝ) ≤ ⌊c*n⌋₊ by exact_mod_cast h).trans (Nat.floor_le (by positivity))
  have := Nat.cast_nonneg (α := ℝ) s
  rw [max_le_iff]
  constructor <;> linarith

theorem unary_gap (m : ℕ) (N overhead cost ε : ℝ) (_hm : 0 < m) (cap : cost ≤ (1-ε)*N)
    (padding : (N-m)+overhead ≤ ε*N/2) (reserve : 2*(Nat.clog 2 m : ℝ) ≤ ε*N) :
    cost+overhead ≤ (m : ℝ)-Nat.clog 2 m := by linarith

/-- The simulation interface is for the one fixed verifier, with the very same
description in every summand. The hierarchy rules out eventual agreement. -/
theorem hierarchy_transfer (C : ℕ → Type) (size : ∀ n, C n → ℕ)
    (eval : ∀ n, C n → Cube n → Bit) (ENP : Set Language) (W : Language)
    (canonical : W ∈ ENP) (N : ℕ → ℕ) (pad : Tendsto N atTop atTop)
    (yes : ℕ → Prop) (score : ∀ m, (Cube (N m) → Bit) → ℝ)
    (benSassonViola_1_1 : ∀ᶠ m in atTop, (yes m → score m (W (N m)) = 0) ∧
      (¬yes m → ∀ word, 1/2 ≤ score m word))
    (fast : Set (ℕ → Prop))
    (williams_2_2 : ∀ q : ℚ, 0 ≤ q → (∃ ε : ℝ, 0 < ε ∧ ∀ n s : ℕ, s ≤ ⌊(q:ℝ)*n⌋₊ →
      max (2321*(s:ℝ)/2837) (2106480000*(s:ℝ)/2106926607) ≤ (1-ε)*n) →
      accepts C size eval N score q ∈ fast)
    (williams_2_1 : ∀ L ∈ fast, ¬ ∀ᶠ m in atTop, yes m ↔ L m) :
    ∀ c : ℝ, 0 ≤ c → c < 2106926607/2106480000 →
      ¬ ENP ⊆ {V | MCAt C size eval c V} := by
  intro c pos small whole
  obtain ⟨q,hq,lt⟩ := exists_rat_btwn small
  have nonneg : 0 ≤ (q:ℝ) := pos.trans hq.le
  have sim := williams_2_2 q (by exact_mod_cast nonneg) (verifier_clock q nonneg lt)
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

end
end RhoFloor.Track110
