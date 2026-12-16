module

public import RhoFloor.Frontier.Track88Transfer

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

open Filter

variable {X : Type} [Fintype X]

def influence (f : X → F → F) := 𝔼 x, 𝔼 t, val (f x t + f x (t+1))

theorem oriented (f : X → F → F) :
    influence f = 𝔼 x, val (f x 0 + f x 1) := by
  have e (x) (t : F) : f x t + f x (t+1) = f x 0 + f x 1 := by
    rcases bit t with rfl|rfl <;> simp [add_comm]
  simp [influence,e]

theorem single_copy (f : X → F) :
    influence (fun y t => t*f y) = 𝔼 y, val (f y) := by simp [oriented]

theorem shift_query {n : ℕ} (C : Cube n → F) (A : X → Cube n) (δ : Cube n) :
    influence (fun y t => C (A y + t • δ)) = 𝔼 y, val (C (A y) + C (A y+δ)) := by
  simp [oriented]

theorem shared_prefix {p s : ℕ} (hp : p ≤ s) (l r a b : F) :
    (l+a)*(r+b) = l*r+(a*r+b*l+a*b) ∧ p+2*(s-p) = 2*s-p :=
  ⟨by ring,by omega⟩

def budget (L K J : ℕ) : ℝ := 3*L+2*J*(3*L+K)

theorem expected_budget {L K J : ℕ} (p mass len : X → ℝ)
    (pos : ∀ i, 0 ≤ p i * mass i) (hlen : ∀ i, len i ≤ J)
    (totalMass : ∑ i, p i * mass i ≤ 3*(L:ℝ)+K) :
    3*(L:ℝ)+(∑ i, 2*len i*(p i*mass i)) ≤ budget L K J := by
  apply add_le_add le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left totalMass (show (0:ℝ) ≤ 2*J by positivity))
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hlen i) (by norm_num)) (pos i)

def tally (a z : X → ℝ) (c : ℝ) := c + ∑ i, a i*z i

theorem error_budget {B : ℝ} (hb : 0 < B) (a z y : X → ℝ) (c : ℝ)
    (mass : ∑ i, |a i| ≤ B) (acc : ∀ i, |y i-z i| ≤ 1/(8*B)) :
    |tally a y c - tally a z c| ≤ 1/8 := by
  unfold tally
  rw [add_sub_add_left_eq_sub,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    ((mul_le_mul_of_nonneg_right mass (show 0 ≤ 1/(8*B) by positivity)).trans_eq ?_))
  · rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (acc i) (abs_nonneg _)
  field_simp

theorem decision_gap {P : Type} {yes : Prop} {B : ℝ} (hb : 0 < B) (a : X → ℝ)
    (c : ℝ) (z y : P → X → ℝ) (mass : ∑ i, |a i| ≤ B)
    (complete : yes → ∃ p, tally a (z p) c = 0)
    (soundness : ¬yes → ∀ p, 1/2 ≤ tally a (z p) c)
    (acc : ∀ p i, |y p i-z p i| ≤ 1/(8*B)) :
    yes ↔ ∃ p, tally a (y p) c < 1/4 := by
  have he (p) := abs_le.mp (error_budget hb a (z p) (y p) c mass (acc p))
  constructor
  · intro h
    obtain ⟨p,hp⟩ := complete h
    exact ⟨p,by linarith [(he p).2]⟩
  rintro ⟨p,hp⟩
  by_contra hn
  linarith [(he p).1,soundness hn p]

/-- The machine interface is separated from the finite numerical argument.
A guess is one whole word. Every call substitutes into that same word. -/
theorem word_transfer (H : ℕ → Prop) (Fast : (ℕ → Prop) → Prop) (hierarchy : ¬Fast H)
    (N L K J Q : ℕ → ℕ) (allowed : (n : ℕ) → (Cube n → F) → Prop)
    (ENP : ((n : ℕ) → Cube n → F) → Prop) (W : (n : ℕ) → Cube n → F) (canon : ENP W)
    (grows : Filter.Tendsto N atTop atTop)
    (A : (m : ℕ) → Fin (Q m) → Cube (N m) → F → Cube (N m))
    (a : (m : ℕ) → Fin (Q m) → ℝ) (c : ℕ → ℝ)
    (z : (m : ℕ) → (Cube (N m) → F) → Fin (Q m) → ℝ)
    (edges : ∀ m C i, z m C i = influence (fun y t => C (A m i y t)))
    (pcp : ∀ᶠ m in atTop, 0 < budget (L m) (K m) (J m) ∧
      (∑ i, |a m i| ≤ budget (L m) (K m) (J m)) ∧
      (H m → tally (a m) (z m (W (N m))) (c m) = 0) ∧
      (¬H m → ∀ C, 1/2 ≤ tally (a m) (z m C) (c m)))
    (estimate : (m : ℕ) → {C // allowed (N m) C} → Fin (Q m) → ℝ)
    (solver : ∀ᶠ m in atTop, ∀ C i, |estimate m C i -
      influence (fun y t => C.val (A m i y t))| ≤ 1/(8*budget (L m) (K m) (J m)))
    (bill : ℕ → ℕ) (clock : ∀ᶠ m in atTop, bill m ≤ 2^(m-Nat.clog 2 m))
    (machine : ∀ U : ℕ → Prop, (∀ᶠ m in atTop, bill m ≤ 2^(m-Nat.clog 2 m)) →
      (∀ᶠ m in atTop, U m ↔ ∃ C, tally (a m) (estimate m C) (c m) < 1/4) → Fast U) :
    ¬∀ f, ENP f → ∀ᶠ n in atTop, allowed n (f n) := by
  intro cover
  apply hierarchy (machine H clock _)
  filter_upwards [pcp,solver,grows.eventually (cover W canon)] with m hp he hw
  exact decision_gap hp.1 (a m) (c m) (fun C => z m C.val) (estimate m) hp.2.1
    (fun h => ⟨⟨_,hw⟩,hp.2.2.1 h⟩) (fun h C => hp.2.2.2 h C.val)
    (fun C i => by rw [edges]; exact he C i)

theorem padding_clock (m N t b : ℕ) (pad : N ≤ m+t) (save : 2*t+Nat.clog 2 m ≤ b)
    (room : b ≤ N) : 2^t*2^(N-b) ≤ (2:ℕ)^(m-Nat.clog 2 m) := by
  rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

end RhoFloor.Track95
