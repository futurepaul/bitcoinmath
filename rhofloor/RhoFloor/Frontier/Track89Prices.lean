module

public import RhoFloor.Frontier.Track73Schedule
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor

@[expose] public section
namespace RhoFloor.Track89

def pinPrice : ℚ := 328 / 1000

def tailPrice (q : ℚ) : ℚ := if q ≤ 23/100 then 11/10 else 2*pinPrice

def optimum (b q : ℚ) : ℚ :=
  max (4*(pinPrice+b)^2/b - 1/q) (4*(pinPrice+b)^2*q/(b*q+pinPrice))

def grid (x : ℚ) : ℚ := (⌈10000*x⌉ : ℤ) / 10000

theorem grid_bounds (x : ℚ) : x ≤ grid x ∧ grid x < x + 1/10000 := by
  unfold grid
  constructor
  · linarith only [Int.le_ceil (10000*x)]
  · linarith only [Int.ceil_lt_add_one (10000*x)]

theorem branch_bounds (q : ℚ) :
    let b := tailPrice q
    let A := 3*(pinPrice+b)-1-2189/1000
    let c := 4*(pinPrice+b)^2
    0 < b ∧ 0 < 943/100*q^2+(A-c/b)*q+1 ∧
    0 < 943/100*b*q^2+(A*b+943/100*pinPrice-c)*q+A*pinPrice := by
  simp only [tailPrice, pinPrice]
  split
  · rename_i h
    refine ⟨by norm_num, ?_, ?_⟩
    · nlinarith only [h, sq_nonneg (q-23/100)]
    · nlinarith only [sq_nonneg (q - 187/1000)]
  · rename_i h
    refine ⟨by norm_num, ?_, ?_⟩
    · nlinarith only [sq_nonneg (q-325/1000)]
    · nlinarith only [h, sq_nonneg (q-23/100)]

theorem directional_prices {q : ℚ} (hq : 0 < q) :
    let b := tailPrice q
    let a := grid (optimum b q)
    let δ := 4*(pinPrice+b)^2-a*b
    0 < b ∧ 0 < a ∧ δ*q ≤ b ∧ δ*q ≤ a*pinPrice ∧
      a ≤ 3*(pinPrice+b)-1-2189/1000+943/100*q+1/10000 ∧
      a ≤ 4*(pinPrice+b)^2/b+1/10000 := by
  intro b a δ
  have hp : 0 < pinPrice := by norm_num [pinPrice]
  obtain ⟨hb,h₁,h₂⟩ := branch_bounds q
  change 0 < b at hb
  have hd : 0 < b*q + pinPrice := by positivity
  have hlo : optimum b q ≤ a := (grid_bounds _).1
  have hhi : a < optimum b q + 1/10000 := (grid_bounds _).2
  have ha := max_le_iff.mp hlo
  have h₃ := (div_le_iff₀ hd).mp ha.2
  have h₄ := (div_le_iff₀ hb).mp (sub_le_iff_le_add.mp ha.1)
  have ht := mul_le_mul_of_nonneg_right h₄ hq.le
  rw [add_mul, add_mul, mul_right_comm (1/q), one_div, inv_mul_cancel₀ hq.ne'] at ht
  refine ⟨hb, lt_of_lt_of_le (by positivity) ha.2, ?_, ?_, ?_, ?_⟩
  · unfold δ
    linarith only [ht]
  · unfold δ
    linarith only [h₃]
  · apply hhi.le.trans
    apply add_le_add_left
    apply max_le
    · rw [sub_le_comm, le_div_iff₀ hq]
      unfold b
      linarith only [h₁]
    · rw [div_le_iff₀ hd]
      unfold b
      linarith only [h₂]
  · apply hhi.le.trans
    apply add_le_add_left
    refine max_le (sub_le_self _ (by positivity)) ?_
    rw [div_le_div_iff₀ hd hb]
    linarith only [mul_pos (show 0 < 4*(pinPrice+b)^2 by positivity) hp]

theorem equal_loss {q t : ℚ} (hq : 0 < q) (ht : t = 1 ∨ t = 3) :
    let b := tailPrice q
    let a := grid (optimum b q)
    1+a+(pinPrice+b)*t^2-4*(pinPrice+b)*t = 1+a-3*(pinPrice+b) ∧
    1+a-3*(pinPrice+b) ≤ 943/100*q-2189/1000+1/10000 := by
  refine ⟨?_, ?_⟩
  · rcases ht with rfl | rfl <;> ring
  · linarith only [(directional_prices hq).2.2.2.2.1]

theorem price_budget {d N : ℕ} (hd : 0 < d) (hn : 4309*d ≤ 1000*N) :
    (1/10000+943/100 : ℚ)*d - (2189/1000-1/10000)*N < 0 := by
  have h : (4309 : ℚ)*d ≤ 1000*N := by exact_mod_cast hn
  linarith only [h, show (0 : ℚ) < d by exact_mod_cast hd]
