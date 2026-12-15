module

public import RhoFloor.Frontier.Track77Fabric

@[expose] public section
noncomputable section
namespace RhoFloor.Track77.Fabric
open Finset

variable {m : ℕ} {G : Type} [AddCommGroup G] (B : Switches m G)

def price (b : Bool) (e : Edge m G) : ℝ :=
  if e.1 = 0 ∧ e.2.1 = b then 1 else 0

def shade (b : Bool) (t : ℕ) (x : G) : ZMod 2 :=
  B.parity x + (if t = 0 then (if b then 0 else 1) else 0)

def potential (b : Bool) (i : G) (t : ℕ) (x : G) : ℝ :=
  if shade B b t x = shade B b 0 i then 0 else 1

theorem separates (b : Bool) (k : Word m) (i : G) :
    potential B b i (m+1) (dest B k i) - potential B b i 0 i =
      if k 0 = b then 1 else 0 := by
  simp only [potential,shade,endpoint_parity]
  cases k 0 <;> cases b <;> simp

theorem price_bounds (b : Bool) (i : G) (e : Edge m G) :
    |grad B (potential B b i) e| ≤ price b e := by
  rcases e with ⟨t,c,x⟩
  have same (h : ¬ (t = 0 ∧ c = b)) :
      shade B b (t.val+1) (x + step B.g t c) = shade B b t.val x := by
    by_cases ht : t = 0
    · subst t
      cases b <;> cases c <;> simp_all [shade, step, B.low]
    have ht' : t.val ≠ 0 := fun hh => ht (Fin.ext hh)
    cases c <;> simp [shade,step,ht',B.high t ht]
  change |potential B b i (t.val+1) (x + step B.g t c) - potential B b i t.val x| ≤
    if t = 0 ∧ c = b then 1 else 0
  split
  · unfold potential
    split_ifs <;> norm_num
  · rename_i h
    simp [potential,same h]

variable [Fintype G]

omit [AddCommGroup G] in
theorem total_price (b : Bool) :
    ∑ e : Edge m G, price b e = (Fintype.card G : ℝ) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  cases b <;> simp [price]

theorem parity_dual {r : Word m → ℝ} (h : Feasible B r) (b : Bool) :
    ∑ k, (if k 0 = b then r k else 0) ≤ 1 := by
  obtain ⟨f,flow,cap⟩ := h
  have hki (k : Word m) (i : G) : (if k 0 = b then r k else 0) ≤
      ∑ e, |f k i e| * price b e := by
    have he := flow k i (potential B b i)
    rw [separates,mul_ite,mul_one,mul_zero] at he
    rw [← he]
    refine sum_le_sum fun e _ => ?_
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (price_bounds B b i e) (abs_nonneg _))
  have hp (e : Edge m G) : (∑ k, ∑ i, |f k i e| * price b e) ≤ price b e := by
    simp only [← sum_mul]
    exact mul_le_of_le_one_left (by unfold price; split <;> norm_num) (cap e)
  have hsum := sum_le_sum (s := univ) fun k _ =>
    sum_le_sum (s := univ) fun i _ => hki k i
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at hsum
  have hh : (Fintype.card G : ℝ) * (∑ k, if k 0 = b then r k else 0) ≤
      (Fintype.card G : ℝ) * 1 := by
    refine hsum.trans ?_
    calc
      _ = ∑ e, ∑ k, ∑ i, |f k i e| * price b e := by
        simp_rw [show ∀ k, (∑ i, ∑ e, |f k i e| * price b e) =
            ∑ e, ∑ i, |f k i e| * price b e from fun _ => sum_comm]
        rw [sum_comm]
      _ ≤ ∑ e : Edge m G, price b e := sum_le_sum fun e _ => hp e
      _ = _ := by rw [total_price,mul_one]
  exact le_of_mul_le_mul_left hh (by positivity)

theorem shift_upper (k : Word m) (R : ℝ) (h : Feasible B (fun l => R * unit k l)) :
    R ≤ 1 := by
  have hp := parity_dual B h (k 0)
  rw [sum_eq_single_of_mem k (mem_univ _) (by
    intro l _ hl
    simp [unit,Ne.symm hl])] at hp
  simpa [unit] using hp

theorem uniform_upper (R : ℝ) (h : Feasible B (uniform m R)) : R ≤ 2 := by
  have hp := parity_dual B h false
  unfold uniform at hp
  have he := half_words (0 : Fin (m+1)) false (R / Fintype.card (Word m))
  rw [mul_div_cancel₀ _ (by positivity)] at he
  linarith

variable [DecidableEq G]

/-- Product commodities are indexed by (control word, input). For every
input the destination map is a bijection onto the entire output bank. -/
def ExactSeparation : Prop :=
  (∀ i, Function.Bijective (fun k => dest B k i)) ∧
  (∀ k, Feasible B (unit k) ∧ ∀ R, Feasible B (fun l => R * unit k l) → R ≤ 1) ∧
  Feasible B (uniform m 2) ∧ ∀ R, Feasible B (uniform m R) → R ≤ 2

theorem exact_separation : ExactSeparation B :=
  ⟨all_pairs B,fun k => ⟨unit_primal B k,shift_upper B k⟩,uniform_primal B,uniform_upper B⟩

end RhoFloor.Track77.Fabric
