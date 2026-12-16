module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section
open Finset Module
namespace RhoFloor.Track99

theorem inactive_weight :
    (univ.filter (fun x : Bool × Bool × Bool => ¬ x.1 ∨ (¬ x.2.1 ∧ ¬ x.2.2))).card = 5 ∧
    (5:ℝ)/Fintype.card (Bool × Bool × Bool) = 5/8 := by
  exact ⟨by decide, by norm_num⟩

theorem log_margin : 1 < (3:ℝ)/2 * (Real.log (8/5) / Real.log 2) := by
  have h := Real.log_lt_log (show (0:ℝ) < 2^2 by norm_num)
    (show (2:ℝ)^2 < (8/5)^3 by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  rw [← mul_div_assoc, lt_div_iff₀ (Real.log_pos (by norm_num))]
  linarith

theorem decay_margin (m s : ℕ) (bill : 3*m ≤ 2*s) :
    (2:ℝ)^m * (5/8)^s ≤ 1 := by
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 5/8) (by norm_num) bill
  have k := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 4*(5/8)^3) (by norm_num) (n := m)
  rw [mul_pow,← pow_mul] at k
  have e : ((2:ℝ)^m)^2 = 4^m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have le : ((2:ℝ)^m * (5/8)^s)^2 ≤ 1 := by
    rw [mul_pow, e, ← pow_mul, mul_comm s]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans k
  nlinarith

noncomputable def forecast (base D : ℝ) (remaining : ℕ) : ℝ :=
  base + (D-base)*(5/8)^remaining

theorem greedy_invariance (base D next : ℝ) (u : ℕ)
    (update : next ≤ 5/8*D + 3/8*base) :
    forecast base next u ≤ forecast base D (u+1) := by
  unfold forecast
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right update (show 0 ≤ (5/8:ℝ)^u by positivity)]

/-- Each active update is uniform in the hyperplane, including zero.
Here B is the expected number of null pairs under that uniform law. -/
theorem greedy_choice {I : Type} [Fintype I] [Nonempty I] (next : I → ℝ)
    (B D : ℝ) (mixture : ∑ a, next a = Fintype.card I * (5/8*D + 3/8*B)) :
    ∃ a, (∀ b, next a ≤ next b) ∧ ∀ u, forecast B (next a) u ≤ forecast B D (u+1) := by
  obtain ⟨a,_,least⟩ := exists_min_image univ next univ_nonempty
  have h := card_nsmul_le_sum univ next (next a) least
  rw [card_univ,nsmul_eq_mul,mixture] at h
  exact ⟨a,fun b => least b (mem_univ _),fun u => greedy_invariance _ _ _ u
    (le_of_mul_le_mul_left h (by positivity))⟩

/-- A finite deterministic trajectory. Every step minimizes the immediate
potential, which also minimizes every remaining conditional expectation. -/
theorem greedy_trajectory {I X : Type} [Fintype I] [Nonempty I]
    (step : X → I → X) (D : X → ℝ) (B : ℝ)
    (law : ∀ x, ∑ a, D (step x a) = Fintype.card I * (5/8*D x + 3/8*B))
    (s : ℕ) (x : X) :
    ∃ moves : List I, moves.length = s ∧
      D (moves.foldl step x) ≤ forecast B (D x) s := by
  induction s generalizing x with
  | zero => exact ⟨[],rfl,by simp [forecast]⟩
  | succ s ih =>
    obtain ⟨a,_,le⟩ := greedy_choice (fun i => D (step x i)) B (D x) (law x)
    obtain ⟨moves,len,h⟩ := ih (step x a)
    exact ⟨a::moves, by simp [len], h.trans (le s)⟩

theorem small_potential (m s : ℕ) (bill : 3*m ≤ 2*s) :
    let H := (2:ℝ)^m
    forecast ((H-1)^2 * (2/H)) ((H-1)^2) s < 3*H := by
  let H := (2:ℝ)^m
  have hp : 0 < H := by unfold H; positivity
  have h1 : 1 ≤ H := one_le_pow₀ (by norm_num)
  have h : (H-1)^2 < H^2 := by nlinarith
  have e : (H-1)^2 * (2/H) < 2*H := by
    rw [← mul_div_assoc, div_lt_iff₀ hp]
    nlinarith
  have k : H * (5/8)^s ≤ 1 := decay_margin m s bill
  have a : (H-1)^2 - (H-1)^2 * (2/H) ≤ H^2 :=
    (sub_le_self _ (by positivity)).trans h.le
  change forecast ((H-1)^2 * (2/H)) ((H-1)^2) s < 3*H
  unfold forecast
  nlinarith [mul_le_mul_of_nonneg_right a (show (0:ℝ) ≤ (5/8)^s by positivity),
    mul_le_mul_of_nonneg_left k hp.le]

/-- Equation (8) with nullities normalized by the input alphabet.
The zero character contributes the additive one. -/
theorem character_agreement {I : Type} (z : Finset I) (bias null : I → ℝ)
    (H α : ℝ) (hp : 0 < H) (count : (z.card : ℝ) = H-1)
    (expansion : α ≤ 1 + ∑ i ∈ z, bias i)
    (polar : ∀ i ∈ z, (bias i)^2 * H ≤ null i)
    (potential : ∑ i ∈ z, (null i - 1) < 3*H) :
    α < 1 + 2*Real.sqrt H := by
  have cauchy := sum_mul_sq_le_sq_mul_sq z (fun _ => (1:ℝ)) bias
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,count] at cauchy
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,count] at potential
  have h := sum_le_sum polar
  rw [← sum_mul] at h
  have small : ∑ i ∈ z, bias i ^ 2 < 4 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith
  have nonneg : 0 ≤ H-1 := count ▸ (Nat.cast_nonneg z.card)
  have le := mul_le_mul_of_nonneg_left small.le nonneg
  have root := Real.sq_sqrt hp.le
  have pos := Real.sqrt_nonneg H
  nlinarith

theorem grouping_lower (H α g : ℝ) (h : 1 ≤ H) (groups : 0 ≤ g)
    (cover : H ≤ g * α) (agreement : α < 1 + 2*Real.sqrt H) :
    Real.sqrt H / 3 ≤ g := by
  have sq := Real.sq_sqrt (show 0 ≤ H by linarith)
  have pos := Real.sqrt_nonneg H
  have one : 1 ≤ Real.sqrt H := by nlinarith
  have e := mul_le_mul_of_nonneg_left (show α ≤ 3*Real.sqrt H by linarith) groups
  nlinarith

theorem product_bill (m s : ℕ) (hm : 0 < m) (rounding : 2*s ≤ 3*m+1) :
    2*(s+m) ≤ 5*m+2 ∧ 5*m+2 < 2*(3*(2*m)) := by omega

/-- The affine predictor may couple all the blocks. Once its twist is
bounded for each character, only the polar ranks enter this expression. -/
theorem cross_block {I : Type} [Fintype I] [DecidableEq I]
    {Z : I → Type} [∀ i, Fintype (Z i)]
    (rank : ∀ i, Z i → ℕ) (α : ℝ)
    (character : α ≤ ∑ z : ∀ i, Z i, (1 / Real.sqrt 2)^(∑ i, rank i (z i))) :
    α ≤ ∏ i, ∑ a, (1 / Real.sqrt 2)^(rank i a) := by
  rw [Fintype.prod_sum]
  simpa only [Finset.prod_pow_eq_pow_sum] using character

theorem potential_examples :
    (∑ a : Fin 8, if a.val < 5 then (4:ℝ) else 2) =
      Fintype.card (Fin 8) * (5/8*4 + 3/8*(2:ℝ)) ∧
    (3:ℕ)*4 ≤ 2*6 ∧ 2*6 ≤ 3*4+1 ∧
    (∑ _i ∈ range 3, ((2:ℝ)-1)) < 3*4 ∧
    (1/2:ℝ)^2*4 ≤ 2 ∧ (2:ℝ) ≤ 1 + ∑ _i ∈ range 3, (1/2:ℝ) := by
  norm_num [Fin.sum_univ_succ]

end RhoFloor.Track99
