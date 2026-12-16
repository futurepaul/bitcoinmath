module
public import RhoFloor.Frontier.Track109Games
public import RhoFloor.Frontier.Track109Triggers

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Finset Real
open scoped Classical

theorem empty_failure {p s D M : ℝ} (hm : 0 < M) (thin : 4*s*D ≤ M)
    (path : (1-s*D/M)/2 ≤ p) : 3/8 ≤ p := by
  have h : s*D/M ≤ 1/4 := (div_le_iff₀ hm).mpr (by linarith)
  linarith

theorem bank_failure {p s M : ℝ} (hm : 0 < M) (thin : 4*s ≤ M)
    (path : 1/2-s/M ≤ p) : 1/4 ≤ p := by
  have h : s/M ≤ 1/4 := (div_le_iff₀ hm).mpr (by linarith)
  linarith

theorem or_failure {p s M good : ℝ} (hm : 0 < M) (thin : 100*s ≤ M)
    (retained : p < 1/40 → 0.8-22*s/M ≤ good)
    (bad : good ≤ 4*p) : 1/40 ≤ p := by
  by_contra! h
  have loss : 22*s/M ≤ 22/100 := (div_le_iff₀ hm).mpr (by linarith)
  linarith [retained h]

theorem disjoint_retention {a b total : ℝ} (l : 0.7 ≤ a) (r : 0.7 ≤ b)
    (disjoint : a+b ≤ total) : 1.1 < total := by linarith

theorem abort_weight {ε s n l loss fail : ℝ} (pos : 1 < n) (hs : 0 ≤ s)
    (small : 1000*s*l ≤ n*ε) (hn : 2 ≤ n) (he : 0 ≤ ε)
    (expected : loss ≤ 1.02*s*(l-1)/(n-1)) (markov : 0.18*fail ≤ loss) :
    fail ≤ ε/4 := by
  have m := (le_div_iff₀ (by linarith : 0 < n-1)).mp expected
  apply le_of_mul_le_mul_right _ (show 0 < n-1 by linarith)
  nlinarith [mul_le_mul_of_nonneg_right markov (show 0 ≤ n-1 by linarith)]

theorem product_tail {I : Type} [Fintype I] (p : I → ℝ)
    {ε : ℝ} (he : 0 ≤ ε) (rate : ∀ i, ε ≤ p i ∧ p i ≤ 1) :
    (∑ x : I → Bool, mass p x * exp (-(tickets x : ℝ))) ≤
      exp (-(5/8)*ε*Fintype.card I) := by
  have e : exp (-1) ≤ 3/8 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [exp_one_gt_d9]
  have point (i) : (∑ b, coin (p i) b * exp (-(b.toNat : ℝ))) ≤ exp (-(5/8)*ε) := by
    obtain ⟨a,b⟩ := rate i
    simp [coin]
    nlinarith [add_one_le_exp (-(5/8*ε)),mul_le_mul_of_nonneg_left e (he.trans a)]
  simp only [mass,tickets,Nat.cast_sum,← sum_neg_distrib,exp_sum,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => coin (p i) b * exp (-(b.toNat:ℝ))),
    mul_comm _ (Fintype.card I : ℝ),exp_nat_mul]
  convert prod_le_prod₀ (s := univ) _ (fun i _ => point i) using 1
  · simp
  intro i _
  exact sum_nonneg fun b _ => mul_nonneg (by
    unfold coin; split; exact he.trans (rate i).1; exact sub_nonneg.mpr (rate i).2) (exp_pos _).le

theorem restricted_rows {I : Type} [Fintype I] (p : I → ℝ)
    {ε : ℝ} (he : 0 ≤ ε) (rate : ∀ i, ε ≤ p i ∧ p i ≤ 1) :
    (∑ x : I → Bool, if (tickets x:ℝ) ≤ ε*Fintype.card I/2 then mass p x else 0) ≤
      exp (-(ε*Fintype.card I)/8) := by
  let t := ε*Fintype.card I/2
  apply le_of_mul_le_mul_right _ (exp_pos (-t))
  rw [sum_mul,← exp_add]
  rw [show -(ε*Fintype.card I)/8 + -t = -(5/8)*ε*Fintype.card I by unfold t; ring]
  apply le_trans _ (product_tail p he rate)
  apply sum_le_sum
  intro x _
  have pos : 0 ≤ mass p x := prod_nonneg fun i _ => by
    unfold coin; split; exact he.trans (rate i).1; exact sub_nonneg.mpr (rate i).2
  split
  next h => exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg h)) pos
  rw [zero_mul]
  exact mul_nonneg pos (exp_pos _).le

theorem global_success {prob kept ε : ℝ} {l : ℕ}
    (survival : prob/2 ≤ kept) (tailBound : kept ≤ exp (-(ε*l)/8)) :
    prob ≤ 2*exp (-(ε*l)/8) := by linarith

theorem eliminate_advice {A Ω : Type} [Fintype A] [Fintype Ω]
    (q : Ω → ℝ) (hq : ∀ o, 0 ≤ q o) (unit : ∑ o, q o = 1)
    (works : A → Ω → Prop) {δ : ℝ}
    (per : ∀ a, ∑ o, (if works a o then q o else 0) ≤ δ)
    (small : Fintype.card A*δ < 1) : ∃ o, ∀ a, ¬works a o := by
  by_contra! fail
  have bound := sum_le_sum (s := univ) fun a _ => per a
  rw [sum_comm,sum_const,card_univ,nsmul_eq_mul] at bound
  apply (bound.trans_lt small).not_ge
  rw [← unit]
  apply sum_le_sum
  intro o _
  obtain ⟨a,h⟩ := fail o
  simpa [h] using single_le_sum (s := univ) (f := fun x => if works x o then q o else 0)
    (fun _ _ => by split; exact hq _; exact le_rfl) (mem_univ a)

theorem advice_exponent (ε : ℝ) {l bits : ℕ}
    (price : 8*((bits:ℝ)+1) < ε*l) :
    (2:ℝ)^bits * (2*exp (-(ε*l)/8)) < 1 := by
  have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) exp_one_gt_two.le (bits+1)
  rw [← exp_nat_mul,pow_succ] at t
  rw [← mul_assoc]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right t (exp_pos _).le)
  rw [← exp_add,exp_lt_one_iff]
  push_cast
  linarith

-- A fresh stage freezes an initial segment. The limit reads each cell only
-- after its stage. No independence is required between different stages.
theorem single_oracle (O : ℕ → ℕ → Bool) (cut : ℕ → ℕ)
    (mono : Monotone cut) (bound : ∀ n, n < cut n)
    (freeze : ∀ n i, i < cut n → O (n+1) i = O n i)
    (loss : ℕ → (ℕ → Bool) → Prop)
    (locality : ∀ n x, (∀ i, i < cut n → x i = O n i) → loss n x) :
    ∃ A, ∀ n, loss n A := by
  have stable (n i : ℕ) (hi : i < cut n) (j) (le : n ≤ j) : O j i = O n i := by
    induction j, le using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact (freeze j i (hi.trans_le (mono hj))).trans ih
  refine ⟨fun i => O i i, fun n => locality _ _ ?_⟩
  intro i hi
  rcases le_total n i with h|h
  · exact stable n i hi i h
  exact (stable i i (bound i) n h).symm

def records (T k : ℕ) := T.choose k * 2^k

theorem sampler_barrier {T M n k : ℕ} (circuit listProb many : ℝ)
    (split : circuit ≤ listProb+many)
    (few : listProb ≤ (∑ i ∈ range (k+1), (records T i:ℝ))/2^M)
    (hits : many ≤ (records T k:ℝ)/2^(n*k)) :
    circuit ≤ (∑ i ∈ range (k+1), (records T i:ℝ))/2^M + (records T k:ℝ)/2^(n*k) :=
  split.trans (add_le_add few hits)

theorem two_sided_row {I : Type} (address : I) (label : Bool) (y : Bool) :
    (∃! i, i = address ∧ label = y) ↔ label = y :=
  ⟨fun h => h.exists.choose_spec.2, fun e => ⟨address,⟨rfl,e⟩,fun _ h => h.1⟩⟩

theorem sampler_example :
    ((∑ i ∈ range 5, (records 64 i:ℚ))/2^64 + (records 64 4:ℚ)/2^(6*4)) < 2/3 := by
  decide +kernel

end RhoFloor.Track109
