module
public import RhoFloor.Frontier.Track106Cuts
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section
noncomputable section
namespace RhoFloor.Track106
open Finset Real

open scoped Classical
variable {T Ω : Type} [Fintype T] [Fintype Ω]

theorem tuple_count (k : ℕ) (keep : T → Prop) :
    ((#{t | keep t}).descFactorial k : ℝ) ≤
      ∑ e : Fin k ↪ T, if ∀ i, keep (e i) then (1:ℝ) else 0 := by
  let f : (Fin k ↪ {t // keep t}) → (Fin k ↪ T) :=
    fun e => e.trans (Function.Embedding.subtype keep)
  have sub : univ.image f ⊆ univ.filter (fun e : Fin k ↪ T => ∀ i, keep (e i)) := by
    intro e he
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨mem_univ _,fun i => (a i).property⟩
  have inj : Function.Injective f := by
    intro a b eq
    ext i
    exact congrArg (fun e : Fin k ↪ T => e i) eq
  have h := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_subtype] at h
  simpa using (show ((#{t | keep t}).descFactorial k : ℝ) ≤
    (#{e : Fin k ↪ T | ∀ i, keep (e i)} : ℝ) by exact_mod_cast h)

theorem factorial_moment (k : ℕ) (keep : Ω → T → Prop) (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o)
    {ρ μ : ℝ} (hp : 0 ≤ ρ) (mean : Fintype.card T*ρ ≤ 1.02*μ)
    (independent : ∀ e : Fin k ↪ T, ∑ o, w o*(if ∀ i, keep o (e i) then 1 else 0) ≤ ρ^k) :
    ∑ o, w o * ((#{t | keep o t}).descFactorial k : ℝ) ≤ (1.02*μ)^k := by
  apply (sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (tuple_count k (keep o)) (hw o)).trans
  simp_rw [mul_sum]
  rw [sum_comm]
  apply (sum_le_sum fun e _ => independent e).trans
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_embedding_eq,Fintype.card_fin]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) mean k)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow (Fintype.card T) k)
    (by positivity)

theorem markov (w X : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hx : ∀ o, 0 ≤ X o)
    (bad : Ω → Prop) [DecidablePred bad] (a : ℝ) (large : ∀ o, bad o → a ≤ X o) :
    (∑ o, if bad o then w o else 0)*a ≤ ∑ o, w o*X o := by
  rw [sum_mul]
  refine sum_le_sum fun o _ => ?_
  split
  · exact mul_le_mul_of_nonneg_left (large o ‹_›) (hw o)
  rw [zero_mul]
  exact mul_nonneg (hw o) (hx o)

theorem upper_tail (w : Ω → ℝ) (X : Ω → ℕ) (hw : ∀ o, 0 ≤ w o) (k : ℕ) {μ : ℝ}
    (hm : 0 < μ) (hk : (k:ℝ) ≤ μ/50)
    (moment : ∑ o, w o * ((X o).descFactorial k : ℝ) ≤ (1.02*μ)^k) :
    (∑ o, if 16*μ < X o then w o else 0) ≤ (1.02*μ/(16*μ-k))^k ∧
    (1.02*μ/(16*μ-k))^k ≤ (1/10:ℝ)^k := by
  have d : 0 < 16*μ-k := by linarith
  constructor
  · rw [div_pow,le_div_iff₀ (by positivity)]
    apply le_trans _ moment
    apply markov w _ hw (fun o => by positivity)
    intro o h
    have a : (k:ℝ) ≤ X o + 1 := by linarith
    have hn : k ≤ X o + 1 := by exact_mod_cast a
    apply le_trans _ (show (((X o+1-k)^k : ℕ) : ℝ) ≤ _ by exact_mod_cast Nat.pow_sub_le_descFactorial (X o) k)
    rw [Nat.cast_pow,Nat.cast_sub hn,Nat.cast_add,Nat.cast_one]
    exact pow_le_pow_left₀ d.le (by linarith) _
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ d).mpr (by linarith)) _

theorem missing_tail (w X : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) {m μ : ℝ} (hm : 0 < μ)
    (lo : 0.98*μ ≤ m) (variance : ∑ o, w o*(X o-m)^2 ≤ m) :
    (∑ o, if X o = 0 then w o else 0) ≤ 1/(0.98*μ) := by
  have p : 0 < m := by linarith
  apply le_trans _ (one_div_le_one_div_of_le (by positivity) lo)
  rw [le_div_iff₀ p]
  apply le_of_mul_le_mul_right _ p
  rw [mul_assoc,← pow_two,one_mul]
  exact (markov w _ hw (fun o => sq_nonneg (X o-m)) _ _ (by intro o h; simp [h])).trans variance

theorem repetition_budget (n : ℕ) {μ : ℝ} (hm : 100*((n:ℝ)+1) ≤ μ) :
    (2:ℝ)^n*((1/(0.98*μ))^(n+1) + (n+1)*(1/10:ℝ)^(2*(n+1))) < 1 := by
  have hn : (n:ℝ)+1 ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
  have a : 0 < 0.98*μ := by linarith
  have b := pow_le_pow_left₀ (by positivity : 0 ≤ 1/(0.98*μ))
    (show 1/(0.98*μ) ≤ 1/4 from (div_le_iff₀ a).mpr (by linarith)) (n+1)
  rw [pow_mul]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add b (mul_le_mul_of_nonneg_right hn (by positivity))) (by positivity))
  rw [mul_add,pow_succ,pow_succ ((1/10:ℝ)^2),← mul_assoc,← mul_pow,← mul_assoc,← mul_assoc,
    ← mul_pow,← mul_pow]
  have c := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 2*(1/4)) (by norm_num) (n := n)
  have e := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 2*2*(1/10)^2) (by norm_num) (n := n)
  linarith

theorem choose_advice (n : ℕ) (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (L : Fin (2^n) → Prop) (count : Fin (2^n) → Ω → ℕ) (cap : ℕ) {μ : ℝ}
    (hm : 100*((n:ℝ)+1) ≤ μ)
    (tails : ∀ x, ∑ a, (if ¬((0 < count x a ↔ L x) ∧ count x a ≤ cap) then w a else 0) ≤
      (1/(0.98*μ))^(n+1) + (n+1)*(1/10:ℝ)^(2*(n+1))) :
    ∃ a, ∀ x, (0 < count x a ↔ L x) ∧ count x a ≤ cap := by
  have bound := repetition_budget n hm
  have e := simultaneous_choice w hw total
    (fun x a => ¬((0 < count x a ↔ L x) ∧ count x a ≤ cap)) _ tails (by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      exact bound)
  simpa only [not_not] using e

-- Zero polynomial, one ticket per path. The zero string passes every prefix test.
theorem wrong_advice (n : ℕ) :
    (∑ _ : Fin (2^n), (1:ℚ)/2^n) = 1 ∧
    #{i : Fin (2^n) | (0 : Polynomial (ZMod 2)).eval (i.val : ZMod 2) = 0} = 2^n := by
  simp

open Filter Topology

theorem exponential_survivors (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n+2)^c <
      #{i : Fin (2^n) | (0 : Polynomial (ZMod 2)).eval (i.val : ZMod 2) = 0} := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt c (by norm_num : (1:ℝ) < 2)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/3^c by positivity))
  filter_upwards [h,eventually_ge_atTop 1] with n e hn
  have u : (n:ℝ)+2 ≤ 3*n := by exact_mod_cast (show n+2 ≤ 3*n by omega)
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at e
  have b := pow_le_pow_left₀ (by positivity) u c
  rw [mul_pow,mul_comm] at b
  rw [(wrong_advice n).2]
  exact_mod_cast b.trans_lt e

theorem repeated_trials (n : ℕ) (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (X : Ω → Fin (n+1) → ℕ)
    (cap : ℕ) (a b : ℝ)
    (miss : ∑ i, (if ∀ j, X i j = 0 then w i else 0) ≤ a^(n+1))
    (tail : ∀ j, ∑ i, (if cap < X i j then w i else 0) ≤ b) :
    ∑ i, (if ¬(0 < ∑ j, X i j ∧ ∑ j, X i j ≤ (n+1)*cap) then w i else 0) ≤
      a^(n+1) + (n+1)*b := by
  have big := sum_le_sum (s := univ) fun j _ => tail j
  rw [sum_comm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at big
  apply le_trans _ (add_le_add miss big)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have nn (j : Fin (n+1)) : 0 ≤ if cap < X i j then w i else 0 := by split; exact hw i; exact le_rfl
  have nonneg := sum_nonneg (s := univ) fun j _ => nn j
  split
  · rename_i bad
    split
    · exact le_add_of_nonneg_right nonneg
    rename_i someHit
    push Not at someHit
    obtain ⟨j,hj⟩ := someHit
    have pos := lt_of_lt_of_le (Nat.pos_of_ne_zero hj)
      (single_le_sum (f := X i) (fun _ _ => Nat.zero_le _) (mem_univ j))
    have high : ∃ k, cap < X i k := by
      by_contra! small
      exact bad ⟨pos,by simpa using sum_le_sum (s := univ) fun k _ => small k⟩
    obtain ⟨k,hk⟩ := high
    rw [zero_add]
    simpa only [ite_eq_left hk] using single_le_sum (fun j _ => nn j) (mem_univ k)
  exact add_nonneg (by split; exact hw i; exact le_rfl) nonneg

-- Evaluate the malformed advice on any actual field encoding, including an injective one.
theorem zero_hash_field {K : Type} [Field K] (n : ℕ) (code : Fin (2^n) → K)
    (passTest : K → Prop) (accept : passTest 0) :
    #{i | passTest ((0 : Polynomial K).eval (code i))} = 2^n := by
  simp [accept]

theorem pair_variance (keep : Ω → T → Prop) (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) {ρ : ℝ} (hp : 0 ≤ ρ)
    (uniform : ∀ t, ∑ i, w i * (if keep i t then 1 else 0) = ρ)
    (pairs : ∀ e : Fin 2 ↪ T, ∑ o, w o*(if ∀ j, keep o (e j) then 1 else 0) ≤ ρ^2) :
    let m := Fintype.card T*ρ
    let X := fun i => #{t | keep i t}
    ∑ i, w i*((X i:ℝ)-m)^2 ≤ m := by
  intro m X
  have mean : ∑ i, w i*(X i:ℝ) = m := by
    have e (i : Ω) : (X i:ℝ) = ∑ t, if keep i t then (1:ℝ) else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    simp_rw [e,mul_sum]
    rw [sum_comm]
    simp_rw [uniform,sum_const,card_univ,nsmul_eq_mul]; rfl
  have moment : ∑ i, w i*((X i).descFactorial 2:ℝ) ≤ m^2 := by
    have h := factorial_moment 2 keep w hw (μ := m/1.02) hp (le_of_eq (by unfold m; ring)) pairs
    rwa [show (1.02:ℝ)*(m/1.02) = m by ring] at h
  have desc (n : ℕ) : ((n.descFactorial 2):ℝ) = (n:ℝ)^2 - n := by
    cases n with
    | zero => norm_num
    | succ n => simp [Nat.descFactorial]; ring
  have e (i : Ω) : w i*((X i:ℝ)-m)^2 =
      w i*((X i).descFactorial 2:ℝ) + (1-2*m)*(w i*X i) + m^2*w i := by
    rw [desc]; ring
  simp_rw [e,sum_add_distrib,← mul_sum,mean,total]
  linarith

end RhoFloor.Track106
