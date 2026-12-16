module
public import RhoFloor.Frontier.Track117Switching

@[expose] public section
noncomputable section
namespace RhoFloor.Track117
open Finset Real Filter MeasureTheory Track113
open scoped Classical ENNReal

theorem union_tail (n b k : ℕ) (room : b+n ≤ k) :
    (2:ℝ)^b * (1/2:ℝ)^k ≤ (1/2:ℝ)^n := by
  rw [one_div,inv_pow,inv_pow,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) room

theorem simultaneous_switch (n s : ℕ) (p : ℝ) (pos : 0 ≤ switchBase (2*s) p)
    (small : switchBase (2*s) p ≤ 1/2) (room : 7*s^3+(s+1)+n+2 ≤ s^4) :
    (2:ℝ)^(7*s^3) * (∑ q ∈ Ico (s^4) (s^4+2*s), switchBase (2*s) p ^ q) ≤ (1/2:ℝ)^(n+2) := by
  have w : ((2*s : ℕ):ℝ) ≤ 2^(s+1) := by
    exact_mod_cast (show 2*s ≤ 2^(s+1) by rw [pow_succ]; have := Nat.lt_two_pow_self (n := s); omega)
  apply (mul_le_mul_of_nonneg_left (switch_tail _ _ _ pos small) (by positivity)).trans
  rw [← mul_assoc]
  apply le_trans _ (union_tail (n+2) (7*s^3+(s+1)) (s^4) (by omega))
  rw [pow_add]
  gcongr

theorem direct_product_tail (n b k : ℕ) (room : b+1+n+2 ≤ k)
    (hit coin : ℝ) (h : hit ≤ (1/2:ℝ)^k) (c : coin ≤ (1/2:ℝ)^(2*k)) :
    (2:ℝ)^b * (hit + coin) ≤ (1/2:ℝ)^(n+2) := by
  have d := c.trans (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (by omega : k ≤ 2*k))
  apply le_trans _ (union_tail (n+2) (b+1) k (by omega))
  rw [pow_succ,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

def stageBound (n s : ℕ) (risk : ℝ) :=
  ∃ p hit coin live : ℝ,
    0 ≤ switchBase (2*s) p ∧ switchBase (2*s) p ≤ 1/2 ∧
    7*s^3+(s+1)+n+2 ≤ s^4 ∧ 7*s^3+1+n+2 ≤ 2^n/4 ∧
    hit ≤ (1/2:ℝ)^(2^n/4) ∧ coin ≤ (1/2:ℝ)^(2*(2^n/4)) ∧ live ≤ (1/2:ℝ)^(n+2) ∧
    risk ≤ collision n s + live + 2^(7*s^3)*(∑ q ∈ Ico (s^4) (s^4+2*s), switchBase (2*s) p ^ q) +
      2^(7*s^3)*(hit+coin)

theorem conditioning_restart (n s : ℕ) (hn : 1 ≤ n) (hs : n ≤ s) (cap : s ≤ 2^n)
    (risk : ℝ) (estimates : stageBound n s risk) : risk ≤ 2*(1/2:ℝ)^n := by
  obtain ⟨p,h,c,l,a,b,r,t,hp,cp,lp,total⟩ := estimates
  have first := collision_decay n s hn hs cap
  have sw := simultaneous_switch n s p a b r
  have prod := direct_product_tail n (7*s^3) _ t h c hp cp
  rw [pow_add] at lp sw prod
  linarith [show 0 ≤ (1/2:ℝ)^n by positivity]

def sizeLimit (n : ℕ) := 2^(n/100)

theorem polynomial_fits (d : ℕ) : ∀ᶠ n in atTop, n^d ≤ sizeLimit n := by
  have e := exponential_room (100*d)
  filter_upwards [e,eventually_ge_atTop 100] with n room hn
  apply (Nat.pow_le_pow_iff_left (by decide : 100 ≠ 0)).mp
  rw [← pow_mul,mul_comm d]
  unfold sizeLimit
  rw [← pow_mul]
  rcases lt_or_ge (n^(100*d)) (2^100) with small|big
  · exact small.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^100 by positivity)
  rw [← pow_add]
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show n ≤ 100+n/100*100 by omega))
  · nlinarith

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

-- The machine translations and the estimates on this common probability
-- space are explicit premises. Success includes all advice at a length.
theorem adaptive_separation (addr : Ω → Row → ℕ) (sat : Ω → Rule)
    (NP UP SigmaTwo advised : Ω → Set Language) (empty : Ω → Language)
    (codes : ∀ o, ∀ L ∈ NP o, ∃ c : Input → Row,
      (∀ x, addr o (c x) < 2^(4*(c x).1)) ∧
      (∀ x, L x = true ↔ sat o (c x) (trim (c x).1 (oracle (addr o) (sat o)))) ∧
      (∀ U : Language, (∀ x, U x = true ↔
        ∃! a : Fin (2^(4*(c x).1)), oracle (addr o) (sat o) (c x) a = true) → U ∈ UP o))
    (forget : ∀ o, UP o ⊆ NP o) (rowTest : ∀ o, empty o ∈ SigmaTwo o)
    (success : ℕ → ℕ → Set Ω)
    (encode : ∀ o, empty o ∈ advised o → ∃ d, ∀ᶠ n in atTop, o ∈ success d n)
    (estimate : ∀ d, ∀ᶠ n in atTop, ∃ risk, μ (success d n) ≤ ENNReal.ofReal risk ∧
      stageBound n (sizeLimit n) risk) :
    ∃ o, NP o = UP o ∧ ¬SigmaTwo o ⊆ advised o := by
  have tails (d) : ∀ᶠ n in atTop, μ (success d n) ≤ ENNReal.ofReal (2*(1/2:ℝ)^n) := by
    filter_upwards [estimate d,polynomial_fits 1,eventually_ge_atTop 1] with n e room hn
    obtain ⟨risk,h,ok⟩ := e
    rw [pow_one] at room
    exact h.trans (ENNReal.ofReal_le_ofReal (conditioning_restart n _ hn room
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_self ..)) risk ok))
  obtain ⟨o,ho⟩ := simultaneous_failure μ success tails
  refine ⟨o,Set.Subset.antisymm ?_ (forget o),?_⟩
  · intro L h
    obtain ⟨c,hc,rep,compile⟩ := codes o L h
    exact compile L fun x => (rep x).trans (unique_address _ _ _ (hc x)).symm
  intro h
  obtain ⟨d,hd⟩ := encode o (h (rowTest o))
  obtain ⟨n,hn,bad⟩ := (hd.and (ho d)).exists
  exact bad hn

end RhoFloor.Track117
