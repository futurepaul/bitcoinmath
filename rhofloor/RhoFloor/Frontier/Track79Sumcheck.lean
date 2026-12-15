module

public import Mathlib

/-! Coordinatewise refinement of the verifier in RhoFloor.SumcheckIPFloor.
The recursion keeps the entire prefix-dependent prover and drops one degree cap per step. -/

@[expose] public section
namespace RhoFloor.Track79
open MvPolynomial
open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] {n : ℕ}

/-- Embed a Boolean assignment in the coefficient field. -/
def boolPoint (b : Fin n → Bool) : Fin n → F := fun i => if b i then 1 else 0

/-- Sum of a polynomial over the Boolean cube. -/
def hypercubeSum (g : MvPolynomial (Fin n) F) : F :=
  ∑ b : Fin n → Bool, MvPolynomial.eval (boolPoint b) g

/-- A prover's round message depends only on challenges from earlier rounds. -/
def SumcheckProver (F : Type*) [Semiring F] (n : ℕ) :=
  (k : Fin n) → (Fin k.val → F) → Polynomial F

def SumcheckProver.first (P : SumcheckProver F (n + 1)) : Polynomial F :=
  P 0 Fin.elim0

def SumcheckProver.tail (P : SumcheckProver F (n + 1)) (x : F) : SumcheckProver F n :=
  fun k r => P k.succ (Fin.cons x r)

/-- Specialize the first variable and shift the remaining indices down by one. -/
def restrictHead (x : F) (g : MvPolynomial (Fin (n + 1)) F) : MvPolynomial (Fin n) F :=
  (finSuccEquiv F n g).eval (C x)

private theorem eval_restrictHead (x : F) (g : MvPolynomial (Fin (n + 1)) F)
    (r : Fin n → F) :
    MvPolynomial.eval r (restrictHead x g) = MvPolynomial.eval (Fin.cons x r) g := by
  rw [eval_eq_eval_mv_eval', restrictHead, Polynomial.eval_map]
  simpa only [eval_C] using
    (Polynomial.eval₂_at_apply (p := finSuccEquiv F n g) (MvPolynomial.eval r) (C x)).symm

private theorem degreeOf_restrictHead (x : F) (g : MvPolynomial (Fin (n + 1)) F)
    (i : Fin n) : (restrictHead x g).degreeOf i ≤ g.degreeOf i.succ := by
  rw [restrictHead, Polynomial.eval_eq_sum, Polynomial.sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ => ?_)
  rw [← map_pow]
  exact (degreeOf_mul_C_le _ _ _).trans (degreeOf_coeff_finSuccEquiv g i j)

/-- The univariate polynomial sent by the honest prover in the first round.
`finSuccEquiv` sends variable zero to `Polynomial.X`. The other variables are
evaluated at each Boolean assignment and the resulting polynomials are summed. -/
def honestRound (g : MvPolynomial (Fin (n + 1)) F) : Polynomial F :=
  ∑ b : Fin n → Bool, (finSuccEquiv F n g).map (MvPolynomial.eval (boolPoint b))

private theorem natDegree_honestRound (g : MvPolynomial (Fin (n + 1)) F) :
    (honestRound g).natDegree ≤ g.degreeOf 0 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro b _
  exact (Polynomial.natDegree_map_le).trans (natDegree_finSuccEquiv g).le

private theorem eval_honestRound (g : MvPolynomial (Fin (n + 1)) F) (x : F) :
    (honestRound g).eval x = hypercubeSum (restrictHead x g) := by
  change Polynomial.evalRingHom x (honestRound g) = _
  rw [honestRound, map_sum, hypercubeSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Polynomial.coe_evalRingHom, eval_restrictHead, eval_eq_eval_mv_eval']

private theorem boolPoint_cons (b : Bool) (r : Fin n → Bool) :
    boolPoint (F := F) (Fin.cons b r) = Fin.cons (if b then 1 else 0) (boolPoint r) := by
  funext i
  exact Fin.cases (by simp [boolPoint]) (fun j => by simp [boolPoint]) i

private theorem honestRound_sum (g : MvPolynomial (Fin (n + 1)) F) :
    (honestRound g).eval 0 + (honestRound g).eval 1 = hypercubeSum g := by
  rw [eval_honestRound, eval_honestRound]
  conv_rhs => unfold hypercubeSum
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => Bool)
    (fun br => MvPolynomial.eval (boolPoint (Fin.cons br.1 br.2)) g)
    (fun b => MvPolynomial.eval (boolPoint b) g) (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [boolPoint_cons, Bool.false_eq_true, ↓reduceIte, ← eval_restrictHead, hypercubeSum]
  exact add_comm _ _

private theorem hypercubeSum_zero (g : MvPolynomial (Fin 0) F) :
    hypercubeSum g = MvPolynomial.eval Fin.elim0 g := by
  rw [hypercubeSum, Finset.sum_eq_single (Fin.elim0 : Fin 0 → Bool)]
  · rw [show boolPoint (F := F) (Fin.elim0 : Fin 0 → Bool) = Fin.elim0 from Subsingleton.elim _ _]
  · intro b _ hb
    exact (hb (Subsingleton.elim _ _)).elim
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The honest prover successively specializes the prefix and uses `honestRound`
at the current variable. -/
def honestSumcheckProver : {n : ℕ} → MvPolynomial (Fin n) F → SumcheckProver F n
  | 0, _, k => k.elim0
  | _n + 1, g, k => Fin.cases (fun _ => honestRound g)
      (fun j r => honestSumcheckProver (restrictHead (r ⟨0, Nat.zero_lt_succ _⟩) g) j (Fin.tail r)) k

private theorem honest_first (g : MvPolynomial (Fin (n + 1)) F) :
    (honestSumcheckProver g).first = honestRound g := rfl

private theorem honest_tail (g : MvPolynomial (Fin (n + 1)) F) (x : F) :
    (honestSumcheckProver g).tail x = honestSumcheckProver (restrictHead x g) := by
  funext k r
  rfl

/-- The verifier checks the degree and sum at each round, then evaluates the
fully specialized polynomial at the end. -/
def sumcheckAccepts : {n : ℕ} → MvPolynomial (Fin n) F → (Fin n → ℕ) → F →
    SumcheckProver F n → (Fin n → F) → Prop
  | 0, g, _, claim, _, _ => claim = MvPolynomial.eval Fin.elim0 g
  | _n + 1, g, d, claim, P, r =>
      P.first.natDegree ≤ d 0 ∧ P.first.eval 0 + P.first.eval 1 = claim ∧
        sumcheckAccepts (restrictHead (r 0) g) (Fin.tail d) (P.first.eval (r 0))
          (P.tail (r 0)) (Fin.tail r)

instance [DecidableEq F] {g : MvPolynomial (Fin n) F} {d : Fin n → ℕ} {claim : F}
    {P : SumcheckProver F n} {r : Fin n → F} :
    Decidable (sumcheckAccepts g d claim P r) := by
  induction n generalizing claim with
  | zero =>
    unfold sumcheckAccepts
    infer_instance
  | succ n ih =>
    unfold sumcheckAccepts
    letI := ih (d := Fin.tail d) (g := restrictHead (r 0) g) (P := P.tail (r 0)) (r := Fin.tail r)
      (claim := P.first.eval (r 0))
    infer_instance

theorem sumcheck_completeness (g : MvPolynomial (Fin n) F) (d : Fin n → ℕ)
    (hg : ∀ i, g.degreeOf i ≤ d i) (r : Fin n → F) :
    sumcheckAccepts g d (hypercubeSum g) (honestSumcheckProver g) r := by
  induction n with
  | zero => exact hypercubeSum_zero g
  | succ n ih =>
    rw [sumcheckAccepts, honest_first, honest_tail, honestRound_sum, eval_honestRound]
    exact ⟨(natDegree_honestRound g).trans (hg 0), rfl,
      ih _ (Fin.tail d) (fun i => (degreeOf_restrictHead _ _ i).trans (hg i.succ)) _⟩

section FiniteField

variable [Fintype F] [DecidableEq F]

/-- Complete challenge vectors that lead to verifier acceptance. -/
def acceptingChallenges (g : MvPolynomial (Fin n) F) (d : Fin n → ℕ) (claim : F)
    (P : SumcheckProver F n) : Finset (Fin n → F) :=
  Finset.univ.filter (sumcheckAccepts g d claim P)

/-- Acceptance probability for independent uniform challenges. -/
def acceptanceProbability (g : MvPolynomial (Fin n) F) (d : Fin n → ℕ) (claim : F)
    (P : SumcheckProver F n) : ℝ :=
  (acceptingChallenges g d claim P).card / (Fintype.card F : ℝ) ^ n

theorem sumcheck_completeness_card (g : MvPolynomial (Fin n) F) (d : Fin n → ℕ)
    (hg : ∀ i, g.degreeOf i ≤ d i) :
    (acceptingChallenges g d (hypercubeSum g) (honestSumcheckProver g)).card =
      (Fintype.card F) ^ n := by
  simp [acceptingChallenges, sumcheck_completeness g d hg]

theorem sumcheck_completeness_probability (g : MvPolynomial (Fin n) F) (d : Fin n → ℕ)
    (hg : ∀ i, g.degreeOf i ≤ d i) :
    acceptanceProbability g d (hypercubeSum g) (honestSumcheckProver g) = 1 := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [acceptanceProbability, sumcheck_completeness_card g d hg, Nat.cast_pow,
    div_self (pow_ne_zero _ hq)]

private theorem acceptingChallenges_card_le (g : MvPolynomial (Fin n) F) (d : Fin n → ℕ)
    (claim : F) (P : SumcheckProver F n) :
    (acceptingChallenges g d claim P).card ≤ Fintype.card F ^ n := by
  simpa [Fintype.card_fun, acceptingChallenges] using
    Finset.card_filter_le (s := (Finset.univ : Finset (Fin n → F)))
      (p := sumcheckAccepts g d claim P)

private theorem acceptingChallenges_card_eq_sum (g : MvPolynomial (Fin (n + 1)) F)
    (d : Fin (n + 1) → ℕ) (claim : F) (P : SumcheckProver F (n + 1))
    (hd : P.first.natDegree ≤ d 0) (hs : P.first.eval 0 + P.first.eval 1 = claim) :
    (acceptingChallenges g d claim P).card =
      ∑ x : F, (acceptingChallenges (restrictHead x g) (Fin.tail d) (P.first.eval x) (P.tail x)).card := by
  simp only [acceptingChallenges, Finset.card_filter]
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => F)
    (fun xr => if sumcheckAccepts g d claim P (Fin.cons xr.1 xr.2) then 1 else 0)
    (fun r => if sumcheckAccepts g d claim P r then 1 else 0) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp [sumcheckAccepts, hd, hs]

/-- Exact counting form of adaptive sum-check soundness. -/
theorem sumcheck_soundness_card (g : MvPolynomial (Fin n) F) (d : Fin n → ℕ)
    (hg : ∀ i, g.degreeOf i ≤ d i) (claim : F) (P : SumcheckProver F n)
    (hfalse : claim ≠ hypercubeSum g) :
    (acceptingChallenges g d claim P).card ≤ (∑ i, d i) * (Fintype.card F) ^ (n - 1) := by
  induction n generalizing claim with
  | zero =>
    simp [acceptingChallenges, sumcheckAccepts, ← hypercubeSum_zero g, hfalse]
  | succ n ih =>
    by_cases hd : P.first.natDegree ≤ d 0
    · by_cases hs : P.first.eval 0 + P.first.eval 1 = claim
      · let bad := P.first - honestRound g
        have hne : bad ≠ 0 := by
          intro h
          have heq := sub_eq_zero.mp h
          apply hfalse
          rw [← hs, heq, honestRound_sum]
        have hdeg : bad.natDegree ≤ d 0 :=
          (Polynomial.natDegree_sub_le _ _).trans
            (max_le hd ((natDegree_honestRound g).trans (hg 0)))
        let roots := Finset.univ.filter fun x : F => bad.eval x = 0
        have hroots : roots.card ≤ d 0 := by
          refine (Polynomial.card_le_degree_of_subset_roots (p := bad) ?_).trans hdeg
          intro x hx
          exact (Polynomial.mem_roots hne).mpr ((Finset.mem_filter.mp hx).2)
        let q := Fintype.card F
        rw [acceptingChallenges_card_eq_sum g d claim P hd hs]
        calc
          _ ≤ ∑ x : F, ((if bad.eval x = 0 then q ^ n else 0) +
              (∑ i : Fin n, d i.succ) * q ^ (n - 1)) := by
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases hx : bad.eval x = 0
            · simp only [hx, ↓reduceIte]
              exact (acceptingChallenges_card_le _ _ _ _).trans (Nat.le_add_right _ _)
            · simp only [hx, ↓reduceIte, zero_add]
              refine ih _ (Fin.tail d) (fun i => (degreeOf_restrictHead x g i).trans (hg i.succ)) _ _ ?_
              simpa [bad, Polynomial.eval_sub, sub_eq_zero, eval_honestRound] using hx
          _ = roots.card * q ^ n + q * ((∑ i : Fin n, d i.succ) * q ^ (n - 1)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter]
            simp [roots, q]
          _ ≤ d 0 * q ^ n + q * ((∑ i : Fin n, d i.succ) * q ^ (n - 1)) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hroots) _
          _ = (∑ i, d i) * q ^ ((n + 1) - 1) := by
            rw [Fin.sum_univ_succ]
            cases n with
            | zero => simp
            | succ n => simp only [Nat.succ_sub_one, pow_succ]; ring
      · simp [acceptingChallenges, sumcheckAccepts, hs]
    · simp [acceptingChallenges, sumcheckAccepts, hd]

theorem sumcheck_soundness (g : MvPolynomial (Fin n) F) (d : Fin n → ℕ)
    (hg : ∀ i, g.degreeOf i ≤ d i) (claim : F) (P : SumcheckProver F n)
    (hfalse : claim ≠ hypercubeSum g) :
    acceptanceProbability g d claim P ≤ ((∑ i, d i) : ℝ) / Fintype.card F := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hc := sumcheck_soundness_card g d hg claim P hfalse
  rw [acceptanceProbability]
  cases n with
  | zero =>
    have hz : (acceptingChallenges g d claim P).card = 0 := by simpa using hc
    simp [hz]
  | succ n =>
    simp only [Nat.succ_sub_one] at hc
    have hcast : ((acceptingChallenges g d claim P).card : ℝ) ≤
        ((∑ i, d i) : ℝ) * (Fintype.card F : ℝ) ^ n := by exact_mod_cast hc
    rw [pow_succ, ← div_div]
    apply div_le_div_of_nonneg_right _ hq.le
    exact (div_le_iff₀ (pow_pos hq _)).mpr hcast


end FiniteField
end
end RhoFloor.Track79
