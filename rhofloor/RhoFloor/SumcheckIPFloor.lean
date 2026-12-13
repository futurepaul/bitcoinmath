module

public import RhoFloor.AlgebrizationBarrier
public import RhoFloor.Depth3SignedCNF
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

/-!
# Sum-check, degree reduction, and secp256k1 curve sums

The LFKN verifier processes one variable per round. Soundness counts complete challenge
vectors, with the prover allowed to depend on the preceding challenges. The Shamir
linearization section proves the Boolean agreement and degree bounds used in quantified
Boolean formula arithmetization.
-/

@[expose] public section

namespace RhoFloor.SumcheckIPFloor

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
def sumcheckAccepts : {n : ℕ} → MvPolynomial (Fin n) F → ℕ → F →
    SumcheckProver F n → (Fin n → F) → Prop
  | 0, g, _, claim, _, _ => claim = MvPolynomial.eval Fin.elim0 g
  | _n + 1, g, d, claim, P, r =>
      P.first.natDegree ≤ d ∧ P.first.eval 0 + P.first.eval 1 = claim ∧
        sumcheckAccepts (restrictHead (r 0) g) d (P.first.eval (r 0))
          (P.tail (r 0)) (Fin.tail r)

instance [DecidableEq F] {g : MvPolynomial (Fin n) F} {d : ℕ} {claim : F}
    {P : SumcheckProver F n} {r : Fin n → F} :
    Decidable (sumcheckAccepts g d claim P r) := by
  induction n generalizing claim with
  | zero =>
    unfold sumcheckAccepts
    infer_instance
  | succ n ih =>
    unfold sumcheckAccepts
    letI := ih (g := restrictHead (r 0) g) (P := P.tail (r 0)) (r := Fin.tail r)
      (claim := P.first.eval (r 0))
    infer_instance

theorem sumcheck_completeness (g : MvPolynomial (Fin n) F) (d : ℕ)
    (hg : ∀ i, g.degreeOf i ≤ d) (r : Fin n → F) :
    sumcheckAccepts g d (hypercubeSum g) (honestSumcheckProver g) r := by
  induction n with
  | zero => exact hypercubeSum_zero g
  | succ n ih =>
    rw [sumcheckAccepts, honest_first, honest_tail, honestRound_sum, eval_honestRound]
    exact ⟨(natDegree_honestRound g).trans (hg 0), rfl,
      ih _ (fun i => (degreeOf_restrictHead _ _ i).trans (hg i.succ)) _⟩

section FiniteField

variable [Fintype F] [DecidableEq F]

/-- Complete challenge vectors that lead to verifier acceptance. -/
def acceptingChallenges (g : MvPolynomial (Fin n) F) (d : ℕ) (claim : F)
    (P : SumcheckProver F n) : Finset (Fin n → F) :=
  Finset.univ.filter (sumcheckAccepts g d claim P)

/-- Acceptance probability for independent uniform challenges. -/
def acceptanceProbability (g : MvPolynomial (Fin n) F) (d : ℕ) (claim : F)
    (P : SumcheckProver F n) : ℝ :=
  (acceptingChallenges g d claim P).card / (Fintype.card F : ℝ) ^ n

theorem sumcheck_completeness_card (g : MvPolynomial (Fin n) F) (d : ℕ)
    (hg : ∀ i, g.degreeOf i ≤ d) :
    (acceptingChallenges g d (hypercubeSum g) (honestSumcheckProver g)).card =
      (Fintype.card F) ^ n := by
  simp [acceptingChallenges, sumcheck_completeness g d hg]

theorem sumcheck_completeness_probability (g : MvPolynomial (Fin n) F) (d : ℕ)
    (hg : ∀ i, g.degreeOf i ≤ d) :
    acceptanceProbability g d (hypercubeSum g) (honestSumcheckProver g) = 1 := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [acceptanceProbability, sumcheck_completeness_card g d hg, Nat.cast_pow,
    div_self (pow_ne_zero _ hq)]

private theorem acceptingChallenges_card_le (g : MvPolynomial (Fin n) F) (d : ℕ)
    (claim : F) (P : SumcheckProver F n) :
    (acceptingChallenges g d claim P).card ≤ Fintype.card F ^ n := by
  simpa [Fintype.card_fun, acceptingChallenges] using
    Finset.card_filter_le (s := (Finset.univ : Finset (Fin n → F)))
      (p := sumcheckAccepts g d claim P)

private theorem acceptingChallenges_card_eq_sum (g : MvPolynomial (Fin (n + 1)) F)
    (d : ℕ) (claim : F) (P : SumcheckProver F (n + 1))
    (hd : P.first.natDegree ≤ d) (hs : P.first.eval 0 + P.first.eval 1 = claim) :
    (acceptingChallenges g d claim P).card =
      ∑ x : F, (acceptingChallenges (restrictHead x g) d (P.first.eval x) (P.tail x)).card := by
  simp only [acceptingChallenges, Finset.card_filter]
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => F)
    (fun xr => if sumcheckAccepts g d claim P (Fin.cons xr.1 xr.2) then 1 else 0)
    (fun r => if sumcheckAccepts g d claim P r then 1 else 0) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp [sumcheckAccepts, hd, hs]

/-- Exact counting form of adaptive sum-check soundness. -/
theorem sumcheck_soundness_card (g : MvPolynomial (Fin n) F) (d : ℕ)
    (hg : ∀ i, g.degreeOf i ≤ d) (claim : F) (P : SumcheckProver F n)
    (hfalse : claim ≠ hypercubeSum g) :
    (acceptingChallenges g d claim P).card ≤ n * d * (Fintype.card F) ^ (n - 1) := by
  induction n generalizing claim with
  | zero =>
    simp [acceptingChallenges, sumcheckAccepts, ← hypercubeSum_zero g, hfalse]
  | succ n ih =>
    by_cases hd : P.first.natDegree ≤ d
    · by_cases hs : P.first.eval 0 + P.first.eval 1 = claim
      · let bad := P.first - honestRound g
        have hne : bad ≠ 0 := by
          intro h
          have heq := sub_eq_zero.mp h
          apply hfalse
          rw [← hs, heq, honestRound_sum]
        have hdeg : bad.natDegree ≤ d :=
          (Polynomial.natDegree_sub_le _ _).trans
            (max_le hd ((natDegree_honestRound g).trans (hg 0)))
        let roots := Finset.univ.filter fun x : F => bad.eval x = 0
        have hroots : roots.card ≤ d := by
          refine (Polynomial.card_le_degree_of_subset_roots (p := bad) ?_).trans hdeg
          intro x hx
          exact (Polynomial.mem_roots hne).mpr ((Finset.mem_filter.mp hx).2)
        let q := Fintype.card F
        rw [acceptingChallenges_card_eq_sum g d claim P hd hs]
        calc
          _ ≤ ∑ x : F, ((if bad.eval x = 0 then q ^ n else 0) +
              n * d * q ^ (n - 1)) := by
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases hx : bad.eval x = 0
            · simp only [hx, ↓reduceIte]
              exact (acceptingChallenges_card_le _ _ _ _).trans (Nat.le_add_right _ _)
            · simp only [hx, ↓reduceIte, zero_add]
              refine ih _ (fun i => (degreeOf_restrictHead x g i).trans (hg i.succ)) _ _ ?_
              simpa [bad, Polynomial.eval_sub, sub_eq_zero, eval_honestRound] using hx
          _ = roots.card * q ^ n + q * (n * d * q ^ (n - 1)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter]
            simp [roots, q]
          _ ≤ d * q ^ n + q * (n * d * q ^ (n - 1)) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hroots) _
          _ = (n + 1) * d * q ^ ((n + 1) - 1) := by
            cases n with
            | zero => simp
            | succ n => simp only [Nat.succ_sub_one, pow_succ]; ring
      · simp [acceptingChallenges, sumcheckAccepts, hs]
    · simp [acceptingChallenges, sumcheckAccepts, hd]

theorem sumcheck_soundness (g : MvPolynomial (Fin n) F) (d : ℕ)
    (hg : ∀ i, g.degreeOf i ≤ d) (claim : F) (P : SumcheckProver F n)
    (hfalse : claim ≠ hypercubeSum g) :
    acceptanceProbability g d claim P ≤ (n * d : ℝ) / Fintype.card F := by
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
        ((n + 1 : ℕ) : ℝ) * d * (Fintype.card F : ℝ) ^ n := by exact_mod_cast hc
    rw [pow_succ, ← div_div]
    apply div_le_div_of_nonneg_right _ hq.le
    exact (div_le_iff₀ (pow_pos hq _)).mpr hcast


end FiniteField

/-! ## CNF arithmetization -/

open Depth3SignedCNF (Clause CNF)

def clauseFactor (c : Clause (Fin n)) (i : Fin n) : MvPolynomial (Fin n) F :=
  if (i, true) ∈ c then
    if (i, false) ∈ c then 0 else 1 - X i
  else if (i, false) ∈ c then X i else 1

/-- A clause is one minus the product of its per-variable falsity factors.
A variable occurring with both signs contributes a zero factor. -/
def arithClause (c : Clause (Fin n)) : MvPolynomial (Fin n) F :=
  1 - ∏ i : Fin n, clauseFactor c i

/-- The product of the clause indicators. -/
def arithCNF (φ : CNF (Fin n)) : MvPolynomial (Fin n) F :=
  (φ.map arithClause).prod

private theorem degreeOf_one_sub_le (i : Fin n) (g : MvPolynomial (Fin n) F) :
    (1 - g).degreeOf i ≤ g.degreeOf i := by
  simpa using (degreeOf_sub_le i 1 g)

private theorem eval_clauseFactor (c : Clause (Fin n)) (b : Fin n → Bool) (i : Fin n) :
    MvPolynomial.eval (boolPoint b) (clauseFactor c i) =
      if (i, b i) ∈ c then (0 : F) else 1 := by
  by_cases ht : (i, true) ∈ c <;> by_cases hf : (i, false) ∈ c <;>
    cases hb : b i <;> simp [clauseFactor, boolPoint, ht, hf, hb]

theorem arithClause_eval_bool (c : Clause (Fin n)) (b : Fin n → Bool) :
    MvPolynomial.eval (boolPoint b) (arithClause c) = if c.eval b then (1 : F) else 0 := by
  rw [arithClause, map_sub, map_one, map_prod]
  simp_rw [eval_clauseFactor]
  by_cases h : c.eval b = true
  · obtain ⟨⟨i, s⟩, hm, hb⟩ := (Clause.eval_eq_true c b).mp h
    change b i = s at hb
    rw [← hb] at hm
    have hp : (∏ j : Fin n, if (j, b j) ∈ c then (0 : F) else 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hm])
    rw [hp]
    simp [h]
  · have hm (i : Fin n) : (i, b i) ∉ c :=
      fun hi => h ((Clause.eval_eq_true c b).mpr ⟨(i, b i), hi, rfl⟩)
    simp [hm, h]

theorem arithCNF_eval_bool (φ : CNF (Fin n)) (b : Fin n → Bool) :
    MvPolynomial.eval (boolPoint b) (arithCNF φ) = if φ.eval b then (1 : F) else 0 := by
  induction φ with
  | nil => simp [arithCNF]
  | cons c φ ih =>
    change MvPolynomial.eval (boolPoint b) (arithClause c * arithCNF φ) = _
    rw [map_mul, arithClause_eval_bool, ih, CNF.eval_cons]
    cases c.eval b <;> cases CNF.eval φ b <;> simp

theorem arithClause_degreeOf_le (c : Clause (Fin n)) (i : Fin n) :
    (arithClause (F := F) c).degreeOf i ≤ 1 := by
  refine (degreeOf_one_sub_le i _).trans ((degreeOf_prod_le i _ _).trans ?_)
  calc
    _ ≤ ∑ j : Fin n, if i = j then 1 else 0 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hx := degreeOf_X (R := F) i j
      by_cases ht : (j, true) ∈ c <;> by_cases hf : (j, false) ∈ c <;>
        simp only [clauseFactor, ht, hf, ite_true, ite_false]
      · simp
      · exact (degreeOf_one_sub_le i _).trans hx.le
      · exact hx.le
      · simp
    _ = 1 := by simp

theorem arithCNF_degreeOf_le (φ : CNF (Fin n)) (i : Fin n) :
    (arithCNF (F := F) φ).degreeOf i ≤ φ.length := by
  induction φ with
  | nil => simp [arithCNF]
  | cons c φ ih =>
    change (arithClause c * arithCNF φ : MvPolynomial (Fin n) F).degreeOf i ≤ φ.length + 1
    exact (degreeOf_mul_le _ _ _).trans (by simpa [Nat.add_comm] using
      (Nat.add_le_add (arithClause_degreeOf_le (F := F) c i) ih))

/-- Number of inputs at which a Boolean predicate is true. -/
def trueCount (f : (Fin n → Bool) → Bool) : ℕ :=
  (Finset.univ.filter (fun b => f b = true)).card

def satisfyingCount (φ : CNF (Fin n)) : ℕ := trueCount φ.eval

private theorem sum_bool_indicator (f : (Fin n → Bool) → Bool) :
    (∑ b, if f b then (1 : F) else 0) = (trueCount f : F) := by
  exact Finset.sum_boole (fun b => f b = true) Finset.univ

theorem hypercubeSum_arithCNF (φ : CNF (Fin n)) :
    hypercubeSum (arithCNF (F := F) φ) = (satisfyingCount φ : F) := by
  simp only [hypercubeSum, arithCNF_eval_bool]
  exact sum_bool_indicator φ.eval

private theorem trueCount_le (f : (Fin n → Bool) → Bool) : trueCount f ≤ 2 ^ n := by
  simpa [trueCount, Fintype.card_fun] using
    Finset.card_filter_le (s := (Finset.univ : Finset (Fin n → Bool))) (p := fun b => f b = true)

private theorem natCast_ne_of_lt {q a b : ℕ} (ha : a < q) (hb : b < q) (hne : a ≠ b) :
    (a : ZMod q) ≠ (b : ZMod q) := by
  rw [ne_eq, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact hne

theorem sharpSAT_sumcheck_completeness {q : ℕ} [Fact q.Prime] (φ : CNF (Fin n)) :
    acceptanceProbability (arithCNF (F := ZMod q) φ) φ.length (satisfyingCount φ : ZMod q)
      (honestSumcheckProver (arithCNF φ)) = 1 := by
  rw [← hypercubeSum_arithCNF]
  exact sumcheck_completeness_probability _ _ (arithCNF_degreeOf_le φ)

theorem sharpSAT_sumcheck_soundness {q : ℕ} [Fact q.Prime] (φ : CNF (Fin n))
    (hq : 2 ^ n < q) (claim : ℕ) (hclaim : claim < q) (hne : claim ≠ satisfyingCount φ)
    (P : SumcheckProver (ZMod q) n) :
    acceptanceProbability (arithCNF φ) φ.length (claim : ZMod q) P ≤
      (n * φ.length : ℝ) / q := by
  have hf : (claim : ZMod q) ≠ hypercubeSum (arithCNF φ) := by
    rw [hypercubeSum_arithCNF]
    exact natCast_ne_of_lt hclaim ((trueCount_le φ.eval).trans_lt hq) hne
  simpa only [ZMod.card] using
    sumcheck_soundness (arithCNF φ) φ.length (arithCNF_degreeOf_le φ) _ P hf


/-- The probability of accepting an integer submission. The verifier checks its
range before interpreting it as a field element. -/
def sharpSATAcceptanceProbability {q : ℕ} [Fact q.Prime] (φ : CNF (Fin n))
    (claim : ℕ) (P : SumcheckProver (ZMod q) n) : ℝ :=
  if claim < q then acceptanceProbability (arithCNF φ) φ.length (claim : ZMod q) P else 0

theorem sharpSAT_integer_sumcheck_completeness {q : ℕ} [Fact q.Prime] (φ : CNF (Fin n))
    (hq : 2 ^ n < q) :
    sharpSATAcceptanceProbability φ (satisfyingCount φ)
      (honestSumcheckProver (arithCNF (F := ZMod q) φ)) = 1 := by
  have hclaim : satisfyingCount φ < q := (trueCount_le φ.eval).trans_lt hq
  simp [sharpSATAcceptanceProbability, hclaim, sharpSAT_sumcheck_completeness]

theorem sharpSAT_integer_sumcheck_soundness {q : ℕ} [Fact q.Prime] (φ : CNF (Fin n))
    (hq : 2 ^ n < q) (claim : ℕ) (hne : claim ≠ satisfyingCount φ)
    (P : SumcheckProver (ZMod q) n) :
    sharpSATAcceptanceProbability φ claim P ≤ (n * φ.length : ℝ) / q := by
  unfold sharpSATAcceptanceProbability
  split
  · exact sharpSAT_sumcheck_soundness φ hq claim ‹claim < q› hne P
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-! ## Shamir's degree reduction -/

/-- Set one variable to a field constant, keeping the variable index type. -/
def restrictAt (i : Fin n) (x : F) (g : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  aeval (Function.update X i (C x)) g

theorem eval_restrictAt (i : Fin n) (x : F) (g : MvPolynomial (Fin n) F) (r : Fin n → F) :
    MvPolynomial.eval r (restrictAt i x g) =
      MvPolynomial.eval (Function.update r i x) g := by
  rw [restrictAt, map_aeval]
  change eval₂Hom ((MvPolynomial.eval r).comp C) _ g = _
  rw [show (MvPolynomial.eval r).comp (C : F →+* MvPolynomial (Fin n) F) = RingHom.id F by
    ext a
    simp]
  congr 2
  funext j
  by_cases h : j = i <;> simp [h]

theorem restrictAt_degreeOf_le (i j : Fin n) (x : F) (g : MvPolynomial (Fin n) F) :
    (restrictAt i x g).degreeOf j ≤ if j = i then 0 else g.degreeOf j := by
  let σ := Function.update (X : Fin n → MvPolynomial (Fin n) F) i (C x)
  change (aeval σ g).degreeOf j ≤ _
  conv_lhs => rw [g.as_sum]
  rw [map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le j _ _).trans ?_)
  have hterm (k : Fin n) :
      (σ k ^ m k).degreeOf j ≤ if j = k ∧ j ≠ i then m j else 0 := by
    refine (degreeOf_pow_le _ _ _).trans ?_
    by_cases hk : k = i
    · subst k
      simp [σ]
    · simp only [σ, Function.update_of_ne hk, degreeOf_X]
      by_cases hj : j = k
      · subst j
        simp [hk]
      · simp [hj]
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  by_cases h : j = i
  · simp [h]
  · simpa [h] using monomial_le_degreeOf j hm

/-- Replace a polynomial by its affine interpolation in variable `i`. -/
def linearize (i : Fin n) (g : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  (1 - X i) * restrictAt i 0 g + X i * restrictAt i 1 g

theorem linearize_eval_bool (i : Fin n) (g : MvPolynomial (Fin n) F) (b : Fin n → Bool) :
    MvPolynomial.eval (boolPoint b) (linearize i g) = MvPolynomial.eval (boolPoint b) g := by
  rw [linearize, map_add, map_mul, map_mul, map_sub, map_one, eval_X,
    eval_restrictAt, eval_restrictAt]
  have hup : Function.update (boolPoint (F := F) b) i (boolPoint b i) = boolPoint b :=
    Function.update_eq_self _ _
  cases h : b i
  · simpa [boolPoint, h] using congrArg (fun v => MvPolynomial.eval v g) hup
  · simpa [boolPoint, h] using congrArg (fun v => MvPolynomial.eval v g) hup

theorem linearize_degreeOf_self_le_one (i : Fin n) (g : MvPolynomial (Fin n) F) :
    (linearize i g).degreeOf i ≤ 1 := by
  have hr (x : F) : (restrictAt i x g).degreeOf i = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using restrictAt_degreeOf_le i i x g)
  refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le _ _ _).trans (by simpa [hr] using degreeOf_one_sub_le i (X i : MvPolynomial (Fin n) F))
  · exact (degreeOf_mul_le _ _ _).trans (by simp [hr])

theorem linearize_degreeOf_other_le (i j : Fin n) (g : MvPolynomial (Fin n) F) (h : j ≠ i) :
    (linearize i g).degreeOf j ≤ g.degreeOf j := by
  have hx : (X i : MvPolynomial (Fin n) F).degreeOf j = 0 := degreeOf_X_of_ne h
  have hr (x : F) : (restrictAt i x g).degreeOf j ≤ g.degreeOf j := by
    simpa [h] using restrictAt_degreeOf_le i j x g
  refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le _ _ _).trans ?_
    exact (Nat.add_le_add ((degreeOf_one_sub_le j _).trans hx.le) (hr 0)).trans_eq (zero_add _)
  · exact (degreeOf_mul_le _ _ _).trans (by simpa [hx] using hr 1)

/-- Apply degree reduction once to each variable. -/
def linearizeAll (g : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  (List.finRange n).foldr linearize g

private theorem linearize_fold_eval (is : List (Fin n)) (g : MvPolynomial (Fin n) F)
    (b : Fin n → Bool) :
    MvPolynomial.eval (boolPoint b) (is.foldr linearize g) = MvPolynomial.eval (boolPoint b) g := by
  induction is with
  | nil => rfl
  | cons i is ih => exact (linearize_eval_bool i _ b).trans ih

theorem linearizeAll_eval_bool (g : MvPolynomial (Fin n) F) (b : Fin n → Bool) :
    MvPolynomial.eval (boolPoint b) (linearizeAll g) = MvPolynomial.eval (boolPoint b) g :=
  linearize_fold_eval _ g b

private theorem linearize_fold_degree (is : List (Fin n)) (g : MvPolynomial (Fin n) F)
    (i : Fin n) (hi : i ∈ is) : (is.foldr linearize g).degreeOf i ≤ 1 := by
  induction is with
  | nil => simp at hi
  | cons j is ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact linearize_degreeOf_self_le_one i _
    · by_cases h : i = j
      · subst j
        exact linearize_degreeOf_self_le_one i _
      · exact (linearize_degreeOf_other_le j i _ h).trans (ih hi)

theorem linearizeAll_multilinear (g : MvPolynomial (Fin n) F) (i : Fin n) :
    (linearizeAll g).degreeOf i ≤ 1 :=
  linearize_fold_degree _ g i (List.mem_finRange i)

private theorem multilinear_eq_zero (g : MvPolynomial (Fin n) F) (hd : ∀ i, g.degreeOf i ≤ 1)
    (he : ∀ b : Fin n → Bool, MvPolynomial.eval (boolPoint b) g = 0) : g = 0 := by
  induction n with
  | zero =>
    have h : MvPolynomial.eval (Fin.elim0 : Fin 0 → F) g = 0 := by
      rw [← show boolPoint (F := F) (Fin.elim0 : Fin 0 → Bool) = Fin.elim0 from Subsingleton.elim _ _]
      exact he _
    have hzero : (Fin.elim0 : Fin 0 → F) = 0 := Subsingleton.elim _ _
    rw [hzero, eval_zero, constantCoeff_eq] at h
    exact (MvPolynomial.isEmptyAlgEquiv F (Fin 0)).injective (by simpa using h)
  | succ n ih =>
    have hz (b : Bool) : restrictHead (if b then 1 else 0) g = 0 := by
      apply ih _ (fun i => (degreeOf_restrictHead _ g i).trans (hd i.succ))
      intro r
      rw [eval_restrictHead, ← boolPoint_cons]
      exact he _
    let p := finSuccEquiv F n g
    have hp : p.natDegree ≤ 1 := (natDegree_finSuccEquiv g).trans_le (hd 0)
    have hp0 : p.eval 0 = 0 := by simpa [restrictHead] using hz false
    have hp1 : p.eval 1 = 0 := by simpa [restrictHead] using hz true
    let c₀ := p.coeff 0
    let c₁ := p.coeff 1
    have hform : p = Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ :=
      Polynomial.eq_X_add_C_of_natDegree_le_one hp
    have hc₀ : c₀ = 0 := by simpa [hform] using hp0
    have hc₁ : c₁ = 0 := by simpa [hform, hc₀] using hp1
    apply (finSuccEquiv F n).injective
    change p = _
    simp [hform, hc₀, hc₁]

theorem linearizeAll_unique (g h : MvPolynomial (Fin n) F) (hd : ∀ i, h.degreeOf i ≤ 1)
    (he : ∀ b : Fin n → Bool, MvPolynomial.eval (boolPoint b) h =
      MvPolynomial.eval (boolPoint b) g) : h = linearizeAll g := by
  apply sub_eq_zero.mp
  apply multilinear_eq_zero
  · exact fun i => (degreeOf_sub_le _ _ _).trans (max_le (hd i) (linearizeAll_multilinear g i))
  · intro b
    rw [map_sub, linearizeAll_eval_bool, he, sub_self]

/-- The universal quantifier is multiplication of the two restrictions. -/
def qbfForallProduct (i : Fin n) (g : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  restrictAt i 0 g * restrictAt i 1 g

def qbfForallStep (i : Fin n) (g : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  linearizeAll (qbfForallProduct i g)

theorem qbfForallProduct_degreeOf_le_two (i j : Fin n) (g : MvPolynomial (Fin n) F)
    (hd : ∀ j, g.degreeOf j ≤ 1) : (qbfForallProduct i g).degreeOf j ≤ 2 := by
  have hr (x : F) : (restrictAt i x g).degreeOf j ≤ 1 :=
    (restrictAt_degreeOf_le i j x g).trans (by split <;> simp [hd])
  exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add (hr 0) (hr 1))

theorem qbfForallStep_degreeOf_le_one (i j : Fin n) (g : MvPolynomial (Fin n) F) :
    (qbfForallStep i g).degreeOf j ≤ 1 :=
  linearizeAll_multilinear _ j

theorem qbfForallStep_eval_bool (i : Fin n) (g : MvPolynomial (Fin n) F) (b : Fin n → Bool) :
    MvPolynomial.eval (boolPoint b) (qbfForallStep i g) =
      MvPolynomial.eval (boolPoint (Function.update b i false)) g *
      MvPolynomial.eval (boolPoint (Function.update b i true)) g := by
  rw [qbfForallStep, linearizeAll_eval_bool, qbfForallProduct, map_mul,
    eval_restrictAt, eval_restrictAt]
  have hup (v : Bool) :
      Function.update (boolPoint (F := F) b) i (if v then 1 else 0) =
        boolPoint (Function.update b i v) := by
    funext j
    by_cases h : j = i <;> simp [boolPoint, h]
  exact congrArg₂ (· * ·) (congrArg (fun r => MvPolynomial.eval r g) (hup false))
    (congrArg (fun r => MvPolynomial.eval r g) (hup true))


/-! ## Multilinear extensions and Bitcoin's field -/

open AlgebrizationBarrier (multilinearExt)

theorem multilinearExt_degreeOf_le_one (q : ℕ) (f : (Fin n → Bool) → Bool) (i : Fin n) :
    (multilinearExt q f).degreeOf i ≤ 1 :=
  AlgebrizationBarrier.multilinearExt_degreeOf_le q f i

theorem linearizeAll_eq_multilinearExt {q : ℕ} [Fact q.Prime]
    (g : MvPolynomial (Fin n) (ZMod q)) (f : (Fin n → Bool) → Bool)
    (h : ∀ b, MvPolynomial.eval (boolPoint b) g = if f b then 1 else 0) :
    linearizeAll g = multilinearExt q f :=
  AlgebrizationBarrier.multilinearExt_unique q f _ (linearizeAll_multilinear g)
    (fun b => (linearizeAll_eval_bool g b).trans (h b))

theorem multilinearExt_hypercubeSum {q : ℕ} [Fact q.Prime] (f : (Fin n → Bool) → Bool) :
    hypercubeSum (multilinearExt q f) = (trueCount f : ZMod q) := by
  rw [hypercubeSum, ← sum_bool_indicator (F := ZMod q) f]
  exact Finset.sum_congr rfl fun b _ => AlgebrizationBarrier.multilinearExt_eval_bool q f b

theorem multilinearExt_sumcheck_completeness {q : ℕ} [Fact q.Prime] (f : (Fin n → Bool) → Bool) :
    acceptanceProbability (multilinearExt q f) 1 (trueCount f : ZMod q)
      (honestSumcheckProver (multilinearExt q f)) = 1 := by
  rw [← multilinearExt_hypercubeSum]
  exact sumcheck_completeness_probability _ _ (multilinearExt_degreeOf_le_one q f)

theorem multilinearExt_sumcheck_soundness {q : ℕ} [Fact q.Prime] (f : (Fin n → Bool) → Bool)
    (claim : ZMod q) (P : SumcheckProver (ZMod q) n) (hne : claim ≠ (trueCount f : ZMod q)) :
    acceptanceProbability (multilinearExt q f) 1 claim P ≤ (n : ℝ) / q := by
  have hfalse : claim ≠ hypercubeSum (multilinearExt q f) := by
    rwa [multilinearExt_hypercubeSum]
  simpa only [Nat.cast_one, mul_one, ZMod.card] using
    sumcheck_soundness _ _ (multilinearExt_degreeOf_le_one q f) claim P hfalse

/-- A field claim distinguishes all possible integer counts when the modulus exceeds the
cube size and the submitted integer is a canonical residue. -/
theorem multilinearExt_sumcheck_soundness_nat {q : ℕ} [Fact q.Prime]
    (f : (Fin n → Bool) → Bool) (hq : 2 ^ n < q)
    (claim : ℕ) (hclaim : claim < q) (hne : claim ≠ trueCount f) (P : SumcheckProver (ZMod q) n) :
    acceptanceProbability (multilinearExt q f) 1 (claim : ZMod q) P ≤ (n : ℝ) / q :=
  multilinearExt_sumcheck_soundness f _ P
    (natCast_ne_of_lt hclaim ((trueCount_le f).trans_lt hq) hne)

open Secp256k1 (p)

local instance : Fact p.Prime := ⟨Secp256k1.p_prime⟩

/-- The bound is for false field claims. For 256 Boolean variables, the full cube
has more points than the field has elements. -/
theorem secp256k1_multilinear_sumcheck_soundness_lt (f : (Fin 256 → Bool) → Bool)
    (claim : ZMod p) (P : SumcheckProver (ZMod p) 256) (hne : claim ≠ (trueCount f : ZMod p)) :
    acceptanceProbability (multilinearExt p f) 1 claim P ≤ (256 : ℝ) / p ∧
      (256 : ℝ) / p < 1 / 2 ^ (247 : ℕ) := by
  exact ⟨multilinearExt_sumcheck_soundness f claim P hne, by norm_num [Secp256k1.p]⟩

/-! ## Concrete secp256k1 residual polynomials -/

/-- The affine secp256k1 equation as a residual. -/
def secpCurvePoly : MvPolynomial (Fin 2) (ZMod p) :=
  X 1 ^ 2 - X 0 ^ 3 - C Secp256k1.curve.a₆

theorem secpCurvePoly_eval_eq_zero (r : Fin 2 → ZMod p) :
    MvPolynomial.eval r secpCurvePoly = 0 ↔ Secp256k1.affCurve.Equation (r 0) (r 1) := by
  simp only [secpCurvePoly, map_sub, map_pow, eval_X, eval_C, WeierstrassCurve.Affine.equation_iff]
  change r 1 ^ 2 - r 0 ^ 3 - 7 = 0 ↔
    r 1 ^ 2 + 0 * r 0 * r 1 + 0 * r 1 = r 0 ^ 3 + 0 * r 0 ^ 2 + 0 * r 0 + 7
  rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm (7 : ZMod p)]
  simp only [zero_mul, add_zero]

/-- The sum of the residuals for a batch of points. The first block of variables
holds the x-coordinates and the second holds the y-coordinates. -/
def secpBatchCurvePoly (m : ℕ) : MvPolynomial (Fin (m + m)) (ZMod p) :=
  ∑ i : Fin m, rename (![Fin.castAdd m i, Fin.natAdd m i] : Fin 2 → Fin (m + m)) secpCurvePoly

theorem secpBatchCurvePoly_eval {m : ℕ} (r : Fin (m + m) → ZMod p) :
    MvPolynomial.eval r (secpBatchCurvePoly m) =
      ∑ i : Fin m, (r (Fin.natAdd m i) ^ 2 - r (Fin.castAdd m i) ^ 3 - 7) := by
  simp [secpBatchCurvePoly, map_sum, secpCurvePoly, Secp256k1.curve]

def coordPoly (idx : Fin 256 → Fin n) : MvPolynomial (Fin n) (ZMod p) :=
  ∑ i : Fin 256, C ((2 : ZMod p) ^ i.val) * X (idx i)

/-- A little-endian 256-bit coordinate, interpreted in the Bitcoin field. -/
def secpXCoordPoly : MvPolynomial (Fin 256) (ZMod p) := coordPoly id

/-- The curve residual on two blocks of 256 bit variables. -/
def secpCurveBitPoly : MvPolynomial (Fin 512) (ZMod p) :=
  coordPoly (Fin.natAdd 256) ^ 2 - coordPoly (Fin.castAdd 256) ^ 3 - C Secp256k1.curve.a₆

private theorem eval_coordPoly (idx : Fin 256 → Fin n) (r : Fin n → ZMod p)
    (b : Fin 256 → Bool) (hr : ∀ i, r (idx i) = boolPoint b i) :
    MvPolynomial.eval r (coordPoly idx) = (CircuitDefs.decodeNat b : ZMod p) := by
  rw [coordPoly, map_sum, CircuitDefs.decodeNat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, eval_C, eval_X, hr]
  cases h : b i <;> simp [boolPoint, h]

theorem secpXCoordPoly_eval_bool (b : Fin 256 → Bool) :
    MvPolynomial.eval (boolPoint b) secpXCoordPoly = (CircuitDefs.decodeNat b : ZMod p) :=
  eval_coordPoly id _ b (fun _ => rfl)

theorem secpCurveBitPoly_eval_bool (xb yb : Fin 256 → Bool) :
    MvPolynomial.eval (boolPoint (Fin.addCases xb yb)) secpCurveBitPoly = 0 ↔
      CircuitDefs.decodeNat yb ^ 2 ≡ CircuitDefs.decodeNat xb ^ 3 + 7 [MOD p] := by
  have hx : ∀ i : Fin 256, boolPoint (F := ZMod p) (Fin.addCases xb yb) (Fin.castAdd 256 i) =
      boolPoint xb i := by intro i; simp [boolPoint]
  have hy : ∀ i : Fin 256, boolPoint (F := ZMod p) (Fin.addCases xb yb) (Fin.natAdd 256 i) =
      boolPoint yb i := by intro i; simp only [boolPoint, Fin.addCases_right]
  rw [secpCurveBitPoly, map_sub, map_sub, map_pow, map_pow, eval_C,
    eval_coordPoly _ _ xb hx, eval_coordPoly _ _ yb hy]
  change (CircuitDefs.decodeNat yb : ZMod p) ^ 2 - (CircuitDefs.decodeNat xb : ZMod p) ^ 3 - 7 = 0 ↔ _
  rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm, ← Nat.cast_pow, ← Nat.cast_pow,
    ← Nat.cast_ofNat (R := ZMod p) (n := 7), ← Nat.cast_add, ZMod.natCast_eq_natCast_iff]

private theorem degreeOf_coordPoly (idx : Fin 256 → Fin n) (j : Fin n) :
    (coordPoly idx).degreeOf j ≤ 1 := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  rw [degreeOf_X]
  split <;> decide

theorem secpCurveBitPoly_degreeOf_le_three (i : Fin 512) :
    secpCurveBitPoly.degreeOf i ≤ 3 := by
  have hpow (idx : Fin 256 → Fin 512) (k : ℕ) : ((coordPoly idx) ^ k).degreeOf i ≤ k :=
    (degreeOf_pow_le _ _ _).trans (by simpa using Nat.mul_le_mul_left k (degreeOf_coordPoly idx i))
  refine (degreeOf_sub_le i _ _).trans (max_le ?_ (by simp))
  exact (degreeOf_sub_le i _ _).trans (max_le ((hpow _ 2).trans (by decide)) (hpow _ 3))

theorem secp256k1_curve_sumcheck_completeness :
    acceptanceProbability secpCurveBitPoly 3 (hypercubeSum secpCurveBitPoly)
      (honestSumcheckProver secpCurveBitPoly) = 1 :=
  sumcheck_completeness_probability _ _ secpCurveBitPoly_degreeOf_le_three

/-- A bound for all polynomials with at most 512 variables and individual degree at most 3. -/
theorem secp256k1_sumcheck_soundness_le (g : MvPolynomial (Fin n) (ZMod p)) (hn : n ≤ 512)
    (hg : ∀ i, g.degreeOf i ≤ 3) (claim : ZMod p) (P : SumcheckProver (ZMod p) n)
    (hne : claim ≠ hypercubeSum g) :
    acceptanceProbability g 3 claim P ≤ (512 * 3 : ℝ) / p := by
  refine (sumcheck_soundness g 3 hg claim P hne).trans ?_
  rw [ZMod.card]
  have hn' : (n : ℝ) ≤ 512 := by exact_mod_cast hn
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn' (by norm_num)) (Nat.cast_nonneg _)

theorem secp256k1_curve_sumcheck_soundness_lt_2pow_neg245 (claim : ZMod p)
    (P : SumcheckProver (ZMod p) 512) (hne : claim ≠ hypercubeSum secpCurveBitPoly) :
    acceptanceProbability secpCurveBitPoly 3 claim P ≤ (512 * 3 : ℝ) / p ∧
      (512 * 3 : ℝ) / p < 1 / 2 ^ (245 : ℕ) :=
  ⟨secp256k1_sumcheck_soundness_le _ le_rfl secpCurveBitPoly_degreeOf_le_three claim P hne,
    by norm_num [Secp256k1.p]⟩

end
end RhoFloor.SumcheckIPFloor
