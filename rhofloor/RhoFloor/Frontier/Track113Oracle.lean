module
public import RhoFloor.Frontier.Track113Thinning
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section
noncomputable section
namespace RhoFloor.Track113
open Real Finset Filter MeasureTheory
open scoped Classical ENNReal

def freeLength (n : ℕ) := 2*n+1
def codeLength (l : ℕ) := 5*l+1

theorem length_order (n l q : ℕ) (child : q ≤ l) :
    5*q < codeLength l ∧ (l < freeLength n → q < freeLength n) := by
  unfold codeLength; omega

-- A row descriptor consists of length and payload. The base data are
-- parameters of sat, which sees only shorter code rows.
abbrev Row := ℕ × ℕ
abbrev Table := Row → ℕ → Bool
abbrev Rule := Row → Table → Prop

def trim (l : ℕ) (t : Table) : Table :=
  fun r a => if codeLength r.1 ≤ l then t r a else false

def stage (addr : Row → ℕ) (sat : Rule) : ℕ → Table :=
  Nat.rec (motive := fun _ => Table) (fun _ _ => false)
    (fun _ t r a => decide (a = addr r ∧ sat r (trim r.1 t)))

def oracle (addr : Row → ℕ) (sat : Rule) : Table :=
  fun r => stage addr sat (r.1+1) r

theorem code_stable (addr : Row → ℕ) (sat : Rule) (n : ℕ) :
    ∀ r : Row, r.1 < n → stage addr sat n r = oracle addr sat r := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r h
    cases n with
    | zero => omega
    | succ n =>
      have e : trim r.1 (stage addr sat n) = trim r.1 (stage addr sat r.1) := by
        funext b a
        unfold trim
        split
        next h =>
          unfold codeLength at h
          rw [ih n (by omega) b (by omega),ih r.1 (by omega) b (by omega)]
        rfl
      funext a
      change decide (a = addr r ∧ sat r (trim r.1 (stage addr sat n))) =
        decide (a = addr r ∧ sat r (trim r.1 (stage addr sat r.1)))
      simp only [e]

theorem code_answer (addr : Row → ℕ) (sat : Rule) (r : Row) (a : ℕ) :
    oracle addr sat r a = true ↔ a = addr r ∧ sat r (trim r.1 (oracle addr sat)) := by
  have e : trim r.1 (stage addr sat r.1) = trim r.1 (oracle addr sat) := by
    funext b v
    unfold trim
    split
    next h => unfold codeLength at h; rw [code_stable _ _ _ _ (by omega : b.1 < r.1)]
    rfl
  change decide (a = addr r ∧ sat r (trim r.1 (stage addr sat r.1))) = true ↔ _
  simp only [decide_eq_true_eq,e]

theorem unique_address (addr : Row → ℕ) (sat : Rule) (r : Row)
    (bound : addr r < 2^(4*r.1)) :
    (∃! a : Fin (2^(4*r.1)), oracle addr sat r a = true) ↔ sat r (trim r.1 (oracle addr sat)) := by
  constructor
  · rintro ⟨a,h,_⟩
    exact ((code_answer ..).mp h).2
  intro h
  exact ⟨⟨addr r,bound⟩,(code_answer ..).mpr ⟨rfl,h⟩,
    fun a ha => Fin.ext ((code_answer ..).mp ha).1⟩

-- Characterize the entire conditional fiber, including all later answers.
theorem inactive_fiber (a b : Row → ℕ) (s : Rule) :
    oracle a s = oracle b s ↔ ∀ r, s r (trim r.1 (oracle a s)) → a r = b r := by
  constructor
  · intro eq r active
    have h := (code_answer a s r (a r)).mpr ⟨rfl,active⟩
    rw [eq,code_answer] at h
    exact h.1
  intro agree
  suffices ∀ n, ∀ r : Row, r.1 = n → oracle a s r = oracle b s r from
    funext fun r => this r.1 r rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r h
    have e : trim r.1 (oracle a s) = trim r.1 (oracle b s) := by
      funext t v
      unfold trim
      split
      next ht => unfold codeLength at ht; rw [ih t.1 (by omega) t rfl]
      rfl
    funext j
    apply Bool.eq_iff_iff.mpr
    rw [code_answer,code_answer,← e]
    by_cases act : s r (trim r.1 (oracle a s))
    · rw [agree r act]
    simp [act]

theorem expansion_budget (s : ℕ) (hs : 0 < s) (cost : ℕ → ℕ) (h : ℕ)
    (root : cost 0 ≤ s) (shrink : ∀ i, 5*cost (i+1) ≤ cost i) :
    4*(∑ i ∈ range h, cost i) ≤ 5*s ∧ (∑ i ∈ range h, cost i) < 2*s := by
  have t : 4*(∑ i ∈ range h, cost i) + 5*cost h ≤ 5*s := by
    induction h with
    | zero => simp; omega
    | succ h ih => rw [sum_range_succ]; have := shrink h; omega
  omega

-- A positive answer can require an entire proof tree. Negative address
-- matches do not expand. None means that the guessed path is rejected.
inductive Trace where
  | literal (value : Bool)
  | combine (gate : Bool → Bool → Bool) (left right : Trace)
  | query (matchesAddr listed : Bool) (child : Trace)

def truth : Trace → Bool
  | .literal b => b
  | .combine f l r => f (truth l) (truth r)
  | .query m _ t => m && truth t

def simulate : Trace → Option Bool
  | .literal b => some b
  | .combine f l r => do return f (← simulate l) (← simulate r)
  | .query m listed t =>
      if !m || listed then some false else if simulate t = some true then some true else none

def soundList : Trace → Prop
  | .literal _ => True
  | .combine _ l r => soundList l ∧ soundList r
  | .query _ listed t => (listed → truth t = false) ∧ soundList t

def coversMatches : Trace → Prop
  | .literal _ => True
  | .combine _ l r => coversMatches l ∧ coversMatches r
  | .query m listed t => m → (truth t = false → listed) ∧ (truth t → coversMatches t)

theorem abort_sound (t : Trace) (h : soundList t) :
    simulate t = none ∨ simulate t = some (truth t) := by
  induction t with
  | literal => exact .inr rfl
  | combine f l r a b =>
    rcases a h.1 with u|u <;> rcases b h.2 with v|v <;> simp [simulate,truth,u,v]
  | query m listed t ih =>
    obtain ⟨a,b⟩ := h
    cases m
    · simp [simulate,truth]
    cases listed
    · rcases ih b with u|u <;> cases v : truth t <;> simp [simulate,truth,u,v]
    simp [simulate,truth,a rfl]

theorem selected_complete (t : Trace) (h : soundList t) (ok : coversMatches t) :
    simulate t = some (truth t) := by
  induction t with
  | literal => rfl
  | combine f l r a b => simp [simulate,truth,a h.1 ok.1,b h.2 ok.2]
  | query m listed t ih =>
    cases m
    · simp [simulate,truth]
    cases v : truth t
    · simp [simulate,truth,v,(ok rfl).1 v]
    have no : listed = false := Bool.eq_false_iff.mpr fun e => by have := h.1 e; simp_all
    simp [simulate,truth,no,v,ih h.2 ((ok rfl).2 v)]

theorem abort_example : simulate (.query true false (.literal false)) = none ∧
    simulate (.query true true (.literal false)) = some false := by decide +kernel

-- Union over the choices of r different inactive rows, then descriptions.
def coincidence (n s M r : ℕ) : ℝ := 2^(s+1)*(2*(s:ℝ)*M)^r * (1/2:ℝ)^(4*(2*n+1)*r)

theorem coincidence_bound {D A : Type} [Fintype D] [Fintype A]
    (n s M : ℕ) (p : D → A → ℝ) (hd : Fintype.card D ≤ 2^(s+1))
    (ha : Fintype.card A ≤ (2*s*M)^(s^2))
    (independent : ∀ d a, p d a ≤ ((1/2:ℝ)^(4*(2*n+1)))^(s^2)) :
    ∑ d, ∑ a, p d a ≤ coincidence n s M (s^2) := by
  apply (sum_le_sum fun d _ => sum_le_sum fun a _ => independent d a).trans
  simp only [sum_const,card_univ,nsmul_eq_mul,coincidence,← pow_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.mul_le_mul hd ha

theorem coincidence_decay (n s : ℕ) (hn : 1 ≤ n) (hs : 2*n+1 ≤ s) (cap : s ≤ 2^n) :
    coincidence n s (2^n) (s^2) ≤ (1/2:ℝ)^n := by
  have a : (2:ℝ)*s*2^n ≤ (2:ℝ)^(1+n+n) := by
    rw [pow_add,pow_add,pow_one]; gcongr; exact_mod_cast cap
  unfold coincidence
  push_cast
  rw [one_div,inv_pow,inv_pow,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a (s^2)) (by positivity)) (by positivity))
  rw [← pow_mul,← pow_add,← pow_add,one_mul]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith [Nat.mul_le_mul_right (s^2) (show 1+n+n+1 ≤ 4*(2*n+1) by omega)]

-- The r coordinates are distinct inactive rows after exposing the table.
abbrev Addresses {r : ℕ} (length : Fin r → ℕ) :=
  (i : Fin r) → Fin (2^(4*length i))

def matchMass {r : ℕ} (length : Fin r → ℕ) (target : Addresses length) : ℝ :=
  ∑ a : Addresses length, ∏ i, if a i = target i then 1/(2:ℝ)^(4*length i) else 0

theorem uniform_matches {r : ℕ} (n : ℕ) (length : Fin r → ℕ) (long : ∀ i, 2*n+1 ≤ length i)
    (target : Addresses length) :
    matchMass length target ≤ ((1/2:ℝ)^(4*(2*n+1)))^r := by
  let f := fun i (a : Fin (2^(4*length i))) =>
    if a = target i then 1/(2:ℝ)^(4*length i) else 0
  change ∑ a : Addresses length, ∏ i, f i (a i) ≤ _
  rw [← Fintype.prod_sum f]
  simp only [f,sum_ite_eq',mem_univ,ite_true]
  have h (i : Fin r) : 1/(2:ℝ)^(4*length i) ≤ (1/2:ℝ)^(4*(2*n+1)) := by
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (long i)))
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s := univ) (fun i _ => by positivity : ∀ i ∈ univ, (0:ℝ) ≤ 1/2^(4*length i))
      (fun i _ => h i)

-- Each candidate list is a sequence of query slots. Impossible lists
-- contribute zero. Duplicate rows are discarded before this union.
theorem first_exposure {D A : Type} [Fintype D] [Fintype A] (n s M : ℕ)
    (hd : Fintype.card D ≤ 2^(s+1)) (ha : Fintype.card A ≤ (2*s*M)^(s^2))
    (length : D → A → Fin (s^2) → ℕ)
    (long : ∀ d a i, 2*n+1 ≤ length d a i)
    (target : ∀ d a, Addresses (length d a))
    (risk : ℝ) (cover : risk ≤ ∑ d, ∑ a, matchMass (length d a) (target d a)) :
    risk ≤ coincidence n s M (s^2) :=
  cover.trans (coincidence_bound _ _ _ _ hd ha
    fun d a => uniform_matches _ _ (long d a) (target d a))

end RhoFloor.Track113
