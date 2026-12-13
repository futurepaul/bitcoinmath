module

public import RhoFloor.CommunicationFloor
public import RhoFloor.MonotoneCircuitFloor

@[expose] public section

namespace RhoFloor.AndreevShrinkageFloor

open FormulaHittingFloor CommunicationFloor
open scoped BigOperators

/-! ### Restrictions -/

def restrictionSub {n : ℕ} (ρ : Fin n → Option Bool) (i : Fin n) :
    DeMorganFormula n :=
  (ρ i).elim (.var i) .const

/-- Substitute the fixed bits, fold constants, and push negations to literals. -/
def restrictFormula {n : ℕ} (ρ : Fin n → Option Bool) (p : DeMorganFormula n) :
    DeMorganFormula n :=
  DeMorganFormula.fromReduced ((p.subst (restrictionSub ρ)).reduce false)

@[simp] theorem restrictFormula_eval {n : ℕ} (ρ : Fin n → Option Bool)
    (p : DeMorganFormula n) (x : Cube n) :
    (restrictFormula ρ p).eval x = p.eval (fun i => (ρ i).getD (x i)) := by
  simp only [restrictFormula, DeMorganFormula.reduce_eval, Bool.false_xor,
    DeMorganFormula.eval_subst]
  congr 1
  funext i
  cases h : ρ i <;> simp [restrictionSub, h, DeMorganFormula.eval]

theorem restrictFormula_leafSize_le {n : ℕ} (ρ : Fin n → Option Bool) (p : DeMorganFormula n) :
    (restrictFormula ρ p).leafSize ≤ p.leafSize := by
  apply (DeMorganFormula.reduce_leafSize_le _ _).trans
  apply DeMorganFormula.leafSize_subst_le
  intro i
  cases h : ρ i <;> simp [restrictionSub, h]

/-- Fix one coordinate, leaving every other coordinate live. -/
def restrictSingle {n : ℕ} (i : Fin n) (b : Bool) (p : DeMorganFormula n) :
    DeMorganFormula n :=
  restrictFormula (fun j => if j = i then some b else none) p

open DeMorganFormula (LiteralTree)

private abbrev reducedSize {n : ℕ} (v : Sum Bool (LiteralTree n)) :=
  (DeMorganFormula.fromReduced v).leafSize

private def restrictTree {n : ℕ} (ρ : Fin n → Option Bool) :
    LiteralTree n → Bool → Sum Bool (LiteralTree n)
  | .lit b i, neg => (ρ i).elim (.inr (.lit (xor neg b) i)) (fun v => .inl (xor (xor neg b) v))
  | .and p q, neg => DeMorganFormula.reduceJoin neg (restrictTree ρ p neg) (restrictTree ρ q neg)
  | .or p q, neg => DeMorganFormula.reduceJoin (!neg) (restrictTree ρ p neg) (restrictTree ρ q neg)

private theorem restrictTree_eq {n : ℕ} (ρ : Fin n → Option Bool) (p : LiteralTree n) (b : Bool) :
    (p.toFormula.subst (restrictionSub ρ)).reduce b = restrictTree ρ p b := by
  induction p generalizing b with
  | lit a i => cases a <;> cases b <;> cases h : ρ i <;>
      simp [restrictionSub, h, LiteralTree.toFormula, DeMorganFormula.subst,
        DeMorganFormula.reduce, restrictTree]
  | and p q hp hq | or p q hp hq =>
    simp [LiteralTree.toFormula, DeMorganFormula.subst, DeMorganFormula.reduce, restrictTree, hp, hq]

private theorem lit_size {n : ℕ} (a : Bool) (i : Fin n) :
    (LiteralTree.lit a i).toFormula.leafSize = 1 := by
  cases a <;> simp [LiteralTree.toFormula]

private theorem tree_size_pos {n : ℕ} (p : LiteralTree n) : 0 < p.toFormula.leafSize := by
  induction p with
  | lit => simp [lit_size]
  | and p q hp hq | or p q hp hq =>
    simp only [LiteralTree.toFormula, DeMorganFormula.leafSize_and, DeMorganFormula.leafSize_or]
    omega

private def hits {n : ℕ} (i : Fin n) (p : LiteralTree n) : ℕ :=
  p.toFormula.occurrences {i}

private theorem lit_hits {n : ℕ} (a : Bool) (i j : Fin n) :
    hits i (LiteralTree.lit a j) = if j = i then 1 else 0 := by
  cases a <;> simp [hits, LiteralTree.toFormula, DeMorganFormula.occurrences]

private theorem join_size_le {n : ℕ} (o : Bool) (p q : Sum Bool (LiteralTree n)) :
    reducedSize (DeMorganFormula.reduceJoin o p q) ≤ reducedSize p + reducedSize q := by
  cases o <;> cases p <;> cases q <;>
    simp [DeMorganFormula.reduceJoin, reducedSize, DeMorganFormula.fromReduced,
      LiteralTree.toFormula] <;> split <;> simp_all

private def single {n : ℕ} (i : Fin n) (b : Bool) (j : Fin n) : Option Bool :=
  if j = i then some b else none

private abbrev restrictedTree {n : ℕ} (i : Fin n) (b : Bool) (p : LiteralTree n) :=
  restrictTree (single i b) p false

private theorem restrictedTree_size_add_hits_le {n : ℕ} (i : Fin n) (b : Bool) (p : LiteralTree n) :
    reducedSize (restrictedTree i b p) + hits i p ≤ p.toFormula.leafSize := by
  induction p with
  | lit a j =>
    by_cases h : j = i <;> simp [restrictTree, single, h, lit_hits, lit_size,
      reducedSize, DeMorganFormula.fromReduced]
  | and p q hp hq | or p q hp hq =>
    simp only [restrictTree, LiteralTree.toFormula, hits, DeMorganFormula.occurrences,
      DeMorganFormula.leafSize_and, DeMorganFormula.leafSize_or]
    first
    | change reducedSize (DeMorganFormula.reduceJoin false (restrictedTree i b p)
        (restrictedTree i b q)) + _ ≤ _
      have hj := join_size_le false (restrictedTree i b p) (restrictedTree i b q)
      unfold hits at hp hq
      omega
    | change reducedSize (DeMorganFormula.reduceJoin true (restrictedTree i b p)
        (restrictedTree i b q)) + _ ≤ _
      have hj := join_size_le true (restrictedTree i b p) (restrictedTree i b q)
      unfold hits at hp hq
      omega

private theorem restrictedTree_of_hits_zero {n : ℕ} (i : Fin n) (b : Bool) (p : LiteralTree n)
    (h : hits i p = 0) : restrictedTree i b p = .inr p := by
  induction p with
  | lit a j =>
    by_cases hj : j = i
    · simp [lit_hits, hj] at h
    · simp [restrictTree, single, hj]
  | and p q hp hq | or p q hp hq =>
    change hits i p + hits i q = 0 at h
    simp [restrictTree, hp (by omega), hq (by omega), DeMorganFormula.reduceJoin]

/-- At each binary gate, a literal's variable is absent from the other child. -/
def Separated {n : ℕ} : LiteralTree n → Prop
  | .lit _ _ => True
  | .and p q | .or p q =>
    Separated p ∧ Separated q ∧
      (∀ b i, p = .lit b i → q.toFormula.occurrences {i} = 0) ∧
      (∀ b i, q = .lit b i → p.toFormula.occurrences {i} = 0)

private theorem literal_join_drop {n : ℕ} (o left neg : Bool) (i : Fin n) (q : LiteralTree n)
    (hq : hits i q = 0) :
    let j (b : Bool) := if left then
        DeMorganFormula.reduceJoin o (restrictedTree i b (.lit neg i)) (restrictedTree i b q)
      else DeMorganFormula.reduceJoin o (restrictedTree i b q) (restrictedTree i b (.lit neg i))
    reducedSize (j false) + reducedSize (j true) + 3 ≤ 2 * (1 + q.toFormula.leafSize) := by
  have hp := tree_size_pos q
  dsimp only
  rw [restrictedTree_of_hits_zero i false q hq, restrictedTree_of_hits_zero i true q hq]
  cases o <;> cases left <;> cases neg <;>
    simp [restrictTree, single, DeMorganFormula.reduceJoin, reducedSize, DeMorganFormula.fromReduced] <;> omega

private theorem separated_drop {n : ℕ} (i : Fin n) (p : LiteralTree n) (hp : Separated p)
    (hn : ∀ a, p ≠ .lit a i) :
    reducedSize (restrictedTree i false p) + reducedSize (restrictedTree i true p) +
      3 * hits i p ≤ 2 * p.toFormula.leafSize := by
  induction p with
  | lit a j =>
    have hji : j ≠ i := fun h => hn a (h ▸ rfl)
    simp [restrictTree, single, hji, lit_hits, lit_size, reducedSize, DeMorganFormula.fromReduced]
  | and p q ihp ihq | or p q ihp ihq =>
    obtain ⟨hp, hq, hl, hr⟩ := hp
    have join_case (o : Bool) :
        let j b := DeMorganFormula.reduceJoin o (restrictedTree i b p) (restrictedTree i b q)
        reducedSize (j false) + reducedSize (j true) + 3 * (hits i p + hits i q) ≤
          2 * (p.toFormula.leafSize + q.toFormula.leafSize) := by
      by_cases hpi : ∃ a, p = .lit a i
      · obtain ⟨a, rfl⟩ := hpi
        have hz : hits i q = 0 := hl a i rfl
        simpa [lit_hits, lit_size, hz] using literal_join_drop o true a i q hz
      by_cases hqi : ∃ a, q = .lit a i
      · obtain ⟨a, rfl⟩ := hqi
        have hz : hits i p = 0 := hr a i rfl
        simpa [lit_hits, lit_size, hz, Nat.add_comm] using literal_join_drop o false a i p hz
      have h₁ := ihp hp (fun a ha => hpi ⟨a, ha⟩)
      have h₂ := ihq hq (fun a ha => hqi ⟨a, ha⟩)
      have h₃ := join_size_le o (restrictedTree i false p) (restrictedTree i false q)
      have h₄ := join_size_le o (restrictedTree i true p) (restrictedTree i true q)
      dsimp only
      omega
    first
    | exact join_case false
    | exact join_case true

private theorem sum_occurrences_single {n : ℕ} (S : Finset (Fin n)) (p : DeMorganFormula n) :
    ∑ i ∈ S, p.occurrences {i} = p.occurrences S := by
  classical
  induction p with
  | const => simp [DeMorganFormula.occurrences]
  | var i => simp [DeMorganFormula.occurrences]
  | not p ih => exact ih
  | and p q hp hq | or p q hp hq =>
    simp [DeMorganFormula.occurrences, Finset.sum_add_distrib, hp, hq]

/-- The unnormalized one-step bound. Each of the `2 * S.card` choices has equal weight. -/
theorem subbotovskaya_one_step {n : ℕ} (S : Finset (Fin n)) (p : LiteralTree n)
    (hp : Separated p) (hs : 2 ≤ p.toFormula.leafSize)
    (hlive : p.toFormula.occurrences S = p.toFormula.leafSize) :
    (∑ i ∈ S, ((restrictSingle i false p.toFormula).leafSize +
      (restrictSingle i true p.toFormula).leafSize)) + 3 * p.toFormula.leafSize ≤
      2 * S.card * p.toFormula.leafSize := by
  have hstep (i : Fin n) (b : Bool) :
      reducedSize (restrictedTree i b p) = (restrictSingle i b p.toFormula).leafSize := by
    rw [restrictSingle, restrictFormula, restrictTree_eq]
    rfl
  have h := Finset.sum_le_sum (s := S) fun i _ =>
    separated_drop i p hp (fun a he => by simp [he, lit_size] at hs)
  simp only [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, hits, sum_occurrences_single,
    hlive, Finset.sum_const, smul_eq_mul] at h
  simpa only [Finset.sum_add_distrib, Nat.mul_assoc, Nat.mul_left_comm 2 S.card] using h

def Minimal {n : ℕ} (p : DeMorganFormula n) : Prop :=
  ∀ q : DeMorganFormula n, (∀ x, q.eval x = p.eval x) → p.leafSize ≤ q.leafSize

private def joinFormula {n : ℕ} (o : Bool) (p q : DeMorganFormula n) : DeMorganFormula n :=
  if o then .or p q else .and p q

@[simp] private theorem joinFormula_size {n : ℕ} (o : Bool) (p q : DeMorganFormula n) :
    (joinFormula o p q).leafSize = p.leafSize + q.leafSize := by
  cases o <;> rfl

private theorem joinFormula_eval_eq {n : ℕ} (o : Bool) {p q p' q' : DeMorganFormula n}
    (x : Cube n) (hp : p.eval x = p'.eval x) (hq : q.eval x = q'.eval x) :
    (joinFormula o p q).eval x = (joinFormula o p' q').eval x := by
  cases o <;> simp [joinFormula, DeMorganFormula.eval, hp, hq]

private theorem literalJoin_eval_eq {n : ℕ} (o left neg : Bool) (i : Fin n)
    (q : DeMorganFormula n) (x : Cube n) :
    let l := (LiteralTree.lit neg i).toFormula
    let q' := restrictSingle i (xor neg (!o)) q
    (if left then joinFormula o l q' else joinFormula o q' l).eval x =
      (if left then joinFormula o l q else joinFormula o q l).eval x := by
  have h (v : Bool) (hv : x i = v) :
      (restrictSingle i v q).eval x = q.eval x := by
    rw [restrictSingle, restrictFormula_eval]
    congr 1
    funext j
    by_cases hj : j = i
    · subst j
      simp [hv]
    · simp [hj]
  cases o <;> cases left <;> cases neg <;> cases hx : x i <;>
    simp [joinFormula, LiteralTree.toFormula, DeMorganFormula.eval, hx, h _ hx]

private theorem minimal_join_absent {n : ℕ} (o left neg : Bool) (i : Fin n)
    (q : LiteralTree n)
    (h : Minimal (if left then joinFormula o (LiteralTree.lit neg i).toFormula q.toFormula
      else joinFormula o q.toFormula (LiteralTree.lit neg i).toFormula)) :
    hits i q = 0 := by
  let q' := restrictSingle i (xor neg (!o)) q.toFormula
  let l := (LiteralTree.lit neg i).toFormula
  have hlt := restrictedTree_size_add_hits_le i (xor neg (!o)) q
  change _ + hits i q ≤ q.toFormula.leafSize at hlt
  have heq : q'.leafSize = reducedSize (restrictedTree i (xor neg (!o)) q) := by
    simp only [q', restrictSingle, restrictFormula, restrictTree_eq]
    rfl
  rw [← heq] at hlt
  have hmin := h (if left then joinFormula o l q' else joinFormula o q' l)
    (literalJoin_eval_eq o left neg i q.toFormula)
  cases left <;> simp [l, lit_size] at hmin <;> omega

private theorem minimal_separated {n : ℕ} (p : LiteralTree n)
    (hp : Minimal p.toFormula) : Separated p := by
  induction p with
  | lit => trivial
  | and p q ihp ihq | or p q ihp ihq =>
    have aux (o : Bool) (h : Minimal (joinFormula o p.toFormula q.toFormula)) :
        Separated p ∧ Separated q ∧
          (∀ b i, p = .lit b i → q.toFormula.occurrences {i} = 0) ∧
          (∀ b i, q = .lit b i → p.toFormula.occurrences {i} = 0) := by
      refine ⟨ihp ?_, ihq ?_, ?_, ?_⟩
      · intro v hv
        have h' := h (joinFormula o v q.toFormula) (fun x => joinFormula_eval_eq o x (hv x) rfl)
        simpa using h'
      · intro v hv
        have h' := h (joinFormula o p.toFormula v) (fun x => joinFormula_eval_eq o x rfl (hv x))
        simpa using h'
      · rintro b i rfl
        exact minimal_join_absent o true b i q h
      · rintro b i rfl
        exact minimal_join_absent o false b i p h
    first
    | exact aux false hp
    | exact aux true hp

theorem exists_minimal_reduced {n : ℕ} (p : DeMorganFormula n) :
    ∃ v : Sum Bool (LiteralTree n),
      (∀ x, (DeMorganFormula.fromReduced v).eval x = p.eval x) ∧
      Minimal (DeMorganFormula.fromReduced v) := by
  classical
  let P (k : ℕ) := ∃ q : DeMorganFormula n, q.leafSize = k ∧ ∀ x, q.eval x = p.eval x
  have hex : ∃ k, P k := ⟨p.leafSize, p, rfl, fun _ => rfl⟩
  obtain ⟨q, hq, heq⟩ := Nat.find_spec hex
  let v := q.reduce false
  have hv x : (DeMorganFormula.fromReduced v).eval x = p.eval x := by
    simp [v, DeMorganFormula.reduce_eval, heq]
  refine ⟨v, hv, ?_⟩
  intro u hu
  apply (q.reduce_leafSize_le false).trans
  rw [hq]
  apply Nat.find_min' hex
  exact ⟨u, rfl, fun x => (hu x).trans (hv x)⟩

/-- Every formula has an equivalent size-minimal representative that is a constant or a
separated literal tree. -/
theorem exists_separated_formula {n : ℕ} (p : DeMorganFormula n) :
    ∃ v : Sum Bool (LiteralTree n),
      (∀ x, (DeMorganFormula.fromReduced v).eval x = p.eval x) ∧
      (DeMorganFormula.fromReduced v).leafSize ≤ p.leafSize ∧
      ∀ q, v = .inr q → Separated q := by
  obtain ⟨v, hv, hm⟩ := exists_minimal_reduced p
  refine ⟨v, hv, hm p (fun x => (hv x).symm), ?_⟩
  rintro q rfl
  exact minimal_separated q hm

/-- The assignment can vary outside `S` without changing the value. -/
def DependsOn {n : ℕ} (S : Finset (Fin n)) (p : DeMorganFormula n) : Prop :=
  ∀ x y : Cube n, (∀ i ∈ S, x i = y i) → p.eval x = p.eval y

private theorem occurs_full_of_outside_zero {n : ℕ} (S : Finset (Fin n))
    (p : DeMorganFormula n) (h : ∀ i ∉ S, p.occurrences {i} = 0) :
    p.occurrences S = p.leafSize := by
  induction p with
  | const => rfl
  | var i =>
    by_cases hi : i ∈ S
    · simp [DeMorganFormula.occurrences, hi]
    · simpa [DeMorganFormula.occurrences] using h i hi
  | not p ih => exact ih h
  | and p q hp hq | or p q hp hq =>
    have hl i (hi : i ∉ S) : p.occurrences {i} = 0 :=
      (Nat.add_eq_zero_iff.mp (h i hi)).1
    have hr i (hi : i ∉ S) : q.occurrences {i} = 0 :=
      (Nat.add_eq_zero_iff.mp (h i hi)).2
    exact congrArg₂ (· + ·) (hp hl) (hq hr)

private theorem minimal_supported {n : ℕ} (S : Finset (Fin n)) (p : LiteralTree n)
    (hm : Minimal p.toFormula) (hf : DependsOn S p.toFormula) :
    p.toFormula.occurrences S = p.toFormula.leafSize := by
  apply occurs_full_of_outside_zero
  intro i hi
  have he x : (restrictSingle i false p.toFormula).eval x = p.toFormula.eval x := by
    rw [restrictSingle, restrictFormula_eval]
    apply hf
    intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    simp [hji]
  have hle := hm (restrictSingle i false p.toFormula) he
  have hlt := restrictedTree_size_add_hits_le i false p
  have heq : (restrictSingle i false p.toFormula).leafSize =
      reducedSize (restrictedTree i false p) := by
    simp only [restrictSingle, restrictFormula, restrictTree_eq]
    rfl
  rw [← heq] at hlt
  unfold hits at hlt
  omega

/-- A minimum-leaf representative, with constants folded and negations at the leaves. -/
noncomputable def minimumFormula {n : ℕ} (p : DeMorganFormula n) : DeMorganFormula n :=
  DeMorganFormula.fromReduced (Classical.choose (exists_minimal_reduced p))

@[simp] theorem minimumFormula_eval {n : ℕ} (p : DeMorganFormula n) (x : Cube n) :
    (minimumFormula p).eval x = p.eval x :=
  (Classical.choose_spec (exists_minimal_reduced p)).1 x

theorem minimumFormula_leafSize_le {n : ℕ} (p q : DeMorganFormula n)
    (h : ∀ x, q.eval x = p.eval x) : (minimumFormula p).leafSize ≤ q.leafSize :=
  (Classical.choose_spec (exists_minimal_reduced p)).2 q
    (fun x => (h x).trans ((minimumFormula_eval p x).symm))

/-- Charge zero after reaching a constant or a single literal. These cases are closed under
further restrictions. This cost permits iteration of the (3/2) factor. -/
noncomputable def shrinkCost {n : ℕ} (p : DeMorganFormula n) : ℕ :=
  if 2 ≤ (minimumFormula p).leafSize then (minimumFormula p).leafSize else 0

theorem shrinkCost_le_leafSize {n : ℕ} (p : DeMorganFormula n) : shrinkCost p ≤ p.leafSize := by
  unfold shrinkCost
  split
  · exact minimumFormula_leafSize_le p p (fun _ => rfl)
  · exact Nat.zero_le _

private theorem min_restrict_le {n : ℕ} (i : Fin n) (b : Bool) (p q : DeMorganFormula n)
    (h : ∀ x, q.eval x = p.eval x) :
    (minimumFormula (restrictSingle i b p)).leafSize ≤ (restrictSingle i b q).leafSize :=
  minimumFormula_leafSize_le _ _ (fun x => by simp [restrictSingle, h])

/-- The bound for the cost of semantic residuals, including constants and literals. -/
theorem shrinkCost_one_step {n : ℕ} (S : Finset (Fin n)) (p : DeMorganFormula n)
    (hf : DependsOn S p) :
    (∑ i ∈ S, (shrinkCost (restrictSingle i false p) + shrinkCost (restrictSingle i true p))) +
      3 * shrinkCost p ≤ 2 * S.card * shrinkCost p := by
  let v := Classical.choose (exists_minimal_reduced p)
  have hv : minimumFormula p = DeMorganFormula.fromReduced v := rfl
  have heq := minimumFormula_eval p
  have hm : Minimal (minimumFormula p) := by
    intro q hq
    exact minimumFormula_leafSize_le p q (fun x => (hq x).trans (heq x))
  have hdep : DependsOn S (minimumFormula p) := by
    intro x y hxy
    simpa only [minimumFormula_eval] using hf x y hxy
  by_cases hs : 2 ≤ (minimumFormula p).leafSize
  · cases h : v with
    | inl a => simp [hv, h, DeMorganFormula.fromReduced] at hs
    | inr q =>
      have hq : minimumFormula p = q.toFormula := by rw [hv, h]; rfl
      rw [hq] at hm hdep hs
      have hbound := subbotovskaya_one_step S q (minimal_separated q hm) hs
        (minimal_supported S q hm hdep)
      have hterms (i : Fin n) (b : Bool) : shrinkCost (restrictSingle i b p) ≤
          (restrictSingle i b q.toFormula).leafSize := by
        unfold shrinkCost
        split
        · exact min_restrict_le i b p q.toFormula (fun x => by rw [← hq, heq])
        · exact Nat.zero_le _
      have hp : shrinkCost p = q.toFormula.leafSize := by simp [shrinkCost, hq, hs]
      rw [hp]
      exact (Nat.add_le_add_right (Finset.sum_le_sum (fun i _ =>
        Nat.add_le_add (hterms i false) (hterms i true))) _).trans hbound
  · have hz (i : Fin n) (b : Bool) : shrinkCost (restrictSingle i b p) = 0 := by
      have h := (min_restrict_le i b p (minimumFormula p) heq).trans
        (restrictFormula_leafSize_le _ _)
      simp [shrinkCost, show ¬ 2 ≤ (minimumFormula (restrictSingle i b p)).leafSize by omega]
    have hzero : shrinkCost p = 0 := by simp [shrinkCost, hs]
    simp [hzero, hz]

private theorem restrictSingle_dependsOn {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (b : Bool)
    (p : DeMorganFormula n) (hp : DependsOn S p) :
    DependsOn (S.erase i) (restrictSingle i b p) := by
  intro x y hxy
  simp only [restrictSingle, restrictFormula_eval]
  apply hp
  intro j hj
  by_cases hji : j = i
  · simp [hji]
  · simp [hji, hxy j (Finset.mem_erase.mpr ⟨hji, hj⟩)]

/-- Squared one-step factor for the `3/2` exponent, with denominators cleared. -/
theorem subbotovskaya_factor_sq (m : ℕ) (hm : 2 ≤ m) :
    (2 * m - 3) ^ 2 * m ^ 3 ≤ (2 * m) ^ 2 * (m - 1) ^ 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [show 2 * (2 + k) - 3 = 1 + 2 * k by omega, show 2 + k - 1 = 1 + k by omega]
  calc
    _ ≤ (1 + 2 * k) ^ 2 * (2 + k) ^ 3 + (2 + k) ^ 2 * (2 + 3 * k) := Nat.le_add_right _ _
    _ = _ := by ring

/-- Uniform deletion of a live variable and an independent uniform bit at every step. -/
noncomputable def restrictionAverage {n : ℕ} (g : Finset (Fin n) → DeMorganFormula n → ℝ) :
    ℕ → Finset (Fin n) → DeMorganFormula n → ℝ
  | 0, S, p => g S p
  | d + 1, S, p =>
    (∑ i ∈ S, (restrictionAverage g d (S.erase i) (restrictSingle i false p) +
      restrictionAverage g d (S.erase i) (restrictSingle i true p))) / (2 * (S.card : ℝ))

/-- The terminal cost for the iterated shrinkage estimate. -/
noncomputable def shrinkPayoff {n : ℕ} (_ : Finset (Fin n)) (p : DeMorganFormula n) : ℝ :=
  shrinkCost p

private noncomputable def sizeScale (m : ℕ) : ℝ := Real.sqrt ((m : ℝ) ^ 3)

private theorem sizeScale_nonneg (m : ℕ) : 0 ≤ sizeScale m := Real.sqrt_nonneg _

private theorem sizeScale_sq (m : ℕ) : sizeScale m ^ 2 = (m : ℝ) ^ 3 :=
  Real.sq_sqrt (by positivity)

private theorem sizeScale_pos {m : ℕ} (hm : 0 < m) : 0 < sizeScale m := by
  unfold sizeScale
  positivity

private theorem sizeScale_factor (m : ℕ) (hm : 2 ≤ m) :
    (2 * (m : ℝ) - 3) * sizeScale m ≤ (2 * (m : ℝ)) * sizeScale (m - 1) := by
  have h := subbotovskaya_factor_sq m hm
  have h' : (((2 * m - 3 : ℕ) : ℝ)) ^ 2 * (m : ℝ) ^ 3 ≤
      (2 * (m : ℝ)) ^ 2 * ((m - 1 : ℕ) : ℝ) ^ 3 := by exact_mod_cast h
  rw [Nat.cast_sub (by omega : 3 ≤ 2 * m)] at h'
  push_cast at h'
  have h₀ : 0 ≤ 2 * (m : ℝ) - 3 := by
    have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have h₁ : 0 ≤ (2 * (m : ℝ) - 3) * sizeScale m := mul_nonneg h₀ (sizeScale_nonneg _)
  have h₂ : 0 ≤ (2 * (m : ℝ)) * sizeScale (m - 1) := mul_nonneg (by positivity) (sizeScale_nonneg _)
  have hs : ((2 * (m : ℝ) - 3) * sizeScale m) ^ 2 ≤
      ((2 * (m : ℝ)) * sizeScale (m - 1)) ^ 2 := by
    rw [mul_pow, mul_pow, sizeScale_sq, sizeScale_sq]
    exact h'
  exact (sq_le_sq₀ h₁ h₂).mp hs

private theorem shrinkPayoff_nonneg {n : ℕ} (d : ℕ) (S : Finset (Fin n)) (p : DeMorganFormula n) :
    0 ≤ restrictionAverage shrinkPayoff d S p := by
  induction d generalizing S p with
  | zero => simp [restrictionAverage, shrinkPayoff]
  | succ d ih =>
    unfold restrictionAverage
    exact div_nonneg (Finset.sum_nonneg fun i _ => add_nonneg (ih _ _) (ih _ _)) (by positivity)

private theorem restrictionAverage_scale {n : ℕ} (d : ℕ) (S : Finset (Fin n))
    (p : DeMorganFormula n) (hp : DependsOn S p) (hd : d < S.card) :
    restrictionAverage shrinkPayoff d S p * sizeScale S.card ≤
      (shrinkCost p : ℝ) * sizeScale (S.card - d) := by
  induction d generalizing S p with
  | zero => simp [restrictionAverage, shrinkPayoff]
  | succ d ih =>
    have hcard : 2 ≤ S.card := by omega
    let A := sizeScale S.card
    let B := sizeScale (S.card - 1)
    let K := sizeScale (S.card - (d + 1))
    let m : ℝ := S.card
    have hA : 0 ≤ A := sizeScale_nonneg _
    have hB : 0 < B := sizeScale_pos (by omega)
    have hK : 0 ≤ K := sizeScale_nonneg _
    have hm : 0 < 2 * m := by
      have hn : 0 < S.card := by omega
      exact mul_pos (by norm_num) (show 0 < (S.card : ℝ) by exact_mod_cast hn)
    let a (i : Fin n) (b : Bool) := restrictionAverage shrinkPayoff d (S.erase i) (restrictSingle i b p)
    let c (i : Fin n) (b : Bool) : ℝ := shrinkCost (restrictSingle i b p)
    have hi (i : Fin n) (hi : i ∈ S) (b : Bool) : a i b * B ≤ c i b * K := by
      have he := Finset.card_erase_of_mem hi
      have ht := ih (S.erase i) (restrictSingle i b p) (restrictSingle_dependsOn S i b p hp)
        (by omega)
      have hc : S.card - 1 - d = S.card - (d + 1) := by omega
      simpa only [a, B, c, K, he, hc] using ht
    have hsum : (∑ i ∈ S, (a i false + a i true)) * B ≤
        (∑ i ∈ S, (c i false + c i true)) * K := by
      simp only [Finset.sum_mul, add_mul]
      exact Finset.sum_le_sum fun i hi' => add_le_add (hi i hi' false) (hi i hi' true)
    have hstep : (∑ i ∈ S, (c i false + c i true)) ≤ (2 * m - 3) * (shrinkCost p : ℝ) := by
      have hnat := shrinkCost_one_step S p hp
      have hreal : (∑ i ∈ S, (c i false + c i true)) + 3 * (shrinkCost p : ℝ) ≤
          2 * m * (shrinkCost p : ℝ) := by
        dsimp only [c, m]
        exact_mod_cast hnat
      linarith
    have hfac : (2 * m - 3) * A ≤ 2 * m * B := sizeScale_factor S.card hcard
    change (∑ i ∈ S, (a i false + a i true)) / (2 * m) * A ≤ _
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    apply le_of_mul_le_mul_right _ hB
    calc
      (∑ i ∈ S, (a i false + a i true)) * A * B
          = (∑ i ∈ S, (a i false + a i true)) * B * A := by ring
      _ ≤ ((∑ i ∈ S, (c i false + c i true)) * K) * A := mul_le_mul_of_nonneg_right hsum hA
      _ ≤ (((2 * m - 3) * (shrinkCost p : ℝ)) * K) * A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep hK) hA
      _ = ((2 * m - 3) * A) * ((shrinkCost p : ℝ) * K) := by ring
      _ ≤ (2 * m * B) * ((shrinkCost p : ℝ) * K) :=
        mul_le_mul_of_nonneg_right hfac (mul_nonneg (by positivity) hK)
      _ = (shrinkCost p : ℝ) * sizeScale (S.card - (d + 1)) * (2 * m) * B := by
        dsimp only [K]
        ring

/-- The squared (3/2)-shrinkage estimate after `d` uniform deletions. -/
theorem subbotovskaya_iterated {n : ℕ} (d : ℕ) (S : Finset (Fin n)) (p : DeMorganFormula n)
    (hp : DependsOn S p) (hd : d < S.card) :
    restrictionAverage shrinkPayoff d S p ^ 2 * (S.card : ℝ) ^ 3 ≤
      ((S.card - d : ℕ) : ℝ) ^ 3 * (p.leafSize : ℝ) ^ 2 := by
  have h := restrictionAverage_scale d S p hp hd
  have hle : (shrinkCost p : ℝ) ≤ (p.leafSize : ℝ) := by
    exact_mod_cast shrinkCost_le_leafSize p
  have h' := h.trans (mul_le_mul_of_nonneg_right hle (sizeScale_nonneg (S.card - d)))
  have hs := (sq_le_sq₀
    (mul_nonneg (shrinkPayoff_nonneg d S p) (sizeScale_nonneg S.card))
    (mul_nonneg (Nat.cast_nonneg p.leafSize) (sizeScale_nonneg (S.card - d)))).mpr h'
  rwa [mul_pow, mul_pow, sizeScale_sq, sizeScale_sq, mul_comm ((p.leafSize : ℝ) ^ 2)] at hs

/-! ### Andreev lookup -/

open AC0Floor

/-- Number the addresses in the Boolean cube. -/
noncomputable def andreevAddress (r : ℕ) : Cube r ≃ Fin (2 ^ r) :=
  (Fintype.equivFin (Cube r)).trans (finCongr (by simp))

/-- The oddness of the Hamming weight of one block. -/
def blockParity {b : ℕ} (x : Cube b) : Bool :=
  decide ((∑ j, (x j).toNat) % 2 = 1)

/-- Read the truth table at the address formed by the block parities. -/
noncomputable def andreevFn (r b : ℕ) (y : Cube (2 ^ r)) (x : Fin r → Cube b) : Bool :=
  y (andreevAddress r (fun i => blockParity (x i)))

/-- Pack the truth table followed by the block bits. -/
def andreevInput {r b : ℕ} (y : Cube (2 ^ r)) (x : Fin r → Cube b) : Cube (2 ^ r + r * b) :=
  fun j => (finSumFinEquiv.symm j).elim y (fun u =>
    x (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2)

/-- Install the truth table as constants and leave the block bits as variables. -/
def hardwireAndreevTable {r b : ℕ} (y : Cube (2 ^ r)) (p : DeMorganFormula (2 ^ r + r * b)) :
    DeMorganFormula (r * b) :=
  p.subst (fun j => (finSumFinEquiv.symm j).elim (fun k => .const (y k)) .var)

theorem hardwireAndreevTable_leafSize_le {r b : ℕ} (y : Cube (2 ^ r))
    (p : DeMorganFormula (2 ^ r + r * b)) : (hardwireAndreevTable y p).leafSize ≤ p.leafSize := by
  apply DeMorganFormula.leafSize_subst_le
  intro i
  cases finSumFinEquiv.symm i <;> simp

theorem hardwireAndreevTable_eval {r b : ℕ} (y : Cube (2 ^ r))
    (p : DeMorganFormula (2 ^ r + r * b)) (x : Cube (r * b)) :
    (hardwireAndreevTable y p).eval x = p.eval (andreevInput y (fun i j => x (finProdFinEquiv (i, j)))) := by
  rw [hardwireAndreevTable, DeMorganFormula.eval_subst]
  congr 1
  funext j
  unfold andreevInput
  cases finSumFinEquiv.symm j with
  | inl => rfl
  | inr u =>
    change x u = x (finProdFinEquiv (finProdFinEquiv.symm u))
    rw [Equiv.apply_symm_apply]

/-- Every parity block meets the live set. -/
def HitsBlocks {r b : ℕ} (S : Finset (Fin (r * b))) : Prop :=
  ∀ i : Fin r, ∃ j : Fin b, finProdFinEquiv (i, j) ∈ S

/-- Exact success probability for the uniform deletion process. -/
noncomputable def blockHitProbability {r b : ℕ} (d : ℕ) (S : Finset (Fin (r * b))) : ℝ :=
  by
    classical
    exact restrictionAverage (fun T _ => if HitsBlocks (r := r) (b := b) T then 1 else 0)
      d S (.const false)

/-- The leaf lower bound required to compute the chosen truth table on its address bits. -/
def HardTable {r : ℕ} (L : ℕ) (y : Cube (2 ^ r)) : Prop :=
  ∀ q : DeMorganFormula r, (∀ z, q.eval z = y (andreevAddress r z)) → L ≤ q.leafSize

private abbrev FormulaToken (r : ℕ) := Bool ⊕ Bool ⊕ (Bool × Fin r)

private def treeTokens {r : ℕ} : LiteralTree r → List (FormulaToken r)
  | .lit neg i => [.inr (.inr (neg, i))]
  | .and p q => treeTokens p ++ treeTokens q ++ [.inr (.inl false)]
  | .or p q => treeTokens p ++ treeTokens q ++ [.inr (.inl true)]

private theorem treeTokens_length {r : ℕ} (p : LiteralTree r) :
    (treeTokens p).length + 1 = 2 * p.toFormula.leafSize := by
  induction p with
  | lit => simp [treeTokens, lit_size]
  | and p q hp hq | or p q hp hq =>
    simp only [treeTokens, List.length_append, List.length_cons, List.length_nil,
      LiteralTree.toFormula, DeMorganFormula.leafSize_and, DeMorganFormula.leafSize_or]
    omega

private def formulaTokens {r : ℕ} : Sum Bool (LiteralTree r) → List (FormulaToken r)
  | .inl a => [.inl a]
  | .inr t => treeTokens t

private def readFormulaToken {r : ℕ} (stack : List (DeMorganFormula r)) :
    FormulaToken r → List (DeMorganFormula r)
  | .inl b => .const b :: stack
  | .inr (.inr (a, i)) => (LiteralTree.lit a i).toFormula :: stack
  | .inr (.inl o) =>
    match stack with
    | q :: p :: rest => joinFormula o p q :: rest
    | _ => []

private theorem treeTokens_decode {r : ℕ} (t : LiteralTree r) (stack : List (DeMorganFormula r)) :
    (treeTokens t).foldl readFormulaToken stack = t.toFormula :: stack := by
  induction t generalizing stack with
  | lit => rfl
  | and p q hp hq | or p q hp hq =>
    simp [treeTokens, hp, hq, readFormulaToken, joinFormula, LiteralTree.toFormula]

private theorem formulaTokens_decode {r : ℕ} (v : Sum Bool (LiteralTree r)) :
    (formulaTokens v).foldl readFormulaToken [] = [DeMorganFormula.fromReduced v] := by
  cases v with
  | inl => rfl
  | inr t => exact treeTokens_decode t []

private theorem embed_short_lists {α : Type*} (K : ℕ) :
    ∃ encode : {l : List α // l.length ≤ K} → Fin K → Option α, Function.Injective encode := by
  let pad (l : List α) := l.map some ++ List.replicate (K - l.length) none
  have plen (l : {l : List α // l.length ≤ K}) : (pad l.val).length = K := by
    simp [pad, Nat.add_sub_of_le l.property]
  let encode (l : {l : List α // l.length ≤ K}) (i : Fin K) :=
    (pad l.val).get (i.cast (plen l).symm)
  have hpad (l : {l : List α // l.length ≤ K}) : List.ofFn (encode l) = pad l.val := by
    apply List.ext_get
    · simp [plen l]
    · intro n hn hm
      simp [encode]
  refine ⟨encode, ?_⟩
  intro u v h
  have h' : pad u.val = pad v.val := by rw [← hpad u, ← hpad v, h]
  have hstrip (l : List α) : (pad l).filterMap id = l := by simp [pad, List.filterMap_map]
  exact Subtype.ext (by simpa only [hstrip] using congrArg (List.filterMap id) h')

private theorem formulaToken_card_le (r : ℕ) (hr : 2 ≤ r) :
    Fintype.card (Option (FormulaToken r)) ≤ 2 ^ (2 * r) := by
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show 2 * (2 + (d + 1)) = 2 * (2 + d) + 2 by omega, pow_add]
    omega

/-- Shannon counting via a padded postfix encoding of reduced formulas. -/
theorem exists_hard_table_of_budget (r L : ℕ) (hr : 2 ≤ r) (hL : 2 ≤ L)
    (hbudget : 2 * r * (2 * (L - 1)) < 2 ^ r) :
    ∃ y : Cube (2 ^ r), HardTable L y := by
  classical
  by_contra! h
  simp only [HardTable] at h
  push Not at h
  choose p hp hsize using h
  let v (y : Cube (2 ^ r)) := (p y).reduce false
  have hv y : (DeMorganFormula.fromReduced (v y)).eval = y ∘ andreevAddress r := by
    funext z
    simp [v, DeMorganFormula.reduce_eval, hp]
  let K := 2 * (L - 1)
  have hlength y : (formulaTokens (v y)).length ≤ K := by
    have hs := (p y).reduce_leafSize_le false
    have hh := hsize y
    change reducedSize (v y) ≤ (p y).leafSize at hs
    cases he : v y with
    | inl a => simp [formulaTokens, K]; omega
    | inr t =>
      rw [he] at hs
      change t.toFormula.leafSize ≤ _ at hs
      have ht := treeTokens_length t
      simp [formulaTokens, K]
      omega
  obtain ⟨e, he⟩ := embed_short_lists (α := FormulaToken r) K
  let f (y : Cube (2 ^ r)) := e ⟨formulaTokens (v y), hlength y⟩
  have hf : Function.Injective f := by
    intro a b hab
    have heq := congrArg Subtype.val (he hab)
    have ht : DeMorganFormula.fromReduced (v a) = DeMorganFormula.fromReduced (v b) := by
      have hd := congrArg (fun l => List.foldl readFormulaToken [] l) heq
      simpa only [formulaTokens_decode, List.cons.injEq, and_true] using hd
    have hfun := congrArg DeMorganFormula.eval ht
    rw [hv, hv] at hfun
    funext i
    obtain ⟨z, rfl⟩ := (andreevAddress r).surjective i
    exact congrFun hfun z
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
  have hk := hc.trans (Nat.pow_le_pow_left (formulaToken_card_le r hr) K)
  rw [← pow_mul] at hk
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hbudget)) hk

private theorem eight_mul_le_two_pow (r : ℕ) (hr : 6 ≤ r) : 8 * r ≤ 2 ^ r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show 6 + (d + 1) = (6 + d) + 1 by omega, pow_succ]
    omega

/-- There is a table requiring at least `⌊2^r/(4r)⌋` variable leaves. -/
theorem exists_andreev_hard_table (r : ℕ) (hr : 6 ≤ r) :
    ∃ y : Cube (2 ^ r), HardTable (2 ^ r / (4 * r)) y := by
  have hr' : 0 < 4 * r := by omega
  let L := 2 ^ r / (4 * r)
  have hL : 2 ≤ L := (Nat.le_div_iff_mul_le hr').mpr (by
    have h := eight_mul_le_two_pow r hr
    omega)
  have hbound : L * (4 * r) ≤ 2 ^ r := Nat.div_mul_le_self _ _
  apply exists_hard_table_of_budget r L (by omega) hL
  calc
    2 * r * (2 * (L - 1)) = (L - 1) * (4 * r) := by ring
    _ < L * (4 * r) := Nat.mul_lt_mul_of_pos_right (by omega) hr'
    _ ≤ _ := hbound

private def residualInput {n : ℕ} (S : Finset (Fin n)) (outside x : Cube n) : Cube n :=
  fun j => if j ∈ S then x j else outside j

private theorem countP_eq_sum_toNat {b : ℕ} (x : Cube b) :
    (List.finRange b).countP x = ∑ j, (x j).toNat := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange b).filter x)]
  have h : ((List.finRange b).filter x).toFinset = Finset.univ.filter (fun i => x i = true) := by
    ext i
    simp
  rw [h, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  cases x j <;> rfl

private theorem parityFn_eq_blockParity {n : ℕ} (x : Cube n) :
    parityFn n x = blockParity x := by
  unfold parityFn blockParity
  rw [← countP_eq_sum_toNat]
  have hfold (l : List (Fin n)) (acc : Bool) :
      l.foldl (fun a i => xor a (x i)) acc =
        decide (((l.countP x) + acc.toNat) % 2 = 1) := by
    induction l generalizing acc with
    | nil => cases acc <;> rfl
    | cons i l ih =>
      simp only [List.foldl_cons, ih, List.countP_cons]
      rcases Nat.mod_two_eq_zero_or_one (l.countP x) with h | h <;>
        cases acc <;> cases x i <;> simp [h, Nat.add_mod]
  simpa using hfold (List.finRange n) false

private theorem parity_two_live {n : ℕ} (S : Finset (Fin n)) (hS : S.card = 2)
    (outside : Cube n) (q : DeMorganFormula n)
    (hq : ∀ x, q.eval x = blockParity (residualInput S outside x)) :
    4 ≤ q.leafSize := by
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hS
  let R := (Finset.univ.erase i).erase j
  let t := ∑ a ∈ R, (outside a).toNat
  let σ (k : Fin n) : DeMorganFormula 2 :=
    if k = i then (if t % 2 = 1 then .not (.var 0) else .var 0)
    else if k = j then .var 1 else .const false
  have hs (k : Fin n) : (σ k).leafSize ≤ 1 := by
    dsimp only [σ]
    split <;> split <;> simp
  have h : ∀ z, (q.subst σ).eval z = parityFn 2 z := by
    intro z
    rw [DeMorganFormula.eval_subst, hq, parityFn_eq_blockParity]
    unfold blockParity
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Fin.sum_univ_two]
    have ht : (∑ a ∈ R, (residualInput {i, j} outside (fun k => (σ k).eval z) a).toNat) = t := by
      apply Finset.sum_congr rfl
      intro a ha
      have hna : a ∉ ({i, j} : Finset (Fin n)) := by
        have hj' := (Finset.mem_erase.mp ha).1
        have hi' := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        simp [hi', hj']
      simp [residualInput, hna]
    change decide (((∑ a ∈ R, _) + _ + _) % 2 = 1) = _
    rw [ht]
    simp only [residualInput, Finset.mem_insert_self, Finset.mem_insert_of_mem,
      Finset.mem_singleton_self, ite_true, σ, hij.symm, ite_false, DeMorganFormula.eval]
    rcases Nat.mod_two_eq_zero_or_one t with hm | hm <;>
      cases h₀ : z 0 <;> cases z 1 <;> simp [hm, h₀, Nat.add_mod,
        DeMorganFormula.eval]
  exact (khrapchenko_parity_lower (q.subst σ) h).trans (q.leafSize_subst_le σ hs)

private theorem parity_average_lower {n : ℕ} (d : ℕ) (S : Finset (Fin n))
    (hS : S.card = d + 2) (outside : Cube n) (q : DeMorganFormula n)
    (hq : ∀ x, q.eval x = blockParity (residualInput S outside x)) :
    (4 : ℝ) ≤ restrictionAverage shrinkPayoff d S q := by
  induction d generalizing S outside q with
  | zero =>
    have h := parity_two_live S (by omega) outside (minimumFormula q) (fun x => by
      simpa only [minimumFormula_eval] using hq x)
    have hs : shrinkCost q = (minimumFormula q).leafSize := by
      simp [shrinkCost, show 2 ≤ (minimumFormula q).leafSize by omega]
    rw [restrictionAverage, shrinkPayoff, hs]
    exact_mod_cast h
  | succ d ih =>
    have hm : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
    rw [restrictionAverage, le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hm)]
    have hconst : (4 : ℝ) * (2 * (S.card : ℝ)) = ∑ _ ∈ S, (4 + 4 : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hconst]
    refine Finset.sum_le_sum fun i hi => add_le_add
      (ih (S.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
        (fun j => if j = i then false else outside j) _ ?_)
      (ih (S.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
        (fun j => if j = i then true else outside j) _ ?_)
    all_goals
      intro x
      rw [restrictSingle, restrictFormula_eval, hq]
      congr 1
      funext j
      by_cases hji : j = i
      · simp [residualInput, hji, hi]
      · simp [residualInput, hji, Finset.mem_erase]

/-- Stop the shrinkage process at two live variables, where the remaining parity or its
negation costs four leaves. This gives the squared form of the `n^(3/2)` floor. -/
theorem subbotovskaya_parity_lower {n : ℕ} (p : DeMorganFormula n)
    (hp : ∀ x, p.eval x = parityFn n x) : n ^ 3 ≤ p.leafSize ^ 2 := by
  by_cases hn : 2 ≤ n
  · have he := parity_average_lower (n - 2) Finset.univ (by simp; omega)
      (fun _ => false) p (fun x => (hp x).trans ((parityFn_eq_blockParity x).trans
        (congrArg blockParity (funext fun j => by simp [residualInput]))))
    have h := subbotovskaya_iterated (n - 2) Finset.univ p
      (fun x y hxy => congrArg p.eval (funext fun i => hxy i (Finset.mem_univ i))) (by simp; omega)
    simp only [Finset.card_univ, Fintype.card_fin, show n - (n - 2) = 2 by omega, Nat.cast_ofNat] at h
    have hs := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 4) ((by norm_num : (0 : ℝ) ≤ 4).trans he)).mpr he
    have h' := (mul_le_mul_of_nonneg_right hs (show 0 ≤ (n : ℝ) ^ 3 by positivity)).trans h
    have hout : (n : ℝ) ^ 3 ≤ (p.leafSize : ℝ) ^ 2 := by
      have hnonneg : 0 ≤ (n : ℝ) ^ 3 := by positivity
      linarith
    exact_mod_cast hout
  · have h := khrapchenko_parity_lower p hp
    have hz : n = 0 ∨ n = 1 := by omega
    rcases hz with rfl | rfl
    · simp
    · simpa using Nat.pow_le_pow_left h 2

private noncomputable def residualAndreev {r b : ℕ} (y : Cube (2 ^ r)) (S : Finset (Fin (r * b)))
    (outside x : Cube (r * b)) : Bool :=
  andreevFn r b y (fun i j => residualInput S outside x (finProdFinEquiv (i, j)))

private theorem residualAndreev_hard {r b L : ℕ} {y : Cube (2 ^ r)} (hy : HardTable L y)
    {S : Finset (Fin (r * b))} (hS : HitsBlocks S) (outside : Cube (r * b))
    (q : DeMorganFormula (r * b)) (hq : ∀ x, q.eval x = residualAndreev y S outside x) :
    L ≤ q.leafSize := by
  classical
  let j (i : Fin r) : Fin b := Classical.choose (hS i)
  have hj (i : Fin r) : finProdFinEquiv (i, j i) ∈ S := Classical.choose_spec (hS i)
  let k (i : Fin r) : ℕ := ∑ l ∈ Finset.univ.erase (j i),
    (residualInput S outside (fun _ => false) (finProdFinEquiv (i, l))).toNat
  let σ (u : Fin (r * b)) : DeMorganFormula r :=
    let a := finProdFinEquiv.symm u
    if a.2 = j a.1 then
      if k a.1 % 2 = 1 then .not (.var a.1) else .var a.1
    else .const false
  have hσ (u : Fin (r * b)) : (σ u).leafSize ≤ 1 := by
    dsimp only [σ]
    split
    · split <;> simp
    · simp
  apply (hy (q.subst σ) ?_).trans (q.leafSize_subst_le σ hσ)
  intro z
  rw [DeMorganFormula.eval_subst, hq]
  unfold residualAndreev andreevFn
  congr 2
  funext i
  unfold blockParity
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (j i))]
  have hsum : (∑ l ∈ Finset.univ.erase (j i),
      (residualInput S outside (fun u => (σ u).eval z) (finProdFinEquiv (i, l))).toNat) = k i := by
    apply Finset.sum_congr rfl
    intro l hl
    have hl' := (Finset.mem_erase.mp hl).1
    have hs : σ (finProdFinEquiv (i, l)) = .const false := by
      dsimp only [σ]
      rw [Equiv.symm_apply_apply]
      exact ite_eq_right_iff.mpr (fun he => (hl' he).elim)
    simp [residualInput, hs, DeMorganFormula.eval]
  rw [hsum]
  have hval : residualInput S outside (fun u => (σ u).eval z) (finProdFinEquiv (i, j i)) =
      if k i % 2 = 1 then !(z i) else z i := by
    have hsel : residualInput S outside (fun u => (σ u).eval z) (finProdFinEquiv (i, j i)) =
        (σ (finProdFinEquiv (i, j i))).eval z := by simp [residualInput, hj]
    rw [hsel]
    dsimp only [σ]
    rw [Equiv.symm_apply_apply]
    simp only [ite_true]
    split <;> rfl
  change decide ((k i + (residualInput S outside (fun u => (σ u).eval z)
    (finProdFinEquiv (i, j i))).toNat) % 2 = 1) = z i
  rw [hval]
  rcases Nat.mod_two_eq_zero_or_one (k i) with h | h <;>
    cases z i <;> simp [h, Nat.add_mod]

private theorem residualAndreev_step {r b : ℕ} (y : Cube (2 ^ r)) (S : Finset (Fin (r * b)))
    (outside : Cube (r * b)) (i : Fin (r * b)) (hi : i ∈ S) (v : Bool) (x : Cube (r * b)) :
    residualAndreev y S outside (fun j => (if j = i then some v else none : Option Bool).getD (x j)) =
      residualAndreev y (S.erase i) (fun j => if j = i then v else outside j) x := by
  unfold residualAndreev
  congr 1
  funext t l
  let j := finProdFinEquiv (t, l)
  change residualInput S outside _ j = residualInput (S.erase i) _ x j
  by_cases hj : j = i
  · simp [residualInput, hj, hi]
  · simp [residualInput, hj, Finset.mem_erase]

private theorem blockHitProbability_step {r b : ℕ} (d : ℕ) (S : Finset (Fin (r * b))) :
    blockHitProbability (r := r) (b := b) (d + 1) S =
      (∑ i ∈ S, (blockHitProbability (r := r) (b := b) d (S.erase i) +
        blockHitProbability (r := r) (b := b) d (S.erase i))) / (2 * (S.card : ℝ)) := by
  classical
  let g (T : Finset (Fin (r * b))) (_ : DeMorganFormula (r * b)) : ℝ :=
    if HitsBlocks (r := r) (b := b) T then 1 else 0
  have hg (e : ℕ) (T : Finset (Fin (r * b))) (p : DeMorganFormula (r * b)) :
      restrictionAverage g e T p = blockHitProbability (r := r) (b := b) e T := by
    induction e generalizing T p with
    | zero => rfl
    | succ e ih =>
      unfold blockHitProbability restrictionAverage
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [ih, ih, ih, ih]
  unfold blockHitProbability at *
  rw [restrictionAverage]
  congr 1

private theorem andreev_average_lower {r b L : ℕ} {y : Cube (2 ^ r)} (hy : HardTable L y)
    (hL : 2 ≤ L) (d : ℕ) (S : Finset (Fin (r * b))) (outside : Cube (r * b))
    (q : DeMorganFormula (r * b)) (hq : ∀ x, q.eval x = residualAndreev y S outside x) :
    (L : ℝ) * blockHitProbability (r := r) (b := b) d S ≤
      restrictionAverage shrinkPayoff d S q := by
  induction d generalizing S outside q with
  | zero =>
    classical
    change (L : ℝ) * (if HitsBlocks (r := r) (b := b) S then 1 else 0) ≤ (shrinkCost q : ℝ)
    split
    · rename_i hS
      have h := residualAndreev_hard hy hS outside (minimumFormula q) (fun x => by
        simpa only [minimumFormula_eval] using hq x)
      have hs : shrinkCost q = (minimumFormula q).leafSize := by simp [shrinkCost, hL.trans h]
      rw [mul_one, hs]
      exact_mod_cast h
    · simp
  | succ d ih =>
    rw [blockHitProbability_step, restrictionAverage, ← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [mul_add]
    refine Finset.sum_le_sum fun i hi => add_le_add
      (ih (S.erase i) (fun j => if j = i then false else outside j) _ ?_)
      (ih (S.erase i) (fun j => if j = i then true else outside j) _ ?_)
    all_goals
      intro x
      rw [restrictSingle, restrictFormula_eval, hq, residualAndreev_step y S outside i hi]

/-- Explicit Andreev bound in terms of the table's leaf complexity and the exact block-hit
probability for uniform deletion. -/
theorem andreev_formula_lower_exact {r b L : ℕ} {y : Cube (2 ^ r)} (hy : HardTable L y)
    (hL : 2 ≤ L) (d : ℕ) (hd : d < r * b)
    (p : DeMorganFormula (2 ^ r + r * b))
    (hp : ∀ y x, p.eval (andreevInput y x) = andreevFn r b y x) :
    ((L : ℝ) * blockHitProbability (r := r) (b := b) d Finset.univ) ^ 2 * ((r * b : ℕ) : ℝ) ^ 3 ≤
      (((r * b - d : ℕ) : ℝ)) ^ 3 * (p.leafSize : ℝ) ^ 2 := by
  let q := hardwireAndreevTable y p
  have hq x : q.eval x = residualAndreev y Finset.univ (fun _ => false) x := by
    rw [hardwireAndreevTable_eval, hp]
    simp [residualAndreev, residualInput]
  have h := andreev_average_lower hy hL d Finset.univ (fun _ => false) q hq
  have hpos (e : ℕ) (S : Finset (Fin (r * b))) :
      0 ≤ blockHitProbability (r := r) (b := b) e S := by
    induction e generalizing S with
    | zero =>
      classical
      change 0 ≤ (if HitsBlocks (r := r) (b := b) S then (1 : ℝ) else 0)
      split <;> norm_num
    | succ e ih =>
      rw [blockHitProbability_step]
      exact div_nonneg (Finset.sum_nonneg fun i _ => add_nonneg (ih _) (ih _)) (by positivity)
  have hsq := (sq_le_sq₀ (mul_nonneg (Nat.cast_nonneg L) (hpos d _))
    (shrinkPayoff_nonneg d Finset.univ q)).mpr h
  have hdep : DependsOn Finset.univ q := by
    intro x z h'
    rw [show x = z from funext fun j => h' j (Finset.mem_univ j)]
  have hshr := subbotovskaya_iterated d Finset.univ q hdep (by simpa using hd)
  simp only [Finset.card_univ, Fintype.card_fin] at hshr
  have hsize : (q.leafSize : ℝ) ≤ (p.leafSize : ℝ) := by
    exact_mod_cast hardwireAndreevTable_leafSize_le y p
  exact (mul_le_mul_of_nonneg_right hsq (by positivity)).trans (hshr.trans
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) (by positivity)).mpr hsize) (by positivity)))

private noncomputable def missRatio {n : ℕ} (T : Finset (Fin n)) (k : ℕ)
    (S : Finset (Fin n)) : ℝ :=
  ((S ∩ T).card.choose k : ℝ) / (S.card.choose k : ℝ)

private theorem choose_erase_sum {n : ℕ} (S T : Finset (Fin n)) (k : ℕ) (hk : 0 < k) :
    (∑ i ∈ S, ((S.erase i ∩ T).card.choose k : ℝ)) =
      ((S.card : ℝ) - k) * ((S ∩ T).card.choose k : ℝ) := by
  let U := S ∩ T
  have hsub : U ⊆ S := Finset.inter_subset_left
  have hs := Finset.card_sdiff_add_card_eq_card hsub
  have hsr : ((S \ U).card : ℝ) + (U.card : ℝ) = S.card := by exact_mod_cast hs
  have hsum :
      (∑ i ∈ S, ((S.erase i ∩ T).card.choose k : ℝ)) =
        ((S \ U).card : ℝ) * ((U.card.choose k : ℕ) : ℝ) +
          (U.card : ℝ) * (((U.card - 1).choose k : ℕ) : ℝ) := by
    rw [← Finset.sum_sdiff hsub]
    congr 1
    · calc
        _ = ∑ _i ∈ S \ U, ((U.card.choose k : ℕ) : ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.erase_inter, Finset.erase_eq_of_notMem (Finset.mem_sdiff.mp hi).2]
        _ = _ := by simp
    · calc
        _ = ∑ _i ∈ U, (((U.card - 1).choose k : ℕ) : ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.erase_inter]
          exact_mod_cast congrArg (fun c => c.choose k) (Finset.card_erase_of_mem hi)
        _ = _ := by simp
  have hmul : (U.card : ℝ) * (((U.card - 1).choose k : ℕ) : ℝ) =
      ((U.card : ℝ) - k) * ((U.card.choose k : ℕ) : ℝ) := by
    by_cases h : k ≤ U.card
    · obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : U.card ≠ 0)
      change U.card = c + 1 at hc
      have he := Nat.choose_mul_succ_eq c k
      rw [← hc, show c = U.card - 1 by omega, mul_comm] at he
      have he' : (U.card : ℝ) * (((U.card - 1).choose k : ℕ) : ℝ) =
          ((U.card.choose k : ℕ) : ℝ) * (((U.card - k : ℕ) : ℝ)) := by exact_mod_cast he
      rw [Nat.cast_sub h] at he'
      simpa only [mul_comm] using he'
    · simp [Nat.choose_eq_zero_of_lt (show U.card < k by omega),
        Nat.choose_eq_zero_of_lt (show U.card - 1 < k by omega)]
  rw [hsum, hmul, ← add_mul]
  congr 1
  linarith

private theorem missRatio_step {n : ℕ} (S T : Finset (Fin n)) (k : ℕ)
    (hk : 0 < k) (hks : k < S.card) :
    (∑ i ∈ S, missRatio T k (S.erase i)) = (S.card : ℝ) * missRatio T k S := by
  have hsum : (∑ i ∈ S, missRatio T k (S.erase i)) =
      (∑ i ∈ S, ((S.erase i ∩ T).card.choose k : ℝ)) / (((S.card - 1).choose k : ℕ) : ℝ) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← div_eq_mul_inv, missRatio, Finset.card_erase_of_mem hi]
  rw [hsum, choose_erase_sum S T k hk, missRatio]
  have hp : 0 < ((S.card.choose k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hks.le
  have hq : 0 < (((S.card - 1).choose k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k ≤ S.card - 1 by omega)
  have hrel : (((S.card - 1).choose k : ℕ) : ℝ) * (S.card : ℝ) =
      ((S.card.choose k : ℕ) : ℝ) * ((S.card : ℝ) - k) := by
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S.card ≠ 0)
    change S.card = c + 1 at hc
    have he := Nat.choose_mul_succ_eq c k
    rw [← hc, show c = S.card - 1 by omega] at he
    rw [← Nat.cast_sub hks.le]
    exact_mod_cast he
  field_simp
  calc
    _ = (((S ∩ T).card.choose k : ℕ) : ℝ) * (((S.card.choose k : ℕ) : ℝ) * ((S.card : ℝ) - k)) :=
      by ring
    _ = _ := by rw [← hrel]; ring

private def outsideBlock {r b : ℕ} (i : Fin r) : Finset (Fin (r * b)) :=
  Finset.univ.filter (fun j => (finProdFinEquiv.symm j).1 ≠ i)

private theorem mem_outsideBlock {r b : ℕ} (i : Fin r) (j : Fin (r * b)) :
    j ∈ outsideBlock (b := b) i ↔ (finProdFinEquiv.symm j).1 ≠ i := by simp [outsideBlock]

private theorem blockHitProbability_union {r b : ℕ} (k d : ℕ) (S : Finset (Fin (r * b)))
    (hk : 0 < k) (hS : S.card = d + k) :
    1 - ∑ i : Fin r, missRatio (outsideBlock (b := b) i) k S ≤
      blockHitProbability (r := r) (b := b) d S := by
  classical
  induction d generalizing S with
  | zero =>
    change 1 - ∑ i : Fin r, missRatio (outsideBlock (b := b) i) k S ≤
      if HitsBlocks (r := r) (b := b) S then 1 else 0
    split
    · have hsum : 0 ≤ ∑ i : Fin r, missRatio (outsideBlock (b := b) i) k S := by
        exact Finset.sum_nonneg fun i _ => by unfold missRatio; positivity
      linarith
    · rename_i hmiss
      unfold HitsBlocks at hmiss
      push Not at hmiss
      obtain ⟨i, hi⟩ := hmiss
      have hsub : S ⊆ outsideBlock (b := b) i := by
        intro v hv
        rw [mem_outsideBlock]
        intro he
        apply hi (finProdFinEquiv.symm v).2
        rw [← he]
        simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using hv
      have hval : missRatio (outsideBlock (b := b) i) k S = 1 := by
        unfold missRatio
        simp [Finset.inter_eq_left.mpr hsub, show S.card = k by omega]
      have hsum : (1 : ℝ) ≤ ∑ j : Fin r, missRatio (outsideBlock (b := b) j) k S := by
        rw [← hval]
        exact Finset.single_le_sum (f := fun j => missRatio (outsideBlock (b := b) j) k S)
          (fun _ _ => by unfold missRatio; positivity) (Finset.mem_univ i)
      linarith
  | succ d ih =>
    have hks : k < S.card := by omega
    have hpos : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
    rw [blockHitProbability_step]
    apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hpos)).mpr
    have hsum : (∑ j ∈ S, (1 - ∑ i : Fin r, missRatio (outsideBlock (b := b) i) k (S.erase j))) =
        (1 - ∑ i : Fin r, missRatio (outsideBlock (b := b) i) k S) * (S.card : ℝ) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_comm]
      simp only [missRatio_step S _ k hk hks, ← Finset.mul_sum]
      ring
    rw [mul_comm (2 : ℝ), ← mul_assoc, ← hsum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have h := ih (S.erase j) (by rw [Finset.card_erase_of_mem hj]; omega)
    linarith

private theorem choose_ratio_le_pow (c s k : ℕ) (hcs : c ≤ s) (hks : k ≤ s) :
    (c.choose k : ℝ) / (s.choose k : ℝ) ≤ ((c : ℝ) / (s : ℝ)) ^ k := by
  induction k generalizing c s with
  | zero => simp
  | succ k ih =>
    cases s with
    | zero => omega
    | succ s =>
      cases c with
      | zero => simp
      | succ c =>
        have hcs' : c ≤ s := by omega
        have hks' : k ≤ s := by omega
        have hrat : (c : ℝ) / (s : ℝ) ≤ ((c + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) := by
          by_cases hs : s = 0
          · have hc : c = 0 := by omega
            simp [hs, hc]
          · have hps : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
            have hcsR : (c : ℝ) ≤ s := by exact_mod_cast hcs'
            apply (div_le_div_iff₀ hps (by positivity)).mpr
            push_cast
            nlinarith
        have heq : ((c + 1).choose (k + 1) : ℝ) / ((s + 1).choose (k + 1) : ℝ) =
            (((c + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) * ((c.choose k : ℝ) / (s.choose k : ℝ)) := by
          have hs₁ : (0 : ℝ) < ((s + 1).choose (k + 1) : ℕ) := by
            exact_mod_cast Nat.choose_pos hks
          have hs₂ : (0 : ℝ) < (s.choose k : ℕ) := by exact_mod_cast Nat.choose_pos hks'
          have hc' : ((c + 1 : ℕ) : ℝ) * (c.choose k : ℝ) =
              ((c + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_one_mul_choose_eq c k
          have hs' : ((s + 1 : ℕ) : ℝ) * (s.choose k : ℝ) =
              ((s + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_one_mul_choose_eq s k
          field_simp
          linear_combination ((c + 1).choose (k + 1) : ℝ) * hs' -
            ((s + 1).choose (k + 1) : ℝ) * hc'
        rw [heq, pow_succ, mul_comm _ (((c + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (ih c s hcs' hks').trans (pow_le_pow_left₀ (by positivity) hrat _)

private theorem card_outsideBlock {r b : ℕ} (i : Fin r) :
    (outsideBlock (b := b) i).card = r * b - b := by
  let e : Fin b ≃ {v : Fin (r * b) // (finProdFinEquiv.symm v).1 = i} :=
    { toFun := fun l => ⟨finProdFinEquiv (i, l), by rw [Equiv.symm_apply_apply]⟩
      invFun := fun v => (finProdFinEquiv.symm v.val).2
      left_inv := fun l => by simp only [Equiv.symm_apply_apply]
      right_inv := fun v => Subtype.ext (by
        change finProdFinEquiv (i, (finProdFinEquiv.symm v.val).2) = v.val
        calc
          finProdFinEquiv (i, (finProdFinEquiv.symm v.val).2) =
              finProdFinEquiv (finProdFinEquiv.symm v.val) :=
            congrArg finProdFinEquiv (Prod.ext v.property.symm rfl)
          _ = v.val := Equiv.apply_symm_apply _ _) }
  have h := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_subtype] at h
  have h' := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (r * b)))) (p := fun v => (finProdFinEquiv.symm v).1 = i)
  have htotal : b + (outsideBlock (b := b) i).card = r * b := by
    simpa only [outsideBlock, ← h, Finset.card_univ, Fintype.card_fin] using h'
  omega

/-- Hypergeometric union bound for missing a block when `k` variables survive. -/
theorem andreev_blockHitProbability_ge {r b k : ℕ} (hk : 0 < k) (hkb : k ≤ r * b) :
    1 - (r : ℝ) * (((r * b - b : ℕ) : ℝ) / ((r * b : ℕ) : ℝ)) ^ k ≤
      blockHitProbability (r := r) (b := b) (r * b - k) Finset.univ := by
  apply le_trans _ (blockHitProbability_union k (r * b - k) Finset.univ hk (by
    simp; omega))
  apply sub_le_sub_left
  have h (i : Fin r) : missRatio (outsideBlock (b := b) i) k Finset.univ ≤
      (((r * b - b : ℕ) : ℝ) / ((r * b : ℕ) : ℝ)) ^ k := by
    simp only [missRatio, Finset.univ_inter, card_outsideBlock, Finset.card_univ, Fintype.card_fin]
    exact choose_ratio_le_pow _ _ _ (Nat.sub_le _ _) hkb
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

private theorem coupon_decay (r : ℕ) (hr : 2 ≤ r) :
    (((r : ℝ) - 1) / (r : ℝ)) ^ r ≤ 1 / 2 := by
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hpos : 0 < (r : ℝ) - 1 := by linarith
  have hrpos : 0 < (r : ℝ) := by positivity
  have ha : 0 ≤ 1 / ((r : ℝ) - 1) := by positivity
  have hBern := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / ((r : ℝ) - 1) by linarith) r
  have ht : (1 : ℝ) ≤ (r : ℝ) * (1 / ((r : ℝ) - 1)) := by
    rw [mul_one_div]
    exact (le_div_iff₀ hpos).mpr (by linarith)
  have htwo : (2 : ℝ) ≤ (1 + 1 / ((r : ℝ) - 1)) ^ r := by
    linarith
  have hm := mul_le_mul_of_nonneg_right htwo
    (pow_nonneg (div_nonneg hpos.le hrpos.le) r)
  rw [← mul_pow, show (1 + 1 / ((r : ℝ) - 1)) * (((r : ℝ) - 1) / (r : ℝ)) = 1 by
    field_simp; ring, one_pow] at hm
  linarith

/-- The survivor count used for the explicit Andreev bound. -/
def andreevSurvivors (r : ℕ) : ℕ := r * Nat.clog 2 (2 * r)

theorem andreev_blockHitProbability_ge_half {r b : ℕ} (hr : 2 ≤ r)
    (hk : andreevSurvivors r ≤ r * b) :
    (1 / 2 : ℝ) ≤
      blockHitProbability (r := r) (b := b) (r * b - andreevSurvivors r) Finset.univ := by
  let e := Nat.clog 2 (2 * r)
  have he : 2 * r ≤ 2 ^ e := Nat.le_pow_clog (by decide) _
  have he' : 0 < e := by
    by_contra! hh
    have hz : e = 0 := by omega
    rw [hz, pow_zero] at he
    omega
  have hk' : 0 < andreevSurvivors r := Nat.mul_pos (by omega) he'
  have hb : 0 < b := by
    by_contra! hh
    have hz : b = 0 := by omega
    rw [hz, mul_zero] at hk
    omega
  have hcast : (((r * b - b : ℕ) : ℝ) / ((r * b : ℕ) : ℝ)) =
      (((r : ℝ) - 1) / (r : ℝ)) := by
    have hbr : b ≤ r * b := by
      simpa using Nat.mul_le_mul_right b (show 1 ≤ r by omega)
    have hbr' : 0 < (b : ℝ) := by exact_mod_cast hb
    have hrr : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    rw [Nat.cast_sub hbr]
    push_cast
    field_simp
  refine le_trans ?_ (andreev_blockHitProbability_ge hk' hk)
  rw [hcast, andreevSurvivors, pow_mul]
  have hnonneg : 0 ≤ (((r : ℝ) - 1) / (r : ℝ)) ^ r := by
    have hh : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    positivity
  have hpow := pow_le_pow_left₀ hnonneg (coupon_decay r hr) e
  have hden : (2 : ℝ) * r ≤ (2 : ℝ) ^ e := by exact_mod_cast he
  have hbound : (r : ℝ) * (1 / 2 : ℝ) ^ e ≤ 1 / 2 := by
    rw [div_pow, one_pow, mul_one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have h := (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg r)).trans hbound
  linarith

/-- The unconditional squared formula bound. With `r * b` comparable to `2^r`, the
leaf-size scale is `N^(5/2) / ((log N)^(5/2) * (log log N)^(3/2))`. -/
theorem andreev_formula_superquadratic {r b : ℕ} (hr : 6 ≤ r)
    (hk : andreevSurvivors r ≤ r * b) (p : DeMorganFormula (2 ^ r + r * b))
    (hp : ∀ y x, p.eval (andreevInput y x) = andreevFn r b y x) :
    (((2 ^ r / (4 * r) : ℕ) : ℝ) / 2) ^ 2 * ((r * b : ℕ) : ℝ) ^ 3 ≤
      (andreevSurvivors r : ℝ) ^ 3 * (p.leafSize : ℝ) ^ 2 := by
  obtain ⟨y, hy⟩ := exists_andreev_hard_table r hr
  have hL : 2 ≤ 2 ^ r / (4 * r) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    have h := eight_mul_le_two_pow r hr
    omega)
  have hk' : 0 < andreevSurvivors r := by
    have he := Nat.le_pow_clog (show 1 < 2 by decide) (2 * r)
    have hep : 0 < Nat.clog 2 (2 * r) := by
      by_contra! h0
      rw [show Nat.clog 2 (2 * r) = 0 by omega, pow_zero] at he
      omega
    exact Nat.mul_pos (by omega) hep
  have h := andreev_formula_lower_exact hy hL (r * b - andreevSurvivors r) (by omega) p hp
  have hhalf := andreev_blockHitProbability_ge_half (b := b) (show 2 ≤ r by omega) hk
  have hm : 0 ≤ ((2 ^ r / (4 * r) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hhalf hm
  have hsq := (sq_le_sq₀ (mul_nonneg hm (by norm_num)) (mul_nonneg hm ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hhalf))).mpr hmul
  rw [mul_one_div] at hsq
  rw [show r * b - (r * b - andreevSurvivors r) = andreevSurvivors r by omega] at h
  exact (mul_le_mul_of_nonneg_right hsq (by positivity)).trans h

private theorem concrete_andreev_budget : andreevSurvivors 128 ≤ 128 * 2 ^ 121 := by decide

private theorem concrete_andreev_leaf_floor (L : ℕ)
    (h : (((2 ^ 128 / (4 * 128) : ℕ) : ℝ) / 2) ^ 2 * ((128 * 2 ^ 121 : ℕ) : ℝ) ^ 3 ≤
      (andreevSurvivors 128 : ℝ) ^ 3 * (L : ℝ) ^ 2) :
    (2 ^ 128 + 128 * 2 ^ 121) ^ 2 < L := by
  by_contra! hL
  have hreal : (L : ℝ) ≤ ((2 ^ 128 + 128 * 2 ^ 121 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hL
  have hbad := h.trans (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (by positivity) (by positivity)).mpr hreal) (by positivity))
  rw [show andreevSurvivors 128 = 1024 by decide] at hbad
  norm_num at hbad

/-- A concrete balanced Andreev function whose leaf complexity exceeds the square of its
total bit input length. -/
theorem andreev_superquadratic_beats_n_sq (p : DeMorganFormula (2 ^ 128 + 128 * 2 ^ 121))
    (hp : ∀ y x, p.eval (andreevInput y x) = andreevFn 128 (2 ^ 121) y x) :
    (2 ^ 128 + 128 * 2 ^ 121) ^ 2 < p.leafSize :=
  concrete_andreev_leaf_floor _ (andreev_formula_superquadratic (by decide) concrete_andreev_budget p hp)

/-! ### Monotone Karchmer–Wigderson -/

inductive MonotoneFormula (n : ℕ) where
  | var : Fin n → MonotoneFormula n
  | const : Bool → MonotoneFormula n
  | and : MonotoneFormula n → MonotoneFormula n → MonotoneFormula n
  | or : MonotoneFormula n → MonotoneFormula n → MonotoneFormula n

namespace MonotoneFormula

variable {n : ℕ}

def eval : MonotoneFormula n → Cube n → Bool
  | .var i, x => x i
  | .const b, _ => b
  | .and p q, x => p.eval x && q.eval x
  | .or p q, x => p.eval x || q.eval x

def depth : MonotoneFormula n → ℕ
  | .var _ | .const _ => 0
  | .and p q | .or p q => max p.depth q.depth + 1

/-- Count variable leaves, with multiplicity. -/
def leafSize : MonotoneFormula n → ℕ
  | .var _ => 1
  | .const _ => 0
  | .and p q | .or p q => p.leafSize + q.leafSize

theorem leafSize_le_two_pow_depth (p : MonotoneFormula n) : p.leafSize ≤ 2 ^ p.depth := by
  induction p with
  | var | const => simp [leafSize, depth]
  | and p q hp hq | or p q hp hq =>
    have h₁ := hp.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left p.depth q.depth))
    have h₂ := hq.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right p.depth q.depth))
    simp only [leafSize, depth, pow_succ]
    omega

end MonotoneFormula

def MonoKWRel {n : ℕ} (f : Cube n → Bool) (x : OneInputs f) (y : ZeroInputs f)
    (i : Fin n) : Prop :=
  x.val i = true ∧ y.val i = false

/-- The optional output gives a label for unreachable leaves, even when the input width is zero.
Every reached leaf must return a coordinate. -/
abbrev MonoKWProtocol {n : ℕ} (f : Cube n → Bool) :=
  CommProtocol (OneInputs f) (ZeroInputs f) (Option (Fin n))

def MonoKWValid {n : ℕ} {f : Cube n → Bool} (P : MonoKWProtocol f) : Prop :=
  ∀ x y, ∃ i, P.eval x y = some i ∧ MonoKWRel f x y i

private def monotoneProtocol {n : ℕ} :
    MonotoneFormula n → CommProtocol (Cube n) (Cube n) (Option (Fin n))
  | .const _ => .leaf none
  | .var i => .leaf (some i)
  | .and p q => .bob (fun y => !p.eval y) (monotoneProtocol p) (monotoneProtocol q)
  | .or p q => .alice p.eval (monotoneProtocol p) (monotoneProtocol q)

private theorem monotoneProtocol_depth {n : ℕ} (p : MonotoneFormula n) :
    (monotoneProtocol p).depth = p.depth := by
  induction p <;> simp [monotoneProtocol, CommProtocol.depth, MonotoneFormula.depth, *]

private theorem monotoneProtocol_valid {n : ℕ} (p : MonotoneFormula n)
    (x y : Cube n) (hx : p.eval x = true) (hy : p.eval y = false) :
    ∃ i, (monotoneProtocol p).eval x y = some i ∧ x i = true ∧ y i = false := by
  induction p with
  | const b => cases b <;> simp_all [MonotoneFormula.eval]
  | var i => exact ⟨i, rfl, hx, hy⟩
  | and p q hp hq | or p q hp hq =>
    cases hpx : p.eval x <;> cases hpy : p.eval y <;>
      cases hqx : q.eval x <;> cases hqy : q.eval y <;>
      simp_all [MonotoneFormula.eval, monotoneProtocol, CommProtocol.eval]

private theorem monotoneSeparatingFormula {n : ℕ} {X Y : Type*}
    (a : X → Cube n) (b : Y → Cube n) (P : CommProtocol X Y (Option (Fin n)))
    (A : Set X) (B : Set Y)
    (hP : ∀ x ∈ A, ∀ y ∈ B, ∃ i, P.eval x y = some i ∧ a x i = true ∧ b y i = false) :
    ∃ p : MonotoneFormula n, (∀ x ∈ A, p.eval (a x) = true) ∧
      (∀ y ∈ B, p.eval (b y) = false) ∧ p.depth ≤ P.depth := by
  induction P generalizing A B with
  | leaf o =>
    by_cases ha : A.Nonempty
    · by_cases hb : B.Nonempty
      · obtain ⟨x₀, hx₀⟩ := ha
        obtain ⟨y₀, hy₀⟩ := hb
        obtain ⟨i, hi, _, _⟩ := hP x₀ hx₀ y₀ hy₀
        change o = some i at hi
        subst o
        refine ⟨.var i, ?_, ?_, Nat.le_refl 0⟩
        · intro x hx
          obtain ⟨j, hj, ha, _⟩ := hP x hx y₀ hy₀
          have hij : i = j := Option.some.inj hj
          exact hij ▸ ha
        · intro y hy
          obtain ⟨j, hj, _, hb⟩ := hP x₀ hx₀ y hy
          have hij : i = j := Option.some.inj hj
          exact hij ▸ hb
      · exact ⟨.const true, fun _ _ => rfl, fun y hy => (hb ⟨y, hy⟩).elim, Nat.le_refl 0⟩
    · exact ⟨.const false, fun x hx => (ha ⟨x, hx⟩).elim, fun _ _ => rfl, Nat.le_refl 0⟩
  | alice t P Q ihP ihQ =>
    obtain ⟨p, hp₁, hp₀, hpd⟩ := ihP {x | x ∈ A ∧ t x = true} B
      (fun x hx y hy => by simpa [CommProtocol.eval, hx.2] using hP x hx.1 y hy)
    obtain ⟨q, hq₁, hq₀, hqd⟩ := ihQ {x | x ∈ A ∧ t x = false} B
      (fun x hx y hy => by simpa [CommProtocol.eval, hx.2] using hP x hx.1 y hy)
    refine ⟨.or p q, ?_, ?_, Nat.succ_le_succ (max_le_max hpd hqd)⟩
    · intro x hx
      cases h : t x
      · simp [MonotoneFormula.eval, hq₁ x ⟨hx, h⟩]
      · simp [MonotoneFormula.eval, hp₁ x ⟨hx, h⟩]
    · intro y hy
      simp [MonotoneFormula.eval, hp₀ y hy, hq₀ y hy]
  | bob t P Q ihP ihQ =>
    obtain ⟨p, hp₁, hp₀, hpd⟩ := ihP A {y | y ∈ B ∧ t y = true}
      (fun x hx y hy => by simpa [CommProtocol.eval, hy.2] using hP x hx y hy.1)
    obtain ⟨q, hq₁, hq₀, hqd⟩ := ihQ A {y | y ∈ B ∧ t y = false}
      (fun x hx y hy => by simpa [CommProtocol.eval, hy.2] using hP x hx y hy.1)
    refine ⟨.and p q, ?_, ?_, Nat.succ_le_succ (max_le_max hpd hqd)⟩
    · intro x hx
      simp [MonotoneFormula.eval, hp₁ x hx, hq₁ x hx]
    · intro y hy
      cases h : t y
      · simp [MonotoneFormula.eval, hq₀ y ⟨hy, h⟩]
      · simp [MonotoneFormula.eval, hp₀ y ⟨hy, h⟩]

/-- The equivalence holds for all Boolean functions, including the empty input cube. -/
theorem monotone_kw_exact_depth_iff {n d : ℕ} (f : Cube n → Bool) :
    (∃ p : MonotoneFormula n, (∀ x, p.eval x = f x) ∧ p.depth ≤ d) ↔
      ∃ P : MonoKWProtocol f, MonoKWValid P ∧ P.depth ≤ d := by
  constructor
  · rintro ⟨p, hp, hd⟩
    let P : MonoKWProtocol f := (monotoneProtocol p).comap Subtype.val Subtype.val
    refine ⟨P, ?_, by simpa [P, monotoneProtocol_depth] using hd⟩
    intro x y
    simpa [P, MonoKWRel] using
      monotoneProtocol_valid p x.val y.val ((hp _).trans x.property) ((hp _).trans y.property)
  · rintro ⟨P, hP, hd⟩
    obtain ⟨p, hp₁, hp₀, hpd⟩ := monotoneSeparatingFormula Subtype.val Subtype.val P
      Set.univ Set.univ (fun x _ y _ => hP x y)
    refine ⟨p, ?_, hpd.trans hd⟩
    intro x
    cases h : f x
    · exact hp₀ ⟨x, h⟩ trivial
    · exact hp₁ ⟨x, h⟩ trivial

private def mapProtocolOutput {X Y O O' : Type*} (f : O → O') :
    CommProtocol X Y O → CommProtocol X Y O'
  | .leaf o => .leaf (f o)
  | .alice t p q => .alice t (mapProtocolOutput f p) (mapProtocolOutput f q)
  | .bob t p q => .bob t (mapProtocolOutput f p) (mapProtocolOutput f q)

private theorem mapProtocolOutput_eval {X Y O O' : Type*} (f : O → O')
    (P : CommProtocol X Y O) (x : X) (y : Y) :
    (mapProtocolOutput f P).eval x y = f (P.eval x y) := by
  induction P with
  | leaf => rfl
  | alice t P Q hP hQ => cases hx : t x <;> simp [mapProtocolOutput, CommProtocol.eval, hx, hP, hQ]
  | bob t P Q hP hQ => cases hy : t y <;> simp [mapProtocolOutput, CommProtocol.eval, hy, hP, hQ]

private theorem mapProtocolOutput_depth {X Y O O' : Type*} (f : O → O')
    (P : CommProtocol X Y O) : (mapProtocolOutput f P).depth = P.depth := by
  induction P <;> simp [mapProtocolOutput, CommProtocol.depth, *]

/-- With a coordinate available for unreachable leaves, the protocol can return `Fin n`
directly. -/
theorem monotone_kw_exact_coordinate_depth_iff {n d : ℕ} (i : Fin n) (f : Cube n → Bool) :
    (∃ p : MonotoneFormula n, (∀ x, p.eval x = f x) ∧ p.depth ≤ d) ↔
      ∃ P : CommProtocol (OneInputs f) (ZeroInputs f) (Fin n),
        (∀ x y, MonoKWRel f x y (P.eval x y)) ∧ P.depth ≤ d := by
  rw [monotone_kw_exact_depth_iff]
  constructor
  · rintro ⟨P, hP, hd⟩
    refine ⟨mapProtocolOutput (fun o => o.getD i) P, ?_, by rwa [mapProtocolOutput_depth]⟩
    intro x y
    obtain ⟨j, hj, hr⟩ := hP x y
    simpa only [mapProtocolOutput_eval, hj, Option.getD_some] using hr
  · rintro ⟨P, hP, hd⟩
    refine ⟨mapProtocolOutput some P, ?_, by rwa [mapProtocolOutput_depth]⟩
    intro x y
    exact ⟨P.eval x y, mapProtocolOutput_eval some P x y, hP x y⟩

open Cslib.Circuits MonotoneCircuitFloor

private def monotoneGate (op : Monotone.Op) :
    Circuit Monotone.signature (Monotone.signature.Arity op) 1 :=
  ⟨.gate .empty ⟨op, Wire.input⟩, fun _ => .gate 0⟩

private def monotoneCircuit {n : ℕ} : MonotoneFormula n → Circuit Monotone.signature n 1
  | .var i => Circuit.wiring Monotone.signature (fun _ => i)
  | .const b => ⟨.gate .empty ⟨.const b, Fin.elim0⟩, fun _ => .gate 0⟩
  | .and p q => (monotoneGate .and).comp ((monotoneCircuit p).append (monotoneCircuit q))
  | .or p q => (monotoneGate .or).comp ((monotoneCircuit p).append (monotoneCircuit q))

private theorem monotoneGate_eval (op : Monotone.Op) (x : Fin (Monotone.signature.Arity op) → Bool) :
    (monotoneGate op).eval Monotone.interpretation x 0 = Monotone.interpretation op x := rfl

private theorem monotoneCircuit_eval {n : ℕ} (p : MonotoneFormula n) (x : Cube n) :
    (monotoneCircuit p).eval Monotone.interpretation x 0 = p.eval x := by
  induction p with
  | const | var => rfl
  | and p q hp hq | or p q hp hq =>
    simp [monotoneCircuit, Circuit.eval_comp, Circuit.eval_append, monotoneGate_eval,
      Monotone.interpretation, MonotoneFormula.eval, ← hp, ← hq]
    rfl

private theorem monotoneCircuit_size_lt {n : ℕ} (p : MonotoneFormula n) :
    (monotoneCircuit p).size < 2 ^ (p.depth + 1) := by
  induction p with
  | const | var => simp [monotoneCircuit, MonotoneFormula.depth, Circuit.wiring]
  | and p q hp hq | or p q hp hq =>
    have h₁ := hp.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.succ_le_succ (le_max_left p.depth q.depth)))
    have h₂ := hq.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.succ_le_succ (le_max_right p.depth q.depth)))
    simp only [monotoneCircuit, Circuit.size_comp, Circuit.size_append, monotoneGate,
      MonotoneFormula.depth]
    rw [show max p.depth q.depth + 1 + 1 = (max p.depth q.depth + 1) + 1 by rfl, pow_succ]
    omega

theorem monotone_kw_depth_ge_log_clique (t : ℕ) (ht : 6 ≤ t)
    (P : MonoKWProtocol (cliqueFn (2 ^ (9 * t + 2)) (2 ^ (2 * t + 2))))
    (hP : MonoKWValid P) : t * 2 ^ t ≤ P.depth := by
  obtain ⟨p, hp, hd⟩ := (monotone_kw_exact_depth_iff _).mpr ⟨P, hP, le_rfl⟩
  let C : MonotoneCircuit _ := ⟨(monotoneCircuit p).program, (monotoneCircuit p).outputs 0⟩
  have hC x : C.eval x = (cliqueFn (2 ^ (9 * t + 2)) (2 ^ (2 * t + 2))) x :=
    (monotoneCircuit_eval p x).trans (hp x)
  have h := (razborov_clique_exp_family_lower t ht C hC).2.trans_lt (monotoneCircuit_size_lt p)
  exact (Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h)).trans hd

theorem monotone_kw_depth_ge_384 (P : MonoKWProtocol (cliqueFn (2 ^ 56) (2 ^ 14)))
    (hP : MonoKWValid P) : 384 ≤ P.depth :=
  monotone_kw_depth_ge_log_clique 6 (by decide) P hP

/-! ### Compressed secp256k1 inputs -/

open AC0ECBridge CircuitDefs Secp256k1

/-- Read the table at the address formed by the discrete-log low bits of the block sums. -/
noncomputable def secp256k1AndreevLookup (r b : ℕ) (y : Cube (2 ^ r))
    (points : Fin r → Fin b → Secp256k1.Subgroup) : Bool :=
  y (andreevAddress r (fun i => decide (secpDlog (secpIterAdd b (points i)) % 2 = 1)))

/-- Pack the table followed by the compressed encodings in block order. -/
noncomputable def secp256k1AndreevInput {r b : ℕ} (y : Cube (2 ^ r))
    (points : Fin r → Fin b → Secp256k1.Subgroup) : Cube (2 ^ r + (r * b) * 257) :=
  fun j => (finSumFinEquiv.symm j).elim y (encodeCompressedSecpTuple (fun k =>
    points (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))

theorem secp256k1AndreevLookup_bitToSecp {r b : ℕ} (hb : b < Secp256k1.n)
    (y : Cube (2 ^ r)) (x : Fin r → Cube b) :
    secp256k1AndreevLookup r b y (fun i j => bitToSecp (x i j)) = andreevFn r b y x := by
  unfold secp256k1AndreevLookup andreevFn
  congr 2
  funext i
  rw [secpIterAdd_bitToSecp, secpDlog_nsmul_gen, countP_eq_sum_toNat]
  · rfl
  · exact (List.countP_le_length (l := List.finRange b)).trans_lt (by simpa using hb)

/-- Each compressed encoding bit restricts to a constant or one signed block bit. -/
noncomputable def secpAndreevSubst {r b : ℕ} (j : Fin (2 ^ r + (r * b) * 257)) :
    DeMorganFormula (2 ^ r + r * b) :=
  match finSumFinEquiv.symm j with
  | .inl t => .var (finSumFinEquiv (.inl t))
  | .inr k =>
    let v : Fin (r * b) := ⟨k.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩
    let c : Fin 257 := ⟨k.val % 257, Nat.mod_lt _ (by decide)⟩
    let i := finSumFinEquiv (.inr v)
    match encodeCompressedSecpPoint 0 c, encodeCompressedSecpPoint Secp256k1.gen c with
    | false, false => .const false
    | false, true => .var i
    | true, false => .not (.var i)
    | true, true => .const true

theorem secpAndreevSubst_leafSize_le {r b : ℕ} (j : Fin (2 ^ r + (r * b) * 257)) :
    (secpAndreevSubst j).leafSize ≤ 1 := by
  unfold secpAndreevSubst
  split
  · simp
  · dsimp only
    split <;> simp

theorem secpAndreevSubst_eval {r b : ℕ} (y : Cube (2 ^ r)) (x : Fin r → Cube b) :
    (fun j => (secpAndreevSubst j).eval (andreevInput y x)) =
      secp256k1AndreevInput y (fun i j => bitToSecp (x i j)) := by
  funext j
  cases hk : finSumFinEquiv.symm j with
  | inl t => simp [secpAndreevSubst, secp256k1AndreevInput, hk, andreevInput, DeMorganFormula.eval]
  | inr k =>
    simp only [secpAndreevSubst, secp256k1AndreevInput, hk, Sum.elim_inr, encodeCompressedSecpTuple]
    let v : Fin (r * b) := ⟨k.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩
    let c : Fin 257 := ⟨k.val % 257, Nat.mod_lt _ (by decide)⟩
    let j' := finSumFinEquiv (.inr (α := Fin (2 ^ r)) v)
    let bit := x (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2
    change (match encodeCompressedSecpPoint 0 c, encodeCompressedSecpPoint Secp256k1.gen c with
      | false, false => DeMorganFormula.const false
      | false, true => .var j'
      | true, false => .not (.var j')
      | true, true => .const true).eval (andreevInput y x) = encodeCompressedSecpPoint (bitToSecp bit) c
    have h : andreevInput y x j' = bit := by simp [andreevInput, j', bit]
    cases h₀ : encodeCompressedSecpPoint 0 c <;>
      cases h₁ : encodeCompressedSecpPoint Secp256k1.gen c <;> cases hx : bit <;>
      simp [h₀, h₁, hx, h, bitToSecp, DeMorganFormula.eval]

/-- Every compressed-lookup formula pulls back to a Boolean Andreev formula of at most the
same leaf size, for block lengths below the group order. -/
theorem secp256k1_andreev_formula_pullback {r b : ℕ} (hb : b < Secp256k1.n)
    (p : DeMorganFormula (2 ^ r + (r * b) * 257))
    (hp : ∀ y points, p.eval (secp256k1AndreevInput y points) = secp256k1AndreevLookup r b y points) :
    ∃ q : DeMorganFormula (2 ^ r + r * b),
      (∀ y x, q.eval (andreevInput y x) = andreevFn r b y x) ∧ q.leafSize ≤ p.leafSize := by
  refine ⟨p.subst secpAndreevSubst, ?_, p.leafSize_subst_le _ secpAndreevSubst_leafSize_le⟩
  intro y x
  rw [DeMorganFormula.eval_subst, secpAndreevSubst_eval, hp, secp256k1AndreevLookup_bitToSecp hb]

/-- Transfer the exact probability-dependent Andreev floor to compressed point encodings. -/
theorem secp256k1_andreev_formula_lower_exact {r b L : ℕ} {y : Cube (2 ^ r)} (hy : HardTable L y)
    (hL : 2 ≤ L) (hb : b < Secp256k1.n) (d : ℕ) (hd : d < r * b)
    (p : DeMorganFormula (2 ^ r + (r * b) * 257))
    (hp : ∀ y points, p.eval (secp256k1AndreevInput y points) = secp256k1AndreevLookup r b y points) :
    ((L : ℝ) * blockHitProbability (r := r) (b := b) d Finset.univ) ^ 2 * ((r * b : ℕ) : ℝ) ^ 3 ≤
      (((r * b - d : ℕ) : ℝ)) ^ 3 * (p.leafSize : ℝ) ^ 2 := by
  obtain ⟨q, hq, hsize⟩ := secp256k1_andreev_formula_pullback hb p hp
  have hle : (q.leafSize : ℝ) ≤ (p.leafSize : ℝ) := by exact_mod_cast hsize
  exact (andreev_formula_lower_exact hy hL d hd q hq).trans
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) (by positivity)).mpr hle) (by positivity))

/-- Unconditional Andreev formula bound in the compressed secp256k1 encoding. -/
theorem secp256k1_andreev_formula_superquadratic {r b : ℕ} (hr : 6 ≤ r)
    (hk : andreevSurvivors r ≤ r * b) (hb : b < Secp256k1.n)
    (p : DeMorganFormula (2 ^ r + (r * b) * 257))
    (hp : ∀ y points, p.eval (secp256k1AndreevInput y points) = secp256k1AndreevLookup r b y points) :
    (((2 ^ r / (4 * r) : ℕ) : ℝ) / 2) ^ 2 * ((r * b : ℕ) : ℝ) ^ 3 ≤
      (andreevSurvivors r : ℝ) ^ 3 * (p.leafSize : ℝ) ^ 2 := by
  obtain ⟨q, hq, hsize⟩ := secp256k1_andreev_formula_pullback hb p hp
  have hle : (q.leafSize : ℝ) ≤ (p.leafSize : ℝ) := by exact_mod_cast hsize
  exact (andreev_formula_superquadratic hr hk q hq).trans
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) (by positivity)).mpr hle) (by positivity))

theorem secp256k1_andreev_beats_point_count_sq
    (p : DeMorganFormula (2 ^ 128 + (128 * 2 ^ 121) * 257))
    (hp : ∀ y points, p.eval (secp256k1AndreevInput y points) =
      secp256k1AndreevLookup 128 (2 ^ 121) y points) :
    (128 * 2 ^ 121) ^ 2 < p.leafSize :=
  (Nat.pow_le_pow_left (Nat.le_add_left _ _) 2).trans_lt (concrete_andreev_leaf_floor _
    (secp256k1_andreev_formula_superquadratic (by decide) concrete_andreev_budget (by decide) p hp))

end RhoFloor.AndreevShrinkageFloor
