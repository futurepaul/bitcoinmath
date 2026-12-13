module

public import RhoFloor.CommunicationFloor
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace RhoFloor.FormulaHittingFloor.DeMorganFormula

/-- Gate depth, counting negation as one gate and inputs and constants as depth zero. -/
def depth {n : ℕ} : DeMorganFormula n → ℕ
  | .const _ | .var _ => 0
  | .not p => p.depth + 1
  | .and p q | .or p q => max p.depth q.depth + 1

end RhoFloor.FormulaHittingFloor.DeMorganFormula

namespace RhoFloor.ParallelNCFloor

open FormulaHittingFloor
open scoped BigOperators

section Formulas

open DeMorganFormula

variable {n : ℕ}

/-- An occurrence of a subformula, recording which branch to follow at each binary gate. -/
inductive Subformula : DeMorganFormula n → DeMorganFormula n → Type
  | root (p : DeMorganFormula n) : Subformula p p
  | not {p q : DeMorganFormula n} : Subformula p q → Subformula p.not q
  | andLeft {p q : DeMorganFormula n} (r : DeMorganFormula n) :
      Subformula p q → Subformula (p.and r) q
  | andRight {p q : DeMorganFormula n} (r : DeMorganFormula n) :
      Subformula p q → Subformula (r.and p) q
  | orLeft {p q : DeMorganFormula n} (r : DeMorganFormula n) :
      Subformula p q → Subformula (p.or r) q
  | orRight {p q : DeMorganFormula n} (r : DeMorganFormula n) :
      Subformula p q → Subformula (r.or p) q

/-- Replace exactly the occurrence indicated by the witness. -/
def substSubformula {p q : DeMorganFormula n} :
    Subformula p q → DeMorganFormula n → DeMorganFormula n
  | .root _, t => t
  | .not h, t => (substSubformula h t).not
  | .andLeft r h, t => (substSubformula h t).and r
  | .andRight r h, t => r.and (substSubformula h t)
  | .orLeft r h, t => (substSubformula h t).or r
  | .orRight r h, t => r.or (substSubformula h t)

theorem substSubformula_leafSize {p q : DeMorganFormula n} (h : Subformula p q)
    (t : DeMorganFormula n) :
    (substSubformula h t).leafSize + q.leafSize = p.leafSize + t.leafSize := by
  induction h <;> simp only [substSubformula, leafSize_not, leafSize_and, leafSize_or] <;> omega

private theorem substSubformula_eval_of_eq {p q : DeMorganFormula n} (h : Subformula p q)
    (t : DeMorganFormula n) (x : Fin n → Bool) (ht : t.eval x = q.eval x) :
    (substSubformula h t).eval x = p.eval x := by
  induction h <;> simp only [substSubformula, eval, *]

theorem substSubformula_eval {p q : DeMorganFormula n} (h : Subformula p q)
    (x : Fin n → Bool) :
    p.eval x = ((q.eval x && (substSubformula h (.const true)).eval x) ||
      (!(q.eval x) && (substSubformula h (.const false)).eval x)) := by
  cases hq : q.eval x
  · simpa [hq] using (substSubformula_eval_of_eq h (.const false) x hq.symm).symm
  · simpa [hq] using (substSubformula_eval_of_eq h (.const true) x hq.symm).symm

private theorem separator {lo hi : ℕ} (hinterval : 2 * lo ≤ hi + 2) (hhi : 1 ≤ hi)
    (p : DeMorganFormula n) (hp : lo ≤ p.leafSize) :
    ∃ q : DeMorganFormula n, Nonempty (Subformula p q) ∧ lo ≤ q.leafSize ∧ q.leafSize ≤ hi := by
  induction p with
  | const b => exact ⟨_, ⟨.root _⟩, hp, by simp⟩
  | var i =>
    refine ⟨_, ⟨.root _⟩, hp, ?_⟩
    simp only [leafSize_var] at *
    omega
  | not p ih =>
    obtain ⟨q, ⟨h⟩, hl, hu⟩ := ih hp
    exact ⟨q, ⟨.not h⟩, hl, hu⟩
  | and p q ihp ihq | or p q ihp ihq =>
    by_cases h : p.leafSize + q.leafSize ≤ hi
    · exact ⟨_, ⟨.root _⟩, hp, h⟩
    · by_cases hl : lo ≤ p.leafSize
      · obtain ⟨t, ⟨ht⟩, htl, htu⟩ := ihp hl
        exact ⟨t, ⟨by first | exact .andLeft q ht | exact .orLeft q ht⟩, htl, htu⟩
      · have hr : lo ≤ q.leafSize := by omega
        obtain ⟨t, ⟨ht⟩, htl, htu⟩ := ihq hr
        exact ⟨t, ⟨by first | exact .andRight p ht | exact .orRight p ht⟩, htl, htu⟩

/-- A subformula with at least a third and at most two thirds of the variable leaves. -/
theorem exists_balanced_subformula (p : DeMorganFormula n) (hp : 2 ≤ p.leafSize) :
    ∃ q : DeMorganFormula n, Nonempty (Subformula p q) ∧
      (p.leafSize + 2) / 3 ≤ q.leafSize ∧ q.leafSize ≤ 2 * p.leafSize / 3 :=
  separator (by omega) (by omega) p (by omega)

private theorem literalTree_depth (p : LiteralTree n) :
    p.toFormula.depth + 1 ≤ 2 * p.toFormula.leafSize := by
  induction p with
  | lit b i => cases b <;> simp [LiteralTree.toFormula, depth]
  | and p q ihp ihq | or p q ihp ihq =>
    simp only [LiteralTree.toFormula, depth, leafSize_and, leafSize_or]
    omega

private theorem shallow_of_leafSize_le_one (p : DeMorganFormula n) (hp : p.leafSize ≤ 1) :
    ∃ q : DeMorganFormula n, (∀ x, q.eval x = p.eval x) ∧ q.depth ≤ 1 := by
  refine ⟨fromReduced (p.reduce false), fun x => ?_, ?_⟩
  · simpa using p.reduce_eval false x
  · have hsize := (p.reduce_leafSize_le false).trans hp
    cases h : p.reduce false with
    | inl b => simp [fromReduced, depth]
    | inr t =>
      rw [h] at hsize
      have ht := literalTree_depth t
      change t.toFormula.leafSize ≤ 1 at hsize
      change t.toFormula.depth ≤ 1
      omega

private theorem balance_step (p : DeMorganFormula n) (d : ℕ)
    (h : ∀ q : DeMorganFormula n, q.leafSize ≤ 2 * p.leafSize / 3 →
      ∃ t : DeMorganFormula n, (∀ x, t.eval x = q.eval x) ∧ t.depth ≤ d) :
    ∃ t : DeMorganFormula n, (∀ x, t.eval x = p.eval x) ∧ t.depth ≤ d + 3 := by
  by_cases hp : 2 ≤ p.leafSize
  · obtain ⟨q, ⟨occ⟩, hlow, hupp⟩ := exists_balanced_subformula p hp
    obtain ⟨a, ha, hda⟩ := h q hupp
    have hs (b : Bool) : (substSubformula occ (.const b)).leafSize ≤ 2 * p.leafSize / 3 := by
      have he := substSubformula_leafSize occ (.const b)
      simp only [leafSize_const, Nat.add_zero] at he
      omega
    obtain ⟨b, hb, hdb⟩ := h _ (hs true)
    obtain ⟨c, hc, hdc⟩ := h _ (hs false)
    refine ⟨(a.and b).or (a.not.and c), fun x => ?_, ?_⟩
    · simpa only [eval, ha, hb, hc] using (substSubformula_eval occ x).symm
    · simp only [depth]
      omega
  · obtain ⟨q, he, hd⟩ := shallow_of_leafSize_le_one p (by omega)
    exact ⟨q, he, by omega⟩

private theorem balance_pow (k : ℕ) :
    (∀ p : DeMorganFormula n, p.leafSize ≤ 2 ^ k →
      ∃ q : DeMorganFormula n, (∀ x, q.eval x = p.eval x) ∧ q.depth ≤ 6 * k + 1) ∧
    (∀ p : DeMorganFormula n, 2 * p.leafSize ≤ 3 * 2 ^ k →
      ∃ q : DeMorganFormula n, (∀ x, q.eval x = p.eval x) ∧ q.depth ≤ 6 * k + 4) := by
  have step {k : ℕ}
      (ih : ∀ p : DeMorganFormula n, p.leafSize ≤ 2 ^ k →
        ∃ q : DeMorganFormula n, (∀ x, q.eval x = p.eval x) ∧ q.depth ≤ 6 * k + 1)
      (p : DeMorganFormula n) (hp : 2 * p.leafSize ≤ 3 * 2 ^ k) :
      ∃ q : DeMorganFormula n, (∀ x, q.eval x = p.eval x) ∧ q.depth ≤ 6 * k + 4 :=
    balance_step p (6 * k + 1) fun q hq => ih q (by omega)
  induction k with
  | zero =>
    have base : ∀ p : DeMorganFormula n, p.leafSize ≤ 2 ^ 0 →
        ∃ q : DeMorganFormula n, (∀ x, q.eval x = p.eval x) ∧ q.depth ≤ 6 * 0 + 1 :=
      shallow_of_leafSize_le_one
    exact ⟨base, step base⟩
  | succ k ih =>
    have next (p : DeMorganFormula n) (hp : p.leafSize ≤ 2 ^ (k + 1)) :
        ∃ q : DeMorganFormula n, (∀ x, q.eval x = p.eval x) ∧ q.depth ≤ 6 * (k + 1) + 1 := by
      rw [pow_succ] at hp
      obtain ⟨q, hq, hd⟩ := balance_step p (6 * k + 4) fun q hq => ih.2 q (by omega)
      exact ⟨q, hq, by omega⟩
    exact ⟨next, step next⟩

/-- Spira balancing with explicit constants for gate depth including negation. -/
theorem spira_formula_balancing (p : DeMorganFormula n) :
    ∃ q : DeMorganFormula n, (∀ x, q.eval x = p.eval x) ∧
      q.depth ≤ 6 * Nat.clog 2 p.leafSize + 1 :=
  (balance_pow _).1 p (Nat.le_pow_clog (by decide) _)

theorem formula_leafSize_le_two_pow_depth (p : DeMorganFormula n) : p.leafSize ≤ 2 ^ p.depth := by
  have h : p.binDepth ≤ p.depth := by
    induction p <;> simp only [binDepth, depth] <;> omega
  exact p.leafSize_le_two_pow_binDepth.trans (Nat.pow_le_pow_right (by decide) h)

/-- The formula characterization of nonuniform `NC¹`, with explicit bounds in both directions. -/
theorem poly_leafSize_iff_log_depth (f : (m : ℕ) → (Fin m → Bool) → Bool) :
    (∃ a : ℕ, ∀ m, ∃ p : DeMorganFormula m, (∀ x, p.eval x = f m x) ∧
      p.leafSize ≤ (m + 2) ^ a) ↔
    (∃ a : ℕ, ∀ m, ∃ p : DeMorganFormula m, (∀ x, p.eval x = f m x) ∧
      p.depth ≤ a * Nat.clog 2 (m + 2)) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨6 * a + 1, fun m => ?_⟩
    obtain ⟨p, hp, hsize⟩ := ha m
    obtain ⟨q, hq, hdepth⟩ := spira_formula_balancing p
    let k := Nat.clog 2 (m + 2)
    have hk : 0 < k := Nat.clog_pos (by decide) (by omega)
    have hpow : (m + 2) ^ a ≤ 2 ^ (a * k) := by
      rw [Nat.mul_comm a k, pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    have hclog := Nat.clog_le_of_le_pow (hsize.trans hpow)
    refine ⟨q, fun x => (hq x).trans (hp x), hdepth.trans ?_⟩
    change 6 * Nat.clog 2 p.leafSize + 1 ≤ (6 * a + 1) * k
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  · rintro ⟨a, ha⟩
    refine ⟨2 * a, fun m => ?_⟩
    obtain ⟨p, hp, hdepth⟩ := ha m
    let k := Nat.clog 2 (m + 2)
    have hk : 0 < k := Nat.clog_pos (by decide) (by omega)
    have hpred : 2 ^ (k - 1) < m + 2 := Nat.pow_pred_clog_lt_self 2 (x := m + 2) (by omega)
    have hbase : 2 ^ k ≤ (m + 2) ^ 2 := by
      rw [show k = (k - 1) + 1 by omega, pow_succ, pow_two]
      exact Nat.mul_le_mul hpred.le (by omega)
    refine ⟨p, hp, (formula_leafSize_le_two_pow_depth p).trans ?_⟩
    calc
      2 ^ p.depth ≤ 2 ^ (a * k) := Nat.pow_le_pow_right (by decide) hdepth
      _ = (2 ^ k) ^ a := by rw [Nat.mul_comm a k, pow_mul]
      _ ≤ ((m + 2) ^ 2) ^ a := Nat.pow_le_pow_left hbase _
      _ = (m + 2) ^ (2 * a) := (pow_mul _ _ _).symm

end Formulas

section Graphs

/-- A finite DAG presented in topological order. -/
structure FinDAG (N : ℕ) where
  edges : Finset (Fin N × Fin N)
  forward : ∀ e ∈ edges, e.1 < e.2

namespace FinDAG

variable {N : ℕ}

def deleteEdges (G : FinDAG N) (S : Finset (Fin N × Fin N)) : FinDAG N where
  edges := G.edges \ S
  forward e he := G.forward e (Finset.mem_sdiff.mp he).1

/-- A path of a given edge length ending at a specified vertex. -/
inductive PathTo (G : FinDAG N) : ℕ → Fin N → Prop
  | nil (v : Fin N) : PathTo G 0 v
  | snoc {d : ℕ} {u v : Fin N} : PathTo G d u → (u, v) ∈ G.edges → PathTo G (d + 1) v

private theorem PathTo.le_label {G : FinDAG N} {d : ℕ} {v : Fin N}
    (h : G.PathTo d v) (label : Fin N → ℕ)
    (hlabel : ∀ e ∈ G.edges, label e.1 < label e.2) : d ≤ label v := by
  induction h with
  | nil => exact Nat.zero_le _
  | snoc _ he ih => exact Nat.succ_le_of_lt (ih.trans_lt (hlabel _ he))

/-- Length of a longest path ending at the given vertex. -/
noncomputable def depthTo (G : FinDAG N) (v : Fin N) : ℕ := by
  classical
  exact ((Finset.range N).filter fun d => G.PathTo d v).sup id

theorem PathTo.le_depthTo {G : FinDAG N} {d : ℕ} {v : Fin N} (h : G.PathTo d v) :
    d ≤ G.depthTo v := by
  classical
  have hv := h.le_label Fin.val G.forward
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hv.trans_lt v.isLt), h⟩)

theorem pathTo_depthTo (G : FinDAG N) (v : Fin N) : G.PathTo (G.depthTo v) v := by
  classical
  apply Finset.sup_mem (s := {d | G.PathTo d v})
  · exact .nil v
  · intro a ha b hb
    change G.PathTo (max a b) v
    rcases le_total a b with hab | hba
    · rwa [max_eq_right hab]
    · rwa [max_eq_left hba]
  · intro d hd
    exact (Finset.mem_filter.mp hd).2

theorem depthTo_lt_of_edge (G : FinDAG N) (e : Fin N × Fin N) (he : e ∈ G.edges) :
    G.depthTo e.1 < G.depthTo e.2 :=
  (PathTo.snoc (G.pathTo_depthTo e.1) he).le_depthTo

end FinDAG

/-- Maximum path length in edges, with depth zero for the empty graph. -/
noncomputable def dagDepth {N : ℕ} (G : FinDAG N) : ℕ := Finset.univ.sup G.depthTo

private theorem dagDepth_lt_of_labels {N b : ℕ} (G : FinDAG N) (hpos : 0 < b)
    (label : Fin N → ℕ) (hbound : ∀ v, label v < b)
    (hlabel : ∀ e ∈ G.edges, label e.1 < label e.2) : dagDepth G < b := by
  apply Nat.lt_of_le_pred hpos
  exact Finset.sup_le fun v _ => Nat.le_pred_of_lt
    (((G.pathTo_depthTo v).le_label label hlabel).trans_lt (hbound v))

/-- Select a prescribed number of buckets with total weight at most their proportional share. -/
private theorem exists_small_buckets (w : ℕ → ℕ) (T : Finset ℕ) (k : ℕ)
    (hk : k ≤ T.card) :
    ∃ U ⊆ T, U.card = k ∧ T.card * (∑ b ∈ U, w b) ≤ k * (∑ b ∈ T, w b) := by
  by_cases hzero : k = 0
  · subst k
    exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  by_cases heq : k = T.card
  · exact ⟨T, Finset.Subset.refl _, heq.symm, by rw [heq]⟩
  obtain ⟨b, hb, hmax⟩ := T.exists_max_image w
    (Finset.card_pos.mp (by omega))
  let T' := T.erase b
  have hcard : T'.card + 1 = T.card := Finset.card_erase_add_one hb
  obtain ⟨U, hU, hUk, hweight⟩ := exists_small_buckets w T' k (by omega)
  have hsum : (∑ a ∈ T', w a) + w b = ∑ a ∈ T, w a := Finset.sum_erase_add _ _ hb
  have havg : (∑ a ∈ T', w a) ≤ T'.card * w b :=
    Finset.sum_le_card_nsmul _ _ _ fun a ha => hmax a (Finset.mem_of_mem_erase ha)
  have hprod := Nat.mul_le_mul_left k havg
  have hsmall : (∑ a ∈ U, w a) ≤ k * w b := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < T'.card by omega)
    exact hweight.trans (by simpa only [Nat.mul_left_comm] using hprod)
  refine ⟨U, hU.trans (Finset.erase_subset _ _), hUk, ?_⟩
  rw [← hcard, ← hsum, Nat.add_mul, Nat.mul_add, Nat.one_mul]
  exact Nat.add_le_add hweight hsmall
termination_by T.card
decreasing_by
  change T'.card < T.card
  omega

/-- Read the highest differing bit by comparing the upper and lower halves of the label range. -/
private def highestDiff : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | r + 1, x, y =>
    if (x < 2 ^ r ↔ y < 2 ^ r) then highestDiff r (x % 2 ^ r) (y % 2 ^ r) else r

/-- Delete the marked bit positions from an unsigned label. -/
private def projectBits (D : Finset ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, x => projectBits D r (x % 2 ^ r) +
      if 2 ^ r ≤ x ∧ r ∉ D then 2 ^ ((Finset.range r) \ D).card else 0

private theorem projectBits_lt (D : Finset ℕ) (r x : ℕ) :
    projectBits D r x < 2 ^ ((Finset.range r) \ D).card := by
  induction r generalizing x with
  | zero => simp [projectBits]
  | succ r ih =>
    rw [projectBits, Finset.range_add_one]
    have hx := ih (x % 2 ^ r)
    by_cases hr : r ∈ D
    · rw [Finset.insert_sdiff_of_mem _ hr]
      simpa [hr] using hx
    · have hnot : r ∉ Finset.range r \ D := by simp
      rw [Finset.insert_sdiff_of_notMem _ hr, Finset.card_insert_of_notMem hnot]
      simp only [hr, not_false_eq_true, and_true,
        pow_succ]
      split <;> omega

private theorem highestDiff_spec (D : Finset ℕ) (r : ℕ) {x y : ℕ}
    (hxy : x < y) (hy : y < 2 ^ r) :
    highestDiff r x y < r ∧
      (highestDiff r x y ∉ D → projectBits D r x < projectBits D r y) := by
  induction r generalizing x y with
  | zero => simp at hy; omega
  | succ r ih =>
    have hpos : 0 < (2 : ℕ) ^ r := by positivity
    have hyr := Nat.mod_lt y hpos
    by_cases hyl : y < 2 ^ r
    · have hxl := hxy.trans hyl
      have hmod : x % 2 ^ r < y % 2 ^ r := by
        rwa [Nat.mod_eq_of_lt hxl, Nat.mod_eq_of_lt hyl]
      have hrec := ih hmod hyr
      simpa [highestDiff, projectBits, hxl, hyl, Nat.not_le_of_lt, hrec.1.trans r.lt_succ_self]
        using hrec.2
    · by_cases hxl : x < 2 ^ r
      · simp only [highestDiff, hxl, hyl, iff_false, not_true_eq_false, ite_false,
          Nat.lt_succ_self, true_and]
        intro hr
        have hx := projectBits_lt D r (x % 2 ^ r)
        simp [projectBits, Nat.not_le_of_lt hxl, Nat.le_of_not_gt hyl, hr]
        omega
      · rw [pow_succ] at hy
        have mod_eq (a : ℕ) (ha₁ : 2 ^ r ≤ a) (ha₂ : a < 2 ^ r * 2) :
            a % 2 ^ r = a - 2 ^ r := by
          rw [Nat.mod_eq_sub_mod ha₁, Nat.mod_eq_of_lt (by omega)]
        have hmod : x % 2 ^ r < y % 2 ^ r := by
          rw [mod_eq x (by omega) (by omega), mod_eq y (by omega) hy]
          omega
        have hrec := ih hmod hyr
        simpa [highestDiff, projectBits, hxl, hyl, Nat.le_of_not_gt,
          hrec.1.trans r.lt_succ_self] using hrec.2

/-- Valiant's depth reduction. Depth strictly below `2 ^ r` gives labels of `r` bits. -/
theorem valiant_dag_depth_reduction {N r k : ℕ} (G : FinDAG N)
    (hdepth : dagDepth G < 2 ^ r) (hk : k ≤ r) :
    ∃ S ⊆ G.edges, r * S.card ≤ k * G.edges.card ∧
      dagDepth (G.deleteEdges S) < 2 ^ (r - k) := by
  let bucket := fun e : Fin N × Fin N => highestDiff r (G.depthTo e.1) (G.depthTo e.2)
  have hlabel (v : Fin N) : G.depthTo v < 2 ^ r :=
    (Finset.le_sup (f := G.depthTo) (Finset.mem_univ v)).trans_lt hdepth
  have hbit (e : Fin N × Fin N) (he : e ∈ G.edges) (D : Finset ℕ) :=
    highestDiff_spec D r (G.depthTo_lt_of_edge e he) (hlabel e.2)
  let w := fun b => (G.edges.filter fun e => bucket e = b).card
  obtain ⟨D, hD, hDk, hweight⟩ := exists_small_buckets w (Finset.range r) k (by simpa)
  let S := G.edges.filter fun e => bucket e ∈ D
  have hS : S.card = ∑ b ∈ D, w b := (Finset.sum_card_fiberwise_eq_card_filter _ _ _).symm
  have hE : G.edges.card = ∑ b ∈ Finset.range r, w b :=
    Finset.card_eq_sum_card_fiberwise fun e he => Finset.mem_range.mpr ((hbit e he D).1)
  refine ⟨S, Finset.filter_subset _ _, ?_, ?_⟩
  · simpa only [Finset.card_range, ← hS, ← hE] using hweight
  · have hcard : ((Finset.range r) \ D).card = r - k := by
      rw [Finset.card_sdiff_of_subset hD, Finset.card_range, hDk]
    apply dagDepth_lt_of_labels _ (by positivity) (fun v => projectBits D r (G.depthTo v))
    · intro v
      rw [← hcard]
      exact projectBits_lt D r _
    · intro e he
      obtain ⟨hG, hnot⟩ := Finset.mem_sdiff.mp he
      exact (hbit e hG D).2 fun hmem => hnot (Finset.mem_filter.mpr ⟨hG, hmem⟩)

/-- With inclusive input depth, one extra bit is sufficient. -/
theorem valiant_dag_depth_reduction_of_le {N r k : ℕ} (G : FinDAG N)
    (hdepth : dagDepth G ≤ 2 ^ r) (hk : k ≤ r + 1) :
    ∃ S ⊆ G.edges, (r + 1) * S.card ≤ k * G.edges.card ∧
      dagDepth (G.deleteEdges S) < 2 ^ (r + 1 - k) := by
  apply valiant_dag_depth_reduction G _ hk
  rw [pow_succ]
  have hpos : 0 < (2 : ℕ) ^ r := by positivity
  omega

end Graphs

section Rigidity

open Matrix

variable {K : Type*} {n : ℕ}

/-- Number of nonzero entries, also for rectangular matrices. -/
noncomputable def matrixSparsity {m p : ℕ} [Zero K] (S : Matrix (Fin m) (Fin p) K) : ℕ := by
  classical
  exact (Finset.univ.filter fun ij : Fin m × Fin p => S ij.1 ij.2 ≠ 0).card

/-- Every rank-at-most-`r` approximation to `M` differs in at least `s` entries. -/
def IsRigid [Field K] (M : Matrix (Fin n) (Fin n) K) (r s : ℕ) : Prop :=
  ∀ L S : Matrix (Fin n) (Fin n) K, L.rank ≤ r → M = L + S → s ≤ matrixSparsity S

private theorem rigidity_witness [Field K] (M : Matrix (Fin n) (Fin n) K) (r : ℕ) :
    ∃ s, ∃ L S : Matrix (Fin n) (Fin n) K,
      L.rank ≤ r ∧ M = L + S ∧ matrixSparsity S = s :=
  ⟨matrixSparsity M, 0, M, by simp, by simp, rfl⟩

/-- Minimum number of entry edits needed to reduce the rank to at most `r`. -/
noncomputable def matrixRigidity [Field K] (M : Matrix (Fin n) (Fin n) K) (r : ℕ) : ℕ := by
  classical
  exact Nat.find (p := fun s => ∃ L S : Matrix (Fin n) (Fin n) K,
    L.rank ≤ r ∧ M = L + S ∧ matrixSparsity S = s)
    ⟨matrixSparsity M, 0, M, by simp, by simp, rfl⟩

theorem isRigid_iff_le_matrixRigidity [Field K] (M : Matrix (Fin n) (Fin n) K) (r s : ℕ) :
    IsRigid M r s ↔ s ≤ matrixRigidity M r := by
  classical
  constructor
  · intro h
    obtain ⟨L, S, hr, hM, hs⟩ := Nat.find_spec (rigidity_witness M r)
    exact (h L S hr hM).trans_eq hs
  · intro h L S hr hM
    exact h.trans (Nat.find_min' (rigidity_witness M r) ⟨L, S, hr, hM, rfl⟩)

/-- The two rectangular layers and direct input-to-output wires. -/
structure Depth2LinearCircuit (K : Type*) (n : ℕ) where
  width : ℕ
  A : Matrix (Fin n) (Fin width) K
  B : Matrix (Fin width) (Fin n) K
  S : Matrix (Fin n) (Fin n) K

namespace Depth2LinearCircuit

def eval [Field K] (C : Depth2LinearCircuit K n) (x : Fin n → K) : Fin n → K :=
  C.A *ᵥ (C.B *ᵥ x) + C.S *ᵥ x

noncomputable def directWireCount [Zero K] (C : Depth2LinearCircuit K n) : ℕ :=
  matrixSparsity C.S

noncomputable def totalWires [Zero K] (C : Depth2LinearCircuit K n) : ℕ :=
  matrixSparsity C.A + matrixSparsity C.B + C.directWireCount

theorem directWireCount_le_totalWires [Zero K] (C : Depth2LinearCircuit K n) :
    C.directWireCount ≤ C.totalWires := Nat.le_add_left _ _

end Depth2LinearCircuit

theorem valiant_rigidity_depth2_linear_lower [Field K] {M : Matrix (Fin n) (Fin n) K}
    {r s : ℕ} (h : IsRigid M r s) (C : Depth2LinearCircuit K n)
    (hC : ∀ x, C.eval x = M *ᵥ x) (hw : C.width ≤ r) :
    s ≤ C.directWireCount ∧ C.directWireCount ≤ C.totalWires := by
  have hM : M = C.A * C.B + C.S := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    exact (hC _).symm
  have hr := (Matrix.rank_mul_le_left C.A C.B).trans (C.A.rank_le_width.trans hw)
  exact ⟨h _ _ hr hM, C.directWireCount_le_totalWires⟩

theorem valiant_rigidity_depth2_width_lower [Field K] {M : Matrix (Fin n) (Fin n) K}
    {r s : ℕ} (h : IsRigid M r s) (C : Depth2LinearCircuit K n)
    (hC : ∀ x, C.eval x = M *ᵥ x) (hw : C.totalWires < s) : r < C.width := by
  by_contra! hr
  obtain ⟨hd, ht⟩ := valiant_rigidity_depth2_linear_lower h C hC hr
  omega

private theorem rank_factor [Field K] (L : Matrix (Fin n) (Fin n) K) {r : ℕ}
    (hr : L.rank ≤ r) :
    ∃ A : Matrix (Fin n) (Fin r) K, ∃ B : Matrix (Fin r) (Fin n) K, A * B = L := by
  classical
  let R := LinearMap.range L.mulVecLin
  let b : Module.Basis (Fin L.rank) K R := Module.finBasis K R
  let col (j : Fin n) : R := ⟨L.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩
  let A : Matrix (Fin n) (Fin r) K :=
    of fun i k => if hk : k.val < L.rank then (b ⟨k.val, hk⟩).val i else 0
  let B : Matrix (Fin r) (Fin n) K :=
    of fun k j => if hk : k.val < L.rank then b.repr (col j) ⟨k.val, hk⟩ else 0
  refine ⟨A, B, Matrix.ext fun i j => ?_⟩
  let f := fun k : Fin r => A i k * B k j
  let e := Fin.castLEEmb hr
  have hf (k : Fin r) (hk : k ∉ Finset.univ.map e) : f k = 0 := by
    have hn : ¬k.val < L.rank := fun hl => hk (Finset.mem_map.mpr
      ⟨⟨k.val, hl⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [f, A, hn]
  change (∑ k, f k) = L i j
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => hf k hk), Finset.sum_map]
  have hb := congrArg (fun a : R => a.val i) (b.sum_repr (col j))
  change R.subtype (∑ k, b.repr (col j) k • b k) i = _ at hb
  rw [map_sum, Finset.sum_apply] at hb
  simpa [f, e, A, B, col, mul_comm, Matrix.mulVec_single_one, Matrix.col_apply] using hb

private abbrev SparseCode (K : Type*) (n s : ℕ) :=
  (↥((Finset.univ : Finset (Fin n × Fin n)).powersetCard s)) × (Fin s → K)

private theorem card_sparseCode (K : Type*) [Fintype K] (n s : ℕ) :
    Fintype.card (SparseCode K n s) = (n ^ 2).choose s * Fintype.card K ^ s := by
  simp [SparseCode, pow_two]

private noncomputable def decodeSparse [Zero K] {s : ℕ} (c : SparseCode K n s) :
    Matrix (Fin n) (Fin n) K := by
  classical
  let e := c.1.val.equivFinOfCardEq (Finset.mem_powersetCard.mp c.1.property).2
  exact of fun i j => if h : (i, j) ∈ c.1.val then c.2 (e ⟨(i, j), h⟩) else 0

private theorem decodeSparse_covers [Zero K] {s : ℕ} (S : Matrix (Fin n) (Fin n) K)
    (hS : matrixSparsity S ≤ s) (hs : s ≤ n ^ 2) :
    ∃ c : SparseCode K n s, decodeSparse c = S := by
  classical
  let support := (Finset.univ : Finset (Fin n × Fin n)).filter fun ij => S ij.1 ij.2 ≠ 0
  obtain ⟨T, hT, hcard⟩ := Finset.exists_superset_card_eq (s := support) hS
    (by simpa [pow_two] using hs)
  let e := T.equivFinOfCardEq hcard
  let c : SparseCode K n s :=
    ⟨⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩,
      fun k => S (e.symm k).val.1 (e.symm k).val.2⟩
  refine ⟨c, Matrix.ext fun i j => ?_⟩
  by_cases hij : (i, j) ∈ T
  · simp [decodeSparse, c, hij, e]
  · have hz : S i j = 0 := by
      by_contra hn
      exact hij (hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
    simp [decodeSparse, c, hij, hz]

private theorem exists_rigid_of_sparse_cover [Field K] [Fintype K] {r s : ℕ}
    {Code : Type*} [Fintype Code] (decode : Code → Matrix (Fin n) (Fin n) K)
    (hcover : ∀ S, matrixSparsity S < s → ∃ c, decode c = S)
    (hcount : Fintype.card K ^ (2 * n * r) * Fintype.card Code < Fintype.card K ^ (n ^ 2)) :
    ∃ M : Matrix (Fin n) (Fin n) K, IsRigid M r s := by
  classical
  let f : (Matrix (Fin n) (Fin r) K × Matrix (Fin r) (Fin n) K) × Code →
      Matrix (Fin n) (Fin n) K :=
    fun c => c.1.1 * c.1.2 + decode c.2
  have hcard (a b : ℕ) :
      Fintype.card (Matrix (Fin a) (Fin b) K) = Fintype.card K ^ (a * b) := by
    change Fintype.card (Fin a → Fin b → K) = _
    simp [← pow_mul, Nat.mul_comm]
  have hsmall : Fintype.card ((Matrix (Fin n) (Fin r) K × Matrix (Fin r) (Fin n) K) × Code) <
      Fintype.card (Matrix (Fin n) (Fin n) K) := by
    rw [Fintype.card_prod, Fintype.card_prod, hcard, hcard, hcard, ← pow_add]
    simpa only [two_mul, Nat.add_mul, Nat.mul_comm r n, pow_two] using hcount
  have hns : ¬Function.Surjective f := fun h => (not_le_of_gt hsmall) (Fintype.card_le_of_surjective f h)
  unfold Function.Surjective at hns
  push Not at hns
  obtain ⟨M, hM⟩ := hns
  refine ⟨M, fun L S hr hdec => ?_⟩
  by_contra! hs
  obtain ⟨A, B, hAB⟩ := rank_factor L hr
  obtain ⟨c, hc⟩ := hcover S hs
  exact hM ((A, B), c) (by simp [f, hAB, hc, hdec])

/-- Counting using supports padded to exactly `s` entries. -/
theorem exists_rigid_matrix_over_finField [Field K] [Fintype K] {r s : ℕ}
    (hs : s ≤ n ^ 2)
    (hcount : Fintype.card K ^ (2 * n * r) * ((n ^ 2).choose s * Fintype.card K ^ s) <
      Fintype.card K ^ (n ^ 2)) :
    ∃ M : Matrix (Fin n) (Fin n) K, IsRigid M r s := by
  apply exists_rigid_of_sparse_cover (Code := SparseCode K n s) decodeSparse
    (fun S hS => decodeSparse_covers S hS.le hs)
  rwa [card_sparseCode]

/-- Counting by support size, with one summand for each size up to `s`. -/
theorem exists_rigid_matrix_over_finField_sum [Field K] [Fintype K] {r s : ℕ}
    (hcount : Fintype.card K ^ (2 * n * r) *
      (∑ t : Fin (s + 1), (n ^ 2).choose t.val * Fintype.card K ^ t.val) <
        Fintype.card K ^ (n ^ 2)) :
    ∃ M : Matrix (Fin n) (Fin n) K, IsRigid M r s := by
  classical
  apply exists_rigid_of_sparse_cover (Code := Σ t : Fin (s + 1), SparseCode K n t.val)
    (fun c => decodeSparse c.2)
  · intro S hS
    have hsize : matrixSparsity S ≤ n ^ 2 := by
      simpa [matrixSparsity, pow_two] using Finset.card_filter_le
        (s := (Finset.univ : Finset (Fin n × Fin n))) (fun ij => S ij.1 ij.2 ≠ 0)
    obtain ⟨c, hc⟩ := decodeSparse_covers S le_rfl hsize
    exact ⟨⟨⟨matrixSparsity S, by omega⟩, c⟩, hc⟩
  · simpa only [Fintype.card_sigma, card_sparseCode] using hcount

/-- The padded-support estimate implies the looser bound with a factor of `n² + 1`. -/
theorem exists_rigid_matrix_over_finField_of_choose_bound [Field K] [Fintype K] {r s : ℕ}
    (hs : s ≤ n ^ 2)
    (hcount : Fintype.card K ^ (2 * n * r) * (n ^ 2 + 1) * (n ^ 2).choose s *
      Fintype.card K ^ s < Fintype.card K ^ (n ^ 2)) :
    ∃ M : Matrix (Fin n) (Fin n) K, IsRigid M r s := by
  apply exists_rigid_matrix_over_finField hs
  calc
    _ ≤ Fintype.card K ^ (2 * n * r) * (n ^ 2 + 1) * (n ^ 2).choose s *
        Fintype.card K ^ s := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))
    _ < _ := hcount

/-- An exponent budget sufficient for the finite-field counting argument. -/
theorem exists_rigid_matrix_over_finField_of_exponent [Field K] [Fintype K] {r s : ℕ}
    (hbudget : 2 * n * r + (Nat.clog (Fintype.card K) (n ^ 2 + 2) + 1) * s < n ^ 2) :
    ∃ M : Matrix (Fin n) (Fin n) K, IsRigid M r s := by
  let q := Fintype.card K
  let c := Nat.clog q (n ^ 2 + 2)
  have hq : 1 < q := Fintype.one_lt_card
  change 2 * n * r + (c + 1) * s < n ^ 2 at hbudget
  have hs : s ≤ n ^ 2 := by rw [Nat.add_mul, Nat.one_mul] at hbudget; omega
  have hnq : n ^ 2 ≤ q ^ c := (Nat.le_add_right _ _).trans (Nat.le_pow_clog hq _)
  apply exists_rigid_matrix_over_finField hs
  change q ^ (2 * n * r) * ((n ^ 2).choose s * q ^ s) < q ^ (n ^ 2)
  calc
    _ ≤ q ^ (2 * n * r) * ((q ^ c) ^ s * q ^ s) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hnq _)))
    _ = q ^ (2 * n * r + (c + 1) * s) := by simp only [Nat.add_mul, Nat.one_mul, pow_add, pow_mul]
    _ < _ := Nat.pow_lt_pow_right hq hbudget

/-- Positive dimensions have quadratic-over-logarithmic rigidity at rank threshold `n / 8`. -/
theorem exists_rigid_matrix_over_finField_large [Field K] [Fintype K] (hn : 0 < n) :
    ∃ M : Matrix (Fin n) (Fin n) K,
      IsRigid M (n / 8) (n ^ 2 / (16 * Nat.clog (Fintype.card K) (n ^ 2 + 2))) := by
  apply exists_rigid_matrix_over_finField_of_exponent
  let c := Nat.clog (Fintype.card K) (n ^ 2 + 2)
  let s := n ^ 2 / (16 * c)
  change 2 * n * (n / 8) + (c + 1) * s < n ^ 2
  have hc : 0 < c := Nat.clog_pos Fintype.one_lt_card (by omega)
  have hr₈ : 8 * (n / 8) ≤ n := Nat.mul_div_le _ _
  have hr := Nat.mul_le_mul_left n hr₈
  have hs₁₆ : (16 * c) * s ≤ n ^ 2 := Nat.mul_div_le _ _
  have hs := Nat.mul_le_mul_right s (show c + 1 ≤ 2 * c by omega)
  have hn₂ : 0 < n ^ 2 := by positivity
  rw [pow_two] at *
  nlinarith only [hr, hs₁₆, hs, hn₂]

/-- The explicit rigidity bound over the binary field. -/
theorem exists_rigid_matrix_f2 (hn : 0 < n) :
    ∃ M : Matrix (Fin n) (Fin n) (ZMod 2),
      IsRigid M (n / 8) (n ^ 2 / (16 * Nat.clog 2 (n ^ 2 + 2))) := by
  simpa only [ZMod.card] using exists_rigid_matrix_over_finField_large (K := ZMod 2) hn

/-- The explicit rigidity bound over the secp256k1 coordinate field. -/
theorem exists_rigid_matrix_secp256k1_fp (hn : 0 < n) :
    ∃ M : Matrix (Fin n) (Fin n) (ZMod Secp256k1.p),
      IsRigid M (n / 8) (n ^ 2 / (16 * Nat.clog Secp256k1.p (n ^ 2 + 2))) := by
  simpa only [ZMod.card] using
    exists_rigid_matrix_over_finField_large (K := ZMod Secp256k1.p) hn

end Rigidity

section Secp256k1

open CircuitDefs AC0Floor AC0ECBridge

theorem secp256k1_iterAdd_formula_depth_ge_two_log {m : ℕ} (hm : m < Secp256k1.n)
    (p : DeMorganFormula (m * 513))
    (hp : ∀ Ps : Fin m → Secp256k1.Subgroup,
      p.eval (encodeAffineSecpTuple Ps) = decide (secpDlog (secpIterAdd m Ps) % 2 = 1)) :
    m ^ 2 ≤ 2 ^ p.depth :=
  (secp256k1_iterAdd_dlog_lsb_formula_quadratic hm p hp).trans (formula_leafSize_le_two_pow_depth p)

theorem secp256k1_compressed_iterAdd_formula_depth_ge_two_log {m : ℕ} (hm : m < Secp256k1.n)
    (p : DeMorganFormula (m * 257))
    (hp : ∀ Ps : Fin m → Secp256k1.Subgroup,
      p.eval (encodeCompressedSecpTuple Ps) = decide (secpDlog (secpIterAdd m Ps) % 2 = 1)) :
    m ^ 2 ≤ 2 ^ p.depth :=
  (secp256k1_compressed_iterAdd_dlog_lsb_formula_quadratic hm p hp).trans
    (formula_leafSize_le_two_pow_depth p)

theorem secp256k1_exact_formula_avg_depth_lower (p : Fin 256 → DeMorganFormula 513)
    (hp : ∀ x : ZMod Secp256k1.n,
      (decodeNat (fun j => (p j).eval (encodeSecpPoint (x • Secp256k1.gen))) :
        ZMod Secp256k1.n) = x) :
    768 ≤ ∑ j, 2 ^ (p j).depth :=
  (secp256k1_exact_formula_sum_leafSize_lower p hp).trans
    (Finset.sum_le_sum fun j _ => formula_leafSize_le_two_pow_depth (p j))

end Secp256k1

end RhoFloor.ParallelNCFloor
