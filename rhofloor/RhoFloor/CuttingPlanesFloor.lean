module

public import RhoFloor.ResolutionProofFloor
public import RhoFloor.MonotoneCircuitFloor
-- The separator bound reuses the approximation proof behind the exact clique bound.
import all RhoFloor.MonotoneCircuitFloor

/-!
# Cutting planes and proof interpolation

Cutting planes use integer inequalities over Boolean variables. The proof traces below allow
arbitrary reuse of earlier lines. The clique–coloring bound applies to these same general-DAG
resolution traces via a separate Boolean interpolant, while a cutting-planes trace yields a
monotone circuit over the reals.
-/

@[expose] public section

namespace RhoFloor.CuttingPlanesFloor

open ResolutionProofFloor MonotoneCircuitFloor Cslib.Circuits
open scoped BigOperators

variable {n : ℕ}

structure LinIneq (n : ℕ) where
  coeffs : Fin n → ℤ
  rhs : ℤ

abbrev Form (n : ℕ) := (Fin n → ℤ) × ℤ

def LinIneq.form (L : LinIneq n) : Form n := (L.coeffs, L.rhs)
def ofForm (f : Form n) : LinIneq n := ⟨f.1, f.2⟩

def LinIneq.eval (L : LinIneq n) (x : Fin n → Bool) : ℤ :=
  ∑ i, L.coeffs i * (if x i then 1 else 0)

def LinIneq.sat (L : LinIneq n) (x : Fin n → Bool) : Prop := L.rhs ≤ L.eval x

def LinIneq.combo (a b : ℕ) (L M : LinIneq n) : LinIneq n :=
  ⟨fun i => (a : ℤ) * L.coeffs i + (b : ℤ) * M.coeffs i, (a : ℤ) * L.rhs + (b : ℤ) * M.rhs⟩

def ceilDiv (b : ℤ) (d : ℕ) : ℤ := (b + d - 1) / d

theorem ceilDiv_le_iff {b v : ℤ} {d : ℕ} (hd : 0 < d) :
    ceilDiv b d ≤ v ↔ b ≤ (d : ℤ) * v := by
  unfold ceilDiv
  rw [Int.ediv_le_iff_le_mul (by exact_mod_cast hd), mul_comm v]
  omega

def boolLower (i : Fin n) : LinIneq n := ⟨fun j => if j = i then 1 else 0, 0⟩
def boolUpper (i : Fin n) : LinIneq n := ⟨fun j => if j = i then -1 else 0, -1⟩
def contradiction (n : ℕ) : LinIneq n := ⟨0, 1⟩

inductive CPRule (I : List (LinIneq n)) (s : List (LinIneq n)) : LinIneq n → Prop
  | input {L} : L ∈ I → CPRule I s L
  | lower (i : Fin n) : CPRule I s (boolLower i)
  | upper (i : Fin n) : CPRule I s (boolUpper i)
  | combo {L M} : L ∈ s → M ∈ s → (a b : ℕ) → CPRule I s (L.combo a b M)
  | divide {L M} (hL : L ∈ s) (d : ℕ) (hd : 0 < d)
      (hc : L.coeffs = fun i => (d : ℤ) * M.coeffs i) (hr : M.rhs = ceilDiv L.rhs d) :
      CPRule I s M

/-- The head is the latest line. Premises may reuse any earlier line. -/
inductive CPTrace (I : List (LinIneq n)) : List (LinIneq n) → Prop
  | nil : CPTrace I []
  | cons {s L} : CPTrace I s → CPRule I s L → CPTrace I (L :: s)

structure CPProof (I : List (LinIneq n)) where
  steps : List (LinIneq n)
  valid : CPTrace I steps
  ends : steps.head? = some (contradiction n)

def CPProof.size {I : List (LinIneq n)} (p : CPProof I) : ℕ := p.steps.length

private theorem eval_combo (a b : ℕ) (L M : LinIneq n) (x : Fin n → Bool) :
    (L.combo a b M).eval x = (a : ℤ) * L.eval x + (b : ℤ) * M.eval x := by
  simp only [LinIneq.eval, LinIneq.combo, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

private theorem eval_lower (i : Fin n) (x : Fin n → Bool) :
    (boolLower i).eval x = (if x i then 1 else 0) := by
  rw [LinIneq.eval]
  simp only [boolLower, ite_mul, one_mul, zero_mul]
  simp

private theorem eval_upper (i : Fin n) (x : Fin n → Bool) :
    (boolUpper i).eval x = -(if x i then 1 else 0) := by
  rw [LinIneq.eval]
  simp only [boolUpper, ite_mul, neg_one_mul, zero_mul]
  simp

private theorem cpTrace_sound {I s : List (LinIneq n)} (t : CPTrace I s)
    {x : Fin n → Bool} (h : ∀ L ∈ I, L.sat x) : ∀ L ∈ s, L.sat x := by
  induction t with
  | nil => simp
  | @cons s L _ r ih =>
    intro M hM
    rcases List.mem_cons.mp hM with rfl | hM
    · cases r with
      | input hL => exact h _ hL
      | lower i =>
        unfold LinIneq.sat
        rw [eval_lower]
        change 0 ≤ (if x i then (1 : ℤ) else 0)
        cases x i <;> norm_num
      | upper i =>
        unfold LinIneq.sat
        rw [eval_upper]
        change (-1 : ℤ) ≤ -(if x i then 1 else 0)
        cases x i <;> norm_num
      | @combo A B hA hB a b =>
        unfold LinIneq.sat
        rw [eval_combo]
        exact add_le_add (mul_le_mul_of_nonneg_left (ih _ hA) (Int.natCast_nonneg a))
          (mul_le_mul_of_nonneg_left (ih _ hB) (Int.natCast_nonneg b))
      | @divide A _ hA d hd hc hr =>
        have he : A.eval x = (d : ℤ) * M.eval x := by
          simp only [LinIneq.eval, hc, Finset.mul_sum, mul_assoc]
        change M.rhs ≤ M.eval x
        rw [hr, ceilDiv_le_iff hd, ← he]
        exact ih _ hA
    · exact ih _ hM

theorem cpProof_sound {I : List (LinIneq n)} (p : CPProof I) (x : Fin n → Bool) :
    ¬ (∀ L ∈ I, L.sat x) := by
  intro h
  have hm : contradiction n ∈ p.steps := by
    have he := p.ends
    cases hs : p.steps with
    | nil => simp [hs] at he
    | cons L t => exact List.mem_cons.mpr (Or.inl (by simpa [hs] using he.symm))
  have hbad := cpTrace_sound p.valid h _ hm
  simp [LinIneq.sat, LinIneq.eval, contradiction] at hbad

def literalForm (l : Lit n) : Form n :=
  (if l.2 then boolLower l.1 else boolUpper l.1).form

def clauseForm (C : Clause n) : Form n := ∑ l ∈ C, literalForm l
def shift (b : ℤ) : Form n := (0, b)

def clauseToIneq (C : Clause n) : LinIneq n := ofForm (clauseForm C + shift 1)

noncomputable def cnfToIneqs (F : CNF n) : List (LinIneq n) := F.toList.map clauseToIneq

private def slack (x : Fin n → Bool) : Form n →+ ℤ where
  toFun f := (ofForm f).eval x - f.2
  map_zero' := by simp [LinIneq.eval, ofForm]
  map_add' f g := by
    simp only [LinIneq.eval, ofForm, Prod.fst_add, Pi.add_apply, add_mul,
      Finset.sum_add_distrib, Prod.snd_add]
    ring

private theorem slack_literal (x : Fin n → Bool) (l : Lit n) :
    slack x (literalForm l) = if x l.1 = l.2 then 1 else 0 := by
  obtain ⟨i, b⟩ := l
  cases b
  · change (boolUpper i).eval x - (-1) = _
    rw [eval_upper]
    cases x i <;> norm_num
  · change (boolLower i).eval x - 0 = _
    rw [eval_lower]
    cases x i <;> norm_num

private theorem slack_shift (x : Fin n → Bool) (b : ℤ) : slack x (shift b) = -b := by
  simp [slack, shift, ofForm, LinIneq.eval]

theorem clauseToIneq_sat_iff (C : Clause n) (x : Fin n → Bool) :
    (clauseToIneq C).sat x ↔ evalClause x C := by
  classical
  have hsl : slack x (clauseToIneq C).form = (∑ l ∈ C, if x l.1 = l.2 then (1 : ℤ) else 0) - 1 := by
    change slack x (clauseForm C + shift 1) = _
    simp [clauseForm, slack_literal, slack_shift, sub_eq_add_neg]
  have heq : slack x (clauseToIneq C).form = (clauseToIneq C).eval x - (clauseToIneq C).rhs := rfl
  rw [heq] at hsl
  constructor
  · intro h
    by_contra hnone
    have hz : ∀ l ∈ C, ¬ x l.1 = l.2 := fun l hl ht => hnone ⟨l, hl, ht⟩
    rw [Finset.sum_eq_zero (fun l hl => ite_eq_right (hz l hl))] at hsl
    unfold LinIneq.sat at h
    omega
  · rintro ⟨l, hl, he⟩
    have hs : (1 : ℤ) ≤ ∑ j ∈ C, if x j.1 = j.2 then (1 : ℤ) else 0 := by
      have he' : x l.1 = l.2 := he
      simpa [he'] using (Finset.single_le_sum (f := fun j => if x j.1 = j.2 then (1 : ℤ) else 0)
        (fun j _ => by split <;> decide) hl)
    unfold LinIneq.sat
    omega

private theorem input_clause {F : CNF n} {C : Clause n} (h : C ∈ F) :
    clauseToIneq C ∈ cnfToIneqs F := by
  exact List.mem_map.mpr ⟨C, Finset.mem_toList.mpr h, rfl⟩

private theorem empty_clause : clauseToIneq (∅ : Clause n) = contradiction n := by
  simp [clauseToIneq, clauseForm, ofForm, shift, contradiction]

/-! Resolution interpolation -/

abbrev SplitVars (nx ny nz : ℕ) := nx + (ny + nz)

def splitEquiv (nx ny nz : ℕ) :
    (Fin nx ⊕ (Fin ny ⊕ Fin nz)) ≃ Fin (SplitVars nx ny nz) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

def sharedVar {nx ny nz : ℕ} (i : Fin nx) : Fin (SplitVars nx ny nz) :=
  splitEquiv nx ny nz (.inl i)

def leftVar {nx ny nz : ℕ} (i : Fin ny) : Fin (SplitVars nx ny nz) :=
  splitEquiv nx ny nz (.inr (.inl i))

def rightVar {nx ny nz : ℕ} (i : Fin nz) : Fin (SplitVars nx ny nz) :=
  splitEquiv nx ny nz (.inr (.inr i))

def leftLit {nx ny nz : ℕ} (l : Lit (SplitVars nx ny nz)) : Prop :=
  match (splitEquiv nx ny nz).symm l.1 with
  | .inl _ => l.2 = true
  | .inr (.inl _) => True
  | .inr (.inr _) => False

def rightLit {nx ny nz : ℕ} (l : Lit (SplitVars nx ny nz)) : Prop :=
  match (splitEquiv nx ny nz).symm l.1 with
  | .inl _ => l.2 = false
  | .inr (.inl _) => False
  | .inr (.inr _) => True

structure SplitCNF (nx ny nz : ℕ) where
  A : CNF (SplitVars nx ny nz)
  B : CNF (SplitVars nx ny nz)
  left_supported : ∀ C ∈ A, ∀ l ∈ C, leftLit (nx := nx) (ny := ny) l
  right_supported : ∀ C ∈ B, ∀ l ∈ C, rightLit (nx := nx) (ny := ny) l

section BooleanInterpolation

variable {nx ny nz : ℕ}
local notation "V" => SplitVars nx ny nz

def Extends (x : Fin nx → Bool) (a : Fin V → Bool) : Prop :=
  ∀ i, a (sharedVar (ny := ny) (nz := nz) i) = x i

private def ProjectionFalse (P : Lit V → Prop) (a : Fin V → Bool) (C : Clause V) : Prop :=
  ∀ l ∈ C, P l → ¬ evalLit a l

private def InterpolatesLine (S : SplitCNF nx ny nz) (C : Clause V)
    (f : (Fin nx → Bool) → Bool) : Prop :=
  (∀ x a, Extends (ny := ny) (nz := nz) x a → evalCNF a S.A →
    ProjectionFalse (leftLit (nx := nx) (ny := ny) (nz := nz)) a C → f x = true) ∧
  (∀ x a, Extends (ny := ny) (nz := nz) x a → evalCNF a S.B →
    ProjectionFalse (rightLit (nx := nx) (ny := ny) (nz := nz)) a C → f x = false)

private theorem projection_parent {P : Lit V → Prop} {a : Fin V → Bool}
    {C D : Clause V} {l : Lit V} (h : ProjectionFalse P a D) (sub : C.erase l ⊆ D)
    (pivot : P l → ¬ evalLit a l) : ProjectionFalse P a C := by
  intro j hj hp
  by_cases e : j = l
  · subst j
    exact pivot hp
  · exact h j (sub (Finset.mem_erase.mpr ⟨e, hj⟩)) hp

private theorem interpolate_resolve (S : SplitCNF nx ny nz) {A B : Clause V}
    (v : Fin V) {f g : (Fin nx → Bool) → Bool}
    (hf : InterpolatesLine S A f) (hg : InterpolatesLine S B g) :
    InterpolatesLine S (A.erase (v, true) ∪ B.erase (v, false))
      (match (splitEquiv nx ny nz).symm v with
        | .inl i => fun x => (f x || x i) && g x
        | .inr (.inl _) => fun x => f x || g x
        | .inr (.inr _) => fun x => f x && g x) := by
  have leftSub : A.erase (v, true) ⊆ A.erase (v, true) ∪ B.erase (v, false) :=
    Finset.subset_union_left
  have rightSub : B.erase (v, false) ⊆ A.erase (v, true) ∪ B.erase (v, false) :=
    Finset.subset_union_right
  generalize htag : (splitEquiv nx ny nz).symm v = tag
  rcases tag with i | (j | k)
  · have hv : v = sharedVar (ny := ny) (nz := nz) i :=
      (splitEquiv nx ny nz).symm.injective (htag.trans
        ((splitEquiv nx ny nz).symm_apply_apply _).symm)
    constructor
    · intro x a hx ha hp
      have hg' := hg.1 x a hx ha (projection_parent hp rightSub (by simp [leftLit, htag]))
      have he : a v = x i := hv ▸ hx i
      cases hi : x i with
      | false =>
        have hf' := hf.1 x a hx ha (projection_parent hp leftSub (by simp [evalLit, he, hi]))
        simp [hf', hg']
      | true => simp [hi, hg']
    · intro x a hx ha hp
      have hf' := hf.2 x a hx ha (projection_parent hp leftSub (by simp [rightLit, htag]))
      have he : a v = x i := hv ▸ hx i
      cases hi : x i with
      | false => simp [hi, hf']
      | true =>
        have hg' := hg.2 x a hx ha (projection_parent hp rightSub (by simp [evalLit, he, hi]))
        simp [hg']
  · constructor
    · intro x a hx ha hp
      cases hv : a v with
      | false =>
        have h := hf.1 x a hx ha (projection_parent hp leftSub (by simp [evalLit, hv]))
        simp [h]
      | true =>
        have h := hg.1 x a hx ha (projection_parent hp rightSub (by simp [evalLit, hv]))
        simp [h]
    · intro x a hx ha hp
      have h₁ := hf.2 x a hx ha (projection_parent hp leftSub (by simp [rightLit, htag]))
      have h₂ := hg.2 x a hx ha (projection_parent hp rightSub (by simp [rightLit, htag]))
      simp [h₁, h₂]
  · constructor
    · intro x a hx ha hp
      have h₁ := hf.1 x a hx ha (projection_parent hp leftSub (by simp [leftLit, htag]))
      have h₂ := hg.1 x a hx ha (projection_parent hp rightSub (by simp [leftLit, htag]))
      simp [h₁, h₂]
    · intro x a hx ha hp
      cases hv : a v with
      | false =>
        have h := hf.2 x a hx ha (projection_parent hp leftSub (by simp [evalLit, hv]))
        simp [h]
      | true =>
        have h := hg.2 x a hx ha (projection_parent hp rightSub (by simp [evalLit, hv]))
        simp [h]

private theorem interpolate_trace (S : SplitCNF nx ny nz) {s : List (Clause V)}
    (t : Trace (S.A ∪ S.B) s) :
    ∃ (g : ℕ) (P : Program Monotone.signature nx g),
      Monotone.programBinaryCount P ≤ 2 * s.length ∧
      ∀ C ∈ s, ∃ w, InterpolatesLine S C (fun x => P.trace Monotone.interpretation x w) := by
  induction t with
  | nil => exact ⟨0, .empty, by simp [Monotone.programBinaryCount], by simp⟩
  | @cons s C _ rule ih =>
    obtain ⟨g, P, hsize, hw⟩ := ih
    have extend (Q : Line Monotone.signature nx g) :
        ∀ D ∈ s, ∃ w, InterpolatesLine S D
          (fun x => (P.gate Q).trace Monotone.interpretation x w) := by
      intro D hD
      obtain ⟨w, hw⟩ := hw D hD
      exact ⟨w.castSucc, by simpa only [Program.trace_gate_castSucc] using hw⟩
    cases rule with
    | input h =>
      have seed : ∃ b : Bool, InterpolatesLine S C (fun _ => b) := by
        rcases Finset.mem_union.mp h with hA | hB
        · refine ⟨false, ?_, by simp⟩
          intro x a _ ha hf
          obtain ⟨l, hl, he⟩ := ha C hA
          exact (hf l hl (S.left_supported C hA l hl) he).elim
        · refine ⟨true, by simp, ?_⟩
          intro x a _ ha hf
          obtain ⟨l, hl, he⟩ := ha C hB
          exact (hf l hl (S.right_supported C hB l hl) he).elim
      obtain ⟨b, hb⟩ := seed
      refine ⟨g + 1, P.gate ⟨.const b, Fin.elim0⟩, ?_, ?_⟩
      · simp only [Monotone.programBinaryCount, List.length_cons, Nat.add_zero]
        omega
      · intro D hD
        rcases List.mem_cons.mp hD with rfl | hD
        · exact ⟨.gate (Fin.last g), by simpa only [trace_gate_const] using hb⟩
        · exact extend _ D hD
    | weaken h sub =>
      obtain ⟨w, hwA, hwB⟩ := hw _ h
      refine ⟨g, P, by simp only [List.length_cons]; omega, ?_⟩
      intro D hD
      rcases List.mem_cons.mp hD with rfl | hD
      · exact ⟨w, (fun x a hx ha hf => hwA x a hx ha fun l hl => hf l (sub hl)),
          (fun x a hx ha hf => hwB x a hx ha fun l hl => hf l (sub hl))⟩
      · exact hw D hD
    | resolve hA hB hR =>
      obtain ⟨v, _, _, rfl⟩ := hR
      obtain ⟨u, hu⟩ := hw _ hA
      obtain ⟨w, hw'⟩ := hw _ hB
      have hi := interpolate_resolve S v hu hw'
      cases ht : (splitEquiv nx ny nz).symm v with
      | inl i =>
        let Q := P.gate ⟨.or, binWires u (.input i)⟩
        refine ⟨g + 1 + 1, Q.gate ⟨.and, binWires (.gate (Fin.last g)) w.castSucc⟩, ?_, ?_⟩
        · simp only [Q, Monotone.programBinaryCount, List.length_cons]
          omega
        · intro D hD
          rcases List.mem_cons.mp hD with rfl | hD
          · refine ⟨.gate (Fin.last (g + 1)), ?_⟩
            simpa only [Q, trace_gate_and, Program.trace_gate_castSucc, trace_gate_or,
              Program.trace_input, ht] using hi
          · obtain ⟨w, hw⟩ := extend ⟨.or, binWires u (.input i)⟩ D hD
            exact ⟨w.castSucc, by simpa only [Q, Program.trace_gate_castSucc] using hw⟩
      | inr j =>
        cases j with
        | inl i =>
          refine ⟨g + 1, P.gate ⟨.or, binWires u w⟩, ?_, ?_⟩
          · simp only [Monotone.programBinaryCount, List.length_cons]
            omega
          · intro D hD
            rcases List.mem_cons.mp hD with rfl | hD
            · exact ⟨.gate (Fin.last g), by simpa only [trace_gate_or, ht] using hi⟩
            · exact extend _ D hD
        | inr i =>
          refine ⟨g + 1, P.gate ⟨.and, binWires u w⟩, ?_, ?_⟩
          · simp only [Monotone.programBinaryCount, List.length_cons]
            omega
          · intro D hD
            rcases List.mem_cons.mp hD with rfl | hD
            · exact ⟨.gate (Fin.last g), by simpa only [trace_gate_and, ht] using hi⟩
            · exact extend _ D hD

/-- A gate DAG is built along the resolution trace, sharing the wires for reused lines. -/
theorem krajicek_resolution_monotone_interpolation (S : SplitCNF nx ny nz)
    (p : ResProof (S.A ∪ S.B)) :
    ∃ C : MonotoneCircuit nx, C.binarySize ≤ 2 * p.size ∧
      (∀ x, (∃ a, Extends (ny := ny) (nz := nz) x a ∧ evalCNF a S.A) → C.eval x = true) ∧
      (∀ x, (∃ a, Extends (ny := ny) (nz := nz) x a ∧ evalCNF a S.B) → C.eval x = false) := by
  obtain ⟨g, P, hsize, hw⟩ := interpolate_trace S p.valid
  obtain ⟨w, hl, hr⟩ := hw ∅ (headMem p.ends)
  exact ⟨⟨P, w⟩, hsize, (fun x ⟨a, ha, hA⟩ => hl x a ha hA (by simp [ProjectionFalse])),
    fun x ⟨a, ha, hB⟩ => hr x a ha hB (by simp [ProjectionFalse])⟩

end BooleanInterpolation

/-! Clique–coloring encodings and separating circuit bounds -/

abbrev CliqueVars (N k : ℕ) := SplitVars (N.choose 2) (k * N) (N * (k - 1))

def cliqueIndicator {N k : ℕ} (i : Fin k) (u : Fin N) : Fin (CliqueVars N k) :=
  leftVar (nx := N.choose 2) (nz := N * (k - 1)) (finProdFinEquiv (i, u))

def colorIndicator {N k : ℕ} (u : Fin N) (c : Fin (k - 1)) : Fin (CliqueVars N k) :=
  rightVar (nx := N.choose 2) (ny := k * N) (finProdFinEquiv (u, c))

noncomputable def edgeVar {N : ℕ} (k : ℕ) (e : EdgePair N) : Fin (CliqueVars N k) :=
  sharedVar (ny := k * N) (nz := N * (k - 1)) (edgeEquiv N e)

def picks {a n : ℕ} (v : Fin a → Fin n) : Clause n :=
  Finset.univ.image fun j => (v j, true)

def cliqueDistinct {N k : ℕ} (i j : Fin k) (u : Fin N) : Clause (CliqueVars N k) :=
  {(cliqueIndicator i u, false), (cliqueIndicator j u, false)}

noncomputable def cliqueEdge {N k : ℕ} (i j : Fin k) (e : EdgePair N) :
    Clause (CliqueVars N k) :=
  {(cliqueIndicator i e.1.1, false), (cliqueIndicator j e.1.2, false), (edgeVar k e, true)}

noncomputable def colorEdge {N k : ℕ} (e : EdgePair N) (c : Fin (k - 1)) :
    Clause (CliqueVars N k) :=
  {(colorIndicator (k := k) e.1.1 c, false), (colorIndicator (k := k) e.1.2 c, false),
    (edgeVar k e, false)}

noncomputable def cliqueSide (N k : ℕ) : CNF (CliqueVars N k) :=
  (Finset.univ.image fun i : Fin k => picks (cliqueIndicator i)) ∪
  ((Finset.univ.filter fun t : Fin k × Fin k × Fin N => t.1 ≠ t.2.1).image
    fun t => cliqueDistinct t.1 t.2.1 t.2.2) ∪
  (Finset.univ.image fun t : Fin k × Fin k × EdgePair N => cliqueEdge t.1 t.2.1 t.2.2)

noncomputable def colorSide (N k : ℕ) : CNF (CliqueVars N k) :=
  (Finset.univ.image fun u : Fin N => picks (colorIndicator (k := k) u)) ∪
  (Finset.univ.image fun t : EdgePair N × Fin (k - 1) => colorEdge (k := k) t.1 t.2)

private theorem left_cliqueIndicator {N k : ℕ} (i : Fin k) (u : Fin N) (b : Bool) :
    leftLit (nx := N.choose 2) (ny := k * N) (nz := N * (k - 1)) (cliqueIndicator i u, b) := by
  simp [cliqueIndicator, leftVar, leftLit]

private theorem right_colorIndicator {N k : ℕ} (u : Fin N) (c : Fin (k - 1)) (b : Bool) :
    rightLit (nx := N.choose 2) (ny := k * N) (nz := N * (k - 1))
        (colorIndicator (k := k) u c, b) := by
  simp [colorIndicator, rightVar, rightLit]

noncomputable def cliqueColoringSplit (N k : ℕ) :
    SplitCNF (N.choose 2) (k * N) (N * (k - 1)) where
  A := cliqueSide N k
  B := colorSide N k
  left_supported := by
    intro C hC l hl
    rcases Finset.mem_union.mp hC with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hl
        exact left_cliqueIndicator i u true
      · obtain ⟨⟨i, j, u⟩, _, rfl⟩ := Finset.mem_image.mp h
        rcases (show l = _ ∨ l = _ by simpa [cliqueDistinct] using hl) with rfl | rfl
        all_goals exact left_cliqueIndicator _ _ false
    · obtain ⟨⟨i, j, e⟩, _, rfl⟩ := Finset.mem_image.mp h
      simp only [cliqueEdge, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact left_cliqueIndicator i e.1.1 false
      · exact left_cliqueIndicator j e.1.2 false
      · simp [leftLit, edgeVar, sharedVar]
  right_supported := by
    intro C hC l hl
    rcases Finset.mem_union.mp hC with h | h
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl
      exact right_colorIndicator (k := k) u c true
    · obtain ⟨⟨e, c⟩, _, rfl⟩ := Finset.mem_image.mp h
      simp only [colorEdge, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact right_colorIndicator (k := k) e.1.1 c false
      · exact right_colorIndicator (k := k) e.1.2 c false
      · simp [rightLit, edgeVar, sharedVar]

noncomputable def CliqueColoringCNF (N k : ℕ) : CNF (CliqueVars N k) :=
  (cliqueColoringSplit N k).A ∪ (cliqueColoringSplit N k).B

def splitAssignment {nx ny nz : ℕ} (x : Fin nx → Bool) (y : Fin ny → Bool)
    (z : Fin nz → Bool) (i : Fin (SplitVars nx ny nz)) : Bool :=
  Sum.elim x (Sum.elim y z) ((splitEquiv nx ny nz).symm i)

private theorem clause_pair_false {a : Fin n → Bool} {u v : Fin n} (hu : a u = true)
    (hv : a v = true) : ¬ evalClause a {(u, false), (v, false)} := by
  rintro ⟨l, hl, he⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl <;> simp [evalLit, hu, hv] at he

private theorem clause_edge_value {a : Fin n → Bool} {u v e : Fin n} {b : Bool}
    (hu : a u = true) (hv : a v = true)
    (h : evalClause a {(u, false), (v, false), (e, b)}) : a e = b := by
  obtain ⟨l, hl, he⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · simp [evalLit, hu] at he
  · simp [evalLit, hv] at he
  · exact he

theorem cliqueColoring_unsat {N k : ℕ} (hk : 1 ≤ k) : Unsat (CliqueColoringCNF N k) := by
  intro a ha
  have hA : evalCNF a (cliqueSide N k) := fun C hC => ha C (Finset.mem_union_left _ hC)
  have hB : evalCNF a (colorSide N k) := fun C hC => ha C (Finset.mem_union_right _ hC)
  have slot (i : Fin k) : ∃ u, a (cliqueIndicator i u) = true := by
    obtain ⟨l, hl, he⟩ := hA _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (show l ∈ picks (cliqueIndicator i) from hl)
    exact ⟨u, he⟩
  have color (u : Fin N) : ∃ c, a (colorIndicator (k := k) u c) = true := by
    obtain ⟨l, hl, he⟩ := hB _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp
      (show l ∈ picks (colorIndicator (k := k) u) from hl)
    exact ⟨c, he⟩
  choose f hf using slot
  choose χ hχ using color
  have inj : Function.Injective f := by
    intro i j he
    by_contra hn
    have hD := hA _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(i, j, f i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩)))
    exact clause_pair_false (hf i) (he ▸ hf j) hD
  have ordered (i j : Fin k) (hij : f i < f j) (hc : χ (f i) = χ (f j)) : False := by
    let e : EdgePair N := ⟨(f i, f j), hij⟩
    have hE := hA _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ (i, j, e))))
    have hC := hB _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ (e, χ (f i)))))
    have ht := clause_edge_value (hf i) (hf j) hE
    have hf' := clause_edge_value (hχ (f i)) (hc ▸ hχ (f j)) hC
    rw [ht] at hf'
    cases hf'
  have hcInj : Function.Injective (χ ∘ f) := by
    intro i j h
    by_contra hn
    rcases lt_or_gt_of_ne (fun he => hn (inj he)) with hlt | hgt
    · exact ordered i j hlt h
    · exact ordered j i hgt h.symm
  have hcard := Fintype.card_le_of_injective _ hcInj
  simp only [Fintype.card_fin] at hcard
  omega

theorem posGraph_satisfies_cliqueSide {N k : ℕ} (S : Finset (Fin N)) (hS : S.card = k) :
    ∃ a, Extends (ny := k * N) (nz := N * (k - 1)) (posGraph S) a ∧
      evalCNF a (cliqueSide N k) := by
  let f : Fin k ≃ S := (finCongr hS.symm).trans S.equivFin.symm
  let a := splitAssignment (posGraph S)
    (fun y : Fin (k * N) => decide ((f (finProdFinEquiv.symm y).1).val =
      (finProdFinEquiv.symm y).2)) (fun _ : Fin (N * (k - 1)) => false)
  have ha (i : Fin k) (u : Fin N) : a (cliqueIndicator i u) = decide ((f i).val = u) := by
    simp only [a, splitAssignment, cliqueIndicator, leftVar, Equiv.symm_apply_apply, Sum.elim_inr, Sum.elim_inl]
  refine ⟨a, fun e => by simp [a, splitAssignment, sharedVar], ?_⟩
  intro C hC
  rcases Finset.mem_union.mp hC with h | h
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (f i).val),
        by simp [evalLit, ha]⟩
    · obtain ⟨⟨i, j, u⟩, hj, rfl⟩ := Finset.mem_image.mp h
      by_cases hi : (f i).val = u
      · have hj' : (f j).val ≠ u := fun h => (Finset.mem_filter.mp hj).2
          (f.injective (Subtype.ext (hi.trans h.symm)))
        exact ⟨(cliqueIndicator j u, false), by simp [cliqueDistinct], by simp [evalLit, ha, hj']⟩
      · exact ⟨(cliqueIndicator i u, false), by simp [cliqueDistinct], by simp [evalLit, ha, hi]⟩
  · obtain ⟨⟨i, j, e⟩, _, rfl⟩ := Finset.mem_image.mp h
    by_cases hi : (f i).val = e.1.1
    · by_cases hj : (f j).val = e.1.2
      · refine ⟨(edgeVar k e, true), by simp [cliqueEdge], ?_⟩
        have he := edgeBit_posGraph S (ne_of_lt e.2)
        rw [edgeBit, dite_eq_left e.2] at he
        have hm₁ : e.1.1 ∈ S := hi ▸ (f i).property
        have hm₂ : e.1.2 ∈ S := hj ▸ (f j).property
        simpa [evalLit, a, splitAssignment, edgeVar, sharedVar, hm₁, hm₂] using he
      · exact ⟨(cliqueIndicator j e.1.2, false), by simp [cliqueEdge], by simp [evalLit, ha, hj]⟩
    · exact ⟨(cliqueIndicator i e.1.1, false), by simp [cliqueEdge], by simp [evalLit, ha, hi]⟩

theorem negGraph_satisfies_colorSide {N k : ℕ} (χ : Fin N → Fin (k - 1)) :
    ∃ a, Extends (ny := k * N) (nz := N * (k - 1)) (negGraph χ) a ∧
      evalCNF a (colorSide N k) := by
  let a := splitAssignment (negGraph χ) (fun _ : Fin (k * N) => false)
    (fun z : Fin (N * (k - 1)) => decide (χ (finProdFinEquiv.symm z).1 =
      (finProdFinEquiv.symm z).2))
  have ha (u : Fin N) (c : Fin (k - 1)) :
      a (colorIndicator (k := k) u c) = decide (χ u = c) := by
    simp only [a, splitAssignment, colorIndicator, rightVar, Equiv.symm_apply_apply, Sum.elim_inr]
  refine ⟨a, fun e => by simp [a, splitAssignment, sharedVar], ?_⟩
  intro C hC
  rcases Finset.mem_union.mp hC with h | h
  · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (χ u)), by simp [evalLit, ha]⟩
  · obtain ⟨⟨e, c⟩, _, rfl⟩ := Finset.mem_image.mp h
    by_cases hu : χ e.1.1 = c
    · by_cases hv : χ e.1.2 = c
      · refine ⟨(edgeVar k e, false), by simp [colorEdge], ?_⟩
        have he := edgeBit_negGraph χ (ne_of_lt e.2)
        rw [edgeBit, dite_eq_left e.2] at he
        simpa [evalLit, a, splitAssignment, edgeVar, sharedVar, hu, hv] using he
      · exact ⟨(colorIndicator (k := k) e.1.2 c, false), by simp [colorEdge], by simp [evalLit, ha, hv]⟩
    · exact ⟨(colorIndicator (k := k) e.1.1 c, false), by simp [colorEdge], by simp [evalLit, ha, hu]⟩

theorem razborov_separating_monotone_lower_bound {N k ℓ p : ℕ}
    (hℓ : 2 ≤ ℓ) (hp : 2 ≤ p) (hℓk : ℓ + 1 ≤ k) (hkN : k ≤ N) (hℓq : 2 * ℓ ^ 2 ≤ k - 1)
    (C : MonotoneCircuit (N.choose 2))
    (hPos : ∀ S : Finset (Fin N), S.card = k → C.eval (posGraph S) = true)
    (hNeg : ∀ χ : Fin N → Fin (k - 1), C.eval (negGraph χ) = false) :
    let m := ℓ.factorial * (p - 1) ^ ℓ
    N ^ (ℓ + 1) ≤ C.binarySize * m ^ 2 * k ^ (ℓ + 1) ∨
    2 ^ (p - 1) ≤ C.binarySize * m ^ 2 := by
  classical
  intro m
  have hq : 1 ≤ k - 1 := by omega
  obtain ⟨approx, EPos, ENeg, hEPosCard, hENegCard, hPosSound, hNegSound⟩ :=
    program_approx_exists hℓ hp hkN hℓq C.program
  let Mout := approx C.output
  by_cases hEmpty : Mout.family = ∅
  · left
    have hSub : posTestSet N k ⊆ EPos := by
      intro S hS
      by_contra hnotE
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hCtrue : C.program.trace Monotone.interpretation (posGraph S) C.output = true := by
        change C.eval (posGraph S) = true
        exact hPos S hScard
      have hEv := hPosSound S hS hnotE C.output hCtrue
      simp [Mout, hEmpty, evalFamily] at hEv
    have hChooseLe : N.choose k ≤
        C.binarySize * (m ^ 2 * (N - (ℓ + 1)).choose (k - (ℓ + 1))) := by
      rw [← card_posTestSet]
      exact le_trans (Finset.card_le_card hSub) hEPosCard
    have hRatio := pow_mul_choose_sub_le N k hkN (ℓ + 1) hℓk
    have hPosChoose : 0 < (N - (ℓ + 1)).choose (k - (ℓ + 1)) :=
      Nat.choose_pos (by omega)
    have hMul : N ^ (ℓ + 1) * (N - (ℓ + 1)).choose (k - (ℓ + 1)) ≤
        (C.binarySize * m ^ 2 * k ^ (ℓ + 1)) * (N - (ℓ + 1)).choose (k - (ℓ + 1)) := by
      calc N ^ (ℓ + 1) * (N - (ℓ + 1)).choose (k - (ℓ + 1))
          ≤ k ^ (ℓ + 1) * N.choose k := hRatio
        _ ≤ k ^ (ℓ + 1) * (C.binarySize * (m ^ 2 * (N - (ℓ + 1)).choose (k - (ℓ + 1)))) :=
            Nat.mul_le_mul_left _ hChooseLe
        _ = (C.binarySize * m ^ 2 * k ^ (ℓ + 1)) * (N - (ℓ + 1)).choose (k - (ℓ + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right hMul hPosChoose
  · right
    obtain ⟨A, hAM⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    let RainA : Finset (Fin N → Fin (k - 1)) :=
      Finset.univ.filter fun χ => Set.InjOn χ (A : Set (Fin N))
    have hRainSub : RainA ⊆ ENeg := by
      intro χ hχ
      by_contra hnotE
      have hInjA : Set.InjOn χ (A : Set (Fin N)) := (Finset.mem_filter.mp hχ).2
      have hEv : evalFamily Mout.family (negGraph χ) = true := by
        unfold evalFamily
        rw [decide_eq_true_iff]
        exact ⟨A, hAM, (evalClique_negGraph A χ).mpr hInjA⟩
      have hCtrue : C.eval (negGraph χ) = true := hNegSound χ hnotE C.output hEv
      rw [hNeg χ] at hCtrue
      cases hCtrue
    have hHalf := card_rainbow_ge_half hq hℓq A (Mout.clean A hAM).2
    have hENegGe : (k - 1) ^ N ≤ 2 * ENeg.card :=
      le_trans hHalf (Nat.mul_le_mul_left 2 (Finset.card_le_card hRainSub))
    have hPowSplit : 2 ^ p = 2 ^ (p - 1) * 2 := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
    have hQpos : 0 < (k - 1) ^ N := Nat.pow_pos hq
    have hMul : 2 ^ (p - 1) * (k - 1) ^ N ≤ (C.binarySize * m ^ 2) * (k - 1) ^ N := by
      calc 2 ^ (p - 1) * (k - 1) ^ N
          ≤ 2 ^ (p - 1) * (2 * ENeg.card) := Nat.mul_le_mul_left _ hENegGe
        _ = 2 ^ p * ENeg.card := by rw [hPowSplit]; ring
        _ ≤ C.binarySize * (m ^ 2 * (k - 1) ^ N) := hENegCard
        _ = (C.binarySize * m ^ 2) * (k - 1) ^ N := by ring
    exact Nat.le_of_mul_le_mul_right hMul hQpos

theorem razborov_separating_monotone_exp_family_lower (t : ℕ) (ht : 6 ≤ t)
    (C : MonotoneCircuit ((2 ^ (9 * t + 2)).choose 2))
    (hPos : ∀ S : Finset (Fin (2 ^ (9 * t + 2))), S.card = 2 ^ (2 * t + 2) →
      C.eval (posGraph S) = true)
    (hNeg : ∀ χ : Fin (2 ^ (9 * t + 2)) → Fin (2 ^ (2 * t + 2) - 1),
      C.eval (negGraph χ) = false) :
    2 ^ (t * 2 ^ t + 1) ≤ C.binarySize ∧ 2 ^ (t * 2 ^ t + 1) ≤ C.size := by
  let ℓ := 2 ^ t
  let p := 2 ^ (2 * t)
  let k := 2 ^ (2 * t + 2)
  let N := 2 ^ (9 * t + 2)
  have hℓ : 2 ≤ ℓ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp : 2 ≤ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hℓk : ℓ + 1 ≤ k := by
    have h1 : 2 ^ t < 2 ^ (2 * t + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hkN : k ≤ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hℓq : 2 * ℓ ^ 2 ≤ k - 1 := by
    have h1 : 2 * ℓ ^ 2 = 2 ^ (2 * t + 1) := by
      dsimp only [ℓ]
      rw [← pow_mul, ← pow_succ']
      ring_nf
    have h2 : k = 2 * 2 ^ (2 * t + 1) := by
      dsimp only [k]
      rw [show 2 * t + 2 = (2 * t + 1) + 1 by omega, pow_succ']
    have h3 : 1 ≤ 2 ^ (2 * t + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hmLe : (ℓ.factorial * (p - 1) ^ ℓ) ^ 2 ≤ 2 ^ (6 * t * ℓ) := by
    have hfac : ℓ.factorial ≤ 2 ^ (t * ℓ) := by
      calc ℓ.factorial ≤ ℓ ^ ℓ := factorial_le_pow_self ℓ
        _ = (2 ^ t) ^ ℓ := rfl
        _ = 2 ^ (t * ℓ) := (pow_mul 2 t ℓ).symm
    have hpPow : (p - 1) ^ ℓ ≤ 2 ^ (2 * t * ℓ) := by
      calc (p - 1) ^ ℓ ≤ p ^ ℓ := Nat.pow_le_pow_left (Nat.sub_le p 1) ℓ
        _ = (2 ^ (2 * t)) ^ ℓ := rfl
        _ = 2 ^ (2 * t * ℓ) := (pow_mul 2 (2 * t) ℓ).symm
    have hprod : ℓ.factorial * (p - 1) ^ ℓ ≤ 2 ^ (3 * t * ℓ) := by
      calc ℓ.factorial * (p - 1) ^ ℓ
          ≤ 2 ^ (t * ℓ) * 2 ^ (2 * t * ℓ) := Nat.mul_le_mul hfac hpPow
        _ = 2 ^ (t * ℓ + 2 * t * ℓ) := (pow_add 2 _ _).symm
        _ = 2 ^ (3 * t * ℓ) := by ring_nf
    calc (ℓ.factorial * (p - 1) ^ ℓ) ^ 2
        ≤ (2 ^ (3 * t * ℓ)) ^ 2 := Nat.pow_le_pow_left hprod 2
      _ = 2 ^ (6 * t * ℓ) := by rw [← pow_mul]; ring_nf
  have hBin : 2 ^ (t * 2 ^ t + 1) ≤ C.binarySize := by
    rcases razborov_separating_monotone_lower_bound (N := N) (k := k) (ℓ := ℓ) (p := p)
        hℓ hp hℓk hkN hℓq C hPos hNeg with hCase1 | hCase2
    · have hNpow : N ^ (ℓ + 1) = (2 ^ (7 * t)) ^ (ℓ + 1) * k ^ (ℓ + 1) := by
        dsimp only [N, k]
        rw [← mul_pow, ← pow_add]
        ring_nf
      have hkPos : 0 < k ^ (ℓ + 1) := Nat.pow_pos (Nat.pow_pos (by norm_num))
      have hDiv : (2 ^ (7 * t)) ^ (ℓ + 1) ≤ C.binarySize * (ℓ.factorial * (p - 1) ^ ℓ) ^ 2 := by
        rw [hNpow] at hCase1
        exact Nat.le_of_mul_le_mul_right hCase1 hkPos
      have hPow2 : 2 ^ (6 * t * ℓ) * 2 ^ (t * ℓ + 1) ≤ C.binarySize * 2 ^ (6 * t * ℓ) := by
        calc 2 ^ (6 * t * ℓ) * 2 ^ (t * ℓ + 1)
            = 2 ^ (6 * t * ℓ + (t * ℓ + 1)) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ (7 * t * (ℓ + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
          _ = (2 ^ (7 * t)) ^ (ℓ + 1) := pow_mul 2 (7 * t) (ℓ + 1)
          _ ≤ C.binarySize * (ℓ.factorial * (p - 1) ^ ℓ) ^ 2 := hDiv
          _ ≤ C.binarySize * 2 ^ (6 * t * ℓ) := Nat.mul_le_mul_left _ hmLe
      rw [mul_comm (2 ^ (6 * t * ℓ))] at hPow2
      exact Nat.le_of_mul_le_mul_right hPow2 (Nat.pow_pos (by norm_num))
    · have hExp : 6 * t * ℓ + (t * ℓ + 1) ≤ p - 1 := by
        have hLin := linear_le_two_pow_from_six t ht
        have hpEq : p = ℓ * ℓ := by
          dsimp only [p, ℓ]
          rw [← pow_add]
          ring_nf
        have h1 : 7 * t * ℓ + 2 ≤ ℓ * ℓ := by
          have hℓpos : 1 ≤ ℓ := by omega
          calc 7 * t * ℓ + 2 ≤ 7 * t * ℓ + ℓ := by omega
            _ = (7 * t + 1) * ℓ := by ring
            _ ≤ ℓ * ℓ := Nat.mul_le_mul_right ℓ hLin
        have h7 : 6 * t * ℓ + t * ℓ = 7 * t * ℓ := by ring
        omega
      have hPow2 : 2 ^ (t * ℓ + 1) * 2 ^ (6 * t * ℓ) ≤ C.binarySize * 2 ^ (6 * t * ℓ) := by
        calc 2 ^ (t * ℓ + 1) * 2 ^ (6 * t * ℓ)
            = 2 ^ (6 * t * ℓ + (t * ℓ + 1)) := by rw [← pow_add, add_comm]
          _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by norm_num) hExp
          _ ≤ C.binarySize * (ℓ.factorial * (p - 1) ^ ℓ) ^ 2 := hCase2
          _ ≤ C.binarySize * 2 ^ (6 * t * ℓ) := Nat.mul_le_mul_left _ hmLe
      exact Nat.le_of_mul_le_mul_right hPow2 (Nat.pow_pos (by norm_num))
  exact ⟨hBin, le_trans hBin C.binarySize_le_size⟩

theorem cliqueColoring_resolution_exp_family_lower (t : ℕ) (ht : 6 ≤ t)
    (p : ResProof (CliqueColoringCNF (2 ^ (9 * t + 2)) (2 ^ (2 * t + 2)))) :
    2 ^ (t * 2 ^ t) ≤ p.size := by
  obtain ⟨C, hsize, hA, hB⟩ :=
    krajicek_resolution_monotone_interpolation (cliqueColoringSplit _ _) p
  have h := (razborov_separating_monotone_exp_family_lower t ht C
    (fun S hS => hA _ (posGraph_satisfies_cliqueSide S hS))
    (fun χ => hB _ (negGraph_satisfies_colorSide χ))).1
  have h' := h.trans hsize
  rw [pow_succ, mul_comm] at h'
  exact Nat.le_of_mul_le_mul_left h' (by decide)

private theorem clique_family_at (t N k : ℕ) (ht : 6 ≤ t)
    (hN : N = 2 ^ (9 * t + 2)) (hk : k = 2 ^ (2 * t + 2))
    (p : ResProof (CliqueColoringCNF N k)) : 2 ^ (t * 2 ^ t) ≤ p.size := by
  subst N k
  exact cliqueColoring_resolution_exp_family_lower t ht p

set_option exponentiation.threshold 512 in
theorem cliqueColoring_resolution_concrete_384bit_floor
    (p : ResProof (CliqueColoringCNF (2 ^ 56) (2 ^ 14))) :
    2 ^ 384 ≤ 2 * p.size ∧ 2 ^ 383 < p.size := by
  have h := clique_family_at 6 (2 ^ 56) (2 ^ 14) (Nat.le_refl 6)
    (congrArg (fun e => (2 : ℕ) ^ e) (show 56 = 9 * 6 + 2 by decide))
    (congrArg (fun e => (2 : ℕ) ^ e) (show 14 = 2 * 6 + 2 by decide)) p
  have h384 : 2 ^ 384 ≤ p.size :=
    (congrArg (fun e => (2 : ℕ) ^ e) (show 6 * 2 ^ 6 = 384 by decide)) ▸ h
  have hlt : (2 : ℕ) ^ 383 < 2 ^ 384 :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 383 < 384)
  exact ⟨h384.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)), hlt.trans_le h384⟩

/-! Structural translations of clause proofs. -/

private theorem form_combo (a b : ℕ) (f g : Form n) :
    (ofForm f).combo a b (ofForm g) = ofForm (a • f + b • g) := by
  congr 1

private theorem form_divide {I s : List (LinIneq n)} {f : Form n} {b : ℤ}
    (d : ℕ) (hd : 0 < d) (h : ofForm (d • f + shift b) ∈ s)
    (hr : ceilDiv ((d : ℤ) * f.2 + b) d = f.2) :
    CPRule I s (ofForm f) := by
  refine .divide h d hd ?_ ?_
  · ext i
    simp [ofForm, shift, nsmul_eq_mul]
  · simpa [ofForm, shift, nsmul_eq_mul] using hr.symm

private def Extension {I : List (LinIneq n)} (s : List (LinIneq n)) (k : ℕ)
    (L : LinIneq n) : Prop :=
  ∃ t : List (LinIneq n), CPTrace I (t ++ s) ∧ L ∈ t ++ s ∧ t.length ≤ k

private theorem extend_rule {I s : List (LinIneq n)} {L : LinIneq n}
    (h : CPTrace I s) (r : CPRule I s L) : Extension (I := I) s 1 L :=
  ⟨[L], .cons h r, by simp, by simp⟩

private theorem Extension.bind {I s : List (LinIneq n)} {L M : LinIneq n} {a b : ℕ}
    (h : Extension (I := I) s a L)
    (f : ∀ t : List (LinIneq n), CPTrace I t → (∀ v ∈ s, v ∈ t) → L ∈ t →
      Extension (I := I) t b M) : Extension (I := I) s (a + b) M := by
  obtain ⟨u, hu, hL, hlen⟩ := h
  obtain ⟨v, hv, hM, hlen'⟩ := f (u ++ s) hu (fun w hw => List.mem_append_right u hw) hL
  exact ⟨v ++ u, by simpa only [List.append_assoc] using hv,
    by simpa only [List.append_assoc] using hM, by simp only [List.length_append]; omega⟩

private theorem appendLiteral {I s : List (LinIneq n)} (h : CPTrace I s) (f : Form n)
    (hf : ofForm f ∈ s) (l : Lit n) :
    Extension (I := I) s 2 (ofForm (f + literalForm l)) := by
  have hr : CPRule I s (ofForm (literalForm l)) := by
    obtain ⟨i, b⟩ := l
    cases b
    · exact .upper i
    · exact .lower i
  exact (extend_rule h hr).bind fun _ ht sub hL => by
    simpa only [form_combo, one_nsmul] using (extend_rule ht (.combo (sub _ hf) hL 1 1))

private theorem appendLiterals {I s : List (LinIneq n)} (h : CPTrace I s) (f : Form n)
    (hf : ofForm f ∈ s) (D : Clause n) :
    Extension (I := I) s (2 * D.card) (ofForm (f + clauseForm D)) := by
  classical
  induction D using Finset.induction_on generalizing s f with
  | empty => exact ⟨[], by simpa using h, by simpa [clauseForm] using hf, by simp⟩
  | @insert l D hl ih =>
    have he := (appendLiteral h f hf l).bind (fun _ ht _ hm => ih ht _ hm)
    simpa [clauseForm, Finset.sum_insert hl, Finset.card_insert_of_notMem hl,
      Nat.mul_add, add_assoc, add_comm 2] using he

private theorem weaken_cp {I s : List (LinIneq n)} (h : CPTrace I s)
    {A C : Clause n} (hA : clauseToIneq A ∈ s) (sub : A ⊆ C) :
    Extension (I := I) s (2 * (C \ A).card) (clauseToIneq C) := by
  have hsum : clauseForm (C \ A) + clauseForm A = clauseForm C :=
    Finset.sum_sdiff sub
  simpa [clauseToIneq, ← hsum, add_left_comm, add_comm] using
    appendLiterals h (clauseForm A + shift 1) hA (C \ A)

private theorem pivot_form (v : Fin n) : literalForm (v, true) + literalForm (v, false) =
    shift (-1) := by
  apply Prod.ext
  · funext i
    by_cases hi : i = v <;> simp [literalForm, LinIneq.form, boolLower, boolUpper, shift, hi]
  · rfl

private theorem resolve_cp {I s : List (LinIneq n)} (h : CPTrace I s)
    {A B C : Clause n} (hA : clauseToIneq A ∈ s) (hB : clauseToIneq B ∈ s)
    (hr : IsResolvent A B C) :
    Extension (I := I) s (2 * C.card + 2) (clauseToIneq C) := by
  classical
  obtain ⟨v, hv, hv', rfl⟩ := hr
  let U := A.erase (v, true)
  let W := B.erase (v, false)
  let D := (U ∪ W) \ (U ∩ W)
  have hsum : (clauseToIneq A).combo 1 1 (clauseToIneq B) =
      ofForm (clauseForm (U ∪ W) + clauseForm (U ∩ W) + shift 1) := by
    have hA' : clauseForm U + literalForm (v, true) = clauseForm A :=
      Finset.sum_erase_add _ _ hv
    have hB' : clauseForm W + literalForm (v, false) = clauseForm B :=
      Finset.sum_erase_add _ _ hv'
    have hu : clauseForm (U ∪ W) + clauseForm (U ∩ W) = clauseForm U + clauseForm W :=
      Finset.sum_union_inter
    have hshift : shift 1 + shift 1 + shift (-1) = (shift 1 : Form n) := by
      ext <;> simp [shift]
    simp only [clauseToIneq, form_combo, one_nsmul, ← hA', ← hB', hu]
    congr 1
    calc
      _ = clauseForm U + clauseForm W +
          (shift 1 + shift 1 + (literalForm (v, true) + literalForm (v, false))) := by abel
      _ = _ := by rw [pivot_form, hshift]
  have hsD : clauseForm D + clauseForm (U ∩ W) = clauseForm (U ∪ W) :=
    Finset.sum_sdiff (Finset.inter_subset_left.trans Finset.subset_union_left)
  have hbal : clauseForm (U ∪ W) + clauseForm (U ∩ W) + shift 1 + clauseForm D =
      2 • (clauseForm (U ∪ W) + shift 1) + shift (-1) := by
    have hs : 2 • (shift 1 : Form n) + shift (-1) = shift 1 := by
      ext <;> simp [shift]
    calc
      _ = clauseForm (U ∪ W) + (clauseForm D + clauseForm (U ∩ W)) + shift 1 := by abel
      _ = _ := by rw [hsD, smul_add, add_assoc (2 • clauseForm (U ∪ W)), hs, two_nsmul, add_assoc]
  have hrnd (b : ℤ) : ceilDiv (2 * b - 1) 2 = b := by
    apply le_antisymm
    · apply (ceilDiv_le_iff (by decide)).2
      norm_num
    · by_contra! h
      have h' : ceilDiv (2 * b - 1) 2 ≤ b - 1 := by omega
      have hn := (ceilDiv_le_iff (by decide)).1 h'
      norm_num at hn
      omega
  have he := (extend_rule h (hsum ▸ CPRule.combo hA hB 1 1)).bind fun _ ht _ hm =>
    (appendLiterals ht _ hm D).bind fun _ ht' _ hb => by
      rw [hbal] at hb
      exact extend_rule ht' (form_divide 2 (by decide) hb (by simpa only [sub_eq_add_neg, Nat.cast_ofNat] using
        (hrnd (clauseForm (U ∪ W) + shift 1).2)))
  obtain ⟨t, ht, hm, hlen⟩ := he
  refine ⟨t, ht, hm, ?_⟩
  change t.length ≤ 2 * (U ∪ W).card + 2
  have hD : D.card ≤ (U ∪ W).card := Finset.card_le_card Finset.sdiff_subset
  omega

private theorem res_to_cp_trace {F : CNF n} {s : List (Clause n)}
    {I : List (LinIneq n)} (hInput : ∀ C ∈ F, clauseToIneq C ∈ I) (h : Trace F s) :
    ∃ t, CPTrace I t ∧ (∀ C ∈ s, clauseToIneq C ∈ t) ∧
      t.length ≤ (4 * n + 2) * s.length := by
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | @cons s C _ rule ih =>
    obtain ⟨t, ht, hmem, hlen⟩ := ih
    have hC : C.card ≤ 2 * n := by
      simpa [Fintype.card_prod, Nat.mul_comm] using Finset.card_le_univ C
    have ext : Extension (I := I) t (4 * n + 2) (clauseToIneq C) := by
      cases rule with
      | input hi =>
        obtain ⟨u, hu, hm, hb⟩ := extend_rule ht (.input (hInput _ hi))
        exact ⟨u, hu, hm, by omega⟩
      | @weaken A _ hA sub =>
        obtain ⟨u, hu, hm, hb⟩ := weaken_cp ht (hmem _ hA) sub
        have hd := Finset.card_le_card (Finset.sdiff_subset (s := C) (t := A))
        exact ⟨u, hu, hm, by omega⟩
      | resolve hA hB hr =>
        obtain ⟨u, hu, hm, hb⟩ := resolve_cp ht (hmem _ hA) (hmem _ hB) hr
        exact ⟨u, hu, hm, by omega⟩
    obtain ⟨u, hu, hm, hb⟩ := ext
    refine ⟨u ++ t, hu, ?_, ?_⟩
    · intro D hD
      rcases List.mem_cons.mp hD with rfl | hD
      · exact hm
      · exact List.mem_append_right u (hmem D hD)
    · simp only [List.length_append, List.length_cons, Nat.mul_succ]
      omega

private theorem translate_resolution {F : CNF n} {I : List (LinIneq n)}
    (hInput : ∀ C ∈ F, clauseToIneq C ∈ I) (p : ResProof F) :
    ∃ q : CPProof I, q.size ≤ (4 * n + 2) * p.size + 1 := by
  obtain ⟨t, ht, hm, hl⟩ := res_to_cp_trace hInput p.valid
  have h : contradiction n ∈ t := empty_clause ▸ hm ∅ (headMem p.ends)
  have hcopy : CPRule I t (contradiction n) := by
    simpa [LinIneq.combo, contradiction, Pi.zero_def] using
      (CPRule.combo (I := I) h h 1 0)
  exact ⟨⟨contradiction n :: t, .cons ht hcopy, rfl⟩, by
    simpa [CPProof.size, ResProof.size] using Nat.add_le_add_right hl 1⟩

/-- Clause normalization uses at most two Boolean-bound steps per literal of the resolvent. -/
theorem resProof_to_cpProof {F : CNF n} (p : ResProof F) :
    ∃ q : CPProof (cnfToIneqs F), q.size ≤ (4 * n + 2) * p.size + 1 :=
  translate_resolution (fun _ => input_clause) p

theorem secp256k1GridCNF_cp_of_res (m : ℕ) [NeZero m]
    (p : ResProof (secp256k1GridCNF m)) :
    ∃ q : CPProof (cnfToIneqs (secp256k1GridCNF m)),
      q.size ≤ (4 * gridVars m + 2) * p.size + 1 :=
  resProof_to_cpProof p

/-- The generator-sum constraint is an integer-linear equality with a bounded carry. -/
theorem secp256k1_curveChecks_integer_linear (m : ℕ) [NeZero m]
    (x : Fin (gridVars m) → ZMod 2) (v : GridV m) :
    curveChecks x v ↔ ∃ k : ℕ, k ≤ 3 ∧
      (∑ e ∈ (gridParity m).incident v, ((x e).val : ℤ)) =
        2 * (k : ℤ) + ((gridParity m).charge v).val := by
  let E := (gridParity m).incident v
  let t := ∑ e ∈ E, (x e).val
  let c := ((gridParity m).charge v).val
  have hc : c < 2 := ZMod.val_lt _
  have hE : E.card ≤ 6 :=
    (Finset.card_union_le ..).trans ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (by decide))
  have ht : t ≤ 6 := by
    exact (Finset.sum_le_card_nsmul _ _ 1 (fun e _ => by
      have h := (x e).val_lt
      omega)).trans (by simpa using hE)
  have hpar : Checks (gridParity m) x v ↔ t % 2 = c := by
    have hcast : (t : ZMod 2) = ∑ e ∈ E, x e := by simp [t, Nat.cast_sum]
    change (∑ e ∈ E, x e) = (gridParity m).charge v ↔ _
    rw [← hcast, ← ZMod.natCast_zmod_val ((gridParity m).charge v),
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hc]
  rw [curveChecks_iff, hpar]
  have hsum : (∑ e ∈ E, ((x e).val : ℤ)) = (t : ℤ) := by simp [t]
  change _ ↔ ∃ k : ℕ, k ≤ 3 ∧ (∑ e ∈ E, ((x e).val : ℤ)) = 2 * (k : ℤ) + (c : ℤ)
  rw [hsum]
  constructor
  · intro h
    refine ⟨t / 2, by omega, ?_⟩
    exact_mod_cast (show t = 2 * (t / 2) + c by omega)
  · rintro ⟨k, _, h⟩
    have he : t = 2 * k + c := by exact_mod_cast h
    omega

/-! The pigeonhole proof adds pair inequalities and rounds each column to capacity one. -/

private theorem Extension.mono {I s : List (LinIneq n)} {L : LinIneq n} {a b : ℕ}
    (h : Extension (I := I) s a L) (hle : a ≤ b) : Extension (I := I) s b L := by
  obtain ⟨t, ht, hm, hb⟩ := h
  exact ⟨t, ht, hm, hb.trans hle⟩

private theorem extend_sum {ι : Type} {I s : List (LinIneq n)}
    (hs : CPTrace I s) (f : Form n) (hf : ofForm f ∈ s)
    (g : ι → Form n) (S : Finset ι) (b : ℕ)
    (hg : ∀ i ∈ S, ∀ t, CPTrace I t → Extension (I := I) t b (ofForm (g i))) :
    Extension (I := I) s ((b + 1) * S.card) (ofForm (f + ∑ i ∈ S, g i)) := by
  classical
  induction S using Finset.induction_on generalizing s f with
  | empty => exact ⟨[], by simpa using hs, by simpa using hf, by simp⟩
  | @insert i S hi ih =>
    have he := (hg i (Finset.mem_insert_self _ _) s hs).bind fun t ht sub hm =>
      (by
        simpa only [form_combo, one_nsmul] using
          extend_rule ht (CPRule.combo (sub _ hf) hm 1 1) :
        Extension (I := I) t 1 (ofForm (f + g i)))
    have he' := he.bind fun t ht _ hm =>
      ih ht _ hm (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.mul_succ,
      add_assoc, add_comm (b + 1)] using he'

private theorem extend_zero {I s : List (LinIneq n)} (h : CPTrace I s) {L : LinIneq n}
    (hm : L ∈ s) : Extension (I := I) s 1 (ofForm 0) := by
  have he : L.combo 0 0 L = ofForm 0 := by simp [LinIneq.combo, ofForm, Pi.zero_def]
  exact extend_rule h (he ▸ CPRule.combo hm hm 0 0)

private def posUnit (i : Fin n) : Form n := (boolLower i).form
private def negUnit (i : Fin n) : Form n := (boolUpper i).form + shift 1

private theorem units_cancel (i : Fin n) : posUnit i + negUnit i = 0 := by
  change literalForm (i, true) + ((literalForm (i, false)) + shift 1) = 0
  rw [← add_assoc, pivot_form]
  ext <;> simp [shift]

private theorem negUnit_rhs (i : Fin n) : (negUnit i).2 = 0 := by
  simp [negUnit, LinIneq.form, boolUpper, shift]

private theorem amo_round (r : ℕ) (hr : 0 < r) :
    ceilDiv ((r : ℤ) * (-1) + (1 - (r : ℤ))) r = -1 := by
  apply le_antisymm
  · apply (ceilDiv_le_iff hr).2
    have hc : (0 : ℤ) < r := by exact_mod_cast hr
    linarith
  · by_contra! h
    have hh : ceilDiv ((r : ℤ) * (-1) + (1 - (r : ℤ))) r ≤ -2 := by omega
    have hh' := (ceilDiv_le_iff hr).1 hh
    linarith

private theorem extend_amo {ι : Type} {I s : List (LinIneq n)} (v : ι → Fin n)
    (h : CPTrace I s) (S : Finset ι) (hS : S.Nonempty)
    (inputs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ofForm (negUnit (v i) + negUnit (v j) + shift (-1)) ∈ I) :
    Extension (I := I) s (3 * S.card ^ 2) (ofForm ((∑ i ∈ S, negUnit (v i)) + shift (-1))) := by
  classical
  induction S using Finset.induction_on generalizing s with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert i S hi ih =>
    by_cases hs : S.Nonempty
    · let f : Form n := ∑ j ∈ S, negUnit (v j)
      let g : Form n := negUnit (v i)
      let r := S.card
      have hr : 0 < r := Finset.card_pos.mpr hs
      have hprev := ih h hs (fun j hj k hk hjk =>
        inputs j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk)
      have hpair (j : ι) (hj : j ∈ S) : ∀ t, CPTrace I t →
          Extension (I := I) t 1 (ofForm (g + negUnit (v j) + shift (-1))) :=
        fun _ ht => extend_rule ht (.input (inputs i (Finset.mem_insert_self _ _)
          j (Finset.mem_insert_of_mem hj) (fun he => hi (he.symm ▸ hj))))
      have hsum : (∑ j ∈ S, (g + negUnit (v j) + shift (-1))) =
          r • g + f + r • shift (-1) := by
        simp [f, r, Finset.sum_add_distrib]
      have hshift : (r - 1) • (shift (-1) : Form n) + r • shift (-1) = shift (1 - 2 * (r : ℤ)) := by
        have hc : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Nat.cast_sub hr
        ext
        all_goals simp [shift, hc]
        ring
      have hbal : (r - 1) • (f + shift (-1)) + (r • g + f + r • shift (-1)) =
          r • (g + f + shift (-1)) + shift (1 - (r : ℤ)) := by
        have hr' : r - 1 + 1 = r := Nat.sub_add_cancel hr
        have hf' : (r - 1) • f + f = r • f := by
          have he := add_smul (r - 1) (1 : ℕ) f
          rw [hr', one_nsmul] at he
          exact he.symm
        have hsh : (r : ℕ) • (shift (-1) : Form n) + shift (1 - (r : ℤ)) =
            shift (1 - 2 * (r : ℤ)) := by
          ext
          all_goals simp [shift]
          ring
        simp only [smul_add]
        calc
          _ = r • g + ((r - 1) • f + f) + ((r - 1) • shift (-1) + r • shift (-1)) := by abel
          _ = _ := by rw [hf', hshift, add_assoc (r • g + r • f), hsh]
      have hrhs : (g + f + shift (-1)).2 = -1 := by
        have he := map_sum (AddMonoidHom.snd (Fin n → ℤ) ℤ) (fun i => negUnit (v i)) S
        change f.2 = ∑ i ∈ S, (negUnit (v i)).2 at he
        rw [Prod.snd_add, Prod.snd_add, he]
        simp [g, shift, negUnit_rhs]
      change Extension (I := I) s (3 * r ^ 2) (ofForm (f + shift (-1))) at hprev
      have he := hprev.bind fun _ ht _ hm =>
        (extend_zero ht hm).bind fun _ ht' sub hz =>
          ((extend_sum ht' 0 hz (fun j => g + negUnit (v j) + shift (-1)) S 1 hpair).bind
            fun _ ht'' sub' hs' => by
              rw [zero_add, hsum] at hs'
              have hc := extend_rule ht'' (CPRule.combo (sub' _ (sub _ hm)) hs' (r - 1) 1)
              exact (by simpa only [form_combo, one_nsmul, hbal] using hc :
                Extension (I := I) _ 1 (ofForm (r • (g + f + shift (-1)) + shift (1 - (r : ℤ)))))).bind
                fun _ ht''' _ hscaled =>
                  extend_rule ht''' (form_divide r hr hscaled (by rw [hrhs]; exact amo_round r hr))
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      apply Extension.mono he
      change 3 * r ^ 2 + (1 + (2 * r + 1 + 1)) ≤ 3 * (r + 1) ^ 2
      nlinarith
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst S
      have hU : ofForm (negUnit (v i) + shift (-1)) = boolUpper (v i) := by
        have hz : (shift 1 : Form n) + shift (-1) = 0 := by ext <;> simp [shift]
        rw [negUnit, add_assoc, hz, add_zero]
        rfl
      simpa [Finset.sum_singleton, hU] using
        (extend_rule h (CPRule.upper (I := I) (v i))).mono (by decide : 1 ≤ 3)

private theorem phpPigeon_form {m : ℕ} (i : Fin (m + 1)) :
    clauseToIneq (phpPigeon i) =
      ofForm ((∑ j : Fin m, posUnit (finProdFinEquiv (i, j))) + shift 1) := by
  unfold clauseToIneq clauseForm phpPigeon
  rw [Finset.sum_image]
  · rfl
  · intro j _ k _ he
    exact congrArg Prod.snd (finProdFinEquiv.injective (congrArg Prod.fst he))

private theorem phpHole_form {m : ℕ} {i k : Fin (m + 1)} (h : i ≠ k) (j : Fin m) :
    clauseToIneq (phpHole i k j) =
      ofForm (negUnit (finProdFinEquiv (i, j)) + negUnit (finProdFinEquiv (k, j)) + shift (-1)) := by
  have hn : ((finProdFinEquiv (i, j), false) : Lit ((m+1)*m)) ≠ (finProdFinEquiv (k, j), false) :=
    fun he => h (congrArg Prod.fst (finProdFinEquiv.injective (congrArg Prod.fst he)))
  have hs : (shift 1 : Form ((m+1)*m)) + shift 1 + shift (-1) = shift 1 := by
    ext <;> simp [shift]
  unfold clauseToIneq clauseForm phpHole
  rw [Finset.sum_insert (by simpa using hn), Finset.sum_singleton]
  congr 1
  change _ = (literalForm (finProdFinEquiv (i,j), false) + shift 1) +
    (literalForm (finProdFinEquiv (k,j), false) + shift 1) + shift (-1)
  conv_lhs => rw [← hs]
  abel

private theorem shift_add {n : ℕ} (a b : ℤ) : (shift a : Form n) + shift b = shift (a + b) := by
  ext <;> simp [shift]

theorem php_cp_poly_size (m : ℕ) :
    ∃ p : CPProof (cnfToIneqs (PHP m)), p.size ≤ 4 * (m + 1) ^ 3 + 6 := by
  classical
  let I := cnfToIneqs (PHP m)
  let row : Fin (m + 1) → Form ((m + 1) * m) := fun i =>
    (∑ j : Fin m, posUnit (finProdFinEquiv (i, j))) + shift 1
  let col : Fin m → Form ((m + 1) * m) := fun j =>
    (∑ i : Fin (m + 1), negUnit (finProdFinEquiv (i, j))) + shift (-1)
  have hrow (i : Fin (m + 1)) : ofForm (row i) ∈ I := by
    rw [← phpPigeon_form i]
    exact input_clause (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hcol (j : Fin m) (t : List (LinIneq ((m + 1) * m))) (ht : CPTrace I t) :
      Extension (I := I) t (3 * (m + 1) ^ 2) (ofForm (col j)) := by
    simpa only [col, Finset.card_univ, Fintype.card_fin] using
      extend_amo (fun i : Fin (m + 1) => finProdFinEquiv (i,j)) ht Finset.univ
        Finset.univ_nonempty (fun i _ k _ hik => by
          rw [← phpHole_form hik]
          exact input_clause (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(i, k, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩, rfl⟩)))
  have hsum : (∑ i, row i) + (∑ j, col j) = shift 1 := by
    have hp : (∑ i : Fin (m + 1), shift (1 : ℤ)) = (shift ((m : ℤ) + 1) : Form ((m + 1) * m)) := by
      ext <;> simp [shift]
    have hn : (∑ j : Fin m, shift (-1 : ℤ)) = (shift (-(m : ℤ)) : Form ((m + 1) * m)) := by
      ext <;> simp [shift]
    simp only [row, col, Finset.sum_add_distrib, hp, hn]
    have hswap : (∑ j : Fin m, ∑ i : Fin (m + 1), negUnit (finProdFinEquiv (i,j))) =
        ∑ i : Fin (m + 1), ∑ j : Fin m, negUnit (finProdFinEquiv (i,j)) := Finset.sum_comm
    rw [hswap]
    have hc : (∑ i : Fin (m + 1), ∑ j : Fin m, posUnit (finProdFinEquiv (i,j))) +
        (∑ i : Fin (m + 1), ∑ j : Fin m, negUnit (finProdFinEquiv (i,j))) = 0 := by
      simp only [← Finset.sum_add_distrib, units_cancel, Finset.sum_const_zero]
    calc
      _ = ((∑ i : Fin (m + 1), ∑ j : Fin m, posUnit (finProdFinEquiv (i,j))) +
          (∑ i : Fin (m + 1), ∑ j : Fin m, negUnit (finProdFinEquiv (i,j)))) +
          (shift ((m : ℤ) + 1) + shift (-(m : ℤ))) := by abel
      _ = _ := by rw [hc, zero_add, shift_add]; congr 1; ring
  have he := (extend_rule (.nil : CPTrace I []) (CPRule.input (hrow 0))).bind
    fun _ ht _ hm => (extend_zero ht hm).bind fun _ ht' _ hz =>
      (extend_sum ht' 0 hz row Finset.univ 1
        (fun i _ _ ht'' => extend_rule ht'' (.input (hrow i)))).bind
          fun _ ht'' _ hrows => by
            rw [zero_add] at hrows
            have he' := extend_sum ht'' _ hrows col Finset.univ _ (fun j _ => hcol j)
            rw [hsum] at he'
            exact he'
  obtain ⟨t, ht, hbad, hlen⟩ := he
  rw [List.append_nil] at ht hbad
  have hc : ofForm (shift 1 : Form ((m + 1) * m)) = contradiction ((m + 1) * m) := rfl
  rw [hc] at hbad
  have hcopy : CPRule I t (contradiction ((m + 1) * m)) := by
    simpa [LinIneq.combo, contradiction, Pi.zero_def] using
      (CPRule.combo (I := I) hbad hbad 1 0)
  simp only [Finset.card_univ, Fintype.card_fin] at hlen
  refine ⟨⟨_ :: t, .cons ht hcopy, rfl⟩, ?_⟩
  simp only [CPProof.size, List.length_cons]
  nlinarith

theorem cp_exponentially_stronger_than_treeRes (m : ℕ) :
    (∃ p : CPProof (cnfToIneqs (PHP m)), p.size ≤ 4 * (m + 1) ^ 3 + 6) ∧
      (∀ t : TreeResProof (PHP m), 2 ^ (m - 1) ≤ t.treeSize) ∧
      (∀ p : ResProof (PHP m), m ≤ p.width) :=
  ⟨php_cp_poly_size m, php_tree_size_lower, php_width_ge⟩

/-! Pudlák interpolation. Each line carries an integer threshold. When positive and negative
shared coefficients cancel, the corresponding nonnegative correction is added to the threshold.
Rounding is an order-preserving unary gate. Integer gates act on real inputs via the floor map. -/

structure MonotoneIntGate where
  arity : ℕ
  arity_le_two : arity ≤ 2
  run : (Fin arity → ℤ) → ℤ
  monotone_run : Monotone run

abbrev realSignature : Signature := ⟨MonotoneIntGate, MonotoneIntGate.arity⟩

def integerInterpretation : Interpretation realSignature ℤ := MonotoneIntGate.run

noncomputable def realInterpretation : Interpretation realSignature ℝ :=
  fun op u => (op.run (fun i => ⌊u i⌋) : ℝ)

theorem realInterpretation_monotone (op : MonotoneIntGate) :
    Monotone (realInterpretation op) := by
  intro u v huv
  unfold realInterpretation
  exact_mod_cast op.monotone_run (fun i => Int.floor_mono (huv i))

structure MonotoneRealCircuit (n : ℕ) where
  {size : ℕ}
  program : Program realSignature n size
  output : Wire n size

noncomputable def MonotoneRealCircuit.eval {n : ℕ} (C : MonotoneRealCircuit n) (x : Fin n → Bool) : ℝ :=
  C.program.trace realInterpretation (fun i => if x i then 1 else 0) C.output

private def bit (b : Bool) : ℤ := if b then 1 else 0

private theorem real_trace {n r : ℕ} (p : Program realSignature n r) (v : Fin n → ℤ)
    (w : Wire n r) :
    p.trace realInterpretation (fun i => (v i : ℝ)) w =
      ((p.trace integerInterpretation v w : ℤ) : ℝ) := by
  induction p with
  | empty =>
    cases w with
    | input i => rfl
    | gate i => exact Fin.elim0 i
  | @gate g p L ih =>
    cases w using Wire.lastCases with
    | last =>
      simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval,
        realInterpretation, integerInterpretation]
      congr 2
      funext i
      change ⌊p.trace realInterpretation (fun i => (v i : ℝ)) (L.wires i)⌋ =
        p.trace integerInterpretation v (L.wires i)
      rw [ih, Int.floor_intCast]
    | castSucc w =>
      simpa only [Program.trace_gate_castSucc] using ih w

section RealInterpolation

variable {nx ny nz : ℕ}
local notation "V" => SplitVars nx ny nz
local notation "X" => sharedVar (nx := nx) (ny := ny) (nz := nz)
local notation "Y" => leftVar (nx := nx) (ny := ny) (nz := nz)
local notation "Z" => rightVar (nx := nx) (ny := ny) (nz := nz)

def LeftSupported (L : LinIneq V) : Prop :=
  (∀ i, 0 ≤ L.coeffs (X i)) ∧ ∀ i, L.coeffs (Z i) = 0

def RightSupported (L : LinIneq V) : Prop :=
  (∀ i, L.coeffs (X i) ≤ 0) ∧ ∀ i, L.coeffs (Y i) = 0

structure SplitIneqs (nx ny nz : ℕ) where
  A : List (LinIneq (SplitVars nx ny nz))
  B : List (LinIneq (SplitVars nx ny nz))
  left_supported : ∀ L ∈ A, LeftSupported (nx := nx) (ny := ny) (nz := nz) L
  right_supported : ∀ L ∈ B, RightSupported (nx := nx) (ny := ny) (nz := nz) L

def Satisfies {n : ℕ} (I : List (LinIneq n)) (a : Fin n → Bool) : Prop :=
  ∀ L ∈ I, L.sat a

private def leftScore (L : LinIneq V) (a : Fin V → Bool) : ℤ :=
  (∑ i, max (L.coeffs (X i)) 0 * bit (a (X i))) + ∑ i, L.coeffs (Y i) * bit (a (Y i))

private def rightScore (L : LinIneq V) (a : Fin V → Bool) : ℤ :=
  (∑ i, min (L.coeffs (X i)) 0 * bit (a (X i))) + ∑ i, L.coeffs (Z i) * bit (a (Z i))

private theorem eval_split (L : LinIneq V) (a : Fin V → Bool) :
    L.eval a = leftScore (nx := nx) (ny := ny) (nz := nz) L a +
      rightScore (nx := nx) (ny := ny) (nz := nz) L a := by
  have he := Equiv.sum_comp (splitEquiv nx ny nz) (fun i => L.coeffs i * bit (a i))
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at he
  change _ = L.eval a at he
  rw [← he]
  unfold leftScore rightScore
  have hShared : (∑ i, L.coeffs (X i) * bit (a (X i))) =
      (∑ i, max (L.coeffs (X i)) 0 * bit (a (X i))) +
      ∑ i, min (L.coeffs (X i)) 0 * bit (a (X i)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_mul, max_add_min]
    simp
  change (∑ i, L.coeffs (X i) * bit (a (X i))) +
    ((∑ i, L.coeffs (Y i) * bit (a (Y i))) + (∑ i, L.coeffs (Z i) * bit (a (Z i)))) = _
  rw [hShared]
  abel

private theorem rightScore_zero {L : LinIneq V}
    (h : LeftSupported (nx := nx) (ny := ny) (nz := nz) L) (a : Fin V → Bool) :
    rightScore (nx := nx) (ny := ny) (nz := nz) L a = 0 := by
  simp [rightScore, fun i => min_eq_right (h.1 i), h.2]

private theorem leftScore_zero {L : LinIneq V}
    (h : RightSupported (nx := nx) (ny := ny) (nz := nz) L) (a : Fin V → Bool) :
    leftScore (nx := nx) (ny := ny) (nz := nz) L a = 0 := by
  simp [leftScore, fun i => max_eq_right (h.1 i), h.2]

private def InterpolatesIneq (S : SplitIneqs nx ny nz) (L : LinIneq V)
    (f : (Fin nx → Bool) → ℤ) : Prop :=
  (∀ x a, Extends (ny := ny) (nz := nz) x a → Satisfies S.A a →
    L.rhs ≤ leftScore (nx := nx) (ny := ny) (nz := nz) L a + f x) ∧
  (∀ x a, Extends (ny := ny) (nz := nz) x a → Satisfies S.B a →
    f x ≤ rightScore (nx := nx) (ny := ny) (nz := nz) L a)

private theorem seed_left (S : SplitIneqs nx ny nz) {L : LinIneq V}
    (hs : LeftSupported (nx := nx) (ny := ny) (nz := nz) L)
    (h : ∀ a, Satisfies S.A a → L.sat a) : InterpolatesIneq S L (fun _ => 0) := by
  have hz := rightScore_zero hs
  constructor
  · intro x a _ ha
    have he := eval_split (nx := nx) (ny := ny) (nz := nz) L a
    rw [hz] at he
    rw [← he]
    exact h a ha
  · intro x a _ _
    rw [hz]

private theorem seed_right (S : SplitIneqs nx ny nz) {L : LinIneq V}
    (hs : RightSupported (nx := nx) (ny := ny) (nz := nz) L)
    (h : ∀ a, Satisfies S.B a → L.sat a) : InterpolatesIneq S L (fun _ => L.rhs) := by
  have hz := leftScore_zero hs
  constructor
  · intro x a _ _
    rw [hz, zero_add]
  · intro x a _ ha
    have he := eval_split (nx := nx) (ny := ny) (nz := nz) L a
    rw [hz, zero_add] at he
    rw [← he]
    exact h a ha

private theorem zero_of_other_region {i j : Fin V} (h : i ≠ j) :
    (boolLower i).coeffs j = 0 ∧ (boolUpper i).coeffs j = 0 := by
  simp [boolLower, boolUpper, Ne.symm h]

private theorem cube_seeds (S : SplitIneqs nx ny nz) (i : Fin V) :
    (∃ b, InterpolatesIneq S (boolLower i) (fun _ => b)) ∧
      (∃ b, InterpolatesIneq S (boolUpper i) (fun _ => b)) := by
  have hlo (a : Fin V → Bool) : (boolLower i).sat a := by
    change 0 ≤ (boolLower i).eval a
    rw [eval_lower]
    cases a i <;> decide
  have hup (a : Fin V → Bool) : (boolUpper i).sat a := by
    change (-1 : ℤ) ≤ (boolUpper i).eval a
    rw [eval_upper]
    cases a i <;> decide
  have hpos (j : Fin V) : 0 ≤ (boolLower i).coeffs j := by
    simp only [boolLower]
    split <;> decide
  have hneg (j : Fin V) : (boolUpper i).coeffs j ≤ 0 := by
    simp only [boolUpper]
    split <;> decide
  generalize ht : (splitEquiv nx ny nz).symm i = tag
  rcases tag with x | (y | z)
  · have hy (j : Fin ny) : i ≠ Y j := by
      intro he
      simp [he, leftVar] at ht
    have hz (j : Fin nz) : i ≠ Z j := by
      intro he
      simp [he, rightVar] at ht
    exact ⟨⟨0, seed_left S ⟨fun _ => hpos _, fun j => (zero_of_other_region (hz j)).1⟩
      (fun a _ => hlo a)⟩, ⟨_, seed_right S ⟨fun _ => hneg _,
      fun j => (zero_of_other_region (hy j)).2⟩ (fun a _ => hup a)⟩⟩
  · have hx (j : Fin nx) : i ≠ X j := by
      intro he
      simp [he, sharedVar] at ht
    have hz (j : Fin nz) : i ≠ Z j := by
      intro he
      simp [he, rightVar] at ht
    exact ⟨⟨0, seed_left S ⟨fun _ => hpos _, fun j => (zero_of_other_region (hz j)).1⟩
      (fun a _ => hlo a)⟩, ⟨0, seed_left S ⟨fun j => by rw [(zero_of_other_region (hx j)).2],
      fun j => (zero_of_other_region (hz j)).2⟩ (fun a _ => hup a)⟩⟩
  · have hx (j : Fin nx) : i ≠ X j := by
      intro he
      simp [he, sharedVar] at ht
    have hy (j : Fin ny) : i ≠ Y j := by
      intro he
      simp [he, leftVar] at ht
    exact ⟨⟨_, seed_right S ⟨fun j => by rw [(zero_of_other_region (hx j)).1],
      fun j => (zero_of_other_region (hy j)).1⟩ (fun a _ => hlo a)⟩,
      ⟨_, seed_right S ⟨fun _ => hneg _, fun j => (zero_of_other_region (hy j)).2⟩
        (fun a _ => hup a)⟩⟩

private def correction (a b : ℕ) (L M : LinIneq V) (i : Fin nx) : ℤ :=
  (a : ℤ) * max (L.coeffs (X i)) 0 + (b : ℤ) * max (M.coeffs (X i)) 0 -
    max ((L.combo a b M).coeffs (X i)) 0

private theorem correction_nonneg (a b : ℕ) (L M : LinIneq V) (i : Fin nx) :
    0 ≤ correction (nx := nx) (ny := ny) (nz := nz) a b L M i := by
  apply sub_nonneg.mpr
  apply max_le
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (Int.natCast_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Int.natCast_nonneg _))
  · exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (le_max_right _ _))
      (mul_nonneg (Int.natCast_nonneg _) (le_max_right _ _))

private theorem interp_combo (S : SplitIneqs nx ny nz) {L M : LinIneq V}
    {f g : (Fin nx → Bool) → ℤ} (hf : InterpolatesIneq S L f) (hg : InterpolatesIneq S M g)
    (c d : ℕ) :
    InterpolatesIneq S (L.combo c d M) (fun x =>
      (c : ℤ) * f x + (d : ℤ) * g x +
      ∑ i, correction (nx := nx) (ny := ny) (nz := nz) c d L M i * bit (x i)) := by
  have hleft (x : Fin nx → Bool) (a : Fin V → Bool) (hx : Extends (ny := ny) (nz := nz) x a) :
      leftScore (nx := nx) (ny := ny) (nz := nz) (L.combo c d M) a +
        (∑ i, correction (nx := nx) (ny := ny) (nz := nz) c d L M i * bit (x i)) =
      (c : ℤ) * leftScore (nx := nx) (ny := ny) (nz := nz) L a +
      (d : ℤ) * leftScore (nx := nx) (ny := ny) (nz := nz) M a := by
    have hx' := (show ∀ i, a (X i) = x i from hx)
    simp only [leftScore, correction, LinIneq.combo, add_mul, sub_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, Finset.mul_sum, hx']
    ring
  constructor
  · intro x a hx ha
    have h₁ := mul_le_mul_of_nonneg_left (hf.1 x a hx ha) (Int.natCast_nonneg c)
    have h₂ := mul_le_mul_of_nonneg_left (hg.1 x a hx ha) (Int.natCast_nonneg d)
    change (c : ℤ) * L.rhs + (d : ℤ) * M.rhs ≤ _
    linarith [hleft x a hx]
  · intro x a hx ha
    have h₁ := mul_le_mul_of_nonneg_left (hf.2 x a hx ha) (Int.natCast_nonneg c)
    have h₂ := mul_le_mul_of_nonneg_left (hg.2 x a hx ha) (Int.natCast_nonneg d)
    have hc := eval_combo c d L M a
    rw [eval_split (nx := nx) (ny := ny) (nz := nz),
      eval_split (nx := nx) (ny := ny) (nz := nz) L,
      eval_split (nx := nx) (ny := ny) (nz := nz) M] at hc
    linarith [hleft x a hx]

private theorem div_mono (d : ℕ) (hd : 0 < d) : Monotone (fun z => ceilDiv z d) :=
  fun _ _ h => (ceilDiv_le_iff hd).2 (h.trans ((ceilDiv_le_iff hd).1 le_rfl))

private theorem interp_div (S : SplitIneqs nx ny nz) {L M : LinIneq V}
    {f : (Fin nx → Bool) → ℤ} (hf : InterpolatesIneq S L f)
    (d : ℕ) (hd : 0 < d) (hc : L.coeffs = fun i => (d : ℤ) * M.coeffs i)
    (hr : M.rhs = ceilDiv L.rhs d) :
    InterpolatesIneq S M (fun x => ceilDiv (f x) d) := by
  have hd' : (0 : ℤ) ≤ d := Int.natCast_nonneg _
  have left_eq (a : Fin V → Bool) : leftScore (nx := nx) (ny := ny) (nz := nz) L a =
      (d : ℤ) * leftScore (nx := nx) (ny := ny) (nz := nz) M a := by
    have he (u : ℤ) : max ((d : ℤ) * u) 0 = d * max u 0 := by
      rw [mul_max_of_nonneg _ _ hd', mul_zero]
    simp only [leftScore, hc, he, mul_add, Finset.mul_sum, mul_assoc]
  have right_eq (a : Fin V → Bool) : rightScore (nx := nx) (ny := ny) (nz := nz) L a =
      (d : ℤ) * rightScore (nx := nx) (ny := ny) (nz := nz) M a := by
    have he (u : ℤ) : min ((d : ℤ) * u) 0 = d * min u 0 := by
      rw [mul_min_of_nonneg _ _ hd', mul_zero]
    simp only [rightScore, hc, he, mul_add, Finset.mul_sum, mul_assoc]
  constructor
  · intro x a hx ha
    have h := hf.1 x a hx ha
    rw [left_eq] at h
    rw [hr, ceilDiv_le_iff hd, mul_add]
    exact h.trans (add_le_add_right ((ceilDiv_le_iff hd).1 le_rfl) _)
  · intro x a hx ha
    rw [ceilDiv_le_iff hd, ← right_eq]
    exact hf.2 x a hx ha

private def constGate (b : ℤ) : MonotoneIntGate :=
  ⟨0, by decide, fun _ => b, fun _ _ _ => le_rfl⟩

private def divideGate (d : ℕ) (hd : 0 < d) : MonotoneIntGate :=
  ⟨1, by decide, fun u => ceilDiv (u 0) d, fun _ _ h => div_mono d hd (h 0)⟩

private def lin2Gate (c d : ℤ) (hc : 0 ≤ c) (hd : 0 ≤ d) : MonotoneIntGate where
  arity := 2
  arity_le_two := le_rfl
  run u := c * u 0 + d * u 1
  monotone_run := fun _ _ h => add_le_add
    (mul_le_mul_of_nonneg_left (h 0) hc)
    (mul_le_mul_of_nonneg_left (h 1) hd)

private theorem integer_last {r : ℕ} (P : Program realSignature nx r)
    (L : Line realSignature nx r) (x : Fin nx → Bool) :
    (P.gate L).trace integerInterpretation (fun i => bit (x i)) (.gate (Fin.last r)) =
      L.op.run (fun j => P.trace integerInterpretation (fun i => bit (x i)) (L.wires j)) := by
  simp [Program.trace, Program.eval_gate_last, Line.eval, integerInterpretation, Function.comp_def]

private theorem add_weighted_inputs {r : ℕ} (P : Program realSignature nx r)
    (baseWire : Wire nx r) (δ : Fin nx → ℤ) (hδ : ∀ i, 0 ≤ δ i) :
    ∀ k, k ≤ nx →
      ∃ (Q : Program realSignature nx (r + k)) (w : Wire nx (r + k)),
        (∀ (w0 : Wire nx r), ∃ w1 : Wire nx (r + k), ∀ x : Fin nx → Bool,
          Q.trace integerInterpretation (fun i => bit (x i)) w1 =
            P.trace integerInterpretation (fun i => bit (x i)) w0) ∧
        (∀ x : Fin nx → Bool,
          Q.trace integerInterpretation (fun i => bit (x i)) w =
            P.trace integerInterpretation (fun i => bit (x i)) baseWire +
              ∑ i ∈ Finset.univ.filter (fun i : Fin nx => i.val < k), δ i * bit (x i)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨P, baseWire, fun w0 => ⟨w0, fun _ => rfl⟩, fun x => ?_⟩
    simp
  | succ k ih =>
    intro hk
    obtain ⟨Q, w, hpres, heval⟩ := ih (Nat.le_of_succ_le hk)
    let idx : Fin nx := ⟨k, hk⟩
    let G : Line realSignature nx (r + k) :=
      ⟨lin2Gate 1 (δ idx) (by decide) (hδ idx), binWires w (.input idx)⟩
    refine ⟨Q.gate G, .gate (Fin.last (r + k)), ?_, ?_⟩
    · intro w0
      obtain ⟨w1, hw1⟩ := hpres w0
      exact ⟨w1.castSucc, fun x => by simpa only [Program.trace_gate_castSucc] using hw1 x⟩
    · intro x
      rw [integer_last]
      simp only [G, lin2Gate, binWires, Fin.val_zero, Fin.val_one, ite_true, one_ne_zero,
        ite_false, one_mul, Program.trace_input]
      rw [heval x, add_assoc]
      congr 1
      have hfilt : Finset.univ.filter (fun i : Fin nx => i.val < k + 1) =
          insert idx (Finset.univ.filter (fun i : Fin nx => i.val < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]
        omega
      have hnotmem : idx ∉ Finset.univ.filter (fun i : Fin nx => i.val < k) := by
        simp [idx]
      rw [hfilt, Finset.sum_insert hnotmem, add_comm]

private theorem real_interpolate_trace (S : SplitIneqs nx ny nz) {s : List (LinIneq V)}
    (T : CPTrace (S.A ++ S.B) s) :
    ∃ (r : ℕ) (P : Program realSignature nx r), r ≤ (nx + 1) * s.length ∧
      ∀ L ∈ s, ∃ w, InterpolatesIneq S L
        (fun x => P.trace integerInterpretation (fun i => bit (x i)) w) := by
  induction T with
  | nil => exact ⟨0, .empty, by simp, by simp⟩
  | @cons s L _ rule ih =>
    obtain ⟨r, P, hsize, hw⟩ := ih
    have extend (G : Line realSignature nx r)
        (hG : InterpolatesIneq S L
          (fun x => (P.gate G).trace integerInterpretation (fun i => bit (x i)) (.gate (Fin.last r)))) :
        ∃ (r' : ℕ) (Q : Program realSignature nx r'), r' ≤ (nx + 1) * (L :: s).length ∧
          ∀ M ∈ L :: s, ∃ w, InterpolatesIneq S M
            (fun x => Q.trace integerInterpretation (fun i => bit (x i)) w) := by
      refine ⟨r + 1, P.gate G, ?_, ?_⟩
      · simp only [List.length_cons]
        have : 1 ≤ nx + 1 := Nat.succ_le_succ (Nat.zero_le nx)
        nlinarith
      · intro M hM
        rcases List.mem_cons.mp hM with rfl | hM
        · exact ⟨.gate (Fin.last r), hG⟩
        · obtain ⟨w, he⟩ := hw M hM
          exact ⟨w.castSucc, by simpa only [Program.trace_gate_castSucc] using he⟩
    have oneConst (b : ℤ) (hb : InterpolatesIneq S L (fun _ => b)) :=
      extend ⟨constGate b, Fin.elim0⟩ (by simpa only [integer_last, constGate] using hb)
    cases rule with
    | input hm =>
      rcases List.mem_append.mp hm with hA | hB
      · exact oneConst 0 (seed_left S (S.left_supported _ hA) fun _ ha => ha _ hA)
      · exact oneConst L.rhs (seed_right S (S.right_supported _ hB) fun _ ha => ha _ hB)
    | lower i =>
      obtain ⟨b, hb⟩ := (cube_seeds S i).1
      exact oneConst b hb
    | upper i =>
      obtain ⟨b, hb⟩ := (cube_seeds S i).2
      exact oneConst b hb
    | @combo L M hL hM c d =>
      obtain ⟨u, hu⟩ := hw L hL
      obtain ⟨v, hv⟩ := hw M hM
      let δ := correction (nx := nx) (ny := ny) (nz := nz) c d L M
      let G0 : Line realSignature nx r :=
        ⟨lin2Gate (c : ℤ) (d : ℤ) (Int.natCast_nonneg c) (Int.natCast_nonneg d), binWires u v⟩
      let P1 : Program realSignature nx (r + 1) := P.gate G0
      obtain ⟨Q, wOut, hpres, heval⟩ :=
        add_weighted_inputs P1 (.gate (Fin.last r)) δ (correction_nonneg c d L M) nx le_rfl
      refine ⟨r + 1 + nx, Q, ?_, ?_⟩
      · simp only [List.length_cons]
        nlinarith
      · intro K hK
        rcases List.mem_cons.mp hK with rfl | hK
        · refine ⟨wOut, ?_⟩
          have hfn : (fun x : Fin nx → Bool =>
                Q.trace integerInterpretation (fun i => bit (x i)) wOut) =
              (fun x : Fin nx → Bool =>
                (c : ℤ) * P.trace integerInterpretation (fun i => bit (x i)) u +
                (d : ℤ) * P.trace integerInterpretation (fun i => bit (x i)) v +
                ∑ i, δ i * bit (x i)) := by
            funext x
            rw [heval x]
            have hsum : Finset.univ.filter (fun i : Fin nx => i.val < nx) = Finset.univ := by
              ext i; simp
            rw [hsum]
            simp only [P1, integer_last, G0, lin2Gate, binWires, Fin.val_zero, Fin.val_one,
              ite_true, one_ne_zero, ite_false]
          rw [hfn]
          exact interp_combo S hu hv c d
        · obtain ⟨w0, hw0⟩ := hw K hK
          obtain ⟨w1, hw1⟩ := hpres w0.castSucc
          refine ⟨w1, ?_⟩
          have hfn : (fun x : Fin nx → Bool =>
                Q.trace integerInterpretation (fun i => bit (x i)) w1) =
              (fun x : Fin nx → Bool =>
                P.trace integerInterpretation (fun i => bit (x i)) w0) := by
            funext x
            rw [hw1 x]
            simp only [P1, Program.trace_gate_castSucc]
          rw [hfn]
          exact hw0
    | @divide M _ hM d hd hc hr =>
      obtain ⟨u, hu⟩ := hw M hM
      apply extend ⟨divideGate d hd, fun _ => u⟩
      simpa only [integer_last, divideGate] using interp_div S hu d hd hc hr

/-- A cutting-planes refutation yields a fan-in-`≤ 2` real monotone circuit of size at most
`(nx + 1) * p.size` (Pudlák 1997). The output is at least one on the left projection and at most
zero on the right projection. -/
theorem cp_monotone_real_interpolation (S : SplitIneqs nx ny nz)
    (p : CPProof (S.A ++ S.B)) :
    ∃ C : MonotoneRealCircuit nx, C.size ≤ (nx + 1) * p.size ∧
      (∀ x, (∃ a, Extends (ny := ny) (nz := nz) x a ∧ Satisfies S.A a) → 1 ≤ C.eval x) ∧
      (∀ x, (∃ a, Extends (ny := ny) (nz := nz) x a ∧ Satisfies S.B a) → C.eval x ≤ 0) := by
  obtain ⟨r, P, hs, hw⟩ := real_interpolate_trace S p.valid
  have hm : contradiction V ∈ p.steps := by
    have he := p.ends
    cases ht : p.steps with
    | nil => simp [ht] at he
    | cons L t => exact List.mem_cons.mpr (Or.inl (by simpa [ht] using he.symm))
  obtain ⟨w, hA, hB⟩ := hw _ hm
  let C : MonotoneRealCircuit nx := ⟨P, w⟩
  have he (x : Fin nx → Bool) :
      C.eval x = ((P.trace integerInterpretation (fun i => bit (x i)) w : ℤ) : ℝ) := by
    unfold MonotoneRealCircuit.eval C
    rw [← real_trace P (fun i => bit (x i))]
    congr 1
    funext i
    cases x i <;> simp [bit]
  refine ⟨C, hs, ?_, ?_⟩
  · rintro x ⟨a, ha, h⟩
    rw [he]
    exact_mod_cast (by simpa [contradiction, leftScore] using hA x a ha h :
      (1 : ℤ) ≤ P.trace integerInterpretation (fun i => bit (x i)) w)
  · rintro x ⟨a, ha, h⟩
    rw [he]
    exact_mod_cast (by simpa [contradiction, rightScore] using hB x a ha h :
      P.trace integerInterpretation (fun i => bit (x i)) w ≤ (0 : ℤ))

private theorem clause_coeff (C : Clause n) (j : Fin n) :
    (clauseToIneq C).coeffs j = ∑ l ∈ C, (literalForm l).1 j := by
  let ev : Form n →+ ℤ :=
    ⟨⟨fun f => f.1 j, rfl⟩, fun _ _ => rfl⟩
  have h := map_sum ev literalForm C
  change (clauseForm C).1 j = _ at h
  change ((clauseForm C).1 j + 0 : ℤ) = _
  rw [add_zero]
  exact h

private theorem literal_coeff (l : Lit n) (j : Fin n) :
    (literalForm l).1 j = if j = l.1 then if l.2 then 1 else -1 else 0 := by
  rcases l with ⟨i, b⟩
  cases b <;> rfl

private theorem left_clause_supported (S : SplitCNF nx ny nz) (C : Clause V) (h : C ∈ S.A) :
    LeftSupported (nx := nx) (ny := ny) (nz := nz) (clauseToIneq C) := by
  constructor
  · intro i
    rw [clause_coeff]
    apply Finset.sum_nonneg
    intro l hl
    rw [literal_coeff]
    by_cases he : X i = l.1
    · have hb := S.left_supported C h l hl
      simp [leftLit, ← he, sharedVar] at hb
      simp [he, hb]
    · simp [he]
  · intro i
    rw [clause_coeff]
    apply Finset.sum_eq_zero
    intro l hl
    have he : Z i ≠ l.1 := by
      intro he
      have hb := S.left_supported C h l hl
      simp [leftLit, ← he, rightVar] at hb
    simp [literal_coeff, he]

private theorem right_clause_supported (S : SplitCNF nx ny nz) (C : Clause V) (h : C ∈ S.B) :
    RightSupported (nx := nx) (ny := ny) (nz := nz) (clauseToIneq C) := by
  constructor
  · intro i
    rw [clause_coeff]
    apply Finset.sum_nonpos
    intro l hl
    rw [literal_coeff]
    by_cases he : X i = l.1
    · have hb := S.right_supported C h l hl
      simp [rightLit, ← he, sharedVar] at hb
      simp [he, hb]
    · simp [he]
  · intro i
    rw [clause_coeff]
    apply Finset.sum_eq_zero
    intro l hl
    have he : Y i ≠ l.1 := by
      intro he
      have hb := S.right_supported C h l hl
      simp [rightLit, ← he, leftVar] at hb
    simp [literal_coeff, he]

noncomputable def SplitCNF.toSplitIneqs (S : SplitCNF nx ny nz) : SplitIneqs nx ny nz where
  A := cnfToIneqs S.A
  B := cnfToIneqs S.B
  left_supported := by
    intro L h
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp h
    exact left_clause_supported S C (Finset.mem_toList.mp hC)
  right_supported := by
    intro L h
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp h
    exact right_clause_supported S C (Finset.mem_toList.mp hC)

theorem satisfies_cnfToIneqs_iff {F : CNF n} {a : Fin n → Bool} :
    Satisfies (cnfToIneqs F) a ↔ evalCNF a F := by
  constructor
  · intro h C hC
    exact (clauseToIneq_sat_iff C a).1 (h _ (input_clause hC))
  · intro h L hL
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hL
    exact (clauseToIneq_sat_iff C a).2 (h C (Finset.mem_toList.mp hC))

theorem splitResolution_cpProof (S : SplitCNF nx ny nz) (p : ResProof (S.A ∪ S.B)) :
    ∃ q : CPProof (S.toSplitIneqs.A ++ S.toSplitIneqs.B),
      q.size ≤ (4 * V + 2) * p.size + 1 := by
  apply translate_resolution _ p
  intro C hC
  rcases Finset.mem_union.mp hC with hA | hB
  · exact List.mem_append_left _ (input_clause hA)
  · exact List.mem_append_right _ (input_clause hB)

theorem secp256k1_split_integer_linear_bridge (m : ℕ) [NeZero m]
    (S : SplitCNF nx ny nz) (hV : gridVars m = V)
    (hS : (hV ▸ secp256k1GridCNF m : CNF V) = S.A ∪ S.B)
    (p : ResProof (secp256k1GridCNF m)) :
    ∃ C : MonotoneRealCircuit nx, C.size ≤ (nx + 1) * ((4 * V + 2) * p.size + 1) ∧
      (∀ x, (∃ a, Extends (ny := ny) (nz := nz) x a ∧ evalCNF a S.A) → 1 ≤ C.eval x) ∧
      (∀ x, (∃ a, Extends (ny := ny) (nz := nz) x a ∧ evalCNF a S.B) → C.eval x ≤ 0) := by
  have aux (a b : ℕ) (e : a = b) (F : CNF a) (G : CNF b) (h : (e ▸ F : CNF b) = G)
      (π : ResProof F) : ∃ q : ResProof G, q.size = π.size := by
    subst b G
    exact ⟨π, rfl⟩
  obtain ⟨q, hq⟩ := aux _ _ hV _ _ hS p
  obtain ⟨r, hr⟩ := splitResolution_cpProof S q
  obtain ⟨C, hsize, hA, hB⟩ := cp_monotone_real_interpolation S.toSplitIneqs r
  refine ⟨C, hsize.trans (Nat.mul_le_mul_left (nx + 1) (hq ▸ hr)), ?_, ?_⟩
  · rintro x ⟨a, ha, h⟩
    exact hA x ⟨a, ha, satisfies_cnfToIneqs_iff.2 h⟩
  · rintro x ⟨a, ha, h⟩
    exact hB x ⟨a, ha, satisfies_cnfToIneqs_iff.2 h⟩

end RealInterpolation

end RhoFloor.CuttingPlanesFloor
