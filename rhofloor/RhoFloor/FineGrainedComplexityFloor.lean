module

public import RhoFloor.ResolutionProofFloor
public import RhoFloor.CircuitDefs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Combinatorics.Pigeonhole

/-! # Fine-grained reductions on finite inputs

* Williams's split assignment construction uses a clause for each vector
  coordinate. Padding a smaller family by repeated rows handles odd dimensions.
* The weighted graph reductions use infinity for missing edges. A bounded
  integer sentinel implements the same triangle oracle on dense matrices.
* The Erickson adversary is realized over the reals by finite sign
  domination. The general argument groups selections by their first
  floor(k/2) power sums and separates sparse moment vectors by Vandermonde
  invertibility.
* Multiplication by the secp256k1 generator preserves modular zero sums.
  Finite scalar alphabets and uniform birthday lists have separate bounds
  in the final two sections.

Sources: R. Williams (2005), V. Vassilevska Williams and R. Williams (2010),
J. Erickson (1999), and D. Wagner (2002).
-/

@[expose] public section

namespace RhoFloor.FineGrainedComplexityFloor

open ResolutionProofFloor

structure KCNF (k n : ℕ) where
  clauses : List (Clause n)
  width : ∀ C ∈ clauses, C.card ≤ k

abbrev KCNF.length {k n : ℕ} (φ : KCNF k n) := φ.clauses.length

def IsSat {k n : ℕ} (φ : KCNF k n) : Prop :=
  ∃ a, ∀ t : Fin φ.length, evalClause a φ.clauses[t]

structure RectOV (N M d : ℕ) where
  A : Fin N → Fin d → Bool
  B : Fin M → Fin d → Bool

abbrev OVInstance (N d : ℕ) := RectOV N N d

def HasOrthogonalPair {N M d : ℕ}
    (A : Fin N → Fin d → Bool) (B : Fin M → Fin d → Bool) : Prop :=
  ∃ i j, ∀ t, (!(A i t && B j t)) = true

noncomputable def assignments (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  Equiv.ofBijective (fun i => CircuitDefs.encodeNat n i.val)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j h =>
      Fin.ext (CircuitDefs.encodeNat_injective_on i.isLt j.isLt h),by simp⟩)

private def hits {n s : ℕ} (e : Fin s → Fin n) (a : Fin s → Bool)
    (C : Clause n) : Prop := ∃ i : Fin s, (e i, a i) ∈ C

private theorem split_clause {s r : ℕ} (a : Fin s → Bool) (b : Fin r → Bool)
    (C : Clause (s+r)) :
    evalClause (Fin.append a b) C ↔ hits (Fin.castAdd r) a C ∨ hits (Fin.natAdd s) b C := by
  constructor
  · rintro ⟨⟨v, p⟩, hv, hp⟩
    change Fin.append a b v = p at hp
    subst p
    induction v using Fin.addCases with
    | left i => exact Or.inl ⟨i, by simpa using hv⟩
    | right j => exact Or.inr ⟨j, by simpa using hv⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨_, hi, Fin.append_left ..⟩
    · exact ⟨_, hj, Fin.append_right ..⟩

def cnfToOV {k : ℕ} {n₁ n₂ : ℕ} (φ : KCNF k (n₁+n₂)) :
    RectOV (2^n₁) (2^n₂) φ.length where
  A i t := !decide (∃ l ∈ φ.clauses[t], l.1.val < n₁ ∧ i.val.testBit l.1.val = l.2)
  B j t := !decide (∃ l ∈ φ.clauses[t], n₁ ≤ l.1.val ∧ j.val.testBit (l.1.val-n₁) = l.2)

private theorem left_hits {a b : ℕ} (i : Fin (2^a)) (C : Clause (a+b)) :
    (∃ l ∈ C, l.1.val < a ∧ i.val.testBit l.1.val = l.2) ↔
      hits (Fin.castAdd b) (assignments a i) C := by
  constructor
  · rintro ⟨⟨u,t⟩,hu,hl,hv⟩
    refine ⟨⟨u.val,hl⟩,?_⟩
    rw [show (assignments a i ⟨u.val,hl⟩) = t from hv,
      show (⟨u.val,hl⟩ : Fin a).castAdd b = u from Fin.ext rfl]
    exact hu
  · rintro ⟨u,h⟩
    exact ⟨_,h,u.isLt,rfl⟩

private theorem right_hits {a b : ℕ} (j : Fin (2^b)) (C : Clause (a+b)) :
    (∃ l ∈ C, a ≤ l.1.val ∧ j.val.testBit (l.1.val-a) = l.2) ↔
      hits (Fin.natAdd a) (assignments b j) C := by
  constructor
  · rintro ⟨⟨u,t⟩,hu,hl,hv⟩
    change a ≤ u.val at hl
    let v : Fin b := ⟨u.val-a,by have := u.isLt; omega⟩
    have he : v.natAdd a = u := Fin.ext (by dsimp [v]; omega)
    exact ⟨v,by rw [he,show assignments b j v = t from hv]; exact hu⟩
  · rintro ⟨v,h⟩
    refine ⟨_,h,by simp,?_⟩
    change j.val.testBit ((a+v.val)-a) = j.val.testBit v.val
    simp

theorem williams_cnf_sat_iff_ov {k n₁ n₂ : ℕ} (φ : KCNF k (n₁+n₂)) :
    IsSat φ ↔ HasOrthogonalPair (cnfToOV φ).A (cnfToOV φ).B := by
  have entry (i : Fin (2^n₁)) (j : Fin (2^n₂)) (t : Fin φ.length) :
      (!( (cnfToOV φ).A i t && (cnfToOV φ).B j t) = true) ↔
        evalClause (Fin.append (assignments _ i) (assignments _ j)) φ.clauses[t] := by
    rw [split_clause,← left_hits,← right_hits]
    simp [cnfToOV]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(assignments _).symm (fun i => a (i.castAdd _)),
      (assignments _).symm (fun j => a (j.natAdd _)), fun t => (entry _ _ t).2 ?_⟩
    have reassemble : Fin.append (fun i => a (i.castAdd n₂)) (fun j => a (j.natAdd n₁)) = a :=
      funext (Fin.addCases (fun _ => by simp) fun _ => by simp)
    simpa only [Equiv.apply_symm_apply, reassemble] using ha t
  · rintro ⟨i, j, h⟩
    exact ⟨_, fun t => (entry i j t).1 (h t)⟩

abbrev SATInput (k : ℕ) := (n : ℕ) × KCNF k n
abbrev OVInput := (N : ℕ) × (d : ℕ) × OVInstance N d

def padIndex {m N : ℕ} (hm : 0 < m) (i : Fin N) : Fin m :=
  if h : i.val < m then ⟨i.val, h⟩ else ⟨0, hm⟩

private theorem padIndex_onto {m N : ℕ} (hm : 0 < m) (h : m ≤ N) :
    Function.Surjective (padIndex (N := N) hm) := by
  intro i
  exact ⟨⟨i.val, i.isLt.trans_le h⟩, by simp [padIndex, i.isLt]⟩

def paddedSplit {k n a b : ℕ} (h : n = a+b) (φ : KCNF k n) :
    OVInstance (2^b) φ.length := by
  subst n
  let R := cnfToOV (n₁ := a) (n₂ := b) φ
  exact ⟨fun i => R.A (padIndex (by positivity) i), R.B⟩

theorem paddedSplit_correct {k n a b : ℕ} (h : n = a+b) (hab : a ≤ b) (φ : KCNF k n) :
    IsSat φ ↔ HasOrthogonalPair (paddedSplit h φ).A (paddedSplit h φ).B := by
  subst n
  rw [williams_cnf_sat_iff_ov]
  constructor
  · rintro ⟨i,j,hij⟩
    obtain ⟨u,hu⟩ := padIndex_onto (m := 2^a) (N := 2^b) (by positivity)
      (Nat.pow_le_pow_right (by decide) hab) i
    subst i
    exact ⟨u,j,hij⟩
  · rintro ⟨u,j,hij⟩
    exact ⟨_,j,hij⟩

def balancedOV {k n : ℕ} (φ : KCNF k n) : OVInstance (2^((n+1)/2)) φ.length :=
  paddedSplit (a := n/2) (b := (n+1)/2) (by omega) φ

theorem balancedOV_correct {k n : ℕ} (φ : KCNF k n) :
    IsSat φ ↔ HasOrthogonalPair (balancedOV φ).A (balancedOV φ).B :=
  paddedSplit_correct _ (by omega) φ

/-- A program's answer and charged running time. Primitive programs and their
costs are supplied together by the computational model, independently of the
choice of an exponent in a complexity bound. -/
structure TimedSolver (I : Type) where
  answer : I → Bool
  time : I → ℕ

structure CostModel where
  OVCode : Type
  SATCode : ℕ → Type
  ov : OVCode → TimedSolver OVInput
  sat : ∀ k, SATCode k → TimedSolver (SATInput k)

def ovProblem (x : OVInput) := HasOrthogonalPair x.2.2.A x.2.2.B

def Correct {I : Type} (p : TimedSolver I) (spec : I → Prop) : Prop :=
  ∀ x, p.answer x = true ↔ spec x

/-- Word-cost convention: enumerating and materializing both families
charges at most two width-bounded clause scans per coordinate and row. -/
def splitSolver {k : ℕ} (p : TimedSolver OVInput) : TimedSolver (SATInput k) where
  answer x := p.answer ⟨_, _, balancedOV x.2⟩
  time x := 2 * (k+1) * (x.2.length+1) * 2^((x.1+1)/2) + p.time ⟨_, _, balancedOV x.2⟩

def OVBound (p : TimedSolver OVInput) (ε : ℝ) : Prop :=
  ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x : OVInput, 1 ≤ x.1 →
    (p.time x : ℝ) ≤ C * (x.1 : ℝ)^(2-ε) * ((x.2.1 : ℝ)+1)^c

def SATBound {k : ℕ} (p : TimedSolver (SATInput k)) (δ : ℝ) : Prop :=
  ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x : SATInput k,
    (p.time x : ℝ) ≤ C * (2:ℝ)^((1-δ)*x.1) * ((x.2.length : ℝ)+1)^c

private theorem half_power (n : ℕ) (ε : ℝ) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) :
    ((2^((n+1)/2) : ℕ) : ℝ)^(2-ε) ≤ 4 * (2:ℝ)^((1-ε/2)*n) := by
  have bound : 2*((n+1)/2) ≤ n+2 := by omega
  have hb : 2*(((n+1)/2 : ℕ) : ℝ) ≤ (n:ℝ)+2 := by exact_mod_cast bound
  push_cast
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ (2:ℝ)^(2+(1-ε/2)*n) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 2-ε by linarith)])
    _ = _ := by rw [Real.rpow_add (by norm_num)]; norm_num

theorem splitSolver_bound {k : ℕ} {p : TimedSolver OVInput} {ε : ℝ}
    (h₀ : 0 < ε) (h₁ : ε ≤ 1) (hp : OVBound p ε) : SATBound (splitSolver (k := k) p) (ε/2) := by
  obtain ⟨c,C,hC,hp⟩ := hp
  refine ⟨c+1, 4*(2*(k+1)+C), by positivity, ?_⟩
  rintro ⟨n,φ⟩
  let N := 2^((n+1)/2)
  let E := (2:ℝ)^((1-ε/2)*n)
  let D := (φ.length:ℝ)+1
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hD : 1 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) φ.length]
  have hD' : 0 ≤ D := by linarith
  have hE : 0 ≤ E := by positivity
  have hP : (N:ℝ)^(2-ε) ≤ 4*E := half_power n ε h₀.le h₁
  have hL : (N:ℝ) ≤ 4*E :=
    (show (N:ℝ) ≤ (N:ℝ)^(2-ε) by
      simpa using Real.rpow_le_rpow_of_exponent_le hNr (show (1:ℝ) ≤ 2-ε by linarith)).trans hP
  have hor := hp ⟨_,_,balancedOV φ⟩ hN
  change (p.time ⟨_,_,balancedOV φ⟩ : ℝ) ≤ C * (N:ℝ)^(2-ε) * D^c at hor
  change ((2*(k+1)*(φ.length+1)*N + p.time ⟨_,_,balancedOV φ⟩ : ℕ) : ℝ) ≤
    4*(2*((k:ℝ)+1)+C)*E*D^(c+1)
  push_cast
  change 2*((k:ℝ)+1)*D*(N:ℝ) + _ ≤ _
  calc
    _ ≤ 2*((k:ℝ)+1)*D*(4*E) + C*(4*E)*D^c := by gcongr; exact hor.trans (by gcongr)
    _ ≤ 2*((k:ℝ)+1)*D*(4*E)*D^c + C*(4*E)*D^c*D := by
      apply add_le_add
      · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hD)
      · exact le_mul_of_one_le_right (by positivity) hD
    _ = _ := by rw [pow_succ]; ring

inductive OVProgram (M : CostModel) where
  | base (p : M.OVCode)
  | exhaustive

def OVProgram.run {M : CostModel} : OVProgram M → TimedSolver OVInput
  | .base p => M.ov p
  | .exhaustive => ⟨fun x => decide (∃ i j, ∀ t, (!(x.2.2.A i t && x.2.2.B j t)) = true),
      fun x => (x.1+1)^2*(x.2.1+1)⟩

theorem exhaustiveOV_correct (M : CostModel) : Correct (OVProgram.exhaustive (M := M)).run ovProblem :=
  fun _ => decide_eq_true_iff

/-- Admissible SAT codes include every native program of the model, exhaustive
search, and the explicit compilation of any available OV program. -/
inductive SATProgram (M : CostModel) (k : ℕ) where
  | base (p : M.SATCode k)
  | exhaustive
  | split (p : OVProgram M)

def SATProgram.run {M : CostModel} {k : ℕ} :
    SATProgram M k → TimedSolver (SATInput k)
  | .base p => M.sat k p
  | .exhaustive => ⟨fun x => decide (∃ i : Fin (2^x.1), ∀ t : Fin x.2.length,
      ∃ l ∈ x.2.clauses[t], i.val.testBit l.1.val = l.2),
      fun x => 2^x.1*(k+1)*(x.2.length+1)⟩
  | .split p => splitSolver p.run

theorem exhaustiveSAT_correct (M : CostModel) (k : ℕ) :
    Correct (SATProgram.exhaustive (M := M) (k := k)).run (fun x => IsSat x.2) := by
  intro x
  change decide _ = true ↔ _
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨assignments _ i,h⟩
  · rintro ⟨a,h⟩
    obtain ⟨i,rfl⟩ := (assignments _).surjective a
    exact ⟨i,h⟩

def SETH (M : CostModel) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k, ¬∃ p : SATProgram M k,
    Correct p.run (fun x => IsSat x.2) ∧ SATBound p.run δ

def OVConjecture (M : CostModel) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬∃ p : OVProgram M, Correct p.run ovProblem ∧ OVBound p.run ε

theorem seth_implies_ov_conjecture (M : CostModel) (hs : SETH M) : OVConjecture M := by
  rintro ε hε ⟨p, hcorrect, c,C,hC,hbound⟩
  let η := min ε 1
  have hη : 0 < η := lt_min hε zero_lt_one
  obtain ⟨k,hk⟩ := hs (η/2) (by positivity)
  apply hk
  refine ⟨.split p, fun x => (hcorrect ⟨_,_,balancedOV x.2⟩).trans (balancedOV_correct x.2).symm,
    splitSolver_bound hη (min_le_right ..) ⟨c,C,hC,?_⟩⟩
  intro x hx
  apply (hbound x hx).trans
  gcongr
  · exact_mod_cast hx
  · exact min_le_left ε 1

abbrev Mat (n : ℕ) := Fin n → Fin n → ℤ

def minPlusMul {V α : Type} [Fintype V] [LinearOrder α] [Add α]
    (A B : V → V → α) (i j : V) : α :=
  Finset.univ.inf' ⟨i, Finset.mem_univ _⟩ (fun k => A i k + B k j)

theorem minPlusMul_le_iff {V α : Type} [Fintype V] [LinearOrder α] [Add α]
    (A B : V → V → α) (i j : V) (z : α) :
    minPlusMul A B i j ≤ z ↔ ∃ k, A i k + B k j ≤ z := by
  exact (Finset.inf'_le_iff (s := Finset.univ) (f := fun k => A i k + B k j)
    (a := z) ⟨i, Finset.mem_univ _⟩).trans (by simp)

def HasNegTriangle {ι α : Type} [LT α] [Add α] [Zero α] (A : ι → ι → α) : Prop :=
  ∃ i j k, A i j + A j k + A k i < 0

theorem negTriangle_reduces_to_minPlusMul {n : ℕ} (A : Mat n) :
    HasNegTriangle A ↔ ∃ i j, minPlusMul A A i j + A j i < 0 := by
  constructor
  · rintro ⟨i, k, j, h⟩
    have := (minPlusMul_le_iff A A i j _).2 ⟨k, le_rfl⟩
    exact ⟨i, j, by omega⟩
  · rintro ⟨i, j, h⟩
    obtain ⟨k, hk⟩ := (minPlusMul_le_iff A A i j _).1 le_rfl
    exact ⟨i, k, j, by omega⟩

abbrev Graph (V : Type) := V → V → WithTop ℤ

variable {V : Type}

def endpoint (i : V) : List V → V
  | [] => i
  | k :: p => endpoint k p

def walkCost (W : Graph V) (i : V) : List V → WithTop ℤ
  | [] => 0
  | k :: p => W i k + walkCost W k p

private theorem endpoint_append (i : V) (p q : List V) :
    endpoint i (p ++ q) = endpoint (endpoint i p) q := by
  induction p generalizing i with
  | nil => rfl
  | cons k p ih => exact ih k

private theorem cost_append (W : Graph V) (i : V) (p q : List V) :
    walkCost W i (p ++ q) = walkCost W i p + walkCost W (endpoint i p) q := by
  induction p generalizing i with
  | nil => simp [walkCost, endpoint]
  | cons k p ih => simp only [List.cons_append, walkCost, endpoint, ih, add_assoc]

def NoNegativeCycle (W : Graph V) : Prop :=
  ∀ i p, endpoint i p = i → 0 ≤ walkCost W i p

variable [Fintype V] [DecidableEq V]

/-- Bellman recurrence, with the option of taking no further edges. -/
def boundedDist (W : Graph V) : ℕ → Graph V
  | 0 => fun i j => if i = j then 0 else ⊤
  | h+1 => fun i j => min (if i = j then 0 else ⊤) (minPlusMul W (boundedDist W h) i j)

def apspMatrix (W : Graph V) := boundedDist W (Fintype.card V)

private theorem bounded_le_walk (W : Graph V) (p : List V) (h : ℕ) (i : V)
    (hp : p.length ≤ h) : boundedDist W h i (endpoint i p) ≤ walkCost W i p := by
  induction h generalizing i p with
  | zero =>
    have : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst p
    simp [boundedDist, endpoint, walkCost]
  | succ h ih =>
    cases p with
    | nil => simp [boundedDist, endpoint, walkCost]
    | cons k p =>
      apply le_trans (min_le_right ..)
      exact (minPlusMul_le_iff ..).2 ⟨k, add_le_add le_rfl (ih p k (by simpa using hp))⟩

private theorem bounded_attains (W : Graph V) (h : ℕ) (i j : V)
    (hf : boundedDist W h i j ≠ ⊤) :
    ∃ p, p.length ≤ h ∧ endpoint i p = j ∧ walkCost W i p = boundedDist W h i j := by
  induction h generalizing i with
  | zero =>
    by_cases hij : i = j
    · exact ⟨[], by simp, hij, by simp [walkCost, boundedDist, hij]⟩
    · simp [boundedDist, hij] at hf
  | succ h ih =>
    let e : WithTop ℤ := if i = j then 0 else ⊤
    let m := minPlusMul W (boundedDist W h) i j
    change min e m ≠ ⊤ at hf
    change ∃ p, _ ∧ _ ∧ _ = min e m
    by_cases hem : e ≤ m
    · rw [min_eq_left hem] at hf ⊢
      have hij : i = j := by by_contra hn; simp [e, hn] at hf
      exact ⟨[], by simp, hij, by simp [walkCost, e, hij]⟩
    · rw [min_eq_right (le_of_not_ge hem)] at hf ⊢
      obtain ⟨k, hk⟩ := (minPlusMul_le_iff W (boundedDist W h) i j m).1 le_rfl
      have heq := le_antisymm hk ((minPlusMul_le_iff ..).2 ⟨k, le_rfl⟩)
      have hfin : boundedDist W h k j ≠ ⊤ := by
        intro ht
        exact hf (by rw [← heq, ht, WithTop.add_top])
      obtain ⟨p, hp, hj, hc⟩ := ih k hfin
      exact ⟨k::p, by simpa using hp, hj, by simpa only [walkCost, hc] using heq⟩

private theorem bounded_add (W : Graph V) (a b : ℕ) (i j : V) :
    boundedDist W (a+b) i j = minPlusMul (boundedDist W a) (boundedDist W b) i j := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := (minPlusMul_le_iff (boundedDist W a) (boundedDist W b) i j _).1 le_rfl
    by_cases ha : boundedDist W a i k = ⊤
    · exact (le_top.trans (by simpa [ha] using hk))
    by_cases hb : boundedDist W b k j = ⊤
    · exact (le_top.trans (by simpa [hb] using hk))
    obtain ⟨p, hp, rfl, hpc⟩ := bounded_attains W a i k ha
    obtain ⟨q, hq, rfl, hqc⟩ := bounded_attains W b (endpoint i p) j hb
    have hw := bounded_le_walk W (p++q) (a+b) i (by simpa using Nat.add_le_add hp hq)
    rw [endpoint_append, cost_append, hpc, hqc] at hw
    exact hw.trans hk
  · by_cases ht : boundedDist W (a+b) i j = ⊤
    · simp [ht]
    obtain ⟨p, hp, rfl, hc⟩ := bounded_attains W (a+b) i j ht
    have h₁ := bounded_le_walk W (p.take a) a i (by simp)
    have h₂ := bounded_le_walk W (p.drop a) b (endpoint i (p.take a)) (by simp; omega)
    have hs := add_le_add h₁ h₂
    rw [← cost_append, List.take_append_drop, hc] at hs
    apply (minPlusMul_le_iff ..).2
    exact ⟨_, by simpa only [← endpoint_append, List.take_append_drop] using hs⟩

omit [Fintype V] [DecidableEq V] in
/-- Delete closed subwalks until every destination occurs at most once. -/
private theorem shorten (W : Graph V) (hn : NoNegativeCycle W) (i : V) (p : List V) :
    ∃ q : List V, (i :: q).Nodup ∧ endpoint i q = endpoint i p ∧
      walkCost W i q ≤ walkCost W i p := by
  induction p generalizing i with
  | nil => exact ⟨[], by simp, rfl, le_rfl⟩
  | cons k p ih =>
    obtain ⟨q, hq, he, hc⟩ := ih k
    by_cases hi : i ∈ k::q
    · obtain ⟨u, v, huv⟩ := List.append_of_mem hi
      have hpath : k::q = (u ++ [i]) ++ v := by simpa using huv
      have hlast : endpoint i (u ++ [i]) = i := by simp [endpoint_append, endpoint]
      have hnon := hn i _ hlast
      refine ⟨v, ?_, ?_, ?_⟩
      · rw [huv] at hq
        exact (List.nodup_append.mp hq).2.1
      · have hh : endpoint i (k::q) = endpoint i (k::p) := he
        simpa only [hpath, endpoint_append, hlast] using hh
      · have hh : walkCost W i (k::q) ≤ walkCost W i (k::p) := add_le_add le_rfl hc
        rw [hpath, cost_append, hlast] at hh
        exact (le_add_of_nonneg_left hnon).trans hh
    · exact ⟨k::q, List.nodup_cons.mpr ⟨hi, hq⟩, he, add_le_add le_rfl hc⟩

def squares (W : Graph V) : ℕ → Graph V
  | 0 => fun i j => min (if i = j then 0 else ⊤) (W i j)
  | h+1 => minPlusMul (squares W h) (squares W h)

private theorem squares_eq (W : Graph V) (h : ℕ) :
    squares W h = boundedDist W (2^h) := by
  induction h with
  | zero =>
    funext i j
    change min _ (W i j) = min _ (minPlusMul W (boundedDist W 0) i j)
    congr 1
    apply le_antisymm
    · obtain ⟨k,hk⟩ := (minPlusMul_le_iff W (boundedDist W 0) i j _).1 le_rfl
      by_cases hj : k = j
      · simpa [boundedDist,hj] using hk
      · exact le_top.trans (by simpa [boundedDist,hj] using hk)
    · exact (minPlusMul_le_iff ..).2 ⟨j,by simp [boundedDist]⟩
  | succ h ih => funext i j; rw [pow_succ, Nat.mul_two, bounded_add, squares, ih]

theorem apsp_reduces_to_minPlusMul (W : Graph V) (hn : NoNegativeCycle W) :
    apspMatrix W = squares W (Nat.clog 2 (Fintype.card V)) := by
  rw [squares_eq]
  funext i j
  have hbound := Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card V)
  apply le_antisymm
  · by_cases ht : boundedDist W (2 ^ Nat.clog 2 (Fintype.card V)) i j = ⊤
    · simp [ht]
    obtain ⟨p, _, rfl, hc⟩ := bounded_attains _ _ _ _ ht
    obtain ⟨q, hq, he, hle⟩ := shorten W hn i p
    exact (he ▸ bounded_le_walk W q _ i (by
      have := List.Nodup.length_le_card hq
      simp only [List.length_cons] at this
      omega)).trans (hle.trans hc.le)
  · by_cases ht : apspMatrix W i j = ⊤
    · simp [ht]
    obtain ⟨p, hp, rfl, hc⟩ := bounded_attains _ _ _ _ ht
    exact (bounded_le_walk W p _ i (hp.trans hbound)).trans hc.le

/-- Missing edges have infinite weight. Each finite edge advances exactly one layer. -/
def layeredGraph {n : ℕ} (A B : Mat n) (C : ℤ) : Graph (Fin 3 × Fin n) :=
  fun x y => if x.1 = 0 ∧ y.1 = 1 then ↑(A x.2 y.2 + C)
    else if x.1 = 1 ∧ y.1 = 2 then ↑(B x.2 y.2 + C) else ⊤

private theorem layer_advance {n : ℕ} (A B : Mat n) (C : ℤ)
    (i : Fin 3 × Fin n) (p : List (Fin 3 × Fin n))
    (hf : walkCost (layeredGraph A B C) i p ≠ ⊤) :
    (endpoint i p).1.val = i.1.val + p.length := by
  induction p generalizing i with
  | nil => simp [endpoint]
  | cons k p ih =>
    simp only [walkCost, WithTop.add_ne_top] at hf
    have hstep : k.1.val = i.1.val + 1 := by
      have hh := hf.1
      unfold layeredGraph at hh
      split at hh
      · rename_i h; simp [h.1, h.2]
      · split at hh
        · rename_i h; simp [h.1, h.2]
        · contradiction
    change (endpoint k p).1.val = _
    rw [ih k hf.2, hstep, List.length_cons]
    omega

theorem layeredGraph_noNegativeCycle {n : ℕ} (A B : Mat n) (C : ℤ) :
    NoNegativeCycle (layeredGraph A B C) := by
  intro i p he
  by_cases ht : walkCost (layeredGraph A B C) i p = ⊤
  · simp [ht]
  have hh := layer_advance A B C i p ht
  rw [he] at hh
  have : p = [] := List.length_eq_zero_iff.mp (by omega)
  simp [this, walkCost]

theorem minPlusMul_reduces_to_apsp {n : ℕ} (A B : Mat n) (C : ℤ) (i j : Fin n) :
    apspMatrix (layeredGraph A B C) (0,i) (2,j) = ↑(minPlusMul A B i j + 2*C) := by
  let W := layeredGraph A B C
  obtain ⟨k, hk⟩ := (minPlusMul_le_iff A B i j _).1 le_rfl
  have card : 2 ≤ Fintype.card (Fin 3 × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have := i.isLt
    omega
  have hu := bounded_le_walk W [(1,k),(2,j)] _ (0,i) card
  change apspMatrix W (0,i) (2,j) ≤ _ at hu
  have calcCost (v : Fin n) :
      walkCost W (0,i) [(1,v),(2,j)] = ↑(A i v + B v j + 2*C) := by
    simp [W, walkCost, layeredGraph, ← WithTop.coe_add, show A i v + C + (B v j + C) =
      A i v + B v j + 2*C by ring]
  rw [calcCost] at hu
  apply le_antisymm
  · exact hu.trans (WithTop.coe_le_coe.mpr (by omega))
  · have hf : apspMatrix W (0,i) (2,j) ≠ ⊤ :=
      ne_top_of_le_ne_top (WithTop.coe_ne_top) hu
    obtain ⟨p, _, he, hc⟩ := bounded_attains W _ _ _ hf
    have hpf : walkCost W (0,i) p ≠ ⊤ := hc ▸ hf
    have hlen := layer_advance A B C (0,i) p hpf
    rw [he] at hlen
    change 2 = 0 + p.length at hlen
    obtain ⟨v,w,rfl⟩ : ∃ v w, p = [v,w] := by
      cases p with
      | nil => simp at hlen
      | cons v q =>
        cases q with
        | nil => simp at hlen
        | cons w q =>
          have : q = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons, Nat.zero_add] at hlen; omega)
          exact ⟨_, _, by rw [this]⟩
    change w = (2,j) at he
    subst w
    obtain ⟨l,v⟩ := v
    have hl : l = 1 := by
      by_contra hn
      simp [W, walkCost, layeredGraph, hn] at hpf
    subst l
    change _ ≤ boundedDist W _ _ _
    rw [← hc, calcCost]
    exact WithTop.coe_le_coe.mpr (by
      have := (minPlusMul_le_iff A B i j _).2 ⟨v, le_rfl⟩
      omega)

def graphCap {ι : Type} [Fintype ι] (G : Graph ι) : ℕ :=
  Finset.univ.sup (fun p : ι × ι => ((G p.1 p.2).untopD 0).natAbs)

def integerCompletion {ι : Type} [Fintype ι] (G : Graph ι) (i j : ι) : ℤ :=
  (G i j).untopD (2*(graphCap G : ℤ)+1)

theorem integerCompletion_correct {ι : Type} [Fintype ι] (G : Graph ι) :
    HasNegTriangle (integerCompletion G) ↔ HasNegTriangle G := by
  have bound (i j : ι) : -(graphCap G : ℤ) ≤ (G i j).untopD 0 := by
    have hm := Finset.le_sup (s := Finset.univ) (f := fun p : ι × ι =>
      ((G p.1 p.2).untopD 0).natAbs) (Finset.mem_univ (i,j))
    change ((G i j).untopD 0).natAbs ≤ graphCap G at hm
    apply (abs_le.mp _).1
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hm
  unfold HasNegTriangle
  apply exists_congr
  intro i
  apply exists_congr
  intro j
  apply exists_congr
  intro k
  have ha := bound i j
  have hb := bound j k
  have hc := bound k i
  unfold integerCompletion
  generalize G i j = a at *
  generalize G j k = b at *
  generalize G k i = c at *
  induction a using WithTop.recTopCoe <;> induction b using WithTop.recTopCoe <;>
    induction c using WithTop.recTopCoe <;>
    simp only [WithTop.untopD_top,WithTop.untopD_coe,WithTop.top_add,WithTop.add_top,
      ← WithTop.coe_add,← WithTop.coe_zero,WithTop.coe_lt_coe,not_top_lt,iff_false,not_lt] at * <;> omega

/-- A threshold matrix selects the closing edges of the three-layer cycle.
Infinite weights mask pairs during the reporting search. -/
def thresholdGraph {n b : ℕ} (A B D : Mat n) (rows mids cols : Fin b → Fin n)
    (mask : Finset (Fin n × Fin n)) : Graph (Fin 3 × Fin b) := fun x y =>
  if x.1 = 0 ∧ y.1 = 1 then ↑(A (rows x.2) (mids y.2))
  else if x.1 = 1 ∧ y.1 = 2 then ↑(B (mids x.2) (cols y.2))
  else if x.1 = 2 ∧ y.1 = 0 ∧ (rows y.2,cols x.2) ∈ mask
    then ↑(-D (rows y.2) (cols x.2)) else ⊤

theorem thresholdGraph_correct {n b : ℕ} (A B D : Mat n) (rows mids cols : Fin b → Fin n)
    (mask : Finset (Fin n × Fin n)) :
    HasNegTriangle (thresholdGraph A B D rows mids cols mask) ↔
      ∃ i k j, (rows i, cols j) ∈ mask ∧ A (rows i) (mids k) + B (mids k) (cols j) <
        D (rows i) (cols j) := by
  constructor
  · rintro ⟨⟨x,i⟩,⟨y,k⟩,⟨z,j⟩,h⟩
    have hc (v : ℤ) : -(v : WithTop ℤ) = ↑(-v) := rfl
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp [thresholdGraph, ← WithTop.coe_add] at h
    all_goals
      split at h
      · rename_i he
        simp only [hc, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe] at h
        first | exact ⟨i,k,j,he,by omega⟩ | exact ⟨j,i,k,he,by omega⟩ | exact ⟨k,j,i,he,by omega⟩
      · simp at h
  · rintro ⟨i,k,j,hm,h⟩
    exact ⟨(0,i),(1,k),(2,j),by
      simp only [thresholdGraph, Fin.reduceEq, and_self, hm, ↓reduceIte,
        ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]; omega⟩

/-- A balanced mask tree represents the subsets tested during witness recovery. -/
inductive MaskTree (P : Type) where
  | leaf (p : P)
  | fork (left right : MaskTree P)

def MaskTree.members {P : Type} [DecidableEq P] : MaskTree P → Finset P
  | .leaf p => {p}
  | .fork a b => a.members ∪ b.members

def MaskTree.height {P : Type} : MaskTree P → ℕ
  | .leaf _ => 0
  | .fork a b => max a.height b.height + 1

/-- The second output counts boolean oracle calls. The right subtree sees
only pairs that the left subtree has not already reported. -/
def MaskTree.report {P : Type} [DecidableEq P] (ask : Finset P → Bool) :
    MaskTree P → Finset P → Finset P × ℕ
  | .leaf p, live =>
    if ask (live ∩ {p}) then ({p},1) else (∅,1)
  | .fork a b, live =>
    if ask (live ∩ (a.members ∪ b.members)) then
      let l := a.report ask live
      let r := b.report ask (live \ l.1)
      (l.1 ∪ r.1,1+l.2+r.2)
    else (∅,1)

private theorem report_spec {P : Type} [DecidableEq P] (good : P → Prop)
    (ask : Finset P → Bool) (ok : ∀ m, ask m = true ↔ ∃ p ∈ m, good p)
    (T : MaskTree P) (live : Finset P) :
    (∀ p, p ∈ (T.report ask live).1 ↔ p ∈ live ∧ p ∈ T.members ∧ good p) ∧
    (T.report ask live).2 ≤ 1 + 2*T.height*(T.report ask live).1.card := by
  classical
  induction T generalizing live with
  | leaf p =>
    simp only [MaskTree.report, MaskTree.members, MaskTree.height]
    split <;> rename_i h
    · obtain ⟨q,hq,hg⟩ := (ok _).1 h
      simp only [Finset.mem_inter,Finset.mem_singleton] at hq
      obtain ⟨hl,rfl⟩ := hq
      simp [hl,hg,and_left_comm]
    · constructor
      · intro x
        simp only [Finset.notMem_empty, false_iff, Finset.mem_singleton]
        rintro ⟨hx,rfl,hg⟩
        exact h ((ok _).2 ⟨_,Finset.mem_inter.mpr ⟨hx,by simp⟩,hg⟩)
      · simp
  | fork a b ia ib =>
    simp only [MaskTree.report, MaskTree.members, MaskTree.height]
    split <;> rename_i h
    · obtain ⟨hla,hca⟩ := ia live
      obtain ⟨hlb,hcb⟩ := ib (live \ (a.report ask live).1)
      have eqm (p : P) : p ∈ (a.report ask live).1 ∪ (b.report ask (live \ (a.report ask live).1)).1
          ↔ p ∈ live ∧ p ∈ a.members ∪ b.members ∧ good p := by
        simp only [Finset.mem_union, hlb, Finset.mem_sdiff, hla]
        tauto
      refine ⟨eqm,?_⟩
      obtain ⟨p,hm,hg⟩ := (ok _).1 h
      obtain ⟨hp,ht⟩ := Finset.mem_inter.mp hm
      have hcard := Finset.card_pos.mpr ⟨p,(eqm p).2 ⟨hp,ht,hg⟩⟩
      have hdis : Disjoint (a.report ask live).1 (b.report ask (live \ (a.report ask live).1)).1 := by
        apply Finset.disjoint_left.mpr
        intro p ha hb
        exact (Finset.mem_sdiff.mp ((hlb p).1 hb).1).2 ha
      rw [Finset.card_union_of_disjoint hdis] at hcard ⊢
      have hla' := Nat.mul_le_mul_right (a.report ask live).1.card
        (Nat.mul_le_mul_left 2 (le_max_left a.height b.height))
      have hlb' := Nat.mul_le_mul_right (b.report ask (live \ (a.report ask live).1)).1.card
        (Nat.mul_le_mul_left 2 (le_max_right a.height b.height))
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega
    · refine ⟨fun p => ?_,by simp⟩
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨hp,ht,hg⟩
      exact h ((ok _).2 ⟨_,Finset.mem_inter.mpr ⟨hp,ht⟩,hg⟩)

def maskRange {P : Type} (f : ℕ → P) (lo : ℕ) : ℕ → MaskTree P
  | 0 => .leaf (f lo)
  | h+1 => .fork (maskRange f lo h) (maskRange f (lo+2^h) h)

private theorem maskRange_height {P : Type} (f : ℕ → P) (lo h : ℕ) :
    (maskRange f lo h).height = h := by
  induction h generalizing lo with
  | zero => rfl
  | succ h ih => simp [maskRange, MaskTree.height, ih]

private theorem maskRange_mem {P : Type} [DecidableEq P] (f : ℕ → P) (lo h t : ℕ)
    (hl : lo ≤ t) (hu : t < lo+2^h) : f t ∈ (maskRange f lo h).members := by
  induction h generalizing lo with
  | zero =>
    have : t = lo := by simp at hu; omega
    simp [maskRange,MaskTree.members,this]
  | succ h ih =>
    simp only [maskRange,MaskTree.members,Finset.mem_union]
    rw [pow_succ] at hu
    by_cases hh : t < lo+2^h
    · exact Or.inl (ih _ hl hh)
    · exact Or.inr (ih _ (by omega) (by omega))

def reportBlocks {P I : Type} [DecidableEq P] (tree : I → MaskTree P)
    (ask : I → Finset P → Bool) : List I → Finset P → Finset P × ℕ
  | [], _ => (∅,0)
  | i::is, live =>
    let a := (tree i).report (ask i) live
    let b := reportBlocks tree ask is (live \ a.1)
    (a.1 ∪ b.1, a.2+b.2)

private theorem reportBlocks_spec {P I : Type} [DecidableEq P] (tree : I → MaskTree P)
    (ask : I → Finset P → Bool) (good : I → P → Prop)
    (ok : ∀ i m, ask i m = true ↔ ∃ p ∈ m, good i p)
    (covered : ∀ i p, good i p → p ∈ (tree i).members)
    (h : ℕ) (height : ∀ i, (tree i).height ≤ h) (is : List I) (live : Finset P) :
    (∀ p, p ∈ (reportBlocks tree ask is live).1 ↔ p ∈ live ∧ ∃ i ∈ is, good i p) ∧
    (reportBlocks tree ask is live).2 ≤ is.length + 2*h*(reportBlocks tree ask is live).1.card := by
  induction is generalizing live with
  | nil => simp [reportBlocks]
  | cons i is ih =>
    let a := (tree i).report (ask i) live
    let b := reportBlocks tree ask is (live \ a.1)
    change (∀ p, p ∈ a.1 ∪ b.1 ↔ _) ∧ a.2+b.2 ≤ _ + 2*h*(a.1 ∪ b.1).card
    obtain ⟨ha,hca⟩ := report_spec (good i) (ask i) (ok i) (tree i) live
    change ∀ p, p ∈ a.1 ↔ _ at ha
    obtain ⟨hb,hcb⟩ := ih (live \ a.1)
    change ∀ p, p ∈ b.1 ↔ _ at hb
    constructor
    · intro p
      simp only [Finset.mem_union, hb, Finset.mem_sdiff, ha, List.mem_cons, exists_eq_or_imp]
      specialize covered i p
      tauto
    · have hd : Disjoint a.1 b.1 := Finset.disjoint_left.mpr fun p ha' hb' =>
        (Finset.mem_sdiff.mp ((hb p).1 hb').1).2 ha'
      rw [Finset.card_union_of_disjoint hd, Nat.mul_add, List.length_cons]
      change a.2 ≤ 1+2*(tree i).height*a.1.card at hca
      change b.2 ≤ is.length+2*h*b.1.card at hcb
      have := Nat.mul_le_mul_right a.1.card (Nat.mul_le_mul_left 2 (height i))
      omega

abbrev BlockId (g : ℕ) := Fin g × Fin g × Fin g

def pairTree {n g b : ℕ} (hb : 0 < b) (chunk : Fin g → Fin b → Fin n) (z : BlockId g) :=
  maskRange (fun t =>
    let p : Fin b × Fin b := finProdFinEquiv.symm ⟨t % (b*b),Nat.mod_lt _ (by positivity)⟩
    (chunk z.1 p.1,chunk z.2.2 p.2)) 0 (Nat.clog 2 (b*b))

private theorem pairTree_mem {n g b : ℕ} (hb : 0 < b) (chunk : Fin g → Fin b → Fin n)
    (z : BlockId g) (i j : Fin b) :
    (chunk z.1 i, chunk z.2.2 j) ∈ (pairTree hb chunk z).members := by
  let idx := finProdFinEquiv (i,j)
  have hl := Nat.le_pow_clog (by decide : 1 < 2) (b*b)
  have hh := maskRange_mem (fun t : ℕ =>
    let p : Fin b × Fin b := finProdFinEquiv.symm ⟨t % (b*b),Nat.mod_lt _ (by positivity)⟩
    (chunk z.1 p.1,chunk z.2.2 p.2)) 0 (Nat.clog 2 (b*b)) idx.val (Nat.zero_le _)
    (by simpa using idx.isLt.trans_le hl)
  have he : (⟨idx.val % (b*b),Nat.mod_lt _ (by positivity)⟩ : Fin (b*b)) = idx :=
    Fin.ext (Nat.mod_eq_of_lt idx.isLt)
  dsimp only at hh
  rw [he,show finProdFinEquiv.symm idx = (i,j) from Equiv.symm_apply_apply ..] at hh
  exact hh

noncomputable def thresholdRound {n g b : ℕ} (hb : 0 < b) (chunk : Fin g → Fin b → Fin n)
    (oracle : Graph (Fin 3 × Fin b) → Bool) (A B D : Mat n) :=
  reportBlocks (pairTree hb chunk) (fun z m => oracle (thresholdGraph A B D
    (chunk z.1) (chunk z.2.1) (chunk z.2.2) m)) Finset.univ.toList Finset.univ

theorem thresholdRound_spec {n g b : ℕ} (hb : 0 < b) (chunk : Fin g → Fin b → Fin n)
    (cover : ∀ i, ∃ u v, chunk u v = i) (oracle : Graph (Fin 3 × Fin b) → Bool)
    (ok : ∀ G, oracle G = true ↔ HasNegTriangle G) (A B D : Mat n) :
    (∀ i j, (i,j) ∈ (thresholdRound hb chunk oracle A B D).1 ↔ minPlusMul A B i j < D i j) ∧
    (thresholdRound hb chunk oracle A B D).2 ≤ g^3 + 2*Nat.clog 2 (b*b)*n^2 := by
  let good (z : BlockId g) (p : Fin n × Fin n) : Prop :=
    ∃ i k j, p = (chunk z.1 i,chunk z.2.2 j) ∧
      A p.1 (chunk z.2.1 k) + B (chunk z.2.1 k) p.2 < D p.1 p.2
  have hok z m : oracle (thresholdGraph A B D (chunk z.1) (chunk z.2.1) (chunk z.2.2) m) = true ↔
      ∃ p ∈ m, good z p := by
    rw [ok,thresholdGraph_correct]
    constructor
    · rintro ⟨i,k,j,hm,hh⟩
      exact ⟨_,hm,i,k,j,rfl,hh⟩
    · rintro ⟨_,hm,i,k,j,rfl,hh⟩
      exact ⟨i,k,j,hm,hh⟩
  obtain ⟨hm,hc⟩ := reportBlocks_spec (pairTree hb chunk) _ good hok
    (fun z _ ⟨i,_,j,eq,_⟩ => eq ▸ pairTree_mem hb chunk z i j) (Nat.clog 2 (b*b))
    (fun _ => (maskRange_height ..).le) Finset.univ.toList Finset.univ
  constructor
  · intro i j
    rw [thresholdRound,hm]
    simp only [Finset.mem_univ, true_and, Finset.mem_toList]
    constructor
    · rintro ⟨z,i',k,j',_,hh⟩
      have := (minPlusMul_le_iff A B i j _).2 ⟨chunk z.2.1 k,le_rfl⟩
      exact lt_of_le_of_lt this hh
    · intro hh
      obtain ⟨k,hk⟩ := (minPlusMul_le_iff A B i j _).1 le_rfl
      obtain ⟨x,i',hi⟩ := cover i
      obtain ⟨y,k',hy⟩ := cover k
      obtain ⟨z,j',hj⟩ := cover j
      exact ⟨(x,y,z),i',k',j',by simp [hi,hj],by simpa [hy] using hk.trans_lt hh⟩
  · apply hc.trans
    simp only [Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      BlockId]
    rw [show g^3 = g*(g*g) by ring]
    gcongr
    simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using (Finset.card_le_univ (α := Fin n × Fin n) _)

/-- Parallel binary search. At height h each entry lies in a half-open
integer interval of width 2^h. All midpoint decisions share one reporting round. -/
def productSearch {n : ℕ} (round : Mat n → Finset (Fin n × Fin n) × ℕ) :
    ℕ → Mat n → Mat n × ℕ
  | 0, lo => (lo,0)
  | h+1, lo =>
    let mid i j := lo i j + 2^h
    let r := round mid
    let next := productSearch round h (fun i j => if (i,j) ∈ r.1 then lo i j else mid i j)
    (next.1,r.2+next.2)

private theorem search_spec {n : ℕ} (round : Mat n → Finset (Fin n × Fin n) × ℕ)
    (X : Mat n) (cost : ℕ)
    (ok : ∀ D, (∀ i j, (i,j) ∈ (round D).1 ↔ X i j < D i j) ∧ (round D).2 ≤ cost)
    (h : ℕ) (lo : Mat n) (bounds : ∀ i j, lo i j ≤ X i j ∧ X i j < lo i j+2^h) :
    (productSearch round h lo).1 = X ∧ (productSearch round h lo).2 ≤ h*cost := by
  induction h generalizing lo with
  | zero =>
    refine ⟨funext fun i => funext fun j => ?_,by simp [productSearch]⟩
    obtain ⟨hl,hu⟩ := bounds i j
    simp only [pow_zero] at hu
    change lo i j = X i j
    omega
  | succ h ih =>
    let mid i j := lo i j + 2^h
    obtain ⟨hm,hc⟩ := ok mid
    obtain ⟨hx,hn⟩ := ih (fun i j => if (i,j) ∈ (round mid).1 then lo i j else mid i j) (by
      intro i j
      obtain ⟨hl,hu⟩ := bounds i j
      rw [pow_succ] at hu
      simp only [hm]
      dsimp [mid]
      split <;> omega)
    refine ⟨hx,?_⟩
    rw [Nat.succ_mul]
    exact (Nat.add_le_add hc hn).trans (by omega)

theorem minPlusMul_reduces_to_negTriangle_block {n g b : ℕ} (hb : 0 < b)
    (chunk : Fin g → Fin b → Fin n) (cover : ∀ i, ∃ u v, chunk u v = i)
    (oracle : Graph (Fin 3 × Fin b) → Bool) (ok : ∀ G, oracle G = true ↔ HasNegTriangle G)
    (A B : Mat n) (M : ℕ) (hA : ∀ i j, |A i j| ≤ (M:ℤ)) (hB : ∀ i j, |B i j| ≤ (M:ℤ)) :
    let h := Nat.clog 2 (4*M+1)
    let result := productSearch (thresholdRound hb chunk oracle A B) h (fun _ _ => -2*(M:ℤ))
    result.1 = minPlusMul A B ∧ result.2 ≤ h*(g^3 + 2*Nat.clog 2 (b*b)*n^2) := by
  apply search_spec _ _ _ (thresholdRound_spec hb chunk cover oracle ok A B)
  intro i j
  obtain ⟨k,hk⟩ := (minPlusMul_le_iff A B i j _).1 le_rfl
  have hl := (abs_le.mp (hA i k)).1
  have hl' := (abs_le.mp (hB k j)).1
  have hu := (minPlusMul_le_iff A B i j _).2 ⟨i,le_rfl⟩
  have hu₁ := (abs_le.mp (hA i i)).2
  have hu₂ := (abs_le.mp (hB i j)).2
  have hs : 4*(M:ℤ)+1 ≤ (2:ℤ)^(Nat.clog 2 (4*M+1)) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (4*M+1)
  constructor <;> omega

def contiguousChunk {n g b : ℕ} (hn : 0 < n) (u : Fin g) (v : Fin b) : Fin n :=
  padIndex hn (finProdFinEquiv (u,v))

theorem contiguousChunk_covers {n g b : ℕ} (hn : 0 < n) (h : n ≤ g*b) (i : Fin n) :
    ∃ u v, contiguousChunk (g := g) (b := b) hn u v = i := by
  obtain ⟨j,hj⟩ := padIndex_onto hn h i
  obtain ⟨⟨u,v⟩,he⟩ := finProdFinEquiv.surjective j
  exact ⟨u,v,by simpa [contiguousChunk,he] using hj⟩

/-- A dyadic block width and its square as block count cover an arbitrary
positive input, padding its dimension by a factor of at most eight. -/
theorem cube_padding {n : ℕ} (hn : 0 < n) :
    let b := 2^(Nat.clog 8 n)
    n ≤ b^2*b ∧ b^2*b ≤ 8*n := by
  have eqn (h : ℕ) : (2^h)^2*2^h = 8^h := by
    rw [← pow_succ, ← pow_mul, mul_comm h 3, pow_mul]; rfl
  dsimp only
  rw [eqn]
  constructor
  · exact Nat.le_pow_clog (by decide) _
  · cases he : Nat.clog 8 n with
    | zero => simp; omega
    | succ h =>
      have hl : h < Nat.clog 8 n := by omega
      have := Nat.pow_lt_of_lt_clog hl
      rw [pow_succ]
      omega

/-- Multiplying the proved call count by a (3−ε)-exponent oracle cost
still gives a strict saving, including the logarithmic witness searches.
Here the padded dimension is 8^t and each call has 3·2^t vertices. -/
theorem block_subcubic_cost (ε : ℝ) (hp : 0 < ε) (_he : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ,
      (((4^t)^3 + 2*Nat.clog 2 (2^t*2^t)*(8^t)^2 : ℕ) : ℝ) *
        (3*(2:ℝ)^t)^(3-ε) ≤ C*((8:ℝ)^t)^(3-ε/6) := by
  let ρ := (2:ℝ)^(ε/2)
  have hr : 1 < ρ := Real.one_lt_rpow (by norm_num) (by positivity)
  let K := 1 + 4/(ρ-1)
  have hk : 0 < K := by dsimp [K]; positivity
  refine ⟨K*3^(3-ε),by positivity,fun t => ?_⟩
  have hb := one_add_mul_le_pow (show -2 ≤ ρ-1 by linarith) t
  rw [show 1+(ρ-1) = ρ by ring] at hb
  have hfactor : 1+4*(t:ℝ) ≤ K*ρ^t := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hb hk.le)
    dsimp [K]
    field_simp [show 0 < ρ-1 by linarith]
    nlinarith [Nat.cast_nonneg (α := ℝ) t, sq_nonneg (ρ-1),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (sq_nonneg (ρ-1))]
  rw [← pow_add, Nat.clog_pow _ _ (by decide)]
  push_cast
  have h4 : ((4:ℝ)^t)^3 = ((2:ℝ)^t)^6 := by rw [show (4:ℝ) = 2*2 by norm_num, mul_pow]; ring
  have h8 : (8:ℝ)^t = ((2:ℝ)^t)^3 := by rw [show (8:ℝ) = 2^3 by norm_num, ← pow_mul, mul_comm 3 t, pow_mul]
  rw [h4,h8,Real.mul_rpow (by norm_num) (by positivity)]
  let b := (2:ℝ)^t
  have hrb : ρ^t = b^(ε/2) := by
    dsimp [ρ,b]
    rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast_mul (by norm_num), mul_comm]
  calc
    _ = (1+4*(t:ℝ))*(3^(3-ε)*(b^6*b^(3-ε))) := by dsimp [b]; ring
    _ ≤ K*ρ^t*(3^(3-ε)*(b^6*b^(3-ε))) := by gcongr
    _ = _ := by
      rw [hrb]
      have hb₀ : 0 < b := by positivity
      change K*b^(ε/2)*(3^(3-ε)*(b^6*b^(3-ε))) = K*3^(3-ε)*(b^3)^(3-ε/6)
      rw [← Real.rpow_natCast_mul hb₀.le]
      rw [show b^6 = b^(6:ℝ) by norm_num]
      rw [← Real.rpow_add hb₀]
      rw [show K*b^(ε/2)*(3^(3-ε)*b^(6+(3-ε))) =
        K*3^(3-ε)*(b^(ε/2)*b^(6+(3-ε))) by ring, ← Real.rpow_add hb₀]
      congr 2
      ring

/-- Homogeneous `k`-sparse real linear query (`∑ i ∈ support, coeff i * x i`).
Coordinates may be indexed by a block and an offset, or by a single finite type.
Note: `ThreeSum` and `ZeroKSum` over `ℝ` are scale-invariant cones (`x` is a solution iff
`t • x` is for `t > 0`), so any affine `k`-linear tree reduces to a homogeneous one by
sending `t → +∞`, and restricting the `ZMod p` upper bound to homogeneous queries is stronger. -/
structure SparseForm (k : ℕ) (ι : Type) where
  support : Finset ι
  sparse : support.card ≤ k
  coeff : ι → ℝ

def SparseForm.eval {k : ℕ} {ι : Type} (q : SparseForm k ι) (x : ι → ℝ) : ℝ :=
  ∑ i ∈ q.support, q.coeff i * x i

inductive SparseTree (k : ℕ) (ι : Type) where
  | leaf (value : Bool)
  | node (q : SparseForm k ι) (neg zero pos : SparseTree k ι)

abbrev KLinearDT (k n : ℕ) := SparseTree k (Fin n)

def KLinearDT.depth {k : ℕ} {ι : Type} : SparseTree k ι → ℕ
  | .leaf _ => 0
  | .node _ a b c => 1 + max (depth a) (max (depth b) (depth c))

noncomputable def KLinearDT.eval {k : ℕ} {ι : Type} (x : ι → ℝ) : SparseTree k ι → Bool
  | .leaf b => b
  | .node q a b c =>
    if q.eval x < 0 then eval x a else if q.eval x = 0 then eval x b else eval x c

def ZeroKSum (k n : ℕ) (x : Fin n → ℝ) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∑ i ∈ S, x i = 0

abbrev Coord (n : ℕ) := Fin 3 × Fin n

def ThreeSum {n : ℕ} (x : Coord n → ℝ) : Prop :=
  ∃ i j l, x (0,i) + x (1,j) + x (2,l) = 0

private abbrev Query (n : ℕ) := SparseForm 3 (Coord n)

private def block {n : ℕ} (q : Query n) (b : Fin 3) :=
  q.support.filter (fun v => v.1 = b)

private def mass {n : ℕ} (q : Query n) (b : Fin 3) : ℝ := ∑ v ∈ block q b, q.coeff v

private def moment {n : ℕ} (q : Query n) (b : Fin 3) : ℝ :=
  ∑ v ∈ block q b, q.coeff v * (v.2.val : ℝ)

private theorem block_sum {n : ℕ} (q : Query n) (f : Coord n → ℝ) :
    ∑ v ∈ q.support, f v =
      (∑ v ∈ block q 0, f v) + (∑ v ∈ block q 1, f v) + ∑ v ∈ block q 2, f v := by
  simp only [block, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨b,i⟩ _
  fin_cases b <;> simp

private theorem block_cards {n : ℕ} (q : Query n) :
    (block q 0).card + (block q 1).card + (block q 2).card ≤ 3 := by
  have h := block_sum q (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast (h ▸ (show (q.support.card:ℝ) ≤ 3 by exact_mod_cast q.sparse))

private noncomputable def direction (x : ℝ) : Ordering := if x < 0 then .lt else if x = 0 then .eq else .gt

private theorem direction_mul_pos (a t : ℝ) (ht : 0 < t) : direction (a*t) = direction a := by
  have hh : a*t < 0 ↔ a < 0 := ⟨fun h => lt_of_not_ge fun ha =>
    h.not_ge (mul_nonneg ha ht.le), fun h => mul_neg_of_neg_of_pos h ht⟩
  simp [direction, hh, ht.ne']

private noncomputable def lexDir (a b c d : ℝ) : Ordering :=
  if a ≠ 0 then direction a else if b ≠ 0 then direction b else
    if c ≠ 0 then direction c else direction d

private def offset {n : ℕ} (w : Option (Fin n × Fin n)) (v : Coord n) : ℝ :=
  match w with
  | none => if v.1 = 0 then (v.2.val:ℝ)^2+1 else if v.1 = 1 then (v.2.val:ℝ)^2 else 0
  | some (i,j) => if v.1 = 0 then ((v.2.val:ℝ)-i.val)^2
      else if v.1 = 1 then ((v.2.val:ℝ)-j.val)^2 else 0

private noncomputable def response {n : ℕ} (q : Query n) (w : Option (Fin n × Fin n)) :=
  lexDir (mass q 0 - mass q 2) (mass q 1 - mass q 2)
    (moment q 0 + moment q 1 - moment q 2) (q.eval (offset w))

private theorem small_moment {n : ℕ} (q : Query n) (b : Fin 3)
    (hs : (block q b).card ≤ 1) (hm : mass q b = 0) : moment q b = 0 := by
  rcases Nat.eq_zero_or_pos (block q b).card with he|he
  · simp [moment, Finset.card_eq_zero.mp he]
  · obtain ⟨v,hv⟩ := Finset.card_eq_one.mp (show (block q b).card = 1 by omega)
    simp [moment, hv, show q.coeff v = 0 by simpa [mass,hv] using hm]

private theorem offset_eq_of_zero {n : ℕ} (q : Query n) (i j : Fin n)
    (ma : mass q 0 = 0) (mb : mass q 1 = 0) (fa : moment q 0 = 0) (fb : moment q 1 = 0) :
    q.eval (offset (some (i,j))) = q.eval (offset none) := by
  unfold SparseForm.eval
  rw [block_sum q, block_sum q (fun v => q.coeff v * offset none v)]
  have part (b : Fin 3) (x : ℝ) (h₁ : mass q b = 0) (h₂ : moment q b = 0) :
      ∑ v ∈ block q b, q.coeff v * ((v.2.val:ℝ)-x)^2 =
        ∑ v ∈ block q b, q.coeff v * (v.2.val:ℝ)^2 := by
    have f (v : Coord n) : q.coeff v * ((v.2.val:ℝ)-x)^2 =
        q.coeff v * (v.2.val:ℝ)^2 - (q.coeff v*v.2.val)*(2*x) + q.coeff v*x^2 := by ring
    simp_rw [f, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    unfold mass at h₁
    unfold moment at h₂
    simp [h₁,h₂]
  have extract (b : Fin 3) (w : Option (Fin n × Fin n)) :
      ∑ v ∈ block q b, q.coeff v * offset w v =
      ∑ v ∈ block q b, q.coeff v * offset w (b,v.2) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [← (Finset.mem_filter.mp hv).2]
  rw [extract 0 (some _), extract 1 (some _), extract 2 (some _),
    extract 0 none, extract 1 none, extract 2 none]
  simp only [offset, ↓reduceIte, Fin.reduceEq, mul_zero, Finset.sum_const_zero, add_zero]
  rw [part _ _ ma fa, part _ _ mb fb]
  unfold mass at ma
  simp [mul_add, Finset.sum_add_distrib, ma]

/-- All but at most one parabolic witness give the baseline answer to a query. -/
private theorem exceptional {n : ℕ} (q : Query n) :
    ∃ bad : Finset (Fin n × Fin n), bad.card ≤ 1 ∧
      ∀ i j, (i,j) ∉ bad → response q (some (i,j)) = response q none := by
  by_cases h : mass q 0 = mass q 2 ∧ mass q 1 = mass q 2 ∧ moment q 0 + moment q 1 = moment q 2
  · obtain ⟨ha,hb,hs⟩ := h
    have hcards := block_cards q
    by_cases hz : mass q 2 = 0
    · refine ⟨∅, by simp, fun i j _ => ?_⟩
      have za := ha.trans hz
      have zb := hb.trans hz
      have hf : moment q 0 = 0 ∧ moment q 1 = 0 := by
        by_cases ca : (block q 0).card ≤ 1
        · have a := small_moment q 0 ca za
          by_cases cb : (block q 1).card ≤ 1
          · exact ⟨a,small_moment q 1 cb zb⟩
          · have c := small_moment q 2 (by omega) hz
            exact ⟨a,by linarith⟩
        · have b := small_moment q 1 (by omega) zb
          have c := small_moment q 2 (by omega) hz
          exact ⟨by linarith,b⟩
      simp only [response, offset_eq_of_zero q i j za zb hf.1 hf.2]
    · have poscard (b : Fin 3) (hm : mass q b ≠ 0) : 0 < (block q b).card := by
        by_contra! h
        exact hm (by simp [mass, Finset.card_eq_zero.mp (by omega : (block q b).card = 0)])
      have pa := poscard 0 (ha ▸ hz)
      have pb := poscard 1 (hb ▸ hz)
      have pc := poscard 2 hz
      obtain ⟨a,ea⟩ := Finset.card_eq_one.mp (by omega : (block q 0).card = 1)
      obtain ⟨b,eb⟩ := Finset.card_eq_one.mp (by omega : (block q 1).card = 1)
      obtain ⟨c,ec⟩ := Finset.card_eq_one.mp (by omega : (block q 2).card = 1)
      have tag {z : Coord n} {g : Fin 3} (e : block q g = {z}) : z.1 = g :=
        (Finset.mem_filter.mp (show z ∈ block q g by simp [e])).2
      refine ⟨{(a.2,b.2)}, by simp, fun i j hij => ?_⟩
      have hab : q.coeff a = q.coeff c := by simpa [mass,ea,ec] using ha
      have hbb : q.coeff b = q.coeff c := by simpa [mass,eb,ec] using hb
      have hp : 0 < ((a.2.val:ℝ)-i.val)^2 + ((b.2.val:ℝ)-j.val)^2 := by
        by_contra! hn
        have hai : (a.2.val:ℝ) = i.val := by nlinarith [sq_nonneg ((b.2.val:ℝ)-j.val)]
        have hbj : (b.2.val:ℝ) = j.val := by nlinarith [sq_nonneg ((a.2.val:ℝ)-i.val)]
        exact hij (by simp [(Fin.ext (by exact_mod_cast hai) : a.2 = i),
          (Fin.ext (by exact_mod_cast hbj) : b.2 = j)])
      simp only [response, lexDir, ha, hb, hs, sub_self, ne_eq, not_true_eq_false,
        ↓reduceIte, SparseForm.eval]
      rw [block_sum q, block_sum q (fun v => q.coeff v * offset none v)]
      simp [ea,eb,ec, offset, tag ea, tag eb, tag ec, hab,hbb, ← mul_add,
        direction_mul_pos _ _ hp, direction_mul_pos _ _ (show
          0 < (a.2.val:ℝ)^2+1+(b.2.val:ℝ)^2 by positivity)]
  · refine ⟨∅, by simp, fun i j _ => ?_⟩
    unfold response lexDir
    split <;> first | rfl | split <;> first | rfl | split <;> first | rfl | simp_all [sub_eq_zero]

private def point {n : ℕ} (w : Option (Fin n × Fin n)) (u v s : ℝ) (x : Coord n) : ℝ :=
  (if x.1 = 0 then u + x.2.val*s else if x.1 = 1 then v + x.2.val*s
    else -(u+v) - x.2.val*s) + offset w x

private theorem eval_point {n : ℕ} (q : Query n) (w : Option (Fin n × Fin n)) (u v s : ℝ) :
    q.eval (point w u v s) = (mass q 0-mass q 2)*u + (mass q 1-mass q 2)*v +
      (moment q 0 + moment q 1 - moment q 2)*s + q.eval (offset w) := by
  simp only [SparseForm.eval, point, mul_add, Finset.sum_add_distrib, add_left_inj]
  rw [block_sum q]
  have evalBlock (b : Fin 3) (U S : ℝ) :
      ∑ x ∈ block q b, q.coeff x * (U + x.2.val*S) = mass q b * U + moment q b * S := by
    simp [mass, moment, mul_add, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_mul]
  have piece (b : Fin 3) :
      ∑ x ∈ block q b, q.coeff x * (if x.1 = 0 then u+x.2.val*s
        else if x.1 = 1 then v+x.2.val*s else -(u+v)-x.2.val*s) =
      ∑ x ∈ block q b, q.coeff x * (if b = 0 then u+x.2.val*s
        else if b = 1 then v+x.2.val*s else -(u+v)-x.2.val*s) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [piece 0, piece 1, piece 2]
  simp only [Fin.reduceEq, ↓reduceIte, sub_eq_add_neg, ← mul_neg]
  rw [evalBlock, evalBlock, evalBlock]
  ring

open Filter in
private theorem dominate {ι : Type} (S : Finset ι) (a b : ι → ℝ) (L : ℝ) :
    ∃ t : ℝ, L < t ∧ ∀ i ∈ S, direction (a i*t+b i) =
      if a i ≠ 0 then direction (a i) else direction (b i) := by
  apply Filter.Eventually.exists (f := atTop)
  apply (eventually_gt_atTop L).and
  apply (eventually_all_finset S).2
  intro i _
  by_cases h : a i = 0
  · simp [h]
  filter_upwards [eventually_gt_atTop (-(b i/a i))] with t ht
  rw [show (if a i ≠ 0 then direction (a i) else direction (b i)) = direction (a i) by simp [h], show a i*t+b i = a i*(t+b i/a i) by field_simp]
  exact direction_mul_pos _ _ (by linarith)

private noncomputable def queries {k : ℕ} {ι : Type} : SparseTree k ι → Finset (SparseForm k ι)
  | .leaf _ => ∅
  | .node q a b c => by classical exact insert q (queries a ∪ queries b ∪ queries c)

private theorem realize {n : ℕ} (Q : Finset (Query n)) (w : Option (Fin n × Fin n)) (L : ℝ) :
    ∃ u v s, L < s ∧ ∀ q ∈ Q, direction (q.eval (point w u v s)) = response q w := by
  let A (q : Query n) := mass q 0 - mass q 2
  let B (q : Query n) := mass q 1 - mass q 2
  let C (q : Query n) := moment q 0 + moment q 1 - moment q 2
  let D (q : Query n) := q.eval (offset w)
  obtain ⟨s,hs,h₁⟩ := dominate Q C D L
  obtain ⟨v,_,h₂⟩ := dominate Q B (fun q => C q*s+D q) 0
  obtain ⟨u,_,h₃⟩ := dominate Q A (fun q => B q*v+(C q*s+D q)) 0
  refine ⟨u,v,s,hs,fun q hq => ?_⟩
  rw [eval_point]
  change direction (A q*u+B q*v+C q*s+D q) = lexDir (A q) (B q) (C q) (D q)
  simp only [add_assoc, h₃ q hq, h₂ q hq, h₁ q hq, lexDir]

private noncomputable def runWith {k : ℕ} {ι : Type} (f : SparseForm k ι → Ordering) :
    SparseTree k ι → Bool
  | .leaf b => b
  | .node q a b c => match f q with
    | .lt => runWith f a
    | .eq => runWith f b
    | .gt => runWith f c

private theorem run_real {k : ℕ} {ι : Type} (T : SparseTree k ι) (f : SparseForm k ι → Ordering)
    (x : ι → ℝ) (h : ∀ q ∈ queries T, direction (q.eval x) = f q) :
    KLinearDT.eval x T = runWith f T := by
  classical
  induction T with
  | leaf => rfl
  | node q a b c ia ib ic =>
    have hq := h q (by simp [queries])
    have ha := ia (fun z hz => h z (by simp [queries, hz]))
    have hb := ib (fun z hz => h z (by simp [queries, hz]))
    have hc := ic (fun z hz => h z (by simp [queries, hz]))
    simp only [KLinearDT.eval, runWith, ← hq, direction]
    split <;> first | exact ha | split <;> first | exact hb | exact hc

private theorem sensitive_path {k : ℕ} {ι U : Type} (T : SparseTree k ι)
    (f : SparseForm k ι → Ordering) (g : U → SparseForm k ι → Ordering)
    (hex : ∀ q, ∃ E : Finset U, E.card ≤ 1 ∧ ∀ w ∉ E, g w q = f q) :
    ∃ E : Finset U, E.card ≤ KLinearDT.depth T ∧ ∀ w ∉ E, runWith (g w) T = runWith f T := by
  classical
  induction T with
  | leaf => exact ⟨∅,by simp [KLinearDT.depth],fun _ _ => rfl⟩
  | node q a b c ia ib ic =>
    obtain ⟨e,he,eq⟩ := hex q
    obtain ⟨ea,ha,qa⟩ := ia
    obtain ⟨eb,hb,qb⟩ := ib
    obtain ⟨ec,hc,qc⟩ := ic
    cases h : f q with
    | lt =>
      refine ⟨e ∪ ea,(Finset.card_union_le ..).trans (by simp only [KLinearDT.depth]; omega),?_⟩
      intro w hw
      simp only [Finset.mem_union,not_or] at hw
      simpa only [runWith,eq w hw.1,h] using qa w hw.2
    | eq =>
      refine ⟨e ∪ eb,(Finset.card_union_le ..).trans (by simp only [KLinearDT.depth]; omega),?_⟩
      intro w hw
      simp only [Finset.mem_union,not_or] at hw
      simpa only [runWith,eq w hw.1,h] using qb w hw.2
    | gt =>
      refine ⟨e ∪ ec,(Finset.card_union_le ..).trans (by simp only [KLinearDT.depth]; omega),?_⟩
      intro w hw
      simp only [Finset.mem_union,not_or] at hw
      simpa only [runWith,eq w hw.1,h] using qc w hw.2

private theorem bad_path {n : ℕ} (T : SparseTree 3 (Coord n)) :
    ∃ bad : Finset (Fin n × Fin n), bad.card ≤ KLinearDT.depth T ∧ ∀ i j, (i,j) ∉ bad →
      runWith (fun q => response q (some (i,j))) T = runWith (fun q => response q none) T := by
  obtain ⟨e,he,hh⟩ := sensitive_path T (fun q => response q none)
    (fun p q => response q (some p)) (fun q => by
      obtain ⟨u,hu,h⟩ := exceptional q
      exact ⟨u,hu,fun p hp => h p.1 p.2 hp⟩)
  exact ⟨e,he,fun i j => hh (i,j)⟩

private theorem no_point {n : ℕ} (u v s : ℝ) (hs : 2*(n:ℝ)^2+1 < s) :
    ¬ ThreeSum (point (n := n) none u v s) := by
  rintro ⟨i,j,l,h⟩
  simp [point,offset] at h
  have hi : (i.val:ℝ) ≤ n := by exact_mod_cast i.isLt.le
  have hj : (j.val:ℝ) ≤ n := by exact_mod_cast j.isLt.le
  have hs₀ : 0 < s := by nlinarith [sq_nonneg (n:ℝ)]
  by_cases he : i.val+j.val < l.val
  · have hh : (i.val:ℝ)+j.val+1 ≤ l.val := by exact_mod_cast he
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) hs₀.le, mul_self_le_mul_self (by positivity) hi,
      mul_self_le_mul_self (by positivity) hj]
  · have hh : (l.val:ℝ) ≤ i.val+j.val := by exact_mod_cast le_of_not_gt he
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) hs₀.le, sq_nonneg (i.val:ℝ), sq_nonneg (j.val:ℝ)]

private theorem grid_card (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val+p.2.val<n)).card =
    n*(n+1)/2 := by
  classical
  let e : {p : Fin n × Fin n // p.1.val+p.2.val<n} ≃ (l : Fin n) × Fin (l.val+1) :=
    { toFun := fun ⟨⟨i,j⟩,h⟩ => ⟨⟨i.val+j.val,h⟩,⟨i.val,by simp⟩⟩
      invFun := fun ⟨l,i⟩ => ⟨(⟨i.val,by have := i.isLt; have := l.isLt; omega⟩,
        ⟨l.val-i.val,by have := l.isLt; omega⟩),by have := i.isLt; have := l.isLt; dsimp; omega⟩
      left_inv := by rintro ⟨⟨i,j⟩,h⟩; simp
      right_inv := by rintro ⟨l,i⟩; apply Sigma.ext; · apply Fin.ext; dsimp; have := i.isLt; omega
                      · apply (Fin.heq_ext_iff (by dsimp; have := i.isLt; omega)).2; rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1)]
  suffices h : 2 * (∑ i ∈ Finset.range n, (i+1)) = n*(n+1) by omega
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring

theorem threeSum_3linear_dt_depth_ge_sq {n : ℕ} (T : SparseTree 3 (Coord n))
    (correct : ∀ x, KLinearDT.eval x T = true ↔ ThreeSum x) :
    n*(n+1)/2 ≤ KLinearDT.depth T := by
  obtain ⟨bad,hd,hagree⟩ := bad_path T
  rw [← grid_card]
  apply le_trans (Finset.card_le_card (t := bad) ?_) hd
  rintro ⟨i,j⟩ hij
  have hl : i.val+j.val<n := (Finset.mem_filter.mp hij).2
  by_contra hn
  obtain ⟨u,v,s,hs,hq⟩ := realize (queries T) none (2*(n:ℝ)^2+1)
  obtain ⟨u',v',s',_,hq'⟩ := realize (queries T) (some (i,j)) 0
  have yes : ThreeSum (point (some (i,j)) u' v' s') := by
    refine ⟨i,j,⟨_,hl⟩,?_⟩
    simp [point,offset]
    ring
  apply no_point u v s hs
  apply (correct _).1
  rw [run_real _ _ _ hq, ← hagree i j hn, ← run_real _ _ _ hq']
  exact (correct _).2 yes

section GeneralK

private abbrev Slot (k n : ℕ) := Fin k × Fin n
private abbrev Form (k n : ℕ) := SparseForm k (Slot k n)
private abbrev Selection (k n : ℕ) := Fin k → Fin n

private def slice {k n : ℕ} (q : Form k n) (b : Fin k) :=
  q.support.filter (fun v => v.1 = b)

private theorem by_slice {k n : ℕ} (q : Form k n) {R : Type} [AddCommMonoid R] (f : Slot k n → R) :
    ∑ b, ∑ v ∈ slice q b, f v = ∑ v ∈ q.support, f v := by
  classical
  simp only [slice, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

private def massK {k n : ℕ} (q : Form k n) (b : Fin k) := ∑ v ∈ slice q b, q.coeff v
private def firstK {k n : ℕ} (q : Form k n) (b : Fin k) :=
  ∑ v ∈ slice q b, q.coeff v*(v.2.val:ℝ)

private def weight (b r : ℕ) := (b+1)^r
private def syndrome {k n : ℕ} (p : Selection k n) (r : Fin (k/2)) : ℕ :=
  ∑ b, (p b).val * weight b.val r.val

private def intercept {k n : ℕ} (a b : Fin k) (x : Slot k n) : ℝ :=
  (if x.1 = a then 1 else 0) - (if x.1 = b then 1 else 0)

private def slope {k n : ℕ} (anchor : Selection k n) (r : Fin (k/2)) (x : Slot k n) : ℝ :=
  ((x.2.val:ℝ) - (anchor x.1).val) * weight x.1.val r.val

private noncomputable def sources {k n : ℕ} (anchor : Selection k n) : List (Slot k n → ℝ) :=
  (Finset.univ : Finset (Fin k × Fin k)).toList.map (fun p => intercept p.1 p.2) ++
    (List.finRange (k/2)).map (slope anchor)

private def shift {k n : ℕ} (w : Option (Selection k n)) (v : Slot k n) : ℝ :=
  match w with
  | none => (v.2.val:ℝ)^2+1
  | some p => ((v.2.val:ℝ)-(p v.1).val)^2

private noncomputable def answerOn {k : ℕ} {ι : Type} (q : SparseForm k ι)
    (x : ι → ℝ) : List (ι → ℝ) → Ordering
  | [] => direction (q.eval x)
  | v::vs => if q.eval v = 0 then answerOn q x vs else direction (q.eval v)

private theorem answer_zero {k : ℕ} {ι : Type} (q : SparseForm k ι) (x : ι → ℝ)
    (vs : List (ι → ℝ)) :
    answerOn q x vs = .eq ↔ (∀ v ∈ vs, q.eval v = 0) ∧ q.eval x = 0 := by
  have zero (t : ℝ) : direction t = .eq ↔ t = 0 := by
    simp [direction]; grind
  induction vs with
  | nil => simp [answerOn,zero]
  | cons v vs ih => by_cases h : q.eval v = 0 <;> simp [answerOn,h,ih,zero]

private theorem realizeList {k : ℕ} {ι : Type} (Q : Finset (SparseForm k ι))
    (vs : List (ι → ℝ)) (x : ι → ℝ) :
    ∃ z, ∀ q ∈ Q, direction (q.eval z) = answerOn q x vs := by
  induction vs with
  | nil => exact ⟨x,fun _ _ => rfl⟩
  | cons v vs ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨t,_,ht⟩ := dominate Q (fun q => q.eval v) (fun q => q.eval z) 0
    refine ⟨fun i => v i*t+z i,fun q hq => ?_⟩
    have eqn : q.eval (fun i => v i*t+z i) = q.eval v*t+q.eval z := by
      simp [SparseForm.eval,mul_add,← mul_assoc,Finset.sum_add_distrib,Finset.sum_mul]
    rw [eqn,ht q hq,hz q hq]
    by_cases h : q.eval v = 0 <;> simp [answerOn,h]

private theorem answer_indep {k : ℕ} {ι : Type} (q : SparseForm k ι) (vs : List (ι → ℝ))
    (x y : ι → ℝ) (h : (∀ v ∈ vs, q.eval v = 0) → direction (q.eval x) = direction (q.eval y)) :
    answerOn q x vs = answerOn q y vs := by
  induction vs with
  | nil => exact h (by simp)
  | cons v vs ih =>
    by_cases hv : q.eval v = 0
    · simpa [answerOn,hv] using ih (fun hh => h (by simpa only [List.forall_mem_cons] using And.intro hv hh))
    · simp [answerOn,hv]

private theorem intercept_eval {k n : ℕ} (q : Form k n) (a b : Fin k) :
    q.eval (intercept a b) = massK q a - massK q b := by
  simp [SparseForm.eval,intercept,mul_sub,mul_ite,massK,slice,Finset.sum_filter,
    Finset.sum_sub_distrib]

private theorem slope_eval {k n : ℕ} (q : Form k n) (p : Selection k n) (r : Fin (k/2)) :
    q.eval (slope p r) = ∑ b, (firstK q b-massK q b*(p b).val)*weight b.val r.val := by
  unfold SparseForm.eval
  rw [← by_slice q]
  apply Finset.sum_congr rfl
  intro b _
  simp only [firstK,massK,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  have hb : v.1 = b := (Finset.mem_filter.mp hv).2
  simp [slope,hb,mul_sub,sub_mul,mul_assoc]

private theorem slice_cards {k n : ℕ} (q : Form k n) : ∑ b, (slice q b).card ≤ k := by
  have h := by_slice q (fun _ => (1:ℕ))
  simpa using (h.trans_le (by simpa using q.sparse))

private theorem first_sparse {k n : ℕ} (q : Form k n) (hm : ∀ b, massK q b = 0) :
    (Finset.univ.filter (fun b => firstK q b ≠ 0)).card ≤ k/2 := by
  classical
  let S := Finset.univ.filter (fun b => firstK q b ≠ 0)
  have small (b : Fin k) (h : (slice q b).card ≤ 1) : firstK q b = 0 := by
    by_cases he : (slice q b).card = 0
    · simp [firstK,Finset.card_eq_zero.mp he]
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp (by omega : (slice q b).card = 1)
    have := hm b
    simp [massK,hv] at this
    simp [firstK,hv,this]
  have bound : ∑ b ∈ S, 2 ≤ k := calc
    _ ≤ ∑ b ∈ S, (slice q b).card := Finset.sum_le_sum fun b hb => by
      have hn := (Finset.mem_filter.mp hb).2
      by_contra! h
      exact hn (small b (by omega))
    _ ≤ ∑ b, (slice q b).card := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ ≤ k := slice_cards q
  simp only [Finset.sum_const, nsmul_eq_mul] at bound
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
  exact_mod_cast bound

private theorem vandermonde_support {k : ℕ} (f : Fin k → ℝ) (r : ℕ)
    (hs : (Finset.univ.filter (fun b => f b ≠ 0)).card ≤ r)
    (h : ∀ j : Fin r, ∑ b, f b * (weight b.val j.val:ℝ) = 0) : ∀ b, f b = 0 := by
  classical
  let S := Finset.univ.filter (fun b => f b ≠ 0)
  let e := S.equivFin.symm
  let u (i : Fin S.card) : ℝ := ((e i).val.val:ℝ)+1
  have hi : Function.Injective u := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    apply Fin.ext
    dsimp [u] at hij
    exact_mod_cast add_right_cancel hij
  have hz := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := fun i => f (e i)) hi (by
    intro j
    have hh := h ⟨j.val,j.isLt.trans_le hs⟩
    rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun b => f b ≠ 0)
      (by intro b _ hn he; exact hn (by simp [he]))] at hh
    have heq := Fintype.sum_equiv e (fun i => f (e i)*u i^j.val)
      (fun b : S => f b.val * ((b.val.val:ℝ)+1)^j.val) (fun _ => rfl)
    rw [heq]
    rw [← Finset.sum_attach S] at hh
    simpa [weight,S] using hh)
  intro b
  by_contra hn
  let v : S := ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
  exact hn (by simpa [v] using congrFun hz (e.symm v))

private theorem shifted_zero {k n : ℕ} (q : Form k n) (p : Selection k n)
    (hm : ∀ b, massK q b = 0) (hf : ∀ b, firstK q b = 0) :
    q.eval (shift (some p)) = q.eval (shift none) := by
  unfold SparseForm.eval
  rw [← by_slice q, ← by_slice q (fun v => q.coeff v*shift none v)]
  apply Finset.sum_congr rfl
  intro b _
  have hh : ∀ v ∈ slice q b, q.coeff v * shift (some p) v =
      q.coeff v*(v.2.val:ℝ)^2 - (q.coeff v*v.2.val)*(2*(p b).val) + q.coeff v*(p b).val^2 := by
    intro v hv
    have he : v.1 = b := (Finset.mem_filter.mp hv).2
    simp only [shift,he]; ring
  rw [Finset.sum_congr rfl hh]
  have h₁ := hm b
  have h₂ := hf b
  unfold massK at h₁
  unfold firstK at h₂
  simp [shift,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,h₁,h₂]

private theorem at_most_one {k n : ℕ} (q : Form k n) (p₀ : Selection k n) :
    ∃ bad : Finset (Selection k n), bad.card ≤ 1 ∧ ∀ p ∉ bad,
      answerOn q (shift (some p)) (sources p₀) = answerOn q (shift none) (sources p₀) := by
  classical
  by_cases lead : ∀ v ∈ sources p₀, q.eval v = 0
  · have same (a b : Fin k) : massK q a = massK q b := by
      apply sub_eq_zero.mp
      rw [← intercept_eval]
      apply lead
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨(a,b),by simp,rfl⟩
    by_cases hm : ∀ b, massK q b = 0
    · have hf := vandermonde_support (firstK q) (k/2) (first_sparse q hm) (by
        intro r
        have h := lead (slope p₀ r) (List.mem_append_right _ (List.mem_map.mpr ⟨r,by simp,rfl⟩))
        simpa [slope_eval,hm] using h)
      exact ⟨∅,by simp,fun p _ => answer_indep _ _ _ _
        (fun _ => congrArg direction (shifted_zero q p hm hf))⟩
    · push Not at hm
      obtain ⟨c,hc⟩ := hm
      have hpos (b : Fin k) : 1 ≤ (slice q b).card := by
        by_contra! hz
        exact hc ((same c b).trans (by simp [massK,Finset.card_eq_zero.mp (by omega :
          (slice q b).card = 0)]))
      have eqc (b : Fin k) : (slice q b).card = 1 := by
        have h₁ := slice_cards q
        have hh : (∑ a : Fin k, (1:ℕ)) = k := by simp
        by_contra he
        have := Finset.sum_lt_sum (s := Finset.univ) (fun a _ => hpos a)
          ⟨b,Finset.mem_univ _,lt_of_le_of_ne (hpos b) (Ne.symm he)⟩
        omega
      choose v hv using fun b => Finset.card_eq_one.mp (eqc b)
      have tag (b : Fin k) : (v b).1 = b :=
        (Finset.mem_filter.mp (show v b ∈ slice q b by simp [hv])).2
      let p' : Selection k n := fun b => (v b).2
      refine ⟨{p'},by simp,fun p hp => answer_indep _ _ _ _ (fun _ => ?_)⟩
      have mult (w : Option (Selection k n)) :
          q.eval (shift w) = massK q c * ∑ b, shift w (b,p' b) := by
        unfold SparseForm.eval
        rw [← by_slice q, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        have hcoeff := same b c
        simp only [massK,hv,Finset.sum_singleton] at hcoeff
        have he : v b = (b,p' b) := Prod.ext (tag b) rfl
        simp [hv, massK, hcoeff, ← he]
      have pos : 0 < ∑ b, shift (some p) (b,p' b) := by
        have hn : p ≠ p' := by simpa using hp
        obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
        have hd : ((p' a).val:ℝ) ≠ (p a).val := by
          intro h
          exact ha (Fin.ext (by exact_mod_cast h.symm))
        apply Finset.sum_pos' (fun b _ => sq_nonneg _)
        exact ⟨a,Finset.mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hd)⟩
      have pos' : 0 < ∑ b, shift none (b,p' b) :=
        Finset.sum_pos' (fun b _ => by dsimp [shift]; positivity)
          ⟨c,Finset.mem_univ _,by dsimp [shift]; positivity⟩
      rw [mult,mult,direction_mul_pos _ _ pos,direction_mul_pos _ _ pos']
  · exact ⟨∅,by simp,fun _ _ => answer_indep _ _ _ _ (fun hh => False.elim (lead hh))⟩

private def direct {k n : ℕ} (S : Finset (Slot k n)) (h : S.card ≤ k) : Form k n :=
  ⟨S,h,fun _ => 1⟩

private def chosen {k n : ℕ} (p : Selection k n) : Finset (Slot k n) :=
  Finset.univ.map ⟨fun b => (b,p b),fun _ _ h => congrArg Prod.fst h⟩

private theorem chosen_card {k n : ℕ} (p : Selection k n) : (chosen p).card = k := by
  simp [chosen]

private theorem chosen_eval {k n : ℕ} (p : Selection k n) (x : Slot k n → ℝ) :
    (direct (chosen p) (chosen_card p).le).eval x = ∑ b, x (b,p b) := by
  simp only [SparseForm.eval,direct,chosen,one_mul,Finset.sum_map]
  rfl

private theorem witness_zero {k n : ℕ} (p a : Selection k n) (hh : syndrome p = syndrome a) :
    answerOn (direct (chosen p) (chosen_card p).le) (shift (some p)) (sources a) = .eq := by
  apply (answer_zero ..).2
  constructor
  · intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp hv
      rw [chosen_eval]; simp [intercept,Finset.sum_sub_distrib]
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hv
      have he := congrFun hh r
      unfold syndrome at he
      rw [chosen_eval]; simp only [slope,sub_mul,Finset.sum_sub_distrib,sub_eq_zero]
      exact_mod_cast he
  · rw [chosen_eval]; simp [shift]

private theorem fiber_lower {k n : ℕ} (hk : 0 < k) (T : SparseTree k (Slot k n))
    (correct : ∀ x, KLinearDT.eval x T = true ↔
      ∃ S : Finset (Slot k n), S.card = k ∧ ∑ v ∈ S, x v = 0)
    (a : Selection k n) :
    (Finset.univ.filter (fun p : Selection k n => syndrome p = syndrome a)).card ≤ KLinearDT.depth T := by
  classical
  let f (q : Form k n) := answerOn q (shift none) (sources a)
  let g (p : Selection k n) (q : Form k n) := answerOn q (shift (some p)) (sources a)
  obtain ⟨E,hE,he⟩ := sensitive_path T f g (fun q => at_most_one q a)
  apply le_trans (Finset.card_le_card (t := E) ?_) hE
  intro p hp
  by_contra hn
  let allQ : Finset (Form k n) := queries T ∪
    Finset.univ.image (fun S : {S : Finset (Slot k n) // S.card ≤ k} => direct S.1 S.2)
  have mem (S : Finset (Slot k n)) (hs : S.card ≤ k) : direct S hs ∈ allQ :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨S,hs⟩,Finset.mem_univ _,rfl⟩)
  obtain ⟨x,hx⟩ := realizeList allQ (sources a) (shift none)
  obtain ⟨y,hy⟩ := realizeList allQ (sources a) (shift (some p))
  have same : KLinearDT.eval x T = KLinearDT.eval y T :=
    (run_real T f x (fun q h => hx q (Finset.mem_union_left _ h))).trans
      ((he p hn).symm.trans (run_real T (g p) y (fun q h => hy q (Finset.mem_union_left _ h))).symm)
  have hq := hy _ (mem (chosen p) (chosen_card p).le)
  rw [witness_zero p a (Finset.mem_filter.mp hp).2] at hq
  have dz (z : ℝ) : direction z = .eq ↔ z = 0 := by simp [direction]; grind
  have hy' : KLinearDT.eval y T = true := (correct y).2 ⟨chosen p,chosen_card p,
    by simpa [SparseForm.eval,direct] using (dz _).1 hq⟩
  obtain ⟨S,hk',hs⟩ := (correct x).1 (same.trans hy')
  have h := hx _ (mem S hk'.le)
  have zero : (direct S hk'.le).eval x = 0 := by simpa [SparseForm.eval,direct] using hs
  have eqn := (answer_zero ..).1 (h.symm.trans ((dz _).2 zero))
  have pos : 0 < (direct S hk'.le).eval (shift none) := by
    simp only [SparseForm.eval,direct,one_mul]
    apply Finset.sum_pos (fun v _ => by dsimp [shift]; positivity)
    exact Finset.card_pos.mp (by simpa [hk'] using hk)
  exact pos.ne' eqn.2

private theorem syndrome_small {k n : ℕ} (hk : 0 < k) (p : Selection k n) (r : Fin (k/2)) :
    syndrome p r < n*(k*(k+1)^k) := by
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have elt (b : Fin k) : (p b).val * weight b.val r.val < n*(k+1)^k := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (p b).isLt (by dsimp [weight]; positivity))
    dsimp [weight]
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_left (by omega : b.val+1 ≤ k+1) r.val).trans
      (Nat.pow_le_pow_right (by omega) (by have := r.isLt; omega))
  have h := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) (fun b _ => elt b)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h.trans_le (by change k*(n*(k+1)^k) ≤ n*(k*(k+1)^k); rw [mul_left_comm])

private theorem ksum_grid_depth {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (T : SparseTree k (Slot k n))
    (correct : ∀ x, KLinearDT.eval x T = true ↔
      ∃ S : Finset (Slot k n), S.card = k ∧ ∑ v ∈ S, x v = 0) :
    n^((k+1)/2) ≤ (k*(k+1)^k)^(k/2) * KLinearDT.depth T := by
  classical
  let C := k*(k+1)^k
  let key (p : Selection k n) : Fin (k/2) → Fin (n*C) := fun r => ⟨_,syndrome_small hk p r⟩
  let U : Finset (Selection k n) := Finset.univ
  have hkey (p a : Selection k n) : key p = key a ↔ syndrome p = syndrome a := by
    constructor
    · intro h; exact funext (fun r => congrArg Fin.val (congrFun h r))
    · intro h; exact funext (fun r => Fin.ext (congrFun h r))
  have hcard : U.card ≤ (n*C)^(k/2)*KLinearDT.depth T := by
    rw [Finset.card_eq_sum_card_fiberwise (f := key) (t := Finset.univ) (s := U)
      (fun _ _ => Finset.mem_univ _)]
    apply le_trans (Finset.sum_le_sum (g := fun _ => KLinearDT.depth T) ?_) (by simp)
    intro z _
    by_cases hz : ∃ a, key a = z
    · obtain ⟨a,rfl⟩ := hz
      simp only [hkey]
      exact fiber_lower hk T correct a
    · have hem : U.filter (fun p => key p = z) = ∅ :=
        Finset.filter_eq_empty_iff.mpr (fun p _ he => hz ⟨p,he⟩)
      simp [hem]
  have he : k/2 + (k+1)/2 = k := by omega
  apply Nat.le_of_mul_le_mul_left (c := n^(k/2)) _ (by positivity)
  rw [← pow_add,he]
  simpa [U,Selection,C,mul_pow,mul_assoc] using hcard

private def renameForm {ι κ : Type} {k : ℕ} (e : ι ≃ κ) (q : SparseForm k ι) : SparseForm k κ :=
  ⟨q.support.map e.toEmbedding,by simpa using q.sparse,fun v => q.coeff (e.symm v)⟩

private def renameTree {ι κ : Type} {k : ℕ} (e : ι ≃ κ) : SparseTree k ι → SparseTree k κ
  | .leaf b => .leaf b
  | .node q a b c => .node (renameForm e q) (renameTree e a) (renameTree e b) (renameTree e c)

private theorem rename_eval {ι κ : Type} {k : ℕ} (e : ι ≃ κ) (x : κ → ℝ) (T : SparseTree k ι) :
    KLinearDT.eval x (renameTree e T) = KLinearDT.eval (x ∘ e) T := by
  induction T with
  | leaf => rfl
  | node q a b c ha hb hc => simp [renameTree,KLinearDT.eval,renameForm,SparseForm.eval,ha,hb,hc]

/-- Erickson bound on k·n scalar inputs. For each fixed positive k the
factor multiplying depth depends only on k. -/
theorem kSum_klinear_dt_depth_lower {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (T : KLinearDT k (k*n)) (correct : ∀ x, KLinearDT.eval x T = true ↔ ZeroKSum k (k*n) x) :
    n^((k+1)/2) ≤ (k*(k+1)^k)^(k/2)*KLinearDT.depth T := by
  let e : Fin (k*n) ≃ Slot k n := finProdFinEquiv.symm
  have hd : KLinearDT.depth (renameTree e T) = KLinearDT.depth T := by
    clear correct
    induction T with
    | leaf => rfl
    | node _ _ _ _ a b c => simp [renameTree,KLinearDT.depth,a,b,c]
  rw [← hd]
  apply ksum_grid_depth hk hn
  intro x
  rw [rename_eval,correct]
  constructor
  · rintro ⟨S,hs,h⟩
    exact ⟨S.map e.toEmbedding,by simpa using hs,by simpa [Function.comp_def] using h⟩
  · rintro ⟨S,hs,h⟩
    exact ⟨S.map e.symm.toEmbedding,by simpa using hs,by simpa using h⟩

private def tailSet {n : ℕ} (S : Finset (Fin (n+1))) :=
  Finset.univ.filter (fun i : Fin n => i.succ ∈ S)

private theorem map_tail {n : ℕ} (S : Finset (Fin (n+1))) :
    (tailSet S).map (Fin.succEmb n) = S.erase 0 := by
  ext v
  induction v using Fin.cases with
  | zero => simp [tailSet]
  | succ i => simp [tailSet]

private def tailForm {k n : ℕ} (q : SparseForm k (Fin (n+1))) : SparseForm k (Fin n) :=
  ⟨tailSet q.support,by
    rw [← Finset.card_map (f := Fin.succEmb n),map_tail]
    exact (Finset.card_le_card (Finset.erase_subset ..)).trans q.sparse,fun i => q.coeff i.succ⟩

private def headCoeff {k n : ℕ} (q : SparseForm k (Fin (n+1))) :=
  if 0 ∈ q.support then q.coeff 0 else 0

private theorem eval_cons {k n : ℕ} (q : SparseForm k (Fin (n+1))) (x : Fin n → ℝ) (t : ℝ) :
    q.eval (Fin.cons t x) = headCoeff q*t + (tailForm q).eval x := by
  simp only [SparseForm.eval,tailForm,tailSet,Finset.sum_filter,headCoeff,ite_mul,zero_mul]
  have eqn : Finset.univ.filter (fun v => v ∈ q.support) = q.support := by ext; simp
  conv_lhs => rw [← eqn,Finset.sum_filter,Fin.sum_univ_succ]
  simp

private noncomputable def tailTree {k n : ℕ} : KLinearDT k (n+1) → KLinearDT k n
  | .leaf b => .leaf b
  | .node q a b c =>
    if headCoeff q < 0 then tailTree a else if headCoeff q = 0 then
      .node (tailForm q) (tailTree a) (tailTree b) (tailTree c) else tailTree c

open Filter in
private theorem tailTree_agrees {k n : ℕ} (T : KLinearDT k (n+1)) (x : Fin n → ℝ) :
    ∀ᶠ t : ℝ in atTop, KLinearDT.eval (Fin.cons t x) T = KLinearDT.eval x (tailTree T) := by
  induction T with
  | leaf => exact Eventually.of_forall (fun _ => rfl)
  | node q a b c ha hb hc =>
    let u := headCoeff q
    let v := (tailForm q).eval x
    filter_upwards [ha,hb,hc,eventually_gt_atTop (-(v/u))] with t ea eb ec ht
    simp only [tailTree,KLinearDT.eval,eval_cons]
    by_cases hz : u = 0
    · simp [show headCoeff q = 0 from hz,KLinearDT.eval,ea,eb,ec]
    have he : headCoeff q*t+(tailForm q).eval x = u*(t+v/u) := by
      change u*t+v = _; field_simp
    have hp : 0 < t+v/u := by linarith
    rcases lt_or_gt_of_ne hz with hn|hn
    · simp [he, show headCoeff q < 0 from hn,mul_neg_of_neg_of_pos hn hp,ea]
    · have hh := mul_pos hn hp
      simp [he,hh.ne',not_lt.mpr hh.le,show ¬headCoeff q < 0 from not_lt.mpr hn.le,
        show headCoeff q ≠ 0 from hz,ec]

private theorem tailTree_depth {k n : ℕ} (T : KLinearDT k (n+1)) :
    KLinearDT.depth (tailTree T) ≤ KLinearDT.depth T := by
  induction T with
  | leaf => exact le_rfl
  | node q a b c ha hb hc =>
    simp only [tailTree,KLinearDT.depth]
    split
    · omega
    · split
      · simp only [KLinearDT.depth]; omega
      · omega

open Filter in
private theorem tail_correct {k n : ℕ} (T : KLinearDT k (n+1))
    (ok : ∀ x, KLinearDT.eval x T = true ↔ ZeroKSum k (n+1) x) (x : Fin n → ℝ) :
    KLinearDT.eval x (tailTree T) = true ↔ ZeroKSum k n x := by
  classical
  have avoid : ∀ᶠ t : ℝ in atTop, ∀ S : Finset (Fin (n+1)), 0 ∈ S →
      ∑ v ∈ S, Fin.cons t x v ≠ 0 := by
    apply eventually_all.2
    intro S
    by_cases hm : 0 ∈ S
    · have eqn (t : ℝ) : ∑ v ∈ S, Fin.cons t x v = (∑ v ∈ tailSet S, x v)+t := by
        rw [← Finset.sum_erase_add _ _ hm,← map_tail]
        simp
      filter_upwards [eventually_gt_atTop (-(∑ v ∈ tailSet S, x v))] with t ht
      intro _
      rw [eqn]; linarith
    · exact Eventually.of_forall (fun _ h => (hm h).elim)
  obtain ⟨t,ht,hs⟩ := ((tailTree_agrees T x).and avoid).exists
  rw [← ht,ok]
  constructor
  · rintro ⟨S,hk,hz⟩
    have hn : 0 ∉ S := fun h => hs S h hz
    have he := map_tail S
    rw [Finset.erase_eq_of_notMem hn] at he
    refine ⟨tailSet S,by rw [← Finset.card_map (f := Fin.succEmb n),he,hk],?_⟩
    rw [← he,Finset.sum_map] at hz
    exact hz
  · rintro ⟨S,hk,hz⟩
    exact ⟨S.map (Fin.succEmb n),by simpa using hk,by simpa using hz⟩

/-- All input dimensions, including dimensions not divisible by k. -/
theorem erickson_kSum_depth_lower {k N : ℕ} (hk : 0 < k) (T : KLinearDT k N)
    (correct : ∀ x, KLinearDT.eval x T = true ↔ ZeroKSum k N x) :
    (N/k)^((k+1)/2) ≤ (k*(k+1)^k)^(k/2)*KLinearDT.depth T := by
  by_cases h : N/k = 0
  · simp [h, Nat.ne_of_gt (show 0 < (k+1)/2 by omega)]
  let n := N/k
  have extend (d : ℕ) (A : KLinearDT k (k*n+d))
      (ok : ∀ x, KLinearDT.eval x A = true ↔ ZeroKSum k (k*n+d) x) :
      n^((k+1)/2) ≤ (k*(k+1)^k)^(k/2)*KLinearDT.depth A := by
    induction d with
    | zero => exact kSum_klinear_dt_depth_lower hk (Nat.pos_of_ne_zero h) A ok
    | succ d ih =>
      exact (ih (tailTree A) (tail_correct A ok)).trans
        (Nat.mul_le_mul_left _ (tailTree_depth A))
  have he : k*n+(N%k) = N := by simpa [n,Nat.mul_comm] using Nat.div_add_mod N k
  exact (he ▸ extend (N%k)) T correct

end GeneralK

def SecpKSum (k m : ℕ) (lists : Fin k → Fin m → Secp256k1.Subgroup) : Prop :=
  ∃ idx : Fin k → Fin m, ∑ t, lists t (idx t) = 0

theorem ksum_reduces_to_secp256k1_zeroSum {k m : ℕ}
    (A : Fin k → Fin m → ZMod Secp256k1.n) :
    (∃ idx : Fin k → Fin m, ∑ t, A t (idx t) = 0) ↔
      SecpKSum k m (fun t i => A t i • Secp256k1.gen) := by
  apply exists_congr
  intro idx
  rw [← Finset.sum_smul]
  exact ⟨fun h => by simp [h], fun h => Secp256k1.smul_gen_bijective.injective
    (by simpa only [zero_smul] using h)⟩

/-! ## Finite scalar alphabets

On canonical representatives of a fixed prime field there are finitely
many coordinate ratios. This gives a nonuniform upper bound linear in the
number of inputs, even with homogeneous queries. -/

private def differenceForm {ι : Type} [DecidableEq ι] (i j : ι) (a b : ℝ) : SparseForm 3 ι where
  support := {i,j}
  sparse := (Finset.card_insert_le ..).trans (by simp)
  coeff v := (if v=i then a else 0) - (if v=j then b else 0)

private theorem difference_eval {ι : Type} [DecidableEq ι] (i j : ι) (a b : ℝ) (x : ι → ℝ) :
    (differenceForm i j a b).eval x = a*x i - b*x j := by
  simp [SparseForm.eval,differenceForm,sub_mul,ite_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq']

private noncomputable def queryTable {k : ℕ} {ι : Type} :
    List (SparseForm k ι) → (List Bool → Bool) → SparseTree k ι
  | [],f => .leaf (f [])
  | q::qs,f =>
    let miss := queryTable qs (fun l => f (false::l))
    .node q miss (queryTable qs (fun l => f (true::l))) miss

private theorem table_depth {k : ℕ} {ι : Type} (qs : List (SparseForm k ι)) (f : List Bool → Bool) :
    KLinearDT.depth (queryTable qs f) = qs.length := by
  induction qs generalizing f with
  | nil => rfl
  | cons q qs ih => simp [queryTable,KLinearDT.depth,ih,Nat.add_comm]

private theorem table_eval {k : ℕ} {ι : Type} (qs : List (SparseForm k ι)) (f : List Bool → Bool)
    (x : ι → ℝ) : KLinearDT.eval x (queryTable qs f) = f (qs.map fun q => decide (q.eval x = 0)) := by
  induction qs generalizing f with
  | nil => rfl
  | cons q qs ih =>
    rcases lt_trichotomy (q.eval x) 0 with h|h|h
    · simp [queryTable,KLinearDT.eval,ih,h,h.ne]
    · simp [queryTable,KLinearDT.eval,ih,h]
    · simp [queryTable,KLinearDT.eval,ih,h.ne',h.not_gt]

def scalarInput {ι : Type} {p : ℕ} (x : ι → ZMod p) : ι → ℝ := fun i => (x i).val

def scalarTriple {n p : ℕ} (x : Coord n → ZMod p) : Prop :=
  ∃ i j l, x (0,i)+x (1,j)+x (2,l) = 0

private theorem triple_scale {n p : ℕ} [Fact p.Prime] (x y : Coord n → ZMod p) (a : Coord n)
    (hx : x a ≠ 0) (hy : y a ≠ 0) (rel : ∀ i, x a*y i = y a*x i) :
    scalarTriple x ↔ scalarTriple y := by
  constructor
  · rintro ⟨i,j,l,h⟩
    refine ⟨i,j,l,(mul_eq_zero.mp (show x a*(y (0,i)+y (1,j)+y (2,l)) = 0 by
      simp only [mul_add,rel]; rw [← mul_add,← mul_add,h,mul_zero])).resolve_left hx⟩
  · rintro ⟨i,j,l,h⟩
    refine ⟨i,j,l,(mul_eq_zero.mp (show y a*(x (0,i)+x (1,j)+x (2,l)) = 0 by
      simp only [mul_add,← rel]; rw [← mul_add,← mul_add,h,mul_zero])).resolve_left hy⟩

private theorem anchor_table {n p : ℕ} [Fact p.Prime] (a : Coord n) :
    ∃ T : SparseTree 3 (Coord n), KLinearDT.depth T ≤ 3*n*p^2 ∧
      ∀ x : Coord n → ZMod p, x a ≠ 0 → (KLinearDT.eval (scalarInput x) T = true ↔ scalarTriple x) := by
  classical
  let keys := (Finset.univ : Finset (Coord n × ZMod p × ZMod p)).toList
  let qs := keys.map fun z => differenceForm z.1 a (z.2.1.val:ℝ) (z.2.2.val:ℝ)
  let answers (x : Coord n → ZMod p) := qs.map (fun q => decide (q.eval (scalarInput x) = 0))
  let f (l : List Bool) := decide (∃ x : Coord n → ZMod p, answers x = l ∧ x a ≠ 0 ∧ scalarTriple x)
  refine ⟨queryTable qs f,?_,?_⟩
  · rw [table_depth]
    simp [qs,keys,Coord,ZMod.card,pow_two,Nat.mul_assoc]
  intro y hy
  rw [table_eval]
  change decide _ = true ↔ _
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨x,he,hx,ht⟩
    apply (triple_scale x y a hx hy ?_).1 ht
    intro i
    have hq : differenceForm i a ((x a).val:ℝ) ((x i).val:ℝ) ∈ qs :=
      List.mem_map.mpr ⟨(i,x a,x i),by simp [keys],rfl⟩
    have hz := List.map_inj_left.mp he _ hq
    simp only [difference_eval,scalarInput,mul_comm ((x a).val:ℝ) ((x i).val:ℝ),sub_self,
      decide_true,true_eq_decide_iff,sub_eq_zero] at hz
    have hr : (x a).val*(y i).val = (y a).val*(x i).val := by
      exact_mod_cast (hz.trans (mul_comm _ _))
    simpa using congrArg (fun v : ℕ => (v : ZMod p)) hr
  · intro h; exact ⟨y,rfl,hy,h⟩

private noncomputable def findAnchor {n : ℕ} (table : Coord n → SparseTree 3 (Coord n))
    (fallback : Bool) : List (Coord n) → SparseTree 3 (Coord n)
  | [] => .leaf fallback
  | i::is => .node (differenceForm i i 1 0) (table i) (findAnchor table fallback is) (table i)

/-- Upper bound for the canonical scalar-coordinate problem over any fixed
prime field. For sufficiently many inputs it excludes a quadratic lower bound. -/
theorem primeField_3sum_dt_upper (p n : ℕ) [Fact p.Prime] :
    ∃ T : SparseTree 3 (Coord n), KLinearDT.depth T ≤ 3*n*(p^2+1) ∧
      ∀ x : Coord n → ZMod p, KLinearDT.eval (scalarInput x) T = true ↔ scalarTriple x := by
  classical
  choose table hd ht using (anchor_table (n := n) (p := p))
  let fallback := decide (scalarTriple (fun _ : Coord n => (0 : ZMod p)))
  let go := findAnchor table fallback
  have depth (is : List (Coord n)) : KLinearDT.depth (go is) ≤ is.length+3*n*p^2 := by
    induction is with
    | nil => simp [go,findAnchor,KLinearDT.depth]
    | cons i is ih =>
      change 1 + max (KLinearDT.depth (table i)) (max (KLinearDT.depth (go is))
        (KLinearDT.depth (table i))) ≤ _
      have := hd i
      simp only [List.length_cons]
      omega
  refine ⟨go Finset.univ.toList,?_,?_⟩
  · apply (depth _).trans
    simp [Coord,Nat.mul_add,Nat.add_comm]
  intro x
  have spec (is : List (Coord n)) (outside : ∀ i ∉ is, x i = 0) :
      KLinearDT.eval (scalarInput x) (go is) = true ↔ scalarTriple x := by
    induction is with
    | nil =>
      have he : x = fun _ => 0 := funext (fun i => outside i (by simp))
      subst x; exact decide_eq_true_iff
    | cons i is ih =>
      change KLinearDT.eval _ (.node _ _ _ _) = true ↔ _
      simp only [KLinearDT.eval,difference_eval,one_mul,zero_mul,sub_zero,scalarInput]
      have hn : ¬ ((x i).val:ℝ) < 0 := not_lt.mpr (Nat.cast_nonneg _)
      by_cases hz : x i = 0
      · simp only [hz,ZMod.val_zero,Nat.cast_zero,lt_self_iff_false,↓reduceIte]
        apply ih
        intro j hj
        by_cases h : j = i
        · simpa [h] using hz
        · exact outside _ (by simp [h,hj])
      · have hval : ((x i).val:ℝ) ≠ 0 := by exact_mod_cast ((x i).val_ne_zero.mpr hz)
        simpa only [hn,hval,↓reduceIte] using ht i x hz
  exact spec Finset.univ.toList (by simp)

/-- The real adversary bound fails on canonical secp256k1 exponents for
unbounded list length. The existential length here is very large. -/
theorem secp256k1_3sum_quadratic_counterexample :
    ∃ n, ∃ T : SparseTree 3 (Coord n), KLinearDT.depth T < n*(n+1)/2 ∧
      ∀ x : Coord n → ZMod Secp256k1.n, KLinearDT.eval (scalarInput x) T = true ↔
        SecpKSum 3 n (fun t i => x (t,i) • Secp256k1.gen) := by
  let C := Secp256k1.n^2+1
  let n := 6*C+1
  obtain ⟨T,hd,ht⟩ := primeField_3sum_dt_upper Secp256k1.n n
  refine ⟨n,T,?_,fun x => (ht x).trans ?_⟩
  · change KLinearDT.depth T ≤ 3*n*C at hd
    have he : n*(n+1) = 2*(3*n*C+n) := by dsimp [n]; ring
    rw [he,Nat.mul_div_cancel_left _ (by decide)]
    have hn : 0 < n := Nat.succ_pos _
    omega
  · rw [← ksum_reduces_to_secp256k1_zeroSum]
    constructor
    · rintro ⟨i,j,l,hh⟩
      exact ⟨![i,j,l],by simpa [Fin.sum_univ_three] using hh⟩
    · rintro ⟨idx,hh⟩
      exact ⟨idx 0,idx 1,idx 2,by simpa [Fin.sum_univ_three] using hh⟩

/-! ## Uniform generalized birthday lists

A word consists of independent chunks in a finite additive group G. Each
merge requires one more zero chunk. With L = |G|, the exact uniform mean
number of surviving full matches is one, including duplicate list entries
with their multiplicities. Choosing G = (Fin r → ZMod 2) gives XOR on
b = (height + 1)·r bits. -/

def BirthdayLists (G : Type) (L : ℕ) : ℕ → ℕ → Type
  | 0,w => Fin L → Fin w → G
  | h+1,w => BirthdayLists G L h (w+1) × BirthdayLists G L h (w+1)

instance birthdayFintype (G : Type) [Fintype G] (L : ℕ) : (h w : ℕ) → Fintype (BirthdayLists G L h w)
  | 0,w => inferInstanceAs (Fintype (Fin L → Fin w → G))
  | h+1,w => @instFintypeProd _ _ (birthdayFintype G L h (w+1)) (birthdayFintype G L h (w+1))

def wordFrequency {G : Type} [DecidableEq G] {L w : ℕ} (xs : Fin L → Fin w → G) (y : Fin w → G) :=
  (Finset.univ.filter (fun i => xs i = y)).card

def wagnerCount {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] {L : ℕ} :
    (h w : ℕ) → BirthdayLists G L h w → (Fin w → G) → ℕ
  | 0,_,xs,y => wordFrequency xs y
  | h+1,w,xs,y => ∑ a : Fin (w+1) → G, wagnerCount h (w+1) xs.1 a *
      wagnerCount h (w+1) xs.2 (Fin.cons (α := fun _ => G) 0 y - a)

def WagnerMatch {G : Type} [AddCommGroup G] {L : ℕ} :
    (h w : ℕ) → BirthdayLists G L h w → (Fin w → G) → Prop
  | 0,_,xs,y => ∃ i, xs i = y
  | h+1,w,xs,y => ∃ a b, WagnerMatch h (w+1) xs.1 a ∧ WagnerMatch h (w+1) xs.2 b ∧
      a+b = Fin.cons (α := fun _ => G) 0 y

theorem wagnerCount_pos_iff {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {L : ℕ} (h w : ℕ) (xs : BirthdayLists G L h w) (y : Fin w → G) :
    0 < wagnerCount h w xs y ↔ WagnerMatch h w xs y := by
  induction h generalizing w with
  | zero => simp [wagnerCount,wordFrequency,WagnerMatch,Finset.card_pos,Finset.Nonempty]
  | succ h ih =>
    have mulpos (a b : ℕ) : 0 < a*b ↔ 0 < a ∧ 0 < b := by
      cases a <;> cases b <;> simp
    simp only [wagnerCount,Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),
      Finset.mem_univ,true_and,mulpos,ih,WagnerMatch]
    constructor
    · rintro ⟨a,ha,hb⟩; exact ⟨a,_,ha,hb,by abel⟩
    · rintro ⟨a,b,ha,hb,he⟩
      exact ⟨a,ha,by rwa [← he,add_sub_cancel_left]⟩

private theorem birthday_merge_sum {D I : Type} [Fintype D] [Fintype I]
    (X Y : D → I → ℕ) :
    (∑ p : D × D, ∑ a, X p.1 a * Y p.2 a) = ∑ a, (∑ l, X l a)*(∑ r, Y r a) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]

/-- Exact first moment over all independent uniform input tables; the
denominator of the mean is the number of tables. -/
theorem wagner_mean_count {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (h w : ℕ) (y : Fin w → G) :
    (∑ xs : BirthdayLists G (Fintype.card G) h w, wagnerCount h w xs y) *
      (Fintype.card G)^w =
      Fintype.card (BirthdayLists G (Fintype.card G) h w) * Fintype.card G := by
  let L := Fintype.card G
  have hL : 0 < L := Fintype.card_pos
  induction h generalizing w with
  | zero =>
    simp only [wagnerCount,BirthdayLists]
    rw [show birthdayFintype G L 0 w = (inferInstance : Fintype (Fin L → Fin w → G)) from Subsingleton.elim ..]

    simp only [wordFrequency,Finset.card_filter]
    rw [Finset.sum_comm]
    have hf (i : Fin L) : (∑ xs : Fin L → Fin w → G, if xs i = y then 1 else 0 : ℕ) =
        (L^w)^(L-1) := by
      have := Fintype.card_filter_piFinset_const_eq_of_mem (Finset.univ : Finset (Fin w → G)) i
        (Finset.mem_univ y)
      simpa only [Fintype.piFinset_univ,Finset.card_filter,Finset.card_univ,
        Fintype.card_fun,Fintype.card_fin,L] using this
    dsimp only [L] at hf
    simp only [hf,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Fintype.card_fun]
    change L*(L^w)^(L-1)*L^w = (L^w)^L*L
    rw [mul_assoc,← pow_succ, Nat.sub_add_cancel hL, mul_comm]
  | succ h ih =>
    let D := BirthdayLists G L h (w+1)
    let f (a : Fin (w+1) → G) := ∑ xs : D, wagnerCount (L := L) (G := G) h (w+1) xs a
    simp only [wagnerCount,BirthdayLists]
    rw [show birthdayFintype G L (h+1) w = (inferInstance : Fintype (D × D)) from Subsingleton.elim ..]
    let X (xs : D) (a : Fin (w+1) → G) := wagnerCount (L := L) h (w+1) xs a
    let Y (xs : D) (a : Fin (w+1) → G) := X xs (Fin.cons (α := fun _ => G) 0 y - a)
    have hh := birthday_merge_sum X Y
    rw [Fintype.card_prod]
    apply Eq.trans (congrArg (fun z : ℕ => z*L^w) hh)
    change (∑ a : Fin (w+1) → G, f a*f (Fin.cons (α := fun _ => G) 0 y - a))*L^w = _
    have entry (a : Fin (w+1) → G) : f a*L^w = Fintype.card D := by
      apply Nat.eq_of_mul_eq_mul_right hL
      simpa [f,D,L,pow_succ,mul_assoc] using ih (w+1) a
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hL w)
    rw [Finset.sum_mul,Finset.sum_mul]
    calc
      _ = ∑ _a : Fin (w+1) → G, Fintype.card D*Fintype.card D := by
        apply Finset.sum_congr rfl
        intro a _
        rw [show f a*f (Fin.cons (α := fun _ => G) 0 y-a)*L^w*L^w = (f a*L^w)*(f (Fin.cons (α := fun _ => G) 0 y-a)*L^w) by ring,
          entry,entry]
      _ = _ := by simp [L,pow_succ]; ring

/-- The expected length of every intermediate list is the input list length.
Consequently a complete tree with k leaves emits (2k−1)L list entries on
average, counting leaves as well as internal nodes. -/
theorem wagner_mean_list_length {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (h w : ℕ) :
    (∑ xs : BirthdayLists G (Fintype.card G) h w, ∑ y, wagnerCount h w xs y) =
      Fintype.card (BirthdayLists G (Fintype.card G) h w)*Fintype.card G := by
  let L := Fintype.card G
  have hL : 0 < L := Fintype.card_pos
  apply Nat.eq_of_mul_eq_mul_right (pow_pos hL w)
  rw [Finset.sum_comm,Finset.sum_mul]
  calc
    _ = ∑ _ : Fin w → G, Fintype.card (BirthdayLists G L h w)*L :=
      Finset.sum_congr rfl (fun y _ => wagner_mean_count h w y)
    _ = _ := by simp [L,mul_comm]

/-- Number of entries across all intermediate lists, including the leaves. -/
def wagnerEntries {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] {L : ℕ} :
    (h w : ℕ) → BirthdayLists G L h w → ℕ
  | 0,_,_ => L
  | h+1,w,xs => (∑ y, wagnerCount (G := G) (L := L) (h+1) w xs y) +
      wagnerEntries h (w+1) xs.1 + wagnerEntries h (w+1) xs.2

theorem wagner_mean_entries {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (h w : ℕ) :
    (∑ xs : BirthdayLists G (Fintype.card G) h w, wagnerEntries h w xs) =
      Fintype.card (BirthdayLists G (Fintype.card G) h w) * ((2^(h+1)-1)*Fintype.card G) := by
  let L := Fintype.card G
  induction h generalizing w with
  | zero => simp [wagnerEntries]
  | succ h ih =>
    have hr := wagner_mean_list_length (G := G) (h+1) w
    simp only [wagnerEntries,Finset.sum_add_distrib]
    rw [hr]
    let D := BirthdayLists G L h (w+1)
    let f (xs : D) := wagnerEntries (G := G) (L := L) h (w+1) xs
    have h₁ : (∑ x : D × D, f x.1) = Fintype.card D * ∑ x, f x := by
      simp [Fintype.sum_prod_type,Finset.mul_sum]
    have h₂ : (∑ x : D × D, f x.2) = Fintype.card D * ∑ x, f x := by
      simp [Fintype.sum_prod_type]
    simp only [BirthdayLists]
    rw [show birthdayFintype G L (h+1) w = (inferInstance : Fintype (D × D)) from Subsingleton.elim ..]
    change Fintype.card (D × D)*L + (∑ x : D × D, f x.1) + (∑ x : D × D, f x.2) = _
    rw [h₁,h₂,show (∑ x, f x) = _ from ih (w+1),Fintype.card_prod]
    have hpow : 2^(h+1+1)-1 = 1+2*(2^(h+1)-1) := by
      rw [pow_succ 2 (h+1)]
      have := Nat.one_le_two_pow (n := h+1)
      omega
    rw [hpow]
    change Fintype.card D*Fintype.card D*L + Fintype.card D*(Fintype.card D*((2^(h+1)-1)*L)) +
      Fintype.card D*(Fintype.card D*((2^(h+1)-1)*L)) =
      Fintype.card D*Fintype.card D*((1+2*(2^(h+1)-1))*L)
    ring

/-- The uniform ensemble contains a successful table. Individual tables
can have zero matches, as the explicit example below illustrates. -/
theorem wagner_ktree_collision_exists {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (h : ℕ) : ∃ xs : BirthdayLists G (Fintype.card G) h 1, WagnerMatch h 1 xs 0 := by
  have inh (j w : ℕ) : Nonempty (BirthdayLists G (Fintype.card G) j w) := by
    induction j generalizing w with
    | zero => exact ⟨fun _ _ => 0⟩
    | succ j ih => obtain ⟨xs⟩ := ih (w+1); exact ⟨xs,xs⟩
  let _ := inh h 1
  have hh := wagner_mean_count h 1 (0 : Fin 1 → G)
  simp only [pow_one] at hh
  have he := Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := G)) hh
  have hp := he.symm ▸ (Fintype.card_pos (α := BirthdayLists G (Fintype.card G) h 1))
  obtain ⟨xs,_,hx⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).1 hp
  exact ⟨xs,(wagnerCount_pos_iff ..).1 hx⟩

/-- Two disjoint two-element lists of two-bit words miss every XOR collision,
even at the two-list birthday scale. -/
theorem birthday_size_can_miss :
    let xs : BirthdayLists (ZMod 2) 2 1 1 :=
      (fun i : Fin 2 => ![0,(i.val : ZMod 2)], fun j : Fin 2 => ![1,(j.val : ZMod 2)])
    ¬ WagnerMatch 1 1 xs 0 := by
  dsimp only
  simp only [WagnerMatch]
  rintro ⟨_,_,⟨i,rfl⟩,⟨j,rfl⟩,h⟩
  have hh := congrFun h (0 : Fin 2)
  simp at hh

end RhoFloor.FineGrainedComplexityFloor
