module

public import RhoFloor.FullBasisGateElimFloor

/-!
# Wave 28A (Sketch 19): `16/5 · n - 5d = 3.20n - 5d` Full-`B_2` Gate-Elimination Lower Bound on `(n, n, 2^d)`-Quadratic Dispersers via Paul's Fan-Out-`k` `XOR` Diamond Erasure (`N6`)

This module formalizes the complete `16/5 · n - 5d = 3.20n - 5d` full-16-gate `B_2` circuit lower
bound on `(n, n, 2^d)`-quadratic dispersers from Sketch 19, strictly surpassing both our repo's
`2.5n - 3d` affine-disperser bound in `RhoFloor.FullBasisGateElimFloor` and Golovnev–Kulikov's
(ITCS 2016) `3.11n - o(n)` quadratic-disperser bound (on `1.83n` equations), using a pure-integer
4-term potential and strictly 1-variable eliminations (`const`, `aff`, `quad`) combined with
Paul's Fan-Out-`k` `XOR` Diamond Erasure (`N6`):

1. **Section 1 — Triangular Quadratic Systems & `(n, s, 2^d)`-Quadratic Dispersers:**
   * Defines `QuadPoly n`, `TriangularQuadSystem n S`, and `variety Q`, proving exact variety
     cardinality `triangularQuadSystem_card_variety : (variety Q).card = 2 ^ (n - S)` and
     representation as `S` quadratic polynomial equations.
   * Defines `IsQuadraticDisperser f s d` (non-constant on every variety cut out by `≤ s`
     degree-`≤ 2` polynomials over `𝔽_2` of size `≥ 2^d`), proves affine-bijection invariance,
     proves `isAffineDisperser_of_isQuadraticDisperser` (every `(n, n, 2^d)`-quadratic disperser
     is a `d`-dimensional affine disperser), and proves non-vacuous counting existence
     `exists_quadDisperser_of_budget` (`s * (n * n + n + 1) + 1 < 2 ^ d`, i.e. `d = O(log n)`).
2. **Section 2 — Uniquely-Solvable Linear-Prefix `B_2` Circuits (`LinPrefixB2Circuit`) & Faithful
   `B2Circuit` Embedding:**
   * Defines `LinLayer n L` (uniquely-solvable width-`≤ 3` `XOR` equation prefix) and
     `LinPrefixB2Circuit n` (`LinLayer n linSize` feeding an acyclic `B2Program (n + linSize) nlSize`
     directly from `RhoFloor.FullBasisGateElimFloor`), with exact size- and evaluation-preserving
     embedding `B2Circuit.toLinPrefix`.
   * Proves exact affine linearity of `LinLayer.eval`, the `Finset`-based global `b2SimplifyProgramOv`
     potential-drop / `Bumped`-injection lemma, and the width-`≤ 2` linear reduction engine.
3. **Section 3 — 4-Term Pure-Integer Potential, Normalization `N1–N4`, & Paul's Fan-Out-`k` `XOR`
   Diamond Erasure (`N6`):**
   * Formalizes `quadPot C Q` and proves exact equivalence with the 4-term integer potential
     `Ψ(C, Q) = 5|C| + 9 i_active(C) + |R(Q) ∩ Act(C)| - |I_1^{free}(C, Q)|`.
   * Proves strict potential monotonicity of every normalization rule `N1–N4` and highlights
     **`n6_fanout_xor_diamond_erasure`**: applying Paul's invertible linear bijection
     `u_j' := u_j ⊕ z` deletes `B = w ⊕ z`, kills `z`, keeps `Q` untouched (`ΔS = 0`), preserves
     `IsQuadraticDisperser`, and strictly drops `quadPot` by **`≥ 13`** (`5 + 9 - 1 = 13`).
4. **Section 4 — Master `ΔΨ ≥ 25` Single-Variable Elimination, `16/5 · n - 5d = 3.20n - 5d`
   Headline Theorem, Unconditional Existence Corollary, & Master Capstone:**
   * Proves `quadPot_step_drop_ge_25`: on every `N1–N6`-normalized `(C, Q)` with `S < n - d`,
     a single valid `ΔS = 1` substitution (`const`, `aff`, or `quad` on `z ∉ R(Q)`) drops
     `quadPot` by `≥ 25`.
   * Proves `quadDisperser_b2_size_ge_3_2n` (`16 * n ≤ 5 * C.size + 25 * d`),
     `exists_func_b2_size_ge_3_2n_sub_log`, and `wave28a_quadDisperser_3_20n_master`.

**Honest Scope Note:** Probabilistic counting yields `(n, n, 2^{O(log n)})`-quadratic dispersers
(giving unconditional `3.20n - O(log n)` existence in Lean 4), whereas explicit `P`-computable
`(n, n, 2^{o(n)})`-quadratic dispersers remain an open problem in circuit complexity. This module
does NOT claim an explicit `P`-computable record past Li–Yang's (STOC 2022) `3.10n` affine-disperser
lower bound.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 32768

namespace RhoFloor.QuadDisperserGateElimFloor

open scoped BigOperators
open RhoFloor.FullBasisGateElimFloor

/-! ## Section 1: Triangular Quadratic Systems & `(n, s, 2^d)`-Quadratic Dispersers -/

/-! ### 1.1 `ZMod 2` Helper Lemmas & Degree-`≤ 2` Boolean Polynomials (`QuadPoly`) -/

private theorem z2_sum_symmDiff {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ZMod 2) :
    (∑ a ∈ symmDiff s t, f a) = (∑ a ∈ s, f a) + (∑ a ∈ t, f a) := by
  have hsd : symmDiff s t = (s \ t) ∪ (t \ s) := Finset.symmDiff_def s t
  have hdisj1 : Disjoint (s \ t) (t \ s) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hdisj2 : Disjoint (s \ t) (s ∩ t) := Finset.disjoint_sdiff_inter s t
  have hdisj3 : Disjoint (t \ s) (s ∩ t) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter t s
  have hs_sum : (∑ a ∈ s, f a) = (∑ a ∈ s \ t, f a) + (∑ a ∈ s ∩ t, f a) := by
    rw [← Finset.sum_union hdisj2, Finset.sdiff_union_inter]
  have ht_sum : (∑ a ∈ t, f a) = (∑ a ∈ t \ s, f a) + (∑ a ∈ s ∩ t, f a) := by
    rw [← Finset.sum_union hdisj3, Finset.inter_comm, Finset.sdiff_union_inter]
  rw [hsd, Finset.sum_union hdisj1, hs_sum, ht_sum]
  have htwice : (∑ a ∈ s ∩ t, f a) + (∑ a ∈ s ∩ t, f a) = 0 := z2_add_self _
  calc (∑ a ∈ s \ t, f a) + (∑ a ∈ t \ s, f a)
      = (∑ a ∈ s \ t, f a) + (∑ a ∈ t \ s, f a) + ((∑ a ∈ s ∩ t, f a) + (∑ a ∈ s ∩ t, f a)) := by
          rw [htwice, add_zero]
    _ = ((∑ a ∈ s \ t, f a) + (∑ a ∈ s ∩ t, f a)) + ((∑ a ∈ t \ s, f a) + (∑ a ∈ s ∩ t, f a)) := by
          abel

private theorem z2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

private theorem z2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem z2ToBool_eq_false_iff (a : ZMod 2) : z2ToBool a = false ↔ a = 0 := by
  have h : (a = 0) ∨ (a = 1) := z2_eq_zero_or_one a
  rcases h with rfl | rfl
  · simp [z2ToBool]
  · constructor
    · intro h1; exact absurd h1 (by decide)
    · intro h1; exact absurd (congrArg ZMod.val h1) (by decide)

private theorem z2ToBool_eq_true_iff (a : ZMod 2) : z2ToBool a = true ↔ a = 1 := by
  fin_cases a
  · simp [z2ToBool]
  · simp [z2ToBool]

private theorem boolToZ2_eq_zero_iff (b : Bool) : boolToZ2 b = 0 ↔ b = false := by
  cases b <;> decide

private theorem boolToZ2_eq_one_iff (b : Bool) : boolToZ2 b = 1 ↔ b = true := by
  cases b <;> decide

private theorem boolToZ2_injective : Function.Injective boolToZ2 := by
  intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem z2ToBool_injective : Function.Injective z2ToBool := by
  intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

/-- A degree-`≤ 2` Boolean polynomial over `𝔽_2^n`:
`const + ∑_{i ∈ lin} x_i + ∑_{(u,v) ∈ quad} x_u * x_v` in `ZMod 2`. -/
structure QuadPoly (n : ℕ) where
  const : Bool
  lin   : Finset (Fin n)
  quad  : Finset (Fin n × Fin n)

/-- Evaluation of a `QuadPoly n` in `ZMod 2`. -/
def QuadPoly.evalZ2 {n : ℕ} (p : QuadPoly n) (x : Fin n → Bool) : ZMod 2 :=
  boolToZ2 p.const + (∑ i ∈ p.lin, boolToZ2 (x i)) +
    (∑ uv ∈ p.quad, boolToZ2 (x uv.1) * boolToZ2 (x uv.2))

/-- Evaluation of a `QuadPoly n` as a `Bool`. -/
def QuadPoly.eval {n : ℕ} (p : QuadPoly n) (x : Fin n → Bool) : Bool :=
  z2ToBool (p.evalZ2 x)

/-- Constant `QuadPoly n`. -/
def QuadPoly.ofConst {n : ℕ} (c : Bool) : QuadPoly n :=
  ⟨c, ∅, ∅⟩

@[simp] theorem QuadPoly.evalZ2_ofConst {n : ℕ} (c : Bool) (x : Fin n → Bool) :
    (QuadPoly.ofConst c).evalZ2 x = boolToZ2 c := by
  simp [QuadPoly.ofConst, QuadPoly.evalZ2]

@[simp] theorem QuadPoly.eval_ofConst {n : ℕ} (c : Bool) (x : Fin n → Bool) :
    (QuadPoly.ofConst c).eval x = c := by
  simp [QuadPoly.eval]

/-- Affine linear `QuadPoly n`: `c + ∑_{i ∈ L} x_i`. -/
def QuadPoly.ofAffine {n : ℕ} (c : Bool) (L : Finset (Fin n)) : QuadPoly n :=
  ⟨c, L, ∅⟩

@[simp] theorem QuadPoly.evalZ2_ofAffine {n : ℕ} (c : Bool) (L : Finset (Fin n))
    (x : Fin n → Bool) :
    (QuadPoly.ofAffine c L).evalZ2 x = boolToZ2 c + ∑ i ∈ L, boolToZ2 (x i) := by
  simp [QuadPoly.ofAffine, QuadPoly.evalZ2]

/-- Sum (XOR) of two `QuadPoly n` polynomials in `𝔽_2`. -/
def QuadPoly.add {n : ℕ} (p q : QuadPoly n) : QuadPoly n :=
  ⟨xor p.const q.const, symmDiff p.lin q.lin, symmDiff p.quad q.quad⟩

theorem QuadPoly.evalZ2_add {n : ℕ} (p q : QuadPoly n) (x : Fin n → Bool) :
    (p.add q).evalZ2 x = p.evalZ2 x + q.evalZ2 x := by
  unfold QuadPoly.add QuadPoly.evalZ2
  rw [boolToZ2_xor, z2_sum_symmDiff, z2_sum_symmDiff]
  ring

theorem QuadPoly.eval_add {n : ℕ} (p q : QuadPoly n) (x : Fin n → Bool) :
    (p.add q).eval x = xor (p.eval x) (q.eval x) := by
  unfold QuadPoly.eval
  rw [QuadPoly.evalZ2_add, z2ToBool_add]

/-- Product of two affine linear forms `(c₁ + ∑ L₁) * (c₂ + ∑ L₂)` as a `QuadPoly n`. -/
def QuadPoly.mulAffine {n : ℕ} (c₁ : Bool) (L₁ : Finset (Fin n))
    (c₂ : Bool) (L₂ : Finset (Fin n)) : QuadPoly n :=
  ⟨c₁ && c₂, symmDiff (if c₂ then L₁ else ∅) (if c₁ then L₂ else ∅), L₁ ×ˢ L₂⟩

theorem QuadPoly.evalZ2_mulAffine {n : ℕ} (c₁ : Bool) (L₁ : Finset (Fin n))
    (c₂ : Bool) (L₂ : Finset (Fin n)) (x : Fin n → Bool) :
    (QuadPoly.mulAffine c₁ L₁ c₂ L₂).evalZ2 x =
      (boolToZ2 c₁ + ∑ i ∈ L₁, boolToZ2 (x i)) *
      (boolToZ2 c₂ + ∑ j ∈ L₂, boolToZ2 (x j)) := by
  unfold QuadPoly.mulAffine QuadPoly.evalZ2
  rw [boolToZ2_and, z2_sum_symmDiff, Finset.sum_product]
  have h1 : (∑ i ∈ (if c₂ then L₁ else ∅), boolToZ2 (x i)) =
      (∑ i ∈ L₁, boolToZ2 (x i)) * boolToZ2 c₂ := by
    cases c₂ <;> simp [boolToZ2]
  have h2 : (∑ j ∈ (if c₁ then L₂ else ∅), boolToZ2 (x j)) =
      boolToZ2 c₁ * (∑ j ∈ L₂, boolToZ2 (x j)) := by
    cases c₁ <;> simp [boolToZ2]
  have h3 : (∑ i ∈ L₁, ∑ j ∈ L₂, boolToZ2 (x i) * boolToZ2 (x j)) =
      (∑ i ∈ L₁, boolToZ2 (x i)) * (∑ j ∈ L₂, boolToZ2 (x j)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [h1, h2, h3]
  ring

/-- `Finset.fold` / `List.foldl` sum of a family of `QuadPoly n` indexed by a `Finset`. -/
noncomputable def QuadPoly.sum {α : Type*} [DecidableEq α] {n : ℕ} (s : Finset α)
    (f : α → QuadPoly n) : QuadPoly n :=
  s.toList.foldl (fun acc a => acc.add (f a)) (QuadPoly.ofConst false)

private theorem QuadPoly.evalZ2_foldl_add {α : Type*} {n : ℕ}
    (l : List α) (init : QuadPoly n) (f : α → QuadPoly n) (x : Fin n → Bool) :
    (l.foldl (fun acc a => acc.add (f a)) init).evalZ2 x =
      init.evalZ2 x + (l.map fun a => (f a).evalZ2 x).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, QuadPoly.evalZ2_add]
      ring

theorem QuadPoly.evalZ2_sum {α : Type*} [DecidableEq α] {n : ℕ}
    (s : Finset α) (f : α → QuadPoly n) (x : Fin n → Bool) :
    (QuadPoly.sum s f).evalZ2 x = ∑ a ∈ s, (f a).evalZ2 x := by
  unfold QuadPoly.sum
  rw [QuadPoly.evalZ2_foldl_add, QuadPoly.evalZ2_ofConst]
  have hzero : boolToZ2 false = 0 := rfl
  rw [hzero, zero_add]
  have hnd := s.nodup_toList
  have hcoe : (↑s.toList : Multiset α) = s.val := s.coe_toList
  rw [← Multiset.sum_coe, ← Multiset.map_coe, hcoe]
  rfl

private theorem QuadPoly.foldl_add_lin_subset {α : Type*} {n : ℕ}
    (l : List α) (init : QuadPoly n) (f : α → QuadPoly n) (S : Finset (Fin n))
    (hinit : init.lin ⊆ S) (hf : ∀ a ∈ l, (f a).lin ⊆ S) :
    (l.foldl (fun acc a => acc.add (f a)) init).lin ⊆ S := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
      refine ih (init.add (f a)) ?_ (fun b hb => hf b (List.mem_cons_of_mem a hb))
      intro i hi
      rcases Finset.mem_symmDiff.mp hi with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hinit h1
      · exact hf a List.mem_cons_self h2

private theorem QuadPoly.foldl_add_quad_subset {α : Type*} {n : ℕ}
    (l : List α) (init : QuadPoly n) (f : α → QuadPoly n) (P : Fin n × Fin n → Prop)
    (hinit : ∀ uv ∈ init.quad, P uv) (hf : ∀ a ∈ l, ∀ uv ∈ (f a).quad, P uv) :
    ∀ uv ∈ (l.foldl (fun acc a => acc.add (f a)) init).quad, P uv := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
      refine ih (init.add (f a)) ?_ (fun b hb => hf b (List.mem_cons_of_mem a hb))
      intro uv huv
      rcases Finset.mem_symmDiff.mp huv with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hinit uv h1
      · exact hf a List.mem_cons_self uv h2

theorem QuadPoly.sum_lin_subset {α : Type*} [DecidableEq α] {n : ℕ}
    (s : Finset α) (f : α → QuadPoly n) (S : Finset (Fin n))
    (hf : ∀ a ∈ s, (f a).lin ⊆ S) :
    (QuadPoly.sum s f).lin ⊆ S :=
  QuadPoly.foldl_add_lin_subset s.toList (QuadPoly.ofConst false) f S
    (by simp [QuadPoly.ofConst]) (fun a ha => hf a (Finset.mem_toList.mp ha))

theorem QuadPoly.sum_quad_prop {α : Type*} [DecidableEq α] {n : ℕ}
    (s : Finset α) (f : α → QuadPoly n) (P : Fin n × Fin n → Prop)
    (hf : ∀ a ∈ s, ∀ uv ∈ (f a).quad, P uv) :
    ∀ uv ∈ (QuadPoly.sum s f).quad, P uv :=
  QuadPoly.foldl_add_quad_subset s.toList (QuadPoly.ofConst false) f P
    (by simp [QuadPoly.ofConst]) (fun a ha => hf a (Finset.mem_toList.mp ha))

/-- Substitute a single variable `v` by the affine form `c + ∑_{i ∈ L} x_i` inside `p : QuadPoly n`. -/
noncomputable def QuadPoly.substLin {n : ℕ} (p : QuadPoly n) (v : Fin n) (c : Bool)
    (L : Finset (Fin n)) : QuadPoly n :=
  let base : QuadPoly n := ⟨p.const, p.lin.erase v, ∅⟩
  let linPart : QuadPoly n := if v ∈ p.lin then base.add (QuadPoly.ofAffine c L) else base
  let quadTerm : Fin n × Fin n → QuadPoly n := fun uv =>
    if uv.1 = v then
      if uv.2 = v then QuadPoly.ofAffine c L
      else QuadPoly.mulAffine c L false {uv.2}
    else if uv.2 = v then QuadPoly.mulAffine false {uv.1} c L
    else ⟨false, ∅, {uv}⟩
  linPart.add (QuadPoly.sum p.quad quadTerm)

theorem QuadPoly.evalZ2_substLin {n : ℕ} (p : QuadPoly n) (v : Fin n)
    (c : Bool) (L : Finset (Fin n)) (x : Fin n → Bool) :
    (p.substLin v c L).evalZ2 x =
      p.evalZ2 (Function.update x v (z2ToBool (boolToZ2 c + ∑ i ∈ L, boolToZ2 (x i)))) := by
  set y : Fin n → Bool := Function.update x v (z2ToBool (boolToZ2 c + ∑ i ∈ L, boolToZ2 (x i)))
  have hyv : boolToZ2 (y v) = boolToZ2 c + ∑ i ∈ L, boolToZ2 (x i) := by
    simp [y]
  have hyne : ∀ i : Fin n, i ≠ v → y i = x i := fun i hi => Function.update_of_ne hi _ x
  unfold QuadPoly.substLin
  rw [QuadPoly.evalZ2_add, QuadPoly.evalZ2_sum]
  have hlin :
      (if v ∈ p.lin then (⟨p.const, p.lin.erase v, ∅⟩ : QuadPoly n).add (QuadPoly.ofAffine c L)
        else ⟨p.const, p.lin.erase v, ∅⟩).evalZ2 x =
      boolToZ2 p.const + ∑ i ∈ p.lin, boolToZ2 (y i) := by
    have herase : (∑ i ∈ p.lin.erase v, boolToZ2 (x i)) = ∑ i ∈ p.lin.erase v, boolToZ2 (y i) :=
      Finset.sum_congr rfl fun i hi => by rw [hyne i (Finset.ne_of_mem_erase hi)]
    by_cases hv : v ∈ p.lin
    · simp only [hv, ↓reduceIte, QuadPoly.evalZ2_add, QuadPoly.evalZ2_ofAffine]
      simp only [QuadPoly.evalZ2, Finset.sum_empty, add_zero, herase]
      rw [← Finset.add_sum_erase p.lin (fun i => boolToZ2 (y i)) hv, hyv]
      ring
    · simp only [hv, ↓reduceIte]
      simp only [QuadPoly.evalZ2, Finset.sum_empty, add_zero, Finset.erase_eq_of_notMem hv]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [hyne i (fun h => hv (h ▸ hi))]
  have hquad :
      (∑ uv ∈ p.quad,
        (if uv.1 = v then
          if uv.2 = v then QuadPoly.ofAffine c L
          else QuadPoly.mulAffine c L false {uv.2}
        else if uv.2 = v then QuadPoly.mulAffine false {uv.1} c L
        else (⟨false, ∅, {uv}⟩ : QuadPoly n)).evalZ2 x) =
      ∑ uv ∈ p.quad, boolToZ2 (y uv.1) * boolToZ2 (y uv.2) := by
    refine Finset.sum_congr rfl fun uv _ => ?_
    by_cases h1 : uv.1 = v
    · by_cases h2 : uv.2 = v
      · simp only [h1, h2, ↓reduceIte, QuadPoly.evalZ2_ofAffine, ← hyv, z2_mul_self]
      · simp only [h1, h2, ↓reduceIte, QuadPoly.evalZ2_mulAffine, Finset.sum_singleton]
        rw [← hyv, hyne uv.2 h2]
        have h0 : boolToZ2 false = 0 := rfl
        rw [h0, zero_add]
    · by_cases h2 : uv.2 = v
      · simp only [h1, h2, ↓reduceIte, QuadPoly.evalZ2_mulAffine, Finset.sum_singleton]
        rw [← hyv, hyne uv.1 h1]
        have h0 : boolToZ2 false = 0 := rfl
        rw [h0, zero_add]
      · simp only [h1, h2, ↓reduceIte, QuadPoly.evalZ2, Finset.sum_empty, Finset.sum_singleton]
        rw [hyne uv.1 h1, hyne uv.2 h2]
        have h0 : boolToZ2 false = 0 := rfl
        rw [h0, zero_add, zero_add]
  rw [hlin, hquad]
  rfl

theorem QuadPoly.substLin_lin_subset {n : ℕ} (p : QuadPoly n) (v : Fin n)
    (c : Bool) (L S : Finset (Fin n))
    (hplin : p.lin.erase v ⊆ S) (hL : L ⊆ S)
    (hpq : ∀ uv ∈ p.quad, (uv.1 = v → uv.2 ≠ v → uv.2 ∈ S) ∧ (uv.2 = v → uv.1 ≠ v → uv.1 ∈ S)) :
    (p.substLin v c L).lin ⊆ S := by
  unfold QuadPoly.substLin
  intro i hi
  rcases Finset.mem_symmDiff.mp hi with ⟨h1, _⟩ | ⟨h2, _⟩
  · split_ifs at h1 with hv
    · rcases Finset.mem_symmDiff.mp h1 with ⟨ha, _⟩ | ⟨hb, _⟩
      · exact hplin ha
      · exact hL hb
    · exact hplin h1
  · refine QuadPoly.sum_lin_subset p.quad _ S (fun uv huv => ?_) h2
    split_ifs with h1v h2v h2v'
    · exact hL
    · intro k hk
      rcases Finset.mem_symmDiff.mp hk with ⟨ha, _⟩ | ⟨hb, _⟩
      · cases ha' : false <;> simp at ha
      · split_ifs at hb with hc
        · simp only [Finset.mem_singleton] at hb; subst hb; exact (hpq uv huv).1 h1v h2v
        · simp at hb
    · intro k hk
      rcases Finset.mem_symmDiff.mp hk with ⟨ha, _⟩ | ⟨hb, _⟩
      · split_ifs at ha with hc
        · simp only [Finset.mem_singleton] at ha; subst ha; exact (hpq uv huv).2 h2v' h1v
        · simp at ha
      · simp at hb
    · simp

theorem QuadPoly.substLin_quad_prop {n : ℕ} (p : QuadPoly n) (v : Fin n)
    (c : Bool) (L R : Finset (Fin n))
    (hL : L ⊆ R)
    (hpq : ∀ uv ∈ p.quad, (uv.1 ≠ v → uv.1 ∈ R) ∧ (uv.2 ≠ v → uv.2 ∈ R)) :
    ∀ uv ∈ (p.substLin v c L).quad, uv.1 ∈ R ∧ uv.2 ∈ R := by
  unfold QuadPoly.substLin
  intro uv huv
  have hlin_empty :
      (if v ∈ p.lin then (⟨p.const, p.lin.erase v, ∅⟩ : QuadPoly n).add (QuadPoly.ofAffine c L)
        else ⟨p.const, p.lin.erase v, ∅⟩).quad = ∅ := by
    split_ifs <;> simp [QuadPoly.add, QuadPoly.ofAffine]
  rcases Finset.mem_symmDiff.mp huv with ⟨h1, _⟩ | ⟨h2, _⟩
  · rw [hlin_empty] at h1; exact absurd h1 (Finset.notMem_empty _)
  · refine QuadPoly.sum_quad_prop p.quad _ (fun ab => ab.1 ∈ R ∧ ab.2 ∈ R) (fun ab hab => ?_) uv h2
    split_ifs with h1v h2v h2v'
    · intro xy hxy; simp [QuadPoly.ofAffine] at hxy
    · intro xy hxy
      simp only [QuadPoly.mulAffine, Finset.mem_product, Finset.mem_singleton] at hxy
      exact ⟨hL hxy.1, hxy.2 ▸ (hpq ab hab).2 h2v⟩
    · intro xy hxy
      simp only [QuadPoly.mulAffine, Finset.mem_product, Finset.mem_singleton] at hxy
      exact ⟨hxy.1 ▸ (hpq ab hab).1 h1v, hL hxy.2⟩
    · intro xy hxy
      simp only [Finset.mem_singleton] at hxy
      subst hxy
      exact ⟨(hpq xy hab).1 h1v, (hpq xy hab).2 h2v'⟩

/-- Fast substitution of an unmarked variable `v` (not appearing in `p.quad`) by ANY `q : QuadPoly n`. -/
def QuadPoly.substUnmarked {n : ℕ} (p : QuadPoly n) (v : Fin n) (q : QuadPoly n) : QuadPoly n :=
  if v ∈ p.lin then (⟨p.const, p.lin.erase v, p.quad⟩ : QuadPoly n).add q else p

theorem QuadPoly.evalZ2_substUnmarked {n : ℕ} (p : QuadPoly n) (v : Fin n) (q : QuadPoly n)
    (hnotq : ∀ uv ∈ p.quad, uv.1 ≠ v ∧ uv.2 ≠ v) (x : Fin n → Bool) :
    (p.substUnmarked v q).evalZ2 x = p.evalZ2 (Function.update x v (q.eval x)) := by
  set y : Fin n → Bool := Function.update x v (q.eval x)
  have hyv : boolToZ2 (y v) = q.evalZ2 x := by
    simp [y, QuadPoly.eval]
  have hyne : ∀ i : Fin n, i ≠ v → y i = x i := fun i hi => Function.update_of_ne hi _ x
  have hquad : (∑ uv ∈ p.quad, boolToZ2 (x uv.1) * boolToZ2 (x uv.2)) =
      ∑ uv ∈ p.quad, boolToZ2 (y uv.1) * boolToZ2 (y uv.2) :=
    Finset.sum_congr rfl fun uv huv => by
      rw [hyne uv.1 (hnotq uv huv).1, hyne uv.2 (hnotq uv huv).2]
  unfold QuadPoly.substUnmarked
  by_cases hv : v ∈ p.lin
  · simp only [hv, ↓reduceIte, QuadPoly.evalZ2_add]
    have herase : (∑ i ∈ p.lin.erase v, boolToZ2 (x i)) = ∑ i ∈ p.lin.erase v, boolToZ2 (y i) :=
      Finset.sum_congr rfl fun i hi => by rw [hyne i (Finset.ne_of_mem_erase hi)]
    change (boolToZ2 p.const + (∑ i ∈ p.lin.erase v, boolToZ2 (x i)) +
        ∑ uv ∈ p.quad, boolToZ2 (x uv.1) * boolToZ2 (x uv.2)) + q.evalZ2 x =
      boolToZ2 p.const + (∑ i ∈ p.lin, boolToZ2 (y i)) +
        ∑ uv ∈ p.quad, boolToZ2 (y uv.1) * boolToZ2 (y uv.2)
    rw [herase, hquad, ← hyv, ← Finset.add_sum_erase p.lin (fun i => boolToZ2 (y i)) hv]
    ring
  · simp only [hv, ↓reduceIte, QuadPoly.evalZ2, hquad]
    congr 2
    exact Finset.sum_congr rfl fun i hi => by rw [hyne i (fun h => hv (h ▸ hi))]

theorem QuadPoly.substUnmarked_lin_subset {n : ℕ} (p : QuadPoly n) (v : Fin n)
    (q : QuadPoly n) (S : Finset (Fin n)) (hp : p.lin.erase v ⊆ S) (hq : q.lin ⊆ S) :
    (p.substUnmarked v q).lin ⊆ S := by
  unfold QuadPoly.substUnmarked
  by_cases hv : v ∈ p.lin
  · simp only [hv, ↓reduceIte]
    intro i hi
    rcases Finset.mem_symmDiff.mp hi with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hp h1
    · exact hq h2
  · simp only [hv, ↓reduceIte]; rw [← Finset.erase_eq_of_notMem hv]; exact hp

theorem QuadPoly.substUnmarked_quad_prop {n : ℕ} (p : QuadPoly n) (v : Fin n)
    (q : QuadPoly n) (P : Fin n × Fin n → Prop)
    (hp : ∀ uv ∈ p.quad, P uv) (hq : ∀ uv ∈ q.quad, P uv) :
    ∀ uv ∈ (p.substUnmarked v q).quad, P uv := by
  unfold QuadPoly.substUnmarked
  by_cases hv : v ∈ p.lin
  · simp only [hv, ↓reduceIte]
    intro uv huv
    rcases Finset.mem_symmDiff.mp huv with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hp uv h1
    · exact hq uv h2
  · simp only [hv, ↓reduceIte]; exact hp

/-- Compose `p : QuadPoly n` with an arbitrary affine map `x ↦ (i ↦ c i + ∑_{k ∈ L i} x k)`. -/
noncomputable def QuadPoly.compAffine {n : ℕ} (p : QuadPoly n)
    (c : Fin n → Bool) (L : Fin n → Finset (Fin n)) : QuadPoly n :=
  ((QuadPoly.ofConst p.const).add
    (QuadPoly.sum p.lin fun i => QuadPoly.ofAffine (c i) (L i))).add
    (QuadPoly.sum p.quad fun uv => QuadPoly.mulAffine (c uv.1) (L uv.1) (c uv.2) (L uv.2))

theorem QuadPoly.evalZ2_compAffine {n : ℕ} (p : QuadPoly n)
    (c : Fin n → Bool) (L : Fin n → Finset (Fin n)) (x : Fin n → Bool) :
    (p.compAffine c L).evalZ2 x =
      p.evalZ2 (fun i => z2ToBool (boolToZ2 (c i) + ∑ k ∈ L i, boolToZ2 (x k))) := by
  unfold QuadPoly.compAffine
  rw [QuadPoly.evalZ2_add, QuadPoly.evalZ2_add, QuadPoly.evalZ2_ofConst,
      QuadPoly.evalZ2_sum, QuadPoly.evalZ2_sum]
  change boolToZ2 p.const + (∑ i ∈ p.lin, (QuadPoly.ofAffine (c i) (L i)).evalZ2 x) +
      (∑ uv ∈ p.quad, (QuadPoly.mulAffine (c uv.1) (L uv.1) (c uv.2) (L uv.2)).evalZ2 x) =
    boolToZ2 p.const +
      (∑ i ∈ p.lin, boolToZ2 (z2ToBool (boolToZ2 (c i) + ∑ k ∈ L i, boolToZ2 (x k)))) +
      (∑ uv ∈ p.quad,
        boolToZ2 (z2ToBool (boolToZ2 (c uv.1) + ∑ k ∈ L uv.1, boolToZ2 (x k))) *
        boolToZ2 (z2ToBool (boolToZ2 (c uv.2) + ∑ k ∈ L uv.2, boolToZ2 (x k))))
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [QuadPoly.evalZ2_ofAffine, boolToZ2_z2ToBool]
  · exact Finset.sum_congr rfl fun uv _ => by
      rw [QuadPoly.evalZ2_mulAffine, boolToZ2_z2ToBool, boolToZ2_z2ToBool]

theorem QuadPoly.eval_compAffine {n : ℕ} (p : QuadPoly n)
    (c : Fin n → Bool) (L : Fin n → Finset (Fin n)) (x : Fin n → Bool) :
    (p.compAffine c L).eval x =
      p.eval (fun i => z2ToBool (boolToZ2 (c i) + ∑ k ∈ L i, boolToZ2 (x k))) := by
  unfold QuadPoly.eval
  rw [QuadPoly.evalZ2_compAffine]

theorem QuadPoly.dependsOn_evalZ2 {n : ℕ} (p : QuadPoly n) {x y : Fin n → Bool}
    (hlin : ∀ i ∈ p.lin, x i = y i)
    (hquad : ∀ uv ∈ p.quad, x uv.1 = y uv.1 ∧ x uv.2 = y uv.2) :
    p.evalZ2 x = p.evalZ2 y := by
  unfold QuadPoly.evalZ2
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hlin i hi]
  · exact Finset.sum_congr rfl fun uv huv => by rw [(hquad uv huv).1, (hquad uv huv).2]

/-! ### 1.2 Triangular Quadratic Systems (`TriangularQuadSystem n S`) & Exact Cardinality `2 ^ (n - S)` -/

/-- A resolved triangular sequence of `S` degree-`≤ 2` equations over `𝔽_2`:
each eliminated variable `j ∈ elimSet` (`elimSet.card = S`) is uniquely expressed as
`x j = (eqs j hj).eval x` in terms of the remaining `n - S` free variables `elimSetᶜ`,
with every quadratic monomial supported inside `rhsSet ⊆ elimSetᶜ` (disjoint from `elimSet`). -/
structure TriangularQuadSystem (n S : ℕ) where
  elimSet   : Finset (Fin n)
  rhsSet    : Finset (Fin n)
  hcard     : elimSet.card = S
  hdisj     : Disjoint elimSet rhsSet
  eqs       : (j : Fin n) → j ∈ elimSet → QuadPoly n
  hlin_free : ∀ j hj, (eqs j hj).lin ⊆ elimSetᶜ
  hquad_rq  : ∀ j hj, ∀ uv ∈ (eqs j hj).quad, uv.1 ∈ rhsSet ∧ uv.2 ∈ rhsSet

/-- The zero-variety `V(Q) ⊆ 𝔽_2^n` cut out by `Q : TriangularQuadSystem n S`. -/
def TriangularQuadSystem.variety {n S : ℕ} (Q : TriangularQuadSystem n S) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => ∀ j (hj : j ∈ Q.elimSet), x j = (Q.eqs j hj).eval x

/-- Helper: every variable in `Q.rhsSet` lies in `Q.elimSetᶜ`. -/
theorem TriangularQuadSystem.rhsSet_subset_compl {n S : ℕ} (Q : TriangularQuadSystem n S) :
    Q.rhsSet ⊆ Q.elimSetᶜ := by
  intro i hi
  exact Finset.mem_compl.mpr (Finset.disjoint_right.mp Q.hdisj hi)

/-- Every equation in `Q` depends ONLY on free variables `Q.elimSetᶜ`. -/
theorem TriangularQuadSystem.eq_eval_dependsOn_free {n S : ℕ} (Q : TriangularQuadSystem n S)
    (j : Fin n) (hj : j ∈ Q.elimSet) {x y : Fin n → Bool}
    (hfree : ∀ i ∉ Q.elimSet, x i = y i) :
    (Q.eqs j hj).eval x = (Q.eqs j hj).eval y := by
  unfold QuadPoly.eval
  congr 1
  refine QuadPoly.dependsOn_evalZ2 (Q.eqs j hj) ?_ ?_
  · intro i hi; exact hfree i (Finset.mem_compl.mp (Q.hlin_free j hj hi))
  · intro uv huv
    have h1 := Q.hquad_rq j hj uv huv
    exact ⟨hfree uv.1 (Finset.mem_compl.mp (Q.rhsSet_subset_compl h1.1)),
           hfree uv.2 (Finset.mem_compl.mp (Q.rhsSet_subset_compl h1.2))⟩

/-- **Exact Variety Cardinality Theorem (`triangularQuadSystem_card_variety`):**
For every `Q : TriangularQuadSystem n S`, `(Q.variety).card = 2 ^ (n - S)`. -/
theorem triangularQuadSystem_card_variety {n S : ℕ} (Q : TriangularQuadSystem n S) :
    (Q.variety).card = 2 ^ (n - S) := by
  classical
  let Free : Finset (Fin n) := Q.elimSetᶜ
  let extend : ({ i // i ∈ Free } → Bool) → (Fin n → Bool) :=
    fun a i => if hi : i ∈ Free then a ⟨i, hi⟩ else false
  let φ : ({ i // i ∈ Free } → Bool) → (Fin n → Bool) :=
    fun a i =>
      if hi : i ∈ Q.elimSet then (Q.eqs i hi).eval (extend a)
      else a ⟨i, Finset.mem_compl.mpr hi⟩
  have hφ_free : ∀ a i (hi : i ∉ Q.elimSet), φ a i = extend a i := by
    intro a i hi
    have hif : i ∈ Free := Finset.mem_compl.mpr hi
    simp [φ, extend, hi, hif]
  have hφ_inj : Function.Injective φ := by
    intro a₁ a₂ heq
    funext ⟨i, hi⟩
    have hnot : i ∉ Q.elimSet := Finset.mem_compl.mp hi
    have h1 := congrFun heq i
    simpa [φ, hnot] using h1
  have hφ_img : Finset.univ.image φ = Q.variety := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, TriangularQuadSystem.variety,
      Finset.mem_filter]
    constructor
    · rintro ⟨a, rfl⟩ j hj
      change (if hi : j ∈ Q.elimSet then (Q.eqs j hi).eval (extend a) else a ⟨j, Finset.mem_compl.mpr hi⟩) =
        (Q.eqs j hj).eval (φ a)
      simp only [hj, ↓reduceDIte]
      exact Q.eq_eval_dependsOn_free j hj (fun i hi => (hφ_free a i hi).symm)
    · intro hx
      refine ⟨fun ⟨i, _⟩ => x i, ?_⟩
      funext i
      by_cases hi : i ∈ Q.elimSet
      · simp only [φ, hi, ↓reduceDIte]
        rw [hx i hi]
        exact Q.eq_eval_dependsOn_free i hi fun k hk => by
          have hkf : k ∈ Free := Finset.mem_compl.mpr hk
          simp [extend, hkf]
      · simp [φ, hi]
  rw [← hφ_img, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_bool]
  have hfree_card : Free.card = n - S := by
    have h1 : Free.card = Fintype.card (Fin n) - Q.elimSet.card := Finset.card_compl Q.elimSet
    rw [h1, Fintype.card_fin, Q.hcard]
  rw [hfree_card]

/-- `Q.variety` is cut out by exactly `S` degree-`≤ 2` polynomials on `Fin n → Bool`. -/
theorem triangularQuadSystem_variety_eq_quadZeroSet {n S : ℕ} (Q : TriangularQuadSystem n S) :
    ∃ qs : Fin S → QuadPoly n,
      Q.variety = Finset.univ.filter fun x => ∀ k : Fin S, (qs k).eval x = false := by
  let e : Fin S ≃ { j // j ∈ Q.elimSet } := (Q.elimSet.equivFinOfCardEq Q.hcard).symm
  refine ⟨fun k => (QuadPoly.ofAffine false {(e k).1}).add (Q.eqs (e k).1 (e k).2), ?_⟩
  ext x
  simp only [TriangularQuadSystem.variety, Finset.mem_filter, Finset.mem_univ, true_and]
  have hiff : ∀ k : Fin S,
      ((QuadPoly.ofAffine false {(e k).1}).add (Q.eqs (e k).1 (e k).2)).eval x = false ↔
        x (e k).1 = (Q.eqs (e k).1 (e k).2).eval x := by
    intro k
    rw [QuadPoly.eval_add]
    have h1 : (QuadPoly.ofAffine false {(e k).1}).eval x = x (e k).1 := by
      unfold QuadPoly.eval
      rw [QuadPoly.evalZ2_ofAffine, Finset.sum_singleton]
      have h0 : boolToZ2 false = 0 := rfl
      rw [h0, zero_add, z2ToBool_boolToZ2]
    rw [h1]
    cases x (e k).1 <;> cases (Q.eqs (e k).1 (e k).2).eval x <;> decide
  simp_rw [hiff]
  constructor
  · intro h k; exact h (e k).1 (e k).2
  · intro h j hj
    have hk := h (e.symm ⟨j, hj⟩)
    simpa using hk

/-- Empty triangular quadratic system (`S = 0`, `variety = univ`). -/
def TriangularQuadSystem.empty (n : ℕ) : TriangularQuadSystem n 0 where
  elimSet := ∅
  rhsSet := ∅
  hcard := by simp
  hdisj := by simp
  eqs := fun _ hj => absurd hj (Finset.notMem_empty _)
  hlin_free := fun _ hj => absurd hj (Finset.notMem_empty _)
  hquad_rq := fun _ hj => absurd hj (Finset.notMem_empty _)

theorem TriangularQuadSystem.variety_empty (n : ℕ) :
    (TriangularQuadSystem.empty n).variety = Finset.univ := by
  ext x; simp [TriangularQuadSystem.variety, TriangularQuadSystem.empty]

/-- Step constructor 1: `const(v := a)` (`ΔS = 1`, `rhsSet' = rhsSet.erase v`). -/
noncomputable def TriangularQuadSystem.addConst {n S : ℕ} (Q : TriangularQuadSystem n S)
    (v : Fin n) (hv : v ∉ Q.elimSet) (a : Bool) : TriangularQuadSystem n (S + 1) where
  elimSet := insert v Q.elimSet
  rhsSet := Q.rhsSet.erase v
  hcard := by rw [Finset.card_insert_of_notMem hv, Q.hcard]
  hdisj := by
    rw [Finset.disjoint_left]
    intro i hi hir
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact (Finset.mem_erase.mp hir).1 rfl
    · exact Finset.disjoint_left.mp Q.hdisj hi' (Finset.mem_of_mem_erase hir)
  eqs := fun j hj =>
    if hje : j ∈ Q.elimSet then (Q.eqs j hje).substLin v a ∅
    else QuadPoly.ofConst a
  hlin_free := by
    intro j hj
    split_ifs with hje
    · refine QuadPoly.substLin_lin_subset (Q.eqs j hje) v a ∅ (insert v Q.elimSet)ᶜ ?_
        (Finset.empty_subset _) ?_
      · intro i hi
        have h1 := Finset.mem_erase.mp hi
        have h2 := Finset.mem_compl.mp (Q.hlin_free j hje h1.2)
        exact Finset.mem_compl.mpr (by simp [Finset.mem_insert, h1.1, h2])
      · intro uv huv
        have hrq := Q.hquad_rq j hje uv huv
        constructor
        · intro _ hne
          have h2 := Finset.mem_compl.mp (Q.rhsSet_subset_compl hrq.2)
          exact Finset.mem_compl.mpr (by simp [Finset.mem_insert, hne, h2])
        · intro _ hne
          have h2 := Finset.mem_compl.mp (Q.rhsSet_subset_compl hrq.1)
          exact Finset.mem_compl.mpr (by simp [Finset.mem_insert, hne, h2])
    · simp [QuadPoly.ofConst]
  hquad_rq := by
    intro j hj
    split_ifs with hje
    · refine QuadPoly.substLin_quad_prop (Q.eqs j hje) v a ∅ (Q.rhsSet.erase v)
        (Finset.empty_subset _) ?_
      intro uv huv
      have hrq := Q.hquad_rq j hje uv huv
      exact ⟨fun h1 => Finset.mem_erase.mpr ⟨h1, hrq.1⟩,
             fun h2 => Finset.mem_erase.mpr ⟨h2, hrq.2⟩⟩
    · intro uv huv; simp [QuadPoly.ofConst] at huv

theorem TriangularQuadSystem.variety_addConst_subset {n S : ℕ} (Q : TriangularQuadSystem n S)
    (v : Fin n) (hv : v ∉ Q.elimSet) (a : Bool) {x : Fin n → Bool}
    (hx : x ∈ (Q.addConst v hv a).variety) :
    x ∈ Q.variety ∧ x v = a := by
  have hx' := (Finset.mem_filter.mp hx).2
  have hxv : x v = a := by
    have h1 := hx' v (Finset.mem_insert_self v Q.elimSet)
    simpa [TriangularQuadSystem.addConst, hv] using h1
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, hxv⟩
  have h1 := hx' j (Finset.mem_insert_of_mem hj)
  simp only [TriangularQuadSystem.addConst, hj, ↓reduceDIte, QuadPoly.eval,
    QuadPoly.evalZ2_substLin, Finset.sum_empty, add_zero, z2ToBool_boolToZ2] at h1
  have hupd : Function.update x v a = x := by
    funext i; by_cases hi : i = v
    · subst hi; simp [hxv]
    · simp [hi]
  rw [hupd] at h1
  exact h1

/-- Step constructor 2a: `aff(v := c + ∑ L)` for unmarked `v ∉ Q.rhsSet` (`ΔS = 1`, `rhsSet' = rhsSet`). -/
def TriangularQuadSystem.addAffFree {n S : ℕ} (Q : TriangularQuadSystem n S)
    (v : Fin n) (hv : v ∉ Q.elimSet) (hvr : v ∉ Q.rhsSet)
    (c : Bool) (L : Finset (Fin n)) (hL : L ⊆ (insert v Q.elimSet)ᶜ) :
    TriangularQuadSystem n (S + 1) where
  elimSet := insert v Q.elimSet
  rhsSet := Q.rhsSet
  hcard := by rw [Finset.card_insert_of_notMem hv, Q.hcard]
  hdisj := by
    rw [Finset.disjoint_left]
    intro i hi hir
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hvr hir
    · exact Finset.disjoint_left.mp Q.hdisj hi' hir
  eqs := fun j hj =>
    if hje : j ∈ Q.elimSet then (Q.eqs j hje).substUnmarked v (QuadPoly.ofAffine c L)
    else QuadPoly.ofAffine c L
  hlin_free := by
    intro j hj
    split_ifs with hje
    · refine QuadPoly.substUnmarked_lin_subset (Q.eqs j hje) v (QuadPoly.ofAffine c L)
        (insert v Q.elimSet)ᶜ ?_ hL
      intro i hi
      have h1 := Finset.mem_erase.mp hi
      have h2 := Finset.mem_compl.mp (Q.hlin_free j hje h1.2)
      exact Finset.mem_compl.mpr (by simp [Finset.mem_insert, h1.1, h2])
    · exact hL
  hquad_rq := by
    intro j hj
    split_ifs with hje
    · exact QuadPoly.substUnmarked_quad_prop (Q.eqs j hje) v (QuadPoly.ofAffine c L)
        (fun uv => uv.1 ∈ Q.rhsSet ∧ uv.2 ∈ Q.rhsSet) (Q.hquad_rq j hje)
        (by simp [QuadPoly.ofAffine])
    · intro uv huv; simp [QuadPoly.ofAffine] at huv

theorem TriangularQuadSystem.variety_addAffFree_subset {n S : ℕ} (Q : TriangularQuadSystem n S)
    (v : Fin n) (hv : v ∉ Q.elimSet) (hvr : v ∉ Q.rhsSet)
    (c : Bool) (L : Finset (Fin n)) (hL : L ⊆ (insert v Q.elimSet)ᶜ)
    {x : Fin n → Bool} (hx : x ∈ (Q.addAffFree v hv hvr c L hL).variety) :
    x ∈ Q.variety ∧ x v = (QuadPoly.ofAffine c L).eval x := by
  have hx' := (Finset.mem_filter.mp hx).2
  have hxv : x v = (QuadPoly.ofAffine c L).eval x := by
    have h1 := hx' v (Finset.mem_insert_self v Q.elimSet)
    simpa [TriangularQuadSystem.addAffFree, hv] using h1
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, hxv⟩
  have h1 := hx' j (Finset.mem_insert_of_mem hj)
  have hnotq : ∀ uv ∈ (Q.eqs j hj).quad, uv.1 ≠ v ∧ uv.2 ≠ v := fun uv huv => by
    have hr := Q.hquad_rq j hj uv huv
    exact ⟨fun h => hvr (h ▸ hr.1), fun h => hvr (h ▸ hr.2)⟩
  simp only [TriangularQuadSystem.addAffFree, hj, ↓reduceDIte] at h1
  rw [QuadPoly.eval, QuadPoly.evalZ2_substUnmarked _ v _ hnotq] at h1
  have hupd : Function.update x v ((QuadPoly.ofAffine c L).eval x) = x := by
    funext i; by_cases hi : i = v
    · subst hi; simp [hxv]
    · simp [hi]
  rw [hupd] at h1
  exact h1

/-- Step constructor 2b: `aff(v := c + ∑ L)` when `v ∈ Q.rhsSet` and `L ⊆ Q.rhsSet.erase v`
(`ΔS = 1`, `rhsSet' = rhsSet.erase v` — shrinks `R(Q)` by `1`!). -/
noncomputable def TriangularQuadSystem.addAffRQ {n S : ℕ} (Q : TriangularQuadSystem n S)
    (v : Fin n) (hv : v ∉ Q.elimSet)
    (c : Bool) (L : Finset (Fin n)) (hL : L ⊆ Q.rhsSet.erase v) :
    TriangularQuadSystem n (S + 1) where
  elimSet := insert v Q.elimSet
  rhsSet := Q.rhsSet.erase v
  hcard := by rw [Finset.card_insert_of_notMem hv, Q.hcard]
  hdisj := by
    rw [Finset.disjoint_left]
    intro i hi hir
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact (Finset.mem_erase.mp hir).1 rfl
    · exact Finset.disjoint_left.mp Q.hdisj hi' (Finset.mem_of_mem_erase hir)
  eqs := fun j hj =>
    if hje : j ∈ Q.elimSet then (Q.eqs j hje).substLin v c L
    else QuadPoly.ofAffine c L
  hlin_free := by
    have hLfree : L ⊆ (insert v Q.elimSet)ᶜ := by
      intro i hi
      have h1 := Finset.mem_erase.mp (hL hi)
      have h2 := Finset.mem_compl.mp (Q.rhsSet_subset_compl h1.2)
      exact Finset.mem_compl.mpr (by simp [Finset.mem_insert, h1.1, h2])
    intro j hj
    split_ifs with hje
    · refine QuadPoly.substLin_lin_subset (Q.eqs j hje) v c L (insert v Q.elimSet)ᶜ ?_ hLfree ?_
      · intro i hi
        have h1 := Finset.mem_erase.mp hi
        have h2 := Finset.mem_compl.mp (Q.hlin_free j hje h1.2)
        exact Finset.mem_compl.mpr (by simp [Finset.mem_insert, h1.1, h2])
      · intro uv huv
        have hrq := Q.hquad_rq j hje uv huv
        constructor
        · intro _ hne
          have h2 := Finset.mem_compl.mp (Q.rhsSet_subset_compl hrq.2)
          exact Finset.mem_compl.mpr (by simp [Finset.mem_insert, hne, h2])
        · intro _ hne
          have h2 := Finset.mem_compl.mp (Q.rhsSet_subset_compl hrq.1)
          exact Finset.mem_compl.mpr (by simp [Finset.mem_insert, hne, h2])
    · exact hLfree
  hquad_rq := by
    intro j hj
    split_ifs with hje
    · refine QuadPoly.substLin_quad_prop (Q.eqs j hje) v c L (Q.rhsSet.erase v) hL ?_
      intro uv huv
      have hrq := Q.hquad_rq j hje uv huv
      exact ⟨fun h1 => Finset.mem_erase.mpr ⟨h1, hrq.1⟩,
             fun h2 => Finset.mem_erase.mpr ⟨h2, hrq.2⟩⟩
    · intro uv huv; simp [QuadPoly.ofAffine] at huv

theorem TriangularQuadSystem.variety_addAffRQ_subset {n S : ℕ} (Q : TriangularQuadSystem n S)
    (v : Fin n) (hv : v ∉ Q.elimSet)
    (c : Bool) (L : Finset (Fin n)) (hL : L ⊆ Q.rhsSet.erase v)
    {x : Fin n → Bool} (hx : x ∈ (Q.addAffRQ v hv c L hL).variety) :
    x ∈ Q.variety ∧ x v = (QuadPoly.ofAffine c L).eval x := by
  have hx' := (Finset.mem_filter.mp hx).2
  have hxv : x v = (QuadPoly.ofAffine c L).eval x := by
    have h1 := hx' v (Finset.mem_insert_self v Q.elimSet)
    simpa [TriangularQuadSystem.addAffRQ, hv] using h1
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, hxv⟩
  have h1 := hx' j (Finset.mem_insert_of_mem hj)
  simp only [TriangularQuadSystem.addAffRQ, hj, ↓reduceDIte, QuadPoly.eval,
    QuadPoly.evalZ2_substLin] at h1
  have hupd : Function.update x v (z2ToBool (boolToZ2 c + ∑ i ∈ L, boolToZ2 (x i))) = x := by
    funext i; by_cases hi : i = v
    · subst hi; simpa [QuadPoly.eval, QuadPoly.evalZ2_ofAffine] using hxv.symm
    · simp [hi]
  rw [hupd] at h1
  exact h1

/-- Step constructor 3: `quad(z := q)` for unmarked `z ∉ Q.rhsSet` (`ΔS = 1`, `rhsSet' = rhsSet ∪ {a, b}`). -/
def TriangularQuadSystem.addQuad {n S : ℕ} (Q : TriangularQuadSystem n S)
    (z : Fin n) (hz : z ∉ Q.elimSet) (hzr : z ∉ Q.rhsSet)
    (a b : Fin n) (ha : a ∉ insert z Q.elimSet) (hb : b ∉ insert z Q.elimSet)
    (q : QuadPoly n)
    (hqlin : q.lin ⊆ (insert z Q.elimSet)ᶜ)
    (hqquad : ∀ uv ∈ q.quad, uv.1 ∈ ({a, b} : Finset (Fin n)) ∧ uv.2 ∈ ({a, b} : Finset (Fin n))) :
    TriangularQuadSystem n (S + 1) where
  elimSet := insert z Q.elimSet
  rhsSet := Q.rhsSet ∪ {a, b}
  hcard := by rw [Finset.card_insert_of_notMem hz, Q.hcard]
  hdisj := by
    rw [Finset.disjoint_left]
    intro i hi hir
    rcases Finset.mem_union.mp hir with hr | hab
    · rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hzr hr
      · exact Finset.disjoint_left.mp Q.hdisj hi' hr
    · rcases Finset.mem_insert.mp hab with rfl | hb'
      · exact ha hi
      · rw [Finset.mem_singleton.mp hb'] at hi; exact hb hi
  eqs := fun j hj =>
    if hje : j ∈ Q.elimSet then (Q.eqs j hje).substUnmarked z q
    else q
  hlin_free := by
    intro j hj
    split_ifs with hje
    · refine QuadPoly.substUnmarked_lin_subset (Q.eqs j hje) z q (insert z Q.elimSet)ᶜ ?_ hqlin
      intro i hi
      have h1 := Finset.mem_erase.mp hi
      have h2 := Finset.mem_compl.mp (Q.hlin_free j hje h1.2)
      exact Finset.mem_compl.mpr (by simp [Finset.mem_insert, h1.1, h2])
    · exact hqlin
  hquad_rq := by
    intro j hj
    split_ifs with hje
    · refine QuadPoly.substUnmarked_quad_prop (Q.eqs j hje) z q
        (fun uv => uv.1 ∈ Q.rhsSet ∪ {a, b} ∧ uv.2 ∈ Q.rhsSet ∪ {a, b}) ?_ ?_
      · intro uv huv
        have hr := Q.hquad_rq j hje uv huv
        exact ⟨Finset.mem_union_left _ hr.1, Finset.mem_union_left _ hr.2⟩
      · intro uv huv
        have hq := hqquad uv huv
        exact ⟨Finset.mem_union_right _ hq.1, Finset.mem_union_right _ hq.2⟩
    · intro uv huv
      have hq := hqquad uv huv
      exact ⟨Finset.mem_union_right _ hq.1, Finset.mem_union_right _ hq.2⟩

theorem TriangularQuadSystem.variety_addQuad_subset {n S : ℕ} (Q : TriangularQuadSystem n S)
    (z : Fin n) (hz : z ∉ Q.elimSet) (hzr : z ∉ Q.rhsSet)
    (a b : Fin n) (ha : a ∉ insert z Q.elimSet) (hb : b ∉ insert z Q.elimSet)
    (q : QuadPoly n)
    (hqlin : q.lin ⊆ (insert z Q.elimSet)ᶜ)
    (hqquad : ∀ uv ∈ q.quad, uv.1 ∈ ({a, b} : Finset (Fin n)) ∧ uv.2 ∈ ({a, b} : Finset (Fin n)))
    {x : Fin n → Bool}
    (hx : x ∈ (Q.addQuad z hz hzr a b ha hb q hqlin hqquad).variety) :
    x ∈ Q.variety ∧ x z = q.eval x := by
  have hx' := (Finset.mem_filter.mp hx).2
  have hxz : x z = q.eval x := by
    have h1 := hx' z (Finset.mem_insert_self z Q.elimSet)
    simpa [TriangularQuadSystem.addQuad, hz] using h1
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, hxz⟩
  have h1 := hx' j (Finset.mem_insert_of_mem hj)
  have hnotq : ∀ uv ∈ (Q.eqs j hj).quad, uv.1 ≠ z ∧ uv.2 ≠ z := fun uv huv => by
    have hr := Q.hquad_rq j hj uv huv
    exact ⟨fun h => hzr (h ▸ hr.1), fun h => hzr (h ▸ hr.2)⟩
  simp only [TriangularQuadSystem.addQuad, hj, ↓reduceDIte] at h1
  rw [QuadPoly.eval, QuadPoly.evalZ2_substUnmarked _ z _ hnotq] at h1
  have hupd : Function.update x z (q.eval x) = x := by
    funext i; by_cases hi : i = z
    · subst hi; simp [hxz]
    · simp [hi]
  rw [hupd] at h1
  exact h1

/-- Single-coordinate affine involution `x ↦ update x y (x y ^^ c ^^ ∑_{L} x_k)` (where `y ∉ L`),
used by both Rule `N4` (`|U| = 1`) and iterated over `U` by Paul's Rule `N6`! -/
def affSingleInv {n : ℕ} (y : Fin n) (c : Bool) (L : Finset (Fin n)) (x : Fin n → Bool) :
    Fin n → Bool :=
  Function.update x y (z2ToBool (boolToZ2 (x y) + boolToZ2 c + ∑ k ∈ L, boolToZ2 (x k)))

theorem affSingleInv_involutive {n : ℕ} (y : Fin n) (c : Bool) (L : Finset (Fin n))
    (hyL : y ∉ L) (x : Fin n → Bool) :
    affSingleInv y c L (affSingleInv y c L x) = x := by
  funext i
  by_cases hi : i = y
  · rw [hi]
    unfold affSingleInv
    have hsum : (∑ k ∈ L, boolToZ2 (Function.update x y
        (z2ToBool (boolToZ2 (x y) + boolToZ2 c + ∑ k ∈ L, boolToZ2 (x k))) k)) =
        ∑ k ∈ L, boolToZ2 (x k) :=
      Finset.sum_congr rfl fun k hk => by
        have hne : k ≠ y := fun h => hyL (h ▸ hk)
        rw [Function.update_of_ne hne]
    simp only [Function.update_self, boolToZ2_z2ToBool, hsum]
    have hcancel :
        boolToZ2 (x y) + boolToZ2 c + (∑ k ∈ L, boolToZ2 (x k)) + boolToZ2 c +
          (∑ k ∈ L, boolToZ2 (x k)) = boolToZ2 (x y) := by
      have h1 : boolToZ2 c + boolToZ2 c = 0 := z2_add_self _
      have h2 : (∑ k ∈ L, boolToZ2 (x k)) + (∑ k ∈ L, boolToZ2 (x k)) = 0 := z2_add_self _
      calc boolToZ2 (x y) + boolToZ2 c + (∑ k ∈ L, boolToZ2 (x k)) + boolToZ2 c +
              (∑ k ∈ L, boolToZ2 (x k))
          = boolToZ2 (x y) + (boolToZ2 c + boolToZ2 c) +
              ((∑ k ∈ L, boolToZ2 (x k)) + (∑ k ∈ L, boolToZ2 (x k))) := by abel
        _ = boolToZ2 (x y) := by rw [h1, h2, add_zero, add_zero]
    rw [hcancel, z2ToBool_boolToZ2]
  · simp [affSingleInv, hi]

/-- Transform `Q : TriangularQuadSystem n S` under `affSingleInv y c L` for an unmarked free
variable `y ∉ Q.elimSet ∪ Q.rhsSet` (`L ⊆ Q.elimSetᶜ`, `y ∉ L`).
Keeps `elimSet`, `rhsSet`, and `S` 100% UNCHANGED! -/
def TriangularQuadSystem.substSingleInv {n S : ℕ} (Q : TriangularQuadSystem n S)
    (y : Fin n) (hy : y ∉ Q.elimSet) (hyr : y ∉ Q.rhsSet)
    (c : Bool) (L : Finset (Fin n)) (hL : L ⊆ Q.elimSetᶜ) :
    TriangularQuadSystem n S where
  elimSet := Q.elimSet
  rhsSet := Q.rhsSet
  hcard := Q.hcard
  hdisj := Q.hdisj
  eqs := fun j hj => (Q.eqs j hj).substUnmarked y (QuadPoly.ofAffine c (insert y L))
  hlin_free := by
    intro j hj
    refine QuadPoly.substUnmarked_lin_subset (Q.eqs j hj) y _ Q.elimSetᶜ
      ((Finset.erase_subset y _).trans (Q.hlin_free j hj)) ?_
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact Finset.mem_compl.mpr hy
    · exact hL hi'
  hquad_rq := fun j hj =>
    QuadPoly.substUnmarked_quad_prop (Q.eqs j hj) y _
      (fun uv => uv.1 ∈ Q.rhsSet ∧ uv.2 ∈ Q.rhsSet) (Q.hquad_rq j hj)
      (by simp [QuadPoly.ofAffine])

theorem TriangularQuadSystem.mem_variety_substSingleInv {n S : ℕ} (Q : TriangularQuadSystem n S)
    (y : Fin n) (hy : y ∉ Q.elimSet) (hyr : y ∉ Q.rhsSet)
    (c : Bool) (L : Finset (Fin n)) (hL : L ⊆ Q.elimSetᶜ) (hyL : y ∉ L) (x : Fin n → Bool) :
    x ∈ (Q.substSingleInv y hy hyr c L hL).variety ↔ affSingleInv y c L x ∈ Q.variety := by
  have heq : (QuadPoly.ofAffine c (insert y L)).eval x =
      z2ToBool (boolToZ2 (x y) + boolToZ2 c + ∑ k ∈ L, boolToZ2 (x k)) := by
    unfold QuadPoly.eval
    rw [QuadPoly.evalZ2_ofAffine, Finset.sum_insert hyL]
    congr 1; ring
  unfold TriangularQuadSystem.variety
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, TriangularQuadSystem.substSingleInv]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have hjne : j ≠ y := fun h => hy (h ▸ hj)
  have hnotq : ∀ uv ∈ (Q.eqs j hj).quad, uv.1 ≠ y ∧ uv.2 ≠ y := fun uv huv => by
    have hr := Q.hquad_rq j hj uv huv
    exact ⟨fun h => hyr (h ▸ hr.1), fun h => hyr (h ▸ hr.2)⟩
  have hxy : affSingleInv y c L x j = x j := by simp [affSingleInv, hjne]
  rw [hxy, QuadPoly.eval, QuadPoly.eval, QuadPoly.evalZ2_substUnmarked _ y _ hnotq, heq]
  rfl

/-- Multi-coordinate XOR involution for Paul's Rule `N6`:
`x ↦ (i ↦ if i ∈ U then xor (x i) (x z) else x i)` where `z ∉ U`. -/
def affXorSetInv {n : ℕ} (U : Finset (Fin n)) (z : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ U then xor (x i) (x z) else x i

theorem affXorSetInv_involutive {n : ℕ} (U : Finset (Fin n)) (z : Fin n) (hzU : z ∉ U)
    (x : Fin n → Bool) :
    affXorSetInv U z (affXorSetInv U z x) = x := by
  funext i
  unfold affXorSetInv
  by_cases hi : i ∈ U
  · simp only [hi, hzU, ↓reduceIte]
    cases x i <;> cases x z <;> rfl
  · simp [hi]

/-- Transform `Q : TriangularQuadSystem n S` under Paul's `N6` bijection `affXorSetInv U z`
(when `U ⊆ Q.elimSetᶜ \ Q.rhsSet` and `z ∉ U ∪ Q.elimSet ∪ Q.rhsSet`).
Keeps `elimSet`, `rhsSet`, and `S` 100% UNCHANGED! -/
def TriangularQuadSystem.substXorSetInv {n S : ℕ} (Q : TriangularQuadSystem n S)
    (U : Finset (Fin n)) (_hU_free : Disjoint U Q.elimSet) (_hU_rq : Disjoint U Q.rhsSet)
    (z : Fin n) (hz_free : z ∉ Q.elimSet) :
    TriangularQuadSystem n S where
  elimSet := Q.elimSet
  rhsSet := Q.rhsSet
  hcard := Q.hcard
  hdisj := Q.hdisj
  eqs := fun j hj =>
    let p := Q.eqs j hj
    let cnt := (p.lin ∩ U).card
    if cnt % 2 = 1 then p.add (QuadPoly.ofAffine false {z}) else p
  hlin_free := by
    intro j hj
    dsimp only
    split_ifs with hodd
    · intro i hi
      rcases Finset.mem_symmDiff.mp hi with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Q.hlin_free j hj h1
      · simp only [QuadPoly.ofAffine, Finset.mem_singleton] at h2
        subst h2; exact Finset.mem_compl.mpr hz_free
    · exact Q.hlin_free j hj
  hquad_rq := by
    intro j hj
    dsimp only
    split_ifs with hodd
    · intro uv huv
      rcases Finset.mem_symmDiff.mp huv with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Q.hquad_rq j hj uv h1
      · simp [QuadPoly.ofAffine] at h2
    · exact Q.hquad_rq j hj

private theorem z2_sum_const_one {α : Type*} (s : Finset α) (a : ZMod 2) :
    (∑ _i ∈ s, a) = if s.card % 2 = 1 then a else 0 := by
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcast : (s.card : ZMod 2) = if s.card % 2 = 1 then 1 else 0 := by
    have hmod : s.card % 2 = 0 ∨ s.card % 2 = 1 := Nat.mod_two_eq_zero_or_one s.card
    rw [← ZMod.natCast_mod s.card 2]
    rcases hmod with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  rw [hcast]
  split_ifs <;> simp

theorem TriangularQuadSystem.mem_variety_substXorSetInv {n S : ℕ} (Q : TriangularQuadSystem n S)
    (U : Finset (Fin n)) (hU_free : Disjoint U Q.elimSet) (hU_rq : Disjoint U Q.rhsSet)
    (z : Fin n) (hz_free : z ∉ Q.elimSet) (x : Fin n → Bool) :
    x ∈ (Q.substXorSetInv U hU_free hU_rq z hz_free).variety ↔
      affXorSetInv U z x ∈ Q.variety := by
  unfold TriangularQuadSystem.variety
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, TriangularQuadSystem.substXorSetInv]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have hjU : j ∉ U := Finset.disjoint_right.mp hU_free hj
  have hxj : affXorSetInv U z x j = x j := by simp [affXorSetInv, hjU]
  rw [hxj]
  suffices hval :
      (if ((Q.eqs j hj).lin ∩ U).card % 2 = 1 then
        (Q.eqs j hj).add (QuadPoly.ofAffine false {z})
      else Q.eqs j hj).evalZ2 x = (Q.eqs j hj).evalZ2 (affXorSetInv U z x) by
    unfold QuadPoly.eval; rw [hval]
  have hquad :
      (∑ uv ∈ (Q.eqs j hj).quad,
        boolToZ2 (affXorSetInv U z x uv.1) * boolToZ2 (affXorSetInv U z x uv.2)) =
      ∑ uv ∈ (Q.eqs j hj).quad, boolToZ2 (x uv.1) * boolToZ2 (x uv.2) := by
    refine Finset.sum_congr rfl fun uv huv => ?_
    have hr := Q.hquad_rq j hj uv huv
    have h1 : uv.1 ∉ U := Finset.disjoint_right.mp hU_rq hr.1
    have h2 : uv.2 ∉ U := Finset.disjoint_right.mp hU_rq hr.2
    simp [affXorSetInv, h1, h2]
  have hlin :
      (∑ i ∈ (Q.eqs j hj).lin, boolToZ2 (affXorSetInv U z x i)) =
      (∑ i ∈ (Q.eqs j hj).lin, boolToZ2 (x i)) +
        if ((Q.eqs j hj).lin ∩ U).card % 2 = 1 then boolToZ2 (x z) else 0 := by
    have hsplit : (∑ i ∈ (Q.eqs j hj).lin, boolToZ2 (affXorSetInv U z x i)) =
        ∑ i ∈ (Q.eqs j hj).lin,
          (boolToZ2 (x i) + if i ∈ U then boolToZ2 (x z) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold affXorSetInv
      split_ifs
      · exact boolToZ2_xor (x i) (x z)
      · rw [add_zero]
    rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter]
    have hfilt : (Q.eqs j hj).lin.filter (fun i => i ∈ U) = (Q.eqs j hj).lin ∩ U := by
      ext i; simp [Finset.mem_inter]
    rw [hfilt, z2_sum_const_one]
  split_ifs with hodd
  · rw [QuadPoly.evalZ2_add, QuadPoly.evalZ2_ofAffine, Finset.sum_singleton]
    unfold QuadPoly.evalZ2
    rw [hlin, hquad]
    simp only [hodd, ↓reduceIte]
    have h0 : boolToZ2 false = 0 := rfl
    rw [h0, zero_add]; ring
  · unfold QuadPoly.evalZ2
    rw [hlin, hquad]
    simp only [hodd, ↓reduceIte, add_zero]

/-! ### 1.3 `(n, s, 2^d)`-Quadratic Dispersers, Invariance, Affine Disperser Implication, & Existence -/

/-- **`(n, s, 2^d)`-Quadratic Disperser:**
`f : (Fin n → Bool) → Bool` is non-constant on EVERY variety cut out by `m ≤ s` degree-`≤ 2`
Boolean polynomials over `𝔽_2^n` of cardinality at least `2 ^ d`. -/
def IsQuadraticDisperser {n : ℕ} (f : (Fin n → Bool) → Bool) (s d : ℕ) : Prop :=
  ∀ (m : ℕ), m ≤ s → ∀ (qs : Fin m → QuadPoly n),
    let V : Finset (Fin n → Bool) := Finset.univ.filter fun x => ∀ j, (qs j).eval x = false
    2 ^ d ≤ V.card → ∃ x ∈ V, ∃ y ∈ V, f x ≠ f y

/-- Every `(n, s, 2^d)`-quadratic disperser is non-constant on every `TriangularQuadSystem n S`
with `S ≤ s` and `2 ^ d ≤ 2 ^ (n - S)`. -/
theorem IsQuadraticDisperser.nonconst_on_triangular {n s d S : ℕ}
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f s d)
    (Q : TriangularQuadSystem n S) (hSs : S ≤ s) (hd : d ≤ n - S) :
    ∃ x ∈ Q.variety, ∃ y ∈ Q.variety, f x ≠ f y := by
  obtain ⟨qs, hV⟩ := triangularQuadSystem_variety_eq_quadZeroSet Q
  have hcard : 2 ^ d ≤ (Finset.univ.filter fun x => ∀ j : Fin S, (qs j).eval x = false).card := by
    rw [← hV, triangularQuadSystem_card_variety]
    exact Nat.pow_le_pow_right (by decide) hd
  rw [hV]
  exact hf S hSs qs hcard

/-- General affine-involution invariance of `IsQuadraticDisperser`: if `T` is an affine involution
(`T (T x) = x`, coordinatewise affine `T x i = c i + ∑_{L i} x k`), then `f ∘ T` is still an
`(n, s, 2^d)`-quadratic disperser! -/
theorem IsQuadraticDisperser.comp_affineInvolution {n s d : ℕ}
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f s d)
    (c : Fin n → Bool) (L : Fin n → Finset (Fin n))
    (T : (Fin n → Bool) → (Fin n → Bool))
    (hTeval : ∀ x i, T x i = z2ToBool (boolToZ2 (c i) + ∑ k ∈ L i, boolToZ2 (x k)))
    (hTinv : ∀ x, T (T x) = x) :
    IsQuadraticDisperser (fun x => f (T x)) s d := by
  intro m hm qs V hcard
  let qs' : Fin m → QuadPoly n := fun j => (qs j).compAffine c L
  let V' : Finset (Fin n → Bool) := Finset.univ.filter fun x => ∀ j, (qs' j).eval x = false
  have hTinj : Function.Injective T := fun x y h => by rw [← hTinv x, ← hTinv y, h]
  have himg : V.image T = V' := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, V, V', qs']
    constructor
    · rintro ⟨x, hx, rfl⟩ j
      rw [QuadPoly.eval_compAffine]
      have hTtx : (fun i => z2ToBool (boolToZ2 (c i) + ∑ k ∈ L i, boolToZ2 (T x k))) = x := by
        funext i; rw [← hTeval (T x) i, hTinv x]
      rw [hTtx]
      exact hx j
    · intro hy
      refine ⟨T y, fun j => ?_, hTinv y⟩
      have hj := hy j
      rw [QuadPoly.eval_compAffine] at hj
      have hTy : (fun i => z2ToBool (boolToZ2 (c i) + ∑ k ∈ L i, boolToZ2 (y k))) = T y := by
        funext i; exact (hTeval y i).symm
      rw [hTy] at hj
      exact hj
  have hcard' : 2 ^ d ≤ V'.card := by
    rw [← himg, Finset.card_image_of_injective _ hTinj]
    exact hcard
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := hf m hm qs' hcard'
  have hy₁' : y₁ ∈ V.image T := himg.symm ▸ hy₁
  have hy₂' : y₂ ∈ V.image T := himg.symm ▸ hy₂
  rcases Finset.mem_image.mp hy₁' with ⟨x₁, hx₁, rfl⟩
  rcases Finset.mem_image.mp hy₂' with ⟨x₂, hx₂, rfl⟩
  exact ⟨x₁, hx₁, x₂, hx₂, hne⟩

/-- Specialization of affine-involution invariance to `affSingleInv` (for Rule `N4`). -/
theorem IsQuadraticDisperser.comp_affSingleInv {n s d : ℕ}
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f s d)
    (y : Fin n) (c : Bool) (L : Finset (Fin n)) (hyL : y ∉ L) :
    IsQuadraticDisperser (fun x => f (affSingleInv y c L x)) s d := by
  refine hf.comp_affineInvolution
    (fun i => if i = y then c else false)
    (fun i => if i = y then insert y L else {i})
    (affSingleInv y c L) ?_ (affSingleInv_involutive y c L hyL)
  intro x i
  by_cases hi : i = y
  · subst hi
    simp only [affSingleInv, Function.update_self, ↓reduceIte, Finset.sum_insert hyL]
    congr 1; ring
  · simp only [affSingleInv, Function.update_of_ne hi, hi, ↓reduceIte, Finset.sum_singleton]
    have h0 : boolToZ2 false = 0 := rfl
    rw [h0, zero_add, z2ToBool_boolToZ2]

/-- Specialization of affine-involution invariance to `affXorSetInv` (for Paul's Rule `N6`). -/
theorem IsQuadraticDisperser.comp_affXorSetInv {n s d : ℕ}
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f s d)
    (U : Finset (Fin n)) (z : Fin n) (hzU : z ∉ U) :
    IsQuadraticDisperser (fun x => f (affXorSetInv U z x)) s d := by
  refine hf.comp_affineInvolution
    (fun _ => false)
    (fun i => if i ∈ U then {i, z} else {i})
    (affXorSetInv U z) ?_ (affXorSetInv_involutive U z hzU)
  intro x i
  have h0 : boolToZ2 false = 0 := rfl
  by_cases hi : i ∈ U
  · have hiz : i ≠ z := fun h => hzU (h ▸ hi)
    simp only [affXorSetInv, hi, ↓reduceIte, h0, zero_add,
      Finset.sum_pair hiz, ← boolToZ2_xor, z2ToBool_boolToZ2]
  · simp only [affXorSetInv, hi, ↓reduceIte, h0, zero_add, Finset.sum_singleton,
      z2ToBool_boolToZ2]

/-- **Every `(n, n, 2^d)`-Quadratic Disperser is a `d`-Dimensional Affine Disperser:**
any affine subspace `x₀ + W` of dimension `≥ d` is cut out by `n - finrank W ≤ n` linear
equations and has cardinality `2 ^ (finrank W) ≥ 2 ^ d`. -/
theorem isAffineDisperser_of_isQuadraticDisperser {n d : ℕ}
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f n d) :
    IsAffineDisperser f d := by
  classical
  intro x₀ W hWd
  let QSpace := (Fin n → ZMod 2) ⧸ W
  let m : ℕ := Module.finrank (ZMod 2) QSpace
  have hm_le : m ≤ n := by
    have hsum := Submodule.finrank_quotient_add_finrank W
    have htop : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by
      rw [Module.finrank_pi]; simp
    rw [htop] at hsum
    change m + Module.finrank (ZMod 2) W = n at hsum
    omega
  let Bq := Module.finBasis (ZMod 2) QSpace
  let ℓ : Fin m → (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    fun j => (Bq.coord j).comp W.mkQ
  have hmem_W : ∀ v : Fin n → ZMod 2, v ∈ W ↔ ∀ j : Fin m, ℓ j v = 0 := by
    intro v
    rw [← Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hv j
      have hmk : W.mkQ v = 0 := hv
      simp [ℓ, hmk]
    · intro hall
      apply Bq.ext_elem
      intro j
      have h1 : (Bq.coord j) (Submodule.Quotient.mk v) = 0 := hall j
      simpa using h1
  let qs : Fin m → QuadPoly n := fun j =>
    QuadPoly.ofAffine (z2ToBool (ℓ j x₀))
      (Finset.univ.filter fun i : Fin n => ℓ j (Pi.single i 1) = 1)
  have hqs_eval : ∀ j (x : Fin n → Bool),
      (qs j).evalZ2 x = ℓ j (boolVecToZ2 x - x₀) := by
    intro j x
    simp only [qs, QuadPoly.evalZ2_ofAffine, boolToZ2_z2ToBool]
    have hdecomp : boolVecToZ2 x = ∑ i : Fin n, boolToZ2 (x i) • Pi.single i (1 : ZMod 2) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply, boolVecToZ2]
    have hlin : ℓ j (boolVecToZ2 x) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => ℓ j (Pi.single i 1) = 1), boolToZ2 (x i) := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      simp_rw [map_smul, smul_eq_mul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i : Fin n => ℓ j (Pi.single i 1) = 1)]
      have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ ℓ j (Pi.single i 1) = 1),
          boolToZ2 (x i) * ℓ j (Pi.single i 1)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : ℓ j (Pi.single i 1) ≠ 1 := (Finset.mem_filter.mp hi).2
        rcases z2_eq_zero_or_one (ℓ j (Pi.single i 1)) with h0 | h1
        · rw [h0, mul_zero]
        · exact absurd h1 hne
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2, mul_one]
    rw [map_sub, hlin]
    have hsub : ∀ a b : ZMod 2, a - b = b + a := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    exact (hsub _ _).symm
  let V : Finset (Fin n → Bool) := Finset.univ.filter fun x => ∀ j, (qs j).eval x = false
  have hV_iff : ∀ x : Fin n → Bool, x ∈ V ↔ inAff x₀ W x := by
    intro x
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, QuadPoly.eval,
      z2ToBool_eq_false_iff, hqs_eval, inAff, hmem_W]
  -- Cardinality of `V` equals `2 ^ (finrank W) ≥ 2 ^ d` via `Module.finBasis (ZMod 2) W`.
  let Bw := Module.finBasis (ZMod 2) W
  let φ : (Fin (Module.finrank (ZMod 2) W) → ZMod 2) → (Fin n → Bool) :=
    fun u => z2VecToBool (x₀ + ∑ k, u k • (Bw k : Fin n → ZMod 2))
  have hφ_inj : Function.Injective φ := by
    intro u₁ u₂ heq
    have h1 : x₀ + ∑ k, u₁ k • (Bw k : Fin n → ZMod 2) =
        x₀ + ∑ k, u₂ k • (Bw k : Fin n → ZMod 2) := by
      have := congrArg boolVecToZ2 heq
      simpa [φ] using this
    have h2 : ∑ k, (u₁ k - u₂ k) • (Bw k : W) = 0 := by
      apply Subtype.ext
      have hsub : ∑ k, u₁ k • (Bw k : Fin n → ZMod 2) =
          ∑ k, u₂ k • (Bw k : Fin n → ZMod 2) := add_left_cancel h1
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, sub_smul,
        Finset.sum_sub_distrib, hsub, sub_self]
    have hzero := Fintype.linearIndependent_iff.mp Bw.linearIndependent (fun k => u₁ k - u₂ k) h2
    funext k; exact sub_eq_zero.mp (hzero k)
  have hφ_img : Finset.univ.image φ = V := by
    ext x
    rw [hV_iff]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, rfl⟩
      unfold inAff
      simp only [φ, boolVecToZ2_z2VecToBool, add_sub_cancel_left]
      exact Submodule.sum_mem W fun k _ => W.smul_mem (u k) (Bw k).2
    · intro hx
      let w : W := ⟨boolVecToZ2 x - x₀, hx⟩
      refine ⟨fun k => Bw.repr w k, ?_⟩
      change z2VecToBool (x₀ + ∑ k, Bw.repr w k • (Bw k : Fin n → ZMod 2)) = x
      have hrepr : (∑ k, Bw.repr w k • (Bw k : Fin n → ZMod 2)) = boolVecToZ2 x - x₀ := by
        have h1 : (∑ k, Bw.repr w k • Bw k) = w := Bw.sum_repr w
        have h2 : ((∑ k, Bw.repr w k • Bw k : W) : Fin n → ZMod 2) = (w : Fin n → ZMod 2) :=
          congrArg Subtype.val h1
        rw [Submodule.coe_sum] at h2
        simpa [w] using h2
      rw [hrepr]
      have hadd : x₀ + (boolVecToZ2 x - x₀) = boolVecToZ2 x := by abel
      rw [hadd, z2VecToBool_boolVecToZ2]
  have hVcard : 2 ^ d ≤ V.card := by
    rw [← hφ_img, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, ZMod.card]
    exact Nat.pow_le_pow_right (by decide) hWd
  obtain ⟨x, hx, y, hy, hne⟩ := hf m hm_le qs hVcard
  exact ⟨x, y, (hV_iff x).mp hx, (hV_iff y).mp hy, hne⟩

/-- Canonical bit-tuple representation of `QuadPoly n`, having cardinality `2 ^ (n * n + n + 1)`. -/
private abbrev CanonQuadPoly (n : ℕ) : Type :=
  Bool × (Fin n → Bool) × (Fin n × Fin n → Bool)

private def CanonQuadPoly.toQuadPoly {n : ℕ} (p : CanonQuadPoly n) : QuadPoly n :=
  ⟨p.1, Finset.univ.filter (fun i => p.2.1 i = true),
    Finset.univ.filter (fun uv => p.2.2 uv = true)⟩

private def QuadPoly.toCanon {n : ℕ} (p : QuadPoly n) : CanonQuadPoly n :=
  (p.const, fun i => decide (i ∈ p.lin), fun uv => decide (uv ∈ p.quad))

private theorem QuadPoly.toCanon_eval {n : ℕ} (p : QuadPoly n) (x : Fin n → Bool) :
    p.toCanon.toQuadPoly.eval x = p.eval x := by
  simp [QuadPoly.toCanon, CanonQuadPoly.toQuadPoly]

/-- **Non-Vacuous Counting Existence of `(n, s, 2^d)`-Quadratic Dispersers (`exists_quadDisperser_of_budget`):**
Whenever `d ≤ n` and `s * (n * n + n + 1) + 1 < 2 ^ d` (in particular, for `s = n` and
`d = ⌈3 log₂ n⌉ + 2 = O(log n)`), there EXISTS a Boolean function `f : (Fin n → Bool) → Bool`
satisfying `IsQuadraticDisperser f s d`! -/
theorem exists_quadDisperser_of_budget {n s d : ℕ} (hdn : d ≤ n)
    (hbudget : s * (n * n + n + 1) + 1 < 2 ^ d) :
    ∃ f : (Fin n → Bool) → Bool, IsQuadraticDisperser f s d := by
  classical
  let quadVar (qs : Fin s → CanonQuadPoly n) : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x => ∀ j : Fin s, (qs j).toQuadPoly.eval x = false
  let isConstOn (A : Finset (Fin n → Bool)) (f : (Fin n → Bool) → Bool) : Prop :=
    ∃ c : Bool, ∀ x ∈ A, f x = c
  -- Step 1: For any set `A` with `2 ^ d ≤ A.card`, at most `2 * 2 ^ (2 ^ n - 2 ^ d)` functions are constant on `A`.
  have hbad_one : ∀ A : Finset (Fin n → Bool), 2 ^ d ≤ A.card →
      (Finset.univ.filter fun f : (Fin n → Bool) → Bool => isConstOn A f).card ≤
        2 * 2 ^ (2 ^ n - 2 ^ d) := by
    intro A hAcard
    let B : Finset (Fin n → Bool) := Aᶜ
    have hBcard : B.card ≤ 2 ^ n - 2 ^ d := by
      have h1 : B.card = Fintype.card (Fin n → Bool) - A.card := Finset.card_compl A
      rw [h1]; simp; omega
    have hpow_pos : 0 < 2 ^ d := Nat.pow_pos (by decide)
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    let emb : ((Fin n → Bool) → Bool) → Bool × ({ x // x ∈ B } → Bool) :=
      fun f => (f hAne.choose, fun x => f x.1)
    have hinj : Set.InjOn emb (Finset.univ.filter fun f => isConstOn A f) := by
      intro f₁ hf₁ f₂ hf₂ heq
      rcases (Finset.mem_filter.mp hf₁).2 with ⟨c₁, hc₁⟩
      rcases (Finset.mem_filter.mp hf₂).2 with ⟨c₂, hc₂⟩
      have hfst : f₁ hAne.choose = f₂ hAne.choose := congrArg Prod.fst heq
      have hc12 : c₁ = c₂ := by
        rw [← hc₁ _ hAne.choose_spec, ← hc₂ _ hAne.choose_spec, hfst]
      have hsnd := congrArg Prod.snd heq
      funext x
      by_cases hxA : x ∈ A
      · rw [hc₁ x hxA, hc₂ x hxA, hc12]
      · exact congrFun hsnd ⟨x, Finset.mem_compl.mpr hxA⟩
    calc (Finset.univ.filter fun f => isConstOn A f).card
        = ((Finset.univ.filter fun f => isConstOn A f).image emb).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Bool × ({ x // x ∈ B } → Bool))).card := Finset.card_le_univ _
      _ = 2 * 2 ^ B.card := by simp [Fintype.card_prod]
      _ ≤ 2 * 2 ^ (2 ^ n - 2 ^ d) :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hBcard)
  -- Step 2: Union bound over all `s`-tuples of canonical quadratic polynomials with `|V| ≥ 2 ^ d`.
  let goodSys : Finset (Fin s → CanonQuadPoly n) :=
    Finset.univ.filter fun qs => 2 ^ d ≤ (quadVar qs).card
  let badFns : Finset ((Fin n → Bool) → Bool) :=
    goodSys.biUnion fun qs => Finset.univ.filter fun f => isConstOn (quadVar qs) f
  have hcanon_card : Fintype.card (CanonQuadPoly n) = 2 ^ (n * n + n + 1) := by
    simp only [CanonQuadPoly, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
      Fintype.card_fin, ← pow_add]
    rw [pow_succ]
    have hcomm : n + n * n = n * n + n := add_comm _ _
    rw [hcomm, mul_comm]
  have hbad_le : badFns.card ≤ 2 ^ (s * (n * n + n + 1) + 1) * 2 ^ (2 ^ n - 2 ^ d) := by
    have h1 : badFns.card ≤ ∑ qs ∈ goodSys,
        (Finset.univ.filter fun f : (Fin n → Bool) → Bool => isConstOn (quadVar qs) f).card :=
      Finset.card_biUnion_le
    have h2 : (∑ qs ∈ goodSys,
        (Finset.univ.filter fun f : (Fin n → Bool) → Bool => isConstOn (quadVar qs) f).card) ≤
        ∑ _qs ∈ goodSys, (2 * 2 ^ (2 ^ n - 2 ^ d)) :=
      Finset.sum_le_sum fun qs hqs => hbad_one (quadVar qs) (Finset.mem_filter.mp hqs).2
    have hgs_card : goodSys.card ≤ 2 ^ (s * (n * n + n + 1)) := by
      calc goodSys.card
          ≤ (Finset.univ : Finset (Fin s → CanonQuadPoly n)).card := Finset.card_filter_le _ _
        _ = (2 ^ (n * n + n + 1)) ^ s := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcanon_card]
        _ = 2 ^ (s * (n * n + n + 1)) := by rw [← pow_mul, mul_comm]
    calc badFns.card
        ≤ goodSys.card * (2 * 2 ^ (2 ^ n - 2 ^ d)) := h1.trans (h2.trans (by simp))
      _ ≤ 2 ^ (s * (n * n + n + 1)) * (2 * 2 ^ (2 ^ n - 2 ^ d)) :=
          Nat.mul_le_mul_right _ hgs_card
      _ = 2 ^ (s * (n * n + n + 1) + 1) * 2 ^ (2 ^ n - 2 ^ d) := by
          rw [pow_succ]; ring
  have h2d_le_2n : 2 ^ d ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hdn
  have hstrict : badFns.card < (Finset.univ : Finset ((Fin n → Bool) → Bool)).card := by
    have hpow_lt : 2 ^ (s * (n * n + n + 1) + 1) < 2 ^ (2 ^ d) :=
      Nat.pow_lt_pow_right (by decide) hbudget
    have hmul_lt : 2 ^ (s * (n * n + n + 1) + 1) * 2 ^ (2 ^ n - 2 ^ d) <
        2 ^ (2 ^ d) * 2 ^ (2 ^ n - 2 ^ d) :=
      Nat.mul_lt_mul_of_pos_right hpow_lt (Nat.pow_pos (by decide))
    have hpow_eq : 2 ^ (2 ^ d) * 2 ^ (2 ^ n - 2 ^ d) = 2 ^ (2 ^ n) := by
      rw [← pow_add, Nat.add_sub_of_le h2d_le_2n]
    have huniv : (Finset.univ : Finset ((Fin n → Bool) → Bool)).card = 2 ^ (2 ^ n) := by simp
    omega
  obtain ⟨f, _, hf_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hstrict
  refine ⟨f, fun m hm qs hVcard => ?_⟩
  let V : Finset (Fin n → Bool) := Finset.univ.filter fun x => ∀ j : Fin m, (qs j).eval x = false
  -- Pad `qs : Fin m → QuadPoly n` with `s - m` identically-false canonical polynomials.
  let zeroC : CanonQuadPoly n := (false, fun _ => false, fun _ => false)
  have hzero_eval : ∀ x : Fin n → Bool, zeroC.toQuadPoly.eval x = false := by
    intro x
    simp [zeroC, CanonQuadPoly.toQuadPoly, QuadPoly.eval, QuadPoly.evalZ2, boolToZ2, z2ToBool]
  let qsPad : Fin s → CanonQuadPoly n :=
    fun j => if hj : j.val < m then (qs ⟨j.val, hj⟩).toCanon else zeroC
  have hV_eq : quadVar qsPad = V := by
    ext x
    simp only [quadVar, V, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h j
      have hj := h ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
      simpa [qsPad, j.isLt, QuadPoly.toCanon_eval] using hj
    · intro h j
      dsimp only [qsPad]
      split_ifs with hj
      · rw [QuadPoly.toCanon_eval]; exact h ⟨j.val, hj⟩
      · exact hzero_eval x
  have hnot_const : ¬ isConstOn (quadVar qsPad) f := by
    intro hc
    apply hf_not_bad
    refine Finset.mem_biUnion.mpr ⟨qsPad, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
    rw [hV_eq]; exact hVcard
  have hne : V.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Nat.pow_pos (by decide)) hVcard)
  obtain ⟨x, hxV⟩ := hne
  have hex_y : ∃ y ∈ V, f x ≠ f y := by
    by_contra hall
    push Not at hall
    exact hnot_const ⟨f x, fun y hy => (hall y (hV_eq ▸ hy)).symm⟩
  obtain ⟨y, hyV, hne_xy⟩ := hex_y
  exact ⟨x, hxV, y, hyV, hne_xy⟩

/-! ## Section 2: Uniquely-Solvable Linear-Prefix `B_2` Circuits (`LinPrefixB2Circuit`) & Faithful `B2Circuit` Embedding -/

/-! ### 2.1 Uniquely-Solvable Width-`≤ 3` Linear Prefix (`LinLayer n L`) -/

/-- A wire in the linear prefix: either a primary input (`Fin n`) or an internal linear wire (`Fin L`). -/
abbrev LinWire (n L : ℕ) : Type := Fin n ⊕ Fin L

/-- A single `𝔽_2`-linear XOR equation `const + ∑_{w ∈ wires} val(w) = 0`. -/
structure LinEq (n L : ℕ) where
  wires : Finset (LinWire n L)
  const : Bool

/-- Evaluate a `LinEq n L` in `ZMod 2`. -/
def LinEq.evalZ2 {n L : ℕ} (e : LinEq n L) (x : Fin n → Bool) (g : Fin L → Bool) : ZMod 2 :=
  boolToZ2 e.const + ∑ w ∈ e.wires, boolToZ2 (Sum.elim x g w)

/-- Satisfaction of a linear equation `e`. -/
def LinEq.holds {n L : ℕ} (e : LinEq n L) (x : Fin n → Bool) (g : Fin L → Bool) : Prop :=
  e.evalZ2 x g = 0

/-- Uniquely-solvable linear prefix of `L` XOR equations of width `≤ 3` on `n` primary inputs
and `L` internal linear wires (subsuming both acyclic `XOR` DAGs and uniquely-solvable `XOR` cycles). -/
structure LinLayer (n L : ℕ) where
  eqs    : Fin L → LinEq n L
  hwidth : ∀ r : Fin L, (eqs r).wires.card ≤ 3
  huniq  : ∀ x : Fin n → Bool, ∃! g : Fin L → Bool, ∀ r : Fin L, (eqs r).holds x g

/-- Empty linear prefix (`L = 0`). -/
def LinLayer.empty (n : ℕ) : LinLayer n 0 where
  eqs := Fin.elim0
  hwidth := fun r => Fin.elim0 r
  huniq := fun _ => ⟨Fin.elim0, fun r => Fin.elim0 r, fun _ _ => funext fun i => Fin.elim0 i⟩

/-- Unique evaluation of internal linear wires `Fin L` on input `x : Fin n → Bool`. -/
noncomputable def LinLayer.eval {n L : ℕ} (lin : LinLayer n L) (x : Fin n → Bool) : Fin L → Bool :=
  (lin.huniq x).choose

theorem LinLayer.eval_holds {n L : ℕ} (lin : LinLayer n L) (x : Fin n → Bool) (r : Fin L) :
    (lin.eqs r).holds x (lin.eval x) :=
  (lin.huniq x).choose_spec.1 r

theorem LinLayer.eval_unique {n L : ℕ} (lin : LinLayer n L) {x : Fin n → Bool} {g : Fin L → Bool}
    (hg : ∀ r : Fin L, (lin.eqs r).holds x g) : g = lin.eval x :=
  (lin.huniq x).choose_spec.2 g hg

/-- Constant offset of `lin.eval` at the all-false input. -/
noncomputable def LinLayer.constVec {n L : ℕ} (lin : LinLayer n L) : Fin L → ZMod 2 :=
  fun j => boolToZ2 (lin.eval (fun _ => false) j)

/-- Sensitivity of linear wire `j` to primary input `i` in `ZMod 2`. -/
noncomputable def LinLayer.deltaVec {n L : ℕ} (lin : LinLayer n L) (i : Fin n) : Fin L → ZMod 2 :=
  fun j => boolToZ2 (lin.eval (Function.update (fun _ => false) i true) j) + lin.constVec j

/-- Primary-input support of internal linear wire `j : Fin L`. -/
noncomputable def LinLayer.supp {n L : ℕ} (lin : LinLayer n L) (j : Fin L) : Finset (Fin n) :=
  Finset.univ.filter fun i => lin.deltaVec i j = 1

/-- Helper: XOR of two Boolean vectors on `Fin L` satisfies the homogeneous linear equations. -/
private theorem LinEq.evalZ2_xor_add {n L : ℕ} (e : LinEq n L)
    (x₁ x₂ : Fin n → Bool) (g₁ g₂ : Fin L → Bool) :
    e.evalZ2 (fun i => xor (x₁ i) (x₂ i)) (fun u => xor (g₁ u) (g₂ u)) =
      e.evalZ2 x₁ g₁ + e.evalZ2 x₂ g₂ + boolToZ2 e.const := by
  unfold LinEq.evalZ2
  have hsum : (∑ w ∈ e.wires, boolToZ2 (Sum.elim (fun i => xor (x₁ i) (x₂ i))
      (fun u => xor (g₁ u) (g₂ u)) w)) =
      (∑ w ∈ e.wires, boolToZ2 (Sum.elim x₁ g₁ w)) +
      (∑ w ∈ e.wires, boolToZ2 (Sum.elim x₂ g₂ w)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    cases w <;> simp [boolToZ2_xor]
  rw [hsum]
  have hc : boolToZ2 e.const + boolToZ2 e.const = 0 := z2_add_self _
  calc boolToZ2 e.const +
          ((∑ w ∈ e.wires, boolToZ2 (Sum.elim x₁ g₁ w)) +
           (∑ w ∈ e.wires, boolToZ2 (Sum.elim x₂ g₂ w)))
      = boolToZ2 e.const + (boolToZ2 e.const + boolToZ2 e.const) +
          ((∑ w ∈ e.wires, boolToZ2 (Sum.elim x₁ g₁ w)) +
           (∑ w ∈ e.wires, boolToZ2 (Sum.elim x₂ g₂ w))) := by rw [hc, add_zero]
    _ = (boolToZ2 e.const + ∑ w ∈ e.wires, boolToZ2 (Sum.elim x₁ g₁ w)) +
          (boolToZ2 e.const + ∑ w ∈ e.wires, boolToZ2 (Sum.elim x₂ g₂ w)) +
          boolToZ2 e.const := by abel

/-- **Exact Affine Linearity of `LinLayer.eval`:**
Every internal wire `j : Fin L` computes `constVec j + ∑_{i ∈ supp j} x_i` over `ZMod 2`! -/
theorem LinLayer.eval_affine {n L : ℕ} (lin : LinLayer n L) (x : Fin n → Bool) (j : Fin L) :
    boolToZ2 (lin.eval x j) = lin.constVec j + ∑ i ∈ lin.supp j, boolToZ2 (x i) := by
  let g_cand : Fin L → Bool := fun u =>
    z2ToBool (lin.constVec u + ∑ i : Fin n, boolToZ2 (x i) * lin.deltaVec i u)
  have hcand : g_cand = lin.eval x := by
    apply lin.eval_unique
    intro r
    unfold LinEq.holds LinEq.evalZ2
    have h0 : boolToZ2 (lin.eqs r).const +
        ∑ w ∈ (lin.eqs r).wires,
          boolToZ2 (Sum.elim (fun _ => false) (lin.eval (fun _ => false)) w) = 0 :=
      lin.eval_holds (fun _ => false) r
    have hdelta : ∀ i : Fin n,
        (∑ w ∈ (lin.eqs r).wires,
          Sum.elim (fun k => if k = i then (1 : ZMod 2) else 0) (lin.deltaVec i) w) = 0 := by
      intro i
      have h1 : boolToZ2 (lin.eqs r).const +
          ∑ w ∈ (lin.eqs r).wires,
            boolToZ2 (Sum.elim (Function.update (fun _ => false) i true)
              (lin.eval (Function.update (fun _ => false) i true)) w) = 0 :=
        lin.eval_holds (Function.update (fun _ => false) i true) r
      have hadd : (boolToZ2 (lin.eqs r).const +
          ∑ w ∈ (lin.eqs r).wires,
            boolToZ2 (Sum.elim (Function.update (fun _ => false) i true)
              (lin.eval (Function.update (fun _ => false) i true)) w)) +
          (boolToZ2 (lin.eqs r).const +
          ∑ w ∈ (lin.eqs r).wires,
            boolToZ2 (Sum.elim (fun _ => false) (lin.eval (fun _ => false)) w)) = 0 := by
        rw [h1, h0, add_zero]
      have hcomb : (∑ w ∈ (lin.eqs r).wires,
            boolToZ2 (Sum.elim (Function.update (fun _ => false) i true)
              (lin.eval (Function.update (fun _ => false) i true)) w)) +
          (∑ w ∈ (lin.eqs r).wires,
            boolToZ2 (Sum.elim (fun _ => false) (lin.eval (fun _ => false)) w)) =
          ∑ w ∈ (lin.eqs r).wires,
            Sum.elim (fun k => if k = i then (1 : ZMod 2) else 0) (lin.deltaVec i) w := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        cases w with
        | inl k =>
            by_cases hk : k = i
            · subst hk; simp [boolToZ2]
            · simp [hk, boolToZ2]
        | inr u =>
            simp [LinLayer.deltaVec, LinLayer.constVec]
      have hc : boolToZ2 (lin.eqs r).const + boolToZ2 (lin.eqs r).const = 0 := z2_add_self _
      calc (∑ w ∈ (lin.eqs r).wires,
              Sum.elim (fun k => if k = i then (1 : ZMod 2) else 0) (lin.deltaVec i) w)
          = (boolToZ2 (lin.eqs r).const + boolToZ2 (lin.eqs r).const) +
              ((∑ w ∈ (lin.eqs r).wires,
                boolToZ2 (Sum.elim (Function.update (fun _ => false) i true)
                  (lin.eval (Function.update (fun _ => false) i true)) w)) +
               (∑ w ∈ (lin.eqs r).wires,
                boolToZ2 (Sum.elim (fun _ => false) (lin.eval (fun _ => false)) w))) := by
              rw [hc, zero_add, hcomb]
        _ = (boolToZ2 (lin.eqs r).const +
              ∑ w ∈ (lin.eqs r).wires,
                boolToZ2 (Sum.elim (Function.update (fun _ => false) i true)
                  (lin.eval (Function.update (fun _ => false) i true)) w)) +
            (boolToZ2 (lin.eqs r).const +
              ∑ w ∈ (lin.eqs r).wires,
                boolToZ2 (Sum.elim (fun _ => false) (lin.eval (fun _ => false)) w)) := by abel
        _ = 0 := hadd
    have hsplit : (∑ w ∈ (lin.eqs r).wires, boolToZ2 (Sum.elim x g_cand w)) =
        (∑ w ∈ (lin.eqs r).wires,
          boolToZ2 (Sum.elim (fun _ => false) (lin.eval (fun _ => false)) w)) +
        ∑ i : Fin n, boolToZ2 (x i) *
          (∑ w ∈ (lin.eqs r).wires,
            Sum.elim (fun k => if k = i then (1 : ZMod 2) else 0) (lin.deltaVec i) w) := by
      have hcomm :
          (∑ i : Fin n, boolToZ2 (x i) *
            (∑ w ∈ (lin.eqs r).wires,
              Sum.elim (fun k => if k = i then (1 : ZMod 2) else 0) (lin.deltaVec i) w)) =
          ∑ w ∈ (lin.eqs r).wires,
            ∑ i : Fin n, boolToZ2 (x i) *
              Sum.elim (fun k => if k = i then (1 : ZMod 2) else 0) (lin.deltaVec i) w := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [hcomm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      cases w with
      | inl k =>
          simp only [Sum.elim_inl, boolToZ2, Bool.false_eq_true, ↓reduceIte, zero_add]
          have h1 : (∑ i : Fin n, (if x i = true then (1 : ZMod 2) else 0) *
              if k = i then 1 else 0) = if x k = true then 1 else 0 := by
            rw [Finset.sum_eq_single k]
            · simp
            · intro i _ hik; simp [Ne.symm hik]
            · intro hk; exact absurd (Finset.mem_univ k) hk
          exact h1.symm
      | inr u =>
          simp only [Sum.elim_inr, g_cand, boolToZ2_z2ToBool, LinLayer.constVec]
    rw [hsplit]
    have hzero : (∑ i : Fin n, boolToZ2 (x i) *
        (∑ w ∈ (lin.eqs r).wires,
          Sum.elim (fun k => if k = i then (1 : ZMod 2) else 0) (lin.deltaVec i) w)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hdelta i, mul_zero]
    rw [hzero, add_zero]
    exact h0
  rw [← hcand]
  simp only [g_cand, boolToZ2_z2ToBool]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => lin.deltaVec i j = 1)]
  have hz : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ lin.deltaVec i j = 1),
      boolToZ2 (x i) * lin.deltaVec i j) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hne : lin.deltaVec i j ≠ 1 := (Finset.mem_filter.mp hi).2
    rcases z2_eq_zero_or_one (lin.deltaVec i j) with h0 | h1
    · rw [h0, mul_zero]
    · exact absurd h1 hne
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2, mul_one]

/-- Updating an input `i ∉ lin.supp j` does not change `lin.eval x j`. -/
theorem LinLayer.eval_update_of_notMem_supp {n L : ℕ} (lin : LinLayer n L)
    (j : Fin L) (i : Fin n) (hi : i ∉ lin.supp j) (x : Fin n → Bool) (b : Bool) :
    lin.eval (Function.update x i b) j = lin.eval x j := by
  apply boolToZ2_injective
  rw [lin.eval_affine, lin.eval_affine]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hne : k ≠ i := fun h => hi (h ▸ hk)
  rw [Function.update_of_ne hne]

/-- If primary input `i` appears in NO equation of `lin`, then `i ∉ lin.supp j` for all `j`. -/
theorem LinLayer.notMem_supp_of_notMem_eqs {n L : ℕ} (lin : LinLayer n L)
    (i : Fin n) (hnot : ∀ r : Fin L, .inl i ∉ (lin.eqs r).wires) (j : Fin L) :
    i ∉ lin.supp j := by
  have heq : lin.eval (Function.update (fun _ => false) i true) = lin.eval (fun _ => false) := by
    symm
    apply lin.eval_unique
    intro r
    have h0 := lin.eval_holds (fun _ => false) r
    unfold LinEq.holds LinEq.evalZ2 at h0 ⊢
    rw [← h0]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    cases w with
    | inl k =>
        have hne : k ≠ i := fun h => hnot r (h ▸ hw)
        simp [hne]
    | inr u => rfl
  intro hmem
  have h1 : lin.deltaVec i j = 1 := (Finset.mem_filter.mp hmem).2
  unfold LinLayer.deltaVec LinLayer.constVec at h1
  rw [heq, z2_add_self] at h1
  exact absurd (congrArg ZMod.val h1) (by decide)

/-- Every equation `r : Fin L` in a uniquely-solvable `LinLayer` contains at least one internal
wire `.inr u` (6-line pigeonhole `2 ^ L > 2 ^ (L - 1)` proof!). -/
theorem LinLayer.exists_linWire_in_eq {n L : ℕ} (lin : LinLayer n L) (r : Fin L) :
    ∃ u : Fin L, .inr u ∈ (lin.eqs r).wires := by
  by_contra hno
  push Not at hno
  -- Look at the remaining `L - 1` equations at `x = 0`: pigeonhole gives two distinct vectors agreeing on all `r' ≠ r`.
  let φ : (Fin L → Bool) → ({ r' : Fin L // r' ≠ r } → ZMod 2) :=
    fun g r' => (lin.eqs r'.1).evalZ2 (fun _ => false) g
  have hcard_lt : Fintype.card ({ r' : Fin L // r' ≠ r } → ZMod 2) < Fintype.card (Fin L → Bool) := by
    have hsub : Fintype.card { r' : Fin L // r' ≠ r } = L - 1 := by
      have h1 : (Finset.univ.erase r).card = L - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
      rw [← h1, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun x : { r' : Fin L // r' ≠ r } =>
            (⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩ : { r' : Fin L // r' ∈ Finset.univ.erase r })
          invFun := fun x : { r' : Fin L // r' ∈ Finset.univ.erase r } =>
            (⟨x.1, (Finset.mem_erase.mp x.2).1⟩ : { r' : Fin L // r' ≠ r })
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hLpos : 0 < L := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 r)
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ZMod.card, hsub]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨g₁, g₂, hne, hφeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
  let g₀ := lin.eval (fun _ => false)
  let g' : Fin L → Bool := fun u => xor (g₀ u) (xor (g₁ u) (g₂ u))
  have hg'_ne : g' ≠ g₀ := by
    intro heq
    apply hne
    funext u
    have hu := congrFun heq u
    simp only [g'] at hu
    cases h0 : g₀ u <;> cases h1 : g₁ u <;> cases h2 : g₂ u <;> simp_all
  have hg'_holds : ∀ r' : Fin L, (lin.eqs r').holds (fun _ => false) g' := by
    intro r'
    by_cases hrr : r' = r
    · subst hrr
      have h0 := lin.eval_holds (fun _ => false) r'
      unfold LinEq.holds LinEq.evalZ2 at h0 ⊢
      rw [← h0]
      congr 1
      refine Finset.sum_congr rfl fun w hw => ?_
      cases w with
      | inl _ => rfl
      | inr u => exact absurd hw (hno u)
    · unfold LinEq.holds
      have h1 := LinEq.evalZ2_xor_add (lin.eqs r') (fun _ => false) (fun _ => false)
        g₀ (fun u => xor (g₁ u) (g₂ u))
      have h2 := LinEq.evalZ2_xor_add (lin.eqs r') (fun _ => false) (fun _ => false) g₁ g₂
      have hff : (fun _ : Fin n => xor false false) = (fun _ : Fin n => false) := rfl
      rw [hff] at h1 h2
      have h0 : (lin.eqs r').evalZ2 (fun _ => false) g₀ = 0 := lin.eval_holds (fun _ => false) r'
      have heq12 : (lin.eqs r').evalZ2 (fun _ => false) g₁ =
          (lin.eqs r').evalZ2 (fun _ => false) g₂ := congrFun hφeq ⟨r', hrr⟩
      change (lin.eqs r').evalZ2 (fun _ => false) (fun u => xor (g₀ u) (xor (g₁ u) (g₂ u))) = 0
      rw [h1, h2, h0, heq12]
      have hz1 : (lin.eqs r').evalZ2 (fun _ => false) g₂ +
          (lin.eqs r').evalZ2 (fun _ => false) g₂ = 0 := z2_add_self _
      have hz2 : boolToZ2 (lin.eqs r').const + boolToZ2 (lin.eqs r').const = 0 := z2_add_self _
      calc 0 + ((lin.eqs r').evalZ2 (fun _ => false) g₂ +
              (lin.eqs r').evalZ2 (fun _ => false) g₂ + boolToZ2 (lin.eqs r').const) +
              boolToZ2 (lin.eqs r').const
          = ((lin.eqs r').evalZ2 (fun _ => false) g₂ +
              (lin.eqs r').evalZ2 (fun _ => false) g₂) +
            (boolToZ2 (lin.eqs r').const + boolToZ2 (lin.eqs r').const) := by abel
        _ = 0 := by rw [hz1, hz2, add_zero]
  exact hg'_ne (lin.eval_unique hg'_holds)

/-- Every internal wire `u : Fin L` appears in at least one equation of `lin`. -/
theorem LinLayer.exists_eq_of_linWire {n L : ℕ} (lin : LinLayer n L) (u : Fin L) :
    ∃ r : Fin L, .inr u ∈ (lin.eqs r).wires := by
  by_contra hno
  push Not at hno
  let g₀ := lin.eval (fun _ => false)
  let g' := Function.update g₀ u (!g₀ u)
  have hne : g' ≠ g₀ := by
    intro h
    have hu := congrFun h u
    simp only [g', Function.update_self] at hu
    cases h0 : g₀ u <;> simp [h0] at hu
  have hholds : ∀ r : Fin L, (lin.eqs r).holds (fun _ => false) g' := by
    intro r
    have h0 := lin.eval_holds (fun _ => false) r
    unfold LinEq.holds LinEq.evalZ2 at h0 ⊢
    rw [← h0]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    cases w with
    | inl _ => rfl
    | inr v =>
        have hvu : v ≠ u := fun h => hno r (h ▸ hw)
        simp [g', g₀, hvu]
  exact hne (lin.eval_unique hholds)

/-- **Rule `N4` Unique-Dependence Lemma:**
If primary input `y` appears in equation `r` (and in NO other equation `r' ≠ r`), then
the sensitivities `lin.deltaVec y u` across all internal wires `.inr u ∈ (lin.eqs r).wires`
sum to `1` in `ZMod 2`! -/
theorem LinLayer.n4_unique_dep {n L : ℕ} (lin : LinLayer n L) (y : Fin n) (r : Fin L)
    (hr : .inl y ∈ (lin.eqs r).wires) :
    (∑ u ∈ Finset.univ.filter (fun u : Fin L => .inr u ∈ (lin.eqs r).wires),
      lin.deltaVec y u) = 1 := by
  have h0 : (lin.eqs r).evalZ2 (fun _ => false) (lin.eval (fun _ => false)) = 0 :=
    lin.eval_holds (fun _ => false) r
  have h1 : (lin.eqs r).evalZ2 (Function.update (fun _ => false) y true)
      (lin.eval (Function.update (fun _ => false) y true)) = 0 :=
    lin.eval_holds (Function.update (fun _ => false) y true) r
  unfold LinEq.evalZ2 at h0 h1
  have hsum_add :
      (∑ w ∈ (lin.eqs r).wires,
        boolToZ2 (Sum.elim (Function.update (fun _ => false) y true)
          (lin.eval (Function.update (fun _ => false) y true)) w)) +
      (∑ w ∈ (lin.eqs r).wires,
        boolToZ2 (Sum.elim (fun _ => false) (lin.eval (fun _ => false)) w)) = 0 := by
    have hadd : (boolToZ2 (lin.eqs r).const +
        ∑ w ∈ (lin.eqs r).wires,
          boolToZ2 (Sum.elim (Function.update (fun _ => false) y true)
            (lin.eval (Function.update (fun _ => false) y true)) w)) +
        (boolToZ2 (lin.eqs r).const +
        ∑ w ∈ (lin.eqs r).wires,
          boolToZ2 (Sum.elim (fun _ => false) (lin.eval (fun _ => false)) w)) = 0 := by
      rw [h1, h0, add_zero]
    have hc : boolToZ2 (lin.eqs r).const + boolToZ2 (lin.eqs r).const = 0 := z2_add_self _
    calc (∑ w ∈ (lin.eqs r).wires,
            boolToZ2 (Sum.elim (Function.update (fun _ => false) y true)
              (lin.eval (Function.update (fun _ => false) y true)) w)) +
          (∑ w ∈ (lin.eqs r).wires,
            boolToZ2 (Sum.elim (fun _ => false) (lin.eval (fun _ => false)) w))
        = (boolToZ2 (lin.eqs r).const + boolToZ2 (lin.eqs r).const) +
          ((∑ w ∈ (lin.eqs r).wires,
              boolToZ2 (Sum.elim (Function.update (fun _ => false) y true)
                (lin.eval (Function.update (fun _ => false) y true)) w)) +
            (∑ w ∈ (lin.eqs r).wires,
              boolToZ2 (Sum.elim (fun _ => false) (lin.eval (fun _ => false)) w))) := by
            rw [hc, zero_add]
      _ = (boolToZ2 (lin.eqs r).const +
            ∑ w ∈ (lin.eqs r).wires,
              boolToZ2 (Sum.elim (Function.update (fun _ => false) y true)
                (lin.eval (Function.update (fun _ => false) y true)) w)) +
          (boolToZ2 (lin.eqs r).const +
            ∑ w ∈ (lin.eqs r).wires,
              boolToZ2 (Sum.elim (fun _ => false) (lin.eval (fun _ => false)) w)) := by abel
      _ = 0 := hadd
  rw [← Finset.sum_add_distrib] at hsum_add
  rw [← Finset.add_sum_erase _ _ hr] at hsum_add
  have hy_term :
      boolToZ2 (Sum.elim (Function.update (fun _ => false) y true)
        (lin.eval (Function.update (fun _ => false) y true)) (.inl y)) +
      boolToZ2 (Sum.elim (fun _ => false) (lin.eval (fun _ => false)) (.inl y)) = 1 := by
    simp [boolToZ2]
  rw [hy_term] at hsum_add
  have hrest :
      (∑ w ∈ (lin.eqs r).wires.erase (.inl y),
        (boolToZ2 (Sum.elim (Function.update (fun _ => false) y true)
          (lin.eval (Function.update (fun _ => false) y true)) w) +
         boolToZ2 (Sum.elim (fun _ => false) (lin.eval (fun _ => false)) w))) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin L => .inr u ∈ (lin.eqs r).wires),
        lin.deltaVec y u := by
    have hinj : ∀ w ∈ (lin.eqs r).wires.erase (.inl y),
        (boolToZ2 (Sum.elim (Function.update (fun _ => false) y true)
          (lin.eval (Function.update (fun _ => false) y true)) w) +
         boolToZ2 (Sum.elim (fun _ => false) (lin.eval (fun _ => false)) w)) =
        match w with | .inl _ => 0 | .inr u => lin.deltaVec y u := by
      intro w hw
      have hne := Finset.ne_of_mem_erase hw
      cases w with
      | inl k =>
          have hky : k ≠ y := fun h => hne (by rw [h])
          simp [hky, boolToZ2]
      | inr u =>
          simp [LinLayer.deltaVec, LinLayer.constVec]
    rw [Finset.sum_congr rfl hinj]
    let f_inr : Fin L → LinWire n L := Sum.inr
    have hsub : (Finset.univ.filter (fun u : Fin L => .inr u ∈ (lin.eqs r).wires)).image f_inr ⊆
        (lin.eqs r).wires.erase (.inl y) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      exact Finset.mem_erase.mpr ⟨by simp [f_inr], (Finset.mem_filter.mp hu).2⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ h => Sum.inr.inj h)]
    · intro w hw hnot
      cases w with
      | inl _ => rfl
      | inr u =>
          exfalso
          apply hnot
          exact Finset.mem_image.mpr
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_of_mem_erase hw⟩, rfl⟩
  rw [hrest] at hsum_add
  have h1eq := (z2_add_eq_iff 1 _ 0).mp hsum_add
  simpa using h1eq

/-! ### 2.2 Linear-Prefix `B_2` Circuits (`LinPrefixB2Circuit n`) & Faithful `B2Circuit` Embedding -/

/-- Full-`B_2` circuit with a uniquely-solvable linear prefix `LinLayer n linSize` feeding a
standard acyclic `B2Program (n + linSize) nlSize` from `RhoFloor.FullBasisGateElimFloor`. -/
structure LinPrefixB2Circuit (n : ℕ) where
  linSize : ℕ
  nlSize  : ℕ
  lin     : LinLayer n linSize
  nl      : B2Program (n + linSize) nlSize
  out     : B2SymWire (n + linSize) nlSize

/-- Total gate count (`linSize + nlSize`). -/
def LinPrefixB2Circuit.size {n : ℕ} (C : LinPrefixB2Circuit n) : ℕ :=
  C.linSize + C.nlSize

/-- Combined input vector `Fin (n + L) → Bool` feeding `C.nl`: primary inputs `x` on the left,
linear-prefix wire values `lin.eval x` on the right. -/
noncomputable def linInputVec {n L : ℕ} (lin : LinLayer n L) (x : Fin n → Bool) :
    Fin (n + L) → Bool :=
  Fin.addCases x (lin.eval x)

@[simp] theorem linInputVec_castAdd {n L : ℕ} (lin : LinLayer n L) (x : Fin n → Bool) (i : Fin n) :
    linInputVec lin x (Fin.castAdd L i) = x i := by
  simp [linInputVec]

@[simp] theorem linInputVec_natAdd {n L : ℕ} (lin : LinLayer n L) (x : Fin n → Bool) (u : Fin L) :
    linInputVec lin x (Fin.natAdd n u) = lin.eval x u := by
  simp [linInputVec]

/-- Semantic evaluation of a `LinPrefixB2Circuit n` on `x : Fin n → Bool`. -/
noncomputable def LinPrefixB2Circuit.eval {n : ℕ} (C : LinPrefixB2Circuit n) (x : Fin n → Bool) :
    Bool :=
  C.out.eval C.nl (linInputVec C.lin x)

/-- **Faithful `B2Circuit` Embedding (`B2Circuit.toLinPrefix`):**
Every standard acyclic `B2Circuit n 1` embeds with ZERO overhead (`linSize = 0`) into
`LinPrefixB2Circuit n`, preserving exact `size` and exact `eval`! -/
def B2Circuit.toLinPrefix {n : ℕ} (C : B2Circuit n 1) : LinPrefixB2Circuit n where
  linSize := 0
  nlSize := C.size
  lin := LinLayer.empty n
  nl := C.program
  out := .wire false (C.outputs 0)

theorem B2Circuit.toLinPrefix_size {n : ℕ} (C : B2Circuit n 1) :
    (B2Circuit.toLinPrefix C).size = C.size := by
  simp [B2Circuit.toLinPrefix, LinPrefixB2Circuit.size]

theorem B2Circuit.toLinPrefix_eval {n : ℕ} (C : B2Circuit n 1) (x : Fin n → Bool) :
    (B2Circuit.toLinPrefix C).eval x = C.eval x 0 := by
  unfold LinPrefixB2Circuit.eval B2Circuit.toLinPrefix B2Circuit.eval
  have hvec : linInputVec (LinLayer.empty n) x = x := by
    funext i
    have h1 := linInputVec_castAdd (LinLayer.empty n) x i
    simpa using h1
  simp [B2SymWire.eval, hvec]

/-! ### 2.3 Wire Degrees, Per-Variable Weight, & 4-Term Pure-Integer Potential (`quadPot`) -/

/-- Number of linear-prefix equations mentioning primary input `x : Fin n`. -/
def linDeg {n : ℕ} (C : LinPrefixB2Circuit n) (x : Fin n) : ℕ :=
  (Finset.univ.filter fun r : Fin C.linSize => .inl x ∈ (C.lin.eqs r).wires).card

/-- Number of linear-prefix equations mentioning internal linear wire `g : Fin C.linSize`. -/
def linEqCount {n : ℕ} (C : LinPrefixB2Circuit n) (g : Fin C.linSize) : ℕ :=
  (Finset.univ.filter fun r : Fin C.linSize => .inr g ∈ (C.lin.eqs r).wires).card

/-- Total number of nonlinear gate input ports in `P` reading wire `w`. -/
def nlPortDeg {m g : ℕ} (P : B2Program m g) (w : B2Wire m g) : ℕ :=
  ∑ u : Fin g, ((if (P.lines u).left = w then 1 else 0) + (if (P.lines u).right = w then 1 else 0))

/-- Output-wire use count (`1` if `out = .wire _ w`, else `0`). -/
def outUses {m g : ℕ} (out : B2SymWire m g) (w : B2Wire m g) : ℕ :=
  match out with
  | .const _ => 0
  | .wire _ w₀ => if w₀ = w then 1 else 0

/-- Total fan-out (degree) of primary input `x : Fin n` in `C`. -/
def inDeg {n : ℕ} (C : LinPrefixB2Circuit n) (x : Fin n) : ℕ :=
  linDeg C x + nlPortDeg C.nl (.input (Fin.castAdd C.linSize x)) +
    outUses C.out (.input (Fin.castAdd C.linSize x))

/-- Total use count (nonlinear ports + output) of any wire `w` in `C.nl`. -/
def wireUseCount {n : ℕ} (C : LinPrefixB2Circuit n) (w : B2Wire (n + C.linSize) C.nlSize) : ℕ :=
  nlPortDeg C.nl w + outUses C.out w

/-- Out-degree of internal linear wire `g : Fin C.linSize` (`(linEqCount - 1) + nl ports + out`). -/
def linWireOutDeg {n : ℕ} (C : LinPrefixB2Circuit n) (g : Fin C.linSize) : ℕ :=
  (linEqCount C g - 1) + nlPortDeg C.nl (.input (Fin.natAdd n g)) +
    outUses C.out (.input (Fin.natAdd n g))

/-- Active primary inputs `Act(C) := {x : Fin n | inDeg C x > 0}`. -/
def activeInputs {n : ℕ} (C : LinPrefixB2Circuit n) : Finset (Fin n) :=
  Finset.univ.filter fun x => 0 < inDeg C x

/-- Unmarked degree-1 primary inputs `I_1^{free}(C, Q) := {x | inDeg C x = 1 ∧ x ∉ R(Q)}`. -/
def freeDeg1Inputs {n S : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S) :
    Finset (Fin n) :=
  Finset.univ.filter fun x => inDeg C x = 1 ∧ x ∉ Q.rhsSet

/-- Per-variable potential weight (`0` dead; `8` for `I_1^{free}`; `9` for `deg ≥ 2, ∉ R(Q)`;
`10` for `deg ≥ 1, ∈ R(Q)`). Pure `ℕ`, zero subtraction truncation! -/
def varWeight {n S : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S) (x : Fin n) : ℕ :=
  if inDeg C x = 0 then 0
  else if x ∈ Q.rhsSet then 10
  else if inDeg C x = 1 then 8
  else 9

/-- **4-Term Pure-Integer Master Potential (`Ψ = 5|C| + 9 i_active + |R(Q) ∩ Act| - |I_1^{free}|`):**
defined in `ℕ` via the exact per-variable weight decomposition so subtraction never truncates. -/
def quadPot {n S : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S) : ℕ :=
  5 * C.size + ∑ x : Fin n, varWeight C Q x

/-- Exact identity proving `quadPot C Q` equals Sketch 19's 4-term integer potential! -/
theorem quadPot_eq_four_term {n S : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S) :
    (quadPot C Q : ℤ) =
      5 * (C.size : ℤ)
      + 9 * ((activeInputs C).card : ℤ)
      + ((Q.rhsSet ∩ activeInputs C).card : ℤ)
      - ((freeDeg1Inputs C Q).card : ℤ) := by
  unfold quadPot
  push_cast
  have hact : ((activeInputs C).card : ℤ) =
      ∑ x : Fin n, if 0 < inDeg C x then (1 : ℤ) else 0 := by
    unfold activeInputs; rw [Finset.card_filter]; push_cast; rfl
  have hrq : ((Q.rhsSet ∩ activeInputs C).card : ℤ) =
      ∑ x : Fin n, if x ∈ Q.rhsSet ∧ 0 < inDeg C x then (1 : ℤ) else 0 := by
    have heq : Q.rhsSet ∩ activeInputs C =
        Finset.univ.filter (fun x : Fin n => x ∈ Q.rhsSet ∧ 0 < inDeg C x) := by
      ext x; simp [activeInputs]
    rw [heq, Finset.card_filter]; push_cast; rfl
  have hfree : ((freeDeg1Inputs C Q).card : ℤ) =
      ∑ x : Fin n, if inDeg C x = 1 ∧ x ∉ Q.rhsSet then (1 : ℤ) else 0 := by
    unfold freeDeg1Inputs; rw [Finset.card_filter]; push_cast; rfl
  rw [hact, hrq, hfree, Finset.mul_sum]
  have hcomb :
      (∑ x : Fin n, (varWeight C Q x : ℤ)) =
      (∑ x : Fin n, (9 : ℤ) * (if 0 < inDeg C x then 1 else 0)) +
      (∑ x : Fin n, if x ∈ Q.rhsSet ∧ 0 < inDeg C x then (1 : ℤ) else 0) -
      (∑ x : Fin n, if inDeg C x = 1 ∧ x ∉ Q.rhsSet then (1 : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold varWeight
    by_cases h0 : inDeg C x = 0
    · simp [h0]
    · have hpos : 0 < inDeg C x := Nat.pos_of_ne_zero h0
      by_cases hr : x ∈ Q.rhsSet
      · simp [h0, hpos, hr]
      · by_cases h1 : inDeg C x = 1
        · simp [hr, h1]
        · simp [h0, hpos, hr, h1]
  linarith

/-- Initial potential upper bound at `Q = empty`: `quadPot C empty ≤ 5 * C.size + 9 * n`. -/
theorem quadPot_le_initial {n : ℕ} (C : LinPrefixB2Circuit n) :
    quadPot C (TriangularQuadSystem.empty n) ≤ 5 * C.size + 9 * n := by
  unfold quadPot
  have hsum : (∑ x : Fin n, varWeight C (TriangularQuadSystem.empty n) x) ≤ ∑ _x : Fin n, 9 := by
    refine Finset.sum_le_sum fun x _ => ?_
    unfold varWeight TriangularQuadSystem.empty
    simp only [Finset.notMem_empty, ↓reduceIte]
    split_ifs <;> omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- Per-variable weight monotonicity under non-increasing `inDeg` and non-growing `rhsSet`. -/
theorem varWeight_le_of_inDeg_le {n S S' : ℕ}
    (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
    (C' : LinPrefixB2Circuit n) (Q' : TriangularQuadSystem n S') (x : Fin n)
    (hd : inDeg C' x ≤ inDeg C x) (hr : x ∈ Q'.rhsSet → x ∈ Q.rhsSet) :
    varWeight C' Q' x ≤ varWeight C Q x := by
  unfold varWeight
  by_cases h0' : inDeg C' x = 0
  · simp [h0']
  · have h0 : inDeg C x ≠ 0 := by omega
    by_cases hr' : x ∈ Q'.rhsSet
    · have hr0 : x ∈ Q.rhsSet := hr hr'
      simp [h0', h0, hr', hr0]
    · by_cases hr0 : x ∈ Q.rhsSet
      · simp [h0', h0, hr', hr0]; split_ifs <;> omega
      · simp [h0', h0, hr', hr0]; split_ifs <;> omega

/-- General per-variable weight change bound when `x` does not newly enter `rhsSet` and was active
(or stayed dead): `varWeight` increases by AT MOST `1`, and ONLY when `x ∈ freeDeg1Inputs C Q`
and `2 ≤ inDeg C' x`! -/
theorem varWeight_le_add_bump {n S S' : ℕ}
    (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
    (C' : LinPrefixB2Circuit n) (Q' : TriangularQuadSystem n S') (x : Fin n)
    (hdead : inDeg C x = 0 → inDeg C' x = 0)
    (hr : x ∈ Q'.rhsSet → x ∈ Q.rhsSet) :
    varWeight C' Q' x ≤ varWeight C Q x + if x ∈ freeDeg1Inputs C Q ∧ 2 ≤ inDeg C' x then 1 else 0 := by
  unfold varWeight freeDeg1Inputs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h0 : inDeg C x = 0
  · simp [h0, hdead h0]
  · by_cases h0' : inDeg C' x = 0
    · simp [h0, h0']
    · by_cases hr0 : x ∈ Q.rhsSet
      · simp [h0, h0', hr0]
        split_ifs <;> omega
      · have hr' : x ∉ Q'.rhsSet := fun h => hr0 (hr h)
        by_cases h1 : inDeg C x = 1
        · by_cases h1' : inDeg C' x = 1
          · simp [hr0, hr', h1, h1']
          · have hge2 : 2 ≤ inDeg C' x := by omega
            simp [h0', hr0, hr', h1, h1', hge2]
        · simp [h0, h0', hr0, hr', h1]
          split_ifs <;> omega

/-- When `inDeg C x ≥ 2`, even marking `x` into `Q'.rhsSet` increases `varWeight` by AT MOST `1`! -/
theorem varWeight_mark_rq_le {n S S' : ℕ}
    (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
    (C' : LinPrefixB2Circuit n) (Q' : TriangularQuadSystem n S') (x : Fin n)
    (hge2 : 2 ≤ inDeg C x) :
    varWeight C' Q' x ≤ varWeight C Q x + 1 := by
  unfold varWeight
  split_ifs <;> omega

/-- When `inDeg C' x = 0`, `varWeight C' Q' x = 0`. -/
@[simp] theorem varWeight_eq_zero_of_inDeg_zero {n S : ℕ}
    (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S) (x : Fin n) (h0 : inDeg C x = 0) :
    varWeight C Q x = 0 := by
  simp [varWeight, h0]

/-- Lower bounds on `varWeight C Q x` by degree and `R(Q)` membership. -/
theorem varWeight_ge_eight {n S : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
    (x : Fin n) (hpos : 0 < inDeg C x) : 8 ≤ varWeight C Q x := by
  unfold varWeight; split_ifs <;> omega

theorem varWeight_ge_nine {n S : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
    (x : Fin n) (hge2 : 2 ≤ inDeg C x) : 9 ≤ varWeight C Q x := by
  unfold varWeight; split_ifs <;> omega

theorem varWeight_eq_ten_of_mem_rhs {n S : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (x : Fin n) (hpos : 0 < inDeg C x) (hr : x ∈ Q.rhsSet) :
    varWeight C Q x = 10 := by
  unfold varWeight; split_ifs <;> omega

theorem varWeight_drop_two_to_le_one {n S S' : ℕ}
    (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
    (C' : LinPrefixB2Circuit n) (Q' : TriangularQuadSystem n S') (x : Fin n)
    (hge2 : 2 ≤ inDeg C x) (hle1 : inDeg C' x ≤ 1)
    (hr : x ∉ Q.rhsSet) (hr' : x ∉ Q'.rhsSet) :
    varWeight C' Q' x + 1 ≤ varWeight C Q x := by
  unfold varWeight; split_ifs <;> omega

/-! ### 2.4 Global `b2SimplifyProgramOv` Wire-Tracking & `Bumped`-Injection Engine -/

/-- Substitute a symbolic environment `env` into a `B2SymWire`. -/
def b2SymWireSubst {n g n' k : ℕ} (env : B2Wire n g → B2SymWire n' k) :
    B2SymWire n g → B2SymWire n' k
  | .const b => .const b
  | .wire neg w =>
      match env w with
      | .const b => .const (xor neg b)
      | .wire neg' w' => .wire (xor neg neg') w'

theorem b2SymWireSubst_eval {n g n' k : ℕ} (P : B2Program n g) (P' : B2Program n' k)
    (x : Fin n → Bool) (x' : Fin n' → Bool)
    (env : B2Wire n g → B2SymWire n' k)
    (henv : ∀ w, (env w).eval P' x' = P.trace x w) (s : B2SymWire n g) :
    (b2SymWireSubst env s).eval P' x' = s.eval P x := by
  cases s with
  | const b => rfl
  | wire neg w =>
      rw [B2SymWire.eval, ← henv w]
      cases h : env w with
      | const b => simp [b2SymWireSubst, B2SymWire.eval, h]
      | wire neg' w' =>
          simp only [b2SymWireSubst, B2SymWire.eval, h]
          cases neg <;> cases neg' <;> cases P'.trace x' w' <;> rfl

/-- Port-degree recursion on `B2Program.gate`. -/
theorem nlPortDeg_gate {m g : ℕ} (P : B2Program m g) (line : B2Gate m g) (w : B2Wire m g) :
    nlPortDeg (P.gate line) w.castSucc =
      nlPortDeg P w + (if line.left = w then 1 else 0) + (if line.right = w then 1 else 0) := by
  unfold nlPortDeg
  rw [Fin.sum_univ_castSucc]
  have hprev :
      (∑ u : Fin g,
        ((if ((P.gate line).lines u.castSucc).left = w.castSucc then 1 else 0) +
         (if ((P.gate line).lines u.castSucc).right = w.castSucc then 1 else 0))) =
      ∑ u : Fin g, ((if (P.lines u).left = w then 1 else 0) +
                    (if (P.lines u).right = w then 1 else 0)) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires]
    have hl : (P.lines u).left.castSucc = w.castSucc ↔ (P.lines u).left = w :=
      ⟨fun h => B2Wire.castSucc_injective h, fun h => congrArg B2Wire.castSucc h⟩
    have hr : (P.lines u).right.castSucc = w.castSucc ↔ (P.lines u).right = w :=
      ⟨fun h => B2Wire.castSucc_injective h, fun h => congrArg B2Wire.castSucc h⟩
    simp [hl, hr]
  rw [hprev, B2Program.lines_gate_last]
  simp only [B2Gate.mapWires]
  have hl : line.left.castSucc = w.castSucc ↔ line.left = w :=
    ⟨fun h => B2Wire.castSucc_injective h, fun h => congrArg B2Wire.castSucc h⟩
  have hr : line.right.castSucc = w.castSucc ↔ line.right = w :=
    ⟨fun h => B2Wire.castSucc_injective h, fun h => congrArg B2Wire.castSucc h⟩
  simp only [hl, hr]
  omega

/-- Indicator (`0` or `1`) of whether a symbolic wire equals `.wire _ (.input t)`. -/
def symHits {m k : ℕ} (t : Fin m) : B2SymWire m k → ℕ
  | .wire _ (.input i) => if i = t then 1 else 0
  | _ => 0

@[simp] theorem symHits_const {m k : ℕ} (t : Fin m) (b : Bool) : symHits t (.const b : B2SymWire m k) = 0 := rfl
@[simp] theorem symHits_gate {m k : ℕ} (t : Fin m) (neg : Bool) (u : Fin k) :
    symHits t (.wire neg (.gate u) : B2SymWire m k) = 0 := rfl
@[simp] theorem symHits_castSucc {m k : ℕ} (t : Fin m) (s : B2SymWire m k) :
    symHits t s.castSucc = symHits t s := by
  cases s with
  | const _ => rfl
  | wire _ w => cases w <;> rfl

theorem symHits_eq_one_iff {m k : ℕ} (t : Fin m) (s : B2SymWire m k) :
    symHits t s = 1 ↔ ∃ neg : Bool, s = .wire neg (.input t) := by
  cases s with
  | const _ => simp [symHits]
  | wire neg w =>
      cases w with
      | input i =>
          by_cases h : i = t
          · subst h; simp [symHits]
          · simp [symHits, h]
      | gate _ => simp [symHits]

theorem symHits_le_one {m k : ℕ} (t : Fin m) (s : B2SymWire m k) : symHits t s ≤ 1 := by
  cases s with
  | const _ => simp [symHits]
  | wire _ w =>
      cases w with
      | input i => simp only [symHits]; split_ifs <;> omega
      | gate _ => simp [symHits]

private theorem symHits_b2SymUnary_le {m k : ℕ} (t : Fin m) (f : Bool → Bool) (w : B2Wire m k)
    (neg : Bool) :
    symHits t (b2SymUnary f w) ≤ symHits t (.wire neg w) := by
  unfold b2SymUnary
  split_ifs
  · simp [symHits]
  · cases w <;> simp [symHits]

private theorem symHits_b2SimplifyGate_elim_le {m g m' k : ℕ} (t : Fin m')
    (env : B2Wire m g → B2SymWire m' k) (line : B2Gate m g) (val : B2SymWire m' k)
    (h : b2SimplifyGate env line = .elim val) :
    symHits t val ≤ symHits t (env line.left) + symHits t (env line.right) := by
  unfold b2SimplifyGate at h
  cases h1 : env line.left with
  | const c₁ =>
      cases h2 : env line.right with
      | const c₂ =>
          simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at h
          subst h; simp [symHits]
      | wire neg₂ w₂ =>
          simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at h
          subst h
          have hle := symHits_b2SymUnary_le t (fun b => line.op c₁ (xor neg₂ b)) w₂ neg₂
          omega
  | wire neg₁ w₁ =>
      cases h2 : env line.right with
      | const c₂ =>
          simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at h
          subst h
          have hle := symHits_b2SymUnary_le t (fun a => line.op (xor neg₁ a) c₂) w₁ neg₁
          omega
      | wire neg₂ w₂ =>
          simp only [h1, h2] at h
          split_ifs at h with hweq hdep2 hdep1
          · injection h with hv; subst hv
            have hle := symHits_b2SymUnary_le t (fun a => line.op.flipInputs neg₁ neg₂ a a) w₁ neg₁
            omega
          · injection h with hv; subst hv
            have hle := symHits_b2SymUnary_le t (fun a => line.op.flipInputs neg₁ neg₂ a false) w₁ neg₁
            omega
          · injection h with hv; subst hv
            have hle := symHits_b2SymUnary_le t (fun b => line.op.flipInputs neg₁ neg₂ false b) w₂ neg₂
            omega

private theorem b2SimplifyProgramOv_gate_some {m m' g : ℕ} (inMap : Fin m → B2SymWire m' 0)
    (gateOv : Fin (g + 1) → Option Bool) (prev : B2Program m g) (line : B2Gate m g)
    (b : Bool) (hOv : gateOv (Fin.last g) = some b) :
    let prevS := b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev
    b2SimplifyProgramOv inMap gateOv (prev.gate line) =
      { size := prevS.size
        program := prevS.program
        env := b2WireLastCases (.const b) prevS.env
        eliminated := insert (Fin.last g) (prevS.eliminated.map Fin.castSuccEmb) } := by
  dsimp only; rw [b2SimplifyProgramOv]; simp [hOv]

private theorem b2SimplifyProgramOv_gate_elim {m m' g : ℕ} (inMap : Fin m → B2SymWire m' 0)
    (gateOv : Fin (g + 1) → Option Bool) (prev : B2Program m g) (line : B2Gate m g)
    (hOv : gateOv (Fin.last g) = none)
    (val : B2SymWire m' (b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev).size)
    (hsg : b2SimplifyGate (b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev).env line = .elim val) :
    let prevS := b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev
    b2SimplifyProgramOv inMap gateOv (prev.gate line) =
      { size := prevS.size
        program := prevS.program
        env := b2WireLastCases val prevS.env
        eliminated := insert (Fin.last g) (prevS.eliminated.map Fin.castSuccEmb) } := by
  dsimp only; rw [b2SimplifyProgramOv]; simp [hOv, hsg]

private theorem b2SimplifyProgramOv_gate_keep {m m' g : ℕ} (inMap : Fin m → B2SymWire m' 0)
    (gateOv : Fin (g + 1) → Option Bool) (prev : B2Program m g) (line : B2Gate m g)
    (hOv : gateOv (Fin.last g) = none)
    (line' : B2Gate m' (b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev).size)
    (hsg : b2SimplifyGate (b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev).env line = .keep line') :
    let prevS := b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev
    b2SimplifyProgramOv inMap gateOv (prev.gate line) =
      { size := prevS.size + 1
        program := prevS.program.gate line'
        env := b2WireLastCases (.wire false (.gate (Fin.last prevS.size)))
          (fun w => (prevS.env w).castSucc)
        eliminated := prevS.eliminated.map Fin.castSuccEmb } := by
  dsimp only; rw [b2SimplifyProgramOv]; simp [hOv, hsg]

/-- Helper: `symHits t (S.env (.input i)) = symHits t (inMap i)`. -/
theorem b2SimplifyProgramOv_symHits_input {m m' : ℕ} (inMap : Fin m → B2SymWire m' 0)
    (t : Fin m') (i : Fin m) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program m g),
      symHits t ((b2SimplifyProgramOv inMap gateOv P).env (.input i)) = symHits t (inMap i)
  | 0, _, .empty => by simp [b2SimplifyProgramOv]
  | g + 1, gateOv, .gate prev line => by
      have ih := b2SimplifyProgramOv_symHits_input inMap t i (fun u => gateOv u.castSucc) prev
      cases hOv : gateOv (Fin.last g) with
      | some b =>
          rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line b hOv]
          exact ih
      | none =>
          cases hsg : b2SimplifyGate (b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev).env line with
          | elim val =>
              rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv val hsg]
              exact ih
          | keep line' =>
              rw [b2SimplifyProgramOv_gate_keep inMap gateOv prev line hOv line' hsg]
              simp only [b2WireLastCases_input, symHits_castSucc]
              exact ih

/-- **Exact `nlPortDeg` Tracking Under `b2SimplifyProgramOv`:**
If `env` never hits target input `t` on any input actually read in `P`, then `nlPortDeg` of `t`
is `0` and no gate in `S.env` hits `t`! -/
theorem b2SimplifyProgramOv_no_hits_of_zero_ports {m m' : ℕ} (inMap : Fin m → B2SymWire m' 0)
    (t : Fin m') :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program m g),
      (∀ i : Fin m, symHits t (inMap i) = 1 → nlPortDeg P (.input i) = 0) →
      nlPortDeg (b2SimplifyProgramOv inMap gateOv P).program (.input t) = 0 ∧
      ∀ u : Fin g, symHits t ((b2SimplifyProgramOv inMap gateOv P).env (.gate u)) = 0
  | 0, _, .empty, _ => ⟨by simp [b2SimplifyProgramOv, nlPortDeg], fun u => Fin.elim0 u⟩
  | g + 1, gateOv, .gate prev line, hzero => by
      have hzero_prev : ∀ i : Fin m, symHits t (inMap i) = 1 → nlPortDeg prev (.input i) = 0 := by
        intro i hi
        have h1 := hzero i hi
        have h2 := nlPortDeg_gate prev line (.input i)
        change nlPortDeg (prev.gate line) (.input i) = _ at h2
        omega
      obtain ⟨ih_deg, ih_env⟩ :=
        b2SimplifyProgramOv_no_hits_of_zero_ports inMap t (fun u => gateOv u.castSucc) prev hzero_prev
      set prevS := b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev
      have harg_zero : ∀ w : B2Wire m g, w = line.left ∨ w = line.right →
          symHits t (prevS.env w) = 0 := by
        intro w hw
        cases w with
        | input i =>
            have hpos : 0 < nlPortDeg (prev.gate line) (.input i) := by
              have h2 := nlPortDeg_gate prev line (.input i)
              change nlPortDeg (prev.gate line) (.input i) = _ at h2
              rcases hw with hl | hr <;> [rw [← hl] at h2; rw [← hr] at h2] <;> simp at h2 <;> omega
            have hne1 : symHits t (inMap i) ≠ 1 := fun h1 => by
              have := hzero i h1; omega
            rw [b2SimplifyProgramOv_symHits_input]
            have hle := symHits_le_one t (inMap i)
            omega
        | gate u => exact ih_env u
      have hl0 : symHits t (prevS.env line.left) = 0 := harg_zero line.left (Or.inl rfl)
      have hr0 : symHits t (prevS.env line.right) = 0 := harg_zero line.right (Or.inr rfl)
      cases hOv : gateOv (Fin.last g) with
      | some b =>
          rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line b hOv]
          refine ⟨ih_deg, fun u => ?_⟩
          cases u using Fin.lastCases with
          | last => simp [b2WireLastCases_gate_last]
          | cast u' => simpa [b2WireLastCases_gate_castSucc] using ih_env u'
      | none =>
          cases hsg : b2SimplifyGate prevS.env line with
          | elim val =>
              rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv val hsg]
              have hval0 : symHits t val = 0 := by
                have hle := symHits_b2SimplifyGate_elim_le t prevS.env line val hsg
                omega
              refine ⟨ih_deg, fun u => ?_⟩
              cases u using Fin.lastCases with
              | last => simpa [b2WireLastCases_gate_last] using hval0
              | cast u' => simpa [b2WireLastCases_gate_castSucc] using ih_env u'
          | keep line' =>
              rw [b2SimplifyProgramOv_gate_keep inMap gateOv prev line hOv line' hsg]
              have hspec := b2SimplifyGate_keep_spec prevS.env line line' hsg
              rcases hspec.2.2.2.2 with ⟨neg₁, neg₂, hlw, hrw, _⟩
              have hnl : line'.left ≠ .input t := by
                intro heq; rw [hlw, heq] at hl0; simp [symHits] at hl0
              have hnr : line'.right ≠ .input t := by
                intro heq; rw [hrw, heq] at hr0; simp [symHits] at hr0
              have hdeg' : nlPortDeg (prevS.program.gate line') (.input t) = 0 := by
                have h2 := nlPortDeg_gate prevS.program line' (.input t)
                change nlPortDeg (prevS.program.gate line') (.input t) = _ at h2
                simp [hnl, hnr, ih_deg] at h2
                exact h2
              refine ⟨hdeg', fun u => ?_⟩
              cases u using Fin.lastCases with
              | last => simp [b2WireLastCases_gate_last]
              | cast u' =>
                  simp only [b2WireLastCases_gate_castSucc, symHits_castSucc]
                  exact ih_env u'

/-- Helper: if `S.env (.gate u)` hits `t`, then `u ∈ S.eliminated`! -/
theorem b2SimplifyProgramOv_mem_elim_of_symHits_gate {m m' : ℕ} (inMap : Fin m → B2SymWire m' 0)
    (t : Fin m') :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program m g) (u : Fin g),
      symHits t ((b2SimplifyProgramOv inMap gateOv P).env (.gate u)) = 1 →
      u ∈ (b2SimplifyProgramOv inMap gateOv P).eliminated
  | 0, _, .empty, u, _ => Fin.elim0 u
  | g + 1, gateOv, .gate prev line, u, hh => by
      have ih := b2SimplifyProgramOv_mem_elim_of_symHits_gate inMap t (fun v => gateOv v.castSucc) prev
      cases hOv : gateOv (Fin.last g) with
      | some b =>
          rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line b hOv] at hh ⊢
          cases u using Fin.lastCases with
          | last => simp [b2WireLastCases_gate_last] at hh
          | cast u' =>
              simp only [b2WireLastCases_gate_castSucc] at hh
              exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', ih u' hh, rfl⟩)
      | none =>
          cases hsg : b2SimplifyGate (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env line with
          | elim val =>
              rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv val hsg] at hh ⊢
              cases u using Fin.lastCases with
              | last => exact Finset.mem_insert_self _ _
              | cast u' =>
                  simp only [b2WireLastCases_gate_castSucc] at hh
                  exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', ih u' hh, rfl⟩)
          | keep line' =>
              rw [b2SimplifyProgramOv_gate_keep inMap gateOv prev line hOv line' hsg] at hh ⊢
              cases u using Fin.lastCases with
              | last => simp [b2WireLastCases_gate_last] at hh
              | cast u' =>
                  simp only [b2WireLastCases_gate_castSucc, symHits_castSucc] at hh
                  exact Finset.mem_map.mpr ⟨u', ih u' hh, rfl⟩

/-- **Exact Accounting of `nlPortDeg` for Target Input `t`:**
`nlPortDeg S.program (.input t)` equals the sum over non-eliminated gates `u` of `symHits` on
`u`'s two inputs. -/
theorem b2SimplifyProgramOv_nlPortDeg_eq {m m' : ℕ} (inMap : Fin m → B2SymWire m' 0)
    (t : Fin m') :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program m g),
      nlPortDeg (b2SimplifyProgramOv inMap gateOv P).program (.input t) =
        ∑ u : Fin g,
          if u ∈ (b2SimplifyProgramOv inMap gateOv P).eliminated then 0
          else symHits t ((b2SimplifyProgramOv inMap gateOv P).env (P.lines u).left) +
               symHits t ((b2SimplifyProgramOv inMap gateOv P).env (P.lines u).right)
  | 0, _, .empty => by simp [b2SimplifyProgramOv, nlPortDeg]
  | g + 1, gateOv, .gate prev line => by
      have ih := b2SimplifyProgramOv_nlPortDeg_eq inMap t (fun v => gateOv v.castSucc) prev
      set prevS := b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev
      have hcast_in : ∀ (S : Finset (Fin g)) (u' : Fin g),
          u'.castSucc ∈ S.map Fin.castSuccEmb ↔ u' ∈ S := by
        intro S u'
        simp only [Finset.mem_map, Fin.castSuccEmb_apply]
        exact ⟨fun ⟨v, hv, h⟩ => by rw [← Fin.castSucc_injective g h]; exact hv,
               fun hu => ⟨u', hu, rfl⟩⟩
      cases hOv : gateOv (Fin.last g) with
      | some b =>
          rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line b hOv]
          rw [Fin.sum_univ_castSucc]
          simp only [Finset.mem_insert_self, ↓reduceIte, add_zero]
          rw [ih]
          refine Finset.sum_congr rfl fun u' _ => ?_
          have hne : u'.castSucc ≠ Fin.last g := Fin.castSucc_ne_last u'
          simp only [Finset.mem_insert, hne, false_or, hcast_in, B2Program.lines_gate_castSucc,
            B2Gate.mapWires, b2WireLastCases_castSucc]
          rfl
      | none =>
          cases hsg : b2SimplifyGate prevS.env line with
          | elim val =>
              rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv val hsg]
              rw [Fin.sum_univ_castSucc]
              simp only [Finset.mem_insert_self, ↓reduceIte, add_zero]
              rw [ih]
              refine Finset.sum_congr rfl fun u' _ => ?_
              have hne : u'.castSucc ≠ Fin.last g := Fin.castSucc_ne_last u'
              simp only [Finset.mem_insert, hne, false_or, hcast_in, B2Program.lines_gate_castSucc,
                B2Gate.mapWires, b2WireLastCases_castSucc]
              rfl
          | keep line' =>
              rw [b2SimplifyProgramOv_gate_keep inMap gateOv prev line hOv line' hsg]
              have hspec := b2SimplifyGate_keep_spec prevS.env line line' hsg
              rcases hspec.2.2.2.2 with ⟨neg₁, neg₂, hlw, hrw, _⟩
              have hdeg_g := nlPortDeg_gate prevS.program line' (.input t)
              change nlPortDeg (prevS.program.gate line') (.input t) = _ at hdeg_g
              rw [hdeg_g, ih, Fin.sum_univ_castSucc]
              have hnotlast : Fin.last g ∉
                  (b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev).eliminated.map
                    Fin.castSuccEmb := by
                intro h; rcases Finset.mem_map.mp h with ⟨v, _, hv⟩; exact Fin.castSucc_ne_last v hv
              simp only [hnotlast, ↓reduceIte, B2Program.lines_gate_last, B2Gate.mapWires,
                b2WireLastCases_castSucc, symHits_castSucc]
              have hprev_sum :
                  (∑ u' : Fin g,
                    if u'.castSucc ∈
                        (b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev).eliminated.map
                          Fin.castSuccEmb then 0
                    else symHits t (b2WireLastCases (.wire false (.gate (Fin.last prevS.size)))
                          (fun w => (prevS.env w).castSucc) ((prev.gate line).lines u'.castSucc).left) +
                         symHits t (b2WireLastCases (.wire false (.gate (Fin.last prevS.size)))
                          (fun w => (prevS.env w).castSucc) ((prev.gate line).lines u'.castSucc).right)) =
                  ∑ u' : Fin g,
                    if u' ∈ prevS.eliminated then 0
                    else symHits t (prevS.env (prev.lines u').left) +
                         symHits t (prevS.env (prev.lines u').right) := by
                refine Finset.sum_congr rfl fun u' _ => ?_
                simp only [hcast_in, B2Program.lines_gate_castSucc, B2Gate.mapWires,
                  b2WireLastCases_castSucc, symHits_castSucc]
                rfl
              change (∑ u' : Fin g,
                  if u' ∈ prevS.eliminated then 0
                  else symHits t (prevS.env (prev.lines u').left) +
                       symHits t (prevS.env (prev.lines u').right)) +
                  (if line'.left = .input t then 1 else 0) +
                  (if line'.right = .input t then 1 else 0) =
                (∑ u' : Fin g,
                  if u'.castSucc ∈
                      (b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev).eliminated.map
                        Fin.castSuccEmb then 0
                  else symHits t (b2WireLastCases (.wire false (.gate (Fin.last prevS.size)))
                        (fun w => (prevS.env w).castSucc) ((prev.gate line).lines u'.castSucc).left) +
                       symHits t (b2WireLastCases (.wire false (.gate (Fin.last prevS.size)))
                        (fun w => (prevS.env w).castSucc) ((prev.gate line).lines u'.castSucc).right)) +
                (symHits t (prevS.env line.left) + symHits t (prevS.env line.right))
              rw [hprev_sum]
              have hl_eq : (if line'.left = .input t then 1 else 0) = symHits t (prevS.env line.left) := by
                rw [hlw]; cases line'.left with
                | input i => by_cases h : i = t <;> simp [symHits, h]
                | gate _ => simp [symHits]
              have hr_eq : (if line'.right = .input t then 1 else 0) = symHits t (prevS.env line.right) := by
                rw [hrw]; cases line'.right with
                | input i => by_cases h : i = t <;> simp [symHits, h]
                | gate _ => simp [symHits]
              rw [hl_eq, hr_eq]
              omega

/-- **Wire-Hit Propagation Lemma:**
For ANY gate `u : Fin g`, if `symHits t (S.env (.gate u)) = 1`, then `u ∈ S.eliminated` AND
`symHits t (S.env (P.lines u).left) = 1 ∨ symHits t (S.env (P.lines u).right) = 1`! -/
theorem b2SimplifyProgramOv_symHits_gate_pred {m m' : ℕ} (inMap : Fin m → B2SymWire m' 0)
    (t : Fin m') :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program m g) (u : Fin g),
      symHits t ((b2SimplifyProgramOv inMap gateOv P).env (.gate u)) = 1 →
      symHits t ((b2SimplifyProgramOv inMap gateOv P).env (P.lines u).left) = 1 ∨
      symHits t ((b2SimplifyProgramOv inMap gateOv P).env (P.lines u).right) = 1
  | 0, _, .empty, u, _ => Fin.elim0 u
  | g + 1, gateOv, .gate prev line, u, hh => by
      have ih := b2SimplifyProgramOv_symHits_gate_pred inMap t (fun v => gateOv v.castSucc) prev
      set prevS := b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev
      cases hOv : gateOv (Fin.last g) with
      | some b =>
          rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line b hOv] at hh ⊢
          cases u using Fin.lastCases with
          | last => simp [b2WireLastCases_gate_last] at hh
          | cast u' =>
              simp only [b2WireLastCases_gate_castSucc, B2Program.lines_gate_castSucc,
                B2Gate.mapWires, b2WireLastCases_castSucc] at hh ⊢
              exact ih u' hh
      | none =>
          cases hsg : b2SimplifyGate prevS.env line with
          | elim val =>
              rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv val hsg] at hh ⊢
              cases u using Fin.lastCases with
              | last =>
                  simp only [b2WireLastCases_gate_last, B2Program.lines_gate_last,
                    B2Gate.mapWires, b2WireLastCases_castSucc] at hh ⊢
                  have hle := symHits_b2SimplifyGate_elim_le t prevS.env line val hsg
                  have hl := symHits_le_one t (prevS.env line.left)
                  have hr := symHits_le_one t (prevS.env line.right)
                  change symHits t (prevS.env line.left) = 1 ∨ symHits t (prevS.env line.right) = 1
                  omega
              | cast u' =>
                  simp only [b2WireLastCases_gate_castSucc, B2Program.lines_gate_castSucc,
                    B2Gate.mapWires, b2WireLastCases_castSucc] at hh ⊢
                  exact ih u' hh
          | keep line' =>
              rw [b2SimplifyProgramOv_gate_keep inMap gateOv prev line hOv line' hsg] at hh ⊢
              cases u using Fin.lastCases with
              | last => simp [b2WireLastCases_gate_last] at hh
              | cast u' =>
                  simp only [b2WireLastCases_gate_castSucc, symHits_castSucc,
                    B2Program.lines_gate_castSucc, B2Gate.mapWires, b2WireLastCases_castSucc] at hh ⊢
                  exact ih u' hh

/-- **Minimal-Gate Origin Lemma:**
If `symHits t (S.env (.gate u)) = 1` for some gate `u`, then there exists a gate `u₀ ≤ u` with
`symHits t (S.env (.gate u₀)) = 1` (hence `u₀ ∈ S.eliminated`) that DIRECTLY reads an input `i`
with `symHits t (inMap i) = 1`! -/
theorem b2SimplifyProgramOv_exists_direct_hit {m m' g : ℕ} (inMap : Fin m → B2SymWire m' 0)
    (gateOv : Fin g → Option Bool) (P : B2Program m g) (t : Fin m') :
    ∀ (idx : ℕ) (hidx : idx < g),
      symHits t ((b2SimplifyProgramOv inMap gateOv P).env (.gate ⟨idx, hidx⟩)) = 1 →
      ∃ (u₀ : Fin g) (i : Fin m),
        u₀.val ≤ idx ∧
        symHits t ((b2SimplifyProgramOv inMap gateOv P).env (.gate u₀)) = 1 ∧
        symHits t (inMap i) = 1 ∧
        ((P.lines u₀).left = .input i ∨ (P.lines u₀).right = .input i) := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
      intro hidx hh
      let u : Fin g := ⟨idx, hidx⟩
      have hpred := b2SimplifyProgramOv_symHits_gate_pred inMap t gateOv P u hh
      rcases hpred with hl | hr
      · cases hw : (P.lines u).left with
        | input i =>
            rw [hw, b2SimplifyProgramOv_symHits_input] at hl
            exact ⟨u, i, le_refl _, hh, hl, Or.inl hw⟩
        | gate v =>
            rw [hw] at hl
            have hvlt : v.val < idx := by
              have h := P.lines_left_lt u; rw [hw] at h; exact h
            obtain ⟨u₀, i, hle, hhit, hin, hread⟩ := ih v.val hvlt v.isLt hl
            exact ⟨u₀, i, le_trans hle (le_of_lt hvlt), hhit, hin, hread⟩
      · cases hw : (P.lines u).right with
        | input i =>
            rw [hw, b2SimplifyProgramOv_symHits_input] at hr
            exact ⟨u, i, le_refl _, hh, hr, Or.inr hw⟩
        | gate v =>
            rw [hw] at hr
            have hvlt : v.val < idx := by
              have h := P.lines_right_lt u; rw [hw] at h; exact h
            obtain ⟨u₀, i, hle, hhit, hin, hread⟩ := ih v.val hvlt v.isLt hr
            exact ⟨u₀, i, le_trans hle (le_of_lt hvlt), hhit, hin, hread⟩

/-- **Unique-Source `deg ≤ 1` Tracking Theorem (`b2SimplifyProgramOv_unique_source`):**
Suppose target input `t : Fin m'` has a UNIQUE preimage `s : Fin m` under `inMap`
(`∀ i, symHits t (inMap i) = 1 → i = s`), and `s` is read by ONLY ONE gate `u₀ : Fin g` in `P`
(on ONE port: `nlPortDeg P (.input s) = 1`).
Then:
1. If `symHits t (S.env (.gate u₀)) = 0`, then for EVERY gate `u : Fin g`,
   `symHits t (S.env (.gate u)) = 0`, AND `nlPortDeg S.program (.input t) ≤ (if u₀ ∈ S.eliminated then 0 else 1)`.
2. If `symHits t (S.env (.gate u₀)) = 1`, `nlPortDeg P (.gate u₀) = 1` (with unique reader `v₀`),
   and `v₀ ∉ S.eliminated`, then for EVERY `u ≠ u₀`, `symHits t (S.env (.gate u)) = 0`,
   AND `nlPortDeg S.program (.input t) ≤ 1`! -/
theorem b2SimplifyProgramOv_unique_source_no_hit {m m' g : ℕ}
    (inMap : Fin m → B2SymWire m' 0) (gateOv : Fin g → Option Bool) (P : B2Program m g)
    (t : Fin m') (s : Fin m)
    (huniq_in : ∀ i : Fin m, symHits t (inMap i) = 1 → i = s)
    (u₀ : Fin g) (huniq_read : ∀ u : Fin g,
      ((P.lines u).left = .input s ∨ (P.lines u).right = .input s) → u = u₀)
    (hsingle_port : (P.lines u₀).left ≠ .input s ∨ (P.lines u₀).right ≠ .input s)
    (hu0_zero : symHits t ((b2SimplifyProgramOv inMap gateOv P).env (.gate u₀)) = 0) :
    (∀ u : Fin g, symHits t ((b2SimplifyProgramOv inMap gateOv P).env (.gate u)) = 0) ∧
    nlPortDeg (b2SimplifyProgramOv inMap gateOv P).program (.input t) ≤
      if u₀ ∈ (b2SimplifyProgramOv inMap gateOv P).eliminated then 0 else 1 := by
  set S := b2SimplifyProgramOv inMap gateOv P
  have hall_zero : ∀ u : Fin g, symHits t (S.env (.gate u)) = 0 := by
    intro u
    by_contra hne
    have hh : symHits t (S.env (.gate u)) = 1 := by
      have hle := symHits_le_one t (S.env (.gate u)); omega
    obtain ⟨u₁, i, _, hhit1, hin1, hread1⟩ :=
      b2SimplifyProgramOv_exists_direct_hit inMap gateOv P t u.val u.isLt hh
    have his : i = s := huniq_in i hin1
    subst his
    have hu1 : u₁ = u₀ := huniq_read u₁ hread1
    rw [hu1, hu0_zero] at hhit1
    omega
  refine ⟨hall_zero, ?_⟩
  rw [b2SimplifyProgramOv_nlPortDeg_eq]
  have hterm_zero : ∀ u : Fin g, u ≠ u₀ →
      (if u ∈ S.eliminated then 0
       else symHits t (S.env (P.lines u).left) + symHits t (S.env (P.lines u).right)) = 0 := by
    intro u hne
    split_ifs
    · rfl
    · have hl : symHits t (S.env (P.lines u).left) = 0 := by
        cases hw : (P.lines u).left with
        | gate v => exact hall_zero v
        | input i =>
            rw [b2SimplifyProgramOv_symHits_input]
            by_contra h0
            have h1 : symHits t (inMap i) = 1 := by have := symHits_le_one t (inMap i); omega
            have his := huniq_in i h1; subst his
            exact hne (huniq_read u (Or.inl hw))
      have hr : symHits t (S.env (P.lines u).right) = 0 := by
        cases hw : (P.lines u).right with
        | gate v => exact hall_zero v
        | input i =>
            rw [b2SimplifyProgramOv_symHits_input]
            by_contra h0
            have h1 : symHits t (inMap i) = 1 := by have := symHits_le_one t (inMap i); omega
            have his := huniq_in i h1; subst his
            exact hne (huniq_read u (Or.inr hw))
      omega
  rw [Finset.sum_eq_single u₀ (fun u _ hne => hterm_zero u hne) (fun h => absurd (Finset.mem_univ u₀) h)]
  split_ifs with helim
  · omega
  · have hsum_le1 : symHits t (S.env (P.lines u₀).left) + symHits t (S.env (P.lines u₀).right) ≤ 1 := by
      have hnot_s : ∀ w : B2Wire m g, w ≠ .input s → symHits t (S.env w) = 0 := by
        intro w hw
        cases w with
        | gate v => exact hall_zero v
        | input i =>
            rw [b2SimplifyProgramOv_symHits_input]
            by_contra h0
            have h1 : symHits t (inMap i) = 1 := by have := symHits_le_one t (inMap i); omega
            exact hw (congrArg B2Wire.input (huniq_in i h1))
      rcases hsingle_port with hnl | hnr
      · rw [hnot_s _ hnl]; have := symHits_le_one t (S.env (P.lines u₀).right); omega
      · rw [hnot_s _ hnr]; have := symHits_le_one t (S.env (P.lines u₀).left); omega
    exact hsum_le1

/-- **Kept-Sole-Consumer Tracking (`P4B-1` & `double-xy`):**
If `u₀` has a UNIQUE reader `v₀ : Fin g` (`v₀ ∉ S.eliminated`, `v₀` reads `.gate u₀` on at most
one port and doesn't read `.input s`), and NO gate other than `u₀` directly reads `s` (or any
other gate reading `s` has `symHits = 0`), then:
`∀ u ≠ u₀, symHits t (S.env (.gate u)) = 0` AND `nlPortDeg S.program (.input t) ≤ 1`! -/
theorem b2SimplifyProgramOv_sole_consumer_kept {m m' g : ℕ}
    (inMap : Fin m → B2SymWire m' 0) (gateOv : Fin g → Option Bool) (P : B2Program m g)
    (t : Fin m') (s : Fin m)
    (huniq_in : ∀ i : Fin m, symHits t (inMap i) = 1 → i = s)
    (u₀ v₀ : Fin g)
    (hu0_elim : u₀ ∈ (b2SimplifyProgramOv inMap gateOv P).eliminated)
    (hv0_kept : v₀ ∉ (b2SimplifyProgramOv inMap gateOv P).eliminated)
    (hother_s_zero : ∀ u : Fin g, u ≠ u₀ →
      ((P.lines u).left = .input s ∨ (P.lines u).right = .input s) →
      u ∈ (b2SimplifyProgramOv inMap gateOv P).eliminated ∧
      symHits t ((b2SimplifyProgramOv inMap gateOv P).env (.gate u)) = 0)
    (huniq_u0 : ∀ u : Fin g,
      ((P.lines u).left = .gate u₀ ∨ (P.lines u).right = .gate u₀) → u = v₀)
    (hv0_distinct : (P.lines v₀).left ≠ (P.lines v₀).right) :
    (∀ u : Fin g, u ≠ u₀ → symHits t ((b2SimplifyProgramOv inMap gateOv P).env (.gate u)) = 0) ∧
    nlPortDeg (b2SimplifyProgramOv inMap gateOv P).program (.input t) ≤ 1 := by
  set S := b2SimplifyProgramOv inMap gateOv P
  have hv0_zero : symHits t (S.env (.gate v₀)) = 0 := by
    by_contra hne
    have h1 : symHits t (S.env (.gate v₀)) = 1 := by have := symHits_le_one t (S.env (.gate v₀)); omega
    exact hv0_kept (b2SimplifyProgramOv_mem_elim_of_symHits_gate inMap t gateOv P v₀ h1)
  have hother_ne_zero : ∀ (idx : ℕ) (hidx : idx < g),
      (⟨idx, hidx⟩ : Fin g) ≠ u₀ → symHits t (S.env (.gate ⟨idx, hidx⟩)) = 0 := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx hne
        by_cases huv : (⟨idx, hidx⟩ : Fin g) = v₀
        · rw [huv]; exact hv0_zero
        · by_contra hh0
          have hh : symHits t (S.env (.gate ⟨idx, hidx⟩)) = 1 := by
            have := symHits_le_one t (S.env (.gate ⟨idx, hidx⟩)); omega
          have hpred := b2SimplifyProgramOv_symHits_gate_pred inMap t gateOv P ⟨idx, hidx⟩ hh
          have hbad_wire : ∀ w : B2Wire m g,
              w = (P.lines ⟨idx, hidx⟩).left ∨ w = (P.lines ⟨idx, hidx⟩).right →
              symHits t (S.env w) ≠ 1 := by
            intro w hw h1
            cases w with
            | input i =>
                rw [b2SimplifyProgramOv_symHits_input] at h1
                have his := huniq_in i h1; subst his
                have hz := (hother_s_zero ⟨idx, hidx⟩ hne
                  (by rcases hw with hl | hr <;> [exact Or.inl hl.symm; exact Or.inr hr.symm])).2
                omega
            | gate v =>
                have hvlt : v.val < idx := by
                  rcases hw with hl | hr
                  · have h := P.lines_left_lt ⟨idx, hidx⟩; rw [← hl] at h; exact h
                  · have h := P.lines_right_lt ⟨idx, hidx⟩; rw [← hr] at h; exact h
                by_cases hvu0 : v = u₀
                · subst hvu0
                  have := huniq_u0 ⟨idx, hidx⟩
                    (by rcases hw with hl | hr <;> [exact Or.inl hl.symm; exact Or.inr hr.symm])
                  exact huv this
                · have hz := ih v.val hvlt v.isLt hvu0
                  have hv_eq : (⟨v.val, v.isLt⟩ : Fin g) = v := Fin.eta v v.isLt
                  rw [hv_eq] at hz
                  omega
          rcases hpred with hl | hr
          · exact hbad_wire _ (Or.inl rfl) hl
          · exact hbad_wire _ (Or.inr rfl) hr
  have hall_ne : ∀ u : Fin g, u ≠ u₀ → symHits t (S.env (.gate u)) = 0 :=
    fun u hne => hother_ne_zero u.val u.isLt hne
  refine ⟨hall_ne, ?_⟩
  rw [b2SimplifyProgramOv_nlPortDeg_eq]
  have hterm_zero : ∀ u : Fin g, u ≠ v₀ →
      (if u ∈ S.eliminated then 0
       else symHits t (S.env (P.lines u).left) + symHits t (S.env (P.lines u).right)) = 0 := by
    intro u hne
    split_ifs with helim
    · rfl
    · have hu_ne_u0 : u ≠ u₀ := fun h => helim (h ▸ hu0_elim)
      have harg0 : ∀ w : B2Wire m g, w = (P.lines u).left ∨ w = (P.lines u).right →
          symHits t (S.env w) = 0 := by
        intro w hw
        cases w with
        | input i =>
            rw [b2SimplifyProgramOv_symHits_input]
            by_contra h0
            have h1 : symHits t (inMap i) = 1 := by have := symHits_le_one t (inMap i); omega
            have his := huniq_in i h1; subst his
            have he := (hother_s_zero u hu_ne_u0 (by rcases hw with hl | hr <;> [exact Or.inl hl.symm; exact Or.inr hr.symm])).1
            exact helim he
        | gate v =>
            by_cases hvu0 : v = u₀
            · subst hvu0
              exact absurd (huniq_u0 u (by rcases hw with hl | hr <;> [exact Or.inl hl.symm; exact Or.inr hr.symm])) hne
            · exact hall_ne v hvu0
      rw [harg0 _ (Or.inl rfl), harg0 _ (Or.inr rfl)]
  rw [Finset.sum_eq_single v₀ (fun u _ hne => hterm_zero u hne) (fun h => absurd (Finset.mem_univ v₀) h)]
  simp only [hv0_kept, ↓reduceIte]
  have hv0_ne_u0 : v₀ ≠ u₀ := fun h => hv0_kept (h ▸ hu0_elim)
  have hnot_s : (P.lines v₀).left ≠ .input s ∧ (P.lines v₀).right ≠ .input s := by
    constructor <;> intro h
    · exact hv0_kept (hother_s_zero v₀ hv0_ne_u0 (Or.inl h)).1
    · exact hv0_kept (hother_s_zero v₀ hv0_ne_u0 (Or.inr h)).1
  have harg_le : ∀ w : B2Wire m g, w ≠ .gate u₀ → w ≠ .input s → symHits t (S.env w) = 0 := by
    intro w hwu hws
    cases w with
    | gate v => exact hall_ne v (fun h => hwu (congrArg B2Wire.gate h))
    | input i =>
        rw [b2SimplifyProgramOv_symHits_input]
        by_contra h0
        have h1 : symHits t (inMap i) = 1 := by have := symHits_le_one t (inMap i); omega
        exact hws (congrArg B2Wire.input (huniq_in i h1))
  by_cases hl : (P.lines v₀).left = .gate u₀
  · have hr_ne : (P.lines v₀).right ≠ .gate u₀ := fun h => hv0_distinct (hl.trans h.symm)
    rw [harg_le _ hr_ne hnot_s.2]
    have := symHits_le_one t (S.env (P.lines v₀).left); omega
  · rw [harg_le _ hl hnot_s.1]
    have := symHits_le_one t (S.env (P.lines v₀).right); omega

/-- **Degree-2 Kept-Reader Tracking (`y` drops from `deg = 2` to `≤ 1`):**
If `s` is read by ONLY two gates `u₁, u₂` in `P`, `u₁` is eliminated with `symHits t (S.env (.gate u₁)) = 0`,
and `u₂` is KEPT (`u₂ ∉ S.eliminated`, with `left ≠ right`), then:
`∀ u, symHits t (S.env (.gate u)) = 0` AND `nlPortDeg S.program (.input t) ≤ 1`! -/
theorem b2SimplifyProgramOv_deg2_one_elim_one_kept {m m' g : ℕ}
    (inMap : Fin m → B2SymWire m' 0) (gateOv : Fin g → Option Bool) (P : B2Program m g)
    (t : Fin m') (s : Fin m)
    (huniq_in : ∀ i : Fin m, symHits t (inMap i) = 1 → i = s)
    (u₁ u₂ : Fin g)
    (hu1_elim : u₁ ∈ (b2SimplifyProgramOv inMap gateOv P).eliminated)
    (hu1_zero : symHits t ((b2SimplifyProgramOv inMap gateOv P).env (.gate u₁)) = 0)
    (hu2_kept : u₂ ∉ (b2SimplifyProgramOv inMap gateOv P).eliminated)
    (hreads : ∀ u : Fin g,
      ((P.lines u).left = .input s ∨ (P.lines u).right = .input s) → u = u₁ ∨ u = u₂)
    (hu2_distinct : (P.lines u₂).left ≠ (P.lines u₂).right) :
    (∀ u : Fin g, symHits t ((b2SimplifyProgramOv inMap gateOv P).env (.gate u)) = 0) ∧
    nlPortDeg (b2SimplifyProgramOv inMap gateOv P).program (.input t) ≤ 1 := by
  set S := b2SimplifyProgramOv inMap gateOv P
  have hu2_zero : symHits t (S.env (.gate u₂)) = 0 := by
    by_contra hne
    have h1 : symHits t (S.env (.gate u₂)) = 1 := by have := symHits_le_one t (S.env (.gate u₂)); omega
    exact hu2_kept (b2SimplifyProgramOv_mem_elim_of_symHits_gate inMap t gateOv P u₂ h1)
  have hall_zero : ∀ u : Fin g, symHits t (S.env (.gate u)) = 0 := by
    intro u
    by_contra hne
    have h1 : symHits t (S.env (.gate u)) = 1 := by have := symHits_le_one t (S.env (.gate u)); omega
    obtain ⟨u₀, i, _, hhit0, hin0, hread0⟩ :=
      b2SimplifyProgramOv_exists_direct_hit inMap gateOv P t u.val u.isLt h1
    have his := huniq_in i hin0; subst his
    rcases hreads u₀ hread0 with h1e | h2e
    · rw [h1e] at hhit0; rw [hu1_zero] at hhit0; omega
    · rw [h2e] at hhit0; rw [hu2_zero] at hhit0; omega
  refine ⟨hall_zero, ?_⟩
  rw [b2SimplifyProgramOv_nlPortDeg_eq]
  have hterm_zero : ∀ u : Fin g, u ≠ u₂ →
      (if u ∈ S.eliminated then 0
       else symHits t (S.env (P.lines u).left) + symHits t (S.env (P.lines u).right)) = 0 := by
    intro u hne
    split_ifs with helim
    · rfl
    · have harg0 : ∀ w : B2Wire m g, w = (P.lines u).left ∨ w = (P.lines u).right →
          symHits t (S.env w) = 0 := by
        intro w hw
        cases w with
        | gate v => exact hall_zero v
        | input i =>
            rw [b2SimplifyProgramOv_symHits_input]
            by_contra h0
            have h1 : symHits t (inMap i) = 1 := by have := symHits_le_one t (inMap i); omega
            have his := huniq_in i h1; subst his
            rcases hreads u (by rcases hw with hl | hr <;> [exact Or.inl hl.symm; exact Or.inr hr.symm]) with rfl | rfl
            · exact helim hu1_elim
            · exact hne rfl
      rw [harg0 _ (Or.inl rfl), harg0 _ (Or.inr rfl)]
  rw [Finset.sum_eq_single u₂ (fun u _ hne => hterm_zero u hne) (fun h => absurd (Finset.mem_univ u₂) h)]
  simp only [hu2_kept, ↓reduceIte]
  have hnot_s : ∀ w : B2Wire m g, w ≠ .input s → symHits t (S.env w) = 0 := by
    intro w hw
    cases w with
    | gate v => exact hall_zero v
    | input i =>
        rw [b2SimplifyProgramOv_symHits_input]
        by_contra h0
        have h1 : symHits t (inMap i) = 1 := by have := symHits_le_one t (inMap i); omega
        exact hw (congrArg B2Wire.input (huniq_in i h1))
  by_cases hl : (P.lines u₂).left = .input s
  · have hr_ne : (P.lines u₂).right ≠ .input s := fun h => hu2_distinct (hl.trans h.symm)
    rw [hnot_s _ hr_ne]
    have := symHits_le_one t (S.env (P.lines u₂).left); omega
  · rw [hnot_s _ hl]
    have := symHits_le_one t (S.env (P.lines u₂).right); omega

/-- **Master `Bumped`-Set Cardinality Injection Lemma (`bumped_card_le_badElim`):**
Whenever every bumped variable `y ∈ Bumped` has a witness gate `u ∈ BadElim` whose `S.env (.gate u)`
hits `.input (Fin.castAdd L' y)`, `Bumped.card ≤ BadElim.card` (since `S.env (.gate u)` can equal
`.wire _ (.input (castAdd L' y))` for AT MOST ONE `y`!). -/
theorem bumped_card_le_badElim {n L' m g k : ℕ}
    (env : B2Wire m g → B2SymWire (n + L') k)
    (Bumped : Finset (Fin n)) (BadElim : Finset (Fin g))
    (hwit : ∀ y ∈ Bumped, ∃ u ∈ BadElim, symHits (Fin.castAdd L' y) (env (.gate u)) = 1) :
    Bumped.card ≤ BadElim.card := by
  classical
  choose f hf_mem hf_hit using hwit
  let φ : { y // y ∈ Bumped } → { u // u ∈ BadElim } := fun y => ⟨f y.1 y.2, hf_mem y.1 y.2⟩
  have hφ_inj : Function.Injective φ := by
    intro y₁ y₂ heq
    have hfeq : f y₁.1 y₁.2 = f y₂.1 y₂.2 := congrArg Subtype.val heq
    rcases (symHits_eq_one_iff _ _).mp (hf_hit y₁.1 y₁.2) with ⟨neg₁, he1⟩
    rcases (symHits_eq_one_iff _ _).mp (hf_hit y₂.1 y₂.2) with ⟨neg₂, he2⟩
    rw [hfeq] at he1
    have hw := he1.symm.trans he2
    injection hw with _ hwire
    injection hwire with hfin
    exact Subtype.ext (Fin.ext (by simpa using congrArg Fin.val hfin))
  simpa using Fintype.card_le_of_injective φ hφ_inj

/-! ### 2.5 `LinLayer` Substitution & Width-`≤ 2` Simplification Primitives -/

/-- Substitute a linear wire `w_old : LinWire n L` by constant `b` inside a `LinEq n L`. -/
def LinEq.substConst {n L : ℕ} (e : LinEq n L) (w_old : LinWire n L) (b : Bool) : LinEq n L :=
  if w_old ∈ e.wires then ⟨e.wires.erase w_old, xor e.const b⟩ else e

theorem LinEq.evalZ2_substConst {n L : ℕ} (e : LinEq n L) (w_old : LinWire n L) (b : Bool)
    (x : Fin n → Bool) (g : Fin L → Bool) (hval : Sum.elim x g w_old = b) :
    (e.substConst w_old b).evalZ2 x g = e.evalZ2 x g := by
  unfold LinEq.substConst LinEq.evalZ2
  by_cases hw : w_old ∈ e.wires
  · simp only [hw, ↓reduceIte, boolToZ2_xor]
    rw [← Finset.add_sum_erase e.wires (fun w => boolToZ2 (Sum.elim x g w)) hw, hval]
    ring
  · simp [hw]

theorem LinEq.substConst_card_le {n L : ℕ} (e : LinEq n L) (w_old : LinWire n L) (b : Bool) :
    (e.substConst w_old b).wires.card ≤ e.wires.card := by
  unfold LinEq.substConst
  split_ifs
  · exact Finset.card_erase_le
  · exact le_refl _

theorem LinEq.substConst_card_lt {n L : ℕ} (e : LinEq n L) (w_old : LinWire n L) (b : Bool)
    (hw : w_old ∈ e.wires) :
    (e.substConst w_old b).wires.card + 1 = e.wires.card := by
  unfold LinEq.substConst
  simp only [hw, ↓reduceIte]
  exact Finset.card_erase_add_one hw

/-- Substitute `w_old` by `w_new ⊕ b` inside a `LinEq n L` (cancelling `w_new` if already present!). -/
def LinEq.substWire {n L : ℕ} (e : LinEq n L) (w_old w_new : LinWire n L) (b : Bool) :
    LinEq n L :=
  if w_old ∈ e.wires then
    ⟨symmDiff (e.wires.erase w_old) {w_new}, xor e.const b⟩
  else e

theorem LinEq.evalZ2_substWire {n L : ℕ} (e : LinEq n L) (w_old w_new : LinWire n L) (b : Bool)
    (x : Fin n → Bool) (g : Fin L → Bool)
    (hval : Sum.elim x g w_old = xor (Sum.elim x g w_new) b) :
    (e.substWire w_old w_new b).evalZ2 x g = e.evalZ2 x g := by
  unfold LinEq.substWire LinEq.evalZ2
  by_cases hw : w_old ∈ e.wires
  · simp only [hw, ↓reduceIte, boolToZ2_xor, z2_sum_symmDiff, Finset.sum_singleton]
    rw [← Finset.add_sum_erase e.wires (fun w => boolToZ2 (Sum.elim x g w)) hw, hval, boolToZ2_xor]
    ring
  · simp [hw]

theorem LinEq.substWire_card_le {n L : ℕ} (e : LinEq n L) (w_old w_new : LinWire n L) (b : Bool) :
    (e.substWire w_old w_new b).wires.card ≤ e.wires.card := by
  unfold LinEq.substWire
  split_ifs with hw
  · have hsub : symmDiff (e.wires.erase w_old) {w_new} ⊆ insert w_new (e.wires.erase w_old) := by
      intro w h
      rcases Finset.mem_symmDiff.mp h with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Finset.mem_insert_of_mem h1
      · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_insert_self _ _
    calc (symmDiff (e.wires.erase w_old) {w_new}).card
        ≤ (insert w_new (e.wires.erase w_old)).card := Finset.card_le_card hsub
      _ ≤ (e.wires.erase w_old).card + 1 := Finset.card_insert_le _ _
      _ = e.wires.card := Finset.card_erase_add_one hw
  · exact le_refl _

theorem LinEq.notMem_substWire_self {n L : ℕ} (e : LinEq n L) (w_old w_new : LinWire n L)
    (b : Bool) (hne : w_new ≠ w_old) :
    w_old ∉ (e.substWire w_old w_new b).wires := by
  unfold LinEq.substWire
  split_ifs with hw
  · intro h
    rcases Finset.mem_symmDiff.mp h with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact (Finset.mem_erase.mp h1).1 rfl
    · exact hne (Finset.mem_singleton.mp h2).symm
  · exact hw

/-- Explicit index contraction `Fin (L + 1) \ {u₀} → Fin L` (left inverse of `u₀.succAbove`). -/
def finDrop {L : ℕ} (u₀ u : Fin (L + 1)) (hne : u ≠ u₀) : Fin L :=
  if h : u.val < u₀.val then ⟨u.val, by have := u₀.isLt; omega⟩
  else ⟨u.val - 1, by
    have := u.isLt; have := u₀.isLt
    have hval : u.val ≠ u₀.val := fun e => hne (Fin.ext e)
    omega⟩

theorem succAbove_finDrop {L : ℕ} (u₀ u : Fin (L + 1)) (hne : u ≠ u₀) :
    u₀.succAbove (finDrop u₀ u hne) = u := by
  apply Fin.ext
  unfold finDrop Fin.succAbove
  split_ifs with h1 h2 h3
  · simp
  · exfalso
    have : (⟨u.val, by have := u₀.isLt; omega⟩ : Fin L).castSucc < u₀ := h1
    exact h2 this
  · exfalso
    have hval : u.val ≠ u₀.val := fun e => hne (Fin.ext e)
    have hlt : u.val - 1 < u₀.val := h3
    omega
  · have hval : u.val ≠ u₀.val := fun e => hne (Fin.ext e)
    simp; omega

theorem finDrop_succAbove {L : ℕ} (u₀ : Fin (L + 1)) (v : Fin L) :
    finDrop u₀ (u₀.succAbove v) (Fin.succAbove_ne u₀ v) = v := by
  apply Fin.succAbove_right_injective (p := u₀)
  exact succAbove_finDrop u₀ (u₀.succAbove v) (Fin.succAbove_ne u₀ v)

/-- Drop internal linear wire `u₀ : Fin (L + 1)` from a `LinWire n (L + 1)`. -/
def dropLinWire {n L : ℕ} (u₀ : Fin (L + 1)) (w : LinWire n (L + 1)) : Option (LinWire n L) :=
  match w with
  | .inl i => some (.inl i)
  | .inr u =>
      if h : u = u₀ then none
      else some (.inr (finDrop u₀ u h))

/-- Reindex a `LinEq n (L + 1)` into `LinEq n L` assuming `.inr u₀ ∉ e.wires`. -/
def LinEq.dropVar {n L : ℕ} (u₀ : Fin (L + 1)) (e : LinEq n (L + 1)) : LinEq n L :=
  ⟨e.wires.biUnion fun w =>
      match dropLinWire u₀ w with
      | none => ∅
      | some w' => {w'},
   e.const⟩

theorem LinEq.mem_dropVar_iff {n L : ℕ} (u₀ : Fin (L + 1)) (e : LinEq n (L + 1))
    (w' : LinWire n L) :
    w' ∈ (e.dropVar u₀).wires ↔
      match w' with
      | .inl i => .inl i ∈ e.wires
      | .inr u => .inr (u₀.succAbove u) ∈ e.wires := by
  unfold LinEq.dropVar
  simp only [Finset.mem_biUnion]
  cases w' with
  | inl i =>
      constructor
      · rintro ⟨w, hw, hm⟩
        cases w with
        | inl k =>
            simp only [dropLinWire, Finset.mem_singleton] at hm
            injection hm with h1; subst h1; exact hw
        | inr u =>
            simp only [dropLinWire] at hm
            split_ifs at hm <;> simp at hm
      · intro hi
        exact ⟨.inl i, hi, by simp [dropLinWire]⟩
  | inr u =>
      constructor
      · rintro ⟨w, hw, hm⟩
        cases w with
        | inl k => simp [dropLinWire] at hm
        | inr v =>
            simp only [dropLinWire] at hm
            split_ifs at hm with hv
            · simp at hm
            · simp only [Finset.mem_singleton] at hm
              injection hm with h1
              have h2 := congrArg u₀.succAbove h1
              rw [succAbove_finDrop u₀ v hv] at h2
              simpa [h2] using hw
      · intro hu
        refine ⟨.inr (u₀.succAbove u), hu, ?_⟩
        have hne : u₀.succAbove u ≠ u₀ := Fin.succAbove_ne u₀ u
        simp [dropLinWire, hne, finDrop_succAbove]

theorem LinEq.dropVar_card_le {n L : ℕ} (u₀ : Fin (L + 1)) (e : LinEq n (L + 1)) :
    (e.dropVar u₀).wires.card ≤ e.wires.card := by
  let lift : LinWire n L → LinWire n (L + 1) :=
    fun w' => match w' with | .inl i => .inl i | .inr u => .inr (u₀.succAbove u)
  have hlift_inj : Function.Injective lift := by
    intro a b h
    cases a with
    | inl i => cases b <;> simp [lift] at h; rw [h]
    | inr u =>
        cases b with
        | inl j => simp [lift] at h
        | inr v =>
            simp only [lift, Sum.inr.injEq] at h
            exact congrArg Sum.inr (Fin.succAbove_right_injective h)
  have hsub : (e.dropVar u₀).wires.image lift ⊆ e.wires := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨w', hw', rfl⟩
    have hm := (LinEq.mem_dropVar_iff u₀ e w').mp hw'
    cases w' <;> exact hm
  rw [← Finset.card_image_of_injective (e.dropVar u₀).wires hlift_inj]
  exact Finset.card_le_card hsub

theorem LinEq.mem_dropVar_inl_iff {n L : ℕ} (u₀ : Fin (L + 1)) (e : LinEq n (L + 1)) (i : Fin n) :
    .inl i ∈ (e.dropVar u₀).wires ↔ .inl i ∈ e.wires :=
  LinEq.mem_dropVar_iff u₀ e (.inl i)

theorem LinEq.evalZ2_dropVar {n L : ℕ} (u₀ : Fin (L + 1)) (e : LinEq n (L + 1))
    (hnot : .inr u₀ ∉ e.wires) (x : Fin n → Bool) (g : Fin L → Bool) (b₀ : Bool) :
    (e.dropVar u₀).evalZ2 x g =
      e.evalZ2 x (Fin.insertNth u₀ b₀ g) := by
  unfold LinEq.evalZ2
  congr 1
  refine Finset.sum_nbij
    (fun w' => match w' with | .inl i => .inl i | .inr u => .inr (u₀.succAbove u))
    ?_ ?_ ?_ ?_
  · intro w' hw'
    have hm := (LinEq.mem_dropVar_iff u₀ e w').mp hw'
    cases w' <;> exact hm
  · intro a _ b _ h
    cases a with
    | inl i => cases b <;> simp at h; rw [h]
    | inr u =>
        cases b with
        | inl j => simp at h
        | inr v =>
            simp only [Sum.inr.injEq] at h
            exact congrArg Sum.inr (Fin.succAbove_right_injective h)
  · intro w hw
    cases w with
    | inl i => exact ⟨.inl i, Finset.mem_coe.mpr ((LinEq.mem_dropVar_iff u₀ e (.inl i)).mpr hw), rfl⟩
    | inr u =>
        have hne : u ≠ u₀ := fun h => hnot (h ▸ hw)
        refine ⟨.inr (finDrop u₀ u hne), ?_, by simp [succAbove_finDrop]⟩
        exact Finset.mem_coe.mpr ((LinEq.mem_dropVar_iff u₀ e (.inr (finDrop u₀ u hne))).mpr
          (by simpa [succAbove_finDrop] using hw))
  · intro w' _
    cases w' with
    | inl i => rfl
    | inr u => simp [Fin.insertNth_apply_succAbove]

/-! ## Section 3: Normalization Rules `N1–N4` & Paul's Fan-Out-`k` `XOR` Diamond Erasure (`N6`) -/

/-! ### 3.1 Constructive `B2Program` Surgery & `LinLayer` Helpers with Exact Degree Conservation -/

/-- Drop gate wire `u` from any `w : B2Wire m (g + 1)` with `w ≠ .gate u`. -/
def dropGateWireOfNe {m g : ℕ} (u : Fin (g + 1)) :
    (w : B2Wire m (g + 1)) → w ≠ .gate u → B2Wire m g
  | .input i, _ => .input i
  | .gate v, hw => .gate (finDrop u v (fun h => hw (congrArg B2Wire.gate h)))

@[simp] theorem dropGateWireOfNe_input {m g : ℕ} (u : Fin (g + 1)) (i : Fin m)
    (h : B2Wire.input i ≠ .gate u) :
    dropGateWireOfNe u (.input i) h = .input i := rfl

theorem dropGateWireOfNe_injective {m g : ℕ} (u : Fin (g + 1))
    {w₁ w₂ : B2Wire m (g + 1)} (h₁ : w₁ ≠ .gate u) (h₂ : w₂ ≠ .gate u)
    (heq : dropGateWireOfNe u w₁ h₁ = dropGateWireOfNe u w₂ h₂) : w₁ = w₂ := by
  cases w₁ with
  | input i =>
      cases w₂ with
      | input j => simp [dropGateWireOfNe] at heq; rw [heq]
      | gate v => simp [dropGateWireOfNe] at heq
  | gate v₁ =>
      cases w₂ with
      | input j => simp [dropGateWireOfNe] at heq
      | gate v₂ =>
          simp only [dropGateWireOfNe, B2Wire.gate.injEq] at heq
          have hv1 : v₁ ≠ u := fun h => h₁ (congrArg B2Wire.gate h)
          have hv2 : v₂ ≠ u := fun h => h₂ (congrArg B2Wire.gate h)
          have h3 := congrArg u.succAbove heq
          rw [succAbove_finDrop u v₁ hv1, succAbove_finDrop u v₂ hv2] at h3
          rw [h3]

private theorem finDrop_castSucc_of_ne {g : ℕ} (u' v' : Fin (g + 1)) (hne : v' ≠ u') :
    finDrop u'.castSucc v'.castSucc (fun h => hne (Fin.castSucc_injective (g + 1) h)) =
      (finDrop u' v' hne).castSucc := by
  apply Fin.ext
  unfold finDrop
  simp only [Fin.val_castSucc]
  split_ifs <;> rfl

/-- Constructive dead-gate deletion on `B2Program m (g + 1)` with EXACT `nlPortDeg` conservation
for EVERY input `i : Fin m` (and zero `0 < m` assumption!). -/
theorem b2_deleteDeadGate_exact {m : ℕ} :
    ∀ {g : ℕ} (P : B2Program m (g + 1)) (u : Fin (g + 1))
      (_hdead : ∀ v : Fin (g + 1), (P.lines v).left ≠ .gate u ∧ (P.lines v).right ≠ .gate u),
      ∃ Q : B2Program m g,
        (∀ x w (hw : w ≠ .gate u), Q.trace x (dropGateWireOfNe u w hw) = P.trace x w) ∧
        (∀ i : Fin m,
          nlPortDeg Q (.input i) +
            (if (P.lines u).left = .input i then 1 else 0) +
            (if (P.lines u).right = .input i then 1 else 0) = nlPortDeg P (.input i))
  | 0, .gate .empty line, u, _ => by
      have hu : u = Fin.last 0 := Fin.ext (by have := u.isLt; simp)
      subst hu
      refine ⟨.empty, ?_, ?_⟩
      · intro x w hw
        cases w with
        | input i => rfl
        | gate v =>
            have hv : v = Fin.last 0 := Fin.ext (by have := v.isLt; simp)
            exact absurd (congrArg B2Wire.gate hv) hw
      · intro i
        have h1 := nlPortDeg_gate B2Program.empty line (.input i)
        change nlPortDeg (B2Program.empty.gate line) (.input i) = _ at h1
        have h0 : nlPortDeg (B2Program.empty (n := m)) (.input i) = 0 := by simp [nlPortDeg]
        simp only [B2Program.lines_gate_last, B2Gate.mapWires]
        have hl : line.left.castSucc = .input i ↔ line.left = .input i :=
          ⟨fun h => B2Wire.castSucc_injective h, fun h => congrArg B2Wire.castSucc h⟩
        have hr : line.right.castSucc = .input i ↔ line.right = .input i :=
          ⟨fun h => B2Wire.castSucc_injective h, fun h => congrArg B2Wire.castSucc h⟩
        simp only [hl, hr]
        omega
  | g + 1, .gate prev line, u, hdead => by
      cases u using Fin.lastCases with
      | last =>
          refine ⟨prev, ?_, ?_⟩
          · intro x w hw
            cases w with
            | input i => rfl
            | gate v =>
                cases v using Fin.lastCases with
                | last => exact absurd rfl hw
                | cast v' =>
                    have hfd : finDrop (Fin.last (g + 1)) v'.castSucc (Fin.castSucc_ne_last v') = v' := by
                      apply Fin.ext; unfold finDrop; simp [v'.isLt]
                    simp [dropGateWireOfNe, hfd]
          · intro i
            have h1 := nlPortDeg_gate prev line (.input i)
            change nlPortDeg (prev.gate line) (.input i) = _ at h1
            simp only [B2Program.lines_gate_last, B2Gate.mapWires]
            have hl : line.left.castSucc = .input i ↔ line.left = .input i :=
              ⟨fun h => B2Wire.castSucc_injective h, fun h => congrArg B2Wire.castSucc h⟩
            have hr : line.right.castSucc = .input i ↔ line.right = .input i :=
              ⟨fun h => B2Wire.castSucc_injective h, fun h => congrArg B2Wire.castSucc h⟩
            simp only [hl, hr]
            omega
      | cast u' =>
          have hdead_line : line.left ≠ .gate u' ∧ line.right ≠ .gate u' := by
            have h1 := hdead (Fin.last (g + 1))
            simp only [B2Program.lines_gate_last, B2Gate.mapWires] at h1
            exact ⟨fun h => h1.1 (by rw [h]; rfl), fun h => h1.2 (by rw [h]; rfl)⟩
          have hdead_prev : ∀ v : Fin (g + 1),
              (prev.lines v).left ≠ .gate u' ∧ (prev.lines v).right ≠ .gate u' := by
            intro v
            have h1 := hdead v.castSucc
            simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires] at h1
            exact ⟨fun h => h1.1 (by rw [h]; rfl), fun h => h1.2 (by rw [h]; rfl)⟩
          obtain ⟨Q₀, hQ₀_tr, hQ₀_deg⟩ := b2_deleteDeadGate_exact prev u' hdead_prev
          let line' : B2Gate m g :=
            ⟨line.op, dropGateWireOfNe u' line.left hdead_line.1,
                      dropGateWireOfNe u' line.right hdead_line.2⟩
          refine ⟨Q₀.gate line', ?_, ?_⟩
          · intro x w hw
            cases w with
            | input i => rfl
            | gate v =>
                cases v using Fin.lastCases with
                | last =>
                    have hfd : finDrop u'.castSucc (Fin.last (g + 1))
                        (fun h => hw (congrArg B2Wire.gate h)) = Fin.last g := by
                      apply Fin.ext; unfold finDrop
                      have hlt : ¬ (g + 1 < u'.val) := by have := u'.isLt; omega
                      simp [hlt]
                    change (Q₀.gate line').eval x (finDrop u'.castSucc (Fin.last (g + 1)) _) =
                      (prev.gate line).eval x (Fin.last (g + 1))
                    rw [hfd, B2Program.eval_gate_last, B2Program.eval_gate_last]
                    dsimp only [line']
                    rw [hQ₀_tr x line.left hdead_line.1, hQ₀_tr x line.right hdead_line.2]
                | cast v' =>
                    have hvne : v' ≠ u' := fun h => hw (congrArg B2Wire.gate (congrArg Fin.castSucc h))
                    have hfd := finDrop_castSucc_of_ne u' v' hvne
                    change (Q₀.gate line').eval x (finDrop u'.castSucc v'.castSucc _) =
                      (prev.gate line).eval x v'.castSucc
                    rw [hfd, B2Program.eval_gate_castSucc, B2Program.eval_gate_castSucc]
                    simpa [dropGateWireOfNe] using hQ₀_tr x (.gate v') (fun h => hvne (B2Wire.gate.inj h))
          · intro i
            have hdegQ := nlPortDeg_gate Q₀ line' (.input i)
            change nlPortDeg (Q₀.gate line') (.input i) = _ at hdegQ
            have hdegP := nlPortDeg_gate prev line (.input i)
            change nlPortDeg (prev.gate line) (.input i) = _ at hdegP
            have hl' : line'.left = .input i ↔ line.left = .input i := by
              constructor
              · intro h; exact dropGateWireOfNe_injective u' hdead_line.1 (by intro hc; cases hc) h
              · intro h; simp [line', h]
            have hr' : line'.right = .input i ↔ line.right = .input i := by
              constructor
              · intro h; exact dropGateWireOfNe_injective u' hdead_line.2 (by intro hc; cases hc) h
              · intro h; simp [line', h]
            have hlu : ((prev.gate line).lines u'.castSucc).left = .input i ↔ (prev.lines u').left = .input i := by
              simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires]
              exact ⟨fun h => B2Wire.castSucc_injective h, fun h => congrArg B2Wire.castSucc h⟩
            have hru : ((prev.gate line).lines u'.castSucc).right = .input i ↔ (prev.lines u').right = .input i := by
              simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires]
              exact ⟨fun h => B2Wire.castSucc_injective h, fun h => congrArg B2Wire.castSucc h⟩
            have hprev := hQ₀_deg i
            simp only [hl', hr'] at hdegQ
            simp only [hlu, hru]
            omega

/-- Rewrite every occurrence of `.gate B` in `P : B2Program m g` with a strictly earlier wire
`w_rep` (`b2WireLt w_rep B`), flipping the consumer gate's polarity by `pol` on each rewritten port!
Crucially:
- After rewriting, `.gate B` has ZERO readers in `Q` (it is DEAD!).
- If `w_rep` is a gate wire (`.gate _`), `nlPortDeg Q (.input i) = nlPortDeg P (.input i)`
  for EVERY `i : Fin m` (100% EXACT conservation)!
- Used directly by BOTH CSE (`N2`) AND Paul's Rule `N6`! -/
theorem b2_substGateWire_exact {m : ℕ} :
    ∀ {g : ℕ} (P : B2Program m g) (B : Fin g) (w_rep : B2Wire m g) (pol : Bool)
      (_hlt : b2WireLt w_rep B),
      ∃ Q : B2Program m g,
        (∀ v : Fin g, (Q.lines v).left ≠ .gate B ∧ (Q.lines v).right ≠ .gate B) ∧
        (∀ v : Fin g,
          Q.lines v =
            ⟨(P.lines v).op.flipInputs
                (if (P.lines v).left = .gate B then pol else false)
                (if (P.lines v).right = .gate B then pol else false),
              if (P.lines v).left = .gate B then w_rep else (P.lines v).left,
              if (P.lines v).right = .gate B then w_rep else (P.lines v).right⟩)
  | 0, .empty, B, _, _, _ => Fin.elim0 B
  | g + 1, .gate prev line, B, w_rep, pol, hlt => by
      cases B using Fin.lastCases with
      | last =>
          -- No gate in `prev.gate line` can read `.gate (Fin.last g)` by acyclicity!
          refine ⟨prev.gate line, ?_, ?_⟩
          · intro v
            have h1 := (prev.gate line).lines_left_lt v
            have h2 := (prev.gate line).lines_right_lt v
            constructor <;> intro h
            · rw [h] at h1; change g < v.val at h1; have := v.isLt; omega
            · rw [h] at h2; change g < v.val at h2; have := v.isLt; omega
          · intro v
            have h1 := (prev.gate line).lines_left_lt v
            have h2 := (prev.gate line).lines_right_lt v
            have hnl : ((prev.gate line).lines v).left ≠ .gate (Fin.last g) := by
              intro h; rw [h] at h1; change g < v.val at h1; have := v.isLt; omega
            have hnr : ((prev.gate line).lines v).right ≠ .gate (Fin.last g) := by
              intro h; rw [h] at h2; change g < v.val at h2; have := v.isLt; omega
            simp only [hnl, hnr, ↓reduceIte]
            cases hline : (prev.gate line).lines v with
            | mk op l r =>
                congr 1
                funext a b; simp [B2Op.flipInputs]
      | cast B' =>
          have hcast : ∃ w₀ : B2Wire m g, w_rep = w₀.castSucc ∧ b2WireLt w₀ B' := by
            cases w_rep with
            | input i => exact ⟨.input i, rfl, trivial⟩
            | gate v =>
                have hvlt : v.val < B'.val := hlt
                exact ⟨.gate ⟨v.val, lt_trans hvlt B'.isLt⟩, rfl, hvlt⟩
          obtain ⟨w₀, rfl, hlt₀⟩ := hcast
          obtain ⟨Q₀, hQ₀_dead, hQ₀_lines⟩ := b2_substGateWire_exact prev B' w₀ pol hlt₀
          let line' : B2Gate m g :=
            ⟨line.op.flipInputs
                (if line.left = .gate B' then pol else false)
                (if line.right = .gate B' then pol else false),
              if line.left = .gate B' then w₀ else line.left,
              if line.right = .gate B' then w₀ else line.right⟩
          have hw0_ne : w₀ ≠ .gate B' := by
            intro h; rw [h] at hlt₀; change B'.val < B'.val at hlt₀; omega
          refine ⟨Q₀.gate line', ?_, ?_⟩
          · intro v
            cases v using Fin.lastCases with
            | last =>
                simp only [B2Program.lines_gate_last, B2Gate.mapWires, line']
                constructor <;> split_ifs with h
                · exact fun heq => hw0_ne (B2Wire.castSucc_injective heq)
                · exact fun heq => h (B2Wire.castSucc_injective heq)
                · exact fun heq => hw0_ne (B2Wire.castSucc_injective heq)
                · exact fun heq => h (B2Wire.castSucc_injective heq)
            | cast v' =>
                simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires]
                have hd := hQ₀_dead v'
                exact ⟨fun heq => hd.1 (B2Wire.castSucc_injective heq),
                       fun heq => hd.2 (B2Wire.castSucc_injective heq)⟩
          · intro v
            cases v using Fin.lastCases with
            | last =>
                simp only [B2Program.lines_gate_last, B2Gate.mapWires, line']
                have hl : line.left.castSucc = .gate B'.castSucc ↔ line.left = .gate B' :=
                  ⟨fun h => B2Wire.castSucc_injective h, fun h => congrArg B2Wire.castSucc h⟩
                have hr : line.right.castSucc = .gate B'.castSucc ↔ line.right = .gate B' :=
                  ⟨fun h => B2Wire.castSucc_injective h, fun h => congrArg B2Wire.castSucc h⟩
                simp only [hl, hr]
                congr 1 <;> split_ifs <;> rfl
            | cast v' =>
                simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires, hQ₀_lines v']
                have hl : (prev.lines v').left.castSucc = .gate B'.castSucc ↔ (prev.lines v').left = .gate B' :=
                  ⟨fun h => B2Wire.castSucc_injective h, fun h => congrArg B2Wire.castSucc h⟩
                have hr : (prev.lines v').right.castSucc = .gate B'.castSucc ↔ (prev.lines v').right = .gate B' :=
                  ⟨fun h => B2Wire.castSucc_injective h, fun h => congrArg B2Wire.castSucc h⟩
                simp only [hl, hr]
                congr 1 <;> split_ifs <;> rfl

/-- Evaluation equivalence for `b2_substGateWire_exact` when `P.eval x B = xor pol (P.trace x w_rep)`
on `x`. -/
theorem b2_substGateWire_eval_of_equiv {m g : ℕ} (P Q : B2Program m g)
    (B : Fin g) (w_rep : B2Wire m g) (pol : Bool)
    (hlines : ∀ v : Fin g,
      Q.lines v =
        ⟨(P.lines v).op.flipInputs
            (if (P.lines v).left = .gate B then pol else false)
            (if (P.lines v).right = .gate B then pol else false),
          if (P.lines v).left = .gate B then w_rep else (P.lines v).left,
          if (P.lines v).right = .gate B then w_rep else (P.lines v).right⟩)
    (x : Fin m → Bool) (heqB : P.eval x B = xor pol (P.trace x w_rep)) :
    ∀ v : Fin g, Q.eval x v = P.eval x v := by
  have hgo : ∀ (idx : ℕ) (hidx : idx < g), Q.eval x ⟨idx, hidx⟩ = P.eval x ⟨idx, hidx⟩ := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx
        let v : Fin g := ⟨idx, hidx⟩
        have htr : ∀ w : B2Wire m g, b2WireLt w v → Q.trace x w = P.trace x w := by
          intro w hw
          cases w with
          | input _ => rfl
          | gate a => exact ih a.val hw a.isLt
        rw [Q.eval_eq_lines x v, P.eval_eq_lines x v]
        have hl_lt := Q.lines_left_lt v
        have hr_lt := Q.lines_right_lt v
        have hlv := hlines v
        rw [hlv] at hl_lt hr_lt ⊢
        dsimp only at hl_lt hr_lt ⊢
        simp only [B2Op.flipInputs]
        rw [htr _ hl_lt, htr _ hr_lt]
        congr 1
        · by_cases hl : (P.lines v).left = .gate B
          · simp only [hl, ↓reduceIte, B2Program.trace_gate, heqB]
          · simp [hl]
        · by_cases hr : (P.lines v).right = .gate B
          · simp only [hr, ↓reduceIte, B2Program.trace_gate, heqB]
          · simp [hr]
  intro v; exact hgo v.val v.isLt

/-- Exact `nlPortDeg` conservation for `b2_substGateWire_exact` whenever `w_rep` is NOT `.input i`! -/
theorem b2_substGateWire_nlPortDeg_of_ne_input {m g : ℕ} (P Q : B2Program m g)
    (B : Fin g) (w_rep : B2Wire m g) (pol : Bool)
    (hlines : ∀ v : Fin g,
      Q.lines v =
        ⟨(P.lines v).op.flipInputs
            (if (P.lines v).left = .gate B then pol else false)
            (if (P.lines v).right = .gate B then pol else false),
          if (P.lines v).left = .gate B then w_rep else (P.lines v).left,
          if (P.lines v).right = .gate B then w_rep else (P.lines v).right⟩)
    (i : Fin m) (hne : w_rep ≠ .input i) :
    nlPortDeg Q (.input i) = nlPortDeg P (.input i) := by
  unfold nlPortDeg
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hlines v]
  dsimp only
  congr 1
  · by_cases hl : (P.lines v).left = .gate B
    · simp only [hl, ↓reduceIte, hne]
      have hne' : B2Wire.gate (n := m) B ≠ .input i := by intro h; cases h
      simp [hne']
    · simp [hl]
  · by_cases hr : (P.lines v).right = .gate B
    · simp only [hr, ↓reduceIte, hne]
      have hne' : B2Wire.gate (n := m) B ≠ .input i := by intro h; cases h
      simp [hne']
    · simp [hr]

/-- Helper: map `B2SymWire (n + L) g` across `inMap` and `gateOv`, returning a new
`LinPrefixB2Circuit n` whose `nl` is simplified by `b2SimplifyProgramOv`. -/
def LinPrefixB2Circuit.simplifyWith {n L' : ℕ} (C : LinPrefixB2Circuit n)
    (lin' : LinLayer n L') (inMap : Fin (n + C.linSize) → B2SymWire (n + L') 0)
    (gateOv : Fin C.nlSize → Option Bool) : LinPrefixB2Circuit n :=
  let S := b2SimplifyProgramOv inMap gateOv C.nl
  { linSize := L'
    nlSize := S.size
    lin := lin'
    nl := S.program
    out := b2SymWireSubst S.env C.out }

theorem LinPrefixB2Circuit.eval_simplifyWith {n L' : ℕ} (C : LinPrefixB2Circuit n)
    (lin' : LinLayer n L') (inMap : Fin (n + C.linSize) → B2SymWire (n + L') 0)
    (gateOv : Fin C.nlSize → Option Bool) (x : Fin n → Bool)
    (hin : ∀ a : Fin (n + C.linSize),
      (inMap a).eval .empty (linInputVec lin' x) = linInputVec C.lin x a)
    (hov : ∀ u b, gateOv u = some b → C.nl.eval (linInputVec C.lin x) u = b) :
    (C.simplifyWith lin' inMap gateOv).eval x = C.eval x := by
  unfold LinPrefixB2Circuit.eval LinPrefixB2Circuit.simplifyWith
  dsimp only
  have hin_eq : (fun a => (inMap a).eval .empty (linInputVec lin' x)) = linInputVec C.lin x :=
    funext hin
  have hsound := b2SimplifyProgramOv_sound inMap gateOv C.nl (linInputVec lin' x)
    (by rw [hin_eq]; exact hov)
  rw [hin_eq] at hsound
  exact b2SymWireSubst_eval C.nl _ (linInputVec C.lin x) (linInputVec lin' x) _ hsound C.out

/-- Helper: drop row `r₀` and unknown `u₀` from `LinLayer n (L + 1)` given that every equation
`r ≠ r₀` after substitution `sub` no longer mentions `.inr u₀`, preserves width `≤ 3`, and
remains uniquely solvable! -/
def LinLayer.dropRowCol {n L : ℕ} (eqs' : Fin L → LinEq n L)
    (hwidth' : ∀ r : Fin L, (eqs' r).wires.card ≤ 3)
    (huniq' : ∀ x : Fin n → Bool, ∃! g : Fin L → Bool, ∀ r : Fin L, (eqs' r).holds x g) :
    LinLayer n L :=
  ⟨eqs', hwidth', huniq'⟩

/-- Helper: build `inMap : Fin (n + (L + 1)) → B2SymWire (n + L) 0` keeping primary inputs fixed,
mapping `u₀` to `repU₀`, and shifting all other `u ≠ u₀` via `finDrop u₀`. -/
def dropLinInMap {n L : ℕ} (u₀ : Fin (L + 1)) (repU₀ : B2SymWire (n + L) 0) :
    Fin (n + (L + 1)) → B2SymWire (n + L) 0 :=
  Fin.addCases
    (fun i => .wire false (.input (Fin.castAdd L i)))
    (fun u => if h : u = u₀ then repU₀ else .wire false (.input (Fin.natAdd n (finDrop u₀ u h))))

theorem dropLinInMap_castAdd {n L : ℕ} (u₀ : Fin (L + 1)) (repU₀ : B2SymWire (n + L) 0) (i : Fin n) :
    dropLinInMap u₀ repU₀ (Fin.castAdd (L + 1) i) = .wire false (.input (Fin.castAdd L i)) := by
  simp [dropLinInMap]

theorem dropLinInMap_natAdd_self {n L : ℕ} (u₀ : Fin (L + 1)) (repU₀ : B2SymWire (n + L) 0) :
    dropLinInMap u₀ repU₀ (Fin.natAdd n u₀) = repU₀ := by
  simp [dropLinInMap]

theorem dropLinInMap_natAdd_ne {n L : ℕ} (u₀ : Fin (L + 1)) (repU₀ : B2SymWire (n + L) 0)
    (u : Fin (L + 1)) (hne : u ≠ u₀) :
    dropLinInMap u₀ repU₀ (Fin.natAdd n u) = .wire false (.input (Fin.natAdd n (finDrop u₀ u hne))) := by
  simp [dropLinInMap, hne]

theorem dropLinInMap_eval {n L : ℕ} (u₀ : Fin (L + 1)) (repU₀ : B2SymWire (n + L) 0)
    (lin : LinLayer n (L + 1)) (lin' : LinLayer n L) (x : Fin n → Bool)
    (hrep : repU₀.eval .empty (linInputVec lin' x) = lin.eval x u₀)
    (hrest : ∀ u : Fin (L + 1), ∀ hne : u ≠ u₀, lin'.eval x (finDrop u₀ u hne) = lin.eval x u) :
    ∀ a : Fin (n + (L + 1)),
      (dropLinInMap u₀ repU₀ a).eval .empty (linInputVec lin' x) = linInputVec lin x a := by
  intro a
  refine Fin.addCases (fun i => ?_) (fun u => ?_) a
  · simp [dropLinInMap, B2SymWire.eval]
  · by_cases h : u = u₀
    · subst h; simp [dropLinInMap, hrep]
    · simp [dropLinInMap, h, B2SymWire.eval, hrest u h]

/-- Helper: for any `i : Fin n` with `symHits (Fin.castAdd L i) repU₀ = 0`, the UNIQUE preimage
of `Fin.castAdd L i` under `dropLinInMap u₀ repU₀` is `Fin.castAdd (L + 1) i`! -/
theorem dropLinInMap_unique_preimage {n L : ℕ} (u₀ : Fin (L + 1)) (repU₀ : B2SymWire (n + L) 0)
    (i : Fin n) (hrep0 : symHits (Fin.castAdd L i) repU₀ = 0) :
    ∀ a : Fin (n + (L + 1)),
      symHits (Fin.castAdd L i) (dropLinInMap u₀ repU₀ a) = 1 → a = Fin.castAdd (L + 1) i := by
  intro a
  refine Fin.addCases (fun k ha => ?_) (fun u ha => ?_) a
  · simp only [dropLinInMap_castAdd, symHits] at ha
    split_ifs at ha with heq
    have hk : k = i := Fin.ext (by simpa using congrArg Fin.val heq)
    rw [hk]
  · exfalso
    by_cases hu : u = u₀
    · subst hu; rw [dropLinInMap_natAdd_self] at ha; omega
    · rw [dropLinInMap_natAdd_ne u₀ repU₀ u hu] at ha
      simp only [symHits] at ha
      have hne : Fin.natAdd n (finDrop u₀ u hu) ≠ Fin.castAdd L i := by
        intro heq
        have := congrArg Fin.val heq
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        have := i.isLt; omega
      simp [hne] at ha

/-- Helper: `linDeg` decreases or stays equal when dropping row `r₀` and substituting `u₀` by
constant or internal wire `.inr v`. -/
theorem linDeg_drop_le_of_eqs {n : ℕ} (C : LinPrefixB2Circuit n) (C' : LinPrefixB2Circuit n)
    (x : Fin n) (f : Fin C'.linSize → Fin C.linSize) (hf : Function.Injective f)
    (hmem : ∀ r : Fin C'.linSize, .inl x ∈ (C'.lin.eqs r).wires → .inl x ∈ (C.lin.eqs (f r)).wires) :
    linDeg C' x ≤ linDeg C x := by
  unfold linDeg
  have hsub : (Finset.univ.filter fun r : Fin C'.linSize => .inl x ∈ (C'.lin.eqs r).wires).image f ⊆
      Finset.univ.filter fun r : Fin C.linSize => .inl x ∈ (C.lin.eqs r).wires := by
    intro r' hr'
    rcases Finset.mem_image.mp hr' with ⟨r, hr, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem r (Finset.mem_filter.mp hr).2⟩
  rw [← Finset.card_image_of_injective _ hf]
  exact Finset.card_le_card hsub

/-- **Exact Linear-Layer Width-`≤ 2` Single-Step Reduction (`linLayer_elim_width_le_2`):**
Given `lin : LinLayer n (L + 1)` and row `r₀ : Fin (L + 1)` with `(lin.eqs r₀).wires.card ≤ 2`:
- There exists an internal wire `u₀ : Fin (L + 1)` with `.inr u₀ ∈ (lin.eqs r₀).wires`.
- Either `(lin.eqs r₀).wires = {.inr u₀}` (width `1`: `u₀ = const`) or
  `(lin.eqs r₀).wires = {.inr u₀, w}` with `w ≠ .inr u₀` (width `2`: `u₀ = w ⊕ const`).
- Returns `lin' : LinLayer n L` and `repU₀ : B2SymWire (n + L) 0` (either `.const c` or `.wire c (.input w')`)
  preserving exact evaluation of all `u ≠ u₀`, NEVER increasing any equation's width, and NEVER adding
  any primary input `y` to any equation EXCEPT possibly `w = .inl y`! -/
theorem linLayer_elim_width_le_2 {n L : ℕ} (lin : LinLayer n (L + 1)) (r₀ : Fin (L + 1))
    (hw2 : (lin.eqs r₀).wires.card ≤ 2) :
    ∃ (u₀ : Fin (L + 1)) (lin' : LinLayer n L) (repU₀ : B2SymWire (n + L) 0)
      (w_opt : Option (Fin n)),
      .inr u₀ ∈ (lin.eqs r₀).wires ∧
      (∀ i : Fin n, w_opt = some i → .inl i ∈ (lin.eqs r₀).wires) ∧
      (∀ i : Fin n, w_opt ≠ some i → symHits (Fin.castAdd L i) repU₀ = 0) ∧
      (∀ r : Fin L, (lin'.eqs r).wires.card ≤ (lin.eqs (r₀.succAbove r)).wires.card) ∧
      (∀ r : Fin L, ∀ i : Fin n, w_opt ≠ some i →
        .inl i ∈ (lin'.eqs r).wires → .inl i ∈ (lin.eqs (r₀.succAbove r)).wires) ∧
      (∀ r : Fin L, ∀ w_t : LinWire n (L + 1), w_t ∉ (lin.eqs r₀).wires →
        match w_t with
        | .inl i => .inl i ∈ (lin'.eqs r).wires ↔ .inl i ∈ (lin.eqs (r₀.succAbove r)).wires
        | .inr g => ∀ hne : g ≠ u₀,
            .inr (finDrop u₀ g hne) ∈ (lin'.eqs r).wires ↔ .inr g ∈ (lin.eqs (r₀.succAbove r)).wires) ∧
      (∀ g : Fin (L + 1), .inr g ∉ (lin.eqs r₀).wires → ∀ hne : g ≠ u₀, ∀ neg : Bool,
        repU₀ ≠ .wire neg (.input (Fin.natAdd n (finDrop u₀ g hne)))) ∧
      (∀ x : Fin n → Bool,
        repU₀.eval .empty (linInputVec lin' x) = lin.eval x u₀ ∧
        ∀ u : Fin (L + 1), ∀ hne : u ≠ u₀, lin'.eval x (finDrop u₀ u hne) = lin.eval x u) := by
  obtain ⟨u₀, hu₀⟩ := lin.exists_linWire_in_eq r₀
  let rest := (lin.eqs r₀).wires.erase (.inr u₀)
  have hrest_card : rest.card ≤ 1 := by
    have h1 := Finset.card_erase_add_one hu₀
    change rest.card + 1 = (lin.eqs r₀).wires.card at h1
    omega
  by_cases hemp : rest = ∅
  · -- Width 1: `(lin.eqs r₀).wires = {.inr u₀}`, so `u₀ = (lin.eqs r₀).const`!
    let c₀ := (lin.eqs r₀).const
    have hval_u0 : ∀ (x : Fin n → Bool) (g : Fin (L + 1) → Bool),
        (lin.eqs r₀).holds x g ↔ g u₀ = c₀ := by
      intro x g
      have hws : (lin.eqs r₀).wires = {.inr u₀} := by
        ext w
        simp only [Finset.mem_singleton]
        constructor
        · intro hw
          by_contra hne
          have hmem : w ∈ rest := Finset.mem_erase.mpr ⟨hne, hw⟩
          rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
        · rintro rfl; exact hu₀
      unfold LinEq.holds LinEq.evalZ2
      rw [hws, Finset.sum_singleton, Sum.elim_inr]
      constructor
      · intro h
        have h1 := (z2_add_eq_iff (boolToZ2 c₀) (boolToZ2 (g u₀)) 0).mp h
        rw [add_zero] at h1
        exact boolToZ2_injective h1
      · intro h; rw [h]; exact z2_add_self _
    let eqs' : Fin L → LinEq n L := fun r =>
      ((lin.eqs (r₀.succAbove r)).substConst (.inr u₀) c₀).dropVar u₀
    have hwidth' : ∀ r : Fin L, (eqs' r).wires.card ≤ (lin.eqs (r₀.succAbove r)).wires.card := fun r =>
      (LinEq.dropVar_card_le u₀ _).trans (LinEq.substConst_card_le _ _ _)
    have hnot_u0 : ∀ r : Fin L, .inr u₀ ∉ ((lin.eqs (r₀.succAbove r)).substConst (.inr u₀) c₀).wires := by
      intro r; unfold LinEq.substConst; split_ifs with hm
      · exact Finset.notMem_erase _ _
      · exact hm
    have hholds_iff : ∀ (x : Fin n → Bool) (g : Fin L → Bool),
        (∀ r : Fin L, (eqs' r).holds x g) ↔
        ∀ r : Fin (L + 1), (lin.eqs r).holds x (Fin.insertNth u₀ c₀ g) := by
      intro x g
      have hins_same : Sum.elim x (Fin.insertNth (α := fun _ => Bool) u₀ c₀ g) (.inr u₀) = c₀ := by
        simp [Fin.insertNth_apply_same]
      constructor
      · intro h r
        by_cases hrr : r = r₀
        · subst hrr
          exact (hval_u0 x _).mpr (by simp)
        · have hr' := h (finDrop r₀ r hrr)
          unfold LinEq.holds at hr' ⊢
          dsimp only [eqs'] at hr'
          rw [LinEq.evalZ2_dropVar u₀ _ (hnot_u0 _) x g c₀,
              LinEq.evalZ2_substConst _ (.inr u₀) c₀ x _ hins_same,
              succAbove_finDrop r₀ r hrr] at hr'
          exact hr'
      · intro h r
        unfold LinEq.holds
        dsimp only [eqs']
        rw [LinEq.evalZ2_dropVar u₀ _ (hnot_u0 r) x g c₀,
            LinEq.evalZ2_substConst _ (.inr u₀) c₀ x _ hins_same]
        exact h (r₀.succAbove r)
    let lin' : LinLayer n L :=
      { eqs := eqs'
        hwidth := fun r => (hwidth' r).trans (lin.hwidth (r₀.succAbove r))
        huniq := fun x => by
          refine ⟨fun v => lin.eval x (u₀.succAbove v), ?_, ?_⟩
          · dsimp only
            rw [hholds_iff]
            have hins : Fin.insertNth u₀ c₀ (fun v => lin.eval x (u₀.succAbove v)) = lin.eval x := by
              funext u
              by_cases hu : u = u₀
              · subst hu
                rw [Fin.insertNth_apply_same]
                exact ((hval_u0 x (lin.eval x)).mp (lin.eval_holds x r₀)).symm
              · conv_lhs => rw [← succAbove_finDrop u₀ u hu]
                rw [Fin.insertNth_apply_succAbove, succAbove_finDrop]
            rw [hins]; exact lin.eval_holds x
          · intro g hg
            have h1 := (hholds_iff x g).mp hg
            have h2 := lin.eval_unique h1
            funext v
            have hv := congrFun h2 (u₀.succAbove v)
            simpa [Fin.insertNth_apply_succAbove] using hv }
    refine ⟨u₀, lin', .const c₀, none, hu₀, (fun _ h => by cases h), (fun _ _ => rfl), hwidth', ?_, ?_, ?_, ?_⟩
    · intro r i _ hi
      dsimp only [lin', eqs'] at hi
      rw [LinEq.mem_dropVar_inl_iff] at hi
      unfold LinEq.substConst at hi
      split_ifs at hi with hm
      · exact Finset.mem_of_mem_erase hi
      · exact hi
    · intro r w_t hnot
      cases w_t with
      | inl i =>
          dsimp only [lin', eqs']
          rw [LinEq.mem_dropVar_inl_iff]
          unfold LinEq.substConst
          split_ifs with hm
          · exact ⟨Finset.mem_of_mem_erase, fun hi => Finset.mem_erase.mpr ⟨by simp, hi⟩⟩
          · exact Iff.rfl
      | inr g =>
          intro hne
          dsimp only [lin', eqs']
          rw [LinEq.mem_dropVar_iff]
          dsimp only
          rw [succAbove_finDrop]
          unfold LinEq.substConst
          split_ifs with hm
          · exact ⟨Finset.mem_of_mem_erase, fun hg => Finset.mem_erase.mpr ⟨fun h => hne (Sum.inr.inj h), hg⟩⟩
          · exact Iff.rfl
    · intro _ _ _ _ h; cases h
    · intro x
      have hsol : lin'.eval x = fun v => lin.eval x (u₀.succAbove v) := by
        symm; apply lin'.eval_unique
        rw [hholds_iff]
        have hins : Fin.insertNth u₀ c₀ (fun v => lin.eval x (u₀.succAbove v)) = lin.eval x := by
          funext u
          by_cases hu : u = u₀
          · subst hu
            rw [Fin.insertNth_apply_same]
            exact ((hval_u0 x (lin.eval x)).mp (lin.eval_holds x r₀)).symm
          · conv_lhs => rw [← succAbove_finDrop u₀ u hu]
            rw [Fin.insertNth_apply_succAbove, succAbove_finDrop]
        rw [hins]; exact lin.eval_holds x
      refine ⟨((hval_u0 x (lin.eval x)).mp (lin.eval_holds x r₀)).symm, fun u hne => ?_⟩
      rw [hsol]
      exact congrArg (lin.eval x) (succAbove_finDrop u₀ u hne)
  · -- Width 2: `rest = {w}` with `w ≠ .inr u₀`, so `u₀ = w ⊕ c₀`!
    have hrest_eq1 : rest.card = 1 := by
      have hpos := Finset.nonempty_iff_ne_empty.mpr hemp
      have := Finset.card_pos.mpr hpos
      omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrest_eq1
    have hw_in_rest : w ∈ (lin.eqs r₀).wires.erase (.inr u₀) := by
      change w ∈ rest; rw [hw_eq]; exact Finset.mem_singleton_self w
    have hw_mem : w ∈ (lin.eqs r₀).wires := Finset.mem_of_mem_erase hw_in_rest
    have hw_ne : w ≠ .inr u₀ := Finset.ne_of_mem_erase hw_in_rest
    let c₀ := (lin.eqs r₀).const
    have hws : (lin.eqs r₀).wires = {.inr u₀, w} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        by_cases hzu : z = .inr u₀
        · exact Or.inl hzu
        · right
          have hmem : z ∈ rest := Finset.mem_erase.mpr ⟨hzu, hz⟩
          rw [hw_eq] at hmem; exact Finset.mem_singleton.mp hmem
      · rintro (rfl | rfl)
        · exact hu₀
        · exact hw_mem
    have hval_u0 : ∀ (x : Fin n → Bool) (g : Fin (L + 1) → Bool),
        (lin.eqs r₀).holds x g ↔ g u₀ = xor (Sum.elim x g w) c₀ := by
      intro x g
      unfold LinEq.holds LinEq.evalZ2
      rw [hws, Finset.sum_pair hw_ne.symm, Sum.elim_inr]
      constructor
      · intro h
        have h1 : boolToZ2 (g u₀) + (boolToZ2 (Sum.elim x g w) + boolToZ2 c₀) = 0 := by
          calc boolToZ2 (g u₀) + (boolToZ2 (Sum.elim x g w) + boolToZ2 c₀)
              = boolToZ2 c₀ + (boolToZ2 (g u₀) + boolToZ2 (Sum.elim x g w)) := by abel
            _ = 0 := h
        have h2 := (z2_add_eq_iff (boolToZ2 (g u₀)) _ 0).mp h1
        rw [add_zero, ← boolToZ2_xor] at h2
        exact boolToZ2_injective h2.symm
      · intro h
        rw [h, boolToZ2_xor]
        have h1 : boolToZ2 (Sum.elim x g w) + boolToZ2 (Sum.elim x g w) = 0 := z2_add_self _
        have h2 : boolToZ2 c₀ + boolToZ2 c₀ = 0 := z2_add_self _
        calc boolToZ2 c₀ + (boolToZ2 (Sum.elim x g w) + boolToZ2 c₀ + boolToZ2 (Sum.elim x g w))
            = (boolToZ2 c₀ + boolToZ2 c₀) + (boolToZ2 (Sum.elim x g w) + boolToZ2 (Sum.elim x g w)) := by abel
          _ = 0 := by rw [h1, h2, add_zero]
    let eqs' : Fin L → LinEq n L := fun r =>
      ((lin.eqs (r₀.succAbove r)).substWire (.inr u₀) w c₀).dropVar u₀
    have hwidth' : ∀ r : Fin L, (eqs' r).wires.card ≤ (lin.eqs (r₀.succAbove r)).wires.card := fun r =>
      (LinEq.dropVar_card_le u₀ _).trans (LinEq.substWire_card_le _ _ _ _)
    have hnot_u0 : ∀ r : Fin L, .inr u₀ ∉ ((lin.eqs (r₀.succAbove r)).substWire (.inr u₀) w c₀).wires :=
      fun r => LinEq.notMem_substWire_self _ (.inr u₀) w c₀ hw_ne
    have hw_rep_ex : ∃ (w_val : (Fin n → Bool) → (Fin L → Bool) → Bool)
        (repU₀ : B2SymWire (n + L) 0) (w_opt : Option (Fin n)),
        (∀ x g b₀, Sum.elim x (Fin.insertNth u₀ b₀ g) w = w_val x g) ∧
        (∀ x, w_val x (fun v => lin.eval x (u₀.succAbove v)) = Sum.elim x (lin.eval x) w) ∧
        (∀ i : Fin n, w_opt = some i → .inl i ∈ (lin.eqs r₀).wires) ∧
        (∀ i : Fin n, w_opt ≠ some i → symHits (Fin.castAdd L i) repU₀ = 0) ∧
        (∀ r : Fin L, ∀ i : Fin n, w_opt ≠ some i →
          .inl i ∈ (eqs' r).wires → .inl i ∈ (lin.eqs (r₀.succAbove r)).wires) ∧
        (∀ g : Fin (L + 1), .inr g ∉ (lin.eqs r₀).wires → ∀ hne : g ≠ u₀, ∀ neg : Bool,
          repU₀ ≠ .wire neg (.input (Fin.natAdd n (finDrop u₀ g hne)))) ∧
        (∀ (lin' : LinLayer n L) (x : Fin n → Bool),
          (∀ v : Fin L, lin'.eval x v = lin.eval x (u₀.succAbove v)) →
          repU₀.eval .empty (linInputVec lin' x) = xor (Sum.elim x (lin.eval x) w) c₀) := by
      cases w with
      | inl k =>
          refine ⟨fun x _ => x k, .wire c₀ (.input (Fin.castAdd L k)), some k,
            fun _ _ _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
          · intro i hi; injection hi with h1; subst h1; exact hw_mem
          · intro i hne
            have hki : k ≠ i := fun h => hne (by simp [h])
            simp only [symHits]
            have hfc : Fin.castAdd L k ≠ Fin.castAdd L i := fun h =>
              hki (Fin.ext (by simpa using congrArg Fin.val h))
            simp [hfc]
          · intro r i hne hi
            dsimp only [eqs'] at hi
            rw [LinEq.mem_dropVar_inl_iff] at hi
            unfold LinEq.substWire at hi
            split_ifs at hi with hm
            · rcases Finset.mem_symmDiff.mp hi with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact Finset.mem_of_mem_erase h1
              · exfalso
                have hweq := Sum.inl.inj (Finset.mem_singleton.mp h2)
                exact hne (by simp [hweq])
            · exact hi
          · intro g _ _ _ h
            injection h with _ hw'; injection hw' with hfin
            have := congrArg Fin.val hfin; simp at this; have := k.isLt; omega
          · intro lin' x _
            simp only [B2SymWire.eval, B2Program.trace_input, linInputVec_castAdd, Sum.elim_inl]
            cases c₀ <;> cases x k <;> rfl
      | inr v =>
          have hvne : v ≠ u₀ := fun h => hw_ne (congrArg Sum.inr h)
          refine ⟨fun _ g => g (finDrop u₀ v hvne),
            .wire c₀ (.input (Fin.natAdd n (finDrop u₀ v hvne))), none, ?_, ?_,
            (fun _ h => by cases h), ?_, ?_, ?_, ?_⟩
          · intro x g b₀
            simp only [Sum.elim_inr]
            conv_lhs => rw [← succAbove_finDrop u₀ v hvne]
            rw [Fin.insertNth_apply_succAbove]
          · intro x
            simp only [Sum.elim_inr, succAbove_finDrop]
          · intro i _
            simp only [symHits]
            have hfn : Fin.natAdd n (finDrop u₀ v hvne) ≠ Fin.castAdd L i := by
              intro h; have := congrArg Fin.val h; simp at this; have := i.isLt; omega
            simp [hfn]
          · intro r i _ hi
            dsimp only [eqs'] at hi
            rw [LinEq.mem_dropVar_inl_iff] at hi
            unfold LinEq.substWire at hi
            split_ifs at hi with hm
            · rcases Finset.mem_symmDiff.mp hi with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact Finset.mem_of_mem_erase h1
              · exfalso; have hweq := Finset.mem_singleton.mp h2; cases hweq
            · exact hi
          · intro g hg_not hg_ne _ h
            injection h with _ hw'; injection hw' with hfin
            have hval := congrArg Fin.val hfin; simp only [Fin.val_natAdd] at hval
            have hfd : finDrop u₀ v hvne = finDrop u₀ g hg_ne := Fin.ext (by omega)
            have hvg : v = g := by
              have h1 := congrArg u₀.succAbove hfd
              rwa [succAbove_finDrop, succAbove_finDrop] at h1
            exact hg_not (hvg ▸ hw_mem)
          · intro lin' x hsolv
            simp only [B2SymWire.eval, B2Program.trace_input, linInputVec_natAdd, Sum.elim_inr,
              hsolv, succAbove_finDrop]
            cases c₀ <;> cases lin.eval x v <;> rfl
    obtain ⟨w_val, repU₀, w_opt, hw_eval_ins, hw_eval_sol, hw_opt_mem, hw_opt_hits, hw_opt_lin, hw_not_g, hw_rep_eval⟩ := hw_rep_ex
    have hholds_iff : ∀ (x : Fin n → Bool) (g : Fin L → Bool),
        (∀ r : Fin L, (eqs' r).holds x g) ↔
        ∀ r : Fin (L + 1), (lin.eqs r).holds x (Fin.insertNth u₀ (xor (w_val x g) c₀) g) := by
      intro x g
      set b₀ := xor (w_val x g) c₀
      have heq_u0 : Sum.elim x (Fin.insertNth u₀ b₀ g) (.inr u₀) =
          xor (Sum.elim x (Fin.insertNth u₀ b₀ g) w) c₀ := by
        rw [Sum.elim_inr, Fin.insertNth_apply_same, hw_eval_ins]
      constructor
      · intro h r
        by_cases hrr : r = r₀
        · subst hrr
          exact (hval_u0 x _).mpr (by simpa [Sum.elim_inr] using heq_u0)
        · have hr' := h (finDrop r₀ r hrr)
          unfold LinEq.holds at hr' ⊢
          dsimp only [eqs'] at hr'
          rw [LinEq.evalZ2_dropVar u₀ _ (hnot_u0 _) x g b₀,
              LinEq.evalZ2_substWire _ (.inr u₀) w c₀ x _ heq_u0,
              succAbove_finDrop r₀ r hrr] at hr'
          exact hr'
      · intro h r
        unfold LinEq.holds
        dsimp only [eqs']
        rw [LinEq.evalZ2_dropVar u₀ _ (hnot_u0 r) x g b₀,
            LinEq.evalZ2_substWire _ (.inr u₀) w c₀ x _ heq_u0]
        exact h (r₀.succAbove r)
    have hins_eval : ∀ x : Fin n → Bool,
        Fin.insertNth u₀ (xor (w_val x (fun v => lin.eval x (u₀.succAbove v))) c₀)
          (fun v => lin.eval x (u₀.succAbove v)) = lin.eval x := by
      intro x
      funext u
      by_cases hu : u = u₀
      · subst hu
        rw [Fin.insertNth_apply_same, hw_eval_sol]
        exact ((hval_u0 x (lin.eval x)).mp (lin.eval_holds x r₀)).symm
      · conv_lhs => rw [← succAbove_finDrop u₀ u hu]
        rw [Fin.insertNth_apply_succAbove, succAbove_finDrop]
    let lin' : LinLayer n L :=
      { eqs := eqs'
        hwidth := fun r => (hwidth' r).trans (lin.hwidth (r₀.succAbove r))
        huniq := fun x => by
          refine ⟨fun v => lin.eval x (u₀.succAbove v), ?_, ?_⟩
          · dsimp only; rw [hholds_iff, hins_eval]; exact lin.eval_holds x
          · intro g hg
            have h1 := (hholds_iff x g).mp hg
            have h2 := lin.eval_unique h1
            funext v
            have hv := congrFun h2 (u₀.succAbove v)
            simpa [Fin.insertNth_apply_succAbove] using hv }
    have hsol : ∀ x : Fin n → Bool, ∀ v : Fin L, lin'.eval x v = lin.eval x (u₀.succAbove v) := by
      intro x v
      have heq : lin'.eval x = fun v => lin.eval x (u₀.succAbove v) := by
        symm; apply lin'.eval_unique
        rw [hholds_iff, hins_eval]; exact lin.eval_holds x
      exact congrFun heq v
    refine ⟨u₀, lin', repU₀, w_opt, hu₀, hw_opt_mem, hw_opt_hits, hwidth', hw_opt_lin, ?_, hw_not_g, fun x => ?_⟩
    · intro r w_t hnot
      have hw_t_ne_w : w_t ≠ w := fun h => hnot (h ▸ hw_mem)
      cases w_t with
      | inl i =>
          dsimp only [lin', eqs']
          rw [LinEq.mem_dropVar_inl_iff]
          unfold LinEq.substWire
          split_ifs with hm
          · constructor
            · intro hi
              rcases Finset.mem_symmDiff.mp hi with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact Finset.mem_of_mem_erase h1
              · exact absurd (Finset.mem_singleton.mp h2) hw_t_ne_w
            · intro hi
              refine Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.mem_erase.mpr ⟨by simp, hi⟩, ?_⟩)
              simp [hw_t_ne_w]
          · exact Iff.rfl
      | inr g =>
          intro hne
          dsimp only [lin', eqs']
          rw [LinEq.mem_dropVar_iff]
          dsimp only
          rw [succAbove_finDrop]
          unfold LinEq.substWire
          split_ifs with hm
          · constructor
            · intro hg
              rcases Finset.mem_symmDiff.mp hg with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact Finset.mem_of_mem_erase h1
              · exact absurd (Finset.mem_singleton.mp h2) hw_t_ne_w
            · intro hg
              refine Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.mem_erase.mpr ⟨fun h => hne (Sum.inr.inj h), hg⟩, ?_⟩)
              simp [hw_t_ne_w]
          · exact Iff.rfl
    · refine ⟨?_, fun u hne => ?_⟩
      · rw [hw_rep_eval lin' x (hsol x)]
        exact ((hval_u0 x (lin.eval x)).mp (lin.eval_holds x r₀)).symm
      · rw [hsol x (finDrop u₀ u hne), succAbove_finDrop]

/-! ### 3.2 Master Potential Accounting, `N0` (`moveLinXor_to_linLayer`), & Normalization `N1a–N1e` -/

/-- Pure-`ℕ` pointwise potential inequality: summing `varWeight C' Q' x + gain x ≤ varWeight C Q x + cost x`
immediately yields the global `quadPot` relation! -/
theorem quadPot_change_of_pointwise {n S S' : ℕ}
    (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
    (C' : LinPrefixB2Circuit n) (Q' : TriangularQuadSystem n S')
    (gain cost : Fin n → ℕ)
    (hpt : ∀ x : Fin n, varWeight C' Q' x + gain x ≤ varWeight C Q x + cost x) :
    quadPot C' Q' + 5 * C.size + ∑ x : Fin n, gain x ≤
      quadPot C Q + 5 * C'.size + ∑ x : Fin n, cost x := by
  unfold quadPot
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hpt x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  omega

/-- Helper: `outUses` is at most `1`. -/
theorem outUses_le_one {m g : ℕ} (out : B2SymWire m g) (w : B2Wire m g) :
    outUses out w ≤ 1 := by
  cases out with
  | const _ => simp [outUses]
  | wire _ w₀ => simp only [outUses]; split_ifs <;> omega

/-- Helper: `outUses (b2SymWireSubst env out) (.input t) = 0` when `env` never hits `t` on
`out`'s wire! -/
theorem outUses_b2SymWireSubst_eq_zero {m g m' k : ℕ}
    (env : B2Wire m g → B2SymWire m' k) (out : B2SymWire m g) (t : Fin m')
    (h : ∀ neg w, out = .wire neg w → symHits t (env w) = 0) :
    outUses (b2SymWireSubst env out) (.input t) = 0 := by
  cases out with
  | const _ => rfl
  | wire neg w =>
      have h0 := h neg w rfl
      cases he : env w with
      | const _ => simp [b2SymWireSubst, he, outUses]
      | wire neg' w' =>
          rw [he] at h0
          cases w' with
          | input i =>
              simp only [symHits] at h0
              have hne : i ≠ t := by intro heq; subst heq; simp at h0
              simp [b2SymWireSubst, he, outUses, hne]
          | gate u => simp [b2SymWireSubst, he, outUses]

theorem inDeg_eq_zero_iff {n : ℕ} (C : LinPrefixB2Circuit n) (x : Fin n) :
    inDeg C x = 0 ↔
      linDeg C x = 0 ∧
      nlPortDeg C.nl (.input (Fin.castAdd C.linSize x)) = 0 ∧
      outUses C.out (.input (Fin.castAdd C.linSize x)) = 0 := by
  unfold inDeg; omega

theorem linDeg_eq_zero_iff {n : ℕ} (C : LinPrefixB2Circuit n) (x : Fin n) :
    linDeg C x = 0 ↔ ∀ r : Fin C.linSize, .inl x ∉ (C.lin.eqs r).wires := by
  unfold linDeg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

theorem nlPortDeg_eq_zero_iff {m g : ℕ} (P : B2Program m g) (w : B2Wire m g) :
    nlPortDeg P w = 0 ↔ ∀ u : Fin g, (P.lines u).left ≠ w ∧ (P.lines u).right ≠ w := by
  unfold nlPortDeg
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h u
    have hu := h u (Finset.mem_univ u)
    constructor <;> intro heq <;> simp [heq] at hu
  · intro h u _
    have ⟨hl, hr⟩ := h u
    simp [hl, hr]

/-- If `nlPortDeg P w = 1`, there is a UNIQUE gate `u₀` reading `w`, and it reads `w` on ONLY ONE
of its two input ports! -/
theorem exists_unique_reader_of_nlPortDeg_eq_one {m g : ℕ} (P : B2Program m g) (w : B2Wire m g)
    (h1 : nlPortDeg P w = 1) :
    ∃ u₀ : Fin g,
      (((P.lines u₀).left = w ∧ (P.lines u₀).right ≠ w) ∨
       ((P.lines u₀).left ≠ w ∧ (P.lines u₀).right = w)) ∧
      ∀ u : Fin g, u ≠ u₀ → (P.lines u).left ≠ w ∧ (P.lines u).right ≠ w := by
  have hex : ∃ u₀ : Fin g, (P.lines u₀).left = w ∨ (P.lines u₀).right = w := by
    by_contra hnone
    push Not at hnone
    have h0 := (nlPortDeg_eq_zero_iff P w).mpr hnone
    omega
  obtain ⟨u₀, hu₀⟩ := hex
  have hterm_u0 : 1 ≤ (if (P.lines u₀).left = w then 1 else 0) +
      (if (P.lines u₀).right = w then 1 else 0) := by
    rcases hu₀ with hl | hr
    · simp [hl]
    · simp [hr]
  have hsplit : nlPortDeg P w =
      ((if (P.lines u₀).left = w then 1 else 0) + (if (P.lines u₀).right = w then 1 else 0)) +
      ∑ u ∈ Finset.univ.erase u₀,
        ((if (P.lines u).left = w then 1 else 0) + (if (P.lines u).right = w then 1 else 0)) := by
    unfold nlPortDeg
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ u₀)).symm
  have hrest_zero :
      ∑ u ∈ Finset.univ.erase u₀,
        ((if (P.lines u).left = w then 1 else 0) + (if (P.lines u).right = w then 1 else 0)) = 0 := by
    omega
  have hu0_eq1 : (if (P.lines u₀).left = w then 1 else 0) +
      (if (P.lines u₀).right = w then 1 else 0) = 1 := by omega
  refine ⟨u₀, ?_, ?_⟩
  · by_cases hl : (P.lines u₀).left = w
    · left; refine ⟨hl, fun hr => ?_⟩; simp [hl, hr] at hu0_eq1
    · right; refine ⟨hl, ?_⟩
      by_contra hr; simp [hl, hr] at hu0_eq1
  · intro u hne
    have hu := (Finset.sum_eq_zero_iff.mp hrest_zero) u (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u⟩)
    constructor <;> intro heq <;> simp [heq] at hu

/-- **Dead-Input Preservation Under `simplifyWith`:**
If `inDeg C y = 0`, `linDeg C' y = 0`, and `inMap` only maps `castAdd L y` (if anything) to `castAdd L' y`,
then `inDeg C' y = 0`! -/
theorem inDeg_simplifyWith_eq_zero {n L' : ℕ} (C : LinPrefixB2Circuit n)
    (lin' : LinLayer n L') (inMap : Fin (n + C.linSize) → B2SymWire (n + L') 0)
    (gateOv : Fin C.nlSize → Option Bool) (y : Fin n)
    (hdead : inDeg C y = 0)
    (hlin' : linDeg (C.simplifyWith lin' inMap gateOv) y = 0)
    (huniq : ∀ a : Fin (n + C.linSize),
      symHits (Fin.castAdd L' y) (inMap a) = 1 → a = Fin.castAdd C.linSize y) :
    inDeg (C.simplifyWith lin' inMap gateOv) y = 0 := by
  have ⟨_, hnl0, hout0⟩ := (inDeg_eq_zero_iff C y).mp hdead
  have hno := b2SimplifyProgramOv_no_hits_of_zero_ports inMap (Fin.castAdd L' y) gateOv C.nl
    (fun a ha => by rw [huniq a ha]; exact hnl0)
  rw [inDeg_eq_zero_iff]
  refine ⟨hlin', hno.1, ?_⟩
  change outUses (b2SymWireSubst (b2SimplifyProgramOv inMap gateOv C.nl).env C.out)
    (.input (Fin.castAdd L' y)) = 0
  apply outUses_b2SymWireSubst_eq_zero
  intro neg w hw
  cases w with
  | gate u => exact hno.2 u
  | input a =>
      rw [b2SimplifyProgramOv_symHits_input]
      by_contra hne
      have h1 : symHits (Fin.castAdd L' y) (inMap a) = 1 := by
        have := symHits_le_one (Fin.castAdd L' y) (inMap a); omega
      have ha := huniq a h1
      subst ha
      simp [outUses, hw] at hout0

/-- **Master `Bumped`-Gate Witness Lemma for `simplifyWith` (`bump_witness_of_simplifyWith`):**
For ANY `y` with `inDeg C y = 1`, `linDeg C' y ≤ linDeg C y`, and unique preimage in `inMap`:
if `2 ≤ inDeg C' y`, then there exists an ELIMINATED gate `u₀ ∈ S.eliminated` such that:
1. `symHits (Fin.castAdd L' y) (S.env (.gate u₀)) = 1` (so `S.env (.gate u₀)` is NOT `.const _`!), AND
2. `u₀` DIRECTLY reads `.input (Fin.castAdd C.linSize y)` in `C.nl`! -/
theorem bump_witness_of_simplifyWith {n L' : ℕ} (C : LinPrefixB2Circuit n)
    (lin' : LinLayer n L') (inMap : Fin (n + C.linSize) → B2SymWire (n + L') 0)
    (gateOv : Fin C.nlSize → Option Bool) (y : Fin n)
    (hdeg1 : inDeg C y = 1)
    (hlin' : linDeg (C.simplifyWith lin' inMap gateOv) y ≤ linDeg C y)
    (huniq : ∀ a : Fin (n + C.linSize),
      symHits (Fin.castAdd L' y) (inMap a) = 1 → a = Fin.castAdd C.linSize y)
    (hbump : 2 ≤ inDeg (C.simplifyWith lin' inMap gateOv) y) :
    let S := b2SimplifyProgramOv inMap gateOv C.nl
    ∃ u₀ ∈ S.eliminated,
      symHits (Fin.castAdd L' y) (S.env (.gate u₀)) = 1 ∧
      ((C.nl.lines u₀).left = .input (Fin.castAdd C.linSize y) ∨
       (C.nl.lines u₀).right = .input (Fin.castAdd C.linSize y)) := by
  dsimp only
  set S := b2SimplifyProgramOv inMap gateOv C.nl
  set C' := C.simplifyWith lin' inMap gateOv
  have hdeg_split : linDeg C y + nlPortDeg C.nl (.input (Fin.castAdd C.linSize y)) +
      outUses C.out (.input (Fin.castAdd C.linSize y)) = 1 := hdeg1
  by_cases hnl0 : nlPortDeg C.nl (.input (Fin.castAdd C.linSize y)) = 0
  · have hno := b2SimplifyProgramOv_no_hits_of_zero_ports inMap (Fin.castAdd L' y) gateOv C.nl
      (fun a ha => by rw [huniq a ha]; exact hnl0)
    have hout_le : outUses C'.out (.input (Fin.castAdd L' y)) ≤
        outUses C.out (.input (Fin.castAdd C.linSize y)) := by
      by_cases ho0 : outUses C.out (.input (Fin.castAdd C.linSize y)) = 0
      · have h0 : outUses C'.out (.input (Fin.castAdd L' y)) = 0 := by
          change outUses (b2SymWireSubst S.env C.out) (.input (Fin.castAdd L' y)) = 0
          apply outUses_b2SymWireSubst_eq_zero
          intro neg w hw
          cases w with
          | gate u => exact hno.2 u
          | input a =>
              rw [b2SimplifyProgramOv_symHits_input]
              by_contra hne
              have h1 : symHits (Fin.castAdd L' y) (inMap a) = 1 := by
                have := symHits_le_one (Fin.castAdd L' y) (inMap a); omega
              have ha := huniq a h1
              subst ha
              simp [outUses, hw] at ho0
        omega
      · have h1 := outUses_le_one C'.out (.input (Fin.castAdd L' y)); omega
    have hin' : inDeg C' y ≤ 1 := by
      unfold inDeg; change linDeg C' y + nlPortDeg S.program (.input (Fin.castAdd L' y)) +
        outUses C'.out (.input (Fin.castAdd L' y)) ≤ 1
      rw [hno.1]; omega
    omega
  · have hnl1 : nlPortDeg C.nl (.input (Fin.castAdd C.linSize y)) = 1 := by omega
    have hlin0 : linDeg C y = 0 := by omega
    have hout0 : outUses C.out (.input (Fin.castAdd C.linSize y)) = 0 := by omega
    have hlin0' : linDeg C' y = 0 := by omega
    obtain ⟨u_y, hu_y_ports, hu_y_uniq⟩ :=
      exists_unique_reader_of_nlPortDeg_eq_one C.nl (.input (Fin.castAdd C.linSize y)) hnl1
    have hex_hit : ∃ u : Fin C.nlSize, symHits (Fin.castAdd L' y) (S.env (.gate u)) = 1 := by
      by_contra hnone
      push Not at hnone
      have hall0 : ∀ u : Fin C.nlSize, symHits (Fin.castAdd L' y) (S.env (.gate u)) = 0 := fun u => by
        have := symHits_le_one (Fin.castAdd L' y) (S.env (.gate u))
        have := hnone u; omega
      have hout0' : outUses C'.out (.input (Fin.castAdd L' y)) = 0 := by
        change outUses (b2SymWireSubst S.env C.out) (.input (Fin.castAdd L' y)) = 0
        apply outUses_b2SymWireSubst_eq_zero
        intro neg w hw
        cases w with
        | gate u => exact hall0 u
        | input a =>
            rw [b2SimplifyProgramOv_symHits_input]
            by_contra hne
            have h1 : symHits (Fin.castAdd L' y) (inMap a) = 1 := by
              have := symHits_le_one (Fin.castAdd L' y) (inMap a); omega
            have ha := huniq a h1
            subst ha
            simp [outUses, hw] at hout0
      have hnl_le1 : nlPortDeg S.program (.input (Fin.castAdd L' y)) ≤ 1 := by
        rw [b2SimplifyProgramOv_nlPortDeg_eq]
        have hterm0 : ∀ u : Fin C.nlSize, u ≠ u_y →
            (if u ∈ S.eliminated then 0
             else symHits (Fin.castAdd L' y) (S.env (C.nl.lines u).left) +
                  symHits (Fin.castAdd L' y) (S.env (C.nl.lines u).right)) = 0 := by
          intro u hne
          split_ifs
          · rfl
          · have hnot := hu_y_uniq u hne
            have harg : ∀ w : B2Wire (n + C.linSize) C.nlSize,
                w ≠ .input (Fin.castAdd C.linSize y) →
                symHits (Fin.castAdd L' y) (S.env w) = 0 := by
              intro w hw
              cases w with
              | gate v => exact hall0 v
              | input a =>
                  rw [b2SimplifyProgramOv_symHits_input]
                  by_contra h0
                  have h1 : symHits (Fin.castAdd L' y) (inMap a) = 1 := by
                    have := symHits_le_one (Fin.castAdd L' y) (inMap a); omega
                  exact hw (congrArg B2Wire.input (huniq a h1))
            rw [harg _ hnot.1, harg _ hnot.2]
        rw [Finset.sum_eq_single u_y (fun u _ hne => hterm0 u hne)
              (fun h => absurd (Finset.mem_univ u_y) h)]
        split_ifs
        · omega
        · have harg : ∀ w : B2Wire (n + C.linSize) C.nlSize,
              w ≠ .input (Fin.castAdd C.linSize y) →
              symHits (Fin.castAdd L' y) (S.env w) = 0 := by
            intro w hw
            cases w with
            | gate v => exact hall0 v
            | input a =>
                rw [b2SimplifyProgramOv_symHits_input]
                by_contra h0
                have h1 : symHits (Fin.castAdd L' y) (inMap a) = 1 := by
                  have := symHits_le_one (Fin.castAdd L' y) (inMap a); omega
                exact hw (congrArg B2Wire.input (huniq a h1))
          rcases hu_y_ports with ⟨_, hne⟩ | ⟨hne, _⟩
          · rw [harg _ hne]; have := symHits_le_one (Fin.castAdd L' y) (S.env (C.nl.lines u_y).left); omega
          · rw [harg _ hne]; have := symHits_le_one (Fin.castAdd L' y) (S.env (C.nl.lines u_y).right); omega
      have hin' : inDeg C' y ≤ 1 := by
        unfold inDeg; change linDeg C' y + nlPortDeg S.program (.input (Fin.castAdd L' y)) +
          outUses C'.out (.input (Fin.castAdd L' y)) ≤ 1
        omega
      omega
    obtain ⟨u, hu_hit⟩ := hex_hit
    obtain ⟨u₀, a, _, hhit0, ha_hit, hread0⟩ :=
      b2SimplifyProgramOv_exists_direct_hit inMap gateOv C.nl (Fin.castAdd L' y) u.val u.isLt hu_hit
    have ha_eq := huniq a ha_hit
    subst ha_eq
    exact ⟨u₀, b2SimplifyProgramOv_mem_elim_of_symHits_gate inMap (Fin.castAdd L' y) gateOv C.nl u₀ hhit0,
      hhit0, hread0⟩

/-- **Master `simplifyWith` Potential Drop Theorem (`quadPot_drop_of_simplifyWith`):**
Every gate in `K_good` (cannot bump any `I_1^{free}` in `Bumped_nl`) is worth **`+5`**, every
other eliminated gate in `K_other` is worth **`+4`**, every dead input in `Dead` is worth its
full `varWeight C Q x`, every dropped unmarked `deg ≥ 2 → ≤ 1` input is worth **`+1`**, and
the `Bumped_nl` charge is absorbed completely inside `S.eliminated \ K_good`! -/
theorem quadPot_drop_of_simplifyWith {n S S' L' : ℕ}
    (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
    (lin' : LinLayer n L') (inMap : Fin (n + C.linSize) → B2SymWire (n + L') 0)
    (gateOv : Fin C.nlSize → Option Bool) (Q' : TriangularQuadSystem n S')
    (dLin : ℕ) (hdLin : L' + dLin ≤ C.linSize)
    (K_good K_other : Finset (Fin C.nlSize))
    (hKg_sub : K_good ⊆ (b2SimplifyProgramOv inMap gateOv C.nl).eliminated)
    (hKo_sub : K_other ⊆ (b2SimplifyProgramOv inMap gateOv C.nl).eliminated)
    (hK_disj : Disjoint K_good K_other)
    (Dead Dropped Extra Marked : Finset (Fin n))
    (hDD_disj : Disjoint Dead Dropped)
    (hDead : ∀ x ∈ Dead, inDeg (C.simplifyWith lin' inMap gateOv) x = 0)
    (hDropped : ∀ x ∈ Dropped,
      2 ≤ inDeg C x ∧ inDeg (C.simplifyWith lin' inMap gateOv) x ≤ 1 ∧
      x ∉ Q.rhsSet ∧ x ∉ Q'.rhsSet)
    (hMarked_sub : ∀ x : Fin n, x ∈ Q'.rhsSet → x ∉ Q.rhsSet → x ∈ Marked)
    (hMarked_deg : ∀ x ∈ Marked, 2 ≤ inDeg C x)
    (hDead_pres : ∀ x : Fin n, inDeg C x = 0 → inDeg (C.simplifyWith lin' inMap gateOv) x = 0)
    (hFree_lin : ∀ y ∈ freeDeg1Inputs C Q, y ∉ Extra →
      linDeg (C.simplifyWith lin' inMap gateOv) y ≤ linDeg C y)
    (hFree_inMap : ∀ y ∈ freeDeg1Inputs C Q, y ∉ Extra →
      ∀ a : Fin (n + C.linSize),
        symHits (Fin.castAdd L' y) (inMap a) = 1 → a = Fin.castAdd C.linSize y)
    (hGood_safe : ∀ u ∈ K_good, ∀ y ∈ freeDeg1Inputs C Q,
      y ∉ Dead → y ∉ Extra → 2 ≤ inDeg (C.simplifyWith lin' inMap gateOv) y →
      symHits (Fin.castAdd L' y) ((b2SimplifyProgramOv inMap gateOv C.nl).env (.gate u)) = 1 →
      ((C.nl.lines u).left = .input (Fin.castAdd C.linSize y) ∨
       (C.nl.lines u).right = .input (Fin.castAdd C.linSize y)) → False) :
    quadPot (C.simplifyWith lin' inMap gateOv) Q' +
      5 * dLin + 5 * K_good.card + 4 * K_other.card +
      (∑ x ∈ Dead, varWeight C Q x) + Dropped.card ≤
      quadPot C Q + (Extra ∩ freeDeg1Inputs C Q).card + Marked.card := by
  classical
  set S_ov := b2SimplifyProgramOv inMap gateOv C.nl
  set C' := C.simplifyWith lin' inMap gateOv
  have hcons : C'.nlSize + S_ov.eliminated.card = C.nlSize :=
    b2SimplifyProgramOv_size_add_eliminated inMap gateOv C.nl
  let Bumped_nl : Finset (Fin n) :=
    Finset.univ.filter fun y =>
      y ∈ freeDeg1Inputs C Q ∧ y ∉ Dead ∧ y ∉ Extra ∧ 2 ≤ inDeg C' y
  let BadElim : Finset (Fin C.nlSize) := S_ov.eliminated \ K_good
  have hBumped_le : Bumped_nl.card ≤ BadElim.card := by
    refine bumped_card_le_badElim S_ov.env Bumped_nl BadElim fun y hy => ?_
    simp only [Bumped_nl, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨hy_free, hy_nd, hy_ne, hy_bump⟩ := hy
    have hdeg1 : inDeg C y = 1 := (Finset.mem_filter.mp hy_free).2.1
    obtain ⟨u₀, hu0_elim, hu0_hit, hu0_read⟩ :=
      bump_witness_of_simplifyWith C lin' inMap gateOv y hdeg1
        (hFree_lin y hy_free hy_ne) (hFree_inMap y hy_free hy_ne) hy_bump
    refine ⟨u₀, Finset.mem_sdiff.mpr ⟨hu0_elim, fun hu0_kg =>
      hGood_safe u₀ hu0_kg y hy_free hy_nd hy_ne hy_bump hu0_hit hu0_read⟩, hu0_hit⟩
  have hKo_sub_bad : K_other ⊆ BadElim := by
    intro u hu
    exact Finset.mem_sdiff.mpr ⟨hKo_sub hu, Finset.disjoint_right.mp hK_disj hu⟩
  have hBad_card : K_good.card + BadElim.card = S_ov.eliminated.card := by
    have hsd := Finset.card_sdiff_add_card_eq_card hKg_sub
    change BadElim.card + K_good.card = S_ov.eliminated.card at hsd
    omega
  have hKo_le_bad : K_other.card ≤ BadElim.card := Finset.card_le_card hKo_sub_bad
  have hgate_acct :
      5 * K_good.card + 4 * K_other.card + Bumped_nl.card ≤ 5 * S_ov.eliminated.card := by
    omega
  let gain : Fin n → ℕ := fun x =>
    if x ∈ Dead then varWeight C Q x
    else if x ∈ Dropped then 1
    else 0
  let cost : Fin n → ℕ := fun x =>
    (if x ∈ Bumped_nl then 1 else 0) +
    (if x ∈ Extra ∩ freeDeg1Inputs C Q then 1 else 0) +
    (if x ∈ Marked then 1 else 0)
  have hpt : ∀ x : Fin n, varWeight C' Q' x + gain x ≤ varWeight C Q x + cost x := by
    intro x
    by_cases hxD : x ∈ Dead
    · simp only [gain, hxD, ↓reduceIte, varWeight_eq_zero_of_inDeg_zero C' Q' x (hDead x hxD)]
      omega
    · by_cases hxDr : x ∈ Dropped
      · have ⟨h2, h1, hr, hr'⟩ := hDropped x hxDr
        have hdrop := varWeight_drop_two_to_le_one C Q C' Q' x h2 h1 hr hr'
        simp only [gain, hxD, hxDr, ↓reduceIte]
        omega
      · simp only [gain, hxD, hxDr, ↓reduceIte, add_zero]
        by_cases hxM : x ∈ Marked
        · have hmk := varWeight_mark_rq_le C Q C' Q' x (hMarked_deg x hxM)
          simp only [cost, hxM, ↓reduceIte]
          omega
        · have hr_imp : x ∈ Q'.rhsSet → x ∈ Q.rhsSet := by
            intro hr'
            by_contra hr0
            exact hxM (hMarked_sub x hr' hr0)
          have hvb := varWeight_le_add_bump C Q C' Q' x (hDead_pres x) hr_imp
          by_cases hxf : x ∈ freeDeg1Inputs C Q ∧ 2 ≤ inDeg C' x
          · simp only [hxf, and_self, ↓reduceIte] at hvb
            by_cases hxE : x ∈ Extra
            · have hxEf : x ∈ Extra ∩ freeDeg1Inputs C Q := Finset.mem_inter.mpr ⟨hxE, hxf.1⟩
              simp only [cost, hxEf, ↓reduceIte]; split_ifs <;> omega
            · have hxB : x ∈ Bumped_nl := by
                simp only [Bumped_nl, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hxf.1, hxD, hxE, hxf.2⟩
              simp only [cost, hxB, ↓reduceIte]; split_ifs <;> omega
          · simp only [hxf, ↓reduceIte, add_zero] at hvb
            omega
  have hglob := quadPot_change_of_pointwise C Q C' Q' gain cost hpt
  have hgain_sum :
      (∑ x : Fin n, gain x) = (∑ x ∈ Dead, varWeight C Q x) + Dropped.card := by
    have hsplit : ∀ x : Fin n, gain x =
        (if x ∈ Dead then varWeight C Q x else 0) + (if x ∈ Dropped then 1 else 0) := by
      intro x; unfold gain
      by_cases hxD : x ∈ Dead
      · have hxDr : x ∉ Dropped := Finset.disjoint_left.mp hDD_disj hxD
        simp [hxD, hxDr]
      · simp [hxD]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp
  have hcost_sum :
      (∑ x : Fin n, cost x) = Bumped_nl.card + (Extra ∩ freeDeg1Inputs C Q).card + Marked.card := by
    unfold cost
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  have hsize_eq : C'.size + dLin + S_ov.eliminated.card ≤ C.size := by
    unfold LinPrefixB2Circuit.size
    change L' + C'.nlSize + dLin + S_ov.eliminated.card ≤ C.linSize + C.nlSize
    omega
  rw [hgain_sum, hcost_sum] at hglob
  omega

/-! #### Rule `N0`: Moving Linear-Prefix `XOR` Gates from `C.nl` into `C.lin` -/

/-- Map an input wire `Fin (n + L)` into `Fin (n + (L + 1))` by casting `u : Fin L ↦ u.castSucc`. -/
def liftLinInput {n L : ℕ} : Fin (n + L) → Fin (n + (L + 1)) :=
  Fin.addCases (fun i => Fin.castAdd (L + 1) i) (fun u => Fin.natAdd n u.castSucc)

@[simp] theorem liftLinInput_castAdd {n L : ℕ} (i : Fin n) :
    liftLinInput (n := n) (L := L) (Fin.castAdd L i) = Fin.castAdd (L + 1) i := by
  simp [liftLinInput]

@[simp] theorem liftLinInput_natAdd {n L : ℕ} (u : Fin L) :
    liftLinInput (n := n) (L := L) (Fin.natAdd n u) = Fin.natAdd n u.castSucc := by
  simp [liftLinInput]

theorem liftLinInput_injective {n L : ℕ} : Function.Injective (liftLinInput (n := n) (L := L)) := by
  intro a b
  refine Fin.addCases (fun i => ?_) (fun u => ?_) a
  · refine Fin.addCases (fun j => ?_) (fun v => ?_) b
    · intro h'
      simp only [liftLinInput_castAdd] at h'
      have := congrArg Fin.val h'; simp at this
      exact congrArg (Fin.castAdd L) (Fin.ext this)
    · intro h'
      simp only [liftLinInput_castAdd, liftLinInput_natAdd] at h'
      have := congrArg Fin.val h'; simp at this; have := i.isLt; omega
  · refine Fin.addCases (fun j => ?_) (fun v => ?_) b
    · intro h'
      simp only [liftLinInput_castAdd, liftLinInput_natAdd] at h'
      have := congrArg Fin.val h'; simp at this; have := j.isLt; omega
    · intro h'
      simp only [liftLinInput_natAdd] at h'
      have := congrArg Fin.val h'; simp at this
      exact congrArg (Fin.natAdd n) (Fin.ext this)

/-- Convert an input index `Fin (n + L)` into a `LinWire n (L + 1)` (casting `Fin L` via `castSucc`). -/
def inputToLinWireCast {n L : ℕ} : Fin (n + L) → LinWire n (L + 1) :=
  Fin.addCases (fun i => .inl i) (fun u => .inr u.castSucc)

theorem inputToLinWireCast_injective {n L : ℕ} :
    Function.Injective (inputToLinWireCast (n := n) (L := L)) := by
  intro a b
  refine Fin.addCases (fun i => ?_) (fun u => ?_) a
  · refine Fin.addCases (fun j => ?_) (fun v => ?_) b
    · intro h; simp [inputToLinWireCast] at h; rw [h]
    · intro h; simp [inputToLinWireCast] at h
  · refine Fin.addCases (fun j => ?_) (fun v => ?_) b
    · intro h; simp [inputToLinWireCast] at h
    · intro h; simp only [inputToLinWireCast, Fin.addCases_right, Sum.inr.injEq] at h
      exact congrArg (Fin.natAdd n) (Fin.castSucc_injective L h)

theorem inputToLinWireCast_ne_last {n L : ℕ} (a : Fin (n + L)) :
    inputToLinWireCast a ≠ .inr (Fin.last L) := by
  refine Fin.addCases (fun i => ?_) (fun u => ?_) a
  · simp [inputToLinWireCast]
  · simp only [inputToLinWireCast, Fin.addCases_right, ne_eq, Sum.inr.injEq]
    exact Fin.castSucc_ne_last u

/-- Lift a `B2Wire m g` along an input map `f : Fin m → Fin m'`. -/
def b2WireMapInput {m m' g : ℕ} (f : Fin m → Fin m') : B2Wire m g → B2Wire m' g
  | .input i => .input (f i)
  | .gate u => .gate u

/-- Lift a `B2Program m g` along an input map `f : Fin m → Fin m'`. -/
def b2ProgramMapInput {m m' : ℕ} (f : Fin m → Fin m') : ∀ {g : ℕ}, B2Program m g → B2Program m' g
  | 0, .empty => .empty
  | _ + 1, .gate prev line =>
      (b2ProgramMapInput f prev).gate
        ⟨line.op, b2WireMapInput f line.left, b2WireMapInput f line.right⟩

theorem b2ProgramMapInput_lines {m m' : ℕ} (f : Fin m → Fin m') :
    ∀ {g : ℕ} (P : B2Program m g) (u : Fin g),
      (b2ProgramMapInput f P).lines u =
        ⟨(P.lines u).op, b2WireMapInput f (P.lines u).left, b2WireMapInput f (P.lines u).right⟩
  | 0, .empty, u => Fin.elim0 u
  | _ + 1, .gate prev line, u => by
      cases u using Fin.lastCases with
      | last =>
          simp only [b2ProgramMapInput, B2Program.lines_gate_last, B2Gate.mapWires]
          cases line.left <;> cases line.right <;> rfl
      | cast u' =>
          simp only [b2ProgramMapInput, B2Program.lines_gate_castSucc, B2Gate.mapWires]
          rw [b2ProgramMapInput_lines f prev u']
          cases (prev.lines u').left <;> cases (prev.lines u').right <;> rfl

theorem b2ProgramMapInput_trace {m m' : ℕ} (f : Fin m → Fin m') :
    ∀ {g : ℕ} (P : B2Program m g) (x' : Fin m' → Bool) (w : B2Wire m g),
      (b2ProgramMapInput f P).trace x' (b2WireMapInput f w) = P.trace (fun i => x' (f i)) w
  | 0, .empty, x', w => by
      cases w with
      | input i => rfl
      | gate u => exact Fin.elim0 u
  | _ + 1, .gate prev line, x', w => by
      cases w with
      | input i => rfl
      | gate u =>
          cases u using Fin.lastCases with
          | last =>
              change ((b2ProgramMapInput f prev).gate _).eval x' (Fin.last _) =
                (prev.gate line).eval _ (Fin.last _)
              rw [B2Program.eval_gate_last, B2Program.eval_gate_last]
              rw [b2ProgramMapInput_trace f prev x' line.left,
                  b2ProgramMapInput_trace f prev x' line.right]
          | cast u' =>
              change ((b2ProgramMapInput f prev).gate _).eval x' u'.castSucc =
                (prev.gate line).eval _ u'.castSucc
              rw [B2Program.eval_gate_castSucc, B2Program.eval_gate_castSucc]
              exact b2ProgramMapInput_trace f prev x' (.gate u')

theorem nlPortDeg_b2ProgramMapInput_of_injective {m m' g : ℕ} (f : Fin m → Fin m')
    (hf : Function.Injective f) (P : B2Program m g) (i : Fin m) :
    nlPortDeg (b2ProgramMapInput f P) (.input (f i)) = nlPortDeg P (.input i) := by
  unfold nlPortDeg
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [b2ProgramMapInput_lines]
  dsimp only
  have hiff : ∀ w : B2Wire m g, b2WireMapInput f w = .input (f i) ↔ w = .input i := by
    intro w; cases w with
    | input j => simp [b2WireMapInput, hf.eq_iff]
    | gate v => simp [b2WireMapInput]
  simp [hiff]

/-- **Rule `N0` (`moveLinXor_to_linLayer`):**
Move a linear (`XOR`/`XNOR`) gate `u₀` in `C.nl` whose both inputs are distinct primary/linear wires
into `C.lin`! Preserves exact `C.size`, exact `C.eval`, exact `inDeg C i` for EVERY `i : Fin n`,
exact `quadPot C Q`, and strictly decreases `C.nlSize` by `1`! -/
theorem moveLinXor_to_linLayer {n S : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
    (u₀ : Fin C.nlSize) (a₁ a₂ : Fin (n + C.linSize)) (hne : a₁ ≠ a₂)
    (hlin : isLinearB2Op (C.nl.lines u₀).op = true)
    (hl : (C.nl.lines u₀).left = .input a₁) (hr : (C.nl.lines u₀).right = .input a₂) :
    ∃ C' : LinPrefixB2Circuit n,
      C'.linSize = C.linSize + 1 ∧
      C'.nlSize + 1 = C.nlSize ∧
      C'.size = C.size ∧
      (∀ i : Fin n, inDeg C' i = inDeg C i) ∧
      quadPot C' Q = quadPot C Q ∧
      ∀ x : Fin n → Bool, C'.eval x = C.eval x := by
  obtain ⟨c₀, hc₀⟩ := linear_eq_xor_const hlin
  rcases C with ⟨L, nlSz, lin, nl, out⟩
  cases nlSz with
  | zero => exact Fin.elim0 u₀
  | succ g =>
      dsimp only at u₀ a₁ a₂ hne hlin hl hr hc₀
      let liftW : LinWire n L → LinWire n (L + 1) := Sum.map id Fin.castSucc
      have hliftW_inj : Function.Injective liftW := by
        intro x y h; cases x <;> cases y <;> simp [liftW] at h <;> rw [h]
      let eq_new : LinEq n (L + 1) :=
        ⟨{inputToLinWireCast a₁, inputToLinWireCast a₂, .inr (Fin.last L)}, c₀⟩
      let eqs' : Fin (L + 1) → LinEq n (L + 1) :=
        Fin.lastCases eq_new fun r => ⟨(lin.eqs r).wires.image liftW, (lin.eqs r).const⟩
      have hwidth' : ∀ r : Fin (L + 1), (eqs' r).wires.card ≤ 3 := by
        intro r
        cases r using Fin.lastCases with
        | last =>
            simp only [eqs', Fin.lastCases_last, eq_new]
            exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (by simp)))
        | cast r' =>
            simp only [eqs', Fin.lastCases_castSucc]
            rw [Finset.card_image_of_injective _ hliftW_inj]
            exact lin.hwidth r'
      have hw12 : inputToLinWireCast a₁ ≠ inputToLinWireCast a₂ :=
        fun h => hne (inputToLinWireCast_injective h)
      have hw1l : inputToLinWireCast a₁ ≠ .inr (Fin.last L) := inputToLinWireCast_ne_last a₁
      have hw2l : inputToLinWireCast a₂ ≠ .inr (Fin.last L) := inputToLinWireCast_ne_last a₂
      have heq_new_holds : ∀ (x : Fin n → Bool) (g_v : Fin (L + 1) → Bool),
          eq_new.holds x g_v ↔
            g_v (Fin.last L) = xor c₀ (xor (Sum.elim x g_v (inputToLinWireCast a₁))
                                           (Sum.elim x g_v (inputToLinWireCast a₂))) := by
        intro x g_v
        unfold LinEq.holds LinEq.evalZ2 eq_new
        have hnot1 : inputToLinWireCast a₁ ∉ ({inputToLinWireCast a₂, .inr (Fin.last L)} : Finset _) := by
          simp [hw12, hw1l]
        have hnot2 : inputToLinWireCast a₂ ∉ ({.inr (Fin.last L)} : Finset _) := by
          simp [hw2l]
        rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton, Sum.elim_inr]
        constructor
        · intro h
          have h1 : boolToZ2 (g_v (Fin.last L)) =
              boolToZ2 c₀ + (boolToZ2 (Sum.elim x g_v (inputToLinWireCast a₁)) +
                             boolToZ2 (Sum.elim x g_v (inputToLinWireCast a₂))) := by
            have h2 := (z2_add_eq_iff (boolToZ2 (g_v (Fin.last L)))
              (boolToZ2 c₀ + (boolToZ2 (Sum.elim x g_v (inputToLinWireCast a₁)) +
                              boolToZ2 (Sum.elim x g_v (inputToLinWireCast a₂)))) 0).mp
              (by rw [← h]; ring)
            simpa using h2.symm
          exact boolToZ2_injective (by rw [h1, boolToZ2_xor, boolToZ2_xor])
        · intro h
          rw [h, boolToZ2_xor, boolToZ2_xor]
          have h1 := z2_add_self (boolToZ2 c₀)
          have h2 := z2_add_self (boolToZ2 (Sum.elim x g_v (inputToLinWireCast a₁)))
          have h3 := z2_add_self (boolToZ2 (Sum.elim x g_v (inputToLinWireCast a₂)))
          calc boolToZ2 c₀ + (boolToZ2 (Sum.elim x g_v (inputToLinWireCast a₁)) +
                (boolToZ2 (Sum.elim x g_v (inputToLinWireCast a₂)) +
                 (boolToZ2 c₀ + (boolToZ2 (Sum.elim x g_v (inputToLinWireCast a₁)) +
                                 boolToZ2 (Sum.elim x g_v (inputToLinWireCast a₂))))))
              = (boolToZ2 c₀ + boolToZ2 c₀) +
                (boolToZ2 (Sum.elim x g_v (inputToLinWireCast a₁)) +
                 boolToZ2 (Sum.elim x g_v (inputToLinWireCast a₁))) +
                (boolToZ2 (Sum.elim x g_v (inputToLinWireCast a₂)) +
                 boolToZ2 (Sum.elim x g_v (inputToLinWireCast a₂))) := by ring
            _ = 0 := by rw [h1, h2, h3]; simp
      have hcast_holds : ∀ (x : Fin n → Bool) (g_v : Fin (L + 1) → Bool) (r' : Fin L),
          (eqs' r'.castSucc).holds x g_v ↔ (lin.eqs r').holds x (fun u => g_v u.castSucc) := by
        intro x g_v r'
        unfold LinEq.holds LinEq.evalZ2 eqs'
        simp only [Fin.lastCases_castSucc]
        rw [Finset.sum_image (fun a _ b _ h => hliftW_inj h)]
        have hcongr : (∑ w ∈ (lin.eqs r').wires, boolToZ2 (Sum.elim x g_v (liftW w))) =
            ∑ w ∈ (lin.eqs r').wires, boolToZ2 (Sum.elim x (fun u => g_v u.castSucc) w) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          cases w <;> rfl
        rw [hcongr]
      have hval_in : ∀ (x : Fin n → Bool) (g_v : Fin (L + 1) → Bool) (a : Fin (n + L)),
          Sum.elim x g_v (inputToLinWireCast a) =
            Fin.addCases x (fun u => g_v u.castSucc) a := by
        intro x g_v a
        refine Fin.addCases (fun i => by simp [inputToLinWireCast])
          (fun u => by simp [inputToLinWireCast]) a
      let lin' : LinLayer n (L + 1) :=
        { eqs := eqs'
          hwidth := hwidth'
          huniq := fun x => by
            let b_last := xor c₀ (xor (linInputVec lin x a₁) (linInputVec lin x a₂))
            let g_snoc : Fin (L + 1) → Bool := Fin.snoc (α := fun _ => Bool) (lin.eval x) b_last
            have hvec : (fun u : Fin L => g_snoc u.castSucc) = lin.eval x := by
              funext u; simp [g_snoc]
            refine ⟨g_snoc, ?_, ?_⟩
            · intro r
              cases r using Fin.lastCases with
              | last =>
                  simp only [eqs', Fin.lastCases_last]
                  rw [heq_new_holds, hval_in, hval_in, hvec]
                  simp [g_snoc, b_last, linInputVec]
              | cast r' =>
                  rw [hcast_holds, hvec]; exact lin.eval_holds x r'
            · intro g_v hg_v
              have hprev : (fun u : Fin L => g_v u.castSucc) = lin.eval x :=
                lin.eval_unique fun r' => (hcast_holds x g_v r').mp (hg_v r'.castSucc)
              have hlast_eq : eq_new.holds x g_v := by simpa [eqs'] using hg_v (Fin.last L)
              have hlast : g_v (Fin.last L) = b_last := by
                have hl0 := (heq_new_holds x g_v).mp hlast_eq
                rw [hval_in, hval_in, hprev] at hl0
                exact hl0
              funext u
              cases u using Fin.lastCases with
              | last => simp [g_snoc, hlast]
              | cast u' =>
                  have hu := congrFun hprev u'
                  simp [g_snoc, hu] }
      have hlin'_eval : ∀ (x : Fin n → Bool),
          (∀ u : Fin L, lin'.eval x u.castSucc = lin.eval x u) ∧
          lin'.eval x (Fin.last L) = nl.eval (linInputVec lin x) u₀ := by
        intro x
        let b_last := xor c₀ (xor (linInputVec lin x a₁) (linInputVec lin x a₂))
        let g_snoc : Fin (L + 1) → Bool := Fin.snoc (α := fun _ => Bool) (lin.eval x) b_last
        have hvec : (fun u : Fin L => g_snoc u.castSucc) = lin.eval x := by
          funext u; simp [g_snoc]
        have heq_sol : lin'.eval x = g_snoc := by
          symm; apply lin'.eval_unique
          intro r
          cases r using Fin.lastCases with
          | last =>
              simp only [lin', eqs', Fin.lastCases_last]
              rw [heq_new_holds, hval_in, hval_in, hvec]
              simp [g_snoc, b_last, linInputVec]
          | cast r' =>
              change (eqs' r'.castSucc).holds x g_snoc
              rw [hcast_holds, hvec]; exact lin.eval_holds x r'
        refine ⟨fun u => by rw [heq_sol]; simp [g_snoc], ?_⟩
        rw [heq_sol, B2Program.eval_eq_lines, hl, hr, hc₀]
        simp [g_snoc, b_last]
      let P_lift : B2Program (n + (L + 1)) (g + 1) := b2ProgramMapInput liftLinInput nl
      obtain ⟨P₁, hP₁_dead, hP₁_lines⟩ :=
        b2_substGateWire_exact P_lift u₀ (.input (Fin.natAdd n (Fin.last L))) false trivial
      obtain ⟨P₂, hP₂_tr, hP₂_deg⟩ := b2_deleteDeadGate_exact P₁ u₀ hP₁_dead
      let mapOut : B2SymWire (n + L) (g + 1) → B2SymWire (n + (L + 1)) g := fun s =>
        match s with
        | .const b => .const b
        | .wire neg (.input a) => .wire neg (.input (liftLinInput a))
        | .wire neg (.gate v) =>
            if hv : v = u₀ then .wire neg (.input (Fin.natAdd n (Fin.last L)))
            else .wire neg (.gate (finDrop u₀ v hv))
      let C' : LinPrefixB2Circuit n :=
        { linSize := L + 1
          nlSize := g
          lin := lin'
          nl := P₂
          out := mapOut out }
      have hvec_lift : ∀ x : Fin n → Bool,
          (fun a : Fin (n + L) => linInputVec lin' x (liftLinInput a)) = linInputVec lin x := by
        intro x; funext a
        refine Fin.addCases (fun i => by simp) (fun u => by simp [(hlin'_eval x).1 u]) a
      have hP₁_eval : ∀ (x : Fin n → Bool) (v : Fin (g + 1)),
          P₁.eval (linInputVec lin' x) v = nl.eval (linInputVec lin x) v := by
        intro x
        have hgo := b2_substGateWire_eval_of_equiv P_lift P₁ u₀
          (.input (Fin.natAdd n (Fin.last L))) false hP₁_lines (linInputVec lin' x) (by
            simp only [B2Program.trace_input, linInputVec_natAdd, (hlin'_eval x).2, Bool.false_xor]
            have htr := b2ProgramMapInput_trace liftLinInput nl (linInputVec lin' x) (.gate u₀)
            rw [hvec_lift] at htr
            exact htr)
        intro v
        rw [hgo v]
        have htr := b2ProgramMapInput_trace liftLinInput nl (linInputVec lin' x) (.gate v)
        rw [hvec_lift] at htr
        exact htr
      have hC'_eval : ∀ x : Fin n → Bool, C'.eval x =
          (LinPrefixB2Circuit.mk L (g + 1) lin nl out).eval x := by
        intro x
        unfold LinPrefixB2Circuit.eval
        dsimp only [C', mapOut]
        cases out with
        | const b => rfl
        | wire neg w =>
            cases w with
            | input a =>
                simp only [B2SymWire.eval, B2Program.trace_input]
                rw [congrFun (hvec_lift x) a]
            | gate v =>
                by_cases hv : v = u₀
                · subst hv
                  simp only [↓reduceDIte, B2SymWire.eval, B2Program.trace_input,
                    linInputVec_natAdd, (hlin'_eval x).2, B2Program.trace_gate]
                · simp only [hv, ↓reduceDIte, B2SymWire.eval, B2Program.trace_gate]
                  have htr := hP₂_tr (linInputVec lin' x) (.gate v) (fun h => hv (B2Wire.gate.inj h))
                  simp only [dropGateWireOfNe, B2Program.trace_gate] at htr
                  rw [htr, hP₁_eval x v]
      have hinDeg_eq : ∀ i : Fin n, inDeg C' i =
          inDeg (LinPrefixB2Circuit.mk L (g + 1) lin nl out) i := by
        intro i
        have hlin_deg : linDeg C' i =
            linDeg (LinPrefixB2Circuit.mk L (g + 1) lin nl out) i +
            (if a₁ = Fin.castAdd L i then 1 else 0) +
            (if a₂ = Fin.castAdd L i then 1 else 0) := by
          unfold linDeg
          dsimp only [C', lin']
          rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
          have hprev : (∑ r : Fin L, if .inl i ∈ (eqs' r.castSucc).wires then 1 else 0) =
              ∑ r : Fin L, if .inl i ∈ (lin.eqs r).wires then 1 else 0 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [eqs', Fin.lastCases_castSucc]
            have hmem : .inl i ∈ (lin.eqs r).wires.image liftW ↔ .inl i ∈ (lin.eqs r).wires := by
              constructor
              · intro hm; rcases Finset.mem_image.mp hm with ⟨w, hw, heq⟩
                cases w with
                | inl j => simp [liftW] at heq; subst heq; exact hw
                | inr u => simp [liftW] at heq
              · intro hm; exact Finset.mem_image.mpr ⟨.inl i, hm, rfl⟩
            simp [hmem]
          rw [hprev]
          simp only [eqs', Fin.lastCases_last, eq_new, Finset.mem_insert, Finset.mem_singleton]
          have h1 : (Sum.inl i : LinWire n (L + 1)) = inputToLinWireCast a₁ ↔ a₁ = Fin.castAdd L i := by
            constructor
            · intro h; exact (inputToLinWireCast_injective (by simpa [inputToLinWireCast] using h)).symm
            · rintro rfl; simp [inputToLinWireCast]
          have h2 : (Sum.inl i : LinWire n (L + 1)) = inputToLinWireCast a₂ ↔ a₂ = Fin.castAdd L i := by
            constructor
            · intro h; exact (inputToLinWireCast_injective (by simpa [inputToLinWireCast] using h)).symm
            · rintro rfl; simp [inputToLinWireCast]
          have h3 : ¬ (Sum.inl i : LinWire n (L + 1)) = .inr (Fin.last L) := by simp
          simp only [h1, h2, h3, or_false]
          by_cases ha1 : a₁ = Fin.castAdd L i
          · have ha2 : a₂ ≠ Fin.castAdd L i := fun h => hne (ha1.trans h.symm)
            simp [ha1, ha2]
          · by_cases ha2 : a₂ = Fin.castAdd L i
            · simp [ha1, ha2]
            · simp [ha1, ha2]
        have hnl_deg : nlPortDeg P₂ (.input (Fin.castAdd (L + 1) i)) +
            (if a₁ = Fin.castAdd L i then 1 else 0) +
            (if a₂ = Fin.castAdd L i then 1 else 0) =
            nlPortDeg nl (.input (Fin.castAdd L i)) := by
          have h1 := hP₂_deg (Fin.castAdd (L + 1) i)
          have hne_i : (B2Wire.input (Fin.natAdd n (Fin.last L)) : B2Wire (n + (L + 1)) (g + 1)) ≠
              .input (Fin.castAdd (L + 1) i) := by
            intro h; injection h with hfin
            have := congrArg Fin.val hfin; simp at this; have := i.isLt; omega
          have h2 := b2_substGateWire_nlPortDeg_of_ne_input P_lift P₁ u₀
            (.input (Fin.natAdd n (Fin.last L))) false hP₁_lines (Fin.castAdd (L + 1) i) hne_i
          have h3 := nlPortDeg_b2ProgramMapInput_of_injective liftLinInput liftLinInput_injective
            nl (Fin.castAdd L i)
          simp only [liftLinInput_castAdd] at h3
          rw [h2, h3] at h1
          have hP1u : (P₁.lines u₀).left = .input (liftLinInput a₁) ∧
              (P₁.lines u₀).right = .input (liftLinInput a₂) := by
            rw [hP₁_lines u₀]
            have hlu := b2ProgramMapInput_lines liftLinInput nl u₀
            dsimp only [P_lift]
            rw [hlu, hl, hr]
            simp [b2WireMapInput]
          rw [hP1u.1, hP1u.2] at h1
          have hl_eq : (B2Wire.input (liftLinInput a₁) : B2Wire (n + (L + 1)) (g + 1)) =
              .input (Fin.castAdd (L + 1) i) ↔ a₁ = Fin.castAdd L i := by
            constructor
            · intro h; injection h with hfin
              exact liftLinInput_injective (by simpa [liftLinInput_castAdd] using hfin)
            · rintro rfl; simp [liftLinInput_castAdd]
          have hr_eq : (B2Wire.input (liftLinInput a₂) : B2Wire (n + (L + 1)) (g + 1)) =
              .input (Fin.castAdd (L + 1) i) ↔ a₂ = Fin.castAdd L i := by
            constructor
            · intro h; injection h with hfin
              exact liftLinInput_injective (by simpa [liftLinInput_castAdd] using hfin)
            · rintro rfl; simp [liftLinInput_castAdd]
          simp only [hl_eq, hr_eq] at h1
          exact h1
        have hout_deg : outUses (mapOut out) (.input (Fin.castAdd (L + 1) i)) =
            outUses out (.input (Fin.castAdd L i)) := by
          cases out with
          | const b => rfl
          | wire neg w =>
              cases w with
              | input a =>
                  simp only [mapOut, outUses]
                  have heq : (B2Wire.input (liftLinInput a) : B2Wire (n + (L + 1)) g) =
                      .input (Fin.castAdd (L + 1) i) ↔
                      (B2Wire.input a : B2Wire (n + L) (g + 1)) = .input (Fin.castAdd L i) := by
                    constructor
                    · intro h; injection h with hfin
                      exact congrArg B2Wire.input (liftLinInput_injective (by simpa using hfin))
                    · intro h; injection h with hfin; subst hfin; simp
                  simp [heq]
              | gate v =>
                  simp only [mapOut]
                  split_ifs with hv
                  · have hne : Fin.last (n + L) ≠ Fin.castAdd (L + 1) i := by
                      intro h; have := congrArg Fin.val h; simp at this; have := i.isLt; omega
                    simp [outUses, hne]
                  · simp [outUses]
        unfold inDeg
        dsimp only [C'] at hlin_deg ⊢
        rw [hlin_deg, hout_deg]
        omega
      have hpot_eq : quadPot C' Q =
          quadPot (LinPrefixB2Circuit.mk L (g + 1) lin nl out) Q := by
        unfold quadPot LinPrefixB2Circuit.size
        have hsum : (∑ i : Fin n, varWeight C' Q i) =
            ∑ i : Fin n, varWeight (LinPrefixB2Circuit.mk L (g + 1) lin nl out) Q i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold varWeight; rw [hinDeg_eq i]
        dsimp only [C']
        rw [hsum]; omega
      exact ⟨C', rfl, rfl, by unfold LinPrefixB2Circuit.size; dsimp only [C']; omega,
        hinDeg_eq, hpot_eq, hC'_eval⟩

/-! #### Rules `N1a–N1e`: Dead Gates, Degenerate Gates, Width-`≤ 2` Linear Rows, & Constant Linear Wires -/

/-- Helper: drop dead gate `u` from an output `B2SymWire m (g + 1)`. -/
def dropOutGate {m g : ℕ} (u : Fin (g + 1)) : B2SymWire m (g + 1) → B2SymWire m g
  | .const b => .const b
  | .wire neg (.input a) => .wire neg (.input a)
  | .wire neg (.gate v) =>
      if hv : v = u then .const false else .wire neg (.gate (finDrop u v hv))

theorem outUses_dropOutGate_input {m g : ℕ} (u : Fin (g + 1)) (out : B2SymWire m (g + 1)) (a : Fin m) :
    outUses (dropOutGate u out) (.input a) = outUses out (.input a) := by
  cases out with
  | const _ => rfl
  | wire _ w =>
      cases w with
      | input j => simp [dropOutGate, outUses]
      | gate v =>
          simp only [dropOutGate]
          split_ifs <;> simp [outUses]

/-- **Rule `N1a` (`n1_delete_dead_nlGate`):**
If nonlinear gate `u` has `wireUseCount C (.gate u) = 0` (`nlPortDeg = 0` and `outUses = 0`),
delete `u` directly: `C'.size + 1 = C.size`, `∀ i, inDeg C' i ≤ inDeg C i`,
`quadPot C' Q + 5 ≤ quadPot C Q`, and exact `C'.eval = C.eval`! -/
theorem n1_delete_dead_nlGate {n S : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
    (u : Fin C.nlSize) (hdead : wireUseCount C (.gate u) = 0) :
    ∃ C' : LinPrefixB2Circuit n,
      C'.size + 1 = C.size ∧
      (∀ i : Fin n, inDeg C' i ≤ inDeg C i) ∧
      quadPot C' Q + 5 ≤ quadPot C Q ∧
      ∀ x : Fin n → Bool, C'.eval x = C.eval x := by
  rcases C with ⟨L, nlSz, lin, nl, out⟩
  cases nlSz with
  | zero => exact Fin.elim0 u
  | succ g =>
      dsimp only at u hdead
      have hnl0 : nlPortDeg nl (.gate u) = 0 := by
        dsimp only [wireUseCount] at hdead; omega
      have hout0 : outUses out (.gate u) = 0 := by
        dsimp only [wireUseCount] at hdead; omega
      obtain ⟨P', hP'_tr, hP'_deg⟩ :=
        b2_deleteDeadGate_exact nl u ((nlPortDeg_eq_zero_iff nl (.gate u)).mp hnl0)
      let C' : LinPrefixB2Circuit n := ⟨L, g, lin, P', dropOutGate u out⟩
      have hin_le : ∀ i : Fin n, inDeg C' i ≤ inDeg (LinPrefixB2Circuit.mk L (g + 1) lin nl out) i := by
        intro i
        have h1 := hP'_deg (Fin.castAdd L i)
        unfold inDeg linDeg
        dsimp only [C']
        rw [outUses_dropOutGate_input]
        omega
      have hpot : quadPot C' Q + 5 ≤ quadPot (LinPrefixB2Circuit.mk L (g + 1) lin nl out) Q := by
        have hpt := quadPot_change_of_pointwise (LinPrefixB2Circuit.mk L (g + 1) lin nl out) Q C' Q
          (fun _ => 0) (fun _ => 0) (fun i => by
            simp only [add_zero]
            exact varWeight_le_of_inDeg_le _ Q C' Q i (hin_le i) id)
        simp only [Finset.sum_const_zero, add_zero] at hpt
        have hsz' : C'.size + 1 = (LinPrefixB2Circuit.mk L (g + 1) lin nl out).size := by
          unfold LinPrefixB2Circuit.size; dsimp only [C']; omega
        omega
      have heval : ∀ x : Fin n → Bool, C'.eval x =
          (LinPrefixB2Circuit.mk L (g + 1) lin nl out).eval x := by
        intro x
        unfold LinPrefixB2Circuit.eval
        dsimp only [C']
        cases out with
        | const b => rfl
        | wire neg w =>
            cases w with
            | input a => rfl
            | gate v =>
                have hvne : v ≠ u := by
                  intro h; subst h; simp [outUses] at hout0
                simp only [dropOutGate, hvne, ↓reduceDIte, B2SymWire.eval, B2Program.trace_gate]
                have htr := hP'_tr (linInputVec lin x) (.gate v) (fun h => hvne (B2Wire.gate.inj h))
                simpa [dropGateWireOfNe] using htr
      exact ⟨C', by unfold LinPrefixB2Circuit.size; dsimp only [C']; omega, hin_le, hpot, heval⟩

/-- **Rule `N1b` (`n1_delete_dead_linWire`):**
If internal linear wire `g₀` appears in ONLY ONE linear equation (`linEqCount C g₀ = 1`) and has
ZERO consumers in `C.nl` and `C.out`, delete `g₀` and its unique row:
`C'.size + 1 ≤ C.size`, `∀ i, inDeg C i = 0 → inDeg C' i = 0`, `quadPot C' Q + 5 ≤ quadPot C Q`,
and exact `C'.eval = C.eval`! -/
theorem n1_delete_dead_linWire {n S : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
    (g₀ : Fin C.linSize)
    (heq1 : linEqCount C g₀ = 1)
    (hnl0 : nlPortDeg C.nl (.input (Fin.natAdd n g₀)) = 0)
    (hout0 : outUses C.out (.input (Fin.natAdd n g₀)) = 0) :
    ∃ C' : LinPrefixB2Circuit n,
      C'.size + 1 ≤ C.size ∧
      (∀ i : Fin n, inDeg C i = 0 → inDeg C' i = 0) ∧
      quadPot C' Q + 5 ≤ quadPot C Q ∧
      ∀ x : Fin n → Bool, C'.eval x = C.eval x := by
  cases hsz : C.linSize with
  | zero => exact Fin.elim0 (hsz ▸ g₀)
  | succ L =>
      rcases C with ⟨linSz, nlSz, lin, nl, out⟩
      dsimp only at hsz; subst hsz; dsimp only at g₀ heq1 hnl0 hout0
      have hcard1 : (Finset.univ.filter fun r : Fin (L + 1) => .inr g₀ ∈ (lin.eqs r).wires).card = 1 := heq1
      obtain ⟨r₀, hr0_eq⟩ := Finset.card_eq_one.mp hcard1
      have hr0_mem : .inr g₀ ∈ (lin.eqs r₀).wires := by
        have hmem : r₀ ∈ Finset.univ.filter fun r : Fin (L + 1) => .inr g₀ ∈ (lin.eqs r).wires := by
          rw [hr0_eq]; exact Finset.mem_singleton_self r₀
        exact (Finset.mem_filter.mp hmem).2
      have hnot_other : ∀ r : Fin L, .inr g₀ ∉ (lin.eqs (r₀.succAbove r)).wires := by
        intro r hmem
        have hm : r₀.succAbove r ∈ Finset.univ.filter fun r : Fin (L + 1) => .inr g₀ ∈ (lin.eqs r).wires :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
        rw [hr0_eq, Finset.mem_singleton] at hm
        exact Fin.succAbove_ne r₀ r hm
      let eqs' : Fin L → LinEq n L := fun r => (lin.eqs (r₀.succAbove r)).dropVar g₀
      let lin' : LinLayer n L :=
        { eqs := eqs'
          hwidth := fun r => (LinEq.dropVar_card_le g₀ _).trans (lin.hwidth _)
          huniq := fun x => by
            refine ⟨fun v => lin.eval x (g₀.succAbove v), ?_, ?_⟩
            · intro r
              unfold LinEq.holds eqs'
              rw [LinEq.evalZ2_dropVar g₀ _ (hnot_other r) x _ (lin.eval x g₀)]
              have hins : Fin.insertNth g₀ (lin.eval x g₀) (fun v => lin.eval x (g₀.succAbove v)) =
                  lin.eval x := by
                funext u
                by_cases hu : u = g₀
                · subst hu; simp
                · conv_lhs => rw [← succAbove_finDrop g₀ u hu]
                  rw [Fin.insertNth_apply_succAbove, succAbove_finDrop]
              rw [hins]; exact lin.eval_holds x (r₀.succAbove r)
            · intro g' hg'
              let b₀ : Bool := z2ToBool ((lin.eqs r₀).evalZ2 x (Fin.insertNth g₀ false g'))
              have hr0_holds : (lin.eqs r₀).holds x (Fin.insertNth g₀ b₀ g') := by
                unfold LinEq.holds LinEq.evalZ2
                rw [← Finset.add_sum_erase _ _ hr0_mem, Sum.elim_inr, Fin.insertNth_apply_same]
                have hfalse : (lin.eqs r₀).evalZ2 x (Fin.insertNth g₀ false g') =
                    boolToZ2 (lin.eqs r₀).const +
                      ∑ w ∈ (lin.eqs r₀).wires.erase (.inr g₀),
                        boolToZ2 (Sum.elim x (Fin.insertNth g₀ b₀ g') w) := by
                  unfold LinEq.evalZ2
                  rw [← Finset.add_sum_erase _ _ hr0_mem, Sum.elim_inr, Fin.insertNth_apply_same]
                  have h0 : boolToZ2 false = 0 := rfl
                  rw [h0, zero_add]
                  congr 1
                  refine Finset.sum_congr rfl fun w hw => ?_
                  have hne := Finset.ne_of_mem_erase hw
                  cases w with
                  | inl i => rfl
                  | inr u =>
                      have hne' : u ≠ g₀ := fun h => hne (congrArg Sum.inr h)
                      simp only [Sum.elim_inr]
                      conv_lhs => rw [← succAbove_finDrop g₀ u hne']
                      conv_rhs => rw [← succAbove_finDrop g₀ u hne']
                      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
                have hb0 : boolToZ2 b₀ = (lin.eqs r₀).evalZ2 x (Fin.insertNth g₀ false g') :=
                  boolToZ2_z2ToBool _
                rw [hb0, hfalse]
                have hself := z2_add_self (boolToZ2 (lin.eqs r₀).const +
                  ∑ w ∈ (lin.eqs r₀).wires.erase (.inr g₀),
                    boolToZ2 (Sum.elim x (Fin.insertNth g₀ b₀ g') w))
                calc boolToZ2 (lin.eqs r₀).const +
                      ((boolToZ2 (lin.eqs r₀).const +
                        ∑ w ∈ (lin.eqs r₀).wires.erase (.inr g₀),
                          boolToZ2 (Sum.elim x (Fin.insertNth g₀ b₀ g') w)) +
                       ∑ w ∈ (lin.eqs r₀).wires.erase (.inr g₀),
                         boolToZ2 (Sum.elim x (Fin.insertNth g₀ b₀ g') w))
                    = (boolToZ2 (lin.eqs r₀).const +
                        ∑ w ∈ (lin.eqs r₀).wires.erase (.inr g₀),
                          boolToZ2 (Sum.elim x (Fin.insertNth g₀ b₀ g') w)) +
                      (boolToZ2 (lin.eqs r₀).const +
                        ∑ w ∈ (lin.eqs r₀).wires.erase (.inr g₀),
                          boolToZ2 (Sum.elim x (Fin.insertNth g₀ b₀ g') w)) := by ring
                  _ = 0 := hself
              have hall : ∀ r : Fin (L + 1), (lin.eqs r).holds x (Fin.insertNth g₀ b₀ g') := by
                intro r
                by_cases hrr : r = r₀
                · subst hrr; exact hr0_holds
                · have h1 := hg' (finDrop r₀ r hrr)
                  unfold LinEq.holds eqs' at h1
                  rw [LinEq.evalZ2_dropVar g₀ _ (hnot_other _) x g' b₀,
                      succAbove_finDrop r₀ r hrr] at h1
                  exact h1
              have hsol := lin.eval_unique hall
              funext v
              have hv := congrFun hsol (g₀.succAbove v)
              simpa [Fin.insertNth_apply_succAbove] using hv }
      have hlin'_eval : ∀ x : Fin n → Bool, ∀ u : Fin (L + 1), ∀ hne : u ≠ g₀,
          lin'.eval x (finDrop g₀ u hne) = lin.eval x u := by
        intro x u hne
        have hsol : lin'.eval x = fun v => lin.eval x (g₀.succAbove v) := by
          symm; apply lin'.eval_unique
          intro r
          unfold LinEq.holds lin' eqs'
          rw [LinEq.evalZ2_dropVar g₀ _ (hnot_other r) x _ (lin.eval x g₀)]
          have hins : Fin.insertNth g₀ (lin.eval x g₀) (fun v => lin.eval x (g₀.succAbove v)) =
              lin.eval x := by
            funext u'
            by_cases hu' : u' = g₀
            · subst hu'; simp
            · conv_lhs => rw [← succAbove_finDrop g₀ u' hu']
              rw [Fin.insertNth_apply_succAbove, succAbove_finDrop]
          rw [hins]; exact lin.eval_holds x (r₀.succAbove r)
        rw [hsol]; dsimp only; rw [succAbove_finDrop]
      let C0 : LinPrefixB2Circuit n := ⟨L + 1, nlSz, lin, nl, out⟩
      let inMap : Fin (n + (L + 1)) → B2SymWire (n + L) 0 := dropLinInMap g₀ (.const false)
      let C' := C0.simplifyWith lin' inMap (fun _ => none)
      have hlinDeg_le : ∀ i : Fin n, linDeg C' i ≤ linDeg C0 i := fun i =>
        linDeg_drop_le_of_eqs C0 C' i r₀.succAbove (Fin.succAbove_right_injective) fun r hm =>
          (LinEq.mem_dropVar_inl_iff g₀ _ i).mp hm
      have huniq_in : ∀ i : Fin n, ∀ a : Fin (n + (L + 1)),
          symHits (Fin.castAdd L i) (inMap a) = 1 → a = Fin.castAdd (L + 1) i :=
        fun i => dropLinInMap_unique_preimage g₀ (.const false) i rfl
      have hdead_pres : ∀ i : Fin n, inDeg C0 i = 0 → inDeg C' i = 0 := fun i h0 =>
        inDeg_simplifyWith_eq_zero C0 lin' inMap (fun _ => none) i h0
          (by have hle := hlinDeg_le i
              change linDeg (C0.simplifyWith lin' inMap (fun _ => none)) i ≤ linDeg C0 i at hle
              have := ((inDeg_eq_zero_iff C0 i).mp h0).1; omega)
          (huniq_in i)
      have hpot := quadPot_drop_of_simplifyWith C0 Q lin' inMap (fun _ => none) Q 1 (le_refl _)
        ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _) (Finset.disjoint_empty_left _)
        ∅ ∅ ∅ ∅ (Finset.disjoint_empty_left _)
        (by simp) (by simp) (fun _ hr hr0 => absurd hr hr0) (by simp)
        hdead_pres (fun y _ _ => hlinDeg_le y) (fun y _ _ => huniq_in y) (by simp)
      simp only [Finset.card_empty, Finset.sum_empty, Finset.empty_inter, mul_zero, add_zero] at hpot
      have heval : ∀ x : Fin n → Bool, C'.eval x = C0.eval x := by
        intro x
        let x_alt : Fin (n + (L + 1)) → Bool := fun a => (inMap a).eval .empty (linInputVec lin' x)
        have hagree : ∀ a : Fin (n + (L + 1)), a ≠ Fin.natAdd n g₀ →
            x_alt a = linInputVec lin x a := by
          intro a
          refine Fin.addCases (fun i _ => by simp [x_alt, inMap, dropLinInMap, B2SymWire.eval])
            (fun u hne => ?_) a
          have hug : u ≠ g₀ := fun h => hne (by rw [h])
          simp [x_alt, inMap, dropLinInMap, hug, B2SymWire.eval, hlin'_eval x u hug]
        have htrace_eq : ∀ (P : B2Program (n + (L + 1)) nlSz),
            nlPortDeg P (.input (Fin.natAdd n g₀)) = 0 →
            ∀ w : B2Wire (n + (L + 1)) nlSz, w ≠ .input (Fin.natAdd n g₀) →
            P.trace x_alt w = P.trace (linInputVec lin x) w := by
          intro P hP0
          have hP_not := (nlPortDeg_eq_zero_iff P (.input (Fin.natAdd n g₀))).mp hP0
          have hgo : ∀ (k : ℕ) (hk : k < nlSz),
              P.eval x_alt ⟨k, hk⟩ = P.eval (linInputVec lin x) ⟨k, hk⟩ := by
            intro k
            induction k using Nat.strong_induction_on with
            | ind k ih =>
                intro hk
                rw [B2Program.eval_eq_lines, B2Program.eval_eq_lines]
                have harg : ∀ w : B2Wire (n + (L + 1)) nlSz,
                    b2WireLt w ⟨k, hk⟩ → w ≠ .input (Fin.natAdd n g₀) →
                    P.trace x_alt w = P.trace (linInputVec lin x) w := by
                  intro w hwlt hwne
                  cases w with
                  | input a => exact hagree a (fun h => hwne (congrArg B2Wire.input h))
                  | gate v =>
                      have h := ih v.val hwlt v.isLt
                      simpa [B2Program.trace_gate] using h
                have ⟨hl, hr⟩ := hP_not ⟨k, hk⟩
                rw [harg _ (P.lines_left_lt ⟨k, hk⟩) hl, harg _ (P.lines_right_lt ⟨k, hk⟩) hr]
          intro w hw
          cases w with
          | input a => exact hagree a (fun h => hw (congrArg B2Wire.input h))
          | gate v => exact hgo v.val v.isLt
        unfold LinPrefixB2Circuit.eval C' LinPrefixB2Circuit.simplifyWith
        dsimp only [C0]
        have hsound := b2SimplifyProgramOv_sound inMap (fun _ => none) nl (linInputVec lin' x)
          (fun _ _ h => by cases h)
        rw [b2SymWireSubst_eval nl _ x_alt (linInputVec lin' x) _ hsound out]
        cases hout_c : out with
        | const b => rfl
        | wire neg w =>
            have hwne : w ≠ .input (Fin.natAdd n g₀) := by
              intro h; rw [hout_c, h] at hout0; simp [outUses] at hout0
            simp only [B2SymWire.eval, htrace_eq nl hnl0 w hwne]
      have hsize : C'.size + 1 ≤ C0.size := by
        unfold LinPrefixB2Circuit.size
        have hcons := b2SimplifyProgramOv_size_add_eliminated inMap (fun _ => none) nl
        change L + C'.nlSize + 1 ≤ (L + 1) + nlSz
        change C'.nlSize + _ = nlSz at hcons
        omega
      exact ⟨C', hsize, hdead_pres, hpot, heval⟩

/-- **Rule `N1c` (`n1_simplify_nl_self_or_degen`):**
If nonlinear gate `u₀` has equal inputs `(C.nl.lines u₀).left = (C.nl.lines u₀).right` OR is not
essential (`isEssentialB2Op (C.nl.lines u₀).op = false`), then running `simplifyWith` with identity
`inMap` eliminates `u₀`, satisfies `C'.size + 1 ≤ C.size`, `quadPot C' Q + 4 ≤ quadPot C Q`,
preserves dead inputs, and preserves exact `eval`! -/
theorem n1_simplify_nl_self_or_degen {n S : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (u₀ : Fin C.nlSize)
    (hbad : (C.nl.lines u₀).left = (C.nl.lines u₀).right ∨
            isEssentialB2Op (C.nl.lines u₀).op = false) :
    ∃ C' : LinPrefixB2Circuit n,
      C'.size + 1 ≤ C.size ∧
      (∀ i : Fin n, inDeg C i = 0 → inDeg C' i = 0) ∧
      quadPot C' Q + 4 ≤ quadPot C Q ∧
      ∀ x : Fin n → Bool, C'.eval x = C.eval x := by
  let inMap : Fin (n + C.linSize) → B2SymWire (n + C.linSize) 0 := idSymInMap (n + C.linSize)
  let S_ov := b2SimplifyProgramOv inMap (fun _ => none) C.nl
  let C' := C.simplifyWith C.lin inMap (fun _ => none)
  have hu0_elim : u₀ ∈ S_ov.eliminated := by
    have hgo : ∀ {g : ℕ} (P : B2Program (n + C.linSize) g) (u : Fin g),
        ((P.lines u).left = (P.lines u).right ∨ isEssentialB2Op (P.lines u).op = false) →
        u ∈ (b2SimplifyProgramOv inMap (fun _ => none) P).eliminated := by
      intro g P
      induction P with
      | empty => intro u; exact Fin.elim0 u
      | @gate g' prev line ih =>
          intro u hu
          cases u using Fin.lastCases with
          | last =>
              simp only [B2Program.lines_gate_last, B2Gate.mapWires] at hu
              have hbad' : line.left = line.right ∨ isEssentialB2Op line.op = false := by
                rcases hu with h1 | h2
                · exact Or.inl (B2Wire.castSucc_injective h1)
                · exact Or.inr h2
              rw [b2SimplifyProgramOv]
              dsimp only
              set prevS := b2SimplifyProgramOv inMap (fun _ => none) prev
              cases hsg : b2SimplifyGate prevS.env line with
              | elim val => exact Finset.mem_insert_self _ _
              | keep line' =>
                  exfalso
                  unfold b2SimplifyGate at hsg
                  cases hl : prevS.env line.left with
                  | const _ => cases hr : prevS.env line.right <;> simp [hl, hr] at hsg
                  | wire neg₁ w₁ =>
                      cases hr : prevS.env line.right with
                      | const _ => simp [hl, hr] at hsg
                      | wire neg₂ w₂ =>
                          simp only [hl, hr] at hsg
                          split_ifs at hsg with hweq hdep2 hdep1
                          rcases hbad' with heq | hne
                          · rw [heq] at hl
                            have h12 := hl.symm.trans hr
                            injection h12 with _ hw
                            exact hweq hw
                          · have hess : isEssentialB2Op (line.op.flipInputs neg₁ neg₂) = true := by
                              unfold isEssentialB2Op
                              cases h1 : (line.op.flipInputs neg₁ neg₂ false false ==
                                  line.op.flipInputs neg₁ neg₂ false true &&
                                  line.op.flipInputs neg₁ neg₂ true false ==
                                  line.op.flipInputs neg₁ neg₂ true true)
                              · cases h2 : (line.op.flipInputs neg₁ neg₂ false false ==
                                    line.op.flipInputs neg₁ neg₂ true false &&
                                    line.op.flipInputs neg₁ neg₂ false true ==
                                    line.op.flipInputs neg₁ neg₂ true true)
                                · rfl
                                · exfalso; exact hdep1 (by simpa using h2)
                              · exfalso; exact hdep2 (by simpa using h1)
                            rw [isEssentialB2Op_flipInputs] at hess
                            rw [hne] at hess; cases hess
          | cast u' =>
              simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires] at hu
              have hbad' : (prev.lines u').left = (prev.lines u').right ∨
                  isEssentialB2Op (prev.lines u').op = false := by
                rcases hu with h1 | h2
                · exact Or.inl (B2Wire.castSucc_injective h1)
                · exact Or.inr h2
              have hprev := ih u' hbad'
              rw [b2SimplifyProgramOv]
              dsimp only
              cases b2SimplifyGate (b2SimplifyProgramOv inMap (fun _ => none) prev).env line with
              | elim _ => exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', hprev, rfl⟩)
              | keep _ => exact Finset.mem_map.mpr ⟨u', hprev, rfl⟩
    exact hgo C.nl u₀ hbad
  have huniq : ∀ i : Fin n, ∀ a : Fin (n + C.linSize),
      symHits (Fin.castAdd C.linSize i) (inMap a) = 1 → a = Fin.castAdd C.linSize i := by
    intro i a ha
    simp only [inMap, idSymInMap, symHits] at ha
    split_ifs at ha with heq
    exact heq
  have hdead_pres : ∀ i : Fin n, inDeg C i = 0 → inDeg C' i = 0 := fun i h0 =>
    inDeg_simplifyWith_eq_zero C C.lin inMap (fun _ => none) i h0
      ((inDeg_eq_zero_iff C i).mp h0).1 (huniq i)
  have hpot := quadPot_drop_of_simplifyWith C Q C.lin inMap (fun _ => none) Q 0 (by omega)
    ∅ {u₀} (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hu0_elim)
    (Finset.disjoint_empty_left _) ∅ ∅ ∅ ∅ (Finset.disjoint_empty_left _)
    (by simp) (by simp) (fun _ hr hr0 => absurd hr hr0) (by simp)
    hdead_pres (fun _ _ _ => le_refl _) (fun y _ _ => huniq y) (by simp)
  simp only [Finset.card_empty, Finset.card_singleton, Finset.sum_empty, Finset.empty_inter,
    mul_zero, mul_one, add_zero] at hpot
  have hsize : C'.size + 1 ≤ C.size := by
    unfold LinPrefixB2Circuit.size
    have hcons := b2SimplifyProgramOv_size_add_eliminated inMap (fun _ => none) C.nl
    have hpos : 1 ≤ S_ov.eliminated.card := Finset.card_pos.mpr ⟨u₀, hu0_elim⟩
    change C.linSize + C'.nlSize + 1 ≤ C.linSize + C.nlSize
    change C'.nlSize + S_ov.eliminated.card = C.nlSize at hcons
    omega
  have heval : ∀ x : Fin n → Bool, C'.eval x = C.eval x := fun x =>
    C.eval_simplifyWith C.lin inMap (fun _ => none) x
      (fun a => by simp [inMap, idSymInMap, B2SymWire.eval])
      (fun _ _ h => by cases h)
  exact ⟨C', hsize, hdead_pres, hpot, heval⟩

/-- **Rule `N1d` (`n1_simplify_linEq_width_le_2`):**
If row `r₀` of `C.lin` has width `≤ 2`, eliminate `r₀` and an internal wire `u₀ ∈ (C.lin.eqs r₀).wires`
via `linLayer_elim_width_le_2` + `simplifyWith`:
`C'.size + 1 ≤ C.size`, `quadPot C' Q + 4 ≤ quadPot C Q` (and `+ 5` when no `I_1^{free}` appears in
row `r₀`!), preserves dead inputs, and preserves exact `eval`! -/
theorem n1_simplify_linEq_width_le_2 {n S : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (r₀ : Fin C.linSize)
    (hw2 : (C.lin.eqs r₀).wires.card ≤ 2) :
    ∃ C' : LinPrefixB2Circuit n,
      C'.size + 1 ≤ C.size ∧
      (∀ i : Fin n, inDeg C i = 0 → inDeg C' i = 0) ∧
      quadPot C' Q + (if ∃ y ∈ freeDeg1Inputs C Q, .inl y ∈ (C.lin.eqs r₀).wires then 4 else 5) ≤
        quadPot C Q ∧
      ∀ x : Fin n → Bool, C'.eval x = C.eval x := by
  rcases C with ⟨linSz, nlSz, lin, nl, out⟩
  cases linSz with
  | zero => exact Fin.elim0 r₀
  | succ L =>
      dsimp only at r₀ hw2
      let C0 : LinPrefixB2Circuit n := ⟨L + 1, nlSz, lin, nl, out⟩
      obtain ⟨u₀, lin', repU₀, w_opt, _, hw_mem, hw_hits, _, hw_lin, _, _, hsol⟩ :=
        linLayer_elim_width_le_2 lin r₀ hw2
      let inMap := dropLinInMap u₀ repU₀
      let C' := C0.simplifyWith lin' inMap (fun _ => none)
      let Extra : Finset (Fin n) := w_opt.toFinset
      have hExtra_not : ∀ i : Fin n, i ∉ Extra → w_opt ≠ some i := by
        intro i hi hopt
        exact hi (Option.mem_toFinset.mpr hopt)
      have hlinDeg_le : ∀ i : Fin n, i ∉ Extra → linDeg C' i ≤ linDeg C0 i := fun i hi =>
        linDeg_drop_le_of_eqs C0 C' i r₀.succAbove (Fin.succAbove_right_injective) fun r hm =>
          hw_lin r i (hExtra_not i hi) hm
      have huniq_in : ∀ i : Fin n, i ∉ Extra →
          ∀ a : Fin (n + (L + 1)),
            symHits (Fin.castAdd L i) (inMap a) = 1 → a = Fin.castAdd (L + 1) i :=
        fun i hi => dropLinInMap_unique_preimage u₀ repU₀ i (hw_hits i (hExtra_not i hi))
      have hdead_pres : ∀ i : Fin n, inDeg C0 i = 0 → inDeg C' i = 0 := by
        intro i h0
        have hi_notE : i ∉ Extra := by
          intro hi
          have hopt : w_opt = some i := Option.mem_toFinset.mp hi
          have hlin0 := ((inDeg_eq_zero_iff C0 i).mp h0).1
          exact (linDeg_eq_zero_iff C0 i).mp hlin0 r₀ (hw_mem i hopt)
        exact inDeg_simplifyWith_eq_zero C0 lin' inMap (fun _ => none) i h0
          (by have hle := hlinDeg_le i hi_notE
              change linDeg (C0.simplifyWith lin' inMap (fun _ => none)) i ≤ linDeg C0 i at hle
              have := ((inDeg_eq_zero_iff C0 i).mp h0).1; omega)
          (huniq_in i hi_notE)
      have hpot := quadPot_drop_of_simplifyWith C0 Q lin' inMap (fun _ => none) Q 1 (le_refl _)
        ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _) (Finset.disjoint_empty_left _)
        ∅ ∅ Extra ∅ (Finset.disjoint_empty_left _)
        (by simp) (by simp) (fun _ hr hr0 => absurd hr hr0) (by simp)
        hdead_pres (fun y _ hne => hlinDeg_le y hne) (fun y _ hne => huniq_in y hne) (by simp)
      simp only [Finset.card_empty, Finset.sum_empty, mul_zero, add_zero] at hpot
      have hExtra_card : (Extra ∩ freeDeg1Inputs C0 Q).card ≤
          if ∃ y ∈ freeDeg1Inputs C0 Q, .inl y ∈ (lin.eqs r₀).wires then 1 else 0 := by
        split_ifs with hex
        · have h1 : Extra.card ≤ 1 := by
            cases w_opt <;> simp [Extra]
          exact (Finset.card_le_card Finset.inter_subset_left).trans h1
        · have hemp : Extra ∩ freeDeg1Inputs C0 Q = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro y hy
            have ⟨hyE, hyF⟩ := Finset.mem_inter.mp hy
            exact hex ⟨y, hyF, hw_mem y (Option.mem_toFinset.mp hyE)⟩
          simp [hemp]
      have hpot_final : quadPot C' Q +
          (if ∃ y ∈ freeDeg1Inputs C0 Q, .inl y ∈ (lin.eqs r₀).wires then 4 else 5) ≤
          quadPot C0 Q := by
        change quadPot C' Q + 5 ≤ quadPot C0 Q + (Extra ∩ freeDeg1Inputs C0 Q).card at hpot
        split_ifs at hExtra_card ⊢ <;> omega
      have hsize : C'.size + 1 ≤ C0.size := by
        unfold LinPrefixB2Circuit.size
        have hcons := b2SimplifyProgramOv_size_add_eliminated inMap (fun _ => none) nl
        change L + C'.nlSize + 1 ≤ (L + 1) + nlSz
        change C'.nlSize + _ = nlSz at hcons
        omega
      have heval : ∀ x : Fin n → Bool, C'.eval x = C0.eval x := fun x =>
        C0.eval_simplifyWith lin' inMap (fun _ => none) x
          (dropLinInMap_eval u₀ repU₀ lin lin' x (hsol x).1 (hsol x).2)
          (fun _ _ h => by cases h)
      exact ⟨C', hsize, hdead_pres, hpot_final, heval⟩

/-- **Rule `N1e` (`n1_elim_const_linWire`):**
If internal linear wire `g₀` has empty support (`C.lin.supp g₀ = ∅`, i.e., `C.lin.eval x g₀` is a
global constant `c₀`), then substituting `g₀ := c₀` makes one row `r₀` linearly dependent on the
other `L` rows, deleting `(r₀, g₀)` with `C'.size + 1 ≤ C.size`, `quadPot C' Q + 5 ≤ quadPot C Q`,
preserving dead inputs and exact `eval`! -/
theorem n1_elim_const_linWire {n S : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (g₀ : Fin C.linSize)
    (hsupp : C.lin.supp g₀ = ∅) :
    ∃ C' : LinPrefixB2Circuit n,
      C'.size + 1 ≤ C.size ∧
      (∀ i : Fin n, inDeg C i = 0 → inDeg C' i = 0) ∧
      quadPot C' Q + 5 ≤ quadPot C Q ∧
      ∀ x : Fin n → Bool, C'.eval x = C.eval x := by
  classical
  rcases C with ⟨linSz, nlSz, lin, nl, out⟩
  cases linSz with
  | zero => exact Fin.elim0 g₀
  | succ L =>
      dsimp only at g₀ hsupp
      let c₀ : Bool := lin.eval (fun _ => false) g₀
      have hconst_g0 : ∀ x : Fin n → Bool, lin.eval x g₀ = c₀ := by
        intro x
        have haff := lin.eval_affine x g₀
        rw [hsupp, Finset.sum_empty, add_zero] at haff
        exact boolToZ2_injective (by simpa [c₀, LinLayer.constVec] using haff)
      let e_sub : Fin (L + 1) → LinEq n L := fun r =>
        ((lin.eqs r).substConst (.inr g₀) c₀).dropVar g₀
      have hnot_g0 : ∀ r : Fin (L + 1), .inr g₀ ∉ ((lin.eqs r).substConst (.inr g₀) c₀).wires := by
        intro r; unfold LinEq.substConst; split_ifs with hm
        · exact Finset.notMem_erase _ _
        · exact hm
      let row : Fin (L + 1) → (Fin L → ZMod 2) := fun r v =>
        if .inr v ∈ (e_sub r).wires then 1 else 0
      have hnot_li : ¬ LinearIndependent (ZMod 2) row := by
        intro hli
        have hcard := hli.fintype_card_le_finrank
        rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_fin] at hcard
        omega
      rw [Fintype.linearIndependent_iff] at hnot_li
      push Not at hnot_li
      obtain ⟨coeff, hcomb, r₀, hr0_ne⟩ := hnot_li
      have hr0_one : coeff r₀ = 1 := by
        rcases z2_eq_zero_or_one (coeff r₀) with h0 | h1
        · exact absurd h0 hr0_ne
        · exact h1
      have hrow_dep : ∀ v : Fin L,
          row r₀ v = ∑ r : Fin L, coeff (r₀.succAbove r) * row (r₀.succAbove r) v := by
        intro v
        have hv := congrFun hcomb v
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), hr0_one, one_mul] at hv
        have h1 := (z2_add_eq_iff (row r₀ v) _ 0).mp hv
        rw [add_zero] at h1
        rw [← h1]
        symm
        refine Finset.sum_nbij (fun r : Fin L => r₀.succAbove r)
          (fun r _ => Finset.mem_erase.mpr ⟨Fin.succAbove_ne r₀ r, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Fin.succAbove_right_injective h)
          (fun r hr => ?_) (fun _ _ => rfl)
        have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        exact ⟨finDrop r₀ r hne, Finset.mem_coe.mpr (Finset.mem_univ _), succAbove_finDrop r₀ r hne⟩
      let eqs' : Fin L → LinEq n L := fun r => e_sub (r₀.succAbove r)
      have hsol_all : ∀ (x : Fin n → Bool) (r : Fin (L + 1)),
          (e_sub r).holds x (fun v => lin.eval x (g₀.succAbove v)) := by
        intro x r
        unfold LinEq.holds e_sub
        rw [LinEq.evalZ2_dropVar g₀ _ (hnot_g0 r) x _ c₀]
        have hins : Fin.insertNth g₀ c₀ (fun v => lin.eval x (g₀.succAbove v)) = lin.eval x := by
          funext u
          by_cases hu : u = g₀
          · subst hu; rw [Fin.insertNth_apply_same, hconst_g0 x]
          · conv_lhs => rw [← succAbove_finDrop g₀ u hu]
            rw [Fin.insertNth_apply_succAbove, succAbove_finDrop]
        rw [LinEq.evalZ2_substConst _ (.inr g₀) c₀ x _ (by simp [Fin.insertNth_apply_same]), hins]
        exact lin.eval_holds x r
      have hdiff_eval : ∀ (x : Fin n → Bool) (g₁ g₂ : Fin L → Bool) (r : Fin (L + 1)),
          (e_sub r).evalZ2 x g₁ + (e_sub r).evalZ2 x g₂ =
            ∑ v : Fin L, row r v * (boolToZ2 (g₁ v) + boolToZ2 (g₂ v)) := by
        intro x g₁ g₂ r
        unfold LinEq.evalZ2
        have hc := z2_add_self (boolToZ2 (e_sub r).const)
        calc (boolToZ2 (e_sub r).const + ∑ w ∈ (e_sub r).wires, boolToZ2 (Sum.elim x g₁ w)) +
              (boolToZ2 (e_sub r).const + ∑ w ∈ (e_sub r).wires, boolToZ2 (Sum.elim x g₂ w))
            = (boolToZ2 (e_sub r).const + boolToZ2 (e_sub r).const) +
              ∑ w ∈ (e_sub r).wires,
                (boolToZ2 (Sum.elim x g₁ w) + boolToZ2 (Sum.elim x g₂ w)) := by
                rw [Finset.sum_add_distrib]; ring
          _ = ∑ w ∈ (e_sub r).wires,
                (boolToZ2 (Sum.elim x g₁ w) + boolToZ2 (Sum.elim x g₂ w)) := by
                rw [hc, zero_add]
          _ = ∑ v : Fin L, row r v * (boolToZ2 (g₁ v) + boolToZ2 (g₂ v)) := by
                have hterm : ∀ w ∈ (e_sub r).wires,
                    boolToZ2 (Sum.elim x g₁ w) + boolToZ2 (Sum.elim x g₂ w) =
                    match w with | .inl _ => 0 | .inr v => boolToZ2 (g₁ v) + boolToZ2 (g₂ v) := by
                  intro w _
                  cases w with
                  | inl i => exact z2_add_self _
                  | inr v => rfl
                rw [Finset.sum_congr rfl hterm]
                let finr : Fin L → LinWire n L := Sum.inr
                have hsub : (Finset.univ.filter fun v : Fin L => .inr v ∈ (e_sub r).wires).image finr ⊆
                    (e_sub r).wires := by
                  intro w hw; rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
                  exact (Finset.mem_filter.mp hv).2
                rw [← Finset.sum_subset hsub]
                · rw [Finset.sum_image (fun a _ b _ h => Sum.inr.inj h)]
                  dsimp only [finr]
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  unfold row
                  split_ifs <;> simp
                · intro w _ hnot
                  cases w with
                  | inl _ => rfl
                  | inr v =>
                      exfalso; apply hnot
                      exact Finset.mem_image.mpr
                        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩, rfl⟩
      let lin' : LinLayer n L :=
        { eqs := eqs'
          hwidth := fun r =>
            (LinEq.dropVar_card_le g₀ _).trans
              ((LinEq.substConst_card_le _ _ _).trans (lin.hwidth _))
          huniq := fun x => by
            let g_sol : Fin L → Bool := fun v => lin.eval x (g₀.succAbove v)
            refine ⟨g_sol, fun r => hsol_all x (r₀.succAbove r), fun g' hg' => ?_⟩
            have hr0_holds : (e_sub r₀).holds x g' := by
              have h0_sol : (e_sub r₀).evalZ2 x g_sol = 0 := hsol_all x r₀
              have hd := hdiff_eval x g' g_sol r₀
              rw [h0_sol, add_zero] at hd
              unfold LinEq.holds
              rw [hd]
              simp_rw [hrow_dep, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun r _ => ?_
              have hmul : (∑ v : Fin L,
                  coeff (r₀.succAbove r) * row (r₀.succAbove r) v *
                    (boolToZ2 (g' v) + boolToZ2 (g_sol v))) =
                  coeff (r₀.succAbove r) *
                    ∑ v : Fin L, row (r₀.succAbove r) v * (boolToZ2 (g' v) + boolToZ2 (g_sol v)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
              rw [hmul, ← hdiff_eval x g' g_sol (r₀.succAbove r)]
              have h1 : (e_sub (r₀.succAbove r)).evalZ2 x g' = 0 := hg' r
              have h2 : (e_sub (r₀.succAbove r)).evalZ2 x g_sol = 0 := hsol_all x (r₀.succAbove r)
              rw [h1, h2, add_zero, mul_zero]
            have hall_sub : ∀ r : Fin (L + 1), (e_sub r).holds x g' := by
              intro r
              by_cases hrr : r = r₀
              · subst hrr; exact hr0_holds
              · have h1 : (e_sub (r₀.succAbove (finDrop r₀ r hrr))).holds x g' :=
                  hg' (finDrop r₀ r hrr)
                rwa [succAbove_finDrop] at h1
            have hall_lin : ∀ r : Fin (L + 1), (lin.eqs r).holds x (Fin.insertNth g₀ c₀ g') := by
              intro r
              have hr := hall_sub r
              unfold LinEq.holds at hr ⊢
              dsimp only [e_sub] at hr
              rw [LinEq.evalZ2_dropVar g₀ _ (hnot_g0 r) x g' c₀,
                  LinEq.evalZ2_substConst _ (.inr g₀) c₀ x _ (by simp [Fin.insertNth_apply_same])] at hr
              exact hr
            have huniq_eq := lin.eval_unique hall_lin
            funext v
            have hv := congrFun huniq_eq (g₀.succAbove v)
            simpa [Fin.insertNth_apply_succAbove, g_sol] using hv }
      have hlin'_eval : ∀ x : Fin n → Bool, ∀ u : Fin (L + 1), ∀ hne : u ≠ g₀,
          lin'.eval x (finDrop g₀ u hne) = lin.eval x u := by
        intro x u hne
        have hsol : lin'.eval x = fun v => lin.eval x (g₀.succAbove v) :=
          (lin'.eval_unique fun r => hsol_all x (r₀.succAbove r)).symm
        rw [hsol]; dsimp only; rw [succAbove_finDrop]
      let C0 : LinPrefixB2Circuit n := ⟨L + 1, nlSz, lin, nl, out⟩
      let inMap : Fin (n + (L + 1)) → B2SymWire (n + L) 0 := dropLinInMap g₀ (.const c₀)
      let C' := C0.simplifyWith lin' inMap (fun _ => none)
      have hlinDeg_le : ∀ i : Fin n, linDeg C' i ≤ linDeg C0 i := fun i =>
        linDeg_drop_le_of_eqs C0 C' i r₀.succAbove (Fin.succAbove_right_injective) fun r hm => by
          have hm1 := (LinEq.mem_dropVar_inl_iff g₀ _ i).mp hm
          unfold LinEq.substConst at hm1
          split_ifs at hm1
          · exact Finset.mem_of_mem_erase hm1
          · exact hm1
      have huniq_in : ∀ i : Fin n, ∀ a : Fin (n + (L + 1)),
          symHits (Fin.castAdd L i) (inMap a) = 1 → a = Fin.castAdd (L + 1) i :=
        fun i => dropLinInMap_unique_preimage g₀ (.const c₀) i rfl
      have hdead_pres : ∀ i : Fin n, inDeg C0 i = 0 → inDeg C' i = 0 := fun i h0 =>
        inDeg_simplifyWith_eq_zero C0 lin' inMap (fun _ => none) i h0
          (by have hle := hlinDeg_le i
              change linDeg (C0.simplifyWith lin' inMap (fun _ => none)) i ≤ linDeg C0 i at hle
              have := ((inDeg_eq_zero_iff C0 i).mp h0).1; omega)
          (huniq_in i)
      have hpot := quadPot_drop_of_simplifyWith C0 Q lin' inMap (fun _ => none) Q 1 (le_refl _)
        ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _) (Finset.disjoint_empty_left _)
        ∅ ∅ ∅ ∅ (Finset.disjoint_empty_left _)
        (by simp) (by simp) (fun _ hr hr0 => absurd hr hr0) (by simp)
        hdead_pres (fun y _ _ => hlinDeg_le y) (fun y _ _ => huniq_in y) (by simp)
      simp only [Finset.card_empty, Finset.sum_empty, Finset.empty_inter, mul_zero, add_zero] at hpot
      have hsize : C'.size + 1 ≤ C0.size := by
        unfold LinPrefixB2Circuit.size
        have hcons := b2SimplifyProgramOv_size_add_eliminated inMap (fun _ => none) nl
        change L + C'.nlSize + 1 ≤ (L + 1) + nlSz
        change C'.nlSize + _ = nlSz at hcons
        omega
      have heval : ∀ x : Fin n → Bool, C'.eval x = C0.eval x := fun x =>
        C0.eval_simplifyWith lin' inMap (fun _ => none) x
          (dropLinInMap_eval g₀ (.const c₀) lin lin' x (hconst_g0 x).symm (hlin'_eval x))
          (fun _ _ h => by cases h)
      exact ⟨C', hsize, hdead_pres, hpot, heval⟩

/-! ### 3.3 Normalization Rules `N2` (CSE), `N3` (Triangles & Same-Pair Diamond), `N4` (Rule 0), & Paul's Rule `N6` -/

/-- Helper: rewire `out : B2SymWire m (g + 1)` when merging gate `u₂` into strictly earlier gate `u₁`
(with polarity `pol`) and deleting dead `u₂`. -/
def mergeOutGate {m g : ℕ} (u₁ u₂ : Fin (g + 1)) (hne : u₁ ≠ u₂) (pol : Bool) :
    B2SymWire m (g + 1) → B2SymWire m g
  | .const b => .const b
  | .wire neg (.input a) => .wire neg (.input a)
  | .wire neg (.gate v) =>
      if hv : v = u₂ then .wire (xor neg pol) (.gate (finDrop u₂ u₁ hne))
      else .wire neg (.gate (finDrop u₂ v hv))

theorem outUses_mergeOutGate_input {m g : ℕ} (u₁ u₂ : Fin (g + 1)) (hne : u₁ ≠ u₂) (pol : Bool)
    (out : B2SymWire m (g + 1)) (a : Fin m) :
    outUses (mergeOutGate u₁ u₂ hne pol out) (.input a) = outUses out (.input a) := by
  cases out with
  | const _ => rfl
  | wire _ w =>
      cases w with
      | input j => simp [mergeOutGate, outUses]
      | gate v =>
          simp only [mergeOutGate]
          split_ifs <;> simp [outUses]

/-- **Rule `N2` (`n2_cse_merge_nlGates`):**
If two nonlinear gates `u₁, u₂` with `u₁.val < u₂.val` compute the same Boolean function up to
negation (`pol`), rewire every reader of `u₂` to `u₁` (with polarity `pol`) and delete dead `u₂`:
`C'.size + 1 = C.size`, `∀ i, inDeg C' i ≤ inDeg C i`, `quadPot C' Q + 5 ≤ quadPot C Q`,
and exact `C'.eval = C.eval`! -/
theorem n2_cse_merge_nlGates {n S : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
    (u₁ u₂ : Fin C.nlSize) (hlt : u₁.val < u₂.val) (pol : Bool)
    (heqv : ∀ x : Fin n → Bool,
      C.nl.eval (linInputVec C.lin x) u₂ = xor pol (C.nl.eval (linInputVec C.lin x) u₁)) :
    ∃ C' : LinPrefixB2Circuit n,
      C'.size + 1 = C.size ∧
      (∀ i : Fin n, inDeg C' i ≤ inDeg C i) ∧
      quadPot C' Q + 5 ≤ quadPot C Q ∧
      ∀ x : Fin n → Bool, C'.eval x = C.eval x := by
  rcases C with ⟨L, nlSz, lin, nl, out⟩
  cases nlSz with
  | zero => exact Fin.elim0 u₂
  | succ g =>
      dsimp only at u₁ u₂ hlt heqv
      have hne : u₁ ≠ u₂ := fun h => by rw [h] at hlt; omega
      obtain ⟨P₁, hP₁_dead, hP₁_lines⟩ :=
        b2_substGateWire_exact nl u₂ (.gate u₁) pol hlt
      obtain ⟨P₂, hP₂_tr, hP₂_deg⟩ := b2_deleteDeadGate_exact P₁ u₂ hP₁_dead
      let C' : LinPrefixB2Circuit n := ⟨L, g, lin, P₂, mergeOutGate u₁ u₂ hne pol out⟩
      have hP₁_eval : ∀ x : Fin n → Bool, ∀ v : Fin (g + 1),
          P₁.eval (linInputVec lin x) v = nl.eval (linInputVec lin x) v := fun x =>
        b2_substGateWire_eval_of_equiv nl P₁ u₂ (.gate u₁) pol hP₁_lines (linInputVec lin x)
          (by simpa [B2Program.trace_gate] using heqv x)
      have hin_le : ∀ i : Fin n, inDeg C' i ≤ inDeg (LinPrefixB2Circuit.mk L (g + 1) lin nl out) i := by
        intro i
        have h1 := hP₂_deg (Fin.castAdd L i)
        have h2 := b2_substGateWire_nlPortDeg_of_ne_input nl P₁ u₂ (.gate u₁) pol hP₁_lines
          (Fin.castAdd L i) (by intro h; cases h)
        rw [h2] at h1
        unfold inDeg linDeg
        dsimp only [C']
        rw [outUses_mergeOutGate_input]
        omega
      have hpot : quadPot C' Q + 5 ≤ quadPot (LinPrefixB2Circuit.mk L (g + 1) lin nl out) Q := by
        have hpt := quadPot_change_of_pointwise (LinPrefixB2Circuit.mk L (g + 1) lin nl out) Q C' Q
          (fun _ => 0) (fun _ => 0) (fun i => by
            simp only [add_zero]
            exact varWeight_le_of_inDeg_le _ Q C' Q i (hin_le i) id)
        simp only [Finset.sum_const_zero, add_zero] at hpt
        have hsz : C'.size + 1 = (LinPrefixB2Circuit.mk L (g + 1) lin nl out).size := by
          unfold LinPrefixB2Circuit.size; dsimp only [C']; omega
        omega
      have heval : ∀ x : Fin n → Bool, C'.eval x =
          (LinPrefixB2Circuit.mk L (g + 1) lin nl out).eval x := by
        intro x
        unfold LinPrefixB2Circuit.eval
        dsimp only [C']
        cases out with
        | const b => rfl
        | wire neg w =>
            cases w with
            | input a => rfl
            | gate v =>
                by_cases hv : v = u₂
                · subst hv
                  simp only [mergeOutGate, ↓reduceDIte, B2SymWire.eval, B2Program.trace_gate]
                  have htr := hP₂_tr (linInputVec lin x) (.gate u₁) (fun h => hne (B2Wire.gate.inj h))
                  simp only [dropGateWireOfNe, B2Program.trace_gate] at htr
                  rw [htr, hP₁_eval x u₁, heqv x]
                  cases neg <;> cases pol <;> cases nl.eval (linInputVec lin x) u₁ <;> rfl
                · simp only [mergeOutGate, hv, ↓reduceDIte, B2SymWire.eval, B2Program.trace_gate]
                  have htr := hP₂_tr (linInputVec lin x) (.gate v) (fun h => hv (B2Wire.gate.inj h))
                  simp only [dropGateWireOfNe, B2Program.trace_gate] at htr
                  rw [htr, hP₁_eval x v]
      exact ⟨C', by unfold LinPrefixB2Circuit.size; dsimp only [C']; omega, hin_le, hpot, heval⟩

/-- General helper powering BOTH `N3` triangle collapse (`n3_triangle_nl_nl`) AND `N3` same-pair
diamond collapse (`n3_diamond_samePair`): if `u₁` has `wireUseCount = 1` with sole reader `u₂`,
and `u₂` can be replaced by `⟨op', l', r'⟩` (not reading `.gate u₁`, respecting port budget of
`u₁` + `u₂`), then replacing `u₂` and deleting dead `u₁` shrinks `C.size` by `1` and drops
`quadPot` by `≥ 5`! -/
theorem n3_replace_and_delete_nlGate {n S : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (u₁ u₂ : Fin C.nlSize) (hne : u₁ ≠ u₂)
    (hout0 : outUses C.out (.gate u₁) = 0)
    (hsole : ∀ v : Fin C.nlSize, v ≠ u₂ →
      (C.nl.lines v).left ≠ .gate u₁ ∧ (C.nl.lines v).right ≠ .gate u₁)
    (op' : B2Op) (l' r' : B2Wire (n + C.linSize) C.nlSize)
    (hl_lt : b2WireLt l' u₂) (hr_lt : b2WireLt r' u₂)
    (hl_ne : l' ≠ .gate u₁) (hr_ne : r' ≠ .gate u₁)
    (heqv : ∀ x : Fin n → Bool,
      op' (C.nl.trace (linInputVec C.lin x) l') (C.nl.trace (linInputVec C.lin x) r') =
        C.nl.eval (linInputVec C.lin x) u₂)
    (hport_budget : ∀ i : Fin n,
      (if l' = .input (Fin.castAdd C.linSize i) then 1 else 0) +
      (if r' = .input (Fin.castAdd C.linSize i) then 1 else 0) ≤
      (if (C.nl.lines u₂).left = .input (Fin.castAdd C.linSize i) then 1 else 0) +
      (if (C.nl.lines u₂).right = .input (Fin.castAdd C.linSize i) then 1 else 0) +
      (if (C.nl.lines u₁).left = .input (Fin.castAdd C.linSize i) then 1 else 0) +
      (if (C.nl.lines u₁).right = .input (Fin.castAdd C.linSize i) then 1 else 0)) :
    ∃ C' : LinPrefixB2Circuit n,
      C'.size + 1 = C.size ∧
      (∀ i : Fin n, inDeg C' i ≤ inDeg C i) ∧
      quadPot C' Q + 5 ≤ quadPot C Q ∧
      ∀ x : Fin n → Bool, C'.eval x = C.eval x := by
  rcases C with ⟨L, nlSz, lin, nl, out⟩
  cases nlSz with
  | zero => exact Fin.elim0 u₁
  | succ g =>
      dsimp only at u₁ u₂ hne hout0 hsole l' r' hl_lt hr_lt hl_ne hr_ne heqv hport_budget
      let Dom : (Fin (n + L) → Bool) → Prop := fun y => ∃ x : Fin n → Bool, y = linInputVec lin x
      obtain ⟨P₁, hP₁_eval, hP₁_u2, hP₁_other, _, _⟩ :=
        b2_exists_replaceGate_on Dom nl u₂ op' l' r' hl_lt hr_lt (by
          rintro y ⟨x, rfl⟩; exact heqv x)
      have hP₁_dead : ∀ v : Fin (g + 1), (P₁.lines v).left ≠ .gate u₁ ∧ (P₁.lines v).right ≠ .gate u₁ := by
        intro v
        by_cases hv : v = u₂
        · subst hv; rw [hP₁_u2]; exact ⟨hl_ne, hr_ne⟩
        · rw [hP₁_other v hv]; exact hsole v hv
      obtain ⟨P₂, hP₂_tr, hP₂_deg⟩ := b2_deleteDeadGate_exact P₁ u₁ hP₁_dead
      let C' : LinPrefixB2Circuit n := ⟨L, g, lin, P₂, dropOutGate u₁ out⟩
      have hin_le : ∀ i : Fin n, inDeg C' i ≤ inDeg (LinPrefixB2Circuit.mk L (g + 1) lin nl out) i := by
        intro i
        have hdeg2 := hP₂_deg (Fin.castAdd L i)
        have hP1u1 : P₁.lines u₁ = nl.lines u₁ := hP₁_other u₁ hne
        rw [hP1u1] at hdeg2
        -- Compare `nlPortDeg P₁` and `nlPortDeg nl`!
        have hP1_nl :
            nlPortDeg P₁ (.input (Fin.castAdd L i)) +
              ((if (nl.lines u₂).left = .input (Fin.castAdd L i) then 1 else 0) +
               (if (nl.lines u₂).right = .input (Fin.castAdd L i) then 1 else 0)) =
            nlPortDeg nl (.input (Fin.castAdd L i)) +
              ((if l' = .input (Fin.castAdd L i) then 1 else 0) +
               (if r' = .input (Fin.castAdd L i) then 1 else 0)) := by
          unfold nlPortDeg
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₂),
              ← Finset.add_sum_erase Finset.univ
                (fun v => (if (nl.lines v).left = .input (Fin.castAdd L i) then 1 else 0) +
                          (if (nl.lines v).right = .input (Fin.castAdd L i) then 1 else 0))
                (Finset.mem_univ u₂)]
          have hrest :
              (∑ v ∈ Finset.univ.erase u₂,
                ((if (P₁.lines v).left = .input (Fin.castAdd L i) then 1 else 0) +
                 (if (P₁.lines v).right = .input (Fin.castAdd L i) then 1 else 0))) =
              ∑ v ∈ Finset.univ.erase u₂,
                ((if (nl.lines v).left = .input (Fin.castAdd L i) then 1 else 0) +
                 (if (nl.lines v).right = .input (Fin.castAdd L i) then 1 else 0)) := by
            refine Finset.sum_congr rfl fun v hv => ?_
            rw [hP₁_other v (Finset.ne_of_mem_erase hv)]
          rw [hP₁_u2, hrest]; dsimp only; omega
        have hbd := hport_budget i
        unfold inDeg linDeg
        dsimp only [C']
        rw [outUses_dropOutGate_input]
        omega
      have hpot : quadPot C' Q + 5 ≤ quadPot (LinPrefixB2Circuit.mk L (g + 1) lin nl out) Q := by
        have hpt := quadPot_change_of_pointwise (LinPrefixB2Circuit.mk L (g + 1) lin nl out) Q C' Q
          (fun _ => 0) (fun _ => 0) (fun i => by
            simp only [add_zero]
            exact varWeight_le_of_inDeg_le _ Q C' Q i (hin_le i) id)
        simp only [Finset.sum_const_zero, add_zero] at hpt
        have hsz : C'.size + 1 = (LinPrefixB2Circuit.mk L (g + 1) lin nl out).size := by
          unfold LinPrefixB2Circuit.size; dsimp only [C']; omega
        omega
      have heval : ∀ x : Fin n → Bool, C'.eval x =
          (LinPrefixB2Circuit.mk L (g + 1) lin nl out).eval x := by
        intro x
        unfold LinPrefixB2Circuit.eval
        dsimp only [C']
        cases out with
        | const b => rfl
        | wire neg w =>
            cases w with
            | input a => rfl
            | gate v =>
                have hvne : v ≠ u₁ := by
                  intro h; subst h; simp [outUses] at hout0
                simp only [dropOutGate, hvne, ↓reduceDIte, B2SymWire.eval, B2Program.trace_gate]
                have htr := hP₂_tr (linInputVec lin x) (.gate v) (fun h => hvne (B2Wire.gate.inj h))
                simp only [dropGateWireOfNe, B2Program.trace_gate] at htr
                rw [htr, congrFun (hP₁_eval (linInputVec lin x) ⟨x, rfl⟩) v]
      exact ⟨C', by unfold LinPrefixB2Circuit.size; dsimp only [C']; omega, hin_le, hpot, heval⟩

/-- **Rule `N3a` (`n3_triangle_nl_nl`):**
2-gate nonlinear triangle collapse: `u₁` has `wireUseCount = 1` feeding only `u₂`, and `u₁, u₂`
share an input wire `w₀`! Replaces `u₂` with a single `B_2` gate on `(w₁, w₀)` and deletes `u₁`:
`C'.size + 1 = C.size`, `∀ i, inDeg C' i ≤ inDeg C i`, `quadPot C' Q + 5 ≤ quadPot C Q`! -/
theorem n3_triangle_nl_nl {n S : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
    (u₁ u₂ : Fin C.nlSize) (w₀ w₁ : B2Wire (n + C.linSize) C.nlSize)
    (huse1 : wireUseCount C (.gate u₁) = 1)
    (hu1_ports : ((C.nl.lines u₁).left = w₀ ∧ (C.nl.lines u₁).right = w₁) ∨
                 ((C.nl.lines u₁).left = w₁ ∧ (C.nl.lines u₁).right = w₀))
    (hu2_ports : ((C.nl.lines u₂).left = .gate u₁ ∧ (C.nl.lines u₂).right = w₀) ∨
                 ((C.nl.lines u₂).left = w₀ ∧ (C.nl.lines u₂).right = .gate u₁)) :
    ∃ C' : LinPrefixB2Circuit n,
      C'.size + 1 = C.size ∧
      (∀ i : Fin n, inDeg C' i ≤ inDeg C i) ∧
      quadPot C' Q + 5 ≤ quadPot C Q ∧
      ∀ x : Fin n → Bool, C'.eval x = C.eval x := by
  have hu1_lt_u2 : u₁.val < u₂.val := by
    rcases hu2_ports with ⟨hl, _⟩ | ⟨_, hr⟩
    · have h := C.nl.lines_left_lt u₂; rw [hl] at h; exact h
    · have h := C.nl.lines_right_lt u₂; rw [hr] at h; exact h
  have hne : u₁ ≠ u₂ := fun h => by rw [h] at hu1_lt_u2; omega
  have hnl1 : nlPortDeg C.nl (.gate u₁) = 1 ∧ outUses C.out (.gate u₁) = 0 := by
    have hge1 : 1 ≤ nlPortDeg C.nl (.gate u₁) := by
      unfold nlPortDeg
      have hterm : 1 ≤ (if (C.nl.lines u₂).left = .gate u₁ then 1 else 0) +
                       (if (C.nl.lines u₂).right = .gate u₁ then 1 else 0) := by
        rcases hu2_ports with ⟨hl, _⟩ | ⟨_, hr⟩
        · simp [hl]
        · simp [hr]
      calc 1 ≤ _ := hterm
        _ ≤ _ := Finset.single_le_sum (f := fun v => (if (C.nl.lines v).left = .gate u₁ then 1 else 0) +
              (if (C.nl.lines v).right = .gate u₁ then 1 else 0)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u₂)
    unfold wireUseCount at huse1; omega
  obtain ⟨u_r, _, hu_uniq⟩ := exists_unique_reader_of_nlPortDeg_eq_one C.nl (.gate u₁) hnl1.1
  have hur_eq : u_r = u₂ := by
    by_contra hne'
    have hnot := hu_uniq u₂ (Ne.symm hne')
    rcases hu2_ports with ⟨hl, _⟩ | ⟨_, hr⟩
    · exact hnot.1 hl
    · exact hnot.2 hr
  subst u_r
  have hw0_lt_u1 : b2WireLt w₀ u₁ := by
    rcases hu1_ports with ⟨hl, _⟩ | ⟨_, hr⟩
    · rw [← hl]; exact C.nl.lines_left_lt u₁
    · rw [← hr]; exact C.nl.lines_right_lt u₁
  have hw1_lt_u1 : b2WireLt w₁ u₁ := by
    rcases hu1_ports with ⟨_, hr⟩ | ⟨hl, _⟩
    · rw [← hr]; exact C.nl.lines_right_lt u₁
    · rw [← hl]; exact C.nl.lines_left_lt u₁
  have hb2_trans : ∀ w : B2Wire (n + C.linSize) C.nlSize, b2WireLt w u₁ → b2WireLt w u₂ := by
    intro w hw; cases w with
    | input _ => trivial
    | gate v => exact lt_trans hw hu1_lt_u2
  have hw_ne_u1 : ∀ w : B2Wire (n + C.linSize) C.nlSize, b2WireLt w u₁ → w ≠ .gate u₁ := by
    intro w hw heq; subst heq; change u₁.val < u₁.val at hw; omega
  -- Construct combined `B2Op` `op' (val w₁) (val w₀) = eval u₂`!
  let op1_fn : Bool → Bool → Bool := fun v1 v0 =>
    if (C.nl.lines u₁).left = w₀ then (C.nl.lines u₁).op v0 v1 else (C.nl.lines u₁).op v1 v0
  let op' : B2Op := fun v1 v0 =>
    if (C.nl.lines u₂).left = .gate u₁ then (C.nl.lines u₂).op (op1_fn v1 v0) v0
    else (C.nl.lines u₂).op v0 (op1_fn v1 v0)
  have hop1_eval : ∀ x : Fin n → Bool,
      op1_fn (C.nl.trace (linInputVec C.lin x) w₁) (C.nl.trace (linInputVec C.lin x) w₀) =
        C.nl.eval (linInputVec C.lin x) u₁ := by
    intro x
    rw [B2Program.eval_eq_lines]
    unfold op1_fn
    rcases hu1_ports with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simp only [hl, ↓reduceIte, hr]
    · by_cases heq : (C.nl.lines u₁).left = w₀
      · have h01 : w₁ = w₀ := hl.symm.trans heq
        simp only [heq, ↓reduceIte]; rw [hr, h01]
      · simp only [heq, ↓reduceIte]; rw [hl, hr]
  refine n3_replace_and_delete_nlGate C Q u₁ u₂ hne hnl1.2 hu_uniq op' w₁ w₀
    (hb2_trans w₁ hw1_lt_u1) (hb2_trans w₀ hw0_lt_u1)
    (hw_ne_u1 w₁ hw1_lt_u1) (hw_ne_u1 w₀ hw0_lt_u1) (fun x => ?_) (fun i => ?_)
  · rw [B2Program.eval_eq_lines]
    unfold op'
    rw [hop1_eval x]
    rcases hu2_ports with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simp only [hl, ↓reduceIte, hr, B2Program.trace_gate]
    · by_cases heq : (C.nl.lines u₂).left = .gate u₁
      · exact absurd (hl.symm.trans heq) (hw_ne_u1 w₀ hw0_lt_u1)
      · simp only [heq, ↓reduceIte]; rw [hl, hr]; rfl
  · rcases hu1_ports with ⟨h1l, h1r⟩ | ⟨h1l, h1r⟩ <;>
      rcases hu2_ports with ⟨h2l, h2r⟩ | ⟨h2l, h2r⟩ <;>
      rw [h1l, h1r, h2l, h2r] <;> omega

/-- **Rule `N3c` (`n3_diamond_samePair`):**
Same-pair diamond collapse: `u₁` has `wireUseCount = 1` feeding only `u₂`, `u₂` pairs `(.gate u₁, .gate u₃)`,
and `u₁, u₃` share the exact same unordered input pair `{w₀, w₁}`! Replaces `u₂` with `op'(w₀, w₁)`
and deletes dead `u₁`: `C'.size + 1 = C.size`, `∀ i, inDeg C' i ≤ inDeg C i`,
`quadPot C' Q + 5 ≤ quadPot C Q`! -/
theorem n3_diamond_samePair {n S : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
    (u₁ u₂ u₃ : Fin C.nlSize) (w₀ w₁ : B2Wire (n + C.linSize) C.nlSize)
    (huse1 : wireUseCount C (.gate u₁) = 1) (hne13 : u₁ ≠ u₃)
    (hu1_ports : ((C.nl.lines u₁).left = w₀ ∧ (C.nl.lines u₁).right = w₁) ∨
                 ((C.nl.lines u₁).left = w₁ ∧ (C.nl.lines u₁).right = w₀))
    (hu3_ports : ((C.nl.lines u₃).left = w₀ ∧ (C.nl.lines u₃).right = w₁) ∨
                 ((C.nl.lines u₃).left = w₁ ∧ (C.nl.lines u₃).right = w₀))
    (hu2_ports : ((C.nl.lines u₂).left = .gate u₁ ∧ (C.nl.lines u₂).right = .gate u₃) ∨
                 ((C.nl.lines u₂).left = .gate u₃ ∧ (C.nl.lines u₂).right = .gate u₁)) :
    ∃ C' : LinPrefixB2Circuit n,
      C'.size + 1 = C.size ∧
      (∀ i : Fin n, inDeg C' i ≤ inDeg C i) ∧
      quadPot C' Q + 5 ≤ quadPot C Q ∧
      ∀ x : Fin n → Bool, C'.eval x = C.eval x := by
  have hu1_lt_u2 : u₁.val < u₂.val := by
    rcases hu2_ports with ⟨hl, _⟩ | ⟨_, hr⟩
    · have h := C.nl.lines_left_lt u₂; rw [hl] at h; exact h
    · have h := C.nl.lines_right_lt u₂; rw [hr] at h; exact h
  have hne : u₁ ≠ u₂ := fun h => by rw [h] at hu1_lt_u2; omega
  have hnl1 : nlPortDeg C.nl (.gate u₁) = 1 ∧ outUses C.out (.gate u₁) = 0 := by
    have hge1 : 1 ≤ nlPortDeg C.nl (.gate u₁) := by
      unfold nlPortDeg
      have hterm : 1 ≤ (if (C.nl.lines u₂).left = .gate u₁ then 1 else 0) +
                       (if (C.nl.lines u₂).right = .gate u₁ then 1 else 0) := by
        rcases hu2_ports with ⟨hl, _⟩ | ⟨_, hr⟩
        · simp [hl]
        · simp [hr]
      calc 1 ≤ _ := hterm
        _ ≤ _ := Finset.single_le_sum (f := fun v => (if (C.nl.lines v).left = .gate u₁ then 1 else 0) +
              (if (C.nl.lines v).right = .gate u₁ then 1 else 0)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u₂)
    unfold wireUseCount at huse1; omega
  obtain ⟨u_r, _, hu_uniq⟩ := exists_unique_reader_of_nlPortDeg_eq_one C.nl (.gate u₁) hnl1.1
  have hur_eq : u_r = u₂ := by
    by_contra hne'
    have hnot := hu_uniq u₂ (Ne.symm hne')
    rcases hu2_ports with ⟨hl, _⟩ | ⟨_, hr⟩
    · exact hnot.1 hl
    · exact hnot.2 hr
  subst u_r
  have hw0_lt_u1 : b2WireLt w₀ u₁ := by
    rcases hu1_ports with ⟨hl, _⟩ | ⟨_, hr⟩
    · rw [← hl]; exact C.nl.lines_left_lt u₁
    · rw [← hr]; exact C.nl.lines_right_lt u₁
  have hw1_lt_u1 : b2WireLt w₁ u₁ := by
    rcases hu1_ports with ⟨_, hr⟩ | ⟨hl, _⟩
    · rw [← hr]; exact C.nl.lines_right_lt u₁
    · rw [← hl]; exact C.nl.lines_left_lt u₁
  have hb2_trans : ∀ w : B2Wire (n + C.linSize) C.nlSize, b2WireLt w u₁ → b2WireLt w u₂ := by
    intro w hw; cases w with
    | input _ => trivial
    | gate v => exact lt_trans hw hu1_lt_u2
  have hw_ne_u1 : ∀ w : B2Wire (n + C.linSize) C.nlSize, b2WireLt w u₁ → w ≠ .gate u₁ := by
    intro w hw heq; subst heq; change u₁.val < u₁.val at hw; omega
  let op1_fn : Bool → Bool → Bool := fun v0 v1 =>
    if (C.nl.lines u₁).left = w₀ then (C.nl.lines u₁).op v0 v1 else (C.nl.lines u₁).op v1 v0
  let op3_fn : Bool → Bool → Bool := fun v0 v1 =>
    if (C.nl.lines u₃).left = w₀ then (C.nl.lines u₃).op v0 v1 else (C.nl.lines u₃).op v1 v0
  let op' : B2Op := fun v0 v1 =>
    if (C.nl.lines u₂).left = .gate u₁ then (C.nl.lines u₂).op (op1_fn v0 v1) (op3_fn v0 v1)
    else (C.nl.lines u₂).op (op3_fn v0 v1) (op1_fn v0 v1)
  have hop1_eval : ∀ x : Fin n → Bool,
      op1_fn (C.nl.trace (linInputVec C.lin x) w₀) (C.nl.trace (linInputVec C.lin x) w₁) =
        C.nl.eval (linInputVec C.lin x) u₁ := by
    intro x; rw [B2Program.eval_eq_lines]; unfold op1_fn
    rcases hu1_ports with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simp only [hl, ↓reduceIte, hr]
    · by_cases heq : (C.nl.lines u₁).left = w₀
      · have h01 : w₁ = w₀ := hl.symm.trans heq; simp only [heq, ↓reduceIte]; rw [hr, h01]
      · simp only [heq, ↓reduceIte]; rw [hl, hr]
  have hop3_eval : ∀ x : Fin n → Bool,
      op3_fn (C.nl.trace (linInputVec C.lin x) w₀) (C.nl.trace (linInputVec C.lin x) w₁) =
        C.nl.eval (linInputVec C.lin x) u₃ := by
    intro x; rw [B2Program.eval_eq_lines]; unfold op3_fn
    rcases hu3_ports with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simp only [hl, ↓reduceIte, hr]
    · by_cases heq : (C.nl.lines u₃).left = w₀
      · have h01 : w₁ = w₀ := hl.symm.trans heq; simp only [heq, ↓reduceIte]; rw [hr, h01]
      · simp only [heq, ↓reduceIte]; rw [hl, hr]
  refine n3_replace_and_delete_nlGate C Q u₁ u₂ hne hnl1.2 hu_uniq op' w₀ w₁
    (hb2_trans w₀ hw0_lt_u1) (hb2_trans w₁ hw1_lt_u1)
    (hw_ne_u1 w₀ hw0_lt_u1) (hw_ne_u1 w₁ hw1_lt_u1) (fun x => ?_) (fun i => ?_)
  · rw [B2Program.eval_eq_lines]; unfold op'; rw [hop1_eval x, hop3_eval x]
    rcases hu2_ports with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simp only [hl, ↓reduceIte, hr, B2Program.trace_gate]
    · by_cases heq : (C.nl.lines u₂).left = .gate u₁
      · exact absurd (B2Wire.gate.inj (heq.symm.trans hl)) hne13
      · simp only [heq, ↓reduceIte]; rw [hl, hr]; rfl
  · rcases hu1_ports with ⟨h1l, h1r⟩ | ⟨h1l, h1r⟩ <;> rw [h1l, h1r] <;> omega

/-- Convert a `LinWire n L` into an input index `Fin (n + L)`. -/
def linWireToInput {n L : ℕ} : LinWire n L → Fin (n + L)
  | .inl i => Fin.castAdd L i
  | .inr u => Fin.natAdd n u

@[simp] theorem linInputVec_linWireToInput {n L : ℕ} (lin : LinLayer n L) (x : Fin n → Bool)
    (w : LinWire n L) :
    linInputVec lin x (linWireToInput w) = Sum.elim x (lin.eval x) w := by
  cases w <;> simp [linWireToInput]

/-- Lift a `B2SymWire m g` along an input map `f : Fin m → Fin m'`. -/
def b2SymWireMapInput {m m' g : ℕ} (f : Fin m → Fin m') : B2SymWire m g → B2SymWire m' g
  | .const b => .const b
  | .wire neg w => .wire neg (b2WireMapInput f w)

/-- **Rule `N3b` (`n3_triangle_lin_nl`):**
Linear-to-nonlinear triangle collapse: if internal linear wire `g₀` appears in ONLY ONE width-3
equation `r₀` (`wires = {.inr g₀, w₁, w₂}`), has `outUses = 0`, and has sole nonlinear reader `u₂`
pairing `(.input (natAdd n g₀), .input (linWireToInput w₁))`, then replacing `u₂` with `op'(w₂, w₁)`
and deleting dead `(r₀, g₀)` shrinks `C.size` by `1`, preserves `∀ i, inDeg C' i ≤ inDeg C i`,
and drops `quadPot` by `≥ 5`! -/
theorem n3_triangle_lin_nl {n S : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
    (g₀ : Fin C.linSize) (r₀ : Fin C.linSize) (w₁ w₂ : LinWire n C.linSize)
    (heq1 : linEqCount C g₀ = 1)
    (hr0_wires : (C.lin.eqs r₀).wires = {.inr g₀, w₁, w₂})
    (hw1_ne : w₁ ≠ .inr g₀) (hw2_ne : w₂ ≠ .inr g₀) (hw12_ne : w₁ ≠ w₂)
    (hout0 : outUses C.out (.input (Fin.natAdd n g₀)) = 0)
    (hnl1 : nlPortDeg C.nl (.input (Fin.natAdd n g₀)) = 1)
    (u₂ : Fin C.nlSize)
    (hu2_ports : ((C.nl.lines u₂).left = .input (Fin.natAdd n g₀) ∧
                  (C.nl.lines u₂).right = .input (linWireToInput w₁)) ∨
                 ((C.nl.lines u₂).left = .input (linWireToInput w₁) ∧
                  (C.nl.lines u₂).right = .input (Fin.natAdd n g₀))) :
    ∃ C' : LinPrefixB2Circuit n,
      C'.size + 1 = C.size ∧
      (∀ i : Fin n, inDeg C' i ≤ inDeg C i) ∧
      quadPot C' Q + 5 ≤ quadPot C Q ∧
      ∀ x : Fin n → Bool, C'.eval x = C.eval x := by
  rcases C with ⟨linSz, nlSz, lin, nl, out⟩
  cases linSz with
  | zero => exact Fin.elim0 g₀
  | succ L =>
      dsimp only at g₀ r₀ w₁ w₂ heq1 hr0_wires hw1_ne hw2_ne hw12_ne hout0 hnl1 u₂ hu2_ports
      let c₀ := (lin.eqs r₀).const
      have hg0_val : ∀ x : Fin n → Bool,
          lin.eval x g₀ = xor c₀ (xor (Sum.elim x (lin.eval x) w₁) (Sum.elim x (lin.eval x) w₂)) := by
        intro x
        have hholds := lin.eval_holds x r₀
        unfold LinEq.holds LinEq.evalZ2 at hholds
        rw [hr0_wires] at hholds
        have hn1 : (.inr g₀ : LinWire n (L + 1)) ∉ ({w₁, w₂} : Finset _) := by
          simp [hw1_ne.symm, hw2_ne.symm]
        have hn2 : w₁ ∉ ({w₂} : Finset _) := by simp [hw12_ne]
        rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton, Sum.elim_inr] at hholds
        have h1 : boolToZ2 (lin.eval x g₀) =
            boolToZ2 c₀ + (boolToZ2 (Sum.elim x (lin.eval x) w₁) +
                           boolToZ2 (Sum.elim x (lin.eval x) w₂)) := by
          have h2 := (z2_add_eq_iff (boolToZ2 (lin.eval x g₀))
            (boolToZ2 c₀ + (boolToZ2 (Sum.elim x (lin.eval x) w₁) +
                            boolToZ2 (Sum.elim x (lin.eval x) w₂))) 0).mp
            (by rw [← hholds]; ring)
          simpa using h2.symm
        exact boolToZ2_injective (by rw [h1, boolToZ2_xor, boolToZ2_xor])
      let op' : B2Op := fun v2 v1 =>
        if (nl.lines u₂).left = .input (Fin.natAdd n g₀) then
          (nl.lines u₂).op (xor c₀ (xor v1 v2)) v1
        else
          (nl.lines u₂).op v1 (xor c₀ (xor v1 v2))
      let Dom : (Fin (n + (L + 1)) → Bool) → Prop := fun y => ∃ x : Fin n → Bool, y = linInputVec lin x
      obtain ⟨P₁, hP₁_eval, hP₁_u2, hP₁_other, _, _⟩ :=
        b2_exists_replaceGate_on Dom nl u₂ op' (.input (linWireToInput w₂)) (.input (linWireToInput w₁))
          trivial trivial (by
            rintro y ⟨x, rfl⟩
            rw [B2Program.eval_eq_lines]
            unfold op'
            simp only [B2Program.trace_input, linInputVec_linWireToInput, ← hg0_val x]
            rcases hu2_ports with ⟨hl, hr⟩ | ⟨hl, hr⟩
            · simp [hl, hr]
            · by_cases heq : (nl.lines u₂).left = .input (Fin.natAdd n g₀)
              · exfalso
                have h1 : linWireToInput w₁ = Fin.natAdd n g₀ := B2Wire.input.inj (hl.symm.trans heq)
                cases w₁ with
                | inl i =>
                    have := congrArg Fin.val h1; simp [linWireToInput] at this; have := i.isLt; omega
                | inr u =>
                    have := congrArg Fin.val h1; simp [linWireToInput] at this
                    exact hw1_ne (congrArg Sum.inr (Fin.ext this))
              · simp [hl, hr]
                intro h1; exfalso
                cases w₁ with
                | inl i =>
                    have := congrArg Fin.val h1; simp [linWireToInput] at this; have := i.isLt; omega
                | inr u =>
                    have := congrArg Fin.val h1; simp [linWireToInput] at this
                    exact hw1_ne (congrArg Sum.inr (Fin.ext this)))
      -- Now `g₀` has `0` ports in `P₁`!
      obtain ⟨u_r, _, hu_uniq⟩ := exists_unique_reader_of_nlPortDeg_eq_one nl (.input (Fin.natAdd n g₀)) hnl1
      have hur_eq : u_r = u₂ := by
        by_contra hne'
        have hnot := hu_uniq u₂ (Ne.symm hne')
        rcases hu2_ports with ⟨hl, _⟩ | ⟨_, hr⟩
        · exact hnot.1 hl
        · exact hnot.2 hr
      subst u_r
      have hne_in : ∀ w : LinWire n (L + 1), w ≠ .inr g₀ → linWireToInput w ≠ Fin.natAdd n g₀ := by
        intro w hw h1
        cases w with
        | inl i => have := congrArg Fin.val h1; simp [linWireToInput] at this; have := i.isLt; omega
        | inr u =>
            have := congrArg Fin.val h1; simp [linWireToInput] at this
            exact hw (congrArg Sum.inr (Fin.ext this))
      have hP₁_not_g0 : ∀ v : Fin nlSz,
          (P₁.lines v).left ≠ .input (Fin.natAdd n g₀) ∧
          (P₁.lines v).right ≠ .input (Fin.natAdd n g₀) := by
        intro v
        by_cases hv : v = u₂
        · subst hv; rw [hP₁_u2]; dsimp only
          exact ⟨fun h => hne_in w₂ hw2_ne (B2Wire.input.inj h),
                 fun h => hne_in w₁ hw1_ne (B2Wire.input.inj h)⟩
        · rw [hP₁_other v hv]; exact hu_uniq v hv
      -- Build `lin' : LinLayer n L` dropping `(r₀, g₀)`!
      have hr0_mem : .inr g₀ ∈ (lin.eqs r₀).wires := by rw [hr0_wires]; simp
      have hcard1 : (Finset.univ.filter fun r : Fin (L + 1) => .inr g₀ ∈ (lin.eqs r).wires).card = 1 := heq1
      have hfilt_eq : (Finset.univ.filter fun r : Fin (L + 1) => .inr g₀ ∈ (lin.eqs r).wires) = {r₀} := by
        obtain ⟨r', hr'⟩ := Finset.card_eq_one.mp hcard1
        have hmem : r₀ ∈ Finset.univ.filter fun r : Fin (L + 1) => .inr g₀ ∈ (lin.eqs r).wires :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0_mem⟩
        rw [hr', Finset.mem_singleton] at hmem
        subst hmem; exact hr'
      have hnot_other : ∀ r : Fin L, .inr g₀ ∉ (lin.eqs (r₀.succAbove r)).wires := by
        intro r hm
        have hmem : r₀.succAbove r ∈ Finset.univ.filter fun r : Fin (L + 1) => .inr g₀ ∈ (lin.eqs r).wires :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
        rw [hfilt_eq, Finset.mem_singleton] at hmem
        exact Fin.succAbove_ne r₀ r hmem
      let eqs' : Fin L → LinEq n L := fun r => (lin.eqs (r₀.succAbove r)).dropVar g₀
      let lin' : LinLayer n L :=
        { eqs := eqs'
          hwidth := fun r => (LinEq.dropVar_card_le g₀ _).trans (lin.hwidth _)
          huniq := fun x => by
            refine ⟨fun v => lin.eval x (g₀.succAbove v), ?_, ?_⟩
            · intro r
              unfold LinEq.holds eqs'
              rw [LinEq.evalZ2_dropVar g₀ _ (hnot_other r) x _ (lin.eval x g₀)]
              have hins : Fin.insertNth g₀ (lin.eval x g₀) (fun v => lin.eval x (g₀.succAbove v)) =
                  lin.eval x := by
                funext u
                by_cases hu : u = g₀
                · subst hu; simp
                · conv_lhs => rw [← succAbove_finDrop g₀ u hu]
                  rw [Fin.insertNth_apply_succAbove, succAbove_finDrop]
              rw [hins]; exact lin.eval_holds x (r₀.succAbove r)
            · intro g' hg'
              let b₀ : Bool := z2ToBool ((lin.eqs r₀).evalZ2 x (Fin.insertNth g₀ false g'))
              have hr0_holds : (lin.eqs r₀).holds x (Fin.insertNth g₀ b₀ g') := by
                unfold LinEq.holds LinEq.evalZ2
                rw [← Finset.add_sum_erase _ _ hr0_mem, Sum.elim_inr, Fin.insertNth_apply_same]
                have hfalse : (lin.eqs r₀).evalZ2 x (Fin.insertNth g₀ false g') =
                    boolToZ2 (lin.eqs r₀).const +
                      ∑ w ∈ (lin.eqs r₀).wires.erase (.inr g₀),
                        boolToZ2 (Sum.elim x (Fin.insertNth g₀ b₀ g') w) := by
                  unfold LinEq.evalZ2
                  rw [← Finset.add_sum_erase _ _ hr0_mem, Sum.elim_inr, Fin.insertNth_apply_same]
                  have h0 : boolToZ2 false = 0 := rfl
                  rw [h0, zero_add]; congr 1
                  refine Finset.sum_congr rfl fun w hw => ?_
                  have hne := Finset.ne_of_mem_erase hw
                  cases w with
                  | inl i => rfl
                  | inr u =>
                      have hne' : u ≠ g₀ := fun h => hne (congrArg Sum.inr h)
                      simp only [Sum.elim_inr]
                      conv_lhs => rw [← succAbove_finDrop g₀ u hne']
                      conv_rhs => rw [← succAbove_finDrop g₀ u hne']
                      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
                have hb0 : boolToZ2 b₀ = (lin.eqs r₀).evalZ2 x (Fin.insertNth g₀ false g') :=
                  boolToZ2_z2ToBool _
                rw [hb0, hfalse]
                have hself := z2_add_self (boolToZ2 (lin.eqs r₀).const +
                  ∑ w ∈ (lin.eqs r₀).wires.erase (.inr g₀),
                    boolToZ2 (Sum.elim x (Fin.insertNth g₀ b₀ g') w))
                calc boolToZ2 (lin.eqs r₀).const +
                      ((boolToZ2 (lin.eqs r₀).const +
                        ∑ w ∈ (lin.eqs r₀).wires.erase (.inr g₀),
                          boolToZ2 (Sum.elim x (Fin.insertNth g₀ b₀ g') w)) +
                       ∑ w ∈ (lin.eqs r₀).wires.erase (.inr g₀),
                         boolToZ2 (Sum.elim x (Fin.insertNth g₀ b₀ g') w))
                    = (boolToZ2 (lin.eqs r₀).const +
                        ∑ w ∈ (lin.eqs r₀).wires.erase (.inr g₀),
                          boolToZ2 (Sum.elim x (Fin.insertNth g₀ b₀ g') w)) +
                      (boolToZ2 (lin.eqs r₀).const +
                        ∑ w ∈ (lin.eqs r₀).wires.erase (.inr g₀),
                          boolToZ2 (Sum.elim x (Fin.insertNth g₀ b₀ g') w)) := by ring
                  _ = 0 := hself
              have hall : ∀ r : Fin (L + 1), (lin.eqs r).holds x (Fin.insertNth g₀ b₀ g') := by
                intro r
                by_cases hrr : r = r₀
                · subst hrr; exact hr0_holds
                · have h1 := hg' (finDrop r₀ r hrr)
                  unfold LinEq.holds eqs' at h1
                  rw [LinEq.evalZ2_dropVar g₀ _ (hnot_other _) x g' b₀,
                      succAbove_finDrop r₀ r hrr] at h1
                  exact h1
              have hsol := lin.eval_unique hall
              funext v
              have hv := congrFun hsol (g₀.succAbove v)
              simpa [Fin.insertNth_apply_succAbove] using hv }
      have hlin'_eval : ∀ x : Fin n → Bool, ∀ u : Fin (L + 1), ∀ hne : u ≠ g₀,
          lin'.eval x (finDrop g₀ u hne) = lin.eval x u := by
        intro x u hne
        have hsol : lin'.eval x = fun v => lin.eval x (g₀.succAbove v) := by
          symm; apply lin'.eval_unique
          intro r
          unfold LinEq.holds lin' eqs'
          rw [LinEq.evalZ2_dropVar g₀ _ (hnot_other r) x _ (lin.eval x g₀)]
          have hins : Fin.insertNth g₀ (lin.eval x g₀) (fun v => lin.eval x (g₀.succAbove v)) =
              lin.eval x := by
            funext u'
            by_cases hu' : u' = g₀
            · subst hu'; simp
            · conv_lhs => rw [← succAbove_finDrop g₀ u' hu']
              rw [Fin.insertNth_apply_succAbove, succAbove_finDrop]
          rw [hins]; exact lin.eval_holds x (r₀.succAbove r)
        rw [hsol]; dsimp only; rw [succAbove_finDrop]
      -- Build `dropIn : Fin (n + (L + 1)) → Fin (n + L)` using `w₁ ≠ .inr g₀` for dummy!
      let dummy : Fin (n + L) :=
        match w₁, hw1_ne with
        | .inl i, _ => Fin.castAdd L i
        | .inr u, hu => Fin.natAdd n (finDrop g₀ u (fun h => hu (congrArg Sum.inr h)))
      let dropIn : Fin (n + (L + 1)) → Fin (n + L) :=
        Fin.addCases (fun i => Fin.castAdd L i)
          (fun u => if hu : u = g₀ then dummy else Fin.natAdd n (finDrop g₀ u hu))
      have hdropIn_ne : ∀ a : Fin (n + (L + 1)), a ≠ Fin.natAdd n g₀ →
          ∀ i : Fin n, dropIn a = Fin.castAdd L i ↔ a = Fin.castAdd (L + 1) i := by
        intro a
        refine Fin.addCases (fun k _ i => ?_) (fun u hne i => ?_) a
        · simp only [dropIn, Fin.addCases_left]
          constructor
          · intro h; have := congrArg Fin.val h; simp at this
            exact congrArg (Fin.castAdd (L + 1)) (Fin.ext this)
          · intro h; have := congrArg Fin.val h; simp at this
            exact congrArg (Fin.castAdd L) (Fin.ext this)
        · have hug : u ≠ g₀ := fun h => hne (by rw [h])
          simp only [dropIn, Fin.addCases_right, hug, ↓reduceDIte]
          constructor
          · intro h; have := congrArg Fin.val h; simp at this; have := i.isLt; omega
          · intro h; have := congrArg Fin.val h; simp at this; have := i.isLt; omega
      let P₂ : B2Program (n + L) nlSz := b2ProgramMapInput dropIn P₁
      let out' : B2SymWire (n + L) nlSz := b2SymWireMapInput dropIn out
      let C' : LinPrefixB2Circuit n := ⟨L, nlSz, lin', P₂, out'⟩
      have hin_le : ∀ i : Fin n, inDeg C' i ≤ inDeg (LinPrefixB2Circuit.mk (L + 1) nlSz lin nl out) i := by
        intro i
        -- `linDeg`: row `r₀` was dropped, and `.inl i ∈ (lin.eqs r₀).wires` whenever `w₂ = .inl i`!
        have hlin_drop : linDeg C' i + (if w₂ = .inl i then 1 else 0) ≤
            linDeg (LinPrefixB2Circuit.mk (L + 1) nlSz lin nl out) i := by
          unfold linDeg
          dsimp only [C', lin', eqs']
          have hsub : (Finset.univ.filter fun r : Fin L =>
              .inl i ∈ ((lin.eqs (r₀.succAbove r)).dropVar g₀).wires).image r₀.succAbove ⊆
              (Finset.univ.filter fun r : Fin (L + 1) => .inl i ∈ (lin.eqs r).wires).erase r₀ := by
            intro r hr
            rcases Finset.mem_image.mp hr with ⟨r', hr', rfl⟩
            refine Finset.mem_erase.mpr ⟨Fin.succAbove_ne r₀ r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            exact (LinEq.mem_dropVar_inl_iff g₀ _ i).mp (Finset.mem_filter.mp hr').2
          have hle1 : (Finset.univ.filter fun r : Fin L =>
              .inl i ∈ ((lin.eqs (r₀.succAbove r)).dropVar g₀).wires).card ≤
              ((Finset.univ.filter fun r : Fin (L + 1) => .inl i ∈ (lin.eqs r).wires).erase r₀).card := by
            rw [← Finset.card_image_of_injective _ Fin.succAbove_right_injective]
            exact Finset.card_le_card hsub
          by_cases hw2i : w₂ = .inl i
          · simp only [hw2i, ↓reduceIte]
            have hr0_in : r₀ ∈ Finset.univ.filter fun r : Fin (L + 1) => .inl i ∈ (lin.eqs r).wires := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [hr0_wires, hw2i]; simp
            have hce := Finset.card_erase_add_one hr0_in
            omega
          · simp only [hw2i, ↓reduceIte, add_zero]
            exact hle1.trans Finset.card_erase_le
        -- `nlPortDeg`: `P₂` has the exact same ports of `castAdd L i` as `P₁` has of `castAdd (L + 1) i`,
        -- which differs from `nl` ONLY at `u₂` (replacing `g₀` with `w₂`, adding `+1` iff `w₂ = .inl i`)!
        have hP₂_eq_P₁ : nlPortDeg P₂ (.input (Fin.castAdd L i)) =
            nlPortDeg P₁ (.input (Fin.castAdd (L + 1) i)) := by
          unfold nlPortDeg
          refine Finset.sum_congr rfl fun v _ => ?_
          dsimp only [P₂]; rw [b2ProgramMapInput_lines]; dsimp only
          have harg : ∀ w : B2Wire (n + (L + 1)) nlSz, w ≠ .input (Fin.natAdd n g₀) →
              (b2WireMapInput dropIn w = .input (Fin.castAdd L i) ↔ w = .input (Fin.castAdd (L + 1) i)) := by
            intro w hw
            cases w with
            | gate u => simp [b2WireMapInput]
            | input a =>
                have ha : a ≠ Fin.natAdd n g₀ := fun h => hw (congrArg B2Wire.input h)
                simp only [b2WireMapInput, B2Wire.input.injEq]
                exact hdropIn_ne a ha i
          have ⟨hnl_l, hnl_r⟩ := hP₁_not_g0 v
          simp [harg _ hnl_l, harg _ hnl_r]
        have hP₁_le_nl : nlPortDeg P₁ (.input (Fin.castAdd (L + 1) i)) ≤
            nlPortDeg nl (.input (Fin.castAdd (L + 1) i)) + (if w₂ = .inl i then 1 else 0) := by
          unfold nlPortDeg
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₂),
              ← Finset.add_sum_erase Finset.univ
                (fun v => (if (nl.lines v).left = .input (Fin.castAdd (L + 1) i) then 1 else 0) +
                          (if (nl.lines v).right = .input (Fin.castAdd (L + 1) i) then 1 else 0))
                (Finset.mem_univ u₂)]
          have hrest :
              (∑ v ∈ Finset.univ.erase u₂,
                ((if (P₁.lines v).left = .input (Fin.castAdd (L + 1) i) then 1 else 0) +
                 (if (P₁.lines v).right = .input (Fin.castAdd (L + 1) i) then 1 else 0))) =
              ∑ v ∈ Finset.univ.erase u₂,
                ((if (nl.lines v).left = .input (Fin.castAdd (L + 1) i) then 1 else 0) +
                 (if (nl.lines v).right = .input (Fin.castAdd (L + 1) i) then 1 else 0)) := by
            refine Finset.sum_congr rfl fun v hv => ?_
            rw [hP₁_other v (Finset.ne_of_mem_erase hv)]
          rw [hP₁_u2, hrest]; dsimp only
          have hw2_iff : (B2Wire.input (linWireToInput w₂) : B2Wire (n + (L + 1)) nlSz) =
              .input (Fin.castAdd (L + 1) i) ↔ w₂ = .inl i := by
            cases w₂ with
            | inl j =>
                simp only [linWireToInput, B2Wire.input.injEq, Sum.inl.injEq]
                exact ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => by rw [h]⟩
            | inr u =>
                simp only [linWireToInput, B2Wire.input.injEq]
                constructor
                · intro h; exfalso; have := congrArg Fin.val h; simp at this; have := i.isLt; omega
                · intro h; cases h
          simp only [hw2_iff]
          rcases hu2_ports with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr] <;> omega
        have hout_eq : outUses out' (.input (Fin.castAdd L i)) =
            outUses out (.input (Fin.castAdd (L + 1) i)) := by
          dsimp only [out']
          cases hout_c : out with
          | const b => rfl
          | wire neg w =>
              cases w with
              | gate v => simp [b2SymWireMapInput, b2WireMapInput, outUses]
              | input a =>
                  have ha : a ≠ Fin.natAdd n g₀ := by
                    intro h; rw [hout_c, h] at hout0; simp [outUses] at hout0
                  simp only [b2SymWireMapInput, b2WireMapInput, outUses, B2Wire.input.injEq, hdropIn_ne a ha i]
        unfold inDeg
        dsimp only [C'] at hlin_drop ⊢
        rw [hP₂_eq_P₁, hout_eq]
        omega
      have hpot : quadPot C' Q + 5 ≤ quadPot (LinPrefixB2Circuit.mk (L + 1) nlSz lin nl out) Q := by
        have hpt := quadPot_change_of_pointwise (LinPrefixB2Circuit.mk (L + 1) nlSz lin nl out) Q C' Q
          (fun _ => 0) (fun _ => 0) (fun i => by
            simp only [add_zero]
            exact varWeight_le_of_inDeg_le _ Q C' Q i (hin_le i) id)
        simp only [Finset.sum_const_zero, add_zero] at hpt
        have hsz : C'.size + 1 = (LinPrefixB2Circuit.mk (L + 1) nlSz lin nl out).size := by
          unfold LinPrefixB2Circuit.size; dsimp only [C']; omega
        omega
      have heval : ∀ x : Fin n → Bool, C'.eval x =
          (LinPrefixB2Circuit.mk (L + 1) nlSz lin nl out).eval x := by
        intro x
        let x_alt : Fin (n + (L + 1)) → Bool := fun a => linInputVec lin' x (dropIn a)
        have hagree : ∀ a : Fin (n + (L + 1)), a ≠ Fin.natAdd n g₀ →
            x_alt a = linInputVec lin x a := by
          intro a
          refine Fin.addCases (fun i _ => by simp [x_alt, dropIn]) (fun u hne => ?_) a
          have hug : u ≠ g₀ := fun h => hne (by rw [h])
          simp [x_alt, dropIn, hug, hlin'_eval x u hug]
        have htr_P₁ : ∀ w : B2Wire (n + (L + 1)) nlSz, w ≠ .input (Fin.natAdd n g₀) →
            P₁.trace x_alt w = P₁.trace (linInputVec lin x) w := by
          have hgo : ∀ (k : ℕ) (hk : k < nlSz),
              P₁.eval x_alt ⟨k, hk⟩ = P₁.eval (linInputVec lin x) ⟨k, hk⟩ := by
            intro k
            induction k using Nat.strong_induction_on with
            | ind k ih =>
                intro hk
                rw [B2Program.eval_eq_lines, B2Program.eval_eq_lines]
                have harg : ∀ w : B2Wire (n + (L + 1)) nlSz, b2WireLt w ⟨k, hk⟩ →
                    w ≠ .input (Fin.natAdd n g₀) → P₁.trace x_alt w = P₁.trace (linInputVec lin x) w := by
                  intro w hwlt hwne
                  cases w with
                  | input a => exact hagree a (fun h => hwne (congrArg B2Wire.input h))
                  | gate v => simpa [B2Program.trace_gate] using ih v.val hwlt v.isLt
                have ⟨hl, hr⟩ := hP₁_not_g0 ⟨k, hk⟩
                rw [harg _ (P₁.lines_left_lt ⟨k, hk⟩) hl, harg _ (P₁.lines_right_lt ⟨k, hk⟩) hr]
          intro w hw
          cases w with
          | input a => exact hagree a (fun h => hw (congrArg B2Wire.input h))
          | gate v => exact hgo v.val v.isLt
        unfold LinPrefixB2Circuit.eval
        dsimp only [C', out']
        cases hout_c : out with
        | const b => rfl
        | wire neg w =>
            have hwne : w ≠ .input (Fin.natAdd n g₀) := by
              intro h; rw [hout_c, h] at hout0; simp [outUses] at hout0
            simp only [b2SymWireMapInput, B2SymWire.eval]
            dsimp only [P₂]
            rw [b2ProgramMapInput_trace dropIn P₁ (linInputVec lin' x) w]
            change (neg ^^ P₁.trace x_alt w) = (neg ^^ nl.trace (linInputVec lin x) w)
            rw [htr_P₁ w hwne]
            cases w with
            | input a => rfl
            | gate v => simp only [B2Program.trace_gate, congrFun (hP₁_eval (linInputVec lin x) ⟨x, rfl⟩) v]
      exact ⟨C', by unfold LinPrefixB2Circuit.size; dsimp only [C']; omega, hin_le, hpot, heval⟩

/-! #### Rule `N4` (Rule 0 — Linear-Prefix `I_1^{free}` Erasure) -/

/-- **Rule `N4` (`n4_rule0_lin_i1free_erasure`):**
If `z ∈ freeDeg1Inputs C Q` has `linDeg C z = 1` (hence `nlPortDeg = 0` and `outUses = 0`), then
by `LinLayer.n4_unique_dep` there is an internal linear wire `u₀` in `z`'s unique equation `r₀`
with `C.lin.deltaVec z u₀ = 1`. Applying the invertible affine involution `affSingleInv z c₀ L_mask`
makes `u₀ = x z` identically, deleting row `r₀` and wire `u₀` (`ΔS = 0`, `C'.size + 1 ≤ C.size`,
`quadPot C' Q' + 4 ≤ quadPot C Q`, preserving `Q.elimSet`, `Q.rhsSet`, and `IsQuadraticDisperser`)! -/
theorem n4_rule0_lin_i1free_erasure {n S : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (z : Fin n)
    (hz_free : z ∈ freeDeg1Inputs C Q) (hz_lin : linDeg C z = 1)
    (hdead_elim : ∀ i ∈ Q.elimSet, inDeg C i = 0) :
    ∃ (C' : LinPrefixB2Circuit n) (Q' : TriangularQuadSystem n S)
      (c₀ : Bool) (L_mask : Finset (Fin n)),
      z ∉ L_mask ∧
      Q'.elimSet = Q.elimSet ∧
      Q'.rhsSet = Q.rhsSet ∧
      (∀ x : Fin n → Bool, x ∈ Q'.variety ↔ affSingleInv z c₀ L_mask x ∈ Q.variety) ∧
      (∀ i : Fin n, inDeg C i = 0 → inDeg C' i = 0) ∧
      C'.size + 1 ≤ C.size ∧
      quadPot C' Q' + 4 ≤ quadPot C Q ∧
      ∀ x : Fin n → Bool, C'.eval x = C.eval (affSingleInv z c₀ L_mask x) := by
  classical
  have hz_deg1 : inDeg C z = 1 := (Finset.mem_filter.mp hz_free).2.1
  have hz_nrq : z ∉ Q.rhsSet := (Finset.mem_filter.mp hz_free).2.2
  have hz_nelim : z ∉ Q.elimSet := fun hm => by have := hdead_elim z hm; omega
  have hz_nl0 : nlPortDeg C.nl (.input (Fin.castAdd C.linSize z)) = 0 := by
    unfold inDeg at hz_deg1; omega
  have hz_out0 : outUses C.out (.input (Fin.castAdd C.linSize z)) = 0 := by
    unfold inDeg at hz_deg1; omega
  rcases C with ⟨linSz, nlSz, lin, nl, out⟩
  cases linSz with
  | zero =>
      dsimp only [linDeg] at hz_lin
      simp at hz_lin
  | succ L =>
      dsimp only at hz_free hz_lin hdead_elim hz_deg1 hz_nl0 hz_out0
      let C0 : LinPrefixB2Circuit n := ⟨L + 1, nlSz, lin, nl, out⟩
      have hcard1 : (Finset.univ.filter fun r : Fin (L + 1) => .inl z ∈ (lin.eqs r).wires).card = 1 := hz_lin
      obtain ⟨r₀, hr0_filt⟩ := Finset.card_eq_one.mp hcard1
      have hr0_mem : .inl z ∈ (lin.eqs r₀).wires := by
        have hm : r₀ ∈ Finset.univ.filter fun r : Fin (L + 1) => .inl z ∈ (lin.eqs r).wires := by
          rw [hr0_filt]; exact Finset.mem_singleton_self r₀
        exact (Finset.mem_filter.mp hm).2
      have hnot_z_other : ∀ r : Fin L, .inl z ∉ (lin.eqs (r₀.succAbove r)).wires := by
        intro r hm
        have hmem : r₀.succAbove r ∈ Finset.univ.filter fun r : Fin (L + 1) => .inl z ∈ (lin.eqs r).wires :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
        rw [hr0_filt, Finset.mem_singleton] at hmem
        exact Fin.succAbove_ne r₀ r hmem
      -- By `LinLayer.n4_unique_dep`, some `u₀` in row `r₀` has `lin.deltaVec z u₀ = 1`!
      have hdep := lin.n4_unique_dep z r₀ hr0_mem
      have hex_u0 : ∃ u₀ : Fin (L + 1), .inr u₀ ∈ (lin.eqs r₀).wires ∧ lin.deltaVec z u₀ = 1 := by
        by_contra hnone
        push Not at hnone
        have hsum0 : (∑ u ∈ Finset.univ.filter (fun u : Fin (L + 1) => .inr u ∈ (lin.eqs r₀).wires),
            lin.deltaVec z u) = 0 := by
          refine Finset.sum_eq_zero fun u hu => ?_
          have hne1 := hnone u (Finset.mem_filter.mp hu).2
          rcases z2_eq_zero_or_one (lin.deltaVec z u) with h0 | h1
          · exact h0
          · exact absurd h1 hne1
        rw [hsum0] at hdep
        exact absurd hdep (by decide)
      obtain ⟨u₀, hu0_mem, hu0_delta⟩ := hex_u0
      let c₀ : Bool := z2ToBool (lin.constVec u₀)
      let L_mask : Finset (Fin n) := (lin.supp u₀).erase z
      have hz_not_L : z ∉ L_mask := Finset.notMem_erase z _
      have hz_in_supp : z ∈ lin.supp u₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0_delta⟩
      have hL_free : L_mask ⊆ Q.elimSetᶜ := by
        intro i hi
        have hi_supp := Finset.mem_of_mem_erase hi
        rw [Finset.mem_compl]
        intro hi_elim
        have hlin0 := ((inDeg_eq_zero_iff C0 i).mp (hdead_elim i hi_elim)).1
        exact lin.notMem_supp_of_notMem_eqs i ((linDeg_eq_zero_iff C0 i).mp hlin0) u₀ hi_supp
      -- Crucial identity: `lin.eval (affSingleInv z c₀ L_mask x) u₀ = x z`!
      have hu0_affine_eq : ∀ x : Fin n → Bool,
          boolToZ2 (lin.eval x u₀) =
            boolToZ2 c₀ + boolToZ2 (x z) + ∑ k ∈ L_mask, boolToZ2 (x k) := by
        intro x
        rw [lin.eval_affine x u₀, boolToZ2_z2ToBool]
        rw [← Finset.add_sum_erase _ _ hz_in_supp]
        ring
      have hu0_inv : ∀ x : Fin n → Bool, lin.eval (affSingleInv z c₀ L_mask x) u₀ = x z := by
        intro x
        apply boolToZ2_injective
        rw [hu0_affine_eq]
        have hsum_eq : (∑ k ∈ L_mask, boolToZ2 (affSingleInv z c₀ L_mask x k)) =
            ∑ k ∈ L_mask, boolToZ2 (x k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkz : k ≠ z := Finset.ne_of_mem_erase hk
          simp [affSingleInv, hkz]
        rw [hsum_eq]
        simp only [affSingleInv, Function.update_self, boolToZ2_z2ToBool]
        have h1 := z2_add_self (boolToZ2 c₀)
        have h2 := z2_add_self (∑ k ∈ L_mask, boolToZ2 (x k))
        calc boolToZ2 c₀ + (boolToZ2 (x z) + boolToZ2 c₀ + ∑ k ∈ L_mask, boolToZ2 (x k)) +
              ∑ k ∈ L_mask, boolToZ2 (x k)
            = boolToZ2 (x z) + (boolToZ2 c₀ + boolToZ2 c₀) +
              ((∑ k ∈ L_mask, boolToZ2 (x k)) + (∑ k ∈ L_mask, boolToZ2 (x k))) := by ring
          _ = boolToZ2 (x z) := by rw [h1, h2, add_zero, add_zero]
      -- Build `lin' : LinLayer n L`: drop `r₀` and substitute `.inr u₀ ↦ .inl z` in every other row!
      let eqs' : Fin L → LinEq n L := fun r =>
        ((lin.eqs (r₀.succAbove r)).substWire (.inr u₀) (.inl z) false).dropVar u₀
      have hnot_u0 : ∀ r : Fin L,
          .inr u₀ ∉ ((lin.eqs (r₀.succAbove r)).substWire (.inr u₀) (.inl z) false).wires := fun r =>
        LinEq.notMem_substWire_self _ (.inr u₀) (.inl z) false (by simp)
      have hrow_iff : ∀ (x : Fin n → Bool) (g' : Fin L → Bool) (r : Fin L),
          (eqs' r).holds x g' ↔
            (lin.eqs (r₀.succAbove r)).holds (Function.update x z (affSingleInv z c₀ L_mask x z))
              (Fin.insertNth u₀ (x z) g') := by
        intro x g' r
        have hx_agree : ∀ b_z : Bool,
            (lin.eqs (r₀.succAbove r)).evalZ2 (Function.update x z b_z) (Fin.insertNth u₀ (x z) g') =
            (lin.eqs (r₀.succAbove r)).evalZ2 x (Fin.insertNth u₀ (x z) g') := by
          intro b_z
          unfold LinEq.evalZ2; congr 1
          refine Finset.sum_congr rfl fun w hw => ?_
          cases w with
          | inr u => rfl
          | inl i =>
              have hiz : i ≠ z := fun h => hnot_z_other r (h ▸ hw)
              simp [hiz]
        unfold LinEq.holds eqs'
        rw [LinEq.evalZ2_dropVar u₀ _ (hnot_u0 r) x g' (x z),
            LinEq.evalZ2_substWire _ (.inr u₀) (.inl z) false x _
              (by simp [Fin.insertNth_apply_same]),
            ← hx_agree (affSingleInv z c₀ L_mask x z)]
      let lin' : LinLayer n L :=
        { eqs := eqs'
          hwidth := fun r =>
            (LinEq.dropVar_card_le u₀ _).trans
              ((LinEq.substWire_card_le _ _ _ _).trans (lin.hwidth _))
          huniq := fun x => by
            let x' := affSingleInv z c₀ L_mask x
            have hx'_upd : Function.update x z (x' z) = x' := by
              funext i
              by_cases hi : i = z
              · subst hi; simp
              · simp [x', affSingleInv, hi]
            refine ⟨fun v => lin.eval x' (u₀.succAbove v), ?_, ?_⟩
            · intro r
              rw [hrow_iff x _ r, hx'_upd]
              have hins : Fin.insertNth u₀ (x z) (fun v => lin.eval x' (u₀.succAbove v)) = lin.eval x' := by
                funext u
                by_cases hu : u = u₀
                · subst hu; rw [Fin.insertNth_apply_same, hu0_inv x]
                · conv_lhs => rw [← succAbove_finDrop u₀ u hu]
                  rw [Fin.insertNth_apply_succAbove, succAbove_finDrop]
              rw [hins]; exact lin.eval_holds x' (r₀.succAbove r)
            · intro g' hg'
              let g_full : Fin (L + 1) → Bool := Fin.insertNth (α := fun _ => Bool) u₀ (x z) g'
              -- Choose unique `b_z : Bool` so row `r₀` holds at `(Function.update x z b_z, g_full)`!
              let b_z : Bool := z2ToBool ((lin.eqs r₀).evalZ2 (Function.update x z false) g_full)
              let x_tmp := Function.update x z b_z
              have hr0_holds : (lin.eqs r₀).holds x_tmp g_full := by
                unfold LinEq.holds LinEq.evalZ2
                rw [← Finset.add_sum_erase _ _ hr0_mem, Sum.elim_inl]
                have htmp_z : x_tmp z = b_z := by simp [x_tmp]
                rw [htmp_z]
                have hfalse : (lin.eqs r₀).evalZ2 (Function.update x z false) g_full =
                    boolToZ2 (lin.eqs r₀).const +
                      ∑ w ∈ (lin.eqs r₀).wires.erase (.inl z),
                        boolToZ2 (Sum.elim x_tmp g_full w) := by
                  unfold LinEq.evalZ2
                  rw [← Finset.add_sum_erase _ _ hr0_mem, Sum.elim_inl, Function.update_self]
                  have h0 : boolToZ2 false = 0 := rfl
                  rw [h0, zero_add]; congr 1
                  refine Finset.sum_congr rfl fun w hw => ?_
                  have hne := Finset.ne_of_mem_erase hw
                  cases w with
                  | inr u => rfl
                  | inl i =>
                      have hiz : i ≠ z := fun h => hne (congrArg Sum.inl h)
                      simp [x_tmp, hiz]
                have hbz : boolToZ2 b_z = (lin.eqs r₀).evalZ2 (Function.update x z false) g_full :=
                  boolToZ2_z2ToBool _
                rw [hbz, hfalse]
                have hself := z2_add_self (boolToZ2 (lin.eqs r₀).const +
                  ∑ w ∈ (lin.eqs r₀).wires.erase (.inl z), boolToZ2 (Sum.elim x_tmp g_full w))
                calc boolToZ2 (lin.eqs r₀).const +
                      ((boolToZ2 (lin.eqs r₀).const +
                        ∑ w ∈ (lin.eqs r₀).wires.erase (.inl z), boolToZ2 (Sum.elim x_tmp g_full w)) +
                       ∑ w ∈ (lin.eqs r₀).wires.erase (.inl z), boolToZ2 (Sum.elim x_tmp g_full w))
                    = (boolToZ2 (lin.eqs r₀).const +
                        ∑ w ∈ (lin.eqs r₀).wires.erase (.inl z), boolToZ2 (Sum.elim x_tmp g_full w)) +
                      (boolToZ2 (lin.eqs r₀).const +
                        ∑ w ∈ (lin.eqs r₀).wires.erase (.inl z), boolToZ2 (Sum.elim x_tmp g_full w)) := by ring
                  _ = 0 := hself
              have hall_tmp : ∀ r : Fin (L + 1), (lin.eqs r).holds x_tmp g_full := by
                intro r
                by_cases hrr : r = r₀
                · subst hrr; exact hr0_holds
                · have hr' := (hrow_iff x g' (finDrop r₀ r hrr)).mp (hg' (finDrop r₀ r hrr))
                  rw [succAbove_finDrop] at hr'
                  have hnot_zr : .inl z ∉ (lin.eqs r).wires := by
                    have h1 := hnot_z_other (finDrop r₀ r hrr); rwa [succAbove_finDrop] at h1
                  unfold LinEq.holds LinEq.evalZ2 at hr' ⊢
                  rw [← hr']; congr 1
                  refine Finset.sum_congr rfl fun w hw => ?_
                  cases w with
                  | inr u => rfl
                  | inl i =>
                      have hiz : i ≠ z := fun h => hnot_zr (h ▸ hw)
                      simp [x_tmp, hiz]
              have hsol_tmp := lin.eval_unique hall_tmp
              -- Now deduce `b_z = x' z`, hence `x_tmp = x'`!
              have hu0_eq_xz : lin.eval x_tmp u₀ = x z := by
                have := congrFun hsol_tmp u₀
                simpa [g_full, Fin.insertNth_apply_same] using this.symm
              have hbz_eq : b_z = x' z := by
                have h1 := hu0_affine_eq x_tmp
                rw [hu0_eq_xz] at h1
                have hsum_tmp : (∑ k ∈ L_mask, boolToZ2 (x_tmp k)) = ∑ k ∈ L_mask, boolToZ2 (x k) := by
                  refine Finset.sum_congr rfl fun k hk => ?_
                  have hkz : k ≠ z := Finset.ne_of_mem_erase hk
                  simp [x_tmp, hkz]
                rw [hsum_tmp] at h1
                have htmp_z : x_tmp z = b_z := by simp [x_tmp]
                rw [htmp_z] at h1
                apply boolToZ2_injective
                simp only [x', affSingleInv, Function.update_self, boolToZ2_z2ToBool]
                have hself1 := z2_add_self (boolToZ2 c₀)
                have hself2 := z2_add_self (∑ k ∈ L_mask, boolToZ2 (x k))
                have h3 : boolToZ2 b_z = boolToZ2 (x z) + boolToZ2 c₀ + ∑ k ∈ L_mask, boolToZ2 (x k) := by
                  calc boolToZ2 b_z
                      = boolToZ2 b_z + (boolToZ2 c₀ + boolToZ2 c₀) +
                          ((∑ k ∈ L_mask, boolToZ2 (x k)) + (∑ k ∈ L_mask, boolToZ2 (x k))) := by
                          rw [hself1, hself2, add_zero, add_zero]
                    _ = (boolToZ2 c₀ + boolToZ2 b_z + ∑ k ∈ L_mask, boolToZ2 (x k)) +
                          boolToZ2 c₀ + ∑ k ∈ L_mask, boolToZ2 (x k) := by ring
                    _ = boolToZ2 (x z) + boolToZ2 c₀ + ∑ k ∈ L_mask, boolToZ2 (x k) := by rw [← h1]
                exact h3
              have hx_tmp_eq : x_tmp = x' := by
                rw [← hx'_upd]; simp [x_tmp, hbz_eq]
              rw [hx_tmp_eq] at hsol_tmp
              funext v
              have hv := congrFun hsol_tmp (u₀.succAbove v)
              simpa [g_full, Fin.insertNth_apply_succAbove] using hv }
      have hlin'_eval : ∀ x : Fin n → Bool, ∀ u : Fin (L + 1), ∀ hne : u ≠ u₀,
          lin'.eval x (finDrop u₀ u hne) = lin.eval (affSingleInv z c₀ L_mask x) u := by
        intro x u hne
        let x' := affSingleInv z c₀ L_mask x
        have hx'_upd : Function.update x z (x' z) = x' := by
          funext i; by_cases hi : i = z
          · subst hi; simp
          · simp [x', affSingleInv, hi]
        have hsol : lin'.eval x = fun v => lin.eval x' (u₀.succAbove v) := by
          symm; apply lin'.eval_unique
          intro r
          change (eqs' r).holds x _
          rw [hrow_iff x _ r, hx'_upd]
          have hins : Fin.insertNth u₀ (x z) (fun v => lin.eval x' (u₀.succAbove v)) = lin.eval x' := by
            funext u'
            by_cases hu' : u' = u₀
            · subst hu'; rw [Fin.insertNth_apply_same, hu0_inv x]
            · conv_lhs => rw [← succAbove_finDrop u₀ u' hu']
              rw [Fin.insertNth_apply_succAbove, succAbove_finDrop]
          rw [hins]; exact lin.eval_holds x' (r₀.succAbove r)
        rw [hsol]; dsimp only; rw [succAbove_finDrop]
      let inMap : Fin (n + (L + 1)) → B2SymWire (n + L) 0 :=
        dropLinInMap u₀ (.wire false (.input (Fin.castAdd L z)))
      let C' := C0.simplifyWith lin' inMap (fun _ => none)
      let Q' := Q.substSingleInv z hz_nelim hz_nrq c₀ L_mask hL_free
      have hlinDeg_le : ∀ i : Fin n, i ≠ z → linDeg C' i ≤ linDeg C0 i := fun i hiz =>
        linDeg_drop_le_of_eqs C0 C' i r₀.succAbove Fin.succAbove_right_injective fun r hm => by
          have hm1 := (LinEq.mem_dropVar_inl_iff u₀ _ i).mp hm
          unfold LinEq.substWire at hm1
          split_ifs at hm1 with hu
          · rcases Finset.mem_symmDiff.mp hm1 with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact Finset.mem_of_mem_erase h1
            · exfalso; have := Finset.mem_singleton.mp h2; injection this with hiz'; exact hiz hiz'
          · exact hm1
      have huniq_in : ∀ i : Fin n, i ≠ z → ∀ a : Fin (n + (L + 1)),
          symHits (Fin.castAdd L i) (inMap a) = 1 → a = Fin.castAdd (L + 1) i := by
        intro i hiz
        refine dropLinInMap_unique_preimage u₀ _ i ?_
        simp only [symHits]
        have hne_fin : Fin.castAdd L z ≠ Fin.castAdd L i := fun h =>
          hiz (Fin.ext (by simpa using congrArg Fin.val h)).symm
        simp [hne_fin]
      have hdead_pres : ∀ i : Fin n, inDeg C0 i = 0 → inDeg C' i = 0 := by
        intro i h0
        have hiz : i ≠ z := fun h => by
          rw [h] at h0; dsimp only [C0] at h0; omega
        exact inDeg_simplifyWith_eq_zero C0 lin' inMap (fun _ => none) i h0
          (by have hle := hlinDeg_le i hiz
              change linDeg (C0.simplifyWith lin' inMap (fun _ => none)) i ≤ linDeg C0 i at hle
              have := ((inDeg_eq_zero_iff C0 i).mp h0).1; omega)
          (huniq_in i hiz)
      have hpot_raw := quadPot_drop_of_simplifyWith C0 Q lin' inMap (fun _ => none) Q' 1 (le_refl _)
        ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _) (Finset.disjoint_empty_left _)
        ∅ ∅ {z} ∅ (Finset.disjoint_empty_left _)
        (by simp) (by simp)
        (fun _ hr hr0 => absurd hr hr0) (by simp)
        hdead_pres
        (fun y _ hyne => hlinDeg_le y (by simpa using hyne))
        (fun y _ hyne => huniq_in y (by simpa using hyne))
        (by simp)
      simp only [Finset.card_empty, Finset.sum_empty, mul_zero, add_zero] at hpot_raw
      have hcard_le1 : ({z} ∩ freeDeg1Inputs C0 Q).card ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
      have hpot : quadPot C' Q' + 4 ≤ quadPot C0 Q := by
        change quadPot C' Q' + 5 ≤ quadPot C0 Q + ({z} ∩ freeDeg1Inputs C0 Q).card at hpot_raw
        omega
      have hsize : C'.size + 1 ≤ C0.size := by
        unfold LinPrefixB2Circuit.size
        have hcons := b2SimplifyProgramOv_size_add_eliminated inMap (fun _ => none) nl
        change L + C'.nlSize + 1 ≤ (L + 1) + nlSz
        change C'.nlSize + _ = nlSz at hcons
        omega
      have heval : ∀ x : Fin n → Bool, C'.eval x = C0.eval (affSingleInv z c₀ L_mask x) := by
        intro x
        let x' := affSingleInv z c₀ L_mask x
        let x_alt : Fin (n + (L + 1)) → Bool := fun a => (inMap a).eval .empty (linInputVec lin' x)
        have hagree : ∀ a : Fin (n + (L + 1)), a ≠ Fin.castAdd (L + 1) z →
            x_alt a = linInputVec lin x' a := by
          intro a
          refine Fin.addCases (fun i hne => ?_) (fun u _ => ?_) a
          · have hiz : i ≠ z := fun h => hne (by rw [h])
            simp [x_alt, inMap, dropLinInMap, B2SymWire.eval, x', affSingleInv, hiz]
          · by_cases hu : u = u₀
            · subst hu
              simp [x_alt, inMap, dropLinInMap, B2SymWire.eval, x', hu0_inv x]
            · simp [x_alt, inMap, dropLinInMap, hu, B2SymWire.eval, x', hlin'_eval x u hu]
        have htr_eq : ∀ w : B2Wire (n + (L + 1)) nlSz, w ≠ .input (Fin.castAdd (L + 1) z) →
            nl.trace x_alt w = nl.trace (linInputVec lin x') w := by
          have hnot_z := (nlPortDeg_eq_zero_iff nl (.input (Fin.castAdd (L + 1) z))).mp hz_nl0
          have hgo : ∀ (k : ℕ) (hk : k < nlSz),
              nl.eval x_alt ⟨k, hk⟩ = nl.eval (linInputVec lin x') ⟨k, hk⟩ := by
            intro k
            induction k using Nat.strong_induction_on with
            | ind k ih =>
                intro hk
                rw [B2Program.eval_eq_lines, B2Program.eval_eq_lines]
                have harg : ∀ w : B2Wire (n + (L + 1)) nlSz, b2WireLt w ⟨k, hk⟩ →
                    w ≠ .input (Fin.castAdd (L + 1) z) →
                    nl.trace x_alt w = nl.trace (linInputVec lin x') w := by
                  intro w hwlt hwne
                  cases w with
                  | input a => exact hagree a (fun h => hwne (congrArg B2Wire.input h))
                  | gate v => simpa [B2Program.trace_gate] using ih v.val hwlt v.isLt
                have ⟨hl, hr⟩ := hnot_z ⟨k, hk⟩
                rw [harg _ (nl.lines_left_lt ⟨k, hk⟩) hl, harg _ (nl.lines_right_lt ⟨k, hk⟩) hr]
          intro w hw
          cases w with
          | input a => exact hagree a (fun h => hw (congrArg B2Wire.input h))
          | gate v => exact hgo v.val v.isLt
        unfold LinPrefixB2Circuit.eval C' LinPrefixB2Circuit.simplifyWith
        dsimp only [C0]
        have hsound := b2SimplifyProgramOv_sound inMap (fun _ => none) nl (linInputVec lin' x)
          (fun _ _ h => by cases h)
        rw [b2SymWireSubst_eval nl _ x_alt (linInputVec lin' x) _ hsound out]
        cases hout_c : out with
        | const b => rfl
        | wire neg w =>
            have hwne : w ≠ .input (Fin.castAdd (L + 1) z) := by
              intro h; rw [hout_c, h] at hz_out0; simp [outUses] at hz_out0
            simp only [B2SymWire.eval, htr_eq w hwne]; rfl
      exact ⟨C', Q', c₀, L_mask, hz_not_L, rfl, rfl,
        Q.mem_variety_substSingleInv z hz_nelim hz_nrq c₀ L_mask hL_free hz_not_L,
        hdead_pres, hsize, hpot, heval⟩

/-! #### Paul's Rule `N6`: Fan-Out-`k` `XOR` Diamond Erasure (`ΔΨ ≥ 13`, `ΔS = 0`) -/

/-- **Paul's Fan-Out-`k` `XOR` Diamond Erasure (`n6_fanout_xor_diamond_erasure` — Rule `N6`):**
Suppose `z ∈ freeDeg1Inputs C Q` feeds an `XOR`/`XNOR` gate `B : Fin C.nlSize` pairing `z` with
another wire `w` (not `z` and not an `I_1^{free}` primary input — e.g. `w = .gate M`!),
`outUses C.out (.gate B) = 0`, and EVERY nonlinear gate `v` reading `.gate B` is an `XOR`/`XNOR`
gate pairing `.gate B` with some `u_v ∈ freeDeg1Inputs C Q` (`u_v ≠ z`).
Applying Paul's invertible `𝔽₂`-linear bijection `affXorSetInv U z` (`u_v' := u_v ⊕ z`) rewires
every consumer of `B` directly to `w`, deletes gate `B`, kills primary input `z`, preserves
`Q.elimSet`, `Q.rhsSet`, and `IsQuadraticDisperser`, and strictly decreases `quadPot` by
**at least `13`** (`quadPot C' Q' + 13 ≤ quadPot C Q`, `C'.size + 1 = C.size`)! -/
theorem n6_fanout_xor_diamond_erasure {n S : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S)
    (hdead_elim : ∀ i ∈ Q.elimSet, inDeg C i = 0)
    (z : Fin n) (hz_free : z ∈ freeDeg1Inputs C Q)
    (B : Fin C.nlSize) (w : B2Wire (n + C.linSize) C.nlSize)
    (hB_xor : isLinearB2Op (C.nl.lines B).op = true)
    (hB_ports : ((C.nl.lines B).left = w ∧ (C.nl.lines B).right = .input (Fin.castAdd C.linSize z)) ∨
                ((C.nl.lines B).left = .input (Fin.castAdd C.linSize z) ∧ (C.nl.lines B).right = w))
    (hw_ne_z : w ≠ .input (Fin.castAdd C.linSize z))
    (hw_not_free1 : ∀ i : Fin n, w = .input (Fin.castAdd C.linSize i) → i ∉ freeDeg1Inputs C Q)
    (hB_not_out : outUses C.out (.gate B) = 0)
    (hconsumers : ∀ v : Fin C.nlSize,
      ((C.nl.lines v).left = .gate B ∨ (C.nl.lines v).right = .gate B) →
      isLinearB2Op (C.nl.lines v).op = true ∧
      ∃ u ∈ freeDeg1Inputs C Q, u ≠ z ∧
        (((C.nl.lines v).left = .gate B ∧ (C.nl.lines v).right = .input (Fin.castAdd C.linSize u)) ∨
         ((C.nl.lines v).left = .input (Fin.castAdd C.linSize u) ∧ (C.nl.lines v).right = .gate B))) :
    ∃ (C' : LinPrefixB2Circuit n) (Q' : TriangularQuadSystem n S) (U : Finset (Fin n)),
      z ∉ U ∧
      Q'.elimSet = Q.elimSet ∧
      Q'.rhsSet = Q.rhsSet ∧
      (∀ x : Fin n → Bool, x ∈ Q'.variety ↔ affXorSetInv U z x ∈ Q.variety) ∧
      (∀ i : Fin n, inDeg C i = 0 → inDeg C' i = 0) ∧
      inDeg C' z = 0 ∧
      C'.size + 1 = C.size ∧
      quadPot C' Q' + 13 ≤ quadPot C Q ∧
      ∀ x : Fin n → Bool, C'.eval x = C.eval (affXorSetInv U z x) := by
  classical
  rcases C with ⟨L, nlSz, lin, nl, out⟩
  cases nlSz with
  | zero => exact Fin.elim0 B
  | succ g =>
      dsimp only at hdead_elim hz_free B w hB_xor hB_ports hw_ne_z hw_not_free1 hB_not_out hconsumers
      let C0 : LinPrefixB2Circuit n := ⟨L, g + 1, lin, nl, out⟩
      have hz_deg1 : inDeg C0 z = 1 := (Finset.mem_filter.mp hz_free).2.1
      have hz_nrq : z ∉ Q.rhsSet := (Finset.mem_filter.mp hz_free).2.2
      have hz_nelim : z ∉ Q.elimSet := fun hm => by
        have := hdead_elim z hm; dsimp only [C0] at hz_deg1; omega
      have hz_nl_ge1 : 1 ≤ nlPortDeg nl (.input (Fin.castAdd L z)) := by
        unfold nlPortDeg
        have hterm : 1 ≤ (if (nl.lines B).left = .input (Fin.castAdd L z) then 1 else 0) +
                         (if (nl.lines B).right = .input (Fin.castAdd L z) then 1 else 0) := by
          rcases hB_ports with ⟨_, hr⟩ | ⟨hl, _⟩
          · simp [hr]
          · simp [hl]
        calc 1 ≤ _ := hterm
          _ ≤ _ := Finset.single_le_sum (f := fun v => (if (nl.lines v).left = .input (Fin.castAdd L z) then 1 else 0) +
                (if (nl.lines v).right = .input (Fin.castAdd L z) then 1 else 0)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ B)
      have hz_lin0 : linDeg C0 z = 0 := by unfold inDeg at hz_deg1; dsimp only [C0] at hz_deg1 ⊢; omega
      have hz_nl1 : nlPortDeg nl (.input (Fin.castAdd L z)) = 1 := by
        unfold inDeg at hz_deg1; dsimp only [C0] at hz_deg1; omega
      have hz_out0 : outUses out (.input (Fin.castAdd L z)) = 0 := by
        unfold inDeg at hz_deg1; dsimp only [C0] at hz_deg1; omega
      -- `B` is the UNIQUE gate in `nl` reading `z`!
      obtain ⟨u_z, _, hu_z_uniq⟩ := exists_unique_reader_of_nlPortDeg_eq_one nl (.input (Fin.castAdd L z)) hz_nl1
      have huz_eq : u_z = B := by
        by_contra hne
        have hnot := hu_z_uniq B (Ne.symm hne)
        rcases hB_ports with ⟨_, hr⟩ | ⟨hl, _⟩
        · exact hnot.2 hr
        · exact hnot.1 hl
      subst u_z
      -- Define `U` = set of all `I_1^{free}` partners `u ≠ z` of `.gate B`!
      let U : Finset (Fin n) := Finset.univ.filter fun u =>
        u ∈ freeDeg1Inputs C0 Q ∧ u ≠ z ∧
        ∃ v : Fin (g + 1),
          ((nl.lines v).left = .gate B ∧ (nl.lines v).right = .input (Fin.castAdd L u)) ∨
          ((nl.lines v).left = .input (Fin.castAdd L u) ∧ (nl.lines v).right = .gate B)
      have hz_not_U : z ∉ U := by simp [U]
      have hU_free : Disjoint U Q.elimSet := by
        rw [Finset.disjoint_left]
        intro u hu hu_elim
        have hu_f := (Finset.mem_filter.mp hu).2.1
        have h1 : inDeg C0 u = 1 := (Finset.mem_filter.mp hu_f).2.1
        have h0 := hdead_elim u hu_elim
        dsimp only [C0] at h1; omega
      have hU_rq : Disjoint U Q.rhsSet := by
        rw [Finset.disjoint_left]
        intro u hu
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).2.1).2.2
      -- Every `u ∈ U` has `linDeg = 0`, `outUses = 0`, `nlPortDeg = 1`, and its UNIQUE reader reads `.gate B`!
      have hU_props : ∀ u ∈ U,
          linDeg C0 u = 0 ∧ outUses out (.input (Fin.castAdd L u)) = 0 ∧
          ∀ v : Fin (g + 1),
            ((nl.lines v).left = .input (Fin.castAdd L u) ∨ (nl.lines v).right = .input (Fin.castAdd L u)) →
            ((nl.lines v).left = .gate B ∨ (nl.lines v).right = .gate B) := by
        intro u hu
        obtain ⟨hu_f, _, v₀, hv₀⟩ := (Finset.mem_filter.mp hu).2
        have hu_deg1 : inDeg C0 u = 1 := (Finset.mem_filter.mp hu_f).2.1
        have hu_nl_ge1 : 1 ≤ nlPortDeg nl (.input (Fin.castAdd L u)) := by
          unfold nlPortDeg
          have hterm : 1 ≤ (if (nl.lines v₀).left = .input (Fin.castAdd L u) then 1 else 0) +
                           (if (nl.lines v₀).right = .input (Fin.castAdd L u) then 1 else 0) := by
            rcases hv₀ with ⟨_, hr⟩ | ⟨hl, _⟩
            · simp [hr]
            · simp [hl]
          calc 1 ≤ _ := hterm
            _ ≤ _ := Finset.single_le_sum (f := fun v => (if (nl.lines v).left = .input (Fin.castAdd L u) then 1 else 0) +
                  (if (nl.lines v).right = .input (Fin.castAdd L u) then 1 else 0)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v₀)
        have hu_nl1 : nlPortDeg nl (.input (Fin.castAdd L u)) = 1 := by
          unfold inDeg at hu_deg1; dsimp only [C0] at hu_deg1; omega
        refine ⟨by unfold inDeg at hu_deg1; dsimp only [C0] at hu_deg1 ⊢; omega,
                by unfold inDeg at hu_deg1; dsimp only [C0] at hu_deg1; omega, fun v hv => ?_⟩
        obtain ⟨ur, _, hur_uniq⟩ := exists_unique_reader_of_nlPortDeg_eq_one nl (.input (Fin.castAdd L u)) hu_nl1
        have hv0_eq : v₀ = ur := by
          by_contra hne
          have hnot := hur_uniq v₀ hne
          rcases hv₀ with ⟨_, hr⟩ | ⟨hl, _⟩
          · exact hnot.2 hr
          · exact hnot.1 hl
        have hv_eq : v = ur := by
          by_contra hne
          have hnot := hur_uniq v hne
          rcases hv with hl | hr
          · exact hnot.1 hl
          · exact hnot.2 hr
        rw [hv_eq, ← hv0_eq]
        rcases hv₀ with ⟨hl, _⟩ | ⟨_, hr⟩
        · exact Or.inl hl
        · exact Or.inr hr
      -- `C.lin.eval (affXorSetInv U z x) = C.lin.eval x`!
      have hlin_inv : ∀ x : Fin n → Bool, lin.eval (affXorSetInv U z x) = lin.eval x := by
        intro x
        symm
        apply lin.eval_unique
        intro r
        have hholds := lin.eval_holds x r
        unfold LinEq.holds LinEq.evalZ2 at hholds ⊢
        rw [← hholds]; congr 1
        refine Finset.sum_congr rfl fun w' hw' => ?_
        cases w' with
        | inr u => rfl
        | inl i =>
            have hi_not_U : i ∉ U := fun hiU =>
              (linDeg_eq_zero_iff C0 i).mp (hU_props i hiU).1 r hw'
            simp [affXorSetInv, hi_not_U]
      -- Now perform the exact circuit surgery on `nl`: substitute `.gate B ↦ w` (with polarity `c_B`)
      -- and delete dead gate `B`!
      obtain ⟨c_B, hc_B⟩ := linear_eq_xor_const hB_xor
      have hw_lt_B : b2WireLt w B := by
        rcases hB_ports with ⟨hl, _⟩ | ⟨_, hr⟩
        · rw [← hl]; exact nl.lines_left_lt B
        · rw [← hr]; exact nl.lines_right_lt B
      obtain ⟨P₁, hP₁_dead, hP₁_lines⟩ := b2_substGateWire_exact nl B w c_B hw_lt_B
      obtain ⟨P₂, hP₂_tr, hP₂_deg⟩ := b2_deleteDeadGate_exact P₁ B hP₁_dead
      let C' : LinPrefixB2Circuit n := ⟨L, g, lin, P₂, dropOutGate B out⟩
      let Q' : TriangularQuadSystem n S := Q.substXorSetInv U hU_free hU_rq z hz_nelim
      -- Show `w ≠ .input (castAdd L u)` for all `u ∈ U` (since `B` cannot read `.gate B`!).
      have hw_not_U : ∀ u ∈ U, w ≠ .input (Fin.castAdd L u) := by
        intro u hu heq
        have hreadB : (nl.lines B).left = .input (Fin.castAdd L u) ∨
                      (nl.lines B).right = .input (Fin.castAdd L u) := by
          rcases hB_ports with ⟨hl, _⟩ | ⟨_, hr⟩
          · exact Or.inl (hl.trans heq)
          · exact Or.inr (hr.trans heq)
        have hself := (hU_props u hu).2.2 B hreadB
        rcases hself with hl | hr
        · have hlt := nl.lines_left_lt B; rw [hl] at hlt; change B.val < B.val at hlt; omega
        · have hlt := nl.lines_right_lt B; rw [hr] at hlt; change B.val < B.val at hlt; omega
      -- Strong induction on `k < g + 1`: for every `v ≠ B`,
      -- `P₁.eval (linInputVec lin x) v = nl.eval (linInputVec lin (affXorSetInv U z x)) v`!
      have hP₁_eval : ∀ (x : Fin n → Bool) (k : ℕ) (hk : k < g + 1),
          (⟨k, hk⟩ : Fin (g + 1)) ≠ B →
          P₁.eval (linInputVec lin x) ⟨k, hk⟩ =
            nl.eval (linInputVec lin (affXorSetInv U z x)) ⟨k, hk⟩ := by
        intro x k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
            intro hk hneB
            let x' := affXorSetInv U z x
            have htr_same : ∀ w' : B2Wire (n + L) (g + 1), b2WireLt w' ⟨k, hk⟩ →
                w' ≠ .gate B → w' ≠ .input (Fin.castAdd L z) →
                (∀ u ∈ U, w' ≠ .input (Fin.castAdd L u)) →
                P₁.trace (linInputVec lin x) w' = nl.trace (linInputVec lin x') w' := by
              intro w' hlt hneB' hnez hneU
              cases w' with
              | gate v =>
                  have hvne : v ≠ B := fun h => hneB' (congrArg B2Wire.gate h)
                  simpa [B2Program.trace_gate] using ih v.val hlt v.isLt hvne
              | input a =>
                  simp only [B2Program.trace_input]
                  refine Fin.addCases (fun i h1 => ?_) (fun u _ => ?_) a hneU
                  · have hiU : i ∉ U := fun hm => h1 i hm rfl
                    simp [x', affXorSetInv, hiU]
                  · simp [x', hlin_inv x]
            rw [B2Program.eval_eq_lines, B2Program.eval_eq_lines, hP₁_lines ⟨k, hk⟩]
            dsimp only
            by_cases hreadB : (nl.lines ⟨k, hk⟩).left = .gate B ∨ (nl.lines ⟨k, hk⟩).right = .gate B
            · -- Consumer of `B`! By `hconsumers`, it is an `XOR`-type gate pairing `B` and `u ∈ U`!
              obtain ⟨hlin_v, u, hu_f, huz, hu_ports⟩ := hconsumers ⟨k, hk⟩ hreadB
              obtain ⟨c_v, hc_v⟩ := linear_eq_xor_const hlin_v
              have hu_mem_U : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_f, huz, ⟨k, hk⟩, hu_ports⟩
              have hB_lt_k : B.val < k := by
                rcases hreadB with hl | hr
                · have h := nl.lines_left_lt ⟨k, hk⟩; rw [hl] at h; exact h
                · have h := nl.lines_right_lt ⟨k, hk⟩; rw [hr] at h; exact h
              have hw_lt_k : b2WireLt w ⟨k, hk⟩ := by
                cases w with
                | input _ => trivial
                | gate v => exact lt_trans hw_lt_B hB_lt_k
              have hw_ne_B : w ≠ .gate B := by
                intro h; rw [h] at hw_lt_B; change B.val < B.val at hw_lt_B; omega
              have hw_tr := htr_same w hw_lt_k hw_ne_B hw_ne_z hw_not_U
              have hB_val : nl.eval (linInputVec lin x') B =
                  xor c_B (xor (P₁.trace (linInputVec lin x) w) (x z)) := by
                rw [B2Program.eval_eq_lines, hc_B]
                have hxz : x' z = x z := by simp [x', affXorSetInv, hz_not_U]
                rcases hB_ports with ⟨hl, hr⟩ | ⟨hl, hr⟩
                · rw [hl, hr, ← hw_tr]; simp [hxz]
                · rw [hl, hr, ← hw_tr]; simp [hxz]
                  cases c_B <;> cases P₁.trace (linInputVec lin x) w <;> cases x z <;> rfl
              have hxu : x' u = xor (x u) (x z) := by simp [x', affXorSetInv, hu_mem_U]
              rcases hu_ports with ⟨hl, hr⟩ | ⟨hl, hr⟩
              · have hin_ne_B : (B2Wire.input (Fin.castAdd L u) : B2Wire (n + L) (g + 1)) ≠ .gate B := by
                  intro h; cases h
                simp only [hl, hr, ↓reduceIte, hin_ne_B, B2Op.flipInputs, Bool.false_xor, hc_v,
                  B2Program.trace_gate, B2Program.trace_input, linInputVec_castAdd]
                change (c_v ^^ ((c_B ^^ P₁.trace (linInputVec lin x) w) ^^ x u)) =
                  (c_v ^^ (nl.eval (linInputVec lin x') B ^^ x' u))
                rw [hB_val, hxu]
                cases c_v <;> cases c_B <;> cases P₁.trace (linInputVec lin x) w <;>
                  cases x u <;> cases x z <;> rfl
              · have hin_ne_B : (B2Wire.input (Fin.castAdd L u) : B2Wire (n + L) (g + 1)) ≠ .gate B := by
                  intro h; cases h
                simp only [hl, hr, ↓reduceIte, hin_ne_B, B2Op.flipInputs, Bool.false_xor, hc_v,
                  B2Program.trace_gate, B2Program.trace_input, linInputVec_castAdd]
                change (c_v ^^ (x u ^^ (c_B ^^ P₁.trace (linInputVec lin x) w))) =
                  (c_v ^^ (x' u ^^ nl.eval (linInputVec lin x') B))
                rw [hB_val, hxu]
                cases c_v <;> cases c_B <;> cases P₁.trace (linInputVec lin x) w <;>
                  cases x u <;> cases x z <;> rfl
            · -- Non-consumer of `B`! Neither port is `.gate B`, `z`, or any `u ∈ U`!
              push Not at hreadB
              simp only [hreadB.1, hreadB.2, ↓reduceIte, B2Op.flipInputs, Bool.false_xor]
              have hnot_z := hu_z_uniq ⟨k, hk⟩ hneB
              have hnot_Ul : ∀ u ∈ U, (nl.lines ⟨k, hk⟩).left ≠ .input (Fin.castAdd L u) :=
                fun u hu h => by
                  rcases (hU_props u hu).2.2 ⟨k, hk⟩ (Or.inl h) with h1 | h2
                  · exact hreadB.1 h1
                  · exact hreadB.2 h2
              have hnot_Ur : ∀ u ∈ U, (nl.lines ⟨k, hk⟩).right ≠ .input (Fin.castAdd L u) :=
                fun u hu h => by
                  rcases (hU_props u hu).2.2 ⟨k, hk⟩ (Or.inr h) with h1 | h2
                  · exact hreadB.1 h1
                  · exact hreadB.2 h2
              rw [htr_same _ (nl.lines_left_lt ⟨k, hk⟩) hreadB.1 hnot_z.1 hnot_Ul,
                  htr_same _ (nl.lines_right_lt ⟨k, hk⟩) hreadB.2 hnot_z.2 hnot_Ur]
      -- Degree & potential accounting: `inDeg C' z = 0`, `∀ i ≠ z, varWeight C' Q' i ≤ varWeight C0 Q i`!
      have hinDeg_z0 : inDeg C' z = 0 := by
        have h1 := hP₂_deg (Fin.castAdd L z)
        have h2 := b2_substGateWire_nlPortDeg_of_ne_input nl P₁ B w c_B hP₁_lines (Fin.castAdd L z) hw_ne_z
        rw [h2, hz_nl1] at h1
        have hP1B : (P₁.lines B).left = (nl.lines B).left ∧ (P₁.lines B).right = (nl.lines B).right := by
          rw [hP₁_lines B]; dsimp only
          have hnl_ne : (nl.lines B).left ≠ .gate B := fun h => by
            have := nl.lines_left_lt B; rw [h] at this; change B.val < B.val at this; omega
          have hnr_ne : (nl.lines B).right ≠ .gate B := fun h => by
            have := nl.lines_right_lt B; rw [h] at this; change B.val < B.val at this; omega
          simp [hnl_ne, hnr_ne]
        rw [hP1B.1, hP1B.2] at h1
        have hP₂z0 : nlPortDeg P₂ (.input (Fin.castAdd L z)) = 0 := by
          rcases hB_ports with ⟨hl, hr⟩ | ⟨hl, hr⟩
          · rw [hr] at h1; simp at h1; omega
          · rw [hl] at h1; simp at h1; omega
        unfold inDeg linDeg
        dsimp only [C']
        rw [outUses_dropOutGate_input, hP₂z0]
        unfold linDeg at hz_lin0; dsimp only [C0] at hz_lin0; omega
      have hvw_le : ∀ i : Fin n, i ≠ z → varWeight C' Q' i ≤ varWeight C0 Q i := by
        intro i hiz
        by_cases hwi : w = .input (Fin.castAdd L i)
        · have hi_not_f := hw_not_free1 i hwi
          have hi_pos : 1 ≤ inDeg C0 i := by
            have hnl_ge1 : 1 ≤ nlPortDeg nl (.input (Fin.castAdd L i)) := by
              unfold nlPortDeg
              have hterm : 1 ≤ (if (nl.lines B).left = .input (Fin.castAdd L i) then 1 else 0) +
                               (if (nl.lines B).right = .input (Fin.castAdd L i) then 1 else 0) := by
                rcases hB_ports with ⟨hl, _⟩ | ⟨_, hr⟩
                · simp [hl, hwi]
                · simp [hr, hwi]
              calc 1 ≤ _ := hterm
                _ ≤ _ := Finset.single_le_sum (f := fun v => (if (nl.lines v).left = .input (Fin.castAdd L i) then 1 else 0) +
                      (if (nl.lines v).right = .input (Fin.castAdd L i) then 1 else 0)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ B)
            unfold inDeg; dsimp only [C0]; omega
          unfold freeDeg1Inputs at hi_not_f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hi_not_f
          unfold varWeight
          change (if inDeg C' i = 0 then 0 else if i ∈ Q.rhsSet then 10 else if inDeg C' i = 1 then 8 else 9) ≤ _
          by_cases hir : i ∈ Q.rhsSet
          · simp only [hir, ↓reduceIte]; split_ifs <;> omega
          · have hne1 : inDeg C0 i ≠ 1 := fun h1 => hi_not_f h1 hir
            simp only [hir, ↓reduceIte]; split_ifs <;> omega
        · have h1 := hP₂_deg (Fin.castAdd L i)
          have h2 := b2_substGateWire_nlPortDeg_of_ne_input nl P₁ B w c_B hP₁_lines (Fin.castAdd L i) hwi
          rw [h2] at h1
          have hin_le : inDeg C' i ≤ inDeg C0 i := by
            unfold inDeg linDeg; dsimp only [C', C0]; rw [outUses_dropOutGate_input]; omega
          exact varWeight_le_of_inDeg_le C0 Q C' Q' i hin_le id
      have hdead_pres : ∀ i : Fin n, inDeg C0 i = 0 → inDeg C' i = 0 := by
        intro i h0
        have hwi : w ≠ .input (Fin.castAdd L i) := by
          intro h
          have hnl0 := ((inDeg_eq_zero_iff C0 i).mp h0).2.1
          have hnot := (nlPortDeg_eq_zero_iff nl (.input (Fin.castAdd L i))).mp hnl0 B
          rcases hB_ports with ⟨hl, _⟩ | ⟨_, hr⟩
          · exact hnot.1 (hl.trans h)
          · exact hnot.2 (hr.trans h)
        have h1 := hP₂_deg (Fin.castAdd L i)
        have h2 := b2_substGateWire_nlPortDeg_of_ne_input nl P₁ B w c_B hP₁_lines (Fin.castAdd L i) hwi
        rw [h2] at h1
        unfold inDeg linDeg at h0 ⊢; dsimp only [C', C0] at h0 ⊢; rw [outUses_dropOutGate_input]; omega
      -- Exact `+13` drop: `5` (gate `B`) + `8` (dead `z ∈ freeDeg1Inputs`)!
      have hpot : quadPot C' Q' + 13 ≤ quadPot C0 Q := by
        have hvw_z : varWeight C0 Q z = 8 := by
          unfold varWeight; simp [hz_deg1, hz_nrq]
        have hpt := quadPot_change_of_pointwise C0 Q C' Q' (fun i => if i = z then 8 else 0) (fun _ => 0) (fun i => by
          by_cases hiz : i = z
          · subst i
            simp only [↓reduceIte, varWeight_eq_zero_of_inDeg_zero C' Q' z hinDeg_z0, hvw_z, add_zero, zero_add]
            exact le_refl 8
          · simp only [hiz, ↓reduceIte, add_zero]
            exact hvw_le i hiz)
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero] at hpt
        have hsz : C'.size + 1 = C0.size := by unfold LinPrefixB2Circuit.size; dsimp only [C', C0]; omega
        omega
      have heval : ∀ x : Fin n → Bool, C'.eval x = C0.eval (affXorSetInv U z x) := by
        intro x
        unfold LinPrefixB2Circuit.eval
        dsimp only [C', C0]
        cases hout_c : out with
        | const b => rfl
        | wire neg w_out =>
            cases w_out with
            | input a =>
                simp only [dropOutGate, B2SymWire.eval, B2Program.trace_input]
                revert hout_c
                refine Fin.addCases (fun i hout_c => ?_) (fun u _ => ?_) a
                · have hiU : i ∉ U := fun hm => by
                    have ho0 := (hU_props i hm).2.1
                    rw [hout_c] at ho0; simp [outUses] at ho0
                  simp [affXorSetInv, hiU]
                · simp [hlin_inv x]
            | gate v =>
                have hvne : v ≠ B := by
                  intro h; subst h; rw [hout_c] at hB_not_out; simp [outUses] at hB_not_out
                simp only [dropOutGate, hvne, ↓reduceDIte, B2SymWire.eval, B2Program.trace_gate]
                have htr := hP₂_tr (linInputVec lin x) (.gate v) (fun h => hvne (B2Wire.gate.inj h))
                simp only [dropGateWireOfNe, B2Program.trace_gate] at htr
                rw [htr, hP₁_eval x v.val v.isLt (by simpa using hvne)]
      exact ⟨C', Q', U, hz_not_U, rfl, rfl,
        Q.mem_variety_substXorSetInv U hU_free hU_rq z hz_nelim,
        hdead_pres, hinDeg_z0,
        by unfold LinPrefixB2Circuit.size; dsimp only [C', C0]; omega,
        hpot, heval⟩

/-! ### 3.4 Complete `N0–N6` Normalization Predicate & Well-Founded Normalization Theorem -/

/-- Complete `N0–N6` normalization invariant on `(C, Q)`. -/
structure IsNormalizedN1N6 {n S : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S) : Prop where
  /-- `N0`: No linear-prefix `XOR` gate remains in `C.nl` (both inputs primary/linear wires). -/
  hN0 : ∀ u : Fin C.nlSize, isLinearB2Op (C.nl.lines u).op = true →
    ∀ a₁ a₂ : Fin (n + C.linSize),
      (C.nl.lines u).left = .input a₁ → (C.nl.lines u).right = .input a₂ → False
  /-- `N1a`: No dead nonlinear gate. -/
  hN1a : ∀ u : Fin C.nlSize, 0 < wireUseCount C (.gate u)
  /-- `N1b`: No dead internal linear wire (`linWireOutDeg > 0`). -/
  hN1b : ∀ g : Fin C.linSize,
    1 < linEqCount C g ∨ 0 < nlPortDeg C.nl (.input (Fin.natAdd n g)) ∨
    0 < outUses C.out (.input (Fin.natAdd n g))
  /-- `N1c`: Every nonlinear gate has distinct inputs and an essential `B_2` op. -/
  hN1c : ∀ u : Fin C.nlSize,
    (C.nl.lines u).left ≠ (C.nl.lines u).right ∧ isEssentialB2Op (C.nl.lines u).op = true
  /-- `N1d`: Every linear-prefix equation has exact width `3`. -/
  hN1d : ∀ r : Fin C.linSize, (C.lin.eqs r).wires.card = 3
  /-- `N1e`: Every internal linear wire has nonempty primary-input support. -/
  hN1e : ∀ g : Fin C.linSize, (C.lin.supp g).Nonempty
  /-- `N2`: No two nonlinear gates compute the same function up to negation. -/
  hN2 : ∀ u₁ u₂ : Fin C.nlSize, u₁.val < u₂.val → ∀ pol : Bool,
    ¬ ∀ x : Fin n → Bool, C.nl.eval (linInputVec C.lin x) u₂ = xor pol (C.nl.eval (linInputVec C.lin x) u₁)
  /-- `N3a`: No 2-gate nonlinear triangle (`wireUseCount u₁ = 1`, `u₁` and `u₂` share an input). -/
  hN3a : ∀ u₁ u₂ : Fin C.nlSize, ∀ w₀ w₁ : B2Wire (n + C.linSize) C.nlSize,
    wireUseCount C (.gate u₁) = 1 →
    (((C.nl.lines u₁).left = w₀ ∧ (C.nl.lines u₁).right = w₁) ∨
     ((C.nl.lines u₁).left = w₁ ∧ (C.nl.lines u₁).right = w₀)) →
    (((C.nl.lines u₂).left = .gate u₁ ∧ (C.nl.lines u₂).right = w₀) ∨
     ((C.nl.lines u₂).left = w₀ ∧ (C.nl.lines u₂).right = .gate u₁)) → False
  /-- `N3b`: No linear-to-nonlinear triangle (`g₀` in sole width-3 eq `{g₀, w₁, w₂}` feeding sole `u₂(g₀, w₁)`). -/
  hN3b : ∀ g₀ r₀ : Fin C.linSize, ∀ w₁ w₂ : LinWire n C.linSize,
    linEqCount C g₀ = 1 → (C.lin.eqs r₀).wires = {.inr g₀, w₁, w₂} →
    w₁ ≠ .inr g₀ → w₂ ≠ .inr g₀ → w₁ ≠ w₂ →
    outUses C.out (.input (Fin.natAdd n g₀)) = 0 →
    nlPortDeg C.nl (.input (Fin.natAdd n g₀)) = 1 →
    ∀ u₂ : Fin C.nlSize,
    (((C.nl.lines u₂).left = .input (Fin.natAdd n g₀) ∧ (C.nl.lines u₂).right = .input (linWireToInput w₁)) ∨
     ((C.nl.lines u₂).left = .input (linWireToInput w₁) ∧ (C.nl.lines u₂).right = .input (Fin.natAdd n g₀))) → False
  /-- `N3c`: No same-pair diamond (`wireUseCount u₁ = 1`, `u₂(u₁, u₃)`, `u₁` and `u₃` share `{w₀, w₁}`). -/
  hN3c : ∀ u₁ u₂ u₃ : Fin C.nlSize, ∀ w₀ w₁ : B2Wire (n + C.linSize) C.nlSize,
    wireUseCount C (.gate u₁) = 1 → u₁ ≠ u₃ →
    (((C.nl.lines u₁).left = w₀ ∧ (C.nl.lines u₁).right = w₁) ∨
     ((C.nl.lines u₁).left = w₁ ∧ (C.nl.lines u₁).right = w₀)) →
    (((C.nl.lines u₃).left = w₀ ∧ (C.nl.lines u₃).right = w₁) ∨
     ((C.nl.lines u₃).left = w₁ ∧ (C.nl.lines u₃).right = w₀)) →
    (((C.nl.lines u₂).left = .gate u₁ ∧ (C.nl.lines u₂).right = .gate u₃) ∨
     ((C.nl.lines u₂).left = .gate u₃ ∧ (C.nl.lines u₂).right = .gate u₁)) → False
  /-- `N4`: No unmarked degree-1 input appears in `C.lin`. -/
  hN4 : ∀ z ∈ freeDeg1Inputs C Q, linDeg C z = 0
  /-- `N6`: No Paul Fan-Out-`k` `XOR` Diamond exists! -/
  hN6 : ∀ z ∈ freeDeg1Inputs C Q, ∀ B : Fin C.nlSize, ∀ w : B2Wire (n + C.linSize) C.nlSize,
    isLinearB2Op (C.nl.lines B).op = true →
    (((C.nl.lines B).left = w ∧ (C.nl.lines B).right = .input (Fin.castAdd C.linSize z)) ∨
     ((C.nl.lines B).left = .input (Fin.castAdd C.linSize z) ∧ (C.nl.lines B).right = w)) →
    w ≠ .input (Fin.castAdd C.linSize z) →
    (∀ i : Fin n, w = .input (Fin.castAdd C.linSize i) → i ∉ freeDeg1Inputs C Q) →
    outUses C.out (.gate B) = 0 →
    (∀ v : Fin C.nlSize,
      ((C.nl.lines v).left = .gate B ∨ (C.nl.lines v).right = .gate B) →
      isLinearB2Op (C.nl.lines v).op = true ∧
      ∃ u ∈ freeDeg1Inputs C Q, u ≠ z ∧
        (((C.nl.lines v).left = .gate B ∧ (C.nl.lines v).right = .input (Fin.castAdd C.linSize u)) ∨
         ((C.nl.lines v).left = .input (Fin.castAdd C.linSize u) ∧ (C.nl.lines v).right = .gate B))) → False

/-- **Exhaustive `N0–N6` Normalization Theorem (`exists_normalized_N1N6`):**
By well-founded induction on `(quadPot C Q, C.nlSize)`, EVERY `(C, Q, f)` reduces at `ΔS = 0` to
an `N0–N6`-normalized `(C', Q', f')` with `quadPot C' Q' ≤ quadPot C Q`, preserving `IsQuadraticDisperser`,
`Q.elimSet`, `Q.rhsSet`, dead-eliminated-input invariant, and exact evaluation on `Q'.variety`! -/
theorem exists_normalized_N1N6 {n d S : ℕ} (b : Bool) :
    ∀ (P_val : ℕ) (nl_val : ℕ)
      (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
      (f : (Fin n → Bool) → Bool),
      quadPot C Q ≤ P_val →
      (quadPot C Q = P_val → C.nlSize ≤ nl_val) →
      IsQuadraticDisperser f n d →
      (∀ i ∈ Q.elimSet, inDeg C i = 0) →
      (∀ x ∈ Q.variety, C.eval x = xor b (f x)) →
      ∃ (C' : LinPrefixB2Circuit n) (Q' : TriangularQuadSystem n S) (f' : (Fin n → Bool) → Bool),
        IsNormalizedN1N6 C' Q' ∧
        IsQuadraticDisperser f' n d ∧
        quadPot C' Q' ≤ quadPot C Q ∧
        (∀ i ∈ Q'.elimSet, inDeg C' i = 0) ∧
        (∀ x ∈ Q'.variety, C'.eval x = xor b (f' x)) := by
  intro P_val
  induction P_val using Nat.strong_induction_on with
  | ind P_val ihP =>
      intro nl_val
      induction nl_val using Nat.strong_induction_on with
      | ind nl_val ihNL =>
          intro C Q f hPle hNLle hf hdead hcomp
          by_cases hnorm : IsNormalizedN1N6 C Q
          · exact ⟨C, Q, f, hnorm, hf, le_refl _, hdead, hcomp⟩
          · -- Helper: whenever a reduction strictly drops `quadPot`, finish by `ihP`!
            have finish_drop : ∀ (C₁ : LinPrefixB2Circuit n) (Q₁ : TriangularQuadSystem n S)
                (f₁ : (Fin n → Bool) → Bool),
                quadPot C₁ Q₁ < quadPot C Q →
                IsQuadraticDisperser f₁ n d →
                (∀ i ∈ Q₁.elimSet, inDeg C₁ i = 0) →
                (∀ x ∈ Q₁.variety, C₁.eval x = xor b (f₁ x)) →
                ∃ (C' : LinPrefixB2Circuit n) (Q' : TriangularQuadSystem n S) (f' : (Fin n → Bool) → Bool),
                  IsNormalizedN1N6 C' Q' ∧ IsQuadraticDisperser f' n d ∧
                  quadPot C' Q' ≤ quadPot C Q ∧
                  (∀ i ∈ Q'.elimSet, inDeg C' i = 0) ∧
                  (∀ x ∈ Q'.variety, C'.eval x = xor b (f' x)) := by
              intro C₁ Q₁ f₁ hlt hf₁ hd₁ hc₁
              obtain ⟨C', Q', f', hn', hf', hp', hd', hc'⟩ :=
                ihP (quadPot C₁ Q₁) (lt_of_lt_of_le hlt hPle) C₁.nlSize C₁ Q₁ f₁
                  (le_refl _) (fun _ => le_refl _) hf₁ hd₁ hc₁
              exact ⟨C', Q', f', hn', hf', hp'.trans (le_of_lt hlt), hd', hc'⟩
            -- Check each of the 12 normalization conditions in order!
            by_cases h1c : ∀ u : Fin C.nlSize,
                (C.nl.lines u).left ≠ (C.nl.lines u).right ∧ isEssentialB2Op (C.nl.lines u).op = true
            swap
            · push Not at h1c
              obtain ⟨u₀, hu₀⟩ := h1c
              have hbad : (C.nl.lines u₀).left = (C.nl.lines u₀).right ∨
                  isEssentialB2Op (C.nl.lines u₀).op = false := by
                by_cases hl : (C.nl.lines u₀).left = (C.nl.lines u₀).right
                · exact Or.inl hl
                · right
                  cases he : isEssentialB2Op (C.nl.lines u₀).op
                  · rfl
                  · exact absurd he (hu₀ hl)
              obtain ⟨C₁, _, hd₁, hp₁, hev₁⟩ := n1_simplify_nl_self_or_degen C Q u₀ hbad
              exact finish_drop C₁ Q f (by omega) hf (fun i hi => hd₁ i (hdead i hi))
                (fun x hx => by rw [hev₁ x]; exact hcomp x hx)
            by_cases h0 : ∀ u : Fin C.nlSize, isLinearB2Op (C.nl.lines u).op = true →
                ∀ a₁ a₂ : Fin (n + C.linSize),
                  (C.nl.lines u).left = .input a₁ → (C.nl.lines u).right = .input a₂ → False
            swap
            · push Not at h0
              obtain ⟨u₀, hlin, a₁, a₂, hl, hr, _⟩ := h0
              have hne : a₁ ≠ a₂ := fun h => (h1c u₀).1 (by rw [hl, hr, h])
              obtain ⟨C₁, _, hnl_drop, _, hind, hpot_eq, hev₁⟩ :=
                moveLinXor_to_linLayer C Q u₀ a₁ a₂ hne hlin hl hr
              by_cases hltP : quadPot C Q < P_val
              · obtain ⟨C', Q', f', hn', hf', hp', hd', hc'⟩ :=
                  ihP (quadPot C₁ Q) (by omega) C₁.nlSize C₁ Q f
                    (le_refl _) (fun _ => le_refl _) hf
                    (fun i hi => by rw [hind i]; exact hdead i hi)
                    (fun x hx => by rw [hev₁ x]; exact hcomp x hx)
                exact ⟨C', Q', f', hn', hf', by omega, hd', hc'⟩
              · have heqP : quadPot C Q = P_val := by omega
                have hleNL : C.nlSize ≤ nl_val := hNLle heqP
                obtain ⟨C', Q', f', hn', hf', hp', hd', hc'⟩ :=
                  ihNL C₁.nlSize (by omega) C₁ Q f (by omega) (fun _ => le_refl _) hf
                    (fun i hi => by rw [hind i]; exact hdead i hi)
                    (fun x hx => by rw [hev₁ x]; exact hcomp x hx)
                exact ⟨C', Q', f', hn', hf', by omega, hd', hc'⟩
            by_cases h1a : ∀ u : Fin C.nlSize, 0 < wireUseCount C (.gate u)
            swap
            · push Not at h1a
              obtain ⟨u₀, hu₀⟩ := h1a
              obtain ⟨C₁, _, hind, hp₁, hev₁⟩ := n1_delete_dead_nlGate C Q u₀ (by omega)
              exact finish_drop C₁ Q f (by omega) hf
                (fun i hi => by have := hind i; have := hdead i hi; omega)
                (fun x hx => by rw [hev₁ x]; exact hcomp x hx)
            by_cases h1b : ∀ g : Fin C.linSize,
                1 < linEqCount C g ∨ 0 < nlPortDeg C.nl (.input (Fin.natAdd n g)) ∨
                0 < outUses C.out (.input (Fin.natAdd n g))
            swap
            · push Not at h1b
              obtain ⟨g₀, hg1, hgnl, hgout⟩ := h1b
              obtain ⟨r_g, hr_g⟩ := C.lin.exists_eq_of_linWire g₀
              have hge1 : 1 ≤ linEqCount C g₀ :=
                Finset.card_pos.mpr ⟨r_g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_g⟩⟩
              obtain ⟨C₁, _, hd₁, hp₁, hev₁⟩ :=
                n1_delete_dead_linWire C Q g₀ (by omega) (by omega) (by omega)
              exact finish_drop C₁ Q f (by omega) hf (fun i hi => hd₁ i (hdead i hi))
                (fun x hx => by rw [hev₁ x]; exact hcomp x hx)
            by_cases h1d : ∀ r : Fin C.linSize, (C.lin.eqs r).wires.card = 3
            swap
            · push Not at h1d
              obtain ⟨r₀, hr₀⟩ := h1d
              have hw2 : (C.lin.eqs r₀).wires.card ≤ 2 := by have := C.lin.hwidth r₀; omega
              obtain ⟨C₁, _, hd₁, hp₁, hev₁⟩ := n1_simplify_linEq_width_le_2 C Q r₀ hw2
              have hlt : quadPot C₁ Q < quadPot C Q := by split_ifs at hp₁ <;> omega
              exact finish_drop C₁ Q f hlt hf (fun i hi => hd₁ i (hdead i hi))
                (fun x hx => by rw [hev₁ x]; exact hcomp x hx)
            by_cases h1e : ∀ g : Fin C.linSize, (C.lin.supp g).Nonempty
            swap
            · push Not at h1e
              obtain ⟨g₀, hg₀⟩ := h1e
              obtain ⟨C₁, _, hd₁, hp₁, hev₁⟩ := n1_elim_const_linWire C Q g₀ hg₀
              exact finish_drop C₁ Q f (by omega) hf (fun i hi => hd₁ i (hdead i hi))
                (fun x hx => by rw [hev₁ x]; exact hcomp x hx)
            by_cases h2 : ∀ u₁ u₂ : Fin C.nlSize, u₁.val < u₂.val → ∀ pol : Bool,
                ¬ ∀ x : Fin n → Bool, C.nl.eval (linInputVec C.lin x) u₂ = xor pol (C.nl.eval (linInputVec C.lin x) u₁)
            swap
            · push Not at h2
              obtain ⟨u₁, u₂, hlt, pol, heqv⟩ := h2
              obtain ⟨C₁, _, hind, hp₁, hev₁⟩ := n2_cse_merge_nlGates C Q u₁ u₂ hlt pol heqv
              exact finish_drop C₁ Q f (by omega) hf
                (fun i hi => by have := hind i; have := hdead i hi; omega)
                (fun x hx => by rw [hev₁ x]; exact hcomp x hx)
            by_cases h3a : ∀ u₁ u₂ : Fin C.nlSize, ∀ w₀ w₁ : B2Wire (n + C.linSize) C.nlSize,
                wireUseCount C (.gate u₁) = 1 →
                (((C.nl.lines u₁).left = w₀ ∧ (C.nl.lines u₁).right = w₁) ∨
                 ((C.nl.lines u₁).left = w₁ ∧ (C.nl.lines u₁).right = w₀)) →
                (((C.nl.lines u₂).left = .gate u₁ ∧ (C.nl.lines u₂).right = w₀) ∨
                 ((C.nl.lines u₂).left = w₀ ∧ (C.nl.lines u₂).right = .gate u₁)) → False
            swap
            · push Not at h3a
              obtain ⟨u₁, u₂, w₀, w₁, huse1, hp1, hp2, _⟩ := h3a
              obtain ⟨C₁, _, hind, hp₁, hev₁⟩ := n3_triangle_nl_nl C Q u₁ u₂ w₀ w₁ huse1 hp1 hp2
              exact finish_drop C₁ Q f (by omega) hf
                (fun i hi => by have := hind i; have := hdead i hi; omega)
                (fun x hx => by rw [hev₁ x]; exact hcomp x hx)
            by_cases h3b : ∀ g₀ r₀ : Fin C.linSize, ∀ w₁ w₂ : LinWire n C.linSize,
                linEqCount C g₀ = 1 → (C.lin.eqs r₀).wires = {.inr g₀, w₁, w₂} →
                w₁ ≠ .inr g₀ → w₂ ≠ .inr g₀ → w₁ ≠ w₂ →
                outUses C.out (.input (Fin.natAdd n g₀)) = 0 →
                nlPortDeg C.nl (.input (Fin.natAdd n g₀)) = 1 →
                ∀ u₂ : Fin C.nlSize,
                (((C.nl.lines u₂).left = .input (Fin.natAdd n g₀) ∧ (C.nl.lines u₂).right = .input (linWireToInput w₁)) ∨
                 ((C.nl.lines u₂).left = .input (linWireToInput w₁) ∧ (C.nl.lines u₂).right = .input (Fin.natAdd n g₀))) → False
            swap
            · push Not at h3b
              obtain ⟨g₀, r₀, w₁, w₂, he1, hrw, hne1, hne2, hne12, ho0, hnl1, u₂, hu2, _⟩ := h3b
              obtain ⟨C₁, _, hind, hp₁, hev₁⟩ :=
                n3_triangle_lin_nl C Q g₀ r₀ w₁ w₂ he1 hrw hne1 hne2 hne12 ho0 hnl1 u₂ hu2
              exact finish_drop C₁ Q f (by omega) hf
                (fun i hi => by have := hind i; have := hdead i hi; omega)
                (fun x hx => by rw [hev₁ x]; exact hcomp x hx)
            by_cases h3c : ∀ u₁ u₂ u₃ : Fin C.nlSize, ∀ w₀ w₁ : B2Wire (n + C.linSize) C.nlSize,
                wireUseCount C (.gate u₁) = 1 → u₁ ≠ u₃ →
                (((C.nl.lines u₁).left = w₀ ∧ (C.nl.lines u₁).right = w₁) ∨
                 ((C.nl.lines u₁).left = w₁ ∧ (C.nl.lines u₁).right = w₀)) →
                (((C.nl.lines u₃).left = w₀ ∧ (C.nl.lines u₃).right = w₁) ∨
                 ((C.nl.lines u₃).left = w₁ ∧ (C.nl.lines u₃).right = w₀)) →
                (((C.nl.lines u₂).left = .gate u₁ ∧ (C.nl.lines u₂).right = .gate u₃) ∨
                 ((C.nl.lines u₂).left = .gate u₃ ∧ (C.nl.lines u₂).right = .gate u₁)) → False
            swap
            · push Not at h3c
              obtain ⟨u₁, u₂, u₃, w₀, w₁, huse1, hne13, hp1, hp3, hp2, _⟩ := h3c
              obtain ⟨C₁, _, hind, hp₁, hev₁⟩ :=
                n3_diamond_samePair C Q u₁ u₂ u₃ w₀ w₁ huse1 hne13 hp1 hp3 hp2
              exact finish_drop C₁ Q f (by omega) hf
                (fun i hi => by have := hind i; have := hdead i hi; omega)
                (fun x hx => by rw [hev₁ x]; exact hcomp x hx)
            by_cases h4 : ∀ z ∈ freeDeg1Inputs C Q, linDeg C z = 0
            swap
            · push Not at h4
              obtain ⟨z, hz_f, hz_lin_ne⟩ := h4
              have hz_deg1 : inDeg C z = 1 := (Finset.mem_filter.mp hz_f).2.1
              have hz_lin1 : linDeg C z = 1 := by unfold inDeg at hz_deg1; omega
              obtain ⟨C₁, Q₁, c₀, L_mask, hzL, hQe, _, hQv, hd₁, _, hp₁, hev₁⟩ :=
                n4_rule0_lin_i1free_erasure C Q z hz_f hz_lin1 hdead
              exact finish_drop C₁ Q₁ (fun x => f (affSingleInv z c₀ L_mask x)) (by omega)
                (hf.comp_affSingleInv z c₀ L_mask hzL)
                (fun i hi => hd₁ i (hdead i (hQe ▸ hi)))
                (fun x hx => by rw [hev₁ x]; exact hcomp _ ((hQv x).mp hx))
            by_cases h6 : ∀ z ∈ freeDeg1Inputs C Q, ∀ B : Fin C.nlSize, ∀ w : B2Wire (n + C.linSize) C.nlSize,
                isLinearB2Op (C.nl.lines B).op = true →
                (((C.nl.lines B).left = w ∧ (C.nl.lines B).right = .input (Fin.castAdd C.linSize z)) ∨
                 ((C.nl.lines B).left = .input (Fin.castAdd C.linSize z) ∧ (C.nl.lines B).right = w)) →
                w ≠ .input (Fin.castAdd C.linSize z) →
                (∀ i : Fin n, w = .input (Fin.castAdd C.linSize i) → i ∉ freeDeg1Inputs C Q) →
                outUses C.out (.gate B) = 0 →
                (∀ v : Fin C.nlSize,
                  ((C.nl.lines v).left = .gate B ∨ (C.nl.lines v).right = .gate B) →
                  isLinearB2Op (C.nl.lines v).op = true ∧
                  ∃ u ∈ freeDeg1Inputs C Q, u ≠ z ∧
                    (((C.nl.lines v).left = .gate B ∧ (C.nl.lines v).right = .input (Fin.castAdd C.linSize u)) ∨
                     ((C.nl.lines v).left = .input (Fin.castAdd C.linSize u) ∧ (C.nl.lines v).right = .gate B))) → False
            swap
            · push Not at h6
              obtain ⟨z, hz_f, B, w, hBx, hBp, hwnz, hwnf, hBno, hcons, _⟩ := h6
              obtain ⟨C₁, Q₁, U, hzU, hQe, _, hQv, hd₁, _, _, hp₁, hev₁⟩ :=
                n6_fanout_xor_diamond_erasure C Q hdead z hz_f B w hBx hBp hwnz hwnf hBno hcons
              exact finish_drop C₁ Q₁ (fun x => f (affXorSetInv U z x)) (by omega)
                (hf.comp_affXorSetInv U z hzU)
                (fun i hi => hd₁ i (hdead i (hQe ▸ hi)))
                (fun x hx => by rw [hev₁ x]; exact hcomp _ ((hQv x).mp hx))
            exact absurd ⟨h0, h1a, h1b, h1c, h1d, h1e, h2, h3a, h3b, h3c, h4, h6⟩ hnorm

/-! ## Section 4: Linear-Layer Reduction, `ΔΨ ≥ 25` Elimination Step (`P1–P4`), & `16/5 · n - 5d` Flagship Theorem -/

/-! ### 4.1 Pure Linear-Layer Reduction Loop, Substitution Constructors (`const`/`aff`/`quad`), & Dead-Gate Tracker -/

/-- Substitute a zero-gate input map `f : Fin m → B2SymWire m' 0` into a zero-gate `B2SymWire m 0`. -/
def substSym0 {m m' : ℕ} (f : Fin m → B2SymWire m' 0) : B2SymWire m 0 → B2SymWire m' 0
  | .const b => .const b
  | .wire neg (.input a) =>
      match f a with
      | .const b => .const (xor neg b)
      | .wire neg' w' => .wire (xor neg neg') w'
  | .wire _ (.gate u) => Fin.elim0 u

theorem substSym0_eval {m m' : ℕ} (f : Fin m → B2SymWire m' 0) (s : B2SymWire m 0)
    (x' : Fin m' → Bool) :
    (substSym0 f s).eval .empty x' = s.eval .empty (fun a => (f a).eval .empty x') := by
  cases s with
  | const b => rfl
  | wire neg w =>
      cases w with
      | gate u => exact Fin.elim0 u
      | input a =>
          simp only [substSym0, B2SymWire.eval, B2Program.trace_input]
          cases hf : f a with
          | const b => simp
          | wire neg' w' =>
              dsimp only
              cases neg <;> cases neg' <;> cases B2Program.empty.trace x' w' <;> rfl

theorem symHits_substSym0_eq_zero {m m' : ℕ} (f : Fin m → B2SymWire m' 0) (t : Fin m')
    (s : B2SymWire m 0) (h : ∀ a : Fin m, symHits a s = 1 → symHits t (f a) = 0) :
    symHits t (substSym0 f s) = 0 := by
  cases s with
  | const b => rfl
  | wire neg w =>
      cases w with
      | gate u => exact Fin.elim0 u
      | input a =>
          have h0 : symHits t (f a) = 0 := h a (by simp [symHits])
          simp only [substSym0]
          cases hf : f a with
          | const _ => rfl
          | wire neg' w' =>
              rw [hf] at h0
              cases w' with
              | gate u => rfl
              | input i => simpa [symHits] using h0

theorem substSym0_ne_wire_of_all_ne {m m' : ℕ} (f : Fin m → B2SymWire m' 0) (a' : Fin m')
    (s : B2SymWire m 0)
    (h : ∀ a : Fin m, s = .wire false (.input a) ∨ s = .wire true (.input a) →
      ∀ neg : Bool, f a ≠ .wire neg (.input a')) :
    ∀ neg : Bool, substSym0 f s ≠ .wire neg (.input a') := by
  intro neg
  cases s with
  | const _ => simp [substSym0]
  | wire neg₀ w =>
      cases w with
      | gate u => exact Fin.elim0 u
      | input a =>
          have hne := h a (by cases neg₀ <;> simp)
          simp only [substSym0]
          cases hf : f a with
          | const _ => simp
          | wire neg' w' =>
              intro heq
              injection heq with _ hw
              subst hw
              exact hne neg' hf

/-- **Pure Linear-Layer Width-`≤ 2` Reduction Loop with Optional Tracked Wire (`linLayer_reduce_width_le_2`):**
Iteratively eliminates every width-`≤ 2` equation from `lin : LinLayer n L`, returning `(L', lin', wireMap)`
with:
1. `L' + Small.card ≤ L` (deletes AT LEAST every initially width-`≤ 2` equation!);
2. Every surviving equation of `lin'` has exact width `3`;
3. Forbidden primary inputs `Forb` (absent from `lin`) stay absent from `lin'` AND never appear in `wireMap`;
4. If an optional tracked wire `(tw, rt)` appears ONLY in ONE width-3 row `rt`, then EITHER
   `L' + Small.card + 1 ≤ L` (an EXTRA linear equation got deleted!) OR `tw` survives intact in `lin'`
   with exact count `1` and clean `wireMap`! -/
theorem linLayer_reduce_width_le_2 {n : ℕ} :
    ∀ {L : ℕ} (lin : LinLayer n L) (Forb : Finset (Fin n)),
      (∀ i ∈ Forb, ∀ r : Fin L, .inl i ∉ (lin.eqs r).wires) →
      ∀ (track : Option (LinWire n L × Fin L)),
      (∀ tw rt, track = some (tw, rt) →
        (lin.eqs rt).wires.card = 3 ∧ tw ∈ (lin.eqs rt).wires ∧
        ∀ r : Fin L, r ≠ rt → tw ∉ (lin.eqs r).wires) →
      ∃ (L' : ℕ) (lin' : LinLayer n L') (wireMap : Fin L → B2SymWire (n + L') 0),
        L' + (Finset.univ.filter fun r : Fin L => (lin.eqs r).wires.card ≤ 2).card ≤ L ∧
        (∀ r : Fin L', (lin'.eqs r).wires.card = 3) ∧
        (∀ i ∈ Forb, ∀ r : Fin L', .inl i ∉ (lin'.eqs r).wires) ∧
        (∀ i ∈ Forb, ∀ u : Fin L, symHits (Fin.castAdd L' i) (wireMap u) = 0) ∧
        (∀ u : Fin L, ∀ x : Fin n → Bool,
          (wireMap u).eval .empty (linInputVec lin' x) = lin.eval x u) ∧
        (∀ tw rt, track = some (tw, rt) →
          L' + (Finset.univ.filter fun r : Fin L => (lin.eqs r).wires.card ≤ 2).card + 1 ≤ L ∨
          match tw with
          | .inl i =>
              (Finset.univ.filter fun r : Fin L' => .inl i ∈ (lin'.eqs r).wires).card = 1 ∧
              (∀ u : Fin L, symHits (Fin.castAdd L' i) (wireMap u) = 0)
          | .inr g =>
              ∃ g' : Fin L',
                (Finset.univ.filter fun r : Fin L' => .inr g' ∈ (lin'.eqs r).wires).card = 1 ∧
                wireMap g = .wire false (.input (Fin.natAdd n g')) ∧
                ∀ u : Fin L, u ≠ g → ∀ neg : Bool, wireMap u ≠ .wire neg (.input (Fin.natAdd n g')))
  | 0, lin, Forb, _, track, _ => by
      refine ⟨0, lin, fun u => Fin.elim0 u, by simp, fun r => Fin.elim0 r,
        fun _ _ r => Fin.elim0 r, fun _ _ u => Fin.elim0 u, fun u => Fin.elim0 u, ?_⟩
      intro _ rt _; exact Fin.elim0 rt
  | L + 1, lin, Forb, hForb, track, htrack => by
      let Small := Finset.univ.filter fun r : Fin (L + 1) => (lin.eqs r).wires.card ≤ 2
      by_cases hSmall : Small = ∅
      · -- Base case: EVERY row already has width `3`!
        have hw3 : ∀ r : Fin (L + 1), (lin.eqs r).wires.card = 3 := by
          intro r
          have hnot : r ∉ Small := by rw [hSmall]; exact Finset.notMem_empty _
          simp only [Small, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          have hle := lin.hwidth r; omega
        refine ⟨L + 1, lin, fun u => .wire false (.input (Fin.natAdd n u)),
          by change L + 1 + Small.card ≤ L + 1; rw [hSmall]; simp,
          hw3, hForb, ?_, fun u x => by simp [B2SymWire.eval], ?_⟩
        · intro i _ u
          simp only [symHits]
          have hne : Fin.natAdd n u ≠ Fin.castAdd (L + 1) i := by
            intro h; have := congrArg Fin.val h; simp at this; have := i.isLt; omega
          simp [hne]
        · intro tw rt htr
          obtain ⟨_, hmem, huniq⟩ := htrack tw rt htr
          right
          cases tw with
          | inl i =>
              refine ⟨?_, ?_⟩
              · have hfilt : (Finset.univ.filter fun r : Fin (L + 1) => .inl i ∈ (lin.eqs r).wires) = {rt} := by
                  ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                  exact ⟨fun hm => by by_contra hne; exact huniq r hne hm, fun h => h ▸ hmem⟩
                rw [hfilt, Finset.card_singleton]
              · intro u
                simp only [symHits]
                have hne : Fin.natAdd n u ≠ Fin.castAdd (L + 1) i := by
                  intro h; have := congrArg Fin.val h; simp at this; have := i.isLt; omega
                simp [hne]
          | inr g =>
              refine ⟨g, ?_, rfl, ?_⟩
              · have hfilt : (Finset.univ.filter fun r : Fin (L + 1) => .inr g ∈ (lin.eqs r).wires) = {rt} := by
                  ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                  exact ⟨fun hm => by by_contra hne; exact huniq r hne hm, fun h => h ▸ hmem⟩
                rw [hfilt, Finset.card_singleton]
              · intro u hne neg h
                injection h with _ hw; injection hw with hfin
                have := congrArg Fin.val hfin; simp at this
                exact hne (Fin.ext (by omega))
      · -- Inductive step: pick any `r₀ ∈ Small`, eliminate `(r₀, u₀)` via `linLayer_elim_width_le_2`, and recurse!
        obtain ⟨r₀, hr0_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hSmall
        have hr0_w2 : (lin.eqs r₀).wires.card ≤ 2 := (Finset.mem_filter.mp hr0_mem).2
        obtain ⟨u₀, lin₁, repU₀, w_opt, hu0_mem, hw_mem, hw_hits, hw_card, hw_lin, hw_track_iff, hw_not_g, hsol⟩ :=
          linLayer_elim_width_le_2 lin r₀ hr0_w2
        have hForb₁ : ∀ i ∈ Forb, ∀ r : Fin L, .inl i ∉ (lin₁.eqs r).wires := by
          intro i hi r hmem
          have hne_opt : w_opt ≠ some i := fun h => hForb i hi r₀ (hw_mem i h)
          exact hForb i hi (r₀.succAbove r) (hw_lin r i hne_opt hmem)
        have hForb_rep : ∀ i ∈ Forb, symHits (Fin.castAdd L i) repU₀ = 0 := fun i hi =>
          hw_hits i (fun h => hForb i hi r₀ (hw_mem i h))
        let Small₁ := Finset.univ.filter fun r : Fin L => (lin₁.eqs r).wires.card ≤ 2
        have hSmall_le : Small.card ≤ Small₁.card + 1 := by
          have hsub : (Small.erase r₀) ⊆ Small₁.image r₀.succAbove := by
            intro r hr
            have ⟨hne, hrm⟩ := Finset.mem_erase.mp hr
            refine Finset.mem_image.mpr ⟨finDrop r₀ r hne, ?_, succAbove_finDrop r₀ r hne⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hle := hw_card (finDrop r₀ r hne)
            rw [succAbove_finDrop] at hle
            exact hle.trans (Finset.mem_filter.mp hrm).2
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective] at h1
          have h2 := Finset.card_erase_add_one hr0_mem
          omega
        -- Helper to compose `wireMap₁` from IH with `stepInMap`:
        let liftMap : ∀ {L' : ℕ}, (Fin L → B2SymWire (n + L') 0) →
            Fin (L + 1) → B2SymWire (n + L') 0 := fun wireMap₁ u =>
          if hu : u = u₀ then
            substSym0 (Fin.addCases (fun i => .wire false (.input (Fin.castAdd _ i))) wireMap₁) repU₀
          else wireMap₁ (finDrop u₀ u hu)
        have hlift_eval : ∀ {L' : ℕ} (lin' : LinLayer n L') (wireMap₁ : Fin L → B2SymWire (n + L') 0),
            (∀ u : Fin L, ∀ x : Fin n → Bool, (wireMap₁ u).eval .empty (linInputVec lin' x) = lin₁.eval x u) →
            ∀ u : Fin (L + 1), ∀ x : Fin n → Bool,
              (liftMap wireMap₁ u).eval .empty (linInputVec lin' x) = lin.eval x u := by
          intro L' lin' wireMap₁ hwm₁ u x
          unfold liftMap
          by_cases hu : u = u₀
          · subst hu
            simp only [↓reduceDIte, substSym0_eval]
            have hvec : (fun a : Fin (n + L) =>
                (Fin.addCases (motive := fun _ => B2SymWire (n + L') 0)
                  (fun i => B2SymWire.wire false (.input (Fin.castAdd L' i))) wireMap₁ a).eval
                  .empty (linInputVec lin' x)) = linInputVec lin₁ x := by
              funext a
              by_cases ha : a.val < n
              · let i : Fin n := ⟨a.val, ha⟩
                have ha_eq : a = Fin.castAdd L i := Fin.ext rfl
                rw [ha_eq]
                simp [B2SymWire.eval]
              · let v : Fin L := ⟨a.val - n, by have := a.isLt; omega⟩
                have ha_eq : a = Fin.natAdd n v := Fin.ext (by simp [v]; omega)
                rw [ha_eq]
                simp [hwm₁ v x]
            rw [hvec]; exact (hsol x).1
          · simp only [hu, ↓reduceDIte, hwm₁, (hsol x).2 u hu]
        have hlift_forb : ∀ {L' : ℕ} (wireMap₁ : Fin L → B2SymWire (n + L') 0) (i : Fin n),
            symHits (Fin.castAdd L i) repU₀ = 0 →
            (∀ v : Fin L, symHits (Fin.castAdd L' i) (wireMap₁ v) = 0) →
            ∀ u : Fin (L + 1), symHits (Fin.castAdd L' i) (liftMap wireMap₁ u) = 0 := by
          intro L' wireMap₁ i hrep0 hwm₁ u
          unfold liftMap
          by_cases hu : u = u₀
          · simp only [hu, ↓reduceDIte]
            refine symHits_substSym0_eq_zero _ (Fin.castAdd L' i) repU₀ fun a ha => ?_
            refine Fin.addCases (fun k ha' => ?_) (fun v _ => by simp [hwm₁ v]) a ha
            have hki : k ≠ i := fun h => by subst h; omega
            simp only [Fin.addCases_left, symHits]
            have hfc : Fin.castAdd L' k ≠ Fin.castAdd L' i := fun h =>
              hki (Fin.ext (by simpa using congrArg Fin.val h))
            simp [hfc]
          · simp only [hu, ↓reduceDIte]; exact hwm₁ _
        -- Now branch on `track`:
        cases htr_eq : track with
        | none =>
            obtain ⟨L', lin', wireMap₁, hL', hw3', hF', hF_wm₁, hwm₁_ev, _⟩ :=
              linLayer_reduce_width_le_2 lin₁ Forb hForb₁ none (fun _ _ h => by cases h)
            have hL'_bound : L' + Small.card ≤ L + 1 := by
              change L' + Small₁.card ≤ L at hL'; omega
            refine ⟨L', lin', liftMap wireMap₁, hL'_bound, hw3', hF',
              fun i hi => hlift_forb wireMap₁ i (hForb_rep i hi) (hF_wm₁ i hi),
              hlift_eval lin' wireMap₁ hwm₁_ev, fun _ _ h => by cases h⟩
        | some p =>
            rcases p with ⟨tw, rt⟩
            obtain ⟨hrt_w3, htw_mem, htw_uniq⟩ := htrack tw rt htr_eq
            have hrt_ne_r0 : rt ≠ r₀ := fun h => by rw [h] at hrt_w3; omega
            have htw_not_r0 : tw ∉ (lin.eqs r₀).wires := htw_uniq r₀ hrt_ne_r0.symm
            let rt₁ : Fin L := finDrop r₀ rt hrt_ne_r0
            by_cases hrt1_small : (lin₁.eqs rt₁).wires.card ≤ 2
            · -- `rt₁` JUST DROPPED TO WIDTH `≤ 2`! So `Small.card ≤ Small₁.card` (EXTRA LINEAR EQ BONUS!)
              have hSmall_extra : Small.card ≤ Small₁.card := by
                have hrt1_in : rt₁ ∈ Small₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrt1_small⟩
                have hsub : (Small.erase r₀) ⊆ (Small₁.erase rt₁).image r₀.succAbove := by
                  intro r hr
                  have ⟨hne, hrm⟩ := Finset.mem_erase.mp hr
                  have hne_rt : finDrop r₀ r hne ≠ rt₁ := fun heq => by
                    have hrrt : r = rt := by
                      have h1 := congrArg r₀.succAbove heq
                      rwa [succAbove_finDrop, succAbove_finDrop] at h1
                    have hrw2 := (Finset.mem_filter.mp hrm).2
                    rw [hrrt] at hrw2; omega
                  refine Finset.mem_image.mpr ⟨finDrop r₀ r hne, Finset.mem_erase.mpr ⟨hne_rt, ?_⟩,
                    succAbove_finDrop r₀ r hne⟩
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  have hle := hw_card (finDrop r₀ r hne)
                  rw [succAbove_finDrop] at hle
                  exact hle.trans (Finset.mem_filter.mp hrm).2
                have h1 := Finset.card_le_card hsub
                rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective] at h1
                have h2 := Finset.card_erase_add_one hr0_mem
                have h3 := Finset.card_erase_add_one hrt1_in
                omega
              obtain ⟨L', lin', wireMap₁, hL', hw3', hF', hF_wm₁, hwm₁_ev, _⟩ :=
                linLayer_reduce_width_le_2 lin₁ Forb hForb₁ none (fun _ _ h => by cases h)
              have hL'_extra : L' + Small.card + 1 ≤ L + 1 := by
                change L' + Small₁.card ≤ L at hL'; omega
              refine ⟨L', lin', liftMap wireMap₁, by change L' + Small.card ≤ L + 1; omega, hw3', hF',
                fun i hi => hlift_forb wireMap₁ i (hForb_rep i hi) (hF_wm₁ i hi),
                hlift_eval lin' wireMap₁ hwm₁_ev, fun _ _ _ => Or.inl hL'_extra⟩
            · -- `rt₁` STILL HAS WIDTH `3`! Continue tracking `tw₁` in `rt₁`!
              have hrt1_w3 : (lin₁.eqs rt₁).wires.card = 3 := by
                have := lin₁.hwidth rt₁; omega
              cases tw with
              | inl i =>
                  have htr₁_ok : (lin₁.eqs rt₁).wires.card = 3 ∧ .inl i ∈ (lin₁.eqs rt₁).wires ∧
                      ∀ r : Fin L, r ≠ rt₁ → .inl i ∉ (lin₁.eqs r).wires := by
                    refine ⟨hrt1_w3, ?_, ?_⟩
                    · have hiff := hw_track_iff rt₁ (.inl i) htw_not_r0
                      dsimp only at hiff
                      rw [hiff, succAbove_finDrop]; exact htw_mem
                    · intro r hne
                      have hiff := hw_track_iff r (.inl i) htw_not_r0
                      dsimp only at hiff
                      rw [hiff]
                      exact htw_uniq (r₀.succAbove r) (fun h => hne (by
                        apply Fin.succAbove_right_injective (p := r₀)
                        rw [h, succAbove_finDrop]))
                  obtain ⟨L', lin', wireMap₁, hL', hw3', hF', hF_wm₁, hwm₁_ev, htr₁_res⟩ :=
                    linLayer_reduce_width_le_2 lin₁ Forb hForb₁ (some (.inl i, rt₁))
                      (fun tw' rt' h => by injection h with h1; injection h1 with h2 h3; subst h2; subst h3; exact htr₁_ok)
                  have hL'_bound : L' + Small.card ≤ L + 1 := by
                    change L' + Small₁.card ≤ L at hL'; omega
                  refine ⟨L', lin', liftMap wireMap₁, hL'_bound, hw3', hF',
                    fun k hk => hlift_forb wireMap₁ k (hForb_rep k hk) (hF_wm₁ k hk),
                    hlift_eval lin' wireMap₁ hwm₁_ev, ?_⟩
                  intro tw' rt' heq
                  injection heq with h1; injection h1 with h2 h3; subst h2; subst h3
                  rcases htr₁_res (.inl i) rt₁ rfl with hbonus | ⟨hcard1, hwm_hits0⟩
                  · exact Or.inl (by change L' + Small₁.card + 1 ≤ L at hbonus; change L' + Small.card + 1 ≤ L + 1; omega)
                  · right
                    refine ⟨hcard1, hlift_forb wireMap₁ i ?_ hwm_hits0⟩
                    exact hw_hits i (fun h => htw_not_r0 (hw_mem i h))
              | inr g =>
                  have hg_ne_u0 : g ≠ u₀ := fun h => htw_not_r0 (h ▸ hu0_mem)
                  let g₁ : Fin L := finDrop u₀ g hg_ne_u0
                  have htr₁_ok : (lin₁.eqs rt₁).wires.card = 3 ∧ .inr g₁ ∈ (lin₁.eqs rt₁).wires ∧
                      ∀ r : Fin L, r ≠ rt₁ → .inr g₁ ∉ (lin₁.eqs r).wires := by
                    refine ⟨hrt1_w3, ?_, ?_⟩
                    · have hiff := hw_track_iff rt₁ (.inr g) htw_not_r0 hg_ne_u0
                      rw [hiff, succAbove_finDrop]; exact htw_mem
                    · intro r hne
                      have hiff := hw_track_iff r (.inr g) htw_not_r0 hg_ne_u0
                      rw [hiff]
                      exact htw_uniq (r₀.succAbove r) (fun h => hne (by
                        apply Fin.succAbove_right_injective (p := r₀)
                        rw [h, succAbove_finDrop]))
                  obtain ⟨L', lin', wireMap₁, hL', hw3', hF', hF_wm₁, hwm₁_ev, htr₁_res⟩ :=
                    linLayer_reduce_width_le_2 lin₁ Forb hForb₁ (some (.inr g₁, rt₁))
                      (fun tw' rt' h => by injection h with h1; injection h1 with h2 h3; subst h2; subst h3; exact htr₁_ok)
                  have hL'_bound : L' + Small.card ≤ L + 1 := by
                    change L' + Small₁.card ≤ L at hL'; omega
                  refine ⟨L', lin', liftMap wireMap₁, hL'_bound, hw3', hF',
                    fun k hk => hlift_forb wireMap₁ k (hForb_rep k hk) (hF_wm₁ k hk),
                    hlift_eval lin' wireMap₁ hwm₁_ev, ?_⟩
                  intro tw' rt' heq
                  injection heq with h1; injection h1 with h2 h3; subst h2; subst h3
                  rcases htr₁_res (.inr g₁) rt₁ rfl with hbonus | ⟨g', hg'_c1, hg'_map, hg'_uniq⟩
                  · exact Or.inl (by change L' + Small₁.card + 1 ≤ L at hbonus; change L' + Small.card + 1 ≤ L + 1; omega)
                  · right
                    refine ⟨g', hg'_c1, ?_, ?_⟩
                    · unfold liftMap; simp only [hg_ne_u0, ↓reduceDIte]; exact hg'_map
                    · intro u hug neg
                      unfold liftMap
                      by_cases hu : u = u₀
                      · simp only [hu, ↓reduceDIte]
                        refine substSym0_ne_wire_of_all_ne _ (Fin.natAdd n g') repU₀ ?_ neg
                        intro a ha neg'
                        revert ha
                        refine Fin.addCases (fun i _ => ?_) (fun v ha => ?_) a
                        · simp only [Fin.addCases_left]
                          intro h; injection h with _ hw; injection hw with hfin
                          have := congrArg Fin.val hfin; simp at this; have := i.isLt; omega
                        · simp only [Fin.addCases_right]
                          have hvg1 : v ≠ g₁ := by
                            intro hveq; subst hveq
                            rcases ha with h1 | h2
                            · exact hw_not_g g htw_not_r0 hg_ne_u0 false h1
                            · exact hw_not_g g htw_not_r0 hg_ne_u0 true h2
                          exact hg'_uniq v hvg1 neg'
                      · simp only [hu, ↓reduceDIte]
                        have hfd_ne : finDrop u₀ u hu ≠ g₁ := fun h => hug (by
                          have h1 := congrArg u₀.succAbove h
                          rwa [succAbove_finDrop, succAbove_finDrop] at h1)
                        exact hg'_uniq _ hfd_ne neg

/-- Substitute primary input `.inl x₀ := a` into every row of `lin : LinLayer n L`. -/
def linLayerSubstPrimary {n L : ℕ} (lin : LinLayer n L) (x₀ : Fin n) (a : Bool) : LinLayer n L where
  eqs := fun r => (lin.eqs r).substConst (.inl x₀) a
  hwidth := fun r => (LinEq.substConst_card_le _ _ _).trans (lin.hwidth r)
  huniq := fun x => by
    have hiff : ∀ g : Fin L → Bool,
        (∀ r : Fin L, ((lin.eqs r).substConst (.inl x₀) a).holds x g) ↔
        ∀ r : Fin L, (lin.eqs r).holds (Function.update x x₀ a) g := by
      intro g
      refine forall_congr' fun r => ?_
      unfold LinEq.holds
      have hsub := LinEq.evalZ2_substConst (lin.eqs r) (.inl x₀) a (Function.update x x₀ a) g (by simp)
      have hsame : ((lin.eqs r).substConst (.inl x₀) a).evalZ2 x g =
          ((lin.eqs r).substConst (.inl x₀) a).evalZ2 (Function.update x x₀ a) g := by
        unfold LinEq.evalZ2; congr 1
        refine Finset.sum_congr rfl fun w hw => ?_
        cases w with
        | inr u => rfl
        | inl i =>
            have hne : i ≠ x₀ := by
              intro h; subst h
              unfold LinEq.substConst at hw
              split_ifs at hw with hm
              · exact Finset.notMem_erase _ _ hw
              · exact hm hw
            simp [hne]
      rw [hsame, hsub]
    obtain ⟨g₀, hg₀, huniq⟩ := lin.huniq (Function.update x x₀ a)
    exact ⟨g₀, (hiff g₀).mpr hg₀, fun g hg => huniq g ((hiff g).mp hg)⟩

theorem linLayerSubstPrimary_eval {n L : ℕ} (lin : LinLayer n L) (x₀ : Fin n) (a : Bool)
    (x : Fin n → Bool) (hx : x x₀ = a) :
    (linLayerSubstPrimary lin x₀ a).eval x = lin.eval x := by
  symm
  apply (linLayerSubstPrimary lin x₀ a).eval_unique
  intro r
  unfold linLayerSubstPrimary LinEq.holds
  dsimp only
  rw [LinEq.evalZ2_substConst (lin.eqs r) (.inl x₀) a x (lin.eval x) (by simpa using hx)]
  exact lin.eval_holds x r

theorem linLayerSubstPrimary_notMem_self {n L : ℕ} (lin : LinLayer n L) (x₀ : Fin n) (a : Bool)
    (r : Fin L) : .inl x₀ ∉ ((linLayerSubstPrimary lin x₀ a).eqs r).wires := by
  unfold linLayerSubstPrimary LinEq.substConst
  dsimp only
  split_ifs with hm
  · exact Finset.notMem_erase _ _
  · exact hm

theorem linLayerSubstPrimary_mem_ne {n L : ℕ} (lin : LinLayer n L) (x₀ : Fin n) (a : Bool)
    (r : Fin L) (w : LinWire n L) (hne : w ≠ .inl x₀) :
    w ∈ ((linLayerSubstPrimary lin x₀ a).eqs r).wires ↔ w ∈ (lin.eqs r).wires := by
  unfold linLayerSubstPrimary LinEq.substConst
  dsimp only
  split_ifs with hm
  · exact ⟨Finset.mem_of_mem_erase, fun hw => Finset.mem_erase.mpr ⟨hne, hw⟩⟩
  · exact Iff.rfl

theorem linLayerSubstPrimary_small_card {n L : ℕ} (lin : LinLayer n L) (x₀ : Fin n) (a : Bool)
    (hw3 : ∀ r : Fin L, (lin.eqs r).wires.card = 3) :
    (Finset.univ.filter fun r : Fin L => ((linLayerSubstPrimary lin x₀ a).eqs r).wires.card ≤ 2).card =
      (Finset.univ.filter fun r : Fin L => .inl x₀ ∈ (lin.eqs r).wires).card := by
  congr 1; ext r
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  change ((lin.eqs r).substConst (.inl x₀) a).wires.card ≤ 2 ↔ _
  unfold LinEq.substConst
  by_cases hm : Sum.inl x₀ ∈ (lin.eqs r).wires
  · simp only [hm, ↓reduceIte, iff_true]
    have h1 := Finset.card_erase_add_one hm
    have h3 := hw3 r; omega
  · simp only [hm, ↓reduceIte, iff_false]
    have h3 := hw3 r; omega

/-- **Linear-Prefix Path Reversal (`linLayerSwapPrimaryForWire`):**
Given `lin : LinLayer n L`, `g₀ : Fin L`, `x_p : Fin n` with `lin.deltaVec x_p g₀ = 1`, and `a : Bool`:
replaces `.inr g₀ := a` and `.inl x_p ↦ .inr g₀` in every equation!
Every equation that contained `.inr g₀` drops to width `≤ 2`, `.inl x_p` disappears completely,
and on every `x` with `lin.eval x g₀ = a`: `lin_sw.eval x g₀ = x x_p` and `lin_sw.eval x u = lin.eval x u` (`u ≠ g₀`)! -/
def linLayerSwapPrimaryForWire {n L : ℕ} (lin : LinLayer n L) (g₀ : Fin L) (x_p : Fin n)
    (hdelta : lin.deltaVec x_p g₀ = 1) (a : Bool) : LinLayer n L where
  eqs := fun r => ((lin.eqs r).substConst (.inr g₀) a).substWire (.inl x_p) (.inr g₀) false
  hwidth := fun r =>
    (LinEq.substWire_card_le _ _ _ _).trans ((LinEq.substConst_card_le _ _ _).trans (lin.hwidth r))
  huniq := fun x => by
    -- Express `x_p` uniquely from `lin.eval (update x x_p b) g₀ = a` using `eval_affine`!
    have hxp_supp : x_p ∈ lin.supp g₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdelta⟩
    let L_rest := (lin.supp g₀).erase x_p
    let c_val : Bool := z2ToBool (boolToZ2 a + lin.constVec g₀ + ∑ k ∈ L_rest, boolToZ2 (x k))
    have heval_upd : ∀ b : Bool,
        lin.eval (Function.update x x_p b) g₀ = a ↔ b = c_val := by
      intro b
      have haff := lin.eval_affine (Function.update x x_p b) g₀
      rw [← Finset.add_sum_erase _ _ hxp_supp, Function.update_self] at haff
      have hsum : (∑ k ∈ L_rest, boolToZ2 (Function.update x x_p b k)) =
          ∑ k ∈ L_rest, boolToZ2 (x k) :=
        Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
      rw [hsum] at haff
      constructor
      · intro h
        rw [h] at haff
        apply boolToZ2_injective
        simp only [c_val, boolToZ2_z2ToBool]
        have h1 := z2_add_self (lin.constVec g₀)
        have h2 := z2_add_self (∑ k ∈ L_rest, boolToZ2 (x k))
        calc boolToZ2 b
            = boolToZ2 b + (lin.constVec g₀ + lin.constVec g₀) +
                ((∑ k ∈ L_rest, boolToZ2 (x k)) + (∑ k ∈ L_rest, boolToZ2 (x k))) := by
                rw [h1, h2, add_zero, add_zero]
          _ = (lin.constVec g₀ + (boolToZ2 b + ∑ k ∈ L_rest, boolToZ2 (x k))) +
                lin.constVec g₀ + ∑ k ∈ L_rest, boolToZ2 (x k) := by ring
          _ = boolToZ2 a + lin.constVec g₀ + ∑ k ∈ L_rest, boolToZ2 (x k) := by rw [← haff]
      · rintro rfl
        apply boolToZ2_injective
        rw [haff]
        simp only [c_val, boolToZ2_z2ToBool]
        have h1 := z2_add_self (lin.constVec g₀)
        have h2 := z2_add_self (∑ k ∈ L_rest, boolToZ2 (x k))
        calc lin.constVec g₀ + ((boolToZ2 a + lin.constVec g₀ + ∑ k ∈ L_rest, boolToZ2 (x k)) +
              ∑ k ∈ L_rest, boolToZ2 (x k))
            = boolToZ2 a + (lin.constVec g₀ + lin.constVec g₀) +
              ((∑ k ∈ L_rest, boolToZ2 (x k)) + (∑ k ∈ L_rest, boolToZ2 (x k))) := by ring
          _ = boolToZ2 a := by rw [h1, h2, add_zero, add_zero]
    have hrow_iff : ∀ (g : Fin L → Bool) (r : Fin L),
        (((lin.eqs r).substConst (.inr g₀) a).substWire (.inl x_p) (.inr g₀) false).holds x g ↔
        (lin.eqs r).holds (Function.update x x_p (g g₀)) (Function.update g g₀ a) := by
      intro g r
      unfold LinEq.holds
      have h1 : (((lin.eqs r).substConst (.inr g₀) a).substWire (.inl x_p) (.inr g₀) false).evalZ2 x g =
          (((lin.eqs r).substConst (.inr g₀) a).substWire (.inl x_p) (.inr g₀) false).evalZ2
            (Function.update x x_p (g g₀)) g := by
        unfold LinEq.evalZ2; congr 1
        refine Finset.sum_congr rfl fun w hw => ?_
        cases w with
        | inr u => rfl
        | inl i =>
            have hne : i ≠ x_p := fun h => by
              subst h
              exact LinEq.notMem_substWire_self _ (.inl i) (.inr g₀) false (by simp) hw
            simp [hne]
      rw [h1, LinEq.evalZ2_substWire _ (.inl x_p) (.inr g₀) false _ _ (by simp)]
      have h2 : ((lin.eqs r).substConst (.inr g₀) a).evalZ2 (Function.update x x_p (g g₀)) g =
          ((lin.eqs r).substConst (.inr g₀) a).evalZ2 (Function.update x x_p (g g₀)) (Function.update g g₀ a) := by
        unfold LinEq.evalZ2; congr 1
        refine Finset.sum_congr rfl fun w hw => ?_
        cases w with
        | inl i => rfl
        | inr u =>
            have hne : u ≠ g₀ := fun h => by
              subst h; unfold LinEq.substConst at hw
              split_ifs at hw with hm
              · exact Finset.notMem_erase _ _ hw
              · exact hm hw
            simp [hne]
      rw [h2, LinEq.evalZ2_substConst _ (.inr g₀) a _ _ (by simp)]
    let x_sol := Function.update x x_p c_val
    let g_sol : Fin L → Bool := Function.update (lin.eval x_sol) g₀ c_val
    refine ⟨g_sol, fun r => ?_, fun g hg => ?_⟩
    · rw [hrow_iff]
      have hgg : g_sol g₀ = c_val := by simp [g_sol]
      have hupd_g : Function.update g_sol g₀ a = lin.eval x_sol := by
        funext u
        by_cases hu : u = g₀
        · subst hu; rw [Function.update_self]; exact ((heval_upd c_val).mpr rfl).symm
        · simp [g_sol, hu]
      rw [hgg, hupd_g]; exact lin.eval_holds x_sol r
    · have hall : ∀ r : Fin L, (lin.eqs r).holds (Function.update x x_p (g g₀)) (Function.update g g₀ a) :=
        fun r => (hrow_iff g r).mp (hg r)
      have hsol := lin.eval_unique hall
      have hgg0 : g g₀ = c_val := (heval_upd (g g₀)).mp (by
        have h := congrFun hsol g₀; simpa using h.symm)
      rw [hgg0] at hsol
      funext u
      by_cases hu : u = g₀
      · subst hu; simp [g_sol, hgg0]
      · have h := congrFun hsol u
        simpa [g_sol, x_sol, hu] using h

theorem linLayerSwapPrimaryForWire_eval {n L : ℕ} (lin : LinLayer n L) (g₀ : Fin L) (x_p : Fin n)
    (hdelta : lin.deltaVec x_p g₀ = 1) (a : Bool) (x : Fin n → Bool) (hg : lin.eval x g₀ = a) :
    (linLayerSwapPrimaryForWire lin g₀ x_p hdelta a).eval x g₀ = x x_p ∧
    ∀ u : Fin L, u ≠ g₀ → (linLayerSwapPrimaryForWire lin g₀ x_p hdelta a).eval x u = lin.eval x u := by
  let g_exp : Fin L → Bool := Function.update (lin.eval x) g₀ (x x_p)
  have heq : (linLayerSwapPrimaryForWire lin g₀ x_p hdelta a).eval x = g_exp := by
    symm; apply (linLayerSwapPrimaryForWire lin g₀ x_p hdelta a).eval_unique
    intro r
    unfold linLayerSwapPrimaryForWire LinEq.holds
    dsimp only
    have h1 : (((lin.eqs r).substConst (.inr g₀) a).substWire (.inl x_p) (.inr g₀) false).evalZ2 x g_exp =
        ((lin.eqs r).substConst (.inr g₀) a).evalZ2 x g_exp :=
      LinEq.evalZ2_substWire _ (.inl x_p) (.inr g₀) false x g_exp (by simp [g_exp])
    rw [h1]
    have h2 : ((lin.eqs r).substConst (.inr g₀) a).evalZ2 x g_exp =
        ((lin.eqs r).substConst (.inr g₀) a).evalZ2 x (lin.eval x) := by
      unfold LinEq.evalZ2; congr 1
      refine Finset.sum_congr rfl fun w hw => ?_
      cases w with
      | inl i => rfl
      | inr u =>
          have hne : u ≠ g₀ := fun h => by
            subst h; unfold LinEq.substConst at hw
            split_ifs at hw with hm
            · exact Finset.notMem_erase _ _ hw
            · exact hm hw
          simp [g_exp, hne]
    rw [h2, LinEq.evalZ2_substConst _ (.inr g₀) a x (lin.eval x) (by simpa using hg)]
    exact lin.eval_holds x r
  rw [heq]
  exact ⟨by simp [g_exp], fun u hu => by simp [g_exp, hu]⟩

theorem linLayerSwapPrimaryForWire_notMem_xp {n L : ℕ} (lin : LinLayer n L) (g₀ : Fin L)
    (x_p : Fin n) (hdelta : lin.deltaVec x_p g₀ = 1) (a : Bool) (r : Fin L) :
    .inl x_p ∉ ((linLayerSwapPrimaryForWire lin g₀ x_p hdelta a).eqs r).wires :=
  LinEq.notMem_substWire_self _ (.inl x_p) (.inr g₀) false (by simp)

theorem linLayerSwapPrimaryForWire_mem_other {n L : ℕ} (lin : LinLayer n L) (g₀ : Fin L)
    (x_p : Fin n) (hdelta : lin.deltaVec x_p g₀ = 1) (a : Bool) (r : Fin L)
    (w : LinWire n L) (h1 : w ≠ .inl x_p) (h2 : w ≠ .inr g₀) :
    w ∈ ((linLayerSwapPrimaryForWire lin g₀ x_p hdelta a).eqs r).wires ↔ w ∈ (lin.eqs r).wires := by
  unfold linLayerSwapPrimaryForWire
  dsimp only
  unfold LinEq.substWire
  split_ifs with hxp
  · constructor
    · intro hw
      rcases Finset.mem_symmDiff.mp hw with ⟨ha, _⟩ | ⟨hb, _⟩
      · have h3 := Finset.mem_of_mem_erase ha
        unfold LinEq.substConst at h3
        split_ifs at h3
        · exact Finset.mem_of_mem_erase h3
        · exact h3
      · exact absurd (Finset.mem_singleton.mp hb) h2
    · intro hw
      refine Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.mem_erase.mpr ⟨h1, ?_⟩, by simp [h2]⟩)
      unfold LinEq.substConst
      split_ifs
      · exact Finset.mem_erase.mpr ⟨h2, hw⟩
      · exact hw
  · unfold LinEq.substConst
    split_ifs
    · exact ⟨Finset.mem_of_mem_erase, fun hw => Finset.mem_erase.mpr ⟨h2, hw⟩⟩
    · exact Iff.rfl

theorem linLayerSwapPrimaryForWire_small_of_mem_g0 {n L : ℕ} (lin : LinLayer n L) (g₀ : Fin L)
    (x_p : Fin n) (hdelta : lin.deltaVec x_p g₀ = 1) (a : Bool) (r : Fin L)
    (hg0 : .inr g₀ ∈ (lin.eqs r).wires) :
    ((linLayerSwapPrimaryForWire lin g₀ x_p hdelta a).eqs r).wires.card ≤ 2 := by
  have h1 := LinEq.substWire_card_le ((lin.eqs r).substConst (.inr g₀) a) (.inl x_p) (.inr g₀) false
  have h2 := LinEq.substConst_card_lt (lin.eqs r) (.inr g₀) a hg0
  have h3 := lin.hwidth r
  change (((lin.eqs r).substConst (.inr g₀) a).substWire (.inl x_p) (.inr g₀) false).wires.card ≤ 2
  omega

/-- **Build a `const(x₀ := a)` Step Engine (`build_const_step`):**
Given `N0–N6`-normalized `(C, Q)` with `x₀ ∉ Q.elimSet` and forbidden primary set `Forb`
(`x₀ ∉ Forb`, `∀ i ∈ Forb, linDeg C i = 0`, e.g. `freeDeg1Inputs C Q ∪ Dead_init ∪ {y}`)
and optional tracked width-3 wire `track` (not mentioning `.inl x₀`!), constructs `(Q', L', lin', inMap)`
ready for `C.simplifyWith lin' inMap gateOv` and `quadPot_drop_of_simplifyWith`! -/
theorem build_const_step {n S : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
    (hw3 : ∀ r : Fin C.linSize, (C.lin.eqs r).wires.card = 3)
    (x₀ : Fin n) (hx0 : x₀ ∉ Q.elimSet) (a : Bool)
    (Forb : Finset (Fin n)) (hForb : ∀ i ∈ Forb, linDeg C i = 0)
    (track : Option (LinWire n C.linSize × Fin C.linSize))
    (htrack : ∀ tw rt, track = some (tw, rt) →
      tw ≠ .inl x₀ ∧ .inl x₀ ∉ (C.lin.eqs rt).wires ∧
      tw ∈ (C.lin.eqs rt).wires ∧ ∀ r : Fin C.linSize, r ≠ rt → tw ∉ (C.lin.eqs r).wires) :
    let Q' := Q.addConst x₀ hx0 a
    ∃ (L' : ℕ) (lin' : LinLayer n L') (inMap : Fin (n + C.linSize) → B2SymWire (n + L') 0),
      L' + linDeg C x₀ ≤ C.linSize ∧
      (∀ r : Fin L', .inl x₀ ∉ (lin'.eqs r).wires) ∧
      (∀ i ∈ Forb, ∀ r : Fin L', .inl i ∉ (lin'.eqs r).wires) ∧
      inMap (Fin.castAdd C.linSize x₀) = .const a ∧
      (∀ b_in : Fin (n + C.linSize), symHits (Fin.castAdd L' x₀) (inMap b_in) = 0) ∧
      (∀ i ∈ Forb, i ≠ x₀ → ∀ b_in : Fin (n + C.linSize),
        symHits (Fin.castAdd L' i) (inMap b_in) = 1 → b_in = Fin.castAdd C.linSize i) ∧
      (∀ x ∈ Q'.variety, ∀ b_in : Fin (n + C.linSize),
        (inMap b_in).eval .empty (linInputVec lin' x) = linInputVec C.lin x b_in) ∧
      (∀ tw rt, track = some (tw, rt) →
        L' + linDeg C x₀ + 1 ≤ C.linSize ∨
        match tw with
        | .inl i =>
            (Finset.univ.filter fun r : Fin L' => .inl i ∈ (lin'.eqs r).wires).card = 1 ∧
            (i ≠ x₀ → ∀ b_in : Fin (n + C.linSize),
              symHits (Fin.castAdd L' i) (inMap b_in) = 1 → b_in = Fin.castAdd C.linSize i)
        | .inr g =>
            ∃ g' : Fin L',
              (Finset.univ.filter fun r : Fin L' => .inr g' ∈ (lin'.eqs r).wires).card = 1 ∧
              inMap (Fin.natAdd n g) = .wire false (.input (Fin.natAdd n g')) ∧
              ∀ b_in : Fin (n + C.linSize), b_in ≠ Fin.natAdd n g →
                ∀ neg : Bool, inMap b_in ≠ .wire neg (.input (Fin.natAdd n g'))) := by
  dsimp only
  let lin_sub := linLayerSubstPrimary C.lin x₀ a
  let Forb' := insert x₀ Forb
  have hForb' : ∀ i ∈ Forb', ∀ r : Fin C.linSize, .inl i ∉ (lin_sub.eqs r).wires := by
    intro i hi r
    rcases Finset.mem_insert.mp hi with hi_eq | hi'
    · rw [hi_eq]; exact linLayerSubstPrimary_notMem_self C.lin x₀ a r
    · by_cases hix : i = x₀
      · rw [hix]; exact linLayerSubstPrimary_notMem_self C.lin x₀ a r
      · rw [linLayerSubstPrimary_mem_ne C.lin x₀ a r (.inl i) (by simp [hix])]
        exact (linDeg_eq_zero_iff C i).mp (hForb i hi') r
  have hsmall_eq : (Finset.univ.filter fun r : Fin C.linSize => (lin_sub.eqs r).wires.card ≤ 2).card =
      linDeg C x₀ := linLayerSubstPrimary_small_card C.lin x₀ a hw3
  have htrack' : ∀ tw rt, track = some (tw, rt) →
      (lin_sub.eqs rt).wires.card = 3 ∧ tw ∈ (lin_sub.eqs rt).wires ∧
      ∀ r : Fin C.linSize, r ≠ rt → tw ∉ (lin_sub.eqs r).wires := by
    intro tw rt htr
    obtain ⟨htw_ne, hx0_not, htw_mem, htw_uniq⟩ := htrack tw rt htr
    refine ⟨?_, (linLayerSubstPrimary_mem_ne C.lin x₀ a rt tw htw_ne).mpr htw_mem, fun r hne => ?_⟩
    · simp only [lin_sub, linLayerSubstPrimary, LinEq.substConst, hx0_not, ↓reduceIte]
      exact hw3 rt
    · rw [linLayerSubstPrimary_mem_ne C.lin x₀ a r tw htw_ne]
      exact htw_uniq r hne
  obtain ⟨L', lin', wireMap, hL', _, hF'_lin, hF'_wm, hwm_ev, htr_res⟩ :=
    linLayer_reduce_width_le_2 lin_sub Forb' hForb' track htrack'
  rw [hsmall_eq] at hL'
  let inMap : Fin (n + C.linSize) → B2SymWire (n + L') 0 :=
    Fin.addCases (fun i => if i = x₀ then .const a else .wire false (.input (Fin.castAdd L' i))) wireMap
  have huniq_from_wm : ∀ i : Fin n, i ≠ x₀ →
      (∀ u : Fin C.linSize, symHits (Fin.castAdd L' i) (wireMap u) = 0) →
      ∀ b_in : Fin (n + C.linSize),
        symHits (Fin.castAdd L' i) (inMap b_in) = 1 → b_in = Fin.castAdd C.linSize i := by
    intro i hix hwm0 b_in
    refine Fin.addCases (fun k hk => ?_) (fun u hu => ?_) b_in
    · simp only [inMap, Fin.addCases_left] at hk
      split_ifs at hk with hkx
      · simp [symHits] at hk
      · simp only [symHits] at hk
        split_ifs at hk with heq
        have hki : k = i := Fin.ext (by simpa using congrArg Fin.val heq)
        rw [hki]
    · simp only [inMap, Fin.addCases_right] at hu
      have := hwm0 u; omega
  refine ⟨L', lin', inMap, hL',
    hF'_lin x₀ (Finset.mem_insert_self x₀ Forb),
    fun i hi => hF'_lin i (Finset.mem_insert_of_mem hi),
    by simp [inMap], ?_, ?_, ?_, ?_⟩
  · intro b_in
    refine Fin.addCases (fun k => ?_) (fun u => ?_) b_in
    · simp only [inMap, Fin.addCases_left]
      split_ifs with hkx
      · rfl
      · simp only [symHits]
        have hne : Fin.castAdd L' k ≠ Fin.castAdd L' x₀ := fun h =>
          hkx (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hne]
    · simp only [inMap, Fin.addCases_right]
      exact hF'_wm x₀ (Finset.mem_insert_self x₀ Forb) u
  · intro i hi hix
    exact huniq_from_wm i hix (hF'_wm i (Finset.mem_insert_of_mem hi))
  · intro x hx b_in
    have hxv : x x₀ = a := (Q.variety_addConst_subset x₀ hx0 a hx).2
    refine Fin.addCases (fun k => ?_) (fun u => ?_) b_in
    · simp only [inMap, Fin.addCases_left, linInputVec_castAdd]
      split_ifs with hkx
      · subst hkx; exact hxv.symm
      · simp [B2SymWire.eval]
    · simp only [inMap, Fin.addCases_right, linInputVec_natAdd]
      rw [hwm_ev u x, linLayerSubstPrimary_eval C.lin x₀ a x hxv]
  · intro tw rt htr
    rcases htr_res tw rt htr with hbonus | hsurv
    · rw [hsmall_eq] at hbonus; exact Or.inl hbonus
    · right
      cases tw with
      | inl i =>
          refine ⟨hsurv.1, fun hix => huniq_from_wm i hix hsurv.2⟩
      | inr g =>
          obtain ⟨g', hc1, hmap, huniq⟩ := hsurv
          refine ⟨g', hc1, by simp [inMap, hmap], fun b_in hne neg => ?_⟩
          refine Fin.addCases (fun k _ => ?_) (fun u hu => ?_) b_in hne
          · simp only [inMap, Fin.addCases_left]
            split_ifs
            · simp
            · intro h; injection h with _ hw; injection hw with hfin
              have := congrArg Fin.val hfin; simp at this; have := k.isLt; omega
          · have hug : u ≠ g := fun h => hu (by rw [h])
            simp only [inMap, Fin.addCases_right]
            exact huniq u hug neg

/-- **Build an `aff(g₀ := a)` Step Engine (`build_aff_step`):**
Automatically selects `x_p ∈ C.lin.supp g₀` (using `Q.addAffFree` if any `x_p ∉ Q.rhsSet`, or
`Q.addAffRQ` if `C.lin.supp g₀ ⊆ Q.rhsSet` — ALWAYS keeping `Q'.rhsSet ⊆ Q.rhsSet` and `varWeight C Q x_p ≥ 9`!),
performs linear-prefix path reversal (`linLayerSwapPrimaryForWire`), and runs `linLayer_reduce_width_le_2`,
deleting **`≥ linEqCount C g₀`** linear equations and killing `x_p`! -/
theorem build_aff_step {n S : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
    (hdead_elim : ∀ i ∈ Q.elimSet, inDeg C i = 0)
    (hN4 : ∀ z ∈ freeDeg1Inputs C Q, linDeg C z = 0)
    (hw3 : ∀ r : Fin C.linSize, (C.lin.eqs r).wires.card = 3)
    (g₀ : Fin C.linSize) (hsupp_ne : (C.lin.supp g₀).Nonempty) (a : Bool)
    (Forb : Finset (Fin n)) (hForb : ∀ i ∈ Forb, linDeg C i = 0)
    (track : Option (Fin C.linSize × Fin C.linSize))
    (htrack : ∀ gt rt, track = some (gt, rt) →
      gt ≠ g₀ ∧ .inr g₀ ∉ (C.lin.eqs rt).wires ∧
      .inr gt ∈ (C.lin.eqs rt).wires ∧ ∀ r : Fin C.linSize, r ≠ rt → .inr gt ∉ (C.lin.eqs r).wires) :
    ∃ (x_p : Fin n) (Q' : TriangularQuadSystem n (S + 1))
      (L' : ℕ) (lin' : LinLayer n L') (inMap : Fin (n + C.linSize) → B2SymWire (n + L') 0),
      x_p ∉ Forb ∧
      9 ≤ varWeight C Q x_p ∧
      Q'.elimSet = insert x_p Q.elimSet ∧
      Q'.rhsSet ⊆ Q.rhsSet ∧
      (∀ x ∈ Q'.variety, x ∈ Q.variety ∧ C.lin.eval x g₀ = a) ∧
      L' + linEqCount C g₀ ≤ C.linSize ∧
      (∀ r : Fin L', .inl x_p ∉ (lin'.eqs r).wires) ∧
      (∀ i ∈ Forb, ∀ r : Fin L', .inl i ∉ (lin'.eqs r).wires) ∧
      inMap (Fin.natAdd n g₀) = .const a ∧
      (∀ b_in : Fin (n + C.linSize), symHits (Fin.castAdd L' x_p) (inMap b_in) = 0) ∧
      (∀ i ∈ Forb, ∀ b_in : Fin (n + C.linSize),
        symHits (Fin.castAdd L' i) (inMap b_in) = 1 → b_in = Fin.castAdd C.linSize i) ∧
      (∀ x ∈ Q'.variety, ∀ b_in : Fin (n + C.linSize),
        (inMap b_in).eval .empty (linInputVec lin' x) = linInputVec C.lin x b_in) ∧
      (∀ gt rt, track = some (gt, rt) →
        L' + linEqCount C g₀ + 1 ≤ C.linSize ∨
        ∃ g' : Fin L',
          (Finset.univ.filter fun r : Fin L' => .inr g' ∈ (lin'.eqs r).wires).card = 1 ∧
          inMap (Fin.natAdd n gt) = .wire false (.input (Fin.natAdd n g')) ∧
          ∀ b_in : Fin (n + C.linSize), b_in ≠ Fin.natAdd n gt →
            ∀ neg : Bool, inMap b_in ≠ .wire neg (.input (Fin.natAdd n g'))) := by
  classical
  -- Every `i ∈ C.lin.supp g₀` has `linDeg C i ≥ 1`, hence `i ∉ Q.elimSet` and `i ∉ Forb`!
  have hsupp_lin : ∀ i ∈ C.lin.supp g₀, 1 ≤ linDeg C i := by
    intro i hi
    by_contra h0
    have hz : linDeg C i = 0 := by omega
    exact C.lin.notMem_supp_of_notMem_eqs i ((linDeg_eq_zero_iff C i).mp hz) g₀ hi
  have hsupp_free : ∀ i ∈ C.lin.supp g₀, i ∉ Q.elimSet := fun i hi hm => by
    have h1 := hsupp_lin i hi
    have h0 := ((inDeg_eq_zero_iff C i).mp (hdead_elim i hm)).1
    omega
  -- Choose `x_p ∈ C.lin.supp g₀` (unmarked if any exists, else any element of `supp ⊆ Q.rhsSet`) and build `Q'`!
  have hQ'_ex : ∃ (x_p : Fin n) (Q' : TriangularQuadSystem n (S + 1)),
      x_p ∈ C.lin.supp g₀ ∧ 9 ≤ varWeight C Q x_p ∧
      Q'.elimSet = insert x_p Q.elimSet ∧ Q'.rhsSet ⊆ Q.rhsSet ∧
      ∀ x ∈ Q'.variety, x ∈ Q.variety ∧ C.lin.eval x g₀ = a := by
    have haff_of_xp : ∀ (x_p : Fin n), x_p ∈ C.lin.supp g₀ →
        let c_eq := z2ToBool (boolToZ2 a + C.lin.constVec g₀)
        let L_eq := (C.lin.supp g₀).erase x_p
        ∀ x : Fin n → Bool, x x_p = (QuadPoly.ofAffine c_eq L_eq).eval x → C.lin.eval x g₀ = a := by
      intro x_p hxp c_eq L_eq x hxv
      apply boolToZ2_injective
      rw [C.lin.eval_affine x g₀, ← Finset.add_sum_erase _ _ hxp, hxv]
      simp only [QuadPoly.eval, QuadPoly.evalZ2_ofAffine, boolToZ2_z2ToBool, c_eq, L_eq]
      have h1 := z2_add_self (C.lin.constVec g₀)
      have h2 := z2_add_self (∑ k ∈ (C.lin.supp g₀).erase x_p, boolToZ2 (x k))
      calc C.lin.constVec g₀ +
            ((boolToZ2 a + C.lin.constVec g₀ + ∑ k ∈ (C.lin.supp g₀).erase x_p, boolToZ2 (x k)) +
              ∑ k ∈ (C.lin.supp g₀).erase x_p, boolToZ2 (x k))
          = boolToZ2 a + (C.lin.constVec g₀ + C.lin.constVec g₀) +
            ((∑ k ∈ (C.lin.supp g₀).erase x_p, boolToZ2 (x k)) +
              (∑ k ∈ (C.lin.supp g₀).erase x_p, boolToZ2 (x k))) := by ring
        _ = boolToZ2 a := by rw [h1, h2, add_zero, add_zero]
    by_cases hex_free : ∃ x_p ∈ C.lin.supp g₀, x_p ∉ Q.rhsSet
    · obtain ⟨x_p, hxp, hxp_nrq⟩ := hex_free
      let c_eq := z2ToBool (boolToZ2 a + C.lin.constVec g₀)
      let L_eq := (C.lin.supp g₀).erase x_p
      have hL_free : L_eq ⊆ (insert x_p Q.elimSet)ᶜ := by
        intro i hi
        have ⟨hne, hm⟩ := Finset.mem_erase.mp hi
        exact Finset.mem_compl.mpr (by simp [Finset.mem_insert, hne, hsupp_free i hm])
      have hvw : 9 ≤ varWeight C Q x_p := by
        have hlin1 := hsupp_lin x_p hxp
        have hpos : 1 ≤ inDeg C x_p := by unfold inDeg; omega
        have hne1 : inDeg C x_p ≠ 1 := by
          intro h1
          have hmf : x_p ∈ freeDeg1Inputs C Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hxp_nrq⟩
          have := hN4 x_p hmf; omega
        exact varWeight_ge_nine C Q x_p (by omega)
      refine ⟨x_p, Q.addAffFree x_p (hsupp_free x_p hxp) hxp_nrq c_eq L_eq hL_free,
        hxp, hvw, rfl, le_refl _, fun x hx => ?_⟩
      have ⟨hxQ, hxv⟩ := Q.variety_addAffFree_subset x_p (hsupp_free x_p hxp) hxp_nrq c_eq L_eq hL_free hx
      exact ⟨hxQ, haff_of_xp x_p hxp x hxv⟩
    · push Not at hex_free
      obtain ⟨x_p, hxp⟩ := hsupp_ne
      have hxp_rq : x_p ∈ Q.rhsSet := hex_free x_p hxp
      let c_eq := z2ToBool (boolToZ2 a + C.lin.constVec g₀)
      let L_eq := (C.lin.supp g₀).erase x_p
      have hL_rq : L_eq ⊆ Q.rhsSet.erase x_p := fun i hi =>
        Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hi, hex_free i (Finset.mem_of_mem_erase hi)⟩
      have hvw : 9 ≤ varWeight C Q x_p := by
        have hlin1 := hsupp_lin x_p hxp
        have hpos : 0 < inDeg C x_p := by unfold inDeg; omega
        rw [varWeight_eq_ten_of_mem_rhs C Q x_p hpos hxp_rq]; omega
      refine ⟨x_p, Q.addAffRQ x_p (hsupp_free x_p hxp) c_eq L_eq hL_rq,
        hxp, hvw, rfl, Finset.erase_subset _ _, fun x hx => ?_⟩
      have ⟨hxQ, hxv⟩ := Q.variety_addAffRQ_subset x_p (hsupp_free x_p hxp) c_eq L_eq hL_rq hx
      exact ⟨hxQ, haff_of_xp x_p hxp x hxv⟩
  obtain ⟨x_p, Q', hxp_supp, hvw_xp, hQ'_elim, hQ'_rhs, hQ'_var⟩ := hQ'_ex
  have hxp_not_Forb : x_p ∉ Forb := fun hm => by have := hsupp_lin x_p hxp_supp; have := hForb x_p hm; omega
  have hdelta : C.lin.deltaVec x_p g₀ = 1 := (Finset.mem_filter.mp hxp_supp).2
  let lin_sw := linLayerSwapPrimaryForWire C.lin g₀ x_p hdelta a
  let Forb' := insert x_p Forb
  have hForb' : ∀ i ∈ Forb', ∀ r : Fin C.linSize, .inl i ∉ (lin_sw.eqs r).wires := by
    intro i hi r
    rcases Finset.mem_insert.mp hi with hi_eq | hi'
    · rw [hi_eq]; exact linLayerSwapPrimaryForWire_notMem_xp C.lin g₀ x_p hdelta a r
    · have hne : i ≠ x_p := fun h => hxp_not_Forb (h ▸ hi')
      rw [linLayerSwapPrimaryForWire_mem_other C.lin g₀ x_p hdelta a r (.inl i) (by simp [hne]) (by simp)]
      exact (linDeg_eq_zero_iff C i).mp (hForb i hi') r
  have hsmall_ge : linEqCount C g₀ ≤
      (Finset.univ.filter fun r : Fin C.linSize => (lin_sw.eqs r).wires.card ≤ 2).card := by
    refine Finset.card_le_card fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact linLayerSwapPrimaryForWire_small_of_mem_g0 C.lin g₀ x_p hdelta a r (Finset.mem_filter.mp hr).2
  let track_w : Option (LinWire n C.linSize × Fin C.linSize) := track.map fun p => (.inr p.1, p.2)
  have htrack_sw : ∀ tw rt, track_w = some (tw, rt) →
      (lin_sw.eqs rt).wires.card = 3 ∧ tw ∈ (lin_sw.eqs rt).wires ∧
      ∀ r : Fin C.linSize, r ≠ rt → tw ∉ (lin_sw.eqs r).wires := by
    intro tw rt htw_eq
    cases htr_c : track with
    | none => simp [track_w, htr_c] at htw_eq
    | some p =>
        rcases p with ⟨gt, rt'⟩
        simp only [track_w, htr_c, Option.map_some, Option.some.injEq, Prod.mk.injEq] at htw_eq
        rcases htw_eq with ⟨h1, h2⟩
        subst h1; subst h2
        obtain ⟨hgt_ne, hg0_not, hgt_mem, hgt_uniq⟩ := htrack gt rt' htr_c
        have hcard_rt : (lin_sw.eqs rt').wires.card = 3 := by
          have hsc : (C.lin.eqs rt').substConst (.inr g₀) a = C.lin.eqs rt' := by
            unfold LinEq.substConst; simp [hg0_not]
          change (((C.lin.eqs rt').substConst (.inr g₀) a).substWire (.inl x_p) (.inr g₀) false).wires.card = 3
          rw [hsc]
          unfold LinEq.substWire
          split_ifs with hxp
          · have hdisj : Disjoint ((C.lin.eqs rt').wires.erase (.inl x_p)) {.inr g₀} := by
              rw [Finset.disjoint_singleton_right]
              intro hm; exact hg0_not (Finset.mem_of_mem_erase hm)
            have hsd : symmDiff ((C.lin.eqs rt').wires.erase (.inl x_p)) {.inr g₀} =
                ((C.lin.eqs rt').wires.erase (.inl x_p)) ∪ {.inr g₀} := by
              ext w; simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_singleton]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩)
                · exact Or.inl h
                · exact Or.inr h
              · rintro (h | h)
                · exact Or.inl ⟨h, fun heq => hg0_not (Finset.mem_of_mem_erase (heq ▸ h))⟩
                · exact Or.inr ⟨h, fun hm => hg0_not (Finset.mem_of_mem_erase (h ▸ hm))⟩
            rw [hsd, Finset.card_union_of_disjoint hdisj,
                Finset.card_singleton, Finset.card_erase_add_one hxp]
            exact hw3 rt'
          · exact hw3 rt'
        refine ⟨hcard_rt, ?_, ?_⟩
        · rw [linLayerSwapPrimaryForWire_mem_other C.lin g₀ x_p hdelta a rt' (.inr gt) (by simp) (by simp [hgt_ne])]
          exact hgt_mem
        · intro r hne
          rw [linLayerSwapPrimaryForWire_mem_other C.lin g₀ x_p hdelta a r (.inr gt) (by simp) (by simp [hgt_ne])]
          exact hgt_uniq r hne
  obtain ⟨L', lin', wireMap, hL', _, hF'_lin, hF'_wm, hwm_ev, htr_res⟩ :=
    linLayer_reduce_width_le_2 lin_sw Forb' hForb' track_w htrack_sw
  -- Build `inMap`: `x_p ↦ wireMap g₀` (which evaluates to `x x_p`!), `g₀ ↦ .const a`, others `id`/`wireMap`!
  let inMap : Fin (n + C.linSize) → B2SymWire (n + L') 0 :=
    Fin.addCases
      (fun i => if i = x_p then wireMap g₀ else .wire false (.input (Fin.castAdd L' i)))
      (fun u => if u = g₀ then .const a else wireMap u)
  refine ⟨x_p, Q', L', lin', inMap, hxp_not_Forb, hvw_xp, hQ'_elim, hQ'_rhs, hQ'_var,
    by omega, hF'_lin x_p (Finset.mem_insert_self x_p Forb),
    fun i hi => hF'_lin i (Finset.mem_insert_of_mem hi), by simp [inMap], ?_, ?_, ?_, ?_⟩
  · intro b_in
    refine Fin.addCases (fun k => ?_) (fun u => ?_) b_in
    · simp only [inMap, Fin.addCases_left]
      split_ifs with hkx
      · exact hF'_wm x_p (Finset.mem_insert_self x_p Forb) g₀
      · simp only [symHits]
        have hne : Fin.castAdd L' k ≠ Fin.castAdd L' x_p := fun h =>
          hkx (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hne]
    · simp only [inMap, Fin.addCases_right]
      split_ifs
      · rfl
      · exact hF'_wm x_p (Finset.mem_insert_self x_p Forb) u
  · intro i hi b_in
    have hix : i ≠ x_p := fun h => hxp_not_Forb (h ▸ hi)
    refine Fin.addCases (fun k hk => ?_) (fun u hu => ?_) b_in
    · simp only [inMap, Fin.addCases_left] at hk
      split_ifs at hk with hkx
      · have := hF'_wm i (Finset.mem_insert_of_mem hi) g₀; omega
      · simp only [symHits] at hk
        split_ifs at hk with heq
        have hki : k = i := Fin.ext (by simpa using congrArg Fin.val heq)
        rw [hki]
    · simp only [inMap, Fin.addCases_right] at hu
      split_ifs at hu
      · simp [symHits] at hu
      · have := hF'_wm i (Finset.mem_insert_of_mem hi) u; omega
  · intro x hx b_in
    have hg0_eq := (hQ'_var x hx).2
    have ⟨hsw_g0, hsw_other⟩ := linLayerSwapPrimaryForWire_eval C.lin g₀ x_p hdelta a x hg0_eq
    refine Fin.addCases (fun k => ?_) (fun u => ?_) b_in
    · simp only [inMap, Fin.addCases_left, linInputVec_castAdd]
      split_ifs with hkx
      · subst hkx; rw [hwm_ev g₀ x, hsw_g0]
      · simp [B2SymWire.eval]
    · simp only [inMap, Fin.addCases_right, linInputVec_natAdd]
      split_ifs with hug
      · subst hug; exact hg0_eq.symm
      · rw [hwm_ev u x, hsw_other u hug]
  · intro gt rt htr
    have hgt_ne : gt ≠ g₀ := (htrack gt rt htr).1
    have htw_eq : track_w = some (.inr gt, rt) := by simp [track_w, htr]
    rcases htr_res (.inr gt) rt htw_eq with hbonus | ⟨g', hc1, hmap, huniq⟩
    · exact Or.inl (by omega)
    · right
      refine ⟨g', hc1, by simp [inMap, hgt_ne, hmap], fun b_in hne neg => ?_⟩
      refine Fin.addCases (fun k _ => ?_) (fun u hu => ?_) b_in hne
      · simp only [inMap, Fin.addCases_left]
        split_ifs
        · exact huniq g₀ hgt_ne.symm neg
        · intro h; injection h with _ hw; injection hw with hfin
          have := congrArg Fin.val hfin; simp at this; have := k.isLt; omega
      · have hugt : u ≠ gt := fun h => hu (by rw [h])
        simp only [inMap, Fin.addCases_right]
        split_ifs
        · simp
        · exact huniq u hugt neg

/-- **Gate-Wire Hit Indicator (`symHitsGate`):** `1` if `s = .wire _ (.gate t)`, else `0`. -/
def symHitsGate {m k : ℕ} (t : Fin k) : B2SymWire m k → ℕ
  | .wire _ (.gate u) => if u = t then 1 else 0
  | _ => 0

private theorem symHitsGate_castSucc {m k : ℕ} (t : Fin k) (s : B2SymWire m k) :
    symHitsGate t.castSucc s.castSucc = symHitsGate t s := by
  cases s with
  | const _ => rfl
  | wire _ w =>
      cases w with
      | input _ => rfl
      | gate u => simp [symHitsGate, B2SymWire.castSucc, B2Wire.castSucc, Fin.castSucc_inj]

private theorem symHitsGate_b2SymUnary_le {m k : ℕ} (t : Fin k) (f : Bool → Bool) (w : B2Wire m k)
    (neg : Bool) :
    symHitsGate t (b2SymUnary f w) ≤ symHitsGate t (.wire neg w) := by
  unfold b2SymUnary
  split_ifs
  · simp [symHitsGate]
  · cases w <;> simp [symHitsGate]

private theorem symHitsGate_b2SimplifyGate_elim_le {m g m' k : ℕ} (t : Fin k)
    (env : B2Wire m g → B2SymWire m' k) (line : B2Gate m g) (val : B2SymWire m' k)
    (h : b2SimplifyGate env line = .elim val) :
    symHitsGate t val ≤ symHitsGate t (env line.left) + symHitsGate t (env line.right) := by
  unfold b2SimplifyGate at h
  cases h1 : env line.left with
  | const c₁ =>
      cases h2 : env line.right with
      | const c₂ => simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at h; subst h; simp [symHitsGate]
      | wire neg₂ w₂ =>
          simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at h; subst h
          have := symHitsGate_b2SymUnary_le t (fun b => line.op c₁ (xor neg₂ b)) w₂ neg₂; omega
  | wire neg₁ w₁ =>
      cases h2 : env line.right with
      | const c₂ =>
          simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at h; subst h
          have := symHitsGate_b2SymUnary_le t (fun a => line.op (xor neg₁ a) c₂) w₁ neg₁; omega
      | wire neg₂ w₂ =>
          simp only [h1, h2] at h
          split_ifs at h with hweq hdep2 hdep1
          · injection h with hv; subst hv
            have := symHitsGate_b2SymUnary_le t (fun a => line.op.flipInputs neg₁ neg₂ a a) w₁ neg₁; omega
          · injection h with hv; subst hv
            have := symHitsGate_b2SymUnary_le t (fun a => line.op.flipInputs neg₁ neg₂ a false) w₁ neg₁; omega
          · injection h with hv; subst hv
            have := symHitsGate_b2SymUnary_le t (fun b => line.op.flipInputs neg₁ neg₂ false b) w₂ neg₂; omega

private theorem symHitsGate_env_input_eq_zero {m m' : ℕ} (inMap : Fin m → B2SymWire m' 0) :
    ∀ {k : ℕ} (P₀ : B2Program m k) (ov : Fin k → Option Bool) (a : Fin m)
      (t : Fin (b2SimplifyProgramOv inMap ov P₀).size),
      symHitsGate t ((b2SimplifyProgramOv inMap ov P₀).env (.input a)) = 0
  | 0, .empty, _, _ => fun t => Fin.elim0 t
  | k' + 1, .gate pr ln, ov, a => by
      cases hO : ov (Fin.last k') with
      | some b =>
          rw [b2SimplifyProgramOv_gate_some inMap ov pr ln b hO]
          intro t; exact symHitsGate_env_input_eq_zero inMap pr (fun u => ov u.castSucc) a t
      | none =>
          cases hS : b2SimplifyGate (b2SimplifyProgramOv inMap (fun u => ov u.castSucc) pr).env ln with
          | elim val =>
              rw [b2SimplifyProgramOv_gate_elim inMap ov pr ln hO val hS]
              intro t; exact symHitsGate_env_input_eq_zero inMap pr (fun u => ov u.castSucc) a t
          | keep ln' =>
              rw [b2SimplifyProgramOv_gate_keep inMap ov pr ln hO ln' hS]
              intro t
              dsimp only
              simp only [b2WireLastCases_input]
              cases t using Fin.lastCases with
              | last =>
                  cases (b2SimplifyProgramOv inMap (fun u => ov u.castSucc) pr).env (.input a) with
                  | const _ => rfl
                  | wire _ ww =>
                      cases ww with
                      | input _ => rfl
                      | gate vv =>
                          simp only [B2SymWire.castSucc, B2Wire.castSucc, symHitsGate]
                          simp [Fin.castSucc_ne_last vv]
              | cast t' =>
                  rw [symHitsGate_castSucc]
                  exact symHitsGate_env_input_eq_zero inMap pr (fun u => ov u.castSucc) a t'

/-- Helper: if gate `M` is NOT eliminated by `b2SimplifyProgramOv`, it maps to `.wire false (.gate M')`,
and if `M`'s at-most-one consumer `B` (`Option (Fin g)`) is eliminated to `.const _` (with `outUses C.out (.gate M) = 0`),
then `M'` is 100% DEAD in `C' := C.simplifyWith lin' inMap gateOv` (`wireUseCount C' (.gate M') = 0`)! -/
theorem b2SimplifyProgramOv_dead_of_sole_consumer_const {m m' : ℕ}
    (inMap : Fin m → B2SymWire m' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program m g) (M : Fin g) (B : Option (Fin g)) (c_B : Bool),
      M ∉ (b2SimplifyProgramOv inMap gateOv P).eliminated →
      (∀ b_g, B = some b_g → (b2SimplifyProgramOv inMap gateOv P).env (.gate b_g) = .const c_B) →
      (∀ u : Fin g, some u ≠ B → (P.lines u).left ≠ .gate M ∧ (P.lines u).right ≠ .gate M) →
      ∃ M' : Fin (b2SimplifyProgramOv inMap gateOv P).size,
        (b2SimplifyProgramOv inMap gateOv P).env (.gate M) = .wire false (.gate M') ∧
        nlPortDeg (b2SimplifyProgramOv inMap gateOv P).program (.gate M') = 0 ∧
        ∀ u : Fin g, u ≠ M → symHitsGate M' ((b2SimplifyProgramOv inMap gateOv P).env (.gate u)) = 0
  | 0, _, .empty, M, _, _, _, _, _ => Fin.elim0 M
  | g + 1, gateOv, .gate prev line, M, B, c_B, hM_kept, hB_const, hsole => by
      set prevS := b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev with hprevS_def
      cases M using Fin.lastCases with
      | last =>
          cases hOv : gateOv (Fin.last g) with
          | some b =>
              rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line b hOv] at hM_kept
              exact absurd (Finset.mem_insert_self _ _) hM_kept
          | none =>
              cases hsg : b2SimplifyGate prevS.env line with
              | elim val =>
                  rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv val hsg] at hM_kept
                  exact absurd (Finset.mem_insert_self _ _) hM_kept
              | keep line' =>
                  rw [b2SimplifyProgramOv_gate_keep inMap gateOv prev line hOv line' hsg]
                  dsimp only
                  refine ⟨Fin.last prevS.size, by simp only [b2WireLastCases_gate_last]; rfl, ?_, ?_⟩
                  · rw [nlPortDeg_eq_zero_iff]
                    intro u
                    have hl := (prevS.program.gate line').lines_left_lt u
                    have hr := (prevS.program.gate line').lines_right_lt u
                    have hult : u.val < prevS.size + 1 := u.isLt
                    constructor <;> intro h
                    · rw [h] at hl; change prevS.size < u.val at hl; omega
                    · rw [h] at hr; change prevS.size < u.val at hr; omega
                  · intro u hne
                    cases u using Fin.lastCases with
                    | last => exact absurd rfl hne
                    | cast u' =>
                        simp only [b2WireLastCases_gate_castSucc]
                        cases prevS.env (.gate u') with
                        | const _ => rfl
                        | wire _ w =>
                            cases w with
                            | input _ => rfl
                            | gate v =>
                                simp only [B2SymWire.castSucc, B2Wire.castSucc, symHitsGate]
                                have hnv : v.castSucc ≠ Fin.last prevS.size := Fin.castSucc_ne_last v
                                simp [hnv]
      | cast M₀ =>
          have hM0_kept : M₀ ∉ prevS.eliminated := by
            intro hm
            apply hM_kept
            cases hOv : gateOv (Fin.last g) with
            | some b =>
                rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line b hOv]
                exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨M₀, hm, rfl⟩)
            | none =>
                cases hsg : b2SimplifyGate prevS.env line with
                | elim val =>
                    rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv val hsg]
                    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨M₀, hm, rfl⟩)
                | keep line' =>
                    rw [b2SimplifyProgramOv_gate_keep inMap gateOv prev line hOv line' hsg]
                    exact Finset.mem_map.mpr ⟨M₀, hm, rfl⟩
          have hprev_res : ∃ M₀' : Fin prevS.size,
              prevS.env (.gate M₀) = .wire false (.gate M₀') ∧
              nlPortDeg prevS.program (.gate M₀') = 0 ∧
              ∀ u : Fin g, u ≠ M₀ → symHitsGate M₀' (prevS.env (.gate u)) = 0 := by
            cases B with
            | none =>
                have hsole0 : ∀ u : Fin g, some u ≠ (none : Option (Fin g)) →
                    (prev.lines u).left ≠ .gate M₀ ∧ (prev.lines u).right ≠ .gate M₀ := by
                  intro u _
                  have h1 := hsole u.castSucc (by simp)
                  simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires] at h1
                  exact ⟨fun h => h1.1 (by rw [h]; rfl), fun h => h1.2 (by rw [h]; rfl)⟩
                exact b2SimplifyProgramOv_dead_of_sole_consumer_const inMap
                  (fun u => gateOv u.castSucc) prev M₀ none c_B hM0_kept (fun _ h => by cases h) hsole0
            | some b_g =>
                cases b_g using Fin.lastCases with
                | last =>
                    have hsole0 : ∀ u : Fin g, some u ≠ (none : Option (Fin g)) →
                        (prev.lines u).left ≠ .gate M₀ ∧ (prev.lines u).right ≠ .gate M₀ := by
                      intro u _
                      have h1 := hsole u.castSucc (by intro h; injection h with h'; exact Fin.castSucc_ne_last u h')
                      simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires] at h1
                      exact ⟨fun h => h1.1 (by rw [h]; rfl), fun h => h1.2 (by rw [h]; rfl)⟩
                    exact b2SimplifyProgramOv_dead_of_sole_consumer_const inMap
                      (fun u => gateOv u.castSucc) prev M₀ none c_B hM0_kept (fun _ h => by cases h) hsole0
                | cast B₀ =>
                    have hB0_c : ∀ b₀, some B₀ = some b₀ → prevS.env (.gate b₀) = .const c_B := by
                      intro b₀ hb; injection hb with hb'; subst hb'
                      exact (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line (.gate B₀) c_B).mp
                        (hB_const B₀.castSucc rfl)
                    have hsole0 : ∀ u : Fin g, some u ≠ some B₀ →
                        (prev.lines u).left ≠ .gate M₀ ∧ (prev.lines u).right ≠ .gate M₀ := by
                      intro u hne
                      have h1 := hsole u.castSucc (fun h => hne (by
                        injection h with h'; exact congrArg some (Fin.castSucc_injective g h')))
                      simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires] at h1
                      exact ⟨fun h => h1.1 (by rw [h]; rfl), fun h => h1.2 (by rw [h]; rfl)⟩
                    exact b2SimplifyProgramOv_dead_of_sole_consumer_const inMap
                      (fun u => gateOv u.castSucc) prev M₀ (some B₀) c_B hM0_kept hB0_c hsole0
          obtain ⟨M₀', hM0_env, hM0_deg0, hM0_other⟩ := hprev_res
          have hM0_hits_arg : ∀ w : B2Wire m g, w ≠ .gate M₀ → symHitsGate M₀' (prevS.env w) = 0 := by
            intro w hw
            cases w with
            | input a => exact symHitsGate_env_input_eq_zero inMap prev (fun u => gateOv u.castSucc) a M₀'
            | gate v => exact hM0_other v (fun h => hw (congrArg B2Wire.gate h))
          cases hOv : gateOv (Fin.last g) with
          | some b =>
              rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line b hOv]
              dsimp only
              refine ⟨M₀', by simpa [hprevS_def] using hM0_env, hM0_deg0, fun u hne => ?_⟩
              cases u using Fin.lastCases with
              | last => simp [symHitsGate]
              | cast u' =>
                  simp only [b2WireLastCases_gate_castSucc]
                  exact hM0_other u' (fun h => hne (congrArg Fin.castSucc h))
          | none =>
              cases hsg : b2SimplifyGate prevS.env line with
              | elim val =>
                  rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv val hsg]
                  dsimp only
                  refine ⟨M₀', by simpa [hprevS_def] using hM0_env, hM0_deg0, fun u hne => ?_⟩
                  cases u using Fin.lastCases with
                  | last =>
                      simp only [b2WireLastCases_gate_last]
                      by_cases hBl : B = some (Fin.last g)
                      · have hBc := hB_const (Fin.last g) hBl
                        rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv val hsg] at hBc
                        simp only [b2WireLastCases_gate_last] at hBc
                        rw [hBc]; rfl
                      · have hnot_line := hsole (Fin.last g) (Ne.symm hBl)
                        simp only [B2Program.lines_gate_last, B2Gate.mapWires] at hnot_line
                        have hl_ne : line.left ≠ .gate M₀ := fun h => hnot_line.1 (by rw [h]; rfl)
                        have hr_ne : line.right ≠ .gate M₀ := fun h => hnot_line.2 (by rw [h]; rfl)
                        have hle := symHitsGate_b2SimplifyGate_elim_le M₀' prevS.env line val hsg
                        rw [hM0_hits_arg _ hl_ne, hM0_hits_arg _ hr_ne] at hle; omega
                  | cast u' =>
                      simp only [b2WireLastCases_gate_castSucc]
                      exact hM0_other u' (fun h => hne (congrArg Fin.castSucc h))
              | keep line' =>
                  have hB_ne_last : some (Fin.last g) ≠ B := by
                    intro h
                    have hBc := hB_const (Fin.last g) h.symm
                    rw [b2SimplifyProgramOv_gate_keep inMap gateOv prev line hOv line' hsg] at hBc
                    simp at hBc
                  have hnot_line := hsole (Fin.last g) hB_ne_last
                  simp only [B2Program.lines_gate_last, B2Gate.mapWires] at hnot_line
                  have hl_ne : line.left ≠ .gate M₀ := fun h => hnot_line.1 (by rw [h]; rfl)
                  have hr_ne : line.right ≠ .gate M₀ := fun h => hnot_line.2 (by rw [h]; rfl)
                  have hline'_ne : line'.left ≠ .gate M₀' ∧ line'.right ≠ .gate M₀' := by
                    have hl0 := hM0_hits_arg _ hl_ne
                    have hr0 := hM0_hits_arg _ hr_ne
                    unfold b2SimplifyGate at hsg
                    cases he1 : prevS.env line.left with
                    | const _ => cases he2 : prevS.env line.right <;> simp [he1, he2] at hsg
                    | wire neg₁ w₁ =>
                        cases he2 : prevS.env line.right with
                        | const _ => simp [he1, he2] at hsg
                        | wire neg₂ w₂ =>
                            simp only [he1, he2] at hsg hl0 hr0
                            split_ifs at hsg
                            injection hsg with hlin_eq; subst hlin_eq
                            constructor
                            · intro h; change w₁ = .gate M₀' at h; subst h; simp [symHitsGate] at hl0
                            · intro h; change w₂ = .gate M₀' at h; subst h; simp [symHitsGate] at hr0
                  rw [b2SimplifyProgramOv_gate_keep inMap gateOv prev line hOv line' hsg]
                  dsimp only
                  refine ⟨M₀'.castSucc, ?_, ?_, ?_⟩
                  · simp only [b2WireLastCases_gate_castSucc]
                    change (prevS.env (.gate M₀)).castSucc = .wire false (.gate M₀'.castSucc)
                    rw [hM0_env]; rfl
                  · change nlPortDeg (prevS.program.gate line') (B2Wire.gate M₀').castSucc = 0
                    rw [nlPortDeg_gate]
                    simp only [hline'_ne.1, hline'_ne.2, ↓reduceIte, hM0_deg0]
                  · intro u hne
                    cases u using Fin.lastCases with
                    | last =>
                        simp only [b2WireLastCases_gate_last, symHitsGate]
                        change (if Fin.last prevS.size = M₀'.castSucc then 1 else 0) = 0
                        have hne' : Fin.last prevS.size ≠ M₀'.castSucc := (Fin.castSucc_ne_last M₀').symm
                        simp [hne']
                    | cast u' =>
                        simp only [b2WireLastCases_gate_castSucc, symHitsGate_castSucc]
                        exact hM0_other u' (fun h => hne (congrArg Fin.castSucc h))

/-! ### 4.2 Structural Lemmas on Normalized Circuits, Cascade Accounting, & Step Helpers -/

theorem b2SimplifyProgramOv_env_input_const {m m' : ℕ} (inMap : Fin m → B2SymWire m' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program m g) (a : Fin m) (c : Bool),
      inMap a = .const c → (b2SimplifyProgramOv inMap gateOv P).env (.input a) = .const c
  | 0, _, .empty, _, _, h => h
  | g + 1, gateOv, .gate prev line, a, c, h => by
      have ih := b2SimplifyProgramOv_env_input_const inMap (fun u => gateOv u.castSucc) prev a c h
      cases hOv : gateOv (Fin.last g) with
      | some b => rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line b hOv]; exact ih
      | none =>
          cases hsg : b2SimplifyGate (b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev).env line with
          | elim val => rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv val hsg]; exact ih
          | keep line' =>
              rw [b2SimplifyProgramOv_gate_keep inMap gateOv prev line hOv line' hsg]
              simp only [b2WireLastCases_input]
              rw [ih]; rfl

theorem b2SimplifyProgramOv_env_input_wire {m m' : ℕ} (inMap : Fin m → B2SymWire m' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program m g) (a : Fin m) (neg : Bool) (a' : Fin m'),
      inMap a = .wire neg (.input a') →
      (b2SimplifyProgramOv inMap gateOv P).env (.input a) = .wire neg (.input a')
  | 0, _, .empty, _, _, _, h => h
  | g + 1, gateOv, .gate prev line, a, neg, a', h => by
      have ih := b2SimplifyProgramOv_env_input_wire inMap (fun u => gateOv u.castSucc) prev a neg a' h
      cases hOv : gateOv (Fin.last g) with
      | some b => rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line b hOv]; exact ih
      | none =>
          cases hsg : b2SimplifyGate (b2SimplifyProgramOv inMap (fun u => gateOv u.castSucc) prev).env line with
          | elim val => rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv val hsg]; exact ih
          | keep line' =>
              rw [b2SimplifyProgramOv_gate_keep inMap gateOv prev line hOv line' hsg]
              simp only [b2WireLastCases_input]
              rw [ih]; rfl

theorem b2SimplifyProgramOv_mem_elim_of_ov {m m' : ℕ} (inMap : Fin m → B2SymWire m' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program m g) (u : Fin g) (c : Bool),
      gateOv u = some c →
      u ∈ (b2SimplifyProgramOv inMap gateOv P).eliminated ∧
      (b2SimplifyProgramOv inMap gateOv P).env (.gate u) = .const c
  | 0, _, .empty, u, _, _ => Fin.elim0 u
  | g + 1, gateOv, .gate prev line, u, c, h => by
      cases u using Fin.lastCases with
      | last =>
          rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line c h]
          exact ⟨Finset.mem_insert_self _ _, by simp⟩
      | cast u₀ =>
          have ⟨hm0, he0⟩ := b2SimplifyProgramOv_mem_elim_of_ov inMap (fun v => gateOv v.castSucc) prev u₀ c h
          cases hOv : gateOv (Fin.last g) with
          | some b =>
              rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line b hOv]
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u₀, hm0, rfl⟩), by simpa using he0⟩
          | none =>
              cases hsg : b2SimplifyGate (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env line with
              | elim val =>
                  rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv val hsg]
                  exact ⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u₀, hm0, rfl⟩), by simpa using he0⟩
              | keep line' =>
                  rw [b2SimplifyProgramOv_gate_keep inMap gateOv prev line hOv line' hsg]
                  exact ⟨Finset.mem_map.mpr ⟨u₀, hm0, rfl⟩, by simp [b2WireLastCases_gate_castSucc, he0, B2SymWire.castSucc]⟩

theorem b2SimplifyProgramOv_mem_elim_of_arg_const {m m' : ℕ} (inMap : Fin m → B2SymWire m' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program m g) (u : Fin g) (c : Bool),
      ((b2SimplifyProgramOv inMap gateOv P).env (P.lines u).left = .const c ∨
       (b2SimplifyProgramOv inMap gateOv P).env (P.lines u).right = .const c) →
      u ∈ (b2SimplifyProgramOv inMap gateOv P).eliminated
  | 0, _, .empty, u, _, _ => Fin.elim0 u
  | g + 1, gateOv, .gate prev line, u, c, harg => by
      set prevS := b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev
      cases u using Fin.lastCases with
      | last =>
          cases hOv : gateOv (Fin.last g) with
          | some b =>
              rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line b hOv]
              exact Finset.mem_insert_self _ _
          | none =>
              simp only [B2Program.lines_gate_last, B2Gate.mapWires] at harg
              have harg_prev : prevS.env line.left = .const c ∨ prevS.env line.right = .const c := by
                rcases harg with hl | hr
                · exact Or.inl ((b2SimplifyProgramOv_env_const_gate inMap gateOv prev line line.left c).mp hl)
                · exact Or.inr ((b2SimplifyProgramOv_env_const_gate inMap gateOv prev line line.right c).mp hr)
              have hex_elim : ∃ val, b2SimplifyGate prevS.env line = .elim val := by
                unfold b2SimplifyGate
                rcases harg_prev with hl | hr
                · rw [hl]; cases prevS.env line.right <;> exact ⟨_, rfl⟩
                · rw [hr]; cases prevS.env line.left <;> exact ⟨_, rfl⟩
              obtain ⟨val, hsg⟩ := hex_elim
              rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv val hsg]
              exact Finset.mem_insert_self _ _
      | cast u₀ =>
          simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires] at harg
          have harg0 : prevS.env (prev.lines u₀).left = .const c ∨ prevS.env (prev.lines u₀).right = .const c := by
            rcases harg with hl | hr
            · exact Or.inl ((b2SimplifyProgramOv_env_const_gate inMap gateOv prev line _ c).mp hl)
            · exact Or.inr ((b2SimplifyProgramOv_env_const_gate inMap gateOv prev line _ c).mp hr)
          have hm0 := b2SimplifyProgramOv_mem_elim_of_arg_const inMap (fun v => gateOv v.castSucc) prev u₀ c harg0
          cases hOv : gateOv (Fin.last g) with
          | some b =>
              rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line b hOv]
              exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u₀, hm0, rfl⟩)
          | none =>
              cases hsg : b2SimplifyGate prevS.env line with
              | elim val =>
                  rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv val hsg]
                  exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u₀, hm0, rfl⟩)
              | keep line' =>
                  rw [b2SimplifyProgramOv_gate_keep inMap gateOv prev line hOv line' hsg]
                  exact Finset.mem_map.mpr ⟨u₀, hm0, rfl⟩

theorem b2SimplifyProgramOv_env_const_of_both_const {m m' : ℕ} (inMap : Fin m → B2SymWire m' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program m g) (u : Fin g) (c₁ c₂ : Bool),
      (b2SimplifyProgramOv inMap gateOv P).env (P.lines u).left = .const c₁ →
      (b2SimplifyProgramOv inMap gateOv P).env (P.lines u).right = .const c₂ →
      u ∈ (b2SimplifyProgramOv inMap gateOv P).eliminated ∧
      ∃ c : Bool, (b2SimplifyProgramOv inMap gateOv P).env (.gate u) = .const c
  | 0, _, .empty, u, _, _, _, _ => Fin.elim0 u
  | g + 1, gateOv, .gate prev line, u, c₁, c₂, hl, hr => by
      set prevS := b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev
      cases u using Fin.lastCases with
      | last =>
          cases hOv : gateOv (Fin.last g) with
          | some b =>
              rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line b hOv]
              exact ⟨Finset.mem_insert_self _ _, b, by simp⟩
          | none =>
              simp only [B2Program.lines_gate_last, B2Gate.mapWires] at hl hr
              have hl' := (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line line.left c₁).mp hl
              have hr' := (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line line.right c₂).mp hr
              have hsg : b2SimplifyGate prevS.env line = .elim (.const (line.op c₁ c₂)) := by
                unfold b2SimplifyGate; rw [hl', hr']
              rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv _ hsg]
              exact ⟨Finset.mem_insert_self _ _, line.op c₁ c₂, by simp⟩
      | cast u₀ =>
          simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires] at hl hr
          have hl' := (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line _ c₁).mp hl
          have hr' := (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line _ c₂).mp hr
          obtain ⟨hm0, c, hc⟩ := b2SimplifyProgramOv_env_const_of_both_const inMap
            (fun v => gateOv v.castSucc) prev u₀ c₁ c₂ hl' hr'
          cases hOv : gateOv (Fin.last g) with
          | some b =>
              rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line b hOv]
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u₀, hm0, rfl⟩), c, by simpa using hc⟩
          | none =>
              cases hsg : b2SimplifyGate prevS.env line with
              | elim val =>
                  rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv val hsg]
                  exact ⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u₀, hm0, rfl⟩), c, by simpa using hc⟩
              | keep line' =>
                  rw [b2SimplifyProgramOv_gate_keep inMap gateOv prev line hOv line' hsg]
                  exact ⟨Finset.mem_map.mpr ⟨u₀, hm0, rfl⟩, c, by simp [b2WireLastCases_gate_castSucc, hc, B2SymWire.castSucc]⟩

theorem b2SimplifyProgramOv_env_const_of_left_ctrl {m m' : ℕ} (inMap : Fin m → B2SymWire m' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program m g) (u : Fin g) (a c : Bool),
      (b2SimplifyProgramOv inMap gateOv P).env (P.lines u).left = .const a →
      (∀ b : Bool, (P.lines u).op a b = c) →
      u ∈ (b2SimplifyProgramOv inMap gateOv P).eliminated ∧
      ∃ c' : Bool, (b2SimplifyProgramOv inMap gateOv P).env (.gate u) = .const c'
  | 0, _, .empty, u, _, _, _, _ => Fin.elim0 u
  | g + 1, gateOv, .gate prev line, u, a, c, hl, hctrl => by
      set prevS := b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev
      cases u using Fin.lastCases with
      | last =>
          cases hOv : gateOv (Fin.last g) with
          | some b =>
              rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line b hOv]
              exact ⟨Finset.mem_insert_self _ _, b, by simp⟩
          | none =>
              simp only [B2Program.lines_gate_last, B2Gate.mapWires] at hl hctrl
              have hl' := (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line line.left a).mp hl
              have hsg : b2SimplifyGate prevS.env line = .elim (.const c) := by
                unfold b2SimplifyGate; rw [hl']
                cases prevS.env line.right with
                | const c₂ => simp [hctrl c₂]
                | wire neg₂ w₂ => simp [b2SymUnary, hctrl]
              rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv _ hsg]
              exact ⟨Finset.mem_insert_self _ _, c, by simp⟩
      | cast u₀ =>
          simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires] at hl hctrl
          have hl' := (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line _ a).mp hl
          obtain ⟨hm0, c', hc'⟩ := b2SimplifyProgramOv_env_const_of_left_ctrl inMap
            (fun v => gateOv v.castSucc) prev u₀ a c hl' hctrl
          cases hOv : gateOv (Fin.last g) with
          | some b =>
              rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line b hOv]
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u₀, hm0, rfl⟩), c', by simpa using hc'⟩
          | none =>
              cases hsg : b2SimplifyGate prevS.env line with
              | elim val =>
                  rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv val hsg]
                  exact ⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u₀, hm0, rfl⟩), c', by simpa using hc'⟩
              | keep line' =>
                  rw [b2SimplifyProgramOv_gate_keep inMap gateOv prev line hOv line' hsg]
                  exact ⟨Finset.mem_map.mpr ⟨u₀, hm0, rfl⟩, c', by simp [b2WireLastCases_gate_castSucc, hc', B2SymWire.castSucc]⟩

theorem b2SimplifyProgramOv_env_const_of_right_ctrl {m m' : ℕ} (inMap : Fin m → B2SymWire m' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program m g) (u : Fin g) (b c : Bool),
      (b2SimplifyProgramOv inMap gateOv P).env (P.lines u).right = .const b →
      (∀ a : Bool, (P.lines u).op a b = c) →
      u ∈ (b2SimplifyProgramOv inMap gateOv P).eliminated ∧
      ∃ c' : Bool, (b2SimplifyProgramOv inMap gateOv P).env (.gate u) = .const c'
  | 0, _, .empty, u, _, _, _, _ => Fin.elim0 u
  | g + 1, gateOv, .gate prev line, u, b, c, hr, hctrl => by
      set prevS := b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev
      cases u using Fin.lastCases with
      | last =>
          cases hOv : gateOv (Fin.last g) with
          | some b₀ =>
              rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line b₀ hOv]
              exact ⟨Finset.mem_insert_self _ _, b₀, by simp⟩
          | none =>
              simp only [B2Program.lines_gate_last, B2Gate.mapWires] at hr hctrl
              have hr' := (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line line.right b).mp hr
              have hsg : b2SimplifyGate prevS.env line = .elim (.const c) := by
                unfold b2SimplifyGate; rw [hr']
                cases prevS.env line.left with
                | const c₁ => simp [hctrl c₁]
                | wire neg₁ w₁ => simp [b2SymUnary, hctrl]
              rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv _ hsg]
              exact ⟨Finset.mem_insert_self _ _, c, by simp⟩
      | cast u₀ =>
          simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires] at hr hctrl
          have hr' := (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line _ b).mp hr
          obtain ⟨hm0, c', hc'⟩ := b2SimplifyProgramOv_env_const_of_right_ctrl inMap
            (fun v => gateOv v.castSucc) prev u₀ b c hr' hctrl
          cases hOv : gateOv (Fin.last g) with
          | some b₀ =>
              rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line b₀ hOv]
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u₀, hm0, rfl⟩), c', by simpa using hc'⟩
          | none =>
              cases hsg : b2SimplifyGate prevS.env line with
              | elim val =>
                  rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv val hsg]
                  exact ⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u₀, hm0, rfl⟩), c', by simpa using hc'⟩
              | keep line' =>
                  rw [b2SimplifyProgramOv_gate_keep inMap gateOv prev line hOv line' hsg]
                  exact ⟨Finset.mem_map.mpr ⟨u₀, hm0, rfl⟩, c', by simp [b2WireLastCases_gate_castSucc, hc', B2SymWire.castSucc]⟩

/-- If gate `0` has `gateOv 0 = none`, essential op, and two inputs mapped to distinct input wires,
then gate `0` is KEPT (`0 ∉ S_ov.eliminated`)! -/
theorem b2SimplifyProgramOv_keep_gate_zero {m m' : ℕ} (inMap : Fin m → B2SymWire m' 0) :
    ∀ {g : ℕ} (gateOv : Fin (g + 1) → Option Bool) (P : B2Program m (g + 1))
      (a₁ a₂ : Fin m) (n₁ n₂ : Bool) (b₁ b₂ : Fin m'),
      gateOv ⟨0, Nat.succ_pos g⟩ = none →
      (P.lines ⟨0, Nat.succ_pos g⟩).left = .input a₁ →
      (P.lines ⟨0, Nat.succ_pos g⟩).right = .input a₂ →
      isEssentialB2Op (P.lines ⟨0, Nat.succ_pos g⟩).op = true →
      inMap a₁ = .wire n₁ (.input b₁) →
      inMap a₂ = .wire n₂ (.input b₂) →
      b₁ ≠ b₂ →
      (⟨0, Nat.succ_pos g⟩ : Fin (g + 1)) ∉ (b2SimplifyProgramOv inMap gateOv P).eliminated
  | 0, gateOv, .gate .empty line, a₁, a₂, n₁, n₂, b₁, b₂, hov, hl, hr, hess, hm1, hm2, hne => by
      have hlast : (⟨0, Nat.succ_pos 0⟩ : Fin 1) = Fin.last 0 := rfl
      rw [hlast] at hov hl hr hess ⊢
      simp only [B2Program.lines_gate_last, B2Gate.mapWires] at hl hr hess
      have hll : line.left = .input a₁ := B2Wire.castSucc_injective hl
      have hrr : line.right = .input a₂ := B2Wire.castSucc_injective hr
      have hsg : b2SimplifyGate (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) .empty).env line =
          .keep ⟨line.op.flipInputs n₁ n₂, .input b₁, .input b₂⟩ := by
        unfold b2SimplifyGate
        rw [hll, hrr,
            b2SimplifyProgramOv_env_input_wire inMap _ .empty a₁ n₁ b₁ hm1,
            b2SimplifyProgramOv_env_input_wire inMap _ .empty a₂ n₂ b₂ hm2]
        have hess' : isEssentialB2Op (line.op.flipInputs n₁ n₂) = true := by
          rw [isEssentialB2Op_flipInputs]; exact hess
        unfold isEssentialB2Op at hess'
        have hnd1 : ¬ (line.op.flipInputs n₁ n₂ false false = line.op.flipInputs n₁ n₂ false true ∧
            line.op.flipInputs n₁ n₂ true false = line.op.flipInputs n₁ n₂ true true) := by
          cases h1 : line.op.flipInputs n₁ n₂ false false <;>
          cases h2 : line.op.flipInputs n₁ n₂ false true <;>
          cases h3 : line.op.flipInputs n₁ n₂ true false <;>
          cases h4 : line.op.flipInputs n₁ n₂ true true <;> simp_all
        have hnd2 : ¬ (line.op.flipInputs n₁ n₂ false false = line.op.flipInputs n₁ n₂ true false ∧
            line.op.flipInputs n₁ n₂ false true = line.op.flipInputs n₁ n₂ true true) := by
          cases h1 : line.op.flipInputs n₁ n₂ false false <;>
          cases h2 : line.op.flipInputs n₁ n₂ false true <;>
          cases h3 : line.op.flipInputs n₁ n₂ true false <;>
          cases h4 : line.op.flipInputs n₁ n₂ true true <;> simp_all
        simp [hne, hnd1, hnd2]
      rw [b2SimplifyProgramOv_gate_keep inMap gateOv .empty line hov _ hsg]
      simp [b2SimplifyProgramOv]
  | g + 1, gateOv, .gate prev line, a₁, a₂, n₁, n₂, b₁, b₂, hov, hl, hr, hess, hm1, hm2, hne => by
      have h0c : (⟨0, Nat.succ_pos (g + 1)⟩ : Fin (g + 2)) = (⟨0, Nat.succ_pos g⟩ : Fin (g + 1)).castSucc := rfl
      rw [h0c] at hov hl hr hess ⊢
      simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires] at hl hr hess
      have hll : (prev.lines ⟨0, Nat.succ_pos g⟩).left = .input a₁ := B2Wire.castSucc_injective hl
      have hrr : (prev.lines ⟨0, Nat.succ_pos g⟩).right = .input a₂ := B2Wire.castSucc_injective hr
      have ih := b2SimplifyProgramOv_keep_gate_zero inMap (fun v => gateOv v.castSucc) prev
        a₁ a₂ n₁ n₂ b₁ b₂ hov hll hrr hess hm1 hm2 hne
      have hne_last : (⟨0, Nat.succ_pos g⟩ : Fin (g + 1)).castSucc ≠ Fin.last (g + 1) := Fin.castSucc_ne_last _
      cases hOv : gateOv (Fin.last (g + 1)) with
      | some b =>
          rw [b2SimplifyProgramOv_gate_some inMap gateOv prev line b hOv]
          simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply, hne_last, false_or]
          rintro ⟨u, hu, heq⟩; exact ih ((Fin.castSucc_injective (g + 1) heq) ▸ hu)
      | none =>
          cases hsg : b2SimplifyGate (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env line with
          | elim val =>
              rw [b2SimplifyProgramOv_gate_elim inMap gateOv prev line hOv val hsg]
              simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply, hne_last, false_or]
              rintro ⟨u, hu, heq⟩; exact ih ((Fin.castSucc_injective (g + 1) heq) ▸ hu)
          | keep line' =>
              rw [b2SimplifyProgramOv_gate_keep inMap gateOv prev line hOv line' hsg]
              simp only [Finset.mem_map, Fin.castSuccEmb_apply]
              rintro ⟨u, hu, heq⟩; exact ih ((Fin.castSucc_injective (g + 1) heq) ▸ hu)

theorem inDeg_simplifyWith_eq_zero_of_all_zero {n L' : ℕ} (C : LinPrefixB2Circuit n)
    (lin' : LinLayer n L') (inMap : Fin (n + C.linSize) → B2SymWire (n + L') 0)
    (gateOv : Fin C.nlSize → Option Bool) (y : Fin n)
    (hlin' : ∀ r : Fin L', .inl y ∉ (lin'.eqs r).wires)
    (hzero : ∀ a : Fin (n + C.linSize), symHits (Fin.castAdd L' y) (inMap a) = 0) :
    inDeg (C.simplifyWith lin' inMap gateOv) y = 0 := by
  have hno := b2SimplifyProgramOv_no_hits_of_zero_ports inMap (Fin.castAdd L' y) gateOv C.nl
    (fun a ha => by have := hzero a; omega)
  rw [inDeg_eq_zero_iff]
  refine ⟨(linDeg_eq_zero_iff _ y).mpr hlin', hno.1, ?_⟩
  change outUses (b2SymWireSubst (b2SimplifyProgramOv inMap gateOv C.nl).env C.out)
    (.input (Fin.castAdd L' y)) = 0
  apply outUses_b2SymWireSubst_eq_zero
  intro neg w _
  cases w with
  | gate u => exact hno.2 u
  | input a => rw [b2SimplifyProgramOv_symHits_input]; exact hzero a

theorem outUses_simplifyWith_eq_zero_of_hits_zero {n L' : ℕ} (C : LinPrefixB2Circuit n)
    (lin' : LinLayer n L') (inMap : Fin (n + C.linSize) → B2SymWire (n + L') 0)
    (gateOv : Fin C.nlSize → Option Bool) (t : Fin (n + L')) (s : Fin (n + C.linSize))
    (huniq_in : ∀ a : Fin (n + C.linSize), symHits t (inMap a) = 1 → a = s)
    (hout_s : outUses C.out (.input s) = 0)
    (hgates : ∀ u : Fin C.nlSize, outUses C.out (.gate u) = 0 ∨
      symHits t ((b2SimplifyProgramOv inMap gateOv C.nl).env (.gate u)) = 0) :
    outUses (C.simplifyWith lin' inMap gateOv).out (.input t) = 0 := by
  change outUses (b2SymWireSubst (b2SimplifyProgramOv inMap gateOv C.nl).env C.out) (.input t) = 0
  apply outUses_b2SymWireSubst_eq_zero
  intro neg w hw
  cases w with
  | gate u =>
      rcases hgates u with ho | hz
      · simp [outUses, hw] at ho
      · exact hz
  | input a =>
      rw [b2SimplifyProgramOv_symHits_input]
      by_contra hne
      have h1 : symHits t (inMap a) = 1 := by have := symHits_le_one t (inMap a); omega
      have has := huniq_in a h1; subst has
      simp [outUses, hw] at hout_s

/-- Standard forbidden set `stepForb C Q := I_1^{free}(C, Q) ∪ {i | inDeg C i = 0}`. -/
def stepForb {n S : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S) : Finset (Fin n) :=
  freeDeg1Inputs C Q ∪ Finset.univ.filter fun i : Fin n => inDeg C i = 0

theorem stepForb_linDeg_zero {n S : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
    (hN4 : ∀ z ∈ freeDeg1Inputs C Q, linDeg C z = 0) :
    ∀ i ∈ stepForb C Q, linDeg C i = 0 := by
  intro i hi
  rcases Finset.mem_union.mp hi with hf | hd
  · exact hN4 i hf
  · exact ((inDeg_eq_zero_iff C i).mp (Finset.mem_filter.mp hd).2).1

theorem dead_pres_of_stepForb {n S L' : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
    (lin' : LinLayer n L') (inMap : Fin (n + C.linSize) → B2SymWire (n + L') 0)
    (gateOv : Fin C.nlSize → Option Bool) (x_elim : Fin n)
    (hlin_elim : ∀ r : Fin L', .inl x_elim ∉ (lin'.eqs r).wires)
    (hlin_forb : ∀ i ∈ stepForb C Q, ∀ r : Fin L', .inl i ∉ (lin'.eqs r).wires)
    (hzero_elim : ∀ a : Fin (n + C.linSize), symHits (Fin.castAdd L' x_elim) (inMap a) = 0)
    (huniq_forb : ∀ i ∈ stepForb C Q, i ≠ x_elim →
      ∀ a : Fin (n + C.linSize), symHits (Fin.castAdd L' i) (inMap a) = 1 → a = Fin.castAdd C.linSize i) :
    (inDeg (C.simplifyWith lin' inMap gateOv) x_elim = 0) ∧
    (∀ y : Fin n, inDeg C y = 0 → inDeg (C.simplifyWith lin' inMap gateOv) y = 0) ∧
    (∀ y ∈ freeDeg1Inputs C Q, linDeg (C.simplifyWith lin' inMap gateOv) y ≤ linDeg C y) ∧
    (∀ y ∈ freeDeg1Inputs C Q, ∀ a : Fin (n + C.linSize),
      symHits (Fin.castAdd L' y) (inMap a) = 1 → a = Fin.castAdd C.linSize y) := by
  have hx_dead : inDeg (C.simplifyWith lin' inMap gateOv) x_elim = 0 :=
    inDeg_simplifyWith_eq_zero_of_all_zero C lin' inMap gateOv x_elim hlin_elim hzero_elim
  refine ⟨hx_dead, ?_, ?_, ?_⟩
  · intro y hy
    by_cases hyx : y = x_elim
    · rw [hyx]; exact hx_dead
    · have hyF : y ∈ stepForb C Q := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
      exact inDeg_simplifyWith_eq_zero C lin' inMap gateOv y hy
        ((linDeg_eq_zero_iff _ y).mpr (hlin_forb y hyF)) (huniq_forb y hyF hyx)
  · intro y hy
    have hyF : y ∈ stepForb C Q := Finset.mem_union_left _ hy
    rw [(linDeg_eq_zero_iff _ y).mpr (hlin_forb y hyF)]; omega
  · intro y hy a ha
    by_cases hyx : y = x_elim
    · rw [hyx] at ha; have := hzero_elim a; omega
    · exact huniq_forb y (Finset.mem_union_left _ hy) hyx a ha

/-- A gate `B` with `wireUseCount C (.gate B) = 1` whose sole consumer `D` is KEPT (`D ∉ S_ov.eliminated`)
never bumps any `y ∈ freeDeg1Inputs C Q`, so `B` satisfies `hGood_safe` (`B ∈ K_good (+5)`)! -/
theorem hGood_safe_of_sole_consumer_kept {n S L' : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (hN1c : ∀ u : Fin C.nlSize, (C.nl.lines u).left ≠ (C.nl.lines u).right)
    (hN4 : ∀ z ∈ freeDeg1Inputs C Q, linDeg C z = 0)
    (lin' : LinLayer n L') (inMap : Fin (n + C.linSize) → B2SymWire (n + L') 0)
    (gateOv : Fin C.nlSize → Option Bool)
    (hFree_lin : ∀ y ∈ freeDeg1Inputs C Q, linDeg (C.simplifyWith lin' inMap gateOv) y = 0)
    (hFree_inMap : ∀ y ∈ freeDeg1Inputs C Q, ∀ a : Fin (n + C.linSize),
      symHits (Fin.castAdd L' y) (inMap a) = 1 → a = Fin.castAdd C.linSize y)
    (B D : Fin C.nlSize)
    (hB_elim : B ∈ (b2SimplifyProgramOv inMap gateOv C.nl).eliminated)
    (hD_kept : D ∉ (b2SimplifyProgramOv inMap gateOv C.nl).eliminated)
    (hB_out0 : outUses C.out (.gate B) = 0)
    (hB_uniq : ∀ u : Fin C.nlSize,
      ((C.nl.lines u).left = .gate B ∨ (C.nl.lines u).right = .gate B) → u = D) :
    ∀ y ∈ freeDeg1Inputs C Q,
      2 ≤ inDeg (C.simplifyWith lin' inMap gateOv) y →
      symHits (Fin.castAdd L' y) ((b2SimplifyProgramOv inMap gateOv C.nl).env (.gate B)) = 1 →
      ((C.nl.lines B).left = .input (Fin.castAdd C.linSize y) ∨
       (C.nl.lines B).right = .input (Fin.castAdd C.linSize y)) → False := by
  intro y hy h2 _ hB_read
  have hdeg1 : inDeg C y = 1 := (Finset.mem_filter.mp hy).2.1
  have hlin0 : linDeg C y = 0 := hN4 y hy
  have hnl_ge1 : 1 ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize y)) := by
    have hle : (if (C.nl.lines B).left = .input (Fin.castAdd C.linSize y) then 1 else 0) +
        (if (C.nl.lines B).right = .input (Fin.castAdd C.linSize y) then 1 else 0) ≤
        nlPortDeg C.nl (.input (Fin.castAdd C.linSize y)) :=
      Finset.single_le_sum (f := fun u : Fin C.nlSize =>
        (if (C.nl.lines u).left = .input (Fin.castAdd C.linSize y) then 1 else 0) +
        (if (C.nl.lines u).right = .input (Fin.castAdd C.linSize y) then 1 else 0))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ B)
    rcases hB_read with hl | hr
    · simp [hl] at hle; omega
    · simp [hr] at hle; omega
  have hnl1 : nlPortDeg C.nl (.input (Fin.castAdd C.linSize y)) = 1 := by unfold inDeg at hdeg1; omega
  have hout0 : outUses C.out (.input (Fin.castAdd C.linSize y)) = 0 := by unfold inDeg at hdeg1; omega
  have hother : ∀ u : Fin C.nlSize, u ≠ B →
      ((C.nl.lines u).left = .input (Fin.castAdd C.linSize y) ∨
       (C.nl.lines u).right = .input (Fin.castAdd C.linSize y)) → False := by
    intro u hne hread
    have hsum : ((if (C.nl.lines B).left = .input (Fin.castAdd C.linSize y) then 1 else 0) +
        (if (C.nl.lines B).right = .input (Fin.castAdd C.linSize y) then 1 else 0)) +
        ((if (C.nl.lines u).left = .input (Fin.castAdd C.linSize y) then 1 else 0) +
        (if (C.nl.lines u).right = .input (Fin.castAdd C.linSize y) then 1 else 0)) ≤
        nlPortDeg C.nl (.input (Fin.castAdd C.linSize y)) := by
      have hpair : ({B, u} : Finset (Fin C.nlSize)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun v : Fin C.nlSize =>
          (if (C.nl.lines v).left = .input (Fin.castAdd C.linSize y) then 1 else 0) +
          (if (C.nl.lines v).right = .input (Fin.castAdd C.linSize y) then 1 else 0))
        hpair (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair hne.symm] at hle; exact hle
    rcases hB_read with hlB | hrB
    · rcases hread with hlu | hru
      · simp [hlB, hlu] at hsum; omega
      · simp [hlB, hru] at hsum; omega
    · rcases hread with hlu | hru
      · simp [hrB, hlu] at hsum; omega
      · simp [hrB, hru] at hsum; omega
  have ⟨hne_zero, hnl'_le1⟩ := b2SimplifyProgramOv_sole_consumer_kept inMap gateOv C.nl
    (Fin.castAdd L' y) (Fin.castAdd C.linSize y) (hFree_inMap y hy) B D hB_elim hD_kept
    (fun u hne hr => absurd hr (hother u hne)) hB_uniq (hN1c D)
  have hout'_0 : outUses (C.simplifyWith lin' inMap gateOv).out (.input (Fin.castAdd L' y)) = 0 :=
    outUses_simplifyWith_eq_zero_of_hits_zero C lin' inMap gateOv
      (Fin.castAdd L' y) (Fin.castAdd C.linSize y) (hFree_inMap y hy) hout0
      (fun u => if hu : u = B then Or.inl (hu ▸ hB_out0) else Or.inr (hne_zero u hu))
  have hlin'_0 : linDeg (C.simplifyWith lin' inMap gateOv) y = 0 := hFree_lin y hy
  unfold inDeg at h2
  change linDeg (C.simplifyWith lin' inMap gateOv) y +
    nlPortDeg (b2SimplifyProgramOv inMap gateOv C.nl).program (.input (Fin.castAdd L' y)) +
    outUses (C.simplifyWith lin' inMap gateOv).out (.input (Fin.castAdd L' y)) ≥ 2 at h2
  omega

/-- **Disperser Non-Constancy (`nonconst_of_quadDisperser`):**
Whenever `S + d ≤ n`, NO circuit computing `xor b (f x)` on `Q.variety` can have constant output! -/
theorem nonconst_of_quadDisperser {n S d : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (hS : S + d ≤ n)
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f n d) (b : Bool)
    (hcomp : ∀ x ∈ Q.variety, C.eval x = xor b (f x)) :
    ∀ c : Bool, C.out ≠ .const c := by
  intro c hout
  obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := hf.nonconst_on_triangular Q (by omega) (by omega)
  have h0 := hcomp x₀ hx₀
  have h1 := hcomp x₁ hx₁
  unfold LinPrefixB2Circuit.eval at h0 h1
  rw [hout] at h0 h1
  simp only [B2SymWire.eval] at h0 h1
  apply hne
  have heq : xor b (f x₀) = xor b (f x₁) := h0.symm.trans h1
  cases b <;> cases hfx0 : f x₀ <;> cases hfx1 : f x₁ <;> simp_all

/-- If a `ΔS = 1` simplification (`S + d < n`) sends wire `w` to `.const c`, then `outUses C.out w = 0`! -/
theorem outUses_eq_zero_of_const_env {n S d L' : ℕ} (C : LinPrefixB2Circuit n)
    (Q' : TriangularQuadSystem n (S + 1)) (hS : S + d < n)
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f n d) (b : Bool)
    (lin' : LinLayer n L') (inMap : Fin (n + C.linSize) → B2SymWire (n + L') 0)
    (gateOv : Fin C.nlSize → Option Bool)
    (hcomp' : ∀ x ∈ Q'.variety, (C.simplifyWith lin' inMap gateOv).eval x = xor b (f x))
    (w : B2Wire (n + C.linSize) C.nlSize) (c : Bool)
    (hconst : (b2SimplifyProgramOv inMap gateOv C.nl).env w = .const c) :
    outUses C.out w = 0 := by
  cases hout : C.out with
  | const _ => rfl
  | wire neg w₀ =>
      simp only [outUses]
      by_cases heq : w₀ = w
      · subst heq
        exfalso
        have hnc := nonconst_of_quadDisperser (C.simplifyWith lin' inMap gateOv) Q' (by omega) hf b hcomp'
          (xor neg c)
        apply hnc
        change b2SymWireSubst (b2SimplifyProgramOv inMap gateOv C.nl).env C.out = .const (xor neg c)
        rw [hout]; simp [b2SymWireSubst, hconst]
      · simp [heq]

/-- **Reader Count = Filtered Cardinality (`nlPortDeg_eq_card_readers`):**
Under `hN1c` (`left ≠ right`), every gate contributes at most `1` to `nlPortDeg P w`. -/
theorem nlPortDeg_eq_card_readers {m g : ℕ} (P : B2Program m g)
    (hN1c : ∀ u : Fin g, (P.lines u).left ≠ (P.lines u).right) (w : B2Wire m g) :
    nlPortDeg P w = (Finset.univ.filter fun u : Fin g => (P.lines u).left = w ∨ (P.lines u).right = w).card := by
  unfold nlPortDeg
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hl : (P.lines u).left = w
  · have hr : (P.lines u).right ≠ w := fun h => hN1c u (hl.trans h.symm)
    simp [hl, hr]
  · by_cases hr : (P.lines u).right = w
    · simp [hl, hr]
    · simp [hl, hr]

theorem exists_reader_of_nlPortDeg_ge_one {m g : ℕ} (P : B2Program m g)
    (w : B2Wire m g) (h1 : 1 ≤ nlPortDeg P w) :
    ∃ u : Fin g, (P.lines u).left = w ∨ (P.lines u).right = w := by
  by_contra hno
  push Not at hno
  have h0 : nlPortDeg P w = 0 := (nlPortDeg_eq_zero_iff P w).mpr hno
  omega

theorem unique_reader_of_nlPortDeg_eq_one {m g : ℕ} (P : B2Program m g)
    (w : B2Wire m g) (h1 : nlPortDeg P w = 1) (u₀ : Fin g)
    (hr₀ : (P.lines u₀).left = w ∨ (P.lines u₀).right = w) :
    ∀ u : Fin g, ((P.lines u).left = w ∨ (P.lines u).right = w) → u = u₀ := by
  intro u hr
  by_contra hne
  have hle : ((if (P.lines u₀).left = w then 1 else 0) + (if (P.lines u₀).right = w then 1 else 0)) +
      ((if (P.lines u).left = w then 1 else 0) + (if (P.lines u).right = w then 1 else 0)) ≤
      nlPortDeg P w := by
    have hsub : ({u₀, u} : Finset (Fin g)) ⊆ Finset.univ := Finset.subset_univ _
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun v : Fin g =>
        (if (P.lines v).left = w then 1 else 0) + (if (P.lines v).right = w then 1 else 0))
      hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (Ne.symm hne)] at h; exact h
  rcases hr₀ with hl₀ | hr₀'
  · rcases hr with hl | hr'
    · simp [hl₀, hl] at hle; omega
    · simp [hl₀, hr'] at hle; omega
  · rcases hr with hl | hr'
    · simp [hr₀', hl] at hle; omega
    · simp [hr₀', hr'] at hle; omega

theorem exists_two_readers_of_nlPortDeg_ge_two {m g : ℕ} (P : B2Program m g)
    (hN1c : ∀ u : Fin g, (P.lines u).left ≠ (P.lines u).right) (w : B2Wire m g)
    (h2 : 2 ≤ nlPortDeg P w) :
    ∃ u₁ u₂ : Fin g, u₁ ≠ u₂ ∧
      ((P.lines u₁).left = w ∨ (P.lines u₁).right = w) ∧
      ((P.lines u₂).left = w ∨ (P.lines u₂).right = w) := by
  rw [nlPortDeg_eq_card_readers P hN1c w] at h2
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide : 1 < 2) h2)
  exact ⟨u₁, u₂, hne, (Finset.mem_filter.mp hu₁).2, (Finset.mem_filter.mp hu₂).2⟩

theorem exists_other_reader_of_nlPortDeg_ge_two {m g : ℕ} (P : B2Program m g)
    (hN1c : ∀ u : Fin g, (P.lines u).left ≠ (P.lines u).right) (w : B2Wire m g)
    (h2 : 2 ≤ nlPortDeg P w) (u₀ : Fin g) :
    ∃ u₁ : Fin g, u₁ ≠ u₀ ∧ ((P.lines u₁).left = w ∨ (P.lines u₁).right = w) := by
  obtain ⟨a, b, hab, ha, hb⟩ := exists_two_readers_of_nlPortDeg_ge_two P hN1c w h2
  by_cases ha0 : a = u₀
  · exact ⟨b, fun h => hab (ha0.trans h.symm), hb⟩
  · exact ⟨a, ha0, ha⟩

theorem exists_two_other_readers_of_nlPortDeg_ge_three {m g : ℕ} (P : B2Program m g)
    (hN1c : ∀ u : Fin g, (P.lines u).left ≠ (P.lines u).right) (w : B2Wire m g)
    (h3 : 3 ≤ nlPortDeg P w) (u₀ : Fin g) :
    ∃ u₁ u₂ : Fin g, u₁ ≠ u₀ ∧ u₂ ≠ u₀ ∧ u₁ ≠ u₂ ∧
      ((P.lines u₁).left = w ∨ (P.lines u₁).right = w) ∧
      ((P.lines u₂).left = w ∨ (P.lines u₂).right = w) := by
  rw [nlPortDeg_eq_card_readers P hN1c w] at h3
  set R := Finset.univ.filter fun u : Fin g => (P.lines u).left = w ∨ (P.lines u).right = w
  have her : 2 ≤ (R.erase u₀).card := by
    have := Finset.card_erase_le (s := R) (a := u₀)
    by_cases hm : u₀ ∈ R
    · have := Finset.card_erase_add_one hm; omega
    · rw [Finset.erase_eq_of_notMem hm]; omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (R.erase u₀).card)
  have ⟨h1n, h1m⟩ := Finset.mem_erase.mp hu₁
  have ⟨h2n, h2m⟩ := Finset.mem_erase.mp hu₂
  exact ⟨u₁, u₂, h1n, h2n, hne, (Finset.mem_filter.mp h1m).2, (Finset.mem_filter.mp h2m).2⟩

theorem exists_three_readers_of_nlPortDeg_ge_three {m g : ℕ} (P : B2Program m g)
    (hN1c : ∀ u : Fin g, (P.lines u).left ≠ (P.lines u).right) (w : B2Wire m g)
    (h3 : 3 ≤ nlPortDeg P w) :
    ∃ u₁ u₂ u₃ : Fin g, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      ((P.lines u₁).left = w ∨ (P.lines u₁).right = w) ∧
      ((P.lines u₂).left = w ∨ (P.lines u₂).right = w) ∧
      ((P.lines u₃).left = w ∨ (P.lines u₃).right = w) := by
  obtain ⟨u₁, hr₁⟩ := exists_reader_of_nlPortDeg_ge_one P w (by omega)
  obtain ⟨u₂, u₃, h21, h31, h23, hr₂, hr₃⟩ := exists_two_other_readers_of_nlPortDeg_ge_three P hN1c w h3 u₁
  exact ⟨u₁, u₂, u₃, h21.symm, h31.symm, h23, hr₁, hr₂, hr₃⟩

/-- Whenever a `ΔS = 1` simplification makes `S_ov.env (.gate u) = .const c`, normalized `C`
ALWAYS has a consumer gate `v` (`u.val < v.val`, so `v ≠ u`) reading `.gate u` with `v ∈ S_ov.eliminated`! -/
theorem exists_consumer_of_const_env {n S d L' : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (hnorm : IsNormalizedN1N6 C Q)
    (Q' : TriangularQuadSystem n (S + 1)) (hS : S + d < n)
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f n d) (b : Bool)
    (lin' : LinLayer n L') (inMap : Fin (n + C.linSize) → B2SymWire (n + L') 0)
    (gateOv : Fin C.nlSize → Option Bool)
    (hcomp' : ∀ x ∈ Q'.variety, (C.simplifyWith lin' inMap gateOv).eval x = xor b (f x))
    (u : Fin C.nlSize) (c : Bool)
    (hconst : (b2SimplifyProgramOv inMap gateOv C.nl).env (.gate u) = .const c) :
    ∃ v : Fin C.nlSize, u.val < v.val ∧
      ((C.nl.lines v).left = .gate u ∨ (C.nl.lines v).right = .gate u) ∧
      v ∈ (b2SimplifyProgramOv inMap gateOv C.nl).eliminated := by
  have hout0 := outUses_eq_zero_of_const_env C Q' hS hf b lin' inMap gateOv hcomp' (.gate u) c hconst
  have huse := hnorm.hN1a u
  unfold wireUseCount at huse
  obtain ⟨v, hv⟩ := exists_reader_of_nlPortDeg_ge_one C.nl (.gate u) (by omega)
  have hlt : u.val < v.val := by
    rcases hv with hl | hr
    · have := C.nl.lines_left_lt v; rw [hl] at this; exact this
    · have := C.nl.lines_right_lt v; rw [hr] at this; exact this
  have helim : v ∈ (b2SimplifyProgramOv inMap gateOv C.nl).eliminated :=
    b2SimplifyProgramOv_mem_elim_of_arg_const inMap gateOv C.nl v c (by
      rcases hv with hl | hr <;> [exact Or.inl (by rw [hl, hconst]); exact Or.inr (by rw [hr, hconst])])
  exact ⟨v, hlt, hv, helim⟩

/-- Every normalized circuit computing an `(n, n, 2^d)`-quadratic disperser with `S < n - d`
has at least one nonlinear gate (`0 < C.nlSize`)! -/
theorem nlSize_pos_of_normalized {n S d : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (hnorm : IsNormalizedN1N6 C Q) (hS : S + d < n)
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f n d) (b : Bool)
    (hdead : ∀ i ∈ Q.elimSet, inDeg C i = 0)
    (hcomp : ∀ x ∈ Q.variety, C.eval x = xor b (f x)) :
    0 < C.nlSize := by
  by_contra h0
  have hnl0 : C.nlSize = 0 := by omega
  cases hout : C.out with
  | const c =>
      exact nonconst_of_quadDisperser C Q (by omega) hf b hcomp c hout
  | wire neg w =>
      cases w with
      | gate u => exact absurd u.isLt (by omega)
      | input a =>
          by_cases ha : a.val < n
          · let x₀ : Fin n := ⟨a.val, ha⟩
            have ha_eq : a = Fin.castAdd C.linSize x₀ := Fin.ext rfl
            have hdeg_pos : 0 < inDeg C x₀ := by
              unfold inDeg; rw [hout, ha_eq]; simp [outUses]
            have hx0_free : x₀ ∉ Q.elimSet := fun hm => by have := hdead x₀ hm; omega
            let Q' := Q.addConst x₀ hx0_free false
            obtain ⟨y₀, hy₀, y₁, hy₁, hne⟩ := hf.nonconst_on_triangular Q' (by omega) (by omega)
            have hval : ∀ y ∈ Q'.variety, xor b (f y) = neg := by
              intro y hy
              have ⟨hyQ, hyx⟩ := Q.variety_addConst_subset x₀ hx0_free false hy
              have hc := hcomp y hyQ
              unfold LinPrefixB2Circuit.eval at hc
              rw [hout, ha_eq] at hc
              simp only [B2SymWire.eval, B2Program.trace_input, linInputVec_castAdd, hyx, Bool.xor_false] at hc
              exact hc.symm
            have e0 := hval y₀ hy₀; have e1 := hval y₁ hy₁
            apply hne
            have heq : xor b (f y₀) = xor b (f y₁) := e0.trans e1.symm
            cases b <;> cases h0 : f y₀ <;> cases h1 : f y₁ <;> simp_all
          · let g₀ : Fin C.linSize := ⟨a.val - n, by have := a.isLt; omega⟩
            have ha_eq : a = Fin.natAdd n g₀ := Fin.ext (by simp [g₀]; omega)
            obtain ⟨x_p, Q', _, _, _, _, _, _, _, hQ'_var, _⟩ :=
              build_aff_step C Q hdead hnorm.hN4 hnorm.hN1d g₀ (hnorm.hN1e g₀) false ∅
                (fun _ h => by cases h) none (fun _ _ h => by cases h)
            obtain ⟨y₀, hy₀, y₁, hy₁, hne⟩ := hf.nonconst_on_triangular Q' (by omega) (by omega)
            have hval : ∀ y ∈ Q'.variety, xor b (f y) = neg := by
              intro y hy
              have ⟨hyQ, hyg⟩ := hQ'_var y hy
              have hc := hcomp y hyQ
              unfold LinPrefixB2Circuit.eval at hc
              rw [hout, ha_eq] at hc
              simp only [B2SymWire.eval, B2Program.trace_input, linInputVec_natAdd, hyg, Bool.xor_false] at hc
              exact hc.symm
            have e0 := hval y₀ hy₀; have e1 := hval y₁ hy₁
            apply hne
            have heq : xor b (f y₀) = xor b (f y₁) := e0.trans e1.symm
            cases b <;> cases h0 : f y₀ <;> cases h1 : f y₁ <;> simp_all

/-- Topological gate `0` in a normalized circuit reads two DISTINCT input wires (`Fin (n + C.linSize)`)
and has an `AND`-type operation (`isAndTypeB2Op = true`)! -/
theorem minimal_gate_zero_props {n S : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (hnorm : IsNormalizedN1N6 C Q) (hpos : 0 < C.nlSize) :
    let M : Fin C.nlSize := ⟨0, hpos⟩
    ∃ a₁ a₂ : Fin (n + C.linSize),
      (C.nl.lines M).left = .input a₁ ∧ (C.nl.lines M).right = .input a₂ ∧
      a₁ ≠ a₂ ∧ isAndTypeB2Op (C.nl.lines M).op = true := by
  let M : Fin C.nlSize := ⟨0, hpos⟩
  have hl_in : ∃ a₁, (C.nl.lines M).left = .input a₁ := by
    cases h : (C.nl.lines M).left with
    | input a₁ => exact ⟨a₁, rfl⟩
    | gate u => have := C.nl.lines_left_lt M; rw [h] at this; exact absurd this (Nat.not_lt_zero _)
  have hr_in : ∃ a₂, (C.nl.lines M).right = .input a₂ := by
    cases h : (C.nl.lines M).right with
    | input a₂ => exact ⟨a₂, rfl⟩
    | gate u => have := C.nl.lines_right_lt M; rw [h] at this; exact absurd this (Nat.not_lt_zero _)
  obtain ⟨a₁, hl⟩ := hl_in
  obtain ⟨a₂, hr⟩ := hr_in
  have ⟨hne_w, hess⟩ := hnorm.hN1c M
  have hne : a₁ ≠ a₂ := fun h => hne_w (by rw [hl, hr, h])
  have hand : isAndTypeB2Op (C.nl.lines M).op = true := by
    rcases (isEssentialB2Op_iff_linear_or_andType _).mp hess with hlin | hand
    · exact absurd (hnorm.hN0 M hlin a₁ a₂ hl hr) id
    · exact hand
  exact ⟨a₁, a₂, hl, hr, hne, hand⟩

/-- Two distinct internal linear wires `g₁ ≠ g₂` both having `linEqCount = 1` CANNOT share the same unique equation! -/
theorem linLayer_unique_rows_of_deg1 {n : ℕ} (C : LinPrefixB2Circuit n)
    (g₁ g₂ r₁ r₂ : Fin C.linSize) (hne : g₁ ≠ g₂)
    (hc1 : linEqCount C g₁ = 1) (hr1 : .inr g₁ ∈ (C.lin.eqs r₁).wires)
    (hc2 : linEqCount C g₂ = 1) (hr2 : .inr g₂ ∈ (C.lin.eqs r₂).wires) :
    r₁ ≠ r₂ := by
  intro heq; subst heq
  have huniq1 : ∀ r : Fin C.linSize, r ≠ r₁ → .inr g₁ ∉ (C.lin.eqs r).wires := by
    intro r hr hm
    have hsub : ({r₁, r} : Finset (Fin C.linSize)) ⊆
        Finset.univ.filter (fun r' => .inr g₁ ∈ (C.lin.eqs r').wires) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair hr.symm] at h2; change 2 ≤ linEqCount C g₁ at h2; omega
  have huniq2 : ∀ r : Fin C.linSize, r ≠ r₁ → .inr g₂ ∉ (C.lin.eqs r).wires := by
    intro r hr hm
    have hsub : ({r₁, r} : Finset (Fin C.linSize)) ⊆
        Finset.univ.filter (fun r' => .inr g₂ ∈ (C.lin.eqs r').wires) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair hr.symm] at h2; change 2 ≤ linEqCount C g₂ at h2; omega
  let g₀ := C.lin.eval (fun _ => false)
  let g' : Fin C.linSize → Bool := fun u => if u = g₁ ∨ u = g₂ then !(g₀ u) else g₀ u
  have hg'_eq : g' = g₀ := by
    apply C.lin.eval_unique
    intro r
    have h0 := C.lin.eval_holds (fun _ => false) r
    unfold LinEq.holds LinEq.evalZ2 at h0 ⊢
    by_cases hrr1 : r = r₁
    · subst hrr1
      have hdiff : (∑ w ∈ (C.lin.eqs r).wires, boolToZ2 (Sum.elim (fun _ => false) g' w)) =
          (∑ w ∈ (C.lin.eqs r).wires, boolToZ2 (Sum.elim (fun _ => false) g₀ w)) := by
        have hmem2 : .inr g₂ ∈ (C.lin.eqs r).wires.erase (.inr g₁) :=
          Finset.mem_erase.mpr ⟨fun h => hne (Sum.inr.inj h).symm, hr2⟩
        rw [← Finset.add_sum_erase _ _ hr1, ← Finset.add_sum_erase _ _ hmem2]
        rw [← Finset.add_sum_erase (C.lin.eqs r).wires (fun w => boolToZ2 (Sum.elim (fun _ => false) g₀ w)) hr1,
            ← Finset.add_sum_erase ((C.lin.eqs r).wires.erase (.inr g₁))
              (fun w => boolToZ2 (Sum.elim (fun _ => false) g₀ w)) hmem2]
        have hrest : (∑ w ∈ ((C.lin.eqs r).wires.erase (.inr g₁)).erase (.inr g₂),
            boolToZ2 (Sum.elim (fun _ => false) g' w)) =
            ∑ w ∈ ((C.lin.eqs r).wires.erase (.inr g₁)).erase (.inr g₂),
            boolToZ2 (Sum.elim (fun _ => false) g₀ w) := by
          refine Finset.sum_congr rfl fun w hw => ?_
          have ⟨h2, h1'⟩ := Finset.mem_erase.mp hw
          have ⟨h1, _⟩ := Finset.mem_erase.mp h1'
          cases w with
          | inl _ => rfl
          | inr u =>
              have hu1 : u ≠ g₁ := fun h => h1 (by rw [h])
              have hu2 : u ≠ g₂ := fun h => h2 (by rw [h])
              simp [g', hu1, hu2]
        rw [hrest]
        have hflip : ∀ b : Bool, boolToZ2 (!b) = boolToZ2 b + 1 := fun b => by cases b <;> decide
        simp only [Sum.elim_inr, g', true_or, or_true, ↓reduceIte, hflip]
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        calc (boolToZ2 (g₀ g₁) + 1) + ((boolToZ2 (g₀ g₂) + 1) +
                ∑ w ∈ ((C.lin.eqs r).wires.erase (.inr g₁)).erase (.inr g₂),
                  boolToZ2 (Sum.elim (fun _ => false) g₀ w))
            = (boolToZ2 (g₀ g₁) + (boolToZ2 (g₀ g₂) +
                ∑ w ∈ ((C.lin.eqs r).wires.erase (.inr g₁)).erase (.inr g₂),
                  boolToZ2 (Sum.elim (fun _ => false) g₀ w))) + ((1 : ZMod 2) + 1) := by ring
          _ = _ := by rw [h11, add_zero]
      rw [hdiff]; exact h0
    · rw [← h0]; congr 1
      refine Finset.sum_congr rfl fun w hw => ?_
      cases w with
      | inl _ => rfl
      | inr u =>
          have hu1 : u ≠ g₁ := fun h => huniq1 r hrr1 (h ▸ hw)
          have hu2 : u ≠ g₂ := fun h => huniq2 r hrr1 (h ▸ hw)
          simp [g', g₀, hu1, hu2]
  have hbad := congrFun hg'_eq g₁
  simp [g'] at hbad

/-- **Cascade Accounting Helper 1 (`gate_gain_13_of_const_M_and_reader`):**
If `S_ov.env (.gate M) = .const c_M` AND another gate `H ≠ M` reads a wire `w_H ≠ .gate M` with
`S_ov.env w_H = .const c_H`, then there exist disjoint `(K_good, K_other)` of eliminated gates
(with EVERY `u ∈ K_good` having `∃ c, S_ov.env (.gate u) = .const c`) achieving
**`13 ≤ 5 * K_good.card + 4 * K_other.card`**! -/
theorem gate_gain_13_of_const_M_and_reader {n S d L' : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (hnorm : IsNormalizedN1N6 C Q)
    (Q' : TriangularQuadSystem n (S + 1)) (hS : S + d < n)
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f n d) (b : Bool)
    (lin' : LinLayer n L') (inMap : Fin (n + C.linSize) → B2SymWire (n + L') 0)
    (gateOv : Fin C.nlSize → Option Bool)
    (hcomp' : ∀ x ∈ Q'.variety, (C.simplifyWith lin' inMap gateOv).eval x = xor b (f x))
    (M H : Fin C.nlSize) (hHM : H ≠ M) (c_M : Bool)
    (hM_elim : M ∈ (b2SimplifyProgramOv inMap gateOv C.nl).eliminated)
    (hM_const : (b2SimplifyProgramOv inMap gateOv C.nl).env (.gate M) = .const c_M)
    (w_H : B2Wire (n + C.linSize) C.nlSize) (hw_ne : w_H ≠ .gate M) (c_H : Bool)
    (hw_const : (b2SimplifyProgramOv inMap gateOv C.nl).env w_H = .const c_H)
    (hH_reads : (C.nl.lines H).left = w_H ∨ (C.nl.lines H).right = w_H) :
    ∃ K_good K_other : Finset (Fin C.nlSize),
      K_good ⊆ (b2SimplifyProgramOv inMap gateOv C.nl).eliminated ∧
      K_other ⊆ (b2SimplifyProgramOv inMap gateOv C.nl).eliminated ∧
      Disjoint K_good K_other ∧
      (∀ u ∈ K_good, ∃ c : Bool, (b2SimplifyProgramOv inMap gateOv C.nl).env (.gate u) = .const c) ∧
      13 ≤ 5 * K_good.card + 4 * K_other.card := by
  set S_ov := b2SimplifyProgramOv inMap gateOv C.nl
  obtain ⟨B, hMB_lt, hB_reads, hB_elim⟩ :=
    exists_consumer_of_const_env C Q hnorm Q' hS hf b lin' inMap gateOv hcomp' M c_M hM_const
  have hBM : B ≠ M := fun h => by rw [h] at hMB_lt; omega
  have hH_elim : H ∈ S_ov.eliminated :=
    b2SimplifyProgramOv_mem_elim_of_arg_const inMap gateOv C.nl H c_H (by
      rcases hH_reads with hl | hr <;> [exact Or.inl (by rw [hl, hw_const]); exact Or.inr (by rw [hr, hw_const])])
  by_cases hHB : H = B
  · subst hHB
    have ⟨_, c_B, hB_const⟩ : H ∈ S_ov.eliminated ∧ ∃ c_B, S_ov.env (.gate H) = .const c_B := by
      rcases hB_reads with hBl | hBr <;> rcases hH_reads with hHl | hHr
      · exact absurd (hHl.symm.trans hBl) hw_ne
      · exact b2SimplifyProgramOv_env_const_of_both_const inMap gateOv C.nl H c_M c_H
          (by rw [hBl, hM_const]) (by rw [hHr, hw_const])
      · exact b2SimplifyProgramOv_env_const_of_both_const inMap gateOv C.nl H c_H c_M
          (by rw [hHl, hw_const]) (by rw [hBr, hM_const])
      · exact absurd (hHr.symm.trans hBr) hw_ne
    obtain ⟨D, hHD_lt, _, hD_elim⟩ :=
      exists_consumer_of_const_env C Q hnorm Q' hS hf b lin' inMap gateOv hcomp' H c_B hB_const
    have hDM : D ≠ M := fun h => by rw [h] at hHD_lt; omega
    have hDH : D ≠ H := fun h => by rw [h] at hHD_lt; omega
    refine ⟨{M, H}, {D}, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    · exact Finset.singleton_subset_iff.mpr hD_elim
    · rw [Finset.disjoint_singleton_right]; simp [hDM, hDH]
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact ⟨c_M, hM_const⟩
      · exact ⟨c_B, hB_const⟩
    · rw [Finset.card_pair hHM.symm, Finset.card_singleton]; omega
  · refine ⟨{M}, {B, H}, Finset.singleton_subset_iff.mpr hM_elim, ?_, ?_, ?_, ?_⟩
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    · rw [Finset.disjoint_singleton_left]; simp [hBM.symm, hHM.symm]
    · intro u hu; rw [Finset.mem_singleton.mp hu]; exact ⟨c_M, hM_const⟩
    · rw [Finset.card_singleton, Finset.card_pair (Ne.symm hHB)]

/-- **Cascade Accounting Helper 2a (`gate_gain_17_of_const_M_and_two_readers`):**
If `S_ov.env (.gate M) = .const c_M` AND TWO distinct gates `H₁ ≠ H₂` (both `≠ M`) read an input
wire `.input a` with `S_ov.env (.input a) = .const c_a`, then `17 ≤ 5 * K_good.card + 4 * K_other.card`! -/
theorem gate_gain_17_of_const_M_and_two_readers {n S d L' : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (hnorm : IsNormalizedN1N6 C Q)
    (Q' : TriangularQuadSystem n (S + 1)) (hS : S + d < n)
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f n d) (b : Bool)
    (lin' : LinLayer n L') (inMap : Fin (n + C.linSize) → B2SymWire (n + L') 0)
    (gateOv : Fin C.nlSize → Option Bool)
    (hcomp' : ∀ x ∈ Q'.variety, (C.simplifyWith lin' inMap gateOv).eval x = xor b (f x))
    (M H₁ H₂ : Fin C.nlSize) (h1M : H₁ ≠ M) (h2M : H₂ ≠ M) (h12 : H₁ ≠ H₂)
    (c_M : Bool) (hM_elim : M ∈ (b2SimplifyProgramOv inMap gateOv C.nl).eliminated)
    (hM_const : (b2SimplifyProgramOv inMap gateOv C.nl).env (.gate M) = .const c_M)
    (a : Fin (n + C.linSize)) (c_a : Bool)
    (ha_const : (b2SimplifyProgramOv inMap gateOv C.nl).env (.input a) = .const c_a)
    (hH1_reads : (C.nl.lines H₁).left = .input a ∨ (C.nl.lines H₁).right = .input a)
    (hH2_reads : (C.nl.lines H₂).left = .input a ∨ (C.nl.lines H₂).right = .input a) :
    ∃ K_good K_other : Finset (Fin C.nlSize),
      K_good ⊆ (b2SimplifyProgramOv inMap gateOv C.nl).eliminated ∧
      K_other ⊆ (b2SimplifyProgramOv inMap gateOv C.nl).eliminated ∧
      Disjoint K_good K_other ∧
      (∀ u ∈ K_good, ∃ c : Bool, (b2SimplifyProgramOv inMap gateOv C.nl).env (.gate u) = .const c) ∧
      17 ≤ 5 * K_good.card + 4 * K_other.card := by
  set S_ov := b2SimplifyProgramOv inMap gateOv C.nl
  obtain ⟨B, hMB_lt, hB_reads, hB_elim⟩ :=
    exists_consumer_of_const_env C Q hnorm Q' hS hf b lin' inMap gateOv hcomp' M c_M hM_const
  have hBM : B ≠ M := fun h => by rw [h] at hMB_lt; omega
  have hH1_elim : H₁ ∈ S_ov.eliminated :=
    b2SimplifyProgramOv_mem_elim_of_arg_const inMap gateOv C.nl H₁ c_a (by
      rcases hH1_reads with hl | hr <;> [exact Or.inl (by rw [hl, ha_const]); exact Or.inr (by rw [hr, ha_const])])
  have hH2_elim : H₂ ∈ S_ov.eliminated :=
    b2SimplifyProgramOv_mem_elim_of_arg_const inMap gateOv C.nl H₂ c_a (by
      rcases hH2_reads with hl | hr <;> [exact Or.inl (by rw [hl, ha_const]); exact Or.inr (by rw [hr, ha_const])])
  have hit_case : ∀ (H_hit H_oth : Fin C.nlSize),
      H_hit = B → H_oth ≠ M → H_hit ≠ H_oth →
      ((C.nl.lines H_hit).left = .input a ∨ (C.nl.lines H_hit).right = .input a) →
      ((C.nl.lines H_oth).left = .input a ∨ (C.nl.lines H_oth).right = .input a) →
      H_oth ∈ S_ov.eliminated →
      ∃ K_good K_other : Finset (Fin C.nlSize),
        K_good ⊆ S_ov.eliminated ∧ K_other ⊆ S_ov.eliminated ∧ Disjoint K_good K_other ∧
        (∀ u ∈ K_good, ∃ c : Bool, S_ov.env (.gate u) = .const c) ∧
        17 ≤ 5 * K_good.card + 4 * K_other.card := by
    intro H_hit H_oth hhit hothM hne hhit_r hoth_r hoth_elim
    subst hhit
    have ⟨_, c_B, hB_const⟩ : H_hit ∈ S_ov.eliminated ∧ ∃ c_B, S_ov.env (.gate H_hit) = .const c_B := by
      rcases hB_reads with hBl | hBr <;> rcases hhit_r with hHl | hHr
      · exact absurd (hHl.symm.trans hBl) (by simp)
      · exact b2SimplifyProgramOv_env_const_of_both_const inMap gateOv C.nl H_hit c_M c_a
          (by rw [hBl, hM_const]) (by rw [hHr, ha_const])
      · exact b2SimplifyProgramOv_env_const_of_both_const inMap gateOv C.nl H_hit c_a c_M
          (by rw [hHl, ha_const]) (by rw [hBr, hM_const])
      · exact absurd (hHr.symm.trans hBr) (by simp)
    obtain ⟨D, hBD_lt, hD_reads, hD_elim⟩ :=
      exists_consumer_of_const_env C Q hnorm Q' hS hf b lin' inMap gateOv hcomp' H_hit c_B hB_const
    have hDM : D ≠ M := fun h => by rw [h] at hBD_lt; omega
    have hDB : D ≠ H_hit := fun h => by rw [h] at hBD_lt; omega
    by_cases hDoth : D = H_oth
    · subst hDoth
      have ⟨_, c_D, hD_const⟩ : D ∈ S_ov.eliminated ∧ ∃ c_D, S_ov.env (.gate D) = .const c_D := by
        rcases hD_reads with hDl | hDr <;> rcases hoth_r with hOl | hOr
        · exact absurd (hOl.symm.trans hDl) (by simp)
        · exact b2SimplifyProgramOv_env_const_of_both_const inMap gateOv C.nl D c_B c_a
            (by rw [hDl, hB_const]) (by rw [hOr, ha_const])
        · exact b2SimplifyProgramOv_env_const_of_both_const inMap gateOv C.nl D c_a c_B
            (by rw [hOl, ha_const]) (by rw [hDr, hB_const])
        · exact absurd (hOr.symm.trans hDr) (by simp)
      obtain ⟨E, hDE_lt, _, hE_elim⟩ :=
        exists_consumer_of_const_env C Q hnorm Q' hS hf b lin' inMap gateOv hcomp' D c_D hD_const
      have hEM : E ≠ M := fun h => by rw [h] at hDE_lt; omega
      have hEB : E ≠ H_hit := fun h => by rw [h] at hDE_lt; omega
      have hED : E ≠ D := fun h => by rw [h] at hDE_lt; omega
      refine ⟨{M, H_hit, D}, {E}, ?_, Finset.singleton_subset_iff.mpr hE_elim, ?_, ?_, ?_⟩
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · rw [Finset.disjoint_singleton_right]; simp [hEM, hEB, hED]
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact ⟨c_M, hM_const⟩
        · exact ⟨c_B, hB_const⟩
        · exact ⟨c_D, hD_const⟩
      · have hc3 : ({M, H_hit, D} : Finset (Fin C.nlSize)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hBM.symm, hDM.symm]), Finset.card_pair hDB.symm]
        rw [hc3, Finset.card_singleton]; omega
    · refine ⟨{M, H_hit}, {D, H_oth}, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      · rw [Finset.disjoint_left]
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl
        · push Not; exact ⟨hDM.symm, hothM.symm⟩
        · push Not; exact ⟨hDB.symm, hne⟩
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact ⟨c_M, hM_const⟩
        · exact ⟨c_B, hB_const⟩
      · rw [Finset.card_pair hBM.symm, Finset.card_pair hDoth]; omega
  by_cases h1B : H₁ = B
  · exact hit_case H₁ H₂ h1B h2M h12 hH1_reads hH2_reads hH2_elim
  · by_cases h2B : H₂ = B
    · exact hit_case H₂ H₁ h2B h1M h12.symm hH2_reads hH1_reads hH1_elim
    · refine ⟨{M}, {B, H₁, H₂}, Finset.singleton_subset_iff.mpr hM_elim, ?_, ?_, ?_, ?_⟩
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · rw [Finset.disjoint_singleton_left]; simp [hBM.symm, h1M.symm, h2M.symm]
      · intro u hu; rw [Finset.mem_singleton.mp hu]; exact ⟨c_M, hM_const⟩
      · have hc3 : ({B, H₁, H₂} : Finset (Fin C.nlSize)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [Ne.symm h1B, Ne.symm h2B]), Finset.card_pair h12]
        rw [Finset.card_singleton, hc3]

/-- **Cascade Accounting Helper 2b (`gate_gain_17_of_const_M_two_consumers_and_reader`):**
If `S_ov.env (.gate M) = .const c_M`, `M` has TWO distinct consumers `B₁ ≠ B₂`, AND another gate `H ≠ M`
reads an input wire `.input a` with `S_ov.env (.input a) = .const c_a`, then `17 ≤ 5 * K_good.card + 4 * K_other.card`! -/
theorem gate_gain_17_of_const_M_two_consumers_and_reader {n S d L' : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (hnorm : IsNormalizedN1N6 C Q)
    (Q' : TriangularQuadSystem n (S + 1)) (hS : S + d < n)
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f n d) (b : Bool)
    (lin' : LinLayer n L') (inMap : Fin (n + C.linSize) → B2SymWire (n + L') 0)
    (gateOv : Fin C.nlSize → Option Bool)
    (hcomp' : ∀ x ∈ Q'.variety, (C.simplifyWith lin' inMap gateOv).eval x = xor b (f x))
    (M B₁ B₂ H : Fin C.nlSize) (h12 : B₁ ≠ B₂) (hHM : H ≠ M)
    (c_M : Bool) (hM_elim : M ∈ (b2SimplifyProgramOv inMap gateOv C.nl).eliminated)
    (hM_const : (b2SimplifyProgramOv inMap gateOv C.nl).env (.gate M) = .const c_M)
    (hB1_reads : (C.nl.lines B₁).left = .gate M ∨ (C.nl.lines B₁).right = .gate M)
    (hB2_reads : (C.nl.lines B₂).left = .gate M ∨ (C.nl.lines B₂).right = .gate M)
    (a : Fin (n + C.linSize)) (c_a : Bool)
    (ha_const : (b2SimplifyProgramOv inMap gateOv C.nl).env (.input a) = .const c_a)
    (hH_reads : (C.nl.lines H).left = .input a ∨ (C.nl.lines H).right = .input a) :
    ∃ K_good K_other : Finset (Fin C.nlSize),
      K_good ⊆ (b2SimplifyProgramOv inMap gateOv C.nl).eliminated ∧
      K_other ⊆ (b2SimplifyProgramOv inMap gateOv C.nl).eliminated ∧
      Disjoint K_good K_other ∧
      (∀ u ∈ K_good, ∃ c : Bool, (b2SimplifyProgramOv inMap gateOv C.nl).env (.gate u) = .const c) ∧
      17 ≤ 5 * K_good.card + 4 * K_other.card := by
  set S_ov := b2SimplifyProgramOv inMap gateOv C.nl
  have hlt1 : M.val < B₁.val := by
    rcases hB1_reads with hl | hr
    · have := C.nl.lines_left_lt B₁; rw [hl] at this; exact this
    · have := C.nl.lines_right_lt B₁; rw [hr] at this; exact this
  have hlt2 : M.val < B₂.val := by
    rcases hB2_reads with hl | hr
    · have := C.nl.lines_left_lt B₂; rw [hl] at this; exact this
    · have := C.nl.lines_right_lt B₂; rw [hr] at this; exact this
  have h1M : B₁ ≠ M := fun h => by rw [h] at hlt1; omega
  have h2M : B₂ ≠ M := fun h => by rw [h] at hlt2; omega
  have hB1_elim : B₁ ∈ S_ov.eliminated :=
    b2SimplifyProgramOv_mem_elim_of_arg_const inMap gateOv C.nl B₁ c_M (by
      rcases hB1_reads with hl | hr <;> [exact Or.inl (by rw [hl, hM_const]); exact Or.inr (by rw [hr, hM_const])])
  have hB2_elim : B₂ ∈ S_ov.eliminated :=
    b2SimplifyProgramOv_mem_elim_of_arg_const inMap gateOv C.nl B₂ c_M (by
      rcases hB2_reads with hl | hr <;> [exact Or.inl (by rw [hl, hM_const]); exact Or.inr (by rw [hr, hM_const])])
  have hH_elim : H ∈ S_ov.eliminated :=
    b2SimplifyProgramOv_mem_elim_of_arg_const inMap gateOv C.nl H c_a (by
      rcases hH_reads with hl | hr <;> [exact Or.inl (by rw [hl, ha_const]); exact Or.inr (by rw [hr, ha_const])])
  have hit_case : ∀ (B_hit B_oth : Fin C.nlSize),
      H = B_hit → B_hit ≠ B_oth → M.val < B_hit.val → M.val < B_oth.val →
      ((C.nl.lines B_hit).left = .gate M ∨ (C.nl.lines B_hit).right = .gate M) →
      ((C.nl.lines B_oth).left = .gate M ∨ (C.nl.lines B_oth).right = .gate M) →
      B_hit ∈ S_ov.eliminated → B_oth ∈ S_ov.eliminated →
      ∃ K_good K_other : Finset (Fin C.nlSize),
        K_good ⊆ S_ov.eliminated ∧ K_other ⊆ S_ov.eliminated ∧ Disjoint K_good K_other ∧
        (∀ u ∈ K_good, ∃ c : Bool, S_ov.env (.gate u) = .const c) ∧
        17 ≤ 5 * K_good.card + 4 * K_other.card := by
    intro B_hit B_oth hhit hne hlt_h hlt_o hrh hro hel_h hel_o
    have hhitM : B_hit ≠ M := fun h => by rw [h] at hlt_h; omega
    have hothM : B_oth ≠ M := fun h => by rw [h] at hlt_o; omega
    have hH_r' : (C.nl.lines B_hit).left = .input a ∨ (C.nl.lines B_hit).right = .input a := hhit ▸ hH_reads
    have ⟨_, c_Bh, hBh_const⟩ : B_hit ∈ S_ov.eliminated ∧ ∃ c_Bh, S_ov.env (.gate B_hit) = .const c_Bh := by
      rcases hrh with hBl | hBr <;> rcases hH_r' with hHl | hHr
      · exact absurd (hHl.symm.trans hBl) (by simp)
      · exact b2SimplifyProgramOv_env_const_of_both_const inMap gateOv C.nl B_hit c_M c_a
          (by rw [hBl, hM_const]) (by rw [hHr, ha_const])
      · exact b2SimplifyProgramOv_env_const_of_both_const inMap gateOv C.nl B_hit c_a c_M
          (by rw [hHl, ha_const]) (by rw [hBr, hM_const])
      · exact absurd (hHr.symm.trans hBr) (by simp)
    obtain ⟨D, hBD_lt, hD_reads, hD_elim⟩ :=
      exists_consumer_of_const_env C Q hnorm Q' hS hf b lin' inMap gateOv hcomp' B_hit c_Bh hBh_const
    have hDM : D ≠ M := fun h => by rw [h] at hBD_lt; omega
    have hDB : D ≠ B_hit := fun h => by rw [h] at hBD_lt; omega
    by_cases hDoth : D = B_oth
    · subst hDoth
      have ⟨_, c_D, hD_const⟩ : D ∈ S_ov.eliminated ∧ ∃ c_D, S_ov.env (.gate D) = .const c_D := by
        rcases hD_reads with hDl | hDr <;> rcases hro with hOl | hOr
        · exact absurd (B2Wire.gate.inj (hDl.symm.trans hOl)) hhitM
        · exact b2SimplifyProgramOv_env_const_of_both_const inMap gateOv C.nl D c_Bh c_M
            (by rw [hDl, hBh_const]) (by rw [hOr, hM_const])
        · exact b2SimplifyProgramOv_env_const_of_both_const inMap gateOv C.nl D c_M c_Bh
            (by rw [hOl, hM_const]) (by rw [hDr, hBh_const])
        · exact absurd (B2Wire.gate.inj (hDr.symm.trans hOr)) hhitM
      obtain ⟨E, hDE_lt, _, hE_elim⟩ :=
        exists_consumer_of_const_env C Q hnorm Q' hS hf b lin' inMap gateOv hcomp' D c_D hD_const
      have hEM : E ≠ M := fun h => by rw [h] at hDE_lt; omega
      have hEB : E ≠ B_hit := fun h => by rw [h] at hDE_lt; omega
      have hED : E ≠ D := fun h => by rw [h] at hDE_lt; omega
      refine ⟨{M, B_hit, D}, {E}, ?_, Finset.singleton_subset_iff.mpr hE_elim, ?_, ?_, ?_⟩
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · rw [Finset.disjoint_singleton_right]; simp [hEM, hEB, hED]
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact ⟨c_M, hM_const⟩
        · exact ⟨c_Bh, hBh_const⟩
        · exact ⟨c_D, hD_const⟩
      · have hc3 : ({M, B_hit, D} : Finset (Fin C.nlSize)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hhitM.symm, hDM.symm]), Finset.card_pair hDB.symm]
        rw [hc3, Finset.card_singleton]; omega
    · refine ⟨{M, B_hit}, {D, B_oth}, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      · rw [Finset.disjoint_left]
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl
        · push Not; exact ⟨hDM.symm, hothM.symm⟩
        · push Not; exact ⟨hDB.symm, hne⟩
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact ⟨c_M, hM_const⟩
        · exact ⟨c_Bh, hBh_const⟩
      · rw [Finset.card_pair hhitM.symm, Finset.card_pair hDoth]; omega
  by_cases hH1 : H = B₁
  · exact hit_case B₁ B₂ hH1 h12 hlt1 hlt2 hB1_reads hB2_reads hB1_elim hB2_elim
  · by_cases hH2 : H = B₂
    · exact hit_case B₂ B₁ hH2 h12.symm hlt2 hlt1 hB2_reads hB1_reads hB2_elim hB1_elim
    · refine ⟨{M}, {B₁, B₂, H}, Finset.singleton_subset_iff.mpr hM_elim, ?_, ?_, ?_, ?_⟩
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · rw [Finset.disjoint_singleton_left]; simp [h1M.symm, h2M.symm, hHM.symm]
      · intro u hu; rw [Finset.mem_singleton.mp hu]; exact ⟨c_M, hM_const⟩
      · have hc3 : ({B₁, B₂, H} : Finset (Fin C.nlSize)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, Ne.symm hH1]), Finset.card_pair (Ne.symm hH2)]
        rw [Finset.card_singleton, hc3]

theorem b2SimplifyProgramOv_keep_gate_zero_pos {m m' : ℕ} (inMap : Fin m → B2SymWire m' 0) :
    ∀ {g : ℕ} (hpos : 0 < g) (gateOv : Fin g → Option Bool) (P : B2Program m g)
      (a₁ a₂ : Fin m) (n₁ n₂ : Bool) (b₁ b₂ : Fin m'),
      gateOv ⟨0, hpos⟩ = none →
      (P.lines ⟨0, hpos⟩).left = .input a₁ →
      (P.lines ⟨0, hpos⟩).right = .input a₂ →
      isEssentialB2Op (P.lines ⟨0, hpos⟩).op = true →
      inMap a₁ = .wire n₁ (.input b₁) →
      inMap a₂ = .wire n₂ (.input b₂) →
      b₁ ≠ b₂ →
      (⟨0, hpos⟩ : Fin g) ∉ (b2SimplifyProgramOv inMap gateOv P).eliminated
  | 0, hpos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hpos (Nat.lt_irrefl 0)
  | _ + 1, _, gateOv, P, a₁, a₂, n₁, n₂, b₁, b₂, hov, hl, hr, hess, hm1, hm2, hne =>
      b2SimplifyProgramOv_keep_gate_zero inMap gateOv P a₁ a₂ n₁ n₂ b₁ b₂ hov hl hr hess hm1 hm2 hne

/-! ### 4.3 Master `ΔΨ ≥ 25` Gate-Elimination Case Tree (`P1–P4` + Paul's `N6` Payoff!) -/

/-- Target of a single `ΔS = 1`, `ΔΨ ≥ 25` elimination step on `(C, Q)`. -/
def HasQuadStep25 {n S d : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S)
    (b : Bool) : Prop :=
  ∃ (C' : LinPrefixB2Circuit n) (Q' : TriangularQuadSystem n (S + 1)) (f' : (Fin n → Bool) → Bool),
    IsQuadraticDisperser f' n d ∧
    quadPot C' Q' + 25 ≤ quadPot C Q ∧
    (∀ i ∈ Q'.elimSet, inDeg C' i = 0) ∧
    (∀ x ∈ Q'.variety, C'.eval x = xor b (f' x))

/-- **Reusable `aff(g := ctrl(M))` Engine when `2 ≤ linWireOutDeg C g` (`P2a` & `P2b`):**
Eliminates `x_p (≥ 9)` + `dLin (≥ 1 or ≥ 2)` + `M (5)` + consumers (`≥ 4` or `≥ 8`),
achieving **`ΔΨ ≥ 27 ≥ 25`**! -/
theorem step_aff_linWire_ge_2 {n S d : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (hnorm : IsNormalizedN1N6 C Q) (hS : S + d < n)
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f n d) (b : Bool)
    (hdead : ∀ i ∈ Q.elimSet, inDeg C i = 0)
    (hcomp : ∀ x ∈ Q.variety, C.eval x = xor b (f x))
    (M : Fin C.nlSize) (g : Fin C.linSize)
    (hMand : isAndTypeB2Op (C.nl.lines M).op = true)
    (hMread : (C.nl.lines M).left = .input (Fin.natAdd n g) ∨
              (C.nl.lines M).right = .input (Fin.natAdd n g))
    (hdeg2 : 2 ≤ linWireOutDeg C g) :
    HasQuadStep25 (d := d) C Q b := by
  classical
  -- Find controlling value `a` of `M` on the port holding `.input (Fin.natAdd n g)`:
  have hctrl_ex : ∃ a c_m : Bool,
      (((C.nl.lines M).left = .input (Fin.natAdd n g) ∧ ∀ b', (C.nl.lines M).op a b' = c_m) ∨
       ((C.nl.lines M).right = .input (Fin.natAdd n g) ∧ ∀ a', (C.nl.lines M).op a' a = c_m)) := by
    rcases hMread with hl | hr
    · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_left hMand
      exact ⟨a, c, Or.inl ⟨hl, hc⟩⟩
    · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_right hMand
      exact ⟨a, c, Or.inr ⟨hr, hc⟩⟩
  obtain ⟨a, c_m, hctrl⟩ := hctrl_ex
  obtain ⟨x_p, Q', L', lin', inMap, _, hvw_xp, hQ'_elim, hQ'_rhs, hQ'_var,
      hdLin, hlin_xp, hlin_forb, hin_g, hzero_xp, huniq_forb, hin_ev, _⟩ :=
    build_aff_step C Q hdead hnorm.hN4 hnorm.hN1d g (hnorm.hN1e g) a
      (stepForb C Q) (stepForb_linDeg_zero C Q hnorm.hN4) none (fun _ _ h => by cases h)
  let gateOv : Fin C.nlSize → Option Bool := fun _ => none
  let C' := C.simplifyWith lin' inMap gateOv
  let S_ov := b2SimplifyProgramOv inMap gateOv C.nl
  have hcomp' : ∀ x ∈ Q'.variety, C'.eval x = xor b (f x) := by
    intro x hx
    rw [C.eval_simplifyWith lin' inMap gateOv x (hin_ev x hx) (fun _ _ h => by cases h)]
    exact hcomp x (hQ'_var x hx).1
  have ⟨hxp_dead, hDead_pres, hFree_lin, hFree_inMap⟩ :=
    dead_pres_of_stepForb C Q lin' inMap gateOv x_p hlin_xp hlin_forb hzero_xp
      (fun i hi _ => huniq_forb i hi)
  have hdead' : ∀ i ∈ Q'.elimSet, inDeg C' i = 0 := by
    intro i hi; rw [hQ'_elim] at hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hxp_dead
    · exact hDead_pres i (hdead i hi')
  have hg_const : S_ov.env (.input (Fin.natAdd n g)) = .const a :=
    b2SimplifyProgramOv_env_input_const inMap gateOv C.nl (Fin.natAdd n g) a hin_g
  have ⟨hM_elim, c_M, hM_const⟩ : M ∈ S_ov.eliminated ∧ ∃ c_M, S_ov.env (.gate M) = .const c_M := by
    rcases hctrl with ⟨hl, hc⟩ | ⟨hr, hc⟩
    · exact b2SimplifyProgramOv_env_const_of_left_ctrl inMap gateOv C.nl M a c_m (by rw [hl, hg_const]) hc
    · exact b2SimplifyProgramOv_env_const_of_right_ctrl inMap gateOv C.nl M a c_m (by rw [hr, hg_const]) hc
  have hg_out0 : outUses C.out (.input (Fin.natAdd n g)) = 0 :=
    outUses_eq_zero_of_const_env C Q' hS hf b lin' inMap gateOv hcomp' (.input (Fin.natAdd n g)) a hg_const
  obtain ⟨r_g, hr_g⟩ := C.lin.exists_eq_of_linWire g
  have hg_eq1 : 1 ≤ linEqCount C g :=
    Finset.card_pos.mpr ⟨r_g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_g⟩⟩
  by_cases hlin2 : 2 ≤ linEqCount C g
  · obtain ⟨B, hMB_lt, _, hB_elim⟩ :=
      exists_consumer_of_const_env C Q hnorm Q' hS hf b lin' inMap gateOv hcomp' M c_M hM_const
    have hBM : B ≠ M := fun h => by rw [h] at hMB_lt; omega
    have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' (linEqCount C g) hdLin
      {M} {B} (Finset.singleton_subset_iff.mpr hM_elim) (Finset.singleton_subset_iff.mpr hB_elim)
      (by simp [hBM.symm]) {x_p} ∅ ∅ ∅ (by simp)
      (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hxp_dead)
      (fun _ h => by cases h) (fun x hr' hr0 => absurd (hQ'_rhs hr') hr0)
      (fun _ h => by cases h) hDead_pres
      (fun y hy _ => hFree_lin y hy) (fun y hy _ => hFree_inMap y hy)
      (fun u hu y _ _ _ _ hhit _ => by
        rw [Finset.mem_singleton.mp hu] at hhit; rw [hM_const] at hhit; simp at hhit)
    simp only [Finset.card_singleton, Finset.sum_singleton, Finset.card_empty, Finset.empty_inter,
      add_zero] at hdrop
    exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
  · have hnl2 : 2 ≤ nlPortDeg C.nl (.input (Fin.natAdd n g)) := by
      unfold linWireOutDeg at hdeg2; omega
    obtain ⟨H, hHM, hH_reads⟩ :=
      exists_other_reader_of_nlPortDeg_ge_two C.nl (fun u => (hnorm.hN1c u).1) (.input (Fin.natAdd n g)) hnl2 M
    obtain ⟨K_good, K_other, hKg, hKo, hKd, hKc, hKgain⟩ :=
      gate_gain_13_of_const_M_and_reader C Q hnorm Q' hS hf b lin' inMap gateOv hcomp'
        M H hHM c_M hM_elim hM_const (.input (Fin.natAdd n g)) (by simp) a hg_const hH_reads
    have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' (linEqCount C g) hdLin
      K_good K_other hKg hKo hKd {x_p} ∅ ∅ ∅ (by simp)
      (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hxp_dead)
      (fun _ h => by cases h) (fun x hr' hr0 => absurd (hQ'_rhs hr') hr0)
      (fun _ h => by cases h) hDead_pres
      (fun y hy _ => hFree_lin y hy) (fun y hy _ => hFree_inMap y hy)
      (fun u hu y _ _ _ _ hhit _ => by
        obtain ⟨c_u, hcu⟩ := hKc u hu; rw [hcu] at hhit; simp at hhit)
    simp only [Finset.sum_singleton, Finset.card_empty, Finset.empty_inter, add_zero] at hdrop
    exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩

/-- **Case A (`P2a`):** `M` reads two distinct internal linear wires `g₁ ≠ g₂` (`ΔΨ ≥ 27 ≥ 25`). -/
theorem step_case_A_P2a {n S d : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (hnorm : IsNormalizedN1N6 C Q) (hS : S + d < n)
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f n d) (b : Bool)
    (hdead : ∀ i ∈ Q.elimSet, inDeg C i = 0)
    (hcomp : ∀ x ∈ Q.variety, C.eval x = xor b (f x))
    (M : Fin C.nlSize) (g₁ g₂ : Fin C.linSize) (hg12 : g₁ ≠ g₂)
    (hMand : isAndTypeB2Op (C.nl.lines M).op = true)
    (hMl : (C.nl.lines M).left = .input (Fin.natAdd n g₁))
    (hMr : (C.nl.lines M).right = .input (Fin.natAdd n g₂)) :
    HasQuadStep25 (d := d) C Q b := by
  classical
  by_cases hd1 : 2 ≤ linWireOutDeg C g₁
  · exact step_aff_linWire_ge_2 C Q hnorm hS hf b hdead hcomp M g₁ hMand (Or.inl hMl) hd1
  · by_cases hd2 : 2 ≤ linWireOutDeg C g₂
    · exact step_aff_linWire_ge_2 C Q hnorm hS hf b hdead hcomp M g₂ hMand (Or.inr hMr) hd2
    · -- Both `g₁` and `g₂` have `linWireOutDeg = 1`: `linEqCount = 1`, `nlPortDeg = 1` (sole reader `M`), `outUses = 0`!
      obtain ⟨r₁, hr₁⟩ := C.lin.exists_eq_of_linWire g₁
      obtain ⟨r₂, hr₂⟩ := C.lin.exists_eq_of_linWire g₂
      have hc1_ge : 1 ≤ linEqCount C g₁ := Finset.card_pos.mpr ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₁⟩⟩
      have hc2_ge : 1 ≤ linEqCount C g₂ := Finset.card_pos.mpr ⟨r₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₂⟩⟩
      have hnl1_ge : 1 ≤ nlPortDeg C.nl (.input (Fin.natAdd n g₁)) := by
        have hle := Finset.single_le_sum (f := fun u : Fin C.nlSize =>
          (if (C.nl.lines u).left = .input (Fin.natAdd n g₁) then 1 else 0) +
          (if (C.nl.lines u).right = .input (Fin.natAdd n g₁) then 1 else 0))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ M)
        change _ ≤ nlPortDeg C.nl (.input (Fin.natAdd n g₁)) at hle
        simp [hMl] at hle; omega
      have hnl2_ge : 1 ≤ nlPortDeg C.nl (.input (Fin.natAdd n g₂)) := by
        have hle := Finset.single_le_sum (f := fun u : Fin C.nlSize =>
          (if (C.nl.lines u).left = .input (Fin.natAdd n g₂) then 1 else 0) +
          (if (C.nl.lines u).right = .input (Fin.natAdd n g₂) then 1 else 0))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ M)
        change _ ≤ nlPortDeg C.nl (.input (Fin.natAdd n g₂)) at hle
        simp [hMr] at hle; omega
      have hc1 : linEqCount C g₁ = 1 := by unfold linWireOutDeg at hd1; omega
      have hc2 : linEqCount C g₂ = 1 := by unfold linWireOutDeg at hd2; omega
      have hnl2 : nlPortDeg C.nl (.input (Fin.natAdd n g₂)) = 1 := by unfold linWireOutDeg at hd2; omega
      have hout2 : outUses C.out (.input (Fin.natAdd n g₂)) = 0 := by unfold linWireOutDeg at hd2; omega
      have hr12 : r₁ ≠ r₂ := linLayer_unique_rows_of_deg1 C g₁ g₂ r₁ r₂ hg12 hc1 hr₁ hc2 hr₂
      have huniq_row : ∀ g r : Fin C.linSize, linEqCount C g = 1 → .inr g ∈ (C.lin.eqs r).wires →
          ∀ r' : Fin C.linSize, r' ≠ r → .inr g ∉ (C.lin.eqs r').wires := by
        intro g r hc hr r' hne hm
        have hsub : ({r, r'} : Finset (Fin C.linSize)) ⊆
            Finset.univ.filter (fun u => .inr g ∈ (C.lin.eqs u).wires) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
        have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hne.symm] at h2
        change 2 ≤ linEqCount C g at h2; omega
      obtain ⟨a, c_m, hctrl, _⟩ := andType_exists_controlling_left hMand
      obtain ⟨x_p, Q', L', lin', inMap, _, hvw_xp, hQ'_elim, hQ'_rhs, hQ'_var,
          hdLin, hlin_xp, hlin_forb, hin_g1, hzero_xp, huniq_forb, hin_ev, htr_res⟩ :=
        build_aff_step C Q hdead hnorm.hN4 hnorm.hN1d g₁ (hnorm.hN1e g₁) a
          (stepForb C Q) (stepForb_linDeg_zero C Q hnorm.hN4) (some (g₂, r₂))
          (fun gt rt h => by
            injection h with hp; injection hp with h1 h2; subst h1; subst h2
            exact ⟨hg12.symm, huniq_row g₁ r₁ hc1 hr₁ r₂ hr12.symm, hr₂, huniq_row g₂ r₂ hc2 hr₂⟩)
      let gateOv : Fin C.nlSize → Option Bool := fun _ => none
      let C' := C.simplifyWith lin' inMap gateOv
      let S_ov := b2SimplifyProgramOv inMap gateOv C.nl
      have hcomp' : ∀ x ∈ Q'.variety, C'.eval x = xor b (f x) := by
        intro x hx
        rw [C.eval_simplifyWith lin' inMap gateOv x (hin_ev x hx) (fun _ _ h => by cases h)]
        exact hcomp x (hQ'_var x hx).1
      have ⟨hxp_dead, hDead_pres, hFree_lin, hFree_inMap⟩ :=
        dead_pres_of_stepForb C Q lin' inMap gateOv x_p hlin_xp hlin_forb hzero_xp
          (fun i hi _ => huniq_forb i hi)
      have hdead' : ∀ i ∈ Q'.elimSet, inDeg C' i = 0 := by
        intro i hi; rw [hQ'_elim] at hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hxp_dead
        · exact hDead_pres i (hdead i hi')
      have hg1_const : S_ov.env (.input (Fin.natAdd n g₁)) = .const a :=
        b2SimplifyProgramOv_env_input_const inMap gateOv C.nl (Fin.natAdd n g₁) a hin_g1
      have ⟨hM_elim, c_M, hM_const⟩ :=
        b2SimplifyProgramOv_env_const_of_left_ctrl inMap gateOv C.nl M a c_m (by rw [hMl, hg1_const]) hctrl
      obtain ⟨B, hMB_lt, _, hB_elim⟩ :=
        exists_consumer_of_const_env C Q hnorm Q' hS hf b lin' inMap gateOv hcomp' M c_M hM_const
      have hBM : B ≠ M := fun h => by rw [h] at hMB_lt; omega
      rcases htr_res g₂ r₂ rfl with hbonus | ⟨g', hg'_c1, hg'_map, hg'_uniq⟩
      · have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' (linEqCount C g₁ + 1) hbonus
          {M} {B} (Finset.singleton_subset_iff.mpr hM_elim) (Finset.singleton_subset_iff.mpr hB_elim)
          (by simp [hBM.symm]) {x_p} ∅ ∅ ∅ (by simp)
          (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hxp_dead)
          (fun _ h => by cases h) (fun x hr' hr0 => absurd (hQ'_rhs hr') hr0)
          (fun _ h => by cases h) hDead_pres
          (fun y hy _ => hFree_lin y hy) (fun y hy _ => hFree_inMap y hy)
          (fun u hu y _ _ _ _ hhit _ => by
            rw [Finset.mem_singleton.mp hu] at hhit; rw [hM_const] at hhit; simp at hhit)
        simp only [Finset.card_singleton, Finset.sum_singleton, Finset.card_empty, Finset.empty_inter,
          add_zero] at hdrop
        exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
      · have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' (linEqCount C g₁) hdLin
          {M} {B} (Finset.singleton_subset_iff.mpr hM_elim) (Finset.singleton_subset_iff.mpr hB_elim)
          (by simp [hBM.symm]) {x_p} ∅ ∅ ∅ (by simp)
          (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hxp_dead)
          (fun _ h => by cases h) (fun x hr' hr0 => absurd (hQ'_rhs hr') hr0)
          (fun _ h => by cases h) hDead_pres
          (fun y hy _ => hFree_lin y hy) (fun y hy _ => hFree_inMap y hy)
          (fun u hu y _ _ _ _ hhit _ => by
            rw [Finset.mem_singleton.mp hu] at hhit; rw [hM_const] at hhit; simp at hhit)
        simp only [Finset.card_singleton, Finset.sum_singleton, Finset.card_empty, Finset.empty_inter,
          add_zero] at hdrop
        -- `g'` is 100% DEAD in `C'`: delete via `n1_delete_dead_linWire` (`+5`)!
        have huniq_in : ∀ b_in : Fin (n + C.linSize),
            symHits (Fin.natAdd n g') (inMap b_in) = 1 → b_in = Fin.natAdd n g₂ := by
          intro b_in h1
          by_contra hne
          obtain ⟨neg, heq⟩ := (symHits_eq_one_iff _ _).mp h1
          exact hg'_uniq b_in hne neg heq
        have ⟨hall0, hnl'_le⟩ := b2SimplifyProgramOv_unique_source_no_hit inMap gateOv C.nl
          (Fin.natAdd n g') (Fin.natAdd n g₂) huniq_in M
          (unique_reader_of_nlPortDeg_eq_one C.nl (.input (Fin.natAdd n g₂)) hnl2 M (Or.inr hMr))
          (Or.inl (by rw [hMl]; intro h; injection h with hfin; have := congrArg Fin.val hfin; simp at this; exact hg12 (Fin.ext (by omega))))
          (by rw [hM_const]; rfl)
        simp only [hM_elim, ↓reduceIte] at hnl'_le
        have hnl'_0 : nlPortDeg C'.nl (.input (Fin.natAdd n g')) = 0 := by
          change nlPortDeg (b2SimplifyProgramOv inMap gateOv C.nl).program (.input (Fin.natAdd n g')) = 0; omega
        have hout'_0 : outUses C'.out (.input (Fin.natAdd n g')) = 0 :=
          outUses_simplifyWith_eq_zero_of_hits_zero C lin' inMap gateOv
            (Fin.natAdd n g') (Fin.natAdd n g₂) huniq_in hout2 (fun u => Or.inr (hall0 u))
        obtain ⟨C'', _, hd'', hp'', hev''⟩ := n1_delete_dead_linWire C' Q' g' hg'_c1 hnl'_0 hout'_0
        refine ⟨C'', Q', f, hf, by dsimp only [C'] at hp''; omega, fun i hi => hd'' i (hdead' i hi),
          fun x hx => by rw [hev'' x]; exact hcomp' x hx⟩

/-- **Case B (`P1c` & `P2b`):** `M` reads one primary input `x` and one linear wire `g` (`ΔΨ ≥ 27 ≥ 25`). -/
theorem step_case_B_P1c_P2b {n S d : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (hnorm : IsNormalizedN1N6 C Q) (hS : S + d < n)
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f n d) (b : Bool)
    (hdead : ∀ i ∈ Q.elimSet, inDeg C i = 0)
    (hcomp : ∀ x ∈ Q.variety, C.eval x = xor b (f x))
    (M : Fin C.nlSize) (x : Fin n) (g : Fin C.linSize)
    (hMand : isAndTypeB2Op (C.nl.lines M).op = true)
    (hMread : ((C.nl.lines M).left = .input (Fin.castAdd C.linSize x) ∧
               (C.nl.lines M).right = .input (Fin.natAdd n g)) ∨
              ((C.nl.lines M).left = .input (Fin.natAdd n g) ∧
               (C.nl.lines M).right = .input (Fin.castAdd C.linSize x))) :
    HasQuadStep25 (d := d) C Q b := by
  classical
  have hMread_x : (C.nl.lines M).left = .input (Fin.castAdd C.linSize x) ∨
      (C.nl.lines M).right = .input (Fin.castAdd C.linSize x) := by
    rcases hMread with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
  have hMread_g : (C.nl.lines M).left = .input (Fin.natAdd n g) ∨
      (C.nl.lines M).right = .input (Fin.natAdd n g) := by
    rcases hMread with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2; exact Or.inl h1]
  have hx_nl_ge1 : 1 ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize x)) := by
    have hle := Finset.single_le_sum (f := fun u : Fin C.nlSize =>
      (if (C.nl.lines u).left = .input (Fin.castAdd C.linSize x) then 1 else 0) +
      (if (C.nl.lines u).right = .input (Fin.castAdd C.linSize x) then 1 else 0))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ M)
    change _ ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize x)) at hle
    rcases hMread_x with hl | hr <;> [simp [hl] at hle; simp [hr] at hle] <;> omega
  have hx_deg_ge1 : 1 ≤ inDeg C x := by unfold inDeg; omega
  have hx_free : x ∉ Q.elimSet := fun hm => by have := hdead x hm; omega
  by_cases hdg2 : 2 ≤ linWireOutDeg C g
  · exact step_aff_linWire_ge_2 C Q hnorm hS hf b hdead hcomp M g hMand hMread_g hdg2
  · by_cases hx1 : inDeg C x = 1
    · -- Branch B2 (`P1c`): `aff(g := ctrl_g(M))` kills BOTH `x_p (≥ 9)` AND `x (≥ 8)`!
      have hx_lin0 : linDeg C x = 0 := by unfold inDeg at hx1; omega
      have hx_nl1 : nlPortDeg C.nl (.input (Fin.castAdd C.linSize x)) = 1 := by unfold inDeg at hx1; omega
      have hx_out0 : outUses C.out (.input (Fin.castAdd C.linSize x)) = 0 := by unfold inDeg at hx1; omega
      have hctrl_ex : ∃ a c_m : Bool,
          (((C.nl.lines M).left = .input (Fin.natAdd n g) ∧ ∀ b', (C.nl.lines M).op a b' = c_m) ∨
           ((C.nl.lines M).right = .input (Fin.natAdd n g) ∧ ∀ a', (C.nl.lines M).op a' a = c_m)) := by
        rcases hMread_g with hl | hr
        · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_left hMand; exact ⟨a, c, Or.inl ⟨hl, hc⟩⟩
        · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_right hMand; exact ⟨a, c, Or.inr ⟨hr, hc⟩⟩
      obtain ⟨a, c_m, hctrl⟩ := hctrl_ex
      let Forb := insert x (stepForb C Q)
      have hForb : ∀ i ∈ Forb, linDeg C i = 0 := by
        intro i hi
        rcases Finset.mem_insert.mp hi with hi_eq | hi'
        · rw [hi_eq]; exact hx_lin0
        · exact stepForb_linDeg_zero C Q hnorm.hN4 i hi'
      obtain ⟨x_p, Q', L', lin', inMap, hxp_nF, hvw_xp, hQ'_elim, hQ'_rhs, hQ'_var,
          hdLin, hlin_xp, hlin_forb, hin_g, hzero_xp, huniq_forb, hin_ev, _⟩ :=
        build_aff_step C Q hdead hnorm.hN4 hnorm.hN1d g (hnorm.hN1e g) a Forb hForb none (fun _ _ h => by cases h)
      have hxp_ne_x : x_p ≠ x := fun h => hxp_nF (h ▸ Finset.mem_insert_self x _)
      let gateOv : Fin C.nlSize → Option Bool := fun _ => none
      let C' := C.simplifyWith lin' inMap gateOv
      let S_ov := b2SimplifyProgramOv inMap gateOv C.nl
      have hcomp' : ∀ z ∈ Q'.variety, C'.eval z = xor b (f z) := by
        intro z hz
        rw [C.eval_simplifyWith lin' inMap gateOv z (hin_ev z hz) (fun _ _ h => by cases h)]
        exact hcomp z (hQ'_var z hz).1
      have ⟨hxp_dead, hDead_pres, hFree_lin, hFree_inMap⟩ :=
        dead_pres_of_stepForb C Q lin' inMap gateOv x_p hlin_xp
          (fun i hi => hlin_forb i (Finset.mem_insert_of_mem hi)) hzero_xp
          (fun i hi _ => huniq_forb i (Finset.mem_insert_of_mem hi))
      have hdead' : ∀ i ∈ Q'.elimSet, inDeg C' i = 0 := by
        intro i hi; rw [hQ'_elim] at hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hxp_dead
        · exact hDead_pres i (hdead i hi')
      have hg_const : S_ov.env (.input (Fin.natAdd n g)) = .const a :=
        b2SimplifyProgramOv_env_input_const inMap gateOv C.nl (Fin.natAdd n g) a hin_g
      have ⟨hM_elim, c_M, hM_const⟩ : M ∈ S_ov.eliminated ∧ ∃ c_M, S_ov.env (.gate M) = .const c_M := by
        rcases hctrl with ⟨hl, hc⟩ | ⟨hr, hc⟩
        · exact b2SimplifyProgramOv_env_const_of_left_ctrl inMap gateOv C.nl M a c_m (by rw [hl, hg_const]) hc
        · exact b2SimplifyProgramOv_env_const_of_right_ctrl inMap gateOv C.nl M a c_m (by rw [hr, hg_const]) hc
      obtain ⟨B, hMB_lt, _, hB_elim⟩ :=
        exists_consumer_of_const_env C Q hnorm Q' hS hf b lin' inMap gateOv hcomp' M c_M hM_const
      have hBM : B ≠ M := fun h => by rw [h] at hMB_lt; omega
      -- `x` becomes DEAD (`inDeg C' x = 0`) because `M` was its sole reader and became `.const`!
      have hx_uniq_in := huniq_forb x (Finset.mem_insert_self x _)
      have ⟨hall0_x, hnl'_x⟩ := b2SimplifyProgramOv_unique_source_no_hit inMap gateOv C.nl
        (Fin.castAdd L' x) (Fin.castAdd C.linSize x) hx_uniq_in M
        (unique_reader_of_nlPortDeg_eq_one C.nl (.input (Fin.castAdd C.linSize x)) hx_nl1 M hMread_x)
        (by
          rcases hMread with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inr (fun h => (hnorm.hN1c M).1 (h1.trans h.symm))
          · exact Or.inl (fun h => (hnorm.hN1c M).1 (h.trans h2.symm)))
        (by rw [hM_const]; rfl)
      dsimp only [S_ov] at hM_elim
      simp only [hM_elim, ↓reduceIte] at hnl'_x
      have hx_dead : inDeg C' x = 0 := by
        rw [inDeg_eq_zero_iff]
        refine ⟨(linDeg_eq_zero_iff C' x).mpr (hlin_forb x (Finset.mem_insert_self x _)),
          by change nlPortDeg (b2SimplifyProgramOv inMap gateOv C.nl).program (.input (Fin.castAdd L' x)) = 0; omega,
          outUses_simplifyWith_eq_zero_of_hits_zero C lin' inMap gateOv
            (Fin.castAdd L' x) (Fin.castAdd C.linSize x) hx_uniq_in hx_out0 (fun u => Or.inr (hall0_x u))⟩
      obtain ⟨r_g, hr_g⟩ := C.lin.exists_eq_of_linWire g
      have hg_eq1 : 1 ≤ linEqCount C g :=
        Finset.card_pos.mpr ⟨r_g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_g⟩⟩
      have hvw_x : 8 ≤ varWeight C Q x := varWeight_ge_eight C Q x (by omega)
      have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' (linEqCount C g) hdLin
        {M} {B} (Finset.singleton_subset_iff.mpr hM_elim) (Finset.singleton_subset_iff.mpr hB_elim)
        (by simp [hBM.symm]) {x_p, x} ∅ ∅ ∅ (by simp)
        (fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption)
        (fun _ h => by cases h) (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0)
        (fun _ h => by cases h) hDead_pres
        (fun y hy _ => hFree_lin y hy) (fun y hy _ => hFree_inMap y hy)
        (fun u hu y _ _ _ _ hhit _ => by
          rw [Finset.mem_singleton.mp hu] at hhit; rw [hM_const] at hhit; simp at hhit)
      simp only [Finset.card_singleton, Finset.sum_pair hxp_ne_x, Finset.card_empty,
        Finset.empty_inter, add_zero] at hdrop
      exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
    · -- Branch B3 (`P2b`): `linWireOutDeg g = 1` AND `2 ≤ inDeg x`. By `hN3b`, `.inl x ∉ r_g`!
      have hx_deg2 : 2 ≤ inDeg C x := by omega
      obtain ⟨r_g, hr_g⟩ := C.lin.exists_eq_of_linWire g
      have hc_g_ge : 1 ≤ linEqCount C g := Finset.card_pos.mpr ⟨r_g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_g⟩⟩
      have hnl_g_ge : 1 ≤ nlPortDeg C.nl (.input (Fin.natAdd n g)) := by
        have hle := Finset.single_le_sum (f := fun u : Fin C.nlSize =>
          (if (C.nl.lines u).left = .input (Fin.natAdd n g) then 1 else 0) +
          (if (C.nl.lines u).right = .input (Fin.natAdd n g) then 1 else 0))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ M)
        change _ ≤ nlPortDeg C.nl (.input (Fin.natAdd n g)) at hle
        rcases hMread_g with hl | hr <;> [simp [hl] at hle; simp [hr] at hle] <;> omega
      have hc_g : linEqCount C g = 1 := by unfold linWireOutDeg at hdg2; omega
      have hnl_g : nlPortDeg C.nl (.input (Fin.natAdd n g)) = 1 := by unfold linWireOutDeg at hdg2; omega
      have hout_g : outUses C.out (.input (Fin.natAdd n g)) = 0 := by unfold linWireOutDeg at hdg2; omega
      have hx_not_rg : .inl x ∉ (C.lin.eqs r_g).wires := by
        intro hmem
        have hcard3 : (C.lin.eqs r_g).wires.card = 3 := hnorm.hN1d r_g
        have hmem_e1 : .inl x ∈ (C.lin.eqs r_g).wires.erase (.inr g) :=
          Finset.mem_erase.mpr ⟨by simp, hmem⟩
        have hcard1 : (((C.lin.eqs r_g).wires.erase (.inr g)).erase (.inl x)).card = 1 := by
          have h1 := Finset.card_erase_add_one hr_g
          have h2 := Finset.card_erase_add_one hmem_e1; omega
        obtain ⟨w₂, hw2_eq⟩ := Finset.card_eq_one.mp hcard1
        have hw2_mem : w₂ ∈ ((C.lin.eqs r_g).wires.erase (.inr g)).erase (.inl x) := by rw [hw2_eq]; simp
        have ⟨hw2_nx, hw2_e1⟩ := Finset.mem_erase.mp hw2_mem
        have ⟨hw2_ng, hw2_in⟩ := Finset.mem_erase.mp hw2_e1
        have hws : (C.lin.eqs r_g).wires = {.inr g, .inl x, w₂} := by
          ext w
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hw
            by_cases h1 : w = .inr g
            · exact Or.inl h1
            · by_cases h2 : w = .inl x
              · exact Or.inr (Or.inl h2)
              · right; right
                have h3 : w ∈ ((C.lin.eqs r_g).wires.erase (.inr g)).erase (.inl x) :=
                  Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hw⟩⟩
                rw [hw2_eq, Finset.mem_singleton] at h3; exact h3
          · rintro (rfl | rfl | rfl) <;> assumption
        have hMread_n3b : ((C.nl.lines M).left = .input (Fin.natAdd n g) ∧
              (C.nl.lines M).right = .input (linWireToInput (.inl x))) ∨
            ((C.nl.lines M).left = .input (linWireToInput (.inl x)) ∧
              (C.nl.lines M).right = .input (Fin.natAdd n g)) := by
          simpa [linWireToInput] using hMread.symm
        exact hnorm.hN3b g r_g (.inl x) w₂ hc_g hws (by simp) hw2_ng (Ne.symm hw2_nx) hout_g hnl_g M hMread_n3b
      have huniq_rg : ∀ r : Fin C.linSize, r ≠ r_g → .inr g ∉ (C.lin.eqs r).wires := by
        intro r hr hm
        have hsub : ({r_g, r} : Finset (Fin C.linSize)) ⊆
            Finset.univ.filter (fun u => .inr g ∈ (C.lin.eqs u).wires) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
        have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hr.symm] at h2
        change 2 ≤ linEqCount C g at h2; omega
      have hctrl_ex : ∃ a c_m : Bool,
          (((C.nl.lines M).left = .input (Fin.castAdd C.linSize x) ∧ ∀ b', (C.nl.lines M).op a b' = c_m) ∨
           ((C.nl.lines M).right = .input (Fin.castAdd C.linSize x) ∧ ∀ a', (C.nl.lines M).op a' a = c_m)) := by
        rcases hMread_x with hl | hr
        · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_left hMand; exact ⟨a, c, Or.inl ⟨hl, hc⟩⟩
        · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_right hMand; exact ⟨a, c, Or.inr ⟨hr, hc⟩⟩
      obtain ⟨a, c_m, hctrl⟩ := hctrl_ex
      obtain ⟨L', lin', inMap, hdLin, hlin_x, hlin_forb, hin_x, hzero_x, huniq_forb, hin_ev, htr_res⟩ :=
        build_const_step C Q hnorm.hN1d x hx_free a (stepForb C Q) (stepForb_linDeg_zero C Q hnorm.hN4)
          (some (.inr g, r_g))
          (fun tw rt h => by
            injection h with hp; injection hp with h1 h2; subst h1; subst h2
            exact ⟨by simp, hx_not_rg, hr_g, huniq_rg⟩)
      let Q' := Q.addConst x hx_free a
      let gateOv : Fin C.nlSize → Option Bool := fun _ => none
      let C' := C.simplifyWith lin' inMap gateOv
      let S_ov := b2SimplifyProgramOv inMap gateOv C.nl
      have hcomp' : ∀ z ∈ Q'.variety, C'.eval z = xor b (f z) := by
        intro z hz
        rw [C.eval_simplifyWith lin' inMap gateOv z (hin_ev z hz) (fun _ _ h => by cases h)]
        exact hcomp z (Q.variety_addConst_subset x hx_free a hz).1
      have ⟨hx_dead, hDead_pres, hFree_lin, hFree_inMap⟩ :=
        dead_pres_of_stepForb C Q lin' inMap gateOv x hlin_x hlin_forb hzero_x huniq_forb
      have hdead' : ∀ i ∈ Q'.elimSet, inDeg C' i = 0 := by
        intro i hi; change i ∈ insert x Q.elimSet at hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hx_dead
        · exact hDead_pres i (hdead i hi')
      have hx_const : S_ov.env (.input (Fin.castAdd C.linSize x)) = .const a :=
        b2SimplifyProgramOv_env_input_const inMap gateOv C.nl (Fin.castAdd C.linSize x) a hin_x
      have ⟨hM_elim, c_M, hM_const⟩ : M ∈ S_ov.eliminated ∧ ∃ c_M, S_ov.env (.gate M) = .const c_M := by
        rcases hctrl with ⟨hl, hc⟩ | ⟨hr, hc⟩
        · exact b2SimplifyProgramOv_env_const_of_left_ctrl inMap gateOv C.nl M a c_m (by rw [hl, hx_const]) hc
        · exact b2SimplifyProgramOv_env_const_of_right_ctrl inMap gateOv C.nl M a c_m (by rw [hr, hx_const]) hc
      have hx_out0 : outUses C.out (.input (Fin.castAdd C.linSize x)) = 0 :=
        outUses_eq_zero_of_const_env C Q' hS hf b lin' inMap gateOv hcomp' (.input (Fin.castAdd C.linSize x)) a hx_const
      -- Base potential drop before the tracked `g` bonus: `5 * linDeg C x + gate_gain ≥ 13`, plus `varWeight x ≥ 9`!
      have hbase_drop : ∃ K_good K_other : Finset (Fin C.nlSize),
          K_good ⊆ S_ov.eliminated ∧ K_other ⊆ S_ov.eliminated ∧ Disjoint K_good K_other ∧
          (∀ u ∈ K_good, ∃ c : Bool, S_ov.env (.gate u) = .const c) ∧
          13 ≤ 5 * linDeg C x + 5 * K_good.card + 4 * K_other.card := by
        by_cases hxl1 : 1 ≤ linDeg C x
        · obtain ⟨B, hMB_lt, _, hB_elim⟩ :=
            exists_consumer_of_const_env C Q hnorm Q' hS hf b lin' inMap gateOv hcomp' M c_M hM_const
          have hBM : B ≠ M := fun h => by rw [h] at hMB_lt; omega
          refine ⟨{M}, {B}, Finset.singleton_subset_iff.mpr hM_elim,
            Finset.singleton_subset_iff.mpr hB_elim, by simp [hBM.symm],
            fun u hu => by rw [Finset.mem_singleton.mp hu]; exact ⟨c_M, hM_const⟩, ?_⟩
          rw [Finset.card_singleton, Finset.card_singleton]; omega
        · have hx_nl2 : 2 ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize x)) := by unfold inDeg at hx_deg2; omega
          obtain ⟨H, hHM, hH_reads⟩ :=
            exists_other_reader_of_nlPortDeg_ge_two C.nl (fun u => (hnorm.hN1c u).1)
              (.input (Fin.castAdd C.linSize x)) hx_nl2 M
          obtain ⟨K_good, K_other, hKg, hKo, hKd, hKc, hKgain⟩ :=
            gate_gain_13_of_const_M_and_reader C Q hnorm Q' hS hf b lin' inMap gateOv hcomp'
              M H hHM c_M hM_elim hM_const (.input (Fin.castAdd C.linSize x)) (by simp) a hx_const hH_reads
          exact ⟨K_good, K_other, hKg, hKo, hKd, hKc, by omega⟩
      obtain ⟨K_good, K_other, hKg, hKo, hKd, hKc, hbase_ge13⟩ := hbase_drop
      have hvw_x : 9 ≤ varWeight C Q x := varWeight_ge_nine C Q x hx_deg2
      have hQ'_rhs : Q'.rhsSet ⊆ Q.rhsSet := Finset.erase_subset x Q.rhsSet
      rcases htr_res (.inr g) r_g rfl with hbonus | ⟨g', hg'_c1, hg'_map, hg'_uniq⟩
      · have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' (linDeg C x + 1) hbonus
          K_good K_other hKg hKo hKd {x} ∅ ∅ ∅ (by simp)
          (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hx_dead)
          (fun _ h => by cases h) (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0)
          (fun _ h => by cases h) hDead_pres
          (fun y hy _ => hFree_lin y hy) (fun y hy _ => hFree_inMap y hy)
          (fun u hu y _ _ _ _ hhit _ => by
            obtain ⟨c_u, hcu⟩ := hKc u hu; rw [hcu] at hhit; simp at hhit)
        simp only [Finset.sum_singleton, Finset.card_empty, Finset.empty_inter, add_zero] at hdrop
        exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
      · have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' (linDeg C x) hdLin
          K_good K_other hKg hKo hKd {x} ∅ ∅ ∅ (by simp)
          (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hx_dead)
          (fun _ h => by cases h) (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0)
          (fun _ h => by cases h) hDead_pres
          (fun y hy _ => hFree_lin y hy) (fun y hy _ => hFree_inMap y hy)
          (fun u hu y _ _ _ _ hhit _ => by
            obtain ⟨c_u, hcu⟩ := hKc u hu; rw [hcu] at hhit; simp at hhit)
        simp only [Finset.sum_singleton, Finset.card_empty, Finset.empty_inter, add_zero] at hdrop
        have huniq_in : ∀ b_in : Fin (n + C.linSize),
            symHits (Fin.natAdd n g') (inMap b_in) = 1 → b_in = Fin.natAdd n g := by
          intro b_in h1
          by_contra hne
          obtain ⟨neg, heq⟩ := (symHits_eq_one_iff _ _).mp h1
          exact hg'_uniq b_in hne neg heq
        have ⟨hall0, hnl'_le⟩ := b2SimplifyProgramOv_unique_source_no_hit inMap gateOv C.nl
          (Fin.natAdd n g') (Fin.natAdd n g) huniq_in M
          (unique_reader_of_nlPortDeg_eq_one C.nl (.input (Fin.natAdd n g)) hnl_g M hMread_g)
          (by
            rcases hMread with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Or.inl (fun h => (hnorm.hN1c M).1 (h.trans h2.symm))
            · exact Or.inr (fun h => (hnorm.hN1c M).1 (h1.trans h.symm)))
          (by rw [hM_const]; rfl)
        dsimp only [S_ov] at hM_elim
        simp only [hM_elim, ↓reduceIte] at hnl'_le
        have hnl'_0 : nlPortDeg C'.nl (.input (Fin.natAdd n g')) = 0 := by
          change nlPortDeg (b2SimplifyProgramOv inMap gateOv C.nl).program (.input (Fin.natAdd n g')) = 0; omega
        have hout'_0 : outUses C'.out (.input (Fin.natAdd n g')) = 0 :=
          outUses_simplifyWith_eq_zero_of_hits_zero C lin' inMap gateOv
            (Fin.natAdd n g') (Fin.natAdd n g) huniq_in hout_g (fun u => Or.inr (hall0 u))
        obtain ⟨C'', _, hd'', hp'', hev''⟩ := n1_delete_dead_linWire C' Q' g' hg'_c1 hnl'_0 hout'_0
        refine ⟨C'', Q', f, hf, by dsimp only [C'] at hp''; omega, fun i hi => hd'' i (hdead' i hi),
          fun z hz => by rw [hev'' z]; exact hcomp' z hz⟩

/-- **Case C1/C2/C3 (`P1a`, `P1b`, `P2c`, `P2d`):** `M` reads two primary inputs `x ≠ y`, and
either `inDeg x = 1`, `inDeg y = 1`, `3 ≤ inDeg x`, `3 ≤ inDeg y`, or `2 ≤ wireUseCount M` (`ΔΨ ≥ 25`)! -/
theorem step_case_C1_C2_C3 {n S d : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (hnorm : IsNormalizedN1N6 C Q) (hS : S + d < n)
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f n d) (b : Bool)
    (hdead : ∀ i ∈ Q.elimSet, inDeg C i = 0)
    (hcomp : ∀ x ∈ Q.variety, C.eval x = xor b (f x))
    (M : Fin C.nlSize) (x y : Fin n) (hxy : x ≠ y)
    (hMand : isAndTypeB2Op (C.nl.lines M).op = true)
    (hMl : (C.nl.lines M).left = .input (Fin.castAdd C.linSize x))
    (hMr : (C.nl.lines M).right = .input (Fin.castAdd C.linSize y))
    (hcond : inDeg C x = 1 ∨ inDeg C y = 1 ∨ 3 ≤ inDeg C x ∨ 3 ≤ inDeg C y ∨
             2 ≤ wireUseCount C (.gate M)) :
    HasQuadStep25 (d := d) C Q b := by
  classical
  have hMread_in : ∀ (v : Fin n),
      ((C.nl.lines M).left = .input (Fin.castAdd C.linSize v) ∨
       (C.nl.lines M).right = .input (Fin.castAdd C.linSize v)) →
      1 ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize v)) ∧ 1 ≤ inDeg C v ∧ v ∉ Q.elimSet := by
    intro v hv
    have hnl : 1 ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize v)) := by
      have hle := Finset.single_le_sum (f := fun u : Fin C.nlSize =>
        (if (C.nl.lines u).left = .input (Fin.castAdd C.linSize v) then 1 else 0) +
        (if (C.nl.lines u).right = .input (Fin.castAdd C.linSize v) then 1 else 0))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ M)
      change _ ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize v)) at hle
      rcases hv with hl | hr <;> [simp [hl] at hle; simp [hr] at hle] <;> omega
    have hind : 1 ≤ inDeg C v := by unfold inDeg; omega
    exact ⟨hnl, hind, fun hm => by have := hdead v hm; omega⟩
  have hctrl_of : ∀ (v : Fin n),
      ((C.nl.lines M).left = .input (Fin.castAdd C.linSize v) ∨
       (C.nl.lines M).right = .input (Fin.castAdd C.linSize v)) →
      ∃ a c_m : Bool,
        (((C.nl.lines M).left = .input (Fin.castAdd C.linSize v) ∧ ∀ b', (C.nl.lines M).op a b' = c_m) ∨
         ((C.nl.lines M).right = .input (Fin.castAdd C.linSize v) ∧ ∀ a', (C.nl.lines M).op a' a = c_m)) := by
    intro v hv
    rcases hv with hl | hr
    · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_left hMand; exact ⟨a, c, Or.inl ⟨hl, hc⟩⟩
    · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_right hMand; exact ⟨a, c, Or.inr ⟨hr, hc⟩⟩
  -- Helper for C1 (`inDeg w = 1`): set the OTHER input `v := ctrl_v(M)` ⇒ `8 + 8 + 5 + 4 = 25`!
  have do_C1 : ∀ (v w : Fin n), v ≠ w →
      ((C.nl.lines M).left = .input (Fin.castAdd C.linSize v) ∨
       (C.nl.lines M).right = .input (Fin.castAdd C.linSize v)) →
      ((C.nl.lines M).left = .input (Fin.castAdd C.linSize w) ∨
       (C.nl.lines M).right = .input (Fin.castAdd C.linSize w)) →
      inDeg C w = 1 → HasQuadStep25 (d := d) C Q b := by
    intro v w hvw hv hw hw1
    have ⟨_, hv_deg1, hv_free⟩ := hMread_in v hv
    have ⟨hw_nl_ge1, _, _⟩ := hMread_in w hw
    have hw_lin0 : linDeg C w = 0 := by unfold inDeg at hw1; omega
    have hw_nl1 : nlPortDeg C.nl (.input (Fin.castAdd C.linSize w)) = 1 := by unfold inDeg at hw1; omega
    have hw_out0 : outUses C.out (.input (Fin.castAdd C.linSize w)) = 0 := by unfold inDeg at hw1; omega
    obtain ⟨a, c_m, hctrl⟩ := hctrl_of v hv
    let Forb := insert w (stepForb C Q)
    have hForb : ∀ i ∈ Forb, linDeg C i = 0 := by
      intro i hi
      rcases Finset.mem_insert.mp hi with hi_eq | hi'
      · rw [hi_eq]; exact hw_lin0
      · exact stepForb_linDeg_zero C Q hnorm.hN4 i hi'
    obtain ⟨L', lin', inMap, hdLin, hlin_v, hlin_forb, hin_v, hzero_v, huniq_forb, hin_ev, _⟩ :=
      build_const_step C Q hnorm.hN1d v hv_free a Forb hForb none (fun _ _ h => by cases h)
    let Q' := Q.addConst v hv_free a
    let gateOv : Fin C.nlSize → Option Bool := fun _ => none
    let C' := C.simplifyWith lin' inMap gateOv
    let S_ov := b2SimplifyProgramOv inMap gateOv C.nl
    have hcomp' : ∀ z ∈ Q'.variety, C'.eval z = xor b (f z) := by
      intro z hz
      rw [C.eval_simplifyWith lin' inMap gateOv z (hin_ev z hz) (fun _ _ h => by cases h)]
      exact hcomp z (Q.variety_addConst_subset v hv_free a hz).1
    have ⟨hv_dead, hDead_pres, hFree_lin, hFree_inMap⟩ :=
      dead_pres_of_stepForb C Q lin' inMap gateOv v hlin_v
        (fun i hi => hlin_forb i (Finset.mem_insert_of_mem hi)) hzero_v
        (fun i hi => huniq_forb i (Finset.mem_insert_of_mem hi))
    have hdead' : ∀ i ∈ Q'.elimSet, inDeg C' i = 0 := by
      intro i hi; change i ∈ insert v Q.elimSet at hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hv_dead
      · exact hDead_pres i (hdead i hi')
    have hv_const : S_ov.env (.input (Fin.castAdd C.linSize v)) = .const a :=
      b2SimplifyProgramOv_env_input_const inMap gateOv C.nl (Fin.castAdd C.linSize v) a hin_v
    have ⟨hM_elim, c_M, hM_const⟩ : M ∈ S_ov.eliminated ∧ ∃ c_M, S_ov.env (.gate M) = .const c_M := by
      rcases hctrl with ⟨hl, hc⟩ | ⟨hr, hc⟩
      · exact b2SimplifyProgramOv_env_const_of_left_ctrl inMap gateOv C.nl M a c_m (by rw [hl, hv_const]) hc
      · exact b2SimplifyProgramOv_env_const_of_right_ctrl inMap gateOv C.nl M a c_m (by rw [hr, hv_const]) hc
    obtain ⟨B, hMB_lt, _, hB_elim⟩ :=
      exists_consumer_of_const_env C Q hnorm Q' hS hf b lin' inMap gateOv hcomp' M c_M hM_const
    have hBM : B ≠ M := fun h => by rw [h] at hMB_lt; omega
    have hw_uniq_in := huniq_forb w (Finset.mem_insert_self w _) hvw.symm
    have ⟨hall0_w, hnl'_w⟩ := b2SimplifyProgramOv_unique_source_no_hit inMap gateOv C.nl
      (Fin.castAdd L' w) (Fin.castAdd C.linSize w) hw_uniq_in M
      (unique_reader_of_nlPortDeg_eq_one C.nl (.input (Fin.castAdd C.linSize w)) hw_nl1 M hw)
      (by
        rcases hw with hl | hr
        · exact Or.inr (fun h => (hnorm.hN1c M).1 (hl.trans h.symm))
        · exact Or.inl (fun h => (hnorm.hN1c M).1 (h.trans hr.symm)))
      (by rw [hM_const]; rfl)
    dsimp only [S_ov] at hM_elim
    simp only [hM_elim, ↓reduceIte] at hnl'_w
    have hw_dead : inDeg C' w = 0 := by
      rw [inDeg_eq_zero_iff]
      refine ⟨(linDeg_eq_zero_iff C' w).mpr (hlin_forb w (Finset.mem_insert_self w _)),
        by change nlPortDeg (b2SimplifyProgramOv inMap gateOv C.nl).program (.input (Fin.castAdd L' w)) = 0; omega,
        outUses_simplifyWith_eq_zero_of_hits_zero C lin' inMap gateOv
          (Fin.castAdd L' w) (Fin.castAdd C.linSize w) hw_uniq_in hw_out0 (fun u => Or.inr (hall0_w u))⟩
    have hvw_v : 8 ≤ varWeight C Q v := varWeight_ge_eight C Q v hv_deg1
    have hvw_w : 8 ≤ varWeight C Q w := varWeight_ge_eight C Q w (by omega)
    have hQ'_rhs : Q'.rhsSet ⊆ Q.rhsSet := Finset.erase_subset v Q.rhsSet
    have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' (linDeg C v) hdLin
      {M} {B} (Finset.singleton_subset_iff.mpr hM_elim) (Finset.singleton_subset_iff.mpr hB_elim)
      (by simp [hBM.symm]) {v, w} ∅ ∅ ∅ (by simp)
      (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption)
      (fun _ h => by cases h) (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0)
      (fun _ h => by cases h) hDead_pres
      (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu)
      (fun u hu z _ _ _ _ hhit _ => by
        rw [Finset.mem_singleton.mp hu] at hhit; rw [hM_const] at hhit; simp at hhit)
    simp only [Finset.card_singleton, Finset.sum_pair hvw, Finset.card_empty, Finset.empty_inter,
      add_zero] at hdrop
    exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
  -- Helper for C2 (`3 ≤ inDeg v`): set `v := ctrl_v(M)` ⇒ `9 + 17 = 26` (or `27`/`28`)!
  have do_C2 : ∀ (v : Fin n),
      ((C.nl.lines M).left = .input (Fin.castAdd C.linSize v) ∨
       (C.nl.lines M).right = .input (Fin.castAdd C.linSize v)) →
      3 ≤ inDeg C v → HasQuadStep25 (d := d) C Q b := by
    intro v hv hv3
    have ⟨_, _, hv_free⟩ := hMread_in v hv
    obtain ⟨a, c_m, hctrl⟩ := hctrl_of v hv
    obtain ⟨L', lin', inMap, hdLin, hlin_v, hlin_forb, hin_v, hzero_v, huniq_forb, hin_ev, _⟩ :=
      build_const_step C Q hnorm.hN1d v hv_free a (stepForb C Q) (stepForb_linDeg_zero C Q hnorm.hN4)
        none (fun _ _ h => by cases h)
    let Q' := Q.addConst v hv_free a
    let gateOv : Fin C.nlSize → Option Bool := fun _ => none
    let C' := C.simplifyWith lin' inMap gateOv
    let S_ov := b2SimplifyProgramOv inMap gateOv C.nl
    have hcomp' : ∀ z ∈ Q'.variety, C'.eval z = xor b (f z) := by
      intro z hz
      rw [C.eval_simplifyWith lin' inMap gateOv z (hin_ev z hz) (fun _ _ h => by cases h)]
      exact hcomp z (Q.variety_addConst_subset v hv_free a hz).1
    have ⟨hv_dead, hDead_pres, hFree_lin, hFree_inMap⟩ :=
      dead_pres_of_stepForb C Q lin' inMap gateOv v hlin_v hlin_forb hzero_v huniq_forb
    have hdead' : ∀ i ∈ Q'.elimSet, inDeg C' i = 0 := by
      intro i hi; change i ∈ insert v Q.elimSet at hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hv_dead
      · exact hDead_pres i (hdead i hi')
    have hv_const : S_ov.env (.input (Fin.castAdd C.linSize v)) = .const a :=
      b2SimplifyProgramOv_env_input_const inMap gateOv C.nl (Fin.castAdd C.linSize v) a hin_v
    have ⟨hM_elim, c_M, hM_const⟩ : M ∈ S_ov.eliminated ∧ ∃ c_M, S_ov.env (.gate M) = .const c_M := by
      rcases hctrl with ⟨hl, hc⟩ | ⟨hr, hc⟩
      · exact b2SimplifyProgramOv_env_const_of_left_ctrl inMap gateOv C.nl M a c_m (by rw [hl, hv_const]) hc
      · exact b2SimplifyProgramOv_env_const_of_right_ctrl inMap gateOv C.nl M a c_m (by rw [hr, hv_const]) hc
    have hv_out0 : outUses C.out (.input (Fin.castAdd C.linSize v)) = 0 :=
      outUses_eq_zero_of_const_env C Q' hS hf b lin' inMap gateOv hcomp' (.input (Fin.castAdd C.linSize v)) a hv_const
    have hK_ex : ∃ K_good K_other : Finset (Fin C.nlSize),
        K_good ⊆ S_ov.eliminated ∧ K_other ⊆ S_ov.eliminated ∧ Disjoint K_good K_other ∧
        (∀ u ∈ K_good, ∃ c : Bool, S_ov.env (.gate u) = .const c) ∧
        17 ≤ 5 * linDeg C v + 5 * K_good.card + 4 * K_other.card := by
      by_cases hl2 : 2 ≤ linDeg C v
      · obtain ⟨B, hMB_lt, _, hB_elim⟩ :=
          exists_consumer_of_const_env C Q hnorm Q' hS hf b lin' inMap gateOv hcomp' M c_M hM_const
        have hBM : B ≠ M := fun h => by rw [h] at hMB_lt; omega
        refine ⟨{M}, {B}, Finset.singleton_subset_iff.mpr hM_elim, Finset.singleton_subset_iff.mpr hB_elim,
          by simp [hBM.symm], fun u hu => by rw [Finset.mem_singleton.mp hu]; exact ⟨c_M, hM_const⟩, ?_⟩
        rw [Finset.card_singleton, Finset.card_singleton]; omega
      · by_cases hl1 : 1 ≤ linDeg C v
        · have hnl2 : 2 ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize v)) := by unfold inDeg at hv3; omega
          obtain ⟨H, hHM, hHr⟩ := exists_other_reader_of_nlPortDeg_ge_two C.nl (fun u => (hnorm.hN1c u).1)
            (.input (Fin.castAdd C.linSize v)) hnl2 M
          obtain ⟨K_g, K_o, h1, h2, h3, h4, h5⟩ := gate_gain_13_of_const_M_and_reader C Q hnorm Q' hS hf b
            lin' inMap gateOv hcomp' M H hHM c_M hM_elim hM_const (.input (Fin.castAdd C.linSize v)) (by simp) a hv_const hHr
          exact ⟨K_g, K_o, h1, h2, h3, h4, by omega⟩
        · have hnl3 : 3 ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize v)) := by unfold inDeg at hv3; omega
          obtain ⟨H₁, H₂, h1M, h2M, h12, hHr1, hHr2⟩ :=
            exists_two_other_readers_of_nlPortDeg_ge_three C.nl (fun u => (hnorm.hN1c u).1)
              (.input (Fin.castAdd C.linSize v)) hnl3 M
          obtain ⟨K_g, K_o, h1, h2, h3, h4, h5⟩ := gate_gain_17_of_const_M_and_two_readers C Q hnorm Q' hS hf b
            lin' inMap gateOv hcomp' M H₁ H₂ h1M h2M h12 c_M hM_elim hM_const
            (Fin.castAdd C.linSize v) a hv_const hHr1 hHr2
          exact ⟨K_g, K_o, h1, h2, h3, h4, by omega⟩
    obtain ⟨K_good, K_other, hKg, hKo, hKd, hKc, hgain⟩ := hK_ex
    have hvw_v : 9 ≤ varWeight C Q v := varWeight_ge_nine C Q v (by omega)
    have hQ'_rhs : Q'.rhsSet ⊆ Q.rhsSet := Finset.erase_subset v Q.rhsSet
    have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' (linDeg C v) hdLin
      K_good K_other hKg hKo hKd {v} ∅ ∅ ∅ (by simp)
      (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hv_dead)
      (fun _ h => by cases h) (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0)
      (fun _ h => by cases h) hDead_pres
      (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu)
      (fun u hu z _ _ _ _ hhit _ => by
        obtain ⟨c_u, hcu⟩ := hKc u hu; rw [hcu] at hhit; simp at hhit)
    simp only [Finset.sum_singleton, Finset.card_empty, Finset.empty_inter, add_zero] at hdrop
    exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
  -- Dispatch C1, C2, and C3!
  rcases hcond with hx1 | hy1 | hx3 | hy3 | hM2
  · exact do_C1 y x hxy.symm (Or.inr hMr) (Or.inl hMl) hx1
  · exact do_C1 x y hxy (Or.inl hMl) (Or.inr hMr) hy1
  · exact do_C2 x (Or.inl hMl) hx3
  · exact do_C2 y (Or.inr hMr) hy3
  · -- Case C3 (`2 ≤ wireUseCount C (.gate M)`): peel off `inDeg x = 1` if needed, else `2 ≤ inDeg x`!
    by_cases hx1 : inDeg C x = 1
    · exact do_C1 y x hxy.symm (Or.inr hMr) (Or.inl hMl) hx1
    · have ⟨_, hx_ge1, hx_free⟩ := hMread_in x (Or.inl hMl)
      have hx2 : 2 ≤ inDeg C x := by omega
      obtain ⟨a, c_m, hctrl, _⟩ := andType_exists_controlling_left hMand
      obtain ⟨L', lin', inMap, hdLin, hlin_x, hlin_forb, hin_x, hzero_x, huniq_forb, hin_ev, _⟩ :=
        build_const_step C Q hnorm.hN1d x hx_free a (stepForb C Q) (stepForb_linDeg_zero C Q hnorm.hN4)
          none (fun _ _ h => by cases h)
      let Q' := Q.addConst x hx_free a
      let gateOv : Fin C.nlSize → Option Bool := fun _ => none
      let C' := C.simplifyWith lin' inMap gateOv
      let S_ov := b2SimplifyProgramOv inMap gateOv C.nl
      have hcomp' : ∀ z ∈ Q'.variety, C'.eval z = xor b (f z) := by
        intro z hz
        rw [C.eval_simplifyWith lin' inMap gateOv z (hin_ev z hz) (fun _ _ h => by cases h)]
        exact hcomp z (Q.variety_addConst_subset x hx_free a hz).1
      have ⟨hx_dead, hDead_pres, hFree_lin, hFree_inMap⟩ :=
        dead_pres_of_stepForb C Q lin' inMap gateOv x hlin_x hlin_forb hzero_x huniq_forb
      have hdead' : ∀ i ∈ Q'.elimSet, inDeg C' i = 0 := by
        intro i hi; change i ∈ insert x Q.elimSet at hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hx_dead
        · exact hDead_pres i (hdead i hi')
      have hx_const : S_ov.env (.input (Fin.castAdd C.linSize x)) = .const a :=
        b2SimplifyProgramOv_env_input_const inMap gateOv C.nl (Fin.castAdd C.linSize x) a hin_x
      have ⟨hM_elim, c_M, hM_const⟩ :=
        b2SimplifyProgramOv_env_const_of_left_ctrl inMap gateOv C.nl M a c_m (by rw [hMl, hx_const]) hctrl
      have hM_out0 := outUses_eq_zero_of_const_env C Q' hS hf b lin' inMap gateOv hcomp' (.gate M) c_M hM_const
      have hx_out0 := outUses_eq_zero_of_const_env C Q' hS hf b lin' inMap gateOv hcomp'
        (.input (Fin.castAdd C.linSize x)) a hx_const
      have hM_nl2 : 2 ≤ nlPortDeg C.nl (.gate M) := by unfold wireUseCount at hM2; omega
      obtain ⟨B₁, B₂, h12, hB1_r, hB2_r⟩ :=
        exists_two_readers_of_nlPortDeg_ge_two C.nl (fun u => (hnorm.hN1c u).1) (.gate M) hM_nl2
      have hK_ex : ∃ K_good K_other : Finset (Fin C.nlSize),
          K_good ⊆ S_ov.eliminated ∧ K_other ⊆ S_ov.eliminated ∧ Disjoint K_good K_other ∧
          (∀ u ∈ K_good, ∃ c : Bool, S_ov.env (.gate u) = .const c) ∧
          17 ≤ 5 * linDeg C x + 5 * K_good.card + 4 * K_other.card := by
        by_cases hxl1 : 1 ≤ linDeg C x
        · have hlt1 : M.val < B₁.val := by
            rcases hB1_r with hl | hr <;> [have := C.nl.lines_left_lt B₁; have := C.nl.lines_right_lt B₁] <;>
              [rw [hl] at this; rw [hr] at this] <;> exact this
          have hlt2 : M.val < B₂.val := by
            rcases hB2_r with hl | hr <;> [have := C.nl.lines_left_lt B₂; have := C.nl.lines_right_lt B₂] <;>
              [rw [hl] at this; rw [hr] at this] <;> exact this
          have h1M : B₁ ≠ M := fun h => by rw [h] at hlt1; omega
          have h2M : B₂ ≠ M := fun h => by rw [h] at hlt2; omega
          have hB1_el : B₁ ∈ S_ov.eliminated := b2SimplifyProgramOv_mem_elim_of_arg_const inMap gateOv C.nl B₁ c_M
            (by rcases hB1_r with hl | hr <;> [exact Or.inl (by rw [hl, hM_const]); exact Or.inr (by rw [hr, hM_const])])
          have hB2_el : B₂ ∈ S_ov.eliminated := b2SimplifyProgramOv_mem_elim_of_arg_const inMap gateOv C.nl B₂ c_M
            (by rcases hB2_r with hl | hr <;> [exact Or.inl (by rw [hl, hM_const]); exact Or.inr (by rw [hr, hM_const])])
          refine ⟨{M}, {B₁, B₂}, Finset.singleton_subset_iff.mpr hM_elim, ?_, ?_,
            fun u hu => by rw [Finset.mem_singleton.mp hu]; exact ⟨c_M, hM_const⟩, ?_⟩
          · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> assumption
          · rw [Finset.disjoint_singleton_left]; simp [h1M.symm, h2M.symm]
          · rw [Finset.card_singleton, Finset.card_pair h12]; omega
        · have hnl2 : 2 ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize x)) := by unfold inDeg at hx2; omega
          obtain ⟨H, hHM, hHr⟩ := exists_other_reader_of_nlPortDeg_ge_two C.nl (fun u => (hnorm.hN1c u).1)
            (.input (Fin.castAdd C.linSize x)) hnl2 M
          obtain ⟨K_g, K_o, h1, h2, h3, h4, h5⟩ := gate_gain_17_of_const_M_two_consumers_and_reader C Q hnorm Q'
            hS hf b lin' inMap gateOv hcomp' M B₁ B₂ H h12 hHM c_M hM_elim hM_const hB1_r hB2_r
            (Fin.castAdd C.linSize x) a hx_const hHr
          exact ⟨K_g, K_o, h1, h2, h3, h4, by omega⟩
      obtain ⟨K_good, K_other, hKg, hKo, hKd, hKc, hgain⟩ := hK_ex
      have hvw_x : 9 ≤ varWeight C Q x := varWeight_ge_nine C Q x hx2
      have hQ'_rhs : Q'.rhsSet ⊆ Q.rhsSet := Finset.erase_subset x Q.rhsSet
      have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' (linDeg C x) hdLin
        K_good K_other hKg hKo hKd {x} ∅ ∅ ∅ (by simp)
        (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hx_dead)
        (fun _ h => by cases h) (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0)
        (fun _ h => by cases h) hDead_pres
        (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu)
        (fun u hu z _ _ _ _ hhit _ => by
          obtain ⟨c_u, hcu⟩ := hKc u hu; rw [hcu] at hhit; simp at hhit)
      simp only [Finset.sum_singleton, Finset.card_empty, Finset.empty_inter, add_zero] at hdrop
      exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩

/-- **Case C5 (`P4-AND` & `P4B-2` — Paul's `N6` Payoff!):**
`M = ⟨0, hpos⟩` reads `x ≠ y` (`2 ≤ inDeg x, 2 ≤ inDeg y`), has sole consumer `B` (`wireUseCount M = 1`)
which reads `z ∈ freeDeg1Inputs C Q` AND has `2 ≤ wireUseCount C (.gate B)`.
- If `B` is `AND`-type: `const(z := ctrl(B))` + `M'` dead (`n1_delete_dead_nlGate`) ⇒ **`ΔΨ ≥ 26 ≥ 25`**!
- If `B` is `XOR`-type: `quad(z ← M ⊕ c_B)` + **`hnorm.hN6`** + `M'` dead ⇒ **`ΔΨ ≥ 25`**! -/
theorem step_case_C5_P4 {n S d : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (hnorm : IsNormalizedN1N6 C Q) (hS : S + d < n)
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f n d) (b : Bool)
    (hdead : ∀ i ∈ Q.elimSet, inDeg C i = 0)
    (hcomp : ∀ x ∈ Q.variety, C.eval x = xor b (f x))
    (hpos : 0 < C.nlSize) (x y z : Fin n) (hxy : x ≠ y)
    (hx2 : 2 ≤ inDeg C x) (hy2 : 2 ≤ inDeg C y)
    (hMand : isAndTypeB2Op (C.nl.lines ⟨0, hpos⟩).op = true)
    (hMl : (C.nl.lines ⟨0, hpos⟩).left = .input (Fin.castAdd C.linSize x))
    (hMr : (C.nl.lines ⟨0, hpos⟩).right = .input (Fin.castAdd C.linSize y))
    (hM_use1 : wireUseCount C (.gate ⟨0, hpos⟩) = 1)
    (B : Fin C.nlSize) (hz_free : z ∈ freeDeg1Inputs C Q)
    (hB_read : ((C.nl.lines B).left = .gate ⟨0, hpos⟩ ∧
                (C.nl.lines B).right = .input (Fin.castAdd C.linSize z)) ∨
               ((C.nl.lines B).left = .input (Fin.castAdd C.linSize z) ∧
                (C.nl.lines B).right = .gate ⟨0, hpos⟩))
    (hB_use2 : 2 ≤ wireUseCount C (.gate B)) :
    HasQuadStep25 (d := d) C Q b := by
  classical
  let M : Fin C.nlSize := ⟨0, hpos⟩
  have hB_read_M : (C.nl.lines B).left = .gate M ∨ (C.nl.lines B).right = .gate M := by
    rcases hB_read with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
  have hB_read_z : (C.nl.lines B).left = .input (Fin.castAdd C.linSize z) ∨
      (C.nl.lines B).right = .input (Fin.castAdd C.linSize z) := by
    rcases hB_read with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2; exact Or.inl h1]
  have hMB_lt : M.val < B.val := by
    rcases hB_read_M with hl | hr
    · have := C.nl.lines_left_lt B; rw [hl] at this; exact this
    · have := C.nl.lines_right_lt B; rw [hr] at this; exact this
  have hBM : B ≠ M := fun h => by rw [h] at hMB_lt; omega
  have hM_nl_ge1 : 1 ≤ nlPortDeg C.nl (.gate M) := by
    have hle := Finset.single_le_sum (f := fun u : Fin C.nlSize =>
      (if (C.nl.lines u).left = .gate M then 1 else 0) +
      (if (C.nl.lines u).right = .gate M then 1 else 0))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ B)
    change _ ≤ nlPortDeg C.nl (.gate M) at hle
    rcases hB_read_M with hl | hr <;> [simp [hl] at hle; simp [hr] at hle] <;> omega
  have hM_nl1 : nlPortDeg C.nl (.gate M) = 1 := by
    change nlPortDeg C.nl (.gate M) + outUses C.out (.gate M) = 1 at hM_use1; omega
  have hM_out0 : outUses C.out (.gate M) = 0 := by
    change nlPortDeg C.nl (.gate M) + outUses C.out (.gate M) = 1 at hM_use1; omega
  have hM_sole : ∀ u : Fin C.nlSize, some u ≠ some B →
      (C.nl.lines u).left ≠ .gate M ∧ (C.nl.lines u).right ≠ .gate M := by
    intro u hu
    have hne : u ≠ B := fun h => hu (congrArg some h)
    have huniq := unique_reader_of_nlPortDeg_eq_one C.nl (.gate M) hM_nl1 B hB_read_M u
    exact ⟨fun h => hne (huniq (Or.inl h)), fun h => hne (huniq (Or.inr h))⟩
  have ⟨hz_deg1, hz_nrq⟩ := (Finset.mem_filter.mp hz_free).2
  have hz_lin0 : linDeg C z = 0 := hnorm.hN4 z hz_free
  have hz_nl_ge1 : 1 ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize z)) := by
    have hle := Finset.single_le_sum (f := fun u : Fin C.nlSize =>
      (if (C.nl.lines u).left = .input (Fin.castAdd C.linSize z) then 1 else 0) +
      (if (C.nl.lines u).right = .input (Fin.castAdd C.linSize z) then 1 else 0))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ B)
    change _ ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize z)) at hle
    rcases hB_read_z with hl | hr <;> [simp [hl] at hle; simp [hr] at hle] <;> omega
  have hz_nl1 : nlPortDeg C.nl (.input (Fin.castAdd C.linSize z)) = 1 := by unfold inDeg at hz_deg1; omega
  have hz_out0 : outUses C.out (.input (Fin.castAdd C.linSize z)) = 0 := by unfold inDeg at hz_deg1; omega
  have hz_not_elim : z ∉ Q.elimSet := fun hm => by have := hdead z hm; omega
  have hx_not_elim : x ∉ Q.elimSet := fun hm => by have := hdead x hm; omega
  have hy_not_elim : y ∉ Q.elimSet := fun hm => by have := hdead y hm; omega
  have hzx : z ≠ x := fun h => by rw [h] at hz_deg1; omega
  have hzy : z ≠ y := fun h => by rw [h] at hz_deg1; omega
  have hvw_z : 8 ≤ varWeight C Q z := varWeight_ge_eight C Q z (by omega)
  -- Helper to delete `M'` after `B` becomes `.const c_B` (with `inMap` keeping `x, y` distinct and `gateOv M = none`):
  have delete_dead_M' : ∀ (L' : ℕ) (lin' : LinLayer n L') (inMap : Fin (n + C.linSize) → B2SymWire (n + L') 0)
      (gateOv : Fin C.nlSize → Option Bool) (Q' : TriangularQuadSystem n (S + 1)) (c_B : Bool),
      gateOv M = none →
      inMap (Fin.castAdd C.linSize x) = .wire false (.input (Fin.castAdd L' x)) →
      inMap (Fin.castAdd C.linSize y) = .wire false (.input (Fin.castAdd L' y)) →
      (b2SimplifyProgramOv inMap gateOv C.nl).env (.gate B) = .const c_B →
      ∃ C'' : LinPrefixB2Circuit n,
        quadPot C'' Q' + 5 ≤ quadPot (C.simplifyWith lin' inMap gateOv) Q' ∧
        (∀ i : Fin n, inDeg (C.simplifyWith lin' inMap gateOv) i = 0 → inDeg C'' i = 0) ∧
        (∀ v : Fin n → Bool, C''.eval v = (C.simplifyWith lin' inMap gateOv).eval v) := by
    intro L' lin' inMap gateOv Q' c_B hgovM hmx hmy hB_c
    have hM_kept : M ∉ (b2SimplifyProgramOv inMap gateOv C.nl).eliminated :=
      b2SimplifyProgramOv_keep_gate_zero_pos inMap hpos gateOv C.nl
        (Fin.castAdd C.linSize x) (Fin.castAdd C.linSize y) false false
        (Fin.castAdd L' x) (Fin.castAdd L' y) hgovM hMl hMr (hnorm.hN1c M).2 hmx hmy
        (fun h => hxy (Fin.ext (by simpa using congrArg Fin.val h)))
    obtain ⟨M', hM'_env, hM'_deg0, hM'_other⟩ :=
      b2SimplifyProgramOv_dead_of_sole_consumer_const inMap gateOv C.nl M (some B) c_B
        hM_kept (fun b_g hb => by injection hb with h; rw [← h]; exact hB_c) hM_sole
    have hM'_out0 : outUses (C.simplifyWith lin' inMap gateOv).out (.gate M') = 0 := by
      change outUses (b2SymWireSubst (b2SimplifyProgramOv inMap gateOv C.nl).env C.out) (.gate M') = 0
      cases hout : C.out with
      | const _ => rfl
      | wire neg w =>
          cases w with
          | input a =>
              have h0 := symHitsGate_env_input_eq_zero inMap C.nl gateOv a M'
              simp only [b2SymWireSubst]
              cases he : (b2SimplifyProgramOv inMap gateOv C.nl).env (.input a) with
              | const _ => rfl
              | wire _ w' =>
                  rw [he] at h0; cases w' with
                  | input _ => rfl
                  | gate u => simp only [outUses, symHitsGate, B2Wire.gate.injEq] at h0 ⊢; split_ifs at h0 ⊢; omega
          | gate u =>
              have huM : u ≠ M := fun h => by rw [hout, h] at hM_out0; simp [outUses] at hM_out0
              have h0 := hM'_other u huM
              simp only [b2SymWireSubst]
              cases he : (b2SimplifyProgramOv inMap gateOv C.nl).env (.gate u) with
              | const _ => rfl
              | wire _ w' =>
                  rw [he] at h0; cases w' with
                  | input _ => rfl
                  | gate v => simp only [outUses, symHitsGate, B2Wire.gate.injEq] at h0 ⊢; split_ifs at h0 ⊢; omega
    have hM'_use0 : wireUseCount (C.simplifyWith lin' inMap gateOv) (.gate M') = 0 := by
      unfold wireUseCount; change nlPortDeg (b2SimplifyProgramOv inMap gateOv C.nl).program (.gate M') + _ = 0; omega
    obtain ⟨C'', _, hind, hp, hev⟩ := n1_delete_dead_nlGate (C.simplifyWith lin' inMap gateOv) Q' M' hM'_use0
    exact ⟨C'', hp, fun i hi => by have := hind i; omega, hev⟩
  -- Split on whether `B` is `AND`-type (`P4-AND`) or `XOR`-type (`P4B-2`, Paul's `N6` Payoff)!
  rcases (isEssentialB2Op_iff_linear_or_andType (C.nl.lines B).op).mp (hnorm.hN1c B).2 with hB_lin | hB_and
  · -- **SUBCASE C5b (`P4B-2`): `B` IS `XOR`-TYPE (`isLinearB2Op = true`)!**
    obtain ⟨c₀, hB_op⟩ := linear_eq_xor_const hB_lin
    obtain ⟨c_m, a_m, b_m, hM_op⟩ := andType_eq_and_affine hMand
    -- Helper: given ANY target constant `c_B : Bool`, construct `Q'` via `Q.addQuad` and simplify with `idInMap` + `gateOv B = some c_B`!
    let idInMap : Fin (n + C.linSize) → B2SymWire (n + C.linSize) 0 := fun a => .wire false (.input a)
    have build_quad_cB : ∀ (c_B : Bool),
        ∃ (Q' : TriangularQuadSystem n (S + 1)),
          Q'.elimSet = insert z Q.elimSet ∧
          Q'.rhsSet = Q.rhsSet ∪ {x, y} ∧
          (let gateOv : Fin C.nlSize → Option Bool := fun u => if u = B then some c_B else none
           let C' := C.simplifyWith C.lin idInMap gateOv
           (∀ v ∈ Q'.variety, C'.eval v = xor b (f v)) ∧
           (∀ i ∈ Q'.elimSet, inDeg C' i = 0) ∧
           inDeg C' z = 0 ∧
           (∀ i : Fin n, inDeg C i = 0 → inDeg C' i = 0) ∧
           (∀ u ∈ freeDeg1Inputs C Q, linDeg C' u ≤ linDeg C u) ∧
           (∀ u ∈ freeDeg1Inputs C Q, ∀ a : Fin (n + C.linSize),
             symHits (Fin.castAdd C.linSize u) (idInMap a) = 1 → a = Fin.castAdd C.linSize u)) := by
      intro c_B
      let c_q : Bool := xor c_B (xor c₀ c_m)
      let q : QuadPoly n := (QuadPoly.mulAffine a_m {x} b_m {y}).add (QuadPoly.ofConst c_q)
      have hx_ni : x ∉ insert z Q.elimSet := by simp [hzx.symm, hx_not_elim]
      have hy_ni : y ∉ insert z Q.elimSet := by simp [hzy.symm, hy_not_elim]
      have hq_lin : q.lin ⊆ (insert z Q.elimSet)ᶜ := by
        intro i hi
        simp only [q, QuadPoly.add, QuadPoly.mulAffine, QuadPoly.ofConst] at hi
        rcases Finset.mem_symmDiff.mp hi with ⟨h0, _⟩ | ⟨hbot, _⟩
        · rcases Finset.mem_symmDiff.mp h0 with ⟨h1, _⟩ | ⟨h2, _⟩
          · split_ifs at h1
            · rw [Finset.mem_singleton.mp h1]; exact Finset.mem_compl.mpr hx_ni
            · exact absurd h1 (Finset.notMem_empty _)
          · split_ifs at h2
            · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_compl.mpr hy_ni
            · exact absurd h2 (Finset.notMem_empty _)
        · exact absurd hbot (Finset.notMem_empty _)
      have hq_quad : ∀ uv ∈ q.quad, uv.1 ∈ ({x, y} : Finset (Fin n)) ∧ uv.2 ∈ ({x, y} : Finset (Fin n)) := by
        intro uv huv
        simp only [q, QuadPoly.add, QuadPoly.mulAffine, QuadPoly.ofConst] at huv
        rcases Finset.mem_symmDiff.mp huv with ⟨h1, _⟩ | ⟨hbot, _⟩
        · have ⟨h1a, h1b⟩ := Finset.mem_product.mp h1
          rw [Finset.mem_singleton] at h1a h1b
          exact ⟨by simp [h1a], by simp [h1b]⟩
        · exact absurd hbot (Finset.notMem_empty _)
      let Q' := Q.addQuad z hz_not_elim hz_nrq x y hx_ni hy_ni q hq_lin hq_quad
      let gateOv : Fin C.nlSize → Option Bool := fun u => if u = B then some c_B else none
      let C' := C.simplifyWith C.lin idInMap gateOv
      let S_ov := b2SimplifyProgramOv idInMap gateOv C.nl
      have hB_ov : gateOv B = some c_B := by simp [gateOv]
      have ⟨hB_elim, hB_const⟩ := b2SimplifyProgramOv_mem_elim_of_ov idInMap gateOv C.nl B c_B hB_ov
      have hid_uniq : ∀ (i : Fin n) (a : Fin (n + C.linSize)),
          symHits (Fin.castAdd C.linSize i) (idInMap a) = 1 → a = Fin.castAdd C.linSize i := by
        intro i a h1
        simp only [idInMap, symHits] at h1
        split_ifs at h1 with heq; exact heq
      have hcomp' : ∀ v ∈ Q'.variety, C'.eval v = xor b (f v) := by
        intro v hv
        have ⟨hvQ, hvz⟩ := Q.variety_addQuad_subset z hz_not_elim hz_nrq x y hx_ni hy_ni q hq_lin hq_quad hv
        rw [C.eval_simplifyWith C.lin idInMap gateOv v (fun a => by simp [idInMap, B2SymWire.eval])]
        · exact hcomp v hvQ
        · intro u bu hu
          simp only [gateOv] at hu
          split_ifs at hu with huB
          injection hu with hbu; subst u; subst bu
          -- Compute `C.nl.eval (linInputVec C.lin v) B = c_B` from `v z = q.eval v`!
          have hM_ev : C.nl.eval (linInputVec C.lin v) M = xor c_m ((xor a_m (v x)) && (xor b_m (v y))) := by
            rw [B2Program.eval_eq_lines, hMl, hMr, B2Program.trace_input, B2Program.trace_input,
                linInputVec_castAdd, linInputVec_castAdd, hM_op]
          have hB_ev : C.nl.eval (linInputVec C.lin v) B = xor c₀ (xor (C.nl.eval (linInputVec C.lin v) M) (v z)) := by
            rw [B2Program.eval_eq_lines, hB_op]
            rcases hB_read with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2, B2Program.trace_gate, B2Program.trace_input, linInputVec_castAdd]
            · rw [h1, h2, B2Program.trace_gate, B2Program.trace_input, linInputVec_castAdd, Bool.xor_comm (v z)]
          have hq_ev : q.eval v = xor c_q ((xor a_m (v x)) && (xor b_m (v y))) := by
            apply boolToZ2_injective
            rw [QuadPoly.eval, boolToZ2_z2ToBool, QuadPoly.evalZ2_add, QuadPoly.evalZ2_mulAffine,
                QuadPoly.evalZ2_ofConst, Finset.sum_singleton, Finset.sum_singleton]
            cases c_q <;> cases a_m <;> cases b_m <;> cases v x <;> cases v y <;> decide
          rw [hB_ev, hM_ev, hvz, hq_ev]
          cases c_B <;> cases c₀ <;> cases c_m <;> cases a_m <;> cases b_m <;> cases v x <;> cases v y <;> decide
      have ⟨hall0_z, hnl'_z⟩ := b2SimplifyProgramOv_unique_source_no_hit idInMap gateOv C.nl
        (Fin.castAdd C.linSize z) (Fin.castAdd C.linSize z) (hid_uniq z) B
        (unique_reader_of_nlPortDeg_eq_one C.nl (.input (Fin.castAdd C.linSize z)) hz_nl1 B hB_read_z)
        (by
          rcases hB_read with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (by rw [h1]; simp)
          · exact Or.inr (by rw [h2]; simp))
        (by rw [hB_const]; rfl)
      simp only [hB_elim, ↓reduceIte] at hnl'_z
      have hz_dead : inDeg C' z = 0 := by
        rw [inDeg_eq_zero_iff]
        refine ⟨hz_lin0,
          by change nlPortDeg (b2SimplifyProgramOv idInMap gateOv C.nl).program (.input (Fin.castAdd C.linSize z)) = 0; omega,
          outUses_simplifyWith_eq_zero_of_hits_zero C C.lin idInMap gateOv
            (Fin.castAdd C.linSize z) (Fin.castAdd C.linSize z) (hid_uniq z) hz_out0 (fun u => Or.inr (hall0_z u))⟩
      have hDead_pres : ∀ i : Fin n, inDeg C i = 0 → inDeg C' i = 0 := fun i hi =>
        inDeg_simplifyWith_eq_zero C C.lin idInMap gateOv i hi
          ((inDeg_eq_zero_iff C i).mp hi).1 (hid_uniq i)
      have hdead' : ∀ i ∈ Q'.elimSet, inDeg C' i = 0 := by
        intro i hi; change i ∈ insert z Q.elimSet at hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hz_dead
        · exact hDead_pres i (hdead i hi')
      exact ⟨Q', rfl, rfl, hcomp', hdead', hz_dead, hDead_pres, fun _ _ => le_refl _, fun u _ => hid_uniq u⟩
    -- First deduce `outUses C.out (.gate B) = 0` from `build_quad_cB false`!
    have hB_out0 : outUses C.out (.gate B) = 0 := by
      obtain ⟨Q₀, _, _, hcomp₀, _⟩ := build_quad_cB false
      let gateOv₀ : Fin C.nlSize → Option Bool := fun u => if u = B then some false else none
      have ⟨_, hBc₀⟩ := b2SimplifyProgramOv_mem_elim_of_ov idInMap gateOv₀ C.nl B false (by simp [gateOv₀])
      exact outUses_eq_zero_of_const_env C Q₀ hS hf b C.lin idInMap gateOv₀ hcomp₀ (.gate B) false hBc₀
    have hB_nl2 : 2 ≤ nlPortDeg C.nl (.gate B) := by unfold wireUseCount at hB_use2; omega
    -- Helper to finish `P4B-2` once `(c_B, K_good, K_other)` with `5*K_good + 4*K_other ≥ 14` is chosen!
    have finish_P4B2 : ∀ (c_B : Bool)
        (Q' : TriangularQuadSystem n (S + 1)),
        Q'.elimSet = insert z Q.elimSet →
        Q'.rhsSet = Q.rhsSet ∪ {x, y} →
        let gateOv : Fin C.nlSize → Option Bool := fun u => if u = B then some c_B else none
        let C' := C.simplifyWith C.lin idInMap gateOv
        let S_ov := b2SimplifyProgramOv idInMap gateOv C.nl
        (∀ v ∈ Q'.variety, C'.eval v = xor b (f v)) →
        (∀ i ∈ Q'.elimSet, inDeg C' i = 0) →
        inDeg C' z = 0 →
        (∀ i : Fin n, inDeg C i = 0 → inDeg C' i = 0) →
        (∀ u ∈ freeDeg1Inputs C Q, linDeg C' u ≤ linDeg C u) →
        (∀ u ∈ freeDeg1Inputs C Q, ∀ a : Fin (n + C.linSize),
          symHits (Fin.castAdd C.linSize u) (idInMap a) = 1 → a = Fin.castAdd C.linSize u) →
        ∀ (K_good K_other : Finset (Fin C.nlSize)),
          K_good ⊆ S_ov.eliminated → K_other ⊆ S_ov.eliminated → Disjoint K_good K_other →
          (∀ u ∈ K_good, ∀ w ∈ freeDeg1Inputs C Q, w ≠ z →
            symHits (Fin.castAdd C.linSize w) (S_ov.env (.gate u)) = 1 →
            ((C.nl.lines u).left = .input (Fin.castAdd C.linSize w) ∨
             (C.nl.lines u).right = .input (Fin.castAdd C.linSize w)) → False) →
          14 ≤ 5 * K_good.card + 4 * K_other.card →
          HasQuadStep25 (d := d) C Q b := by
      intro c_B Q' hQe hQr gateOv C' S_ov hcomp' hdead' hz_dead hDead_pres hFree_lin hFree_inMap
        K_good K_other hKg hKo hKd hGood hKgain
      have hMarked_card : ({x, y} : Finset (Fin n)).card ≤ 2 := by rw [Finset.card_pair hxy]
      have hdrop := quadPot_drop_of_simplifyWith C Q C.lin idInMap gateOv Q' 0 (by omega)
        K_good K_other hKg hKo hKd {z} ∅ ∅ {x, y} (by simp)
        (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hz_dead)
        (fun _ h => by cases h)
        (fun i hr' hr0 => by rw [hQr] at hr'; rcases Finset.mem_union.mp hr' with h | h; exact absurd h hr0; exact h)
        (fun i hi => by simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl <;> assumption)
        hDead_pres (fun w hw _ => hFree_lin w hw) (fun w hw _ => hFree_inMap w hw)
        (fun u hu w hw hwnd _ _ hhit hread =>
          hGood u hu w hw (fun h => hwnd (by simp [h])) hhit hread)
      simp only [Finset.sum_singleton, Finset.card_empty, Finset.empty_inter, mul_zero, add_zero] at hdrop
      have ⟨_, hB_c⟩ := b2SimplifyProgramOv_mem_elim_of_ov idInMap gateOv C.nl B c_B (by simp [gateOv])
      obtain ⟨C'', hp'', hd'', hev''⟩ := delete_dead_M' C.linSize C.lin idInMap gateOv Q' c_B
        (by simp [gateOv, hBM.symm]) rfl rfl hB_c
      exact ⟨C'', Q', f, hf, by omega, fun i hi => hd'' i (hdead' i hi),
        fun v hv => by rw [hev'' v]; exact hcomp' v hv⟩
    by_cases hB_nl3 : 3 ≤ nlPortDeg C.nl (.gate B)
    · -- Subcase 5b-1: `3 ≤ nlPortDeg B` ⇒ `B (+5) + C₁, C₂, C₃ (+12) = 17 ≥ 14`!
      obtain ⟨Q', hQe, hQr, hcomp', hdead', hz_dead, hDp, hFl, hFi⟩ := build_quad_cB false
      let gateOv : Fin C.nlSize → Option Bool := fun u => if u = B then some false else none
      let S_ov := b2SimplifyProgramOv idInMap gateOv C.nl
      have ⟨hB_elim, hB_const⟩ := b2SimplifyProgramOv_mem_elim_of_ov idInMap gateOv C.nl B false (by simp [gateOv])
      obtain ⟨C₁, C₂, C₃, h12, h13, h23, hC1, hC2, hC3⟩ :=
        exists_three_readers_of_nlPortDeg_ge_three C.nl (fun u => (hnorm.hN1c u).1) (.gate B) hB_nl3
      have hgt : ∀ u : Fin C.nlSize, ((C.nl.lines u).left = .gate B ∨ (C.nl.lines u).right = .gate B) →
          u ≠ B ∧ u ∈ S_ov.eliminated := by
        intro u hu
        have hlt : B.val < u.val := by
          rcases hu with hl | hr <;> [have := C.nl.lines_left_lt u; have := C.nl.lines_right_lt u] <;>
            [rw [hl] at this; rw [hr] at this] <;> exact this
        exact ⟨fun h => by rw [h] at hlt; omega,
          b2SimplifyProgramOv_mem_elim_of_arg_const idInMap gateOv C.nl u false (by
            rcases hu with hl | hr <;> [exact Or.inl (by rw [hl, hB_const]); exact Or.inr (by rw [hr, hB_const])])⟩
      have ⟨h1B, h1e⟩ := hgt C₁ hC1
      have ⟨h2B, h2e⟩ := hgt C₂ hC2
      have ⟨h3B, h3e⟩ := hgt C₃ hC3
      refine finish_P4B2 false Q' hQe hQr hcomp' hdead' hz_dead hDp hFl hFi
        {B} {C₁, C₂, C₃} (Finset.singleton_subset_iff.mpr hB_elim)
        (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption)
        (by rw [Finset.disjoint_singleton_left]; simp [h1B.symm, h2B.symm, h3B.symm])
        (fun u hu _ _ _ hhit _ => by rw [Finset.mem_singleton.mp hu] at hhit; rw [hB_const] at hhit; simp at hhit) ?_
      have hc3 : ({C₁, C₂, C₃} : Finset (Fin C.nlSize)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      rw [Finset.card_singleton, hc3]; omega
    · -- Subcase 5b-2: `nlPortDeg B = 2` (consumers `C₁ ≠ C₂`)!
      have hB_eq2 : nlPortDeg C.nl (.gate B) = 2 := by omega
      obtain ⟨C₁, C₂, h12, hC1, hC2⟩ :=
        exists_two_readers_of_nlPortDeg_ge_two C.nl (fun u => (hnorm.hN1c u).1) (.gate B) hB_nl2
      have honly12 : ∀ v : Fin C.nlSize,
          ((C.nl.lines v).left = .gate B ∨ (C.nl.lines v).right = .gate B) → v = C₁ ∨ v = C₂ := by
        intro v hv
        by_contra hne; push Not at hne
        have hsub : ({C₁, C₂, v} : Finset (Fin C.nlSize)) ⊆
            Finset.univ.filter (fun u => (C.nl.lines u).left = .gate B ∨ (C.nl.lines u).right = .gate B) := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
        have hc3 : ({C₁, C₂, v} : Finset (Fin C.nlSize)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, Ne.symm hne.1]), Finset.card_pair (Ne.symm hne.2)]
        have hle := Finset.card_le_card hsub
        rw [hc3, ← nlPortDeg_eq_card_readers C.nl (fun u => (hnorm.hN1c u).1) (.gate B)] at hle; omega
      -- Helper if some consumer `C_a` of `B` is `AND`-type (pick `c_B := ctrl(C_a)` ⇒ `≥ 18 ≥ 14`)!
      have do_and_consumer : ∀ (C_a C_o : Fin C.nlSize), C_a ≠ C_o →
          ((C.nl.lines C_a).left = .gate B ∨ (C.nl.lines C_a).right = .gate B) →
          ((C.nl.lines C_o).left = .gate B ∨ (C.nl.lines C_o).right = .gate B) →
          isAndTypeB2Op (C.nl.lines C_a).op = true → HasQuadStep25 (d := d) C Q b := by
        intro C_a C_o hne hCa hCo hCa_and
        have hctrl_ex : ∃ c_B c_Ca : Bool,
            (((C.nl.lines C_a).left = .gate B ∧ ∀ b', (C.nl.lines C_a).op c_B b' = c_Ca) ∨
             ((C.nl.lines C_a).right = .gate B ∧ ∀ a', (C.nl.lines C_a).op a' c_B = c_Ca)) := by
          rcases hCa with hl | hr
          · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_left hCa_and; exact ⟨a, c, Or.inl ⟨hl, hc⟩⟩
          · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_right hCa_and; exact ⟨a, c, Or.inr ⟨hr, hc⟩⟩
        obtain ⟨c_B, c_Ca, hctrl⟩ := hctrl_ex
        obtain ⟨Q', hQe, hQr, hcomp', hdead', hz_dead, hDp, hFl, hFi⟩ := build_quad_cB c_B
        let gateOv : Fin C.nlSize → Option Bool := fun u => if u = B then some c_B else none
        let S_ov := b2SimplifyProgramOv idInMap gateOv C.nl
        have ⟨hB_elim, hB_const⟩ := b2SimplifyProgramOv_mem_elim_of_ov idInMap gateOv C.nl B c_B (by simp [gateOv])
        have ⟨hCa_elim, c_Ca', hCa_const⟩ : C_a ∈ S_ov.eliminated ∧ ∃ c', S_ov.env (.gate C_a) = .const c' := by
          rcases hctrl with ⟨hl, hc⟩ | ⟨hr, hc⟩
          · exact b2SimplifyProgramOv_env_const_of_left_ctrl idInMap gateOv C.nl C_a c_B c_Ca (by rw [hl, hB_const]) hc
          · exact b2SimplifyProgramOv_env_const_of_right_ctrl idInMap gateOv C.nl C_a c_B c_Ca (by rw [hr, hB_const]) hc
        have hlt_a : B.val < C_a.val := by
          rcases hCa with hl | hr <;> [have := C.nl.lines_left_lt C_a; have := C.nl.lines_right_lt C_a] <;>
            [rw [hl] at this; rw [hr] at this] <;> exact this
        have hlt_o : B.val < C_o.val := by
          rcases hCo with hl | hr <;> [have := C.nl.lines_left_lt C_o; have := C.nl.lines_right_lt C_o] <;>
            [rw [hl] at this; rw [hr] at this] <;> exact this
        have haB : C_a ≠ B := fun h => by rw [h] at hlt_a; omega
        have hoB : C_o ≠ B := fun h => by rw [h] at hlt_o; omega
        have hCo_elim : C_o ∈ S_ov.eliminated := b2SimplifyProgramOv_mem_elim_of_arg_const idInMap gateOv C.nl C_o c_B
          (by rcases hCo with hl | hr <;> [exact Or.inl (by rw [hl, hB_const]); exact Or.inr (by rw [hr, hB_const])])
        obtain ⟨D, hCD_lt, hD_r, hD_elim⟩ :=
          exists_consumer_of_const_env C Q hnorm Q' hS hf b C.lin idInMap gateOv hcomp' C_a c_Ca' hCa_const
        have hDB : D ≠ B := fun h => by rw [h] at hCD_lt; omega
        have hDCa : D ≠ C_a := fun h => by rw [h] at hCD_lt; omega
        by_cases hDCo : D = C_o
        · subst hDCo
          have ⟨_, c_D, hD_const⟩ : D ∈ S_ov.eliminated ∧ ∃ c_D, S_ov.env (.gate D) = .const c_D := by
            rcases hD_r with hDl | hDr <;> rcases hCo with hOl | hOr
            · exact absurd (B2Wire.gate.inj (hDl.symm.trans hOl)) haB
            · exact b2SimplifyProgramOv_env_const_of_both_const idInMap gateOv C.nl D c_Ca' c_B
                (by rw [hDl, hCa_const]) (by rw [hOr, hB_const])
            · exact b2SimplifyProgramOv_env_const_of_both_const idInMap gateOv C.nl D c_B c_Ca'
                (by rw [hOl, hB_const]) (by rw [hDr, hCa_const])
            · exact absurd (B2Wire.gate.inj (hDr.symm.trans hOr)) haB
          refine finish_P4B2 c_B Q' hQe hQr hcomp' hdead' hz_dead hDp hFl hFi
            {B, C_a, D} ∅
            (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption)
            (Finset.empty_subset _) (Finset.disjoint_empty_right _)
            (fun u hu _ _ _ hhit _ => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl
              · rw [hB_const] at hhit; simp at hhit
              · rw [hCa_const] at hhit; simp at hhit
              · rw [hD_const] at hhit; simp at hhit) ?_
          have hc3 : ({B, C_a, D} : Finset (Fin C.nlSize)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [haB.symm, hDB.symm]), Finset.card_pair hDCa.symm]
          rw [hc3, Finset.card_empty]; omega
        · refine finish_P4B2 c_B Q' hQe hQr hcomp' hdead' hz_dead hDp hFl hFi
            {B, C_a} {D, C_o}
            (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
            (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
            (by rw [Finset.disjoint_left]; intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
                rcases hu with rfl | rfl
                · push Not; exact ⟨hDB.symm, hoB.symm⟩
                · push Not; exact ⟨hDCa.symm, hne⟩)
            (fun u hu _ _ _ hhit _ => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> [rw [hB_const] at hhit; rw [hCa_const] at hhit] <;> simp at hhit) ?_
          rw [Finset.card_pair haB.symm, Finset.card_pair hDCo]; omega
      rcases (isEssentialB2Op_iff_linear_or_andType (C.nl.lines C₁).op).mp (hnorm.hN1c C₁).2 with hC1_lin | hC1_and
      · rcases (isEssentialB2Op_iff_linear_or_andType (C.nl.lines C₂).op).mp (hnorm.hN1c C₂).2 with hC2_lin | hC2_and
        · -- **PAUL'S `N6` PAYOFF (`hnorm.hN6`)!!** Both `C₁, C₂` are `XOR`-type ⇒ SOME `C_g ∈ {C₁, C₂}`
          -- does NOT read ANY `u ∈ freeDeg1Inputs C Q \ {z}` ⇒ `C_g ∈ K_good (+5)` ⇒ `8 + 10 + 4 + 5 - 2 = 25`!!
          have hex_good : ∃ C_g C_o : Fin C.nlSize, C_g ≠ C_o ∧
              ((C.nl.lines C_g).left = .gate B ∨ (C.nl.lines C_g).right = .gate B) ∧
              ((C.nl.lines C_o).left = .gate B ∨ (C.nl.lines C_o).right = .gate B) ∧
              ∀ w ∈ freeDeg1Inputs C Q, w ≠ z →
                (C.nl.lines C_g).left ≠ .input (Fin.castAdd C.linSize w) ∧
                (C.nl.lines C_g).right ≠ .input (Fin.castAdd C.linSize w) := by
            by_contra hno
            push Not at hno
            have h1 := hno C₁ C₂ h12 hC1 hC2
            have h2 := hno C₂ C₁ h12.symm hC2 hC1
            obtain ⟨u₁, hu₁_f, hu₁_nz, hu₁_r⟩ := h1
            obtain ⟨u₂, hu₂_f, hu₂_nz, hu₂_r⟩ := h2
            have hpair_of : ∀ (v : Fin C.nlSize) (u : Fin n),
                ((C.nl.lines v).left = .gate B ∨ (C.nl.lines v).right = .gate B) →
                ((C.nl.lines v).left = .input (Fin.castAdd C.linSize u) ∨
                 (C.nl.lines v).right = .input (Fin.castAdd C.linSize u)) →
                (((C.nl.lines v).left = .gate B ∧ (C.nl.lines v).right = .input (Fin.castAdd C.linSize u)) ∨
                 ((C.nl.lines v).left = .input (Fin.castAdd C.linSize u) ∧ (C.nl.lines v).right = .gate B)) := by
              intro v u hvB hvu
              rcases hvB with h1 | h2 <;> rcases hvu with h3 | h4
              · exact absurd (h1.symm.trans h3) (by simp)
              · exact Or.inl ⟨h1, h4⟩
              · exact Or.inr ⟨h3, h2⟩
              · exact absurd (h2.symm.trans h4) (by simp)
            exact hnorm.hN6 z hz_free B (.gate M) hB_lin hB_read (by simp) (fun _ h => by cases h) hB_out0
              (fun v hv => by
                rcases honly12 v hv with hv1 | hv2
                · rw [hv1]
                  exact ⟨hC1_lin, u₁, hu₁_f, hu₁_nz, hpair_of C₁ u₁ hC1 (by
                    by_cases hl : (C.nl.lines C₁).left = .input (Fin.castAdd C.linSize u₁)
                    · exact Or.inl hl
                    · exact Or.inr (hu₁_r hl))⟩
                · rw [hv2]
                  exact ⟨hC2_lin, u₂, hu₂_f, hu₂_nz, hpair_of C₂ u₂ hC2 (by
                    by_cases hl : (C.nl.lines C₂).left = .input (Fin.castAdd C.linSize u₂)
                    · exact Or.inl hl
                    · exact Or.inr (hu₂_r hl))⟩)
          obtain ⟨C_g, C_o, hgo, hCg, hCo, hCg_safe⟩ := hex_good
          obtain ⟨Q', hQe, hQr, hcomp', hdead', hz_dead, hDp, hFl, hFi⟩ := build_quad_cB false
          let gateOv : Fin C.nlSize → Option Bool := fun u => if u = B then some false else none
          let S_ov := b2SimplifyProgramOv idInMap gateOv C.nl
          have ⟨hB_elim, hB_const⟩ := b2SimplifyProgramOv_mem_elim_of_ov idInMap gateOv C.nl B false (by simp [gateOv])
          have hlt_g : B.val < C_g.val := by
            rcases hCg with hl | hr <;> [have := C.nl.lines_left_lt C_g; have := C.nl.lines_right_lt C_g] <;>
              [rw [hl] at this; rw [hr] at this] <;> exact this
          have hlt_o : B.val < C_o.val := by
            rcases hCo with hl | hr <;> [have := C.nl.lines_left_lt C_o; have := C.nl.lines_right_lt C_o] <;>
              [rw [hl] at this; rw [hr] at this] <;> exact this
          have hgB : C_g ≠ B := fun h => by rw [h] at hlt_g; omega
          have hoB : C_o ≠ B := fun h => by rw [h] at hlt_o; omega
          have hCg_elim : C_g ∈ S_ov.eliminated := b2SimplifyProgramOv_mem_elim_of_arg_const idInMap gateOv C.nl C_g false
            (by rcases hCg with hl | hr <;> [exact Or.inl (by rw [hl, hB_const]); exact Or.inr (by rw [hr, hB_const])])
          have hCo_elim : C_o ∈ S_ov.eliminated := b2SimplifyProgramOv_mem_elim_of_arg_const idInMap gateOv C.nl C_o false
            (by rcases hCo with hl | hr <;> [exact Or.inl (by rw [hl, hB_const]); exact Or.inr (by rw [hr, hB_const])])
          refine finish_P4B2 false Q' hQe hQr hcomp' hdead' hz_dead hDp hFl hFi
            {B, C_g} {C_o}
            (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
            (Finset.singleton_subset_iff.mpr hCo_elim)
            (by rw [Finset.disjoint_singleton_right]; simp [hoB, hgo.symm])
            (fun u hu w hw hwnz hhit hread => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · rw [hB_const] at hhit; simp at hhit
              · have ⟨h1, h2⟩ := hCg_safe w hw hwnz
                rcases hread with hl | hr <;> [exact h1 hl; exact h2 hr]) ?_
          rw [Finset.card_pair hgB.symm, Finset.card_singleton]
        · exact do_and_consumer C₂ C₁ h12.symm hC2 hC1 hC2_and
      · exact do_and_consumer C₁ C₂ h12 hC1 hC2 hC1_and
  · -- **SUBCASE C5a (`P4-AND`): `B` IS `AND`-TYPE (`isAndTypeB2Op = true`)!**
    have hctrl_ex : ∃ a_z c_B : Bool,
        (((C.nl.lines B).left = .input (Fin.castAdd C.linSize z) ∧ ∀ b', (C.nl.lines B).op a_z b' = c_B) ∨
         ((C.nl.lines B).right = .input (Fin.castAdd C.linSize z) ∧ ∀ a', (C.nl.lines B).op a' a_z = c_B)) := by
      rcases hB_read_z with hl | hr
      · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_left hB_and; exact ⟨a, c, Or.inl ⟨hl, hc⟩⟩
      · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_right hB_and; exact ⟨a, c, Or.inr ⟨hr, hc⟩⟩
    obtain ⟨a_z, c_B, hctrl⟩ := hctrl_ex
    let Q' := Q.addConst z hz_not_elim a_z
    let inMap : Fin (n + C.linSize) → B2SymWire (n + C.linSize) 0 := fun a =>
      if a = Fin.castAdd C.linSize z then .const a_z else .wire false (.input a)
    let gateOv : Fin C.nlSize → Option Bool := fun _ => none
    let C' := C.simplifyWith C.lin inMap gateOv
    let S_ov := b2SimplifyProgramOv inMap gateOv C.nl
    have hin_ev : ∀ v ∈ Q'.variety, ∀ a : Fin (n + C.linSize),
        (inMap a).eval .empty (linInputVec C.lin v) = linInputVec C.lin v a := by
      intro v hv a
      have hvz : v z = a_z := (Q.variety_addConst_subset z hz_not_elim a_z hv).2
      simp only [inMap]
      split_ifs with ha
      · rw [ha, linInputVec_castAdd, hvz]; rfl
      · simp [B2SymWire.eval]
    have hcomp' : ∀ v ∈ Q'.variety, C'.eval v = xor b (f v) := by
      intro v hv
      rw [C.eval_simplifyWith C.lin inMap gateOv v (hin_ev v hv) (fun _ _ h => by cases h)]
      exact hcomp v (Q.variety_addConst_subset z hz_not_elim a_z hv).1
    have hlin_z : ∀ r : Fin C.linSize, .inl z ∉ (C.lin.eqs r).wires := (linDeg_eq_zero_iff C z).mp hz_lin0
    have hzero_z : ∀ a : Fin (n + C.linSize), symHits (Fin.castAdd C.linSize z) (inMap a) = 0 := by
      intro a; simp only [inMap]; split_ifs with ha
      · rfl
      · simp [symHits, ha]
    have huniq_ne : ∀ i : Fin n, i ≠ z → ∀ a : Fin (n + C.linSize),
        symHits (Fin.castAdd C.linSize i) (inMap a) = 1 → a = Fin.castAdd C.linSize i := by
      intro i hiz a h1
      simp only [inMap] at h1
      split_ifs at h1 with ha
      · simp at h1
      · simp only [symHits] at h1; split_ifs at h1 with heq; exact heq
    have hz_dead : inDeg C' z = 0 :=
      inDeg_simplifyWith_eq_zero_of_all_zero C C.lin inMap gateOv z hlin_z hzero_z
    have hDead_pres : ∀ i : Fin n, inDeg C i = 0 → inDeg C' i = 0 := by
      intro i hi
      by_cases hiz : i = z
      · rw [hiz]; exact hz_dead
      · exact inDeg_simplifyWith_eq_zero C C.lin inMap gateOv i hi
          ((inDeg_eq_zero_iff C i).mp hi).1 (huniq_ne i hiz)
    have hdead' : ∀ i ∈ Q'.elimSet, inDeg C' i = 0 := by
      intro i hi; change i ∈ insert z Q.elimSet at hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hz_dead
      · exact hDead_pres i (hdead i hi')
    have hz_const : S_ov.env (.input (Fin.castAdd C.linSize z)) = .const a_z :=
      b2SimplifyProgramOv_env_input_const inMap gateOv C.nl (Fin.castAdd C.linSize z) a_z (by simp [inMap])
    have ⟨hB_elim, c_B', hB_const⟩ : B ∈ S_ov.eliminated ∧ ∃ c', S_ov.env (.gate B) = .const c' := by
      rcases hctrl with ⟨hl, hc⟩ | ⟨hr, hc⟩
      · exact b2SimplifyProgramOv_env_const_of_left_ctrl inMap gateOv C.nl B a_z c_B (by rw [hl, hz_const]) hc
      · exact b2SimplifyProgramOv_env_const_of_right_ctrl inMap gateOv C.nl B a_z c_B (by rw [hr, hz_const]) hc
    have hB_out0 := outUses_eq_zero_of_const_env C Q' hS hf b C.lin inMap gateOv hcomp' (.gate B) c_B' hB_const
    have hB_nl2 : 2 ≤ nlPortDeg C.nl (.gate B) := by unfold wireUseCount at hB_use2; omega
    obtain ⟨C₁, C₂, h12, hC1, hC2⟩ :=
      exists_two_readers_of_nlPortDeg_ge_two C.nl (fun u => (hnorm.hN1c u).1) (.gate B) hB_nl2
    have hlt1 : B.val < C₁.val := by
      rcases hC1 with hl | hr <;> [have := C.nl.lines_left_lt C₁; have := C.nl.lines_right_lt C₁] <;>
        [rw [hl] at this; rw [hr] at this] <;> exact this
    have hlt2 : B.val < C₂.val := by
      rcases hC2 with hl | hr <;> [have := C.nl.lines_left_lt C₂; have := C.nl.lines_right_lt C₂] <;>
        [rw [hl] at this; rw [hr] at this] <;> exact this
    have h1B : C₁ ≠ B := fun h => by rw [h] at hlt1; omega
    have h2B : C₂ ≠ B := fun h => by rw [h] at hlt2; omega
    have hC1_elim : C₁ ∈ S_ov.eliminated := b2SimplifyProgramOv_mem_elim_of_arg_const inMap gateOv C.nl C₁ c_B'
      (by rcases hC1 with hl | hr <;> [exact Or.inl (by rw [hl, hB_const]); exact Or.inr (by rw [hr, hB_const])])
    have hC2_elim : C₂ ∈ S_ov.eliminated := b2SimplifyProgramOv_mem_elim_of_arg_const inMap gateOv C.nl C₂ c_B'
      (by rcases hC2 with hl | hr <;> [exact Or.inl (by rw [hl, hB_const]); exact Or.inr (by rw [hr, hB_const])])
    have hQ'_rhs : Q'.rhsSet ⊆ Q.rhsSet := Finset.erase_subset z Q.rhsSet
    have hdrop := quadPot_drop_of_simplifyWith C Q C.lin inMap gateOv Q' 0 (by omega)
      {B} {C₁, C₂} (Finset.singleton_subset_iff.mpr hB_elim)
      (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
      (by rw [Finset.disjoint_singleton_left]; simp [h1B.symm, h2B.symm])
      {z} ∅ ∅ ∅ (by simp)
      (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hz_dead)
      (fun _ h => by cases h) (fun i hr' hr0 => absurd (hQ'_rhs hr') hr0)
      (fun _ h => by cases h) hDead_pres
      (fun _ _ _ => le_refl _)
      (fun u _ _ a ha => by
        by_cases huz : u = z
        · rw [huz] at ha; have := hzero_z a; omega
        · exact huniq_ne u huz a ha)
      (fun u hu _ _ _ _ _ hhit _ => by rw [Finset.mem_singleton.mp hu] at hhit; rw [hB_const] at hhit; simp at hhit)
    simp only [Finset.card_singleton, Finset.card_pair h12, Finset.sum_singleton, Finset.card_empty,
      Finset.empty_inter, mul_zero, add_zero] at hdrop
    have hmx : inMap (Fin.castAdd C.linSize x) = .wire false (.input (Fin.castAdd C.linSize x)) := by
      simp only [inMap]; split_ifs with h
      · exact absurd (Fin.ext (by simpa using congrArg Fin.val h)) hzx.symm
      · rfl
    have hmy : inMap (Fin.castAdd C.linSize y) = .wire false (.input (Fin.castAdd C.linSize y)) := by
      simp only [inMap]; split_ifs with h
      · exact absurd (Fin.ext (by simpa using congrArg Fin.val h)) hzy.symm
      · rfl
    obtain ⟨C'', hp'', hd'', hev''⟩ := delete_dead_M' C.linSize C.lin inMap gateOv Q' c_B' rfl hmx hmy hB_const
    exact ⟨C'', Q', f, hf, by omega, fun i hi => hd'' i (hdead' i hi),
      fun v hv => by rw [hev'' v]; exact hcomp' v hv⟩

/-- For any free primary input `v ∉ Q.elimSet` when `S + d < n`, `outUses C.out (.input (castAdd v)) = 0`! -/
theorem outUses_input_eq_zero_of_normalized {n S d : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (hS : S + d < n)
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f n d) (b : Bool)
    (hcomp : ∀ x ∈ Q.variety, C.eval x = xor b (f x))
    (v : Fin n) (hv : v ∉ Q.elimSet) :
    outUses C.out (.input (Fin.castAdd C.linSize v)) = 0 := by
  cases hout : C.out with
  | const _ => rfl
  | wire neg w =>
      simp only [outUses]
      by_cases heq : w = .input (Fin.castAdd C.linSize v)
      · subst heq; exfalso
        let Q' := Q.addConst v hv false
        obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := hf.nonconst_on_triangular Q' (by omega) (by omega)
        have hval : ∀ z ∈ Q'.variety, xor b (f z) = neg := by
          intro z hz
          have ⟨hzQ, hzv⟩ := Q.variety_addConst_subset v hv false hz
          have hc := hcomp z hzQ
          unfold LinPrefixB2Circuit.eval at hc
          rw [hout] at hc
          simp only [B2SymWire.eval, B2Program.trace_input, linInputVec_castAdd, hzv, Bool.xor_false] at hc
          exact hc.symm
        apply hne
        have heq' : xor b (f x₀) = xor b (f x₁) := (hval x₀ hx₀).trans (hval x₁ hx₁).symm
        cases b <;> cases h0 : f x₀ <;> cases h1 : f x₁ <;> simp_all
      · simp [heq]

/-- If gate `u₀ ∈ S_ov.eliminated` has ZERO nonlinear consumers (`nlPortDeg C.nl (.gate u₀) = 0`),
and every OTHER gate reading `s` is eliminated with `symHits t = 0`, then `nlPortDeg C'.nl (.input t) = 0`,
hence `inDeg C' y ≤ 1` whenever `linDeg C' y = 0`! -/
theorem nlPortDeg_eq_zero_of_sole_elim_no_consumers {m m' g : ℕ}
    (inMap : Fin m → B2SymWire m' 0) (gateOv : Fin g → Option Bool) (P : B2Program m g)
    (t : Fin m') (s : Fin m)
    (huniq_in : ∀ i : Fin m, symHits t (inMap i) = 1 → i = s)
    (u₀ : Fin g)
    (hu0_elim : u₀ ∈ (b2SimplifyProgramOv inMap gateOv P).eliminated)
    (hu0_no_cons : nlPortDeg P (.gate u₀) = 0)
    (hother_s_zero : ∀ u : Fin g, u ≠ u₀ →
      ((P.lines u).left = .input s ∨ (P.lines u).right = .input s) →
      u ∈ (b2SimplifyProgramOv inMap gateOv P).eliminated ∧
      symHits t ((b2SimplifyProgramOv inMap gateOv P).env (.gate u)) = 0) :
    nlPortDeg (b2SimplifyProgramOv inMap gateOv P).program (.input t) = 0 := by
  let S := b2SimplifyProgramOv inMap gateOv P
  have hno_read_u0 : ∀ u : Fin g, (P.lines u).left ≠ .gate u₀ ∧ (P.lines u).right ≠ .gate u₀ :=
    (nlPortDeg_eq_zero_iff P (.gate u₀)).mp hu0_no_cons
  have hother_zero : ∀ (idx : ℕ) (hidx : idx < g),
      (⟨idx, hidx⟩ : Fin g) ≠ u₀ → symHits t (S.env (.gate ⟨idx, hidx⟩)) = 0 := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx hne
        by_contra hh0
        have hh : symHits t (S.env (.gate ⟨idx, hidx⟩)) = 1 := by
          have := symHits_le_one t (S.env (.gate ⟨idx, hidx⟩)); omega
        have hpred := b2SimplifyProgramOv_symHits_gate_pred inMap t gateOv P ⟨idx, hidx⟩ hh
        have hbad : ∀ w : B2Wire m g, w = (P.lines ⟨idx, hidx⟩).left ∨ w = (P.lines ⟨idx, hidx⟩).right →
            symHits t (S.env w) ≠ 1 := by
          intro w hw h1
          cases w with
          | input i =>
              rw [b2SimplifyProgramOv_symHits_input] at h1
              have his := huniq_in i h1; subst his
              have hz := (hother_s_zero ⟨idx, hidx⟩ hne
                (by rcases hw with hl | hr <;> [exact Or.inl hl.symm; exact Or.inr hr.symm])).2
              dsimp only [S] at hh; omega
          | gate v =>
              have hvlt : v.val < idx := by
                rcases hw with hl | hr
                · have h := P.lines_left_lt ⟨idx, hidx⟩; rw [← hl] at h; exact h
                · have h := P.lines_right_lt ⟨idx, hidx⟩; rw [← hr] at h; exact h
              by_cases hvu0 : v = u₀
              · subst hvu0
                rcases hw with hl | hr
                · exact (hno_read_u0 ⟨idx, hidx⟩).1 hl.symm
                · exact (hno_read_u0 ⟨idx, hidx⟩).2 hr.symm
              · have hz := ih v.val hvlt v.isLt hvu0
                have hv_eq : (⟨v.val, v.isLt⟩ : Fin g) = v := Fin.eta v v.isLt
                rw [hv_eq] at hz; rw [hz] at h1; omega
        rcases hpred with hl | hr
        · exact hbad _ (Or.inl rfl) hl
        · exact hbad _ (Or.inr rfl) hr
  have hall_ne : ∀ u : Fin g, u ≠ u₀ → symHits t (S.env (.gate u)) = 0 :=
    fun u hne => hother_zero u.val u.isLt hne
  rw [b2SimplifyProgramOv_nlPortDeg_eq]
  refine Finset.sum_eq_zero fun u _ => ?_
  split_ifs with helim
  · rfl
  · have hu_ne : u ≠ u₀ := fun h => helim (h ▸ hu0_elim)
    have harg0 : ∀ w : B2Wire m g, w = (P.lines u).left ∨ w = (P.lines u).right → symHits t (S.env w) = 0 := by
      intro w hw
      cases w with
      | input i =>
          rw [b2SimplifyProgramOv_symHits_input]
          by_contra h0
          have h1 : symHits t (inMap i) = 1 := by have := symHits_le_one t (inMap i); omega
          have his := huniq_in i h1; subst his
          exact helim (hother_s_zero u hu_ne (by rcases hw with hl | hr <;> [exact Or.inl hl.symm; exact Or.inr hr.symm])).1
      | gate v =>
          by_cases hvu0 : v = u₀
          · subst hvu0
            rcases hw with hl | hr
            · exact absurd hl.symm (hno_read_u0 u).1
            · exact absurd hr.symm (hno_read_u0 u).2
          · exact hall_ne v hvu0
    rw [harg0 _ (Or.inl rfl), harg0 _ (Or.inr rfl)]; rfl

/-- **Not-Case-C5 Classification for `B` (`hGood_safe_of_not_C5`):**
If `B ∈ S_ov.eliminated` satisfies either "reads no `z ∈ freeDeg1Inputs C Q`" OR `wireUseCount C (.gate B) = 1`,
then EITHER `B` satisfies `hGood_safe` (`B ∈ K_good (+5)`), OR `B` has `outUses = 0`, `nlPortDeg = 1`,
and its unique consumer `D` (`B.val < D.val`) is in `S_ov.eliminated`! -/
theorem hGood_safe_of_not_C5 {n S L' : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (hnorm : IsNormalizedN1N6 C Q)
    (lin' : LinLayer n L') (inMap : Fin (n + C.linSize) → B2SymWire (n + L') 0)
    (gateOv : Fin C.nlSize → Option Bool)
    (hFree_lin : ∀ y ∈ freeDeg1Inputs C Q, linDeg (C.simplifyWith lin' inMap gateOv) y = 0)
    (hFree_inMap : ∀ y ∈ freeDeg1Inputs C Q, ∀ a : Fin (n + C.linSize),
      symHits (Fin.castAdd L' y) (inMap a) = 1 → a = Fin.castAdd C.linSize y)
    (B : Fin C.nlSize) (hB_elim : B ∈ (b2SimplifyProgramOv inMap gateOv C.nl).eliminated)
    (hnotC5 : (∀ z ∈ freeDeg1Inputs C Q,
        (C.nl.lines B).left ≠ .input (Fin.castAdd C.linSize z) ∧
        (C.nl.lines B).right ≠ .input (Fin.castAdd C.linSize z)) ∨
      wireUseCount C (.gate B) = 1) :
    (∀ y ∈ freeDeg1Inputs C Q, 2 ≤ inDeg (C.simplifyWith lin' inMap gateOv) y →
      symHits (Fin.castAdd L' y) ((b2SimplifyProgramOv inMap gateOv C.nl).env (.gate B)) = 1 →
      ((C.nl.lines B).left = .input (Fin.castAdd C.linSize y) ∨
       (C.nl.lines B).right = .input (Fin.castAdd C.linSize y)) → False) ∨
    (∃ D : Fin C.nlSize, B.val < D.val ∧
      ((C.nl.lines D).left = .gate B ∨ (C.nl.lines D).right = .gate B) ∧
      (∀ u : Fin C.nlSize, ((C.nl.lines u).left = .gate B ∨ (C.nl.lines u).right = .gate B) → u = D) ∧
      D ∈ (b2SimplifyProgramOv inMap gateOv C.nl).eliminated) := by
  rcases hnotC5 with hno_free | huse1
  · left
    intro y hy _ _ hread
    have ⟨h1, h2⟩ := hno_free y hy
    rcases hread with hl | hr <;> [exact h1 hl; exact h2 hr]
  · by_cases hout : outUses C.out (.gate B) = 0
    · have hnl1 : nlPortDeg C.nl (.gate B) = 1 := by unfold wireUseCount at huse1; omega
      obtain ⟨D, hDr⟩ := exists_reader_of_nlPortDeg_ge_one C.nl (.gate B) (by omega)
      have huniqD := unique_reader_of_nlPortDeg_eq_one C.nl (.gate B) hnl1 D hDr
      have hBD_lt : B.val < D.val := by
        rcases hDr with hl | hr <;> [have := C.nl.lines_left_lt D; have := C.nl.lines_right_lt D] <;>
          [rw [hl] at this; rw [hr] at this] <;> exact this
      by_cases hDel : D ∈ (b2SimplifyProgramOv inMap gateOv C.nl).eliminated
      · exact Or.inr ⟨D, hBD_lt, hDr, huniqD, hDel⟩
      · left
        exact hGood_safe_of_sole_consumer_kept C Q (fun u => (hnorm.hN1c u).1) hnorm.hN4
          lin' inMap gateOv hFree_lin hFree_inMap B D hB_elim hDel hout huniqD
    · -- `outUses C.out (.gate B) = 1`, hence `nlPortDeg C.nl (.gate B) = 0`!
      have hnl0 : nlPortDeg C.nl (.gate B) = 0 := by unfold wireUseCount at huse1; omega
      left
      intro y hy h2 _ hB_read
      have hdeg1 : inDeg C y = 1 := (Finset.mem_filter.mp hy).2.1
      have hlin0 : linDeg C y = 0 := hnorm.hN4 y hy
      have hnl_ge1 : 1 ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize y)) := by
        have hle := Finset.single_le_sum (f := fun u : Fin C.nlSize =>
          (if (C.nl.lines u).left = .input (Fin.castAdd C.linSize y) then 1 else 0) +
          (if (C.nl.lines u).right = .input (Fin.castAdd C.linSize y) then 1 else 0))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ B)
        change _ ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize y)) at hle
        rcases hB_read with hl | hr <;> [simp [hl] at hle; simp [hr] at hle] <;> omega
      have hnl1 : nlPortDeg C.nl (.input (Fin.castAdd C.linSize y)) = 1 := by unfold inDeg at hdeg1; omega
      have huniq_y := unique_reader_of_nlPortDeg_eq_one C.nl (.input (Fin.castAdd C.linSize y)) hnl1 B hB_read
      have hnl'_0 := nlPortDeg_eq_zero_of_sole_elim_no_consumers inMap gateOv C.nl
        (Fin.castAdd L' y) (Fin.castAdd C.linSize y) (hFree_inMap y hy) B hB_elim hnl0
        (fun u hne hr => absurd (huniq_y u hr) hne)
      have hout'_le1 : outUses (C.simplifyWith lin' inMap gateOv).out (.input (Fin.castAdd L' y)) ≤ 1 := by
        cases (C.simplifyWith lin' inMap gateOv).out with
        | const _ => simp [outUses]
        | wire _ _ => simp only [outUses]; split_ifs <;> omega
      have hlin'_0 := hFree_lin y hy
      unfold inDeg at h2
      change linDeg (C.simplifyWith lin' inMap gateOv) y +
        nlPortDeg (b2SimplifyProgramOv inMap gateOv C.nl).program (.input (Fin.castAdd L' y)) +
        outUses (C.simplifyWith lin' inMap gateOv).out (.input (Fin.castAdd L' y)) ≥ 2 at h2
      omega

/-- **Case C4 (`P3-double-lin`, `P3b-free + N4`, `P3b-rq`):**
`M = ⟨0, hpos⟩` reads `x ≠ y` (`inDeg x = 2, inDeg y = 2`), `wireUseCount M = 1`, AND `1 ≤ linDeg x ∨ 1 ≤ linDeg y`
(`ΔΨ ≥ 25`)! -/
theorem step_case_C4_lin {n S d : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (hnorm : IsNormalizedN1N6 C Q) (hS : S + d < n)
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f n d) (b : Bool)
    (hdead : ∀ i ∈ Q.elimSet, inDeg C i = 0)
    (hcomp : ∀ x ∈ Q.variety, C.eval x = xor b (f x))
    (hpos : 0 < C.nlSize) (x y : Fin n) (hxy : x ≠ y)
    (hx2 : inDeg C x = 2) (hy2 : inDeg C y = 2)
    (hMand : isAndTypeB2Op (C.nl.lines ⟨0, hpos⟩).op = true)
    (hMl : (C.nl.lines ⟨0, hpos⟩).left = .input (Fin.castAdd C.linSize x))
    (hMr : (C.nl.lines ⟨0, hpos⟩).right = .input (Fin.castAdd C.linSize y))
    (hM_use1 : wireUseCount C (.gate ⟨0, hpos⟩) = 1)
    (hlin : 1 ≤ linDeg C x ∨ 1 ≤ linDeg C y) :
    HasQuadStep25 (d := d) C Q b := by
  classical
  let M : Fin C.nlSize := ⟨0, hpos⟩
  have hx_free : x ∉ Q.elimSet := fun hm => by have := hdead x hm; omega
  have hy_free : y ∉ Q.elimSet := fun hm => by have := hdead y hm; omega
  have hx_out0 : outUses C.out (.input (Fin.castAdd C.linSize x)) = 0 :=
    outUses_input_eq_zero_of_normalized C Q hS hf b hcomp x hx_free
  have hy_out0 : outUses C.out (.input (Fin.castAdd C.linSize y)) = 0 :=
    outUses_input_eq_zero_of_normalized C Q hS hf b hcomp y hy_free
  have hM_nl_ge1_of : ∀ (v : Fin n),
      ((C.nl.lines M).left = .input (Fin.castAdd C.linSize v) ∨
       (C.nl.lines M).right = .input (Fin.castAdd C.linSize v)) →
      1 ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize v)) := by
    intro v hv
    have hle := Finset.single_le_sum (f := fun u : Fin C.nlSize =>
      (if (C.nl.lines u).left = .input (Fin.castAdd C.linSize v) then 1 else 0) +
      (if (C.nl.lines u).right = .input (Fin.castAdd C.linSize v) then 1 else 0))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ M)
    change _ ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize v)) at hle
    rcases hv with hl | hr <;> [simp [hl] at hle; simp [hr] at hle] <;> omega
  have hx_nl_ge1 := hM_nl_ge1_of x (Or.inl hMl)
  have hy_nl_ge1 := hM_nl_ge1_of y (Or.inr hMr)
  have hctrl_of : ∀ (v : Fin n),
      ((C.nl.lines M).left = .input (Fin.castAdd C.linSize v) ∨
       (C.nl.lines M).right = .input (Fin.castAdd C.linSize v)) →
      ∃ a c_m : Bool,
        (((C.nl.lines M).left = .input (Fin.castAdd C.linSize v) ∧ ∀ b', (C.nl.lines M).op a b' = c_m) ∨
         ((C.nl.lines M).right = .input (Fin.castAdd C.linSize v) ∧ ∀ a', (C.nl.lines M).op a' a = c_m)) := by
    intro v hv
    rcases hv with hl | hr
    · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_left hMand; exact ⟨a, c, Or.inl ⟨hl, hc⟩⟩
    · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_right hMand; exact ⟨a, c, Or.inr ⟨hr, hc⟩⟩
  -- Helper for C4a (`.inl v` and `.inl w` share a linear row `r₀`) — works symmetrically for `(x, y)`!
  have do_C4a : ∀ (r₀ : Fin C.linSize),
      .inl x ∈ (C.lin.eqs r₀).wires → .inl y ∈ (C.lin.eqs r₀).wires → HasQuadStep25 (d := d) C Q b := by
    intro r₀ hrx hry
    obtain ⟨g, hrg⟩ := C.lin.exists_linWire_in_eq r₀
    have hws : (C.lin.eqs r₀).wires = {.inl x, .inl y, .inr g} := by
      have hsub : ({.inl x, .inl y, .inr g} : Finset (LinWire n C.linSize)) ⊆ (C.lin.eqs r₀).wires := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have hc3 : ({.inl x, .inl y, .inr g} : Finset (LinWire n C.linSize)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_pair (by simp)]
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc3, hnorm.hN1d r₀])).symm
    obtain ⟨c_m, a₀, b₀, hM_op⟩ := andType_eq_and_affine hMand
    let a_g : Bool := xor (C.lin.eqs r₀).const (!(xor a₀ b₀))
    obtain ⟨x_p, Q', L', lin', inMap, _, hvw_xp, hQ'_elim, hQ'_rhs, hQ'_var,
        hdLin, hlin_xp, hlin_forb, hin_g, hzero_xp, huniq_forb, hin_ev, _⟩ :=
      build_aff_step C Q hdead hnorm.hN4 hnorm.hN1d g (hnorm.hN1e g) a_g
        (stepForb C Q) (stepForb_linDeg_zero C Q hnorm.hN4) none (fun _ _ h => by cases h)
    let gateOv : Fin C.nlSize → Option Bool := fun u => if u = M then some c_m else none
    let C' := C.simplifyWith lin' inMap gateOv
    let S_ov := b2SimplifyProgramOv inMap gateOv C.nl
    have hcomp' : ∀ v ∈ Q'.variety, C'.eval v = xor b (f v) := by
      intro v hv
      have ⟨hvQ, hvg⟩ := hQ'_var v hv
      rw [C.eval_simplifyWith lin' inMap gateOv v (hin_ev v hv)]
      · exact hcomp v hvQ
      · intro u bu hu
        simp only [gateOv] at hu; split_ifs at hu with huM
        injection hu with hbu; subst u; subst bu
        have hholds := C.lin.eval_holds v r₀
        unfold LinEq.holds LinEq.evalZ2 at hholds
        rw [hws, Finset.sum_insert (by simp [hxy]), Finset.sum_pair (by simp)] at hholds
        simp only [Sum.elim_inl, Sum.elim_inr, hvg] at hholds
        rw [B2Program.eval_eq_lines, hMl, hMr, B2Program.trace_input, B2Program.trace_input,
            linInputVec_castAdd, linInputVec_castAdd, hM_op]
        change xor c_m ((xor a₀ (v x)) && (xor b₀ (v y))) = c_m
        have hkey : ((xor a₀ (v x)) && (xor b₀ (v y))) = false := by
          revert hholds; unfold a_g
          cases (C.lin.eqs r₀).const <;> cases a₀ <;> cases b₀ <;> cases v x <;> cases v y <;> decide
        rw [hkey, Bool.xor_false]
    have ⟨hxp_dead, hDead_pres, hFree_lin, hFree_inMap⟩ :=
      dead_pres_of_stepForb C Q lin' inMap gateOv x_p hlin_xp hlin_forb hzero_xp
        (fun i hi _ => huniq_forb i hi)
    have hdead' : ∀ i ∈ Q'.elimSet, inDeg C' i = 0 := by
      intro i hi; rw [hQ'_elim] at hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hxp_dead
      · exact hDead_pres i (hdead i hi')
    have ⟨hM_elim, hM_const⟩ := b2SimplifyProgramOv_mem_elim_of_ov inMap gateOv C.nl M c_m (by simp [gateOv])
    have hg_const : S_ov.env (.input (Fin.natAdd n g)) = .const a_g :=
      b2SimplifyProgramOv_env_input_const inMap gateOv C.nl (Fin.natAdd n g) a_g hin_g
    have hg_out0 := outUses_eq_zero_of_const_env C Q' hS hf b lin' inMap gateOv hcomp'
      (.input (Fin.natAdd n g)) a_g hg_const
    have hg_eq1 : 1 ≤ linEqCount C g :=
      Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrg⟩⟩
    have hg_live := hnorm.hN1b g
    by_cases hgl2 : 2 ≤ linEqCount C g
    · obtain ⟨B, hMB_lt, _, hB_elim⟩ :=
        exists_consumer_of_const_env C Q hnorm Q' hS hf b lin' inMap gateOv hcomp' M c_m hM_const
      have hBM : B ≠ M := fun h => by rw [h] at hMB_lt; omega
      have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' (linEqCount C g) hdLin
        {M} {B} (Finset.singleton_subset_iff.mpr hM_elim) (Finset.singleton_subset_iff.mpr hB_elim)
        (by simp [hBM.symm]) {x_p} ∅ ∅ ∅ (by simp)
        (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hxp_dead)
        (fun _ h => by cases h) (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0)
        (fun _ h => by cases h) hDead_pres
        (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu)
        (fun u hu _ _ _ _ _ hhit _ => by rw [Finset.mem_singleton.mp hu] at hhit; rw [hM_const] at hhit; simp at hhit)
      simp only [Finset.card_singleton, Finset.sum_singleton, Finset.card_empty, Finset.empty_inter, add_zero] at hdrop
      exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
    · have hgnl1 : 1 ≤ nlPortDeg C.nl (.input (Fin.natAdd n g)) := by omega
      obtain ⟨H, hHr⟩ := exists_reader_of_nlPortDeg_ge_one C.nl (.input (Fin.natAdd n g)) hgnl1
      have hHM : H ≠ M := by
        intro h; subst h
        rcases hHr with hl | hr
        · rw [hMl] at hl; injection hl with hfin; have := congrArg Fin.val hfin; simp at this; have := x.isLt; omega
        · rw [hMr] at hr; injection hr with hfin; have := congrArg Fin.val hfin; simp at this; have := y.isLt; omega
      obtain ⟨K_good, K_other, hKg, hKo, hKd, hKc, hKgain⟩ :=
        gate_gain_13_of_const_M_and_reader C Q hnorm Q' hS hf b lin' inMap gateOv hcomp'
          M H hHM c_m hM_elim hM_const (.input (Fin.natAdd n g)) (by simp) a_g hg_const hHr
      have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' (linEqCount C g) hdLin
        K_good K_other hKg hKo hKd {x_p} ∅ ∅ ∅ (by simp)
        (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hxp_dead)
        (fun _ h => by cases h) (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0)
        (fun _ h => by cases h) hDead_pres
        (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu)
        (fun u hu _ _ _ _ _ hhit _ => by obtain ⟨c_u, hcu⟩ := hKc u hu; rw [hcu] at hhit; simp at hhit)
      simp only [Finset.sum_singleton, Finset.card_empty, Finset.empty_inter, add_zero] at hdrop
      exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
  -- Helper for C4b (`v` has `linDeg v = 1` with row `r_v`, `w ∉ r_v`, `v ∉ Q.rhsSet`) — `const(w) + N4` (`27 ≥ 25`)!
  have do_C4b : ∀ (v w : Fin n), v ≠ w →
      inDeg C v = 2 → inDeg C w = 2 →
      outUses C.out (.input (Fin.castAdd C.linSize v)) = 0 →
      outUses C.out (.input (Fin.castAdd C.linSize w)) = 0 →
      ((C.nl.lines M).left = .input (Fin.castAdd C.linSize v) ∨
       (C.nl.lines M).right = .input (Fin.castAdd C.linSize v)) →
      ((C.nl.lines M).left = .input (Fin.castAdd C.linSize w) ∨
       (C.nl.lines M).right = .input (Fin.castAdd C.linSize w)) →
      1 ≤ linDeg C v → v ∉ Q.rhsSet →
      HasQuadStep25 (d := d) C Q b := by
    intro v w hvw hv2 hw2 hv_out0 hw_out0 hvM hwM hv_lin1 hv_nrq
    have hv_nl_ge1 := hM_nl_ge1_of v hvM
    have hv_lin_eq1 : linDeg C v = 1 := by unfold inDeg at hv2; omega
    have hv_nl_eq1 : nlPortDeg C.nl (.input (Fin.castAdd C.linSize v)) = 1 := by unfold inDeg at hv2; omega
    obtain ⟨r_v, hr_v_eq⟩ := Finset.card_eq_one.mp hv_lin_eq1
    have hrv_mem : .inl v ∈ (C.lin.eqs r_v).wires := by
      have hm : r_v ∈ Finset.univ.filter (fun r => .inl v ∈ (C.lin.eqs r).wires) := by rw [hr_v_eq]; simp
      exact (Finset.mem_filter.mp hm).2
    have hrv_uniq : ∀ r : Fin C.linSize, r ≠ r_v → .inl v ∉ (C.lin.eqs r).wires := by
      intro r hr hm
      have hmem : r ∈ Finset.univ.filter (fun u => .inl v ∈ (C.lin.eqs u).wires) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
      rw [hr_v_eq, Finset.mem_singleton] at hmem; exact hr hmem
    by_cases hw_in_rv : .inl w ∈ (C.lin.eqs r_v).wires
    · -- Both `x` and `y` lie in `r_v` ⇒ C4a!
      have hx_in : .inl x ∈ (C.lin.eqs r_v).wires := by
        rcases hvM with hl | hr
        · rw [hMl] at hl; have : v = x := Fin.ext (by simpa using (congrArg Fin.val (B2Wire.input.inj hl)).symm)
          exact this ▸ hrv_mem
        · rw [hMr] at hr; have hvy : v = y := Fin.ext (by simpa using (congrArg Fin.val (B2Wire.input.inj hr)).symm)
          rcases hwM with hwl | hwr
          · rw [hMl] at hwl; have hwx : w = x := Fin.ext (by simpa using (congrArg Fin.val (B2Wire.input.inj hwl)).symm)
            exact hwx ▸ hw_in_rv
          · rw [hMr] at hwr; have hwy : w = y := Fin.ext (by simpa using (congrArg Fin.val (B2Wire.input.inj hwr)).symm)
            exact absurd (hvy.trans hwy.symm) hvw
      have hy_in : .inl y ∈ (C.lin.eqs r_v).wires := by
        rcases hvM with hl | hr
        · rw [hMl] at hl; have hvx : v = x := Fin.ext (by simpa using (congrArg Fin.val (B2Wire.input.inj hl)).symm)
          rcases hwM with hwl | hwr
          · rw [hMl] at hwl; have hwx : w = x := Fin.ext (by simpa using (congrArg Fin.val (B2Wire.input.inj hwl)).symm)
            exact absurd (hvx.trans hwx.symm) hvw
          · rw [hMr] at hwr; have hwy : w = y := Fin.ext (by simpa using (congrArg Fin.val (B2Wire.input.inj hwr)).symm)
            exact hwy ▸ hw_in_rv
        · rw [hMr] at hr; have : v = y := Fin.ext (by simpa using (congrArg Fin.val (B2Wire.input.inj hr)).symm)
          exact this ▸ hrv_mem
      exact do_C4a r_v hx_in hy_in
    · -- `w ∉ r_v`: run `const(w := ctrl_w(M))` tracking `some (.inl v, r_v)`!
      have hw_free : w ∉ Q.elimSet := fun hm => by have := hdead w hm; omega
      obtain ⟨a, c_m, hctrl⟩ := hctrl_of w hwM
      obtain ⟨L', lin', inMap, hdLin, hlin_w, hlin_forb, hin_w, hzero_w, huniq_forb, hin_ev, htr_res⟩ :=
        build_const_step C Q hnorm.hN1d w hw_free a (stepForb C Q) (stepForb_linDeg_zero C Q hnorm.hN4)
          (some (.inl v, r_v))
          (fun tw rt h => by
            injection h with hp; injection hp with h1 h2; subst h1; subst h2
            exact ⟨by simp [hvw], hw_in_rv, hrv_mem, hrv_uniq⟩)
      let Q' := Q.addConst w hw_free a
      let gateOv : Fin C.nlSize → Option Bool := fun _ => none
      let C' := C.simplifyWith lin' inMap gateOv
      let S_ov := b2SimplifyProgramOv inMap gateOv C.nl
      have hcomp' : ∀ z ∈ Q'.variety, C'.eval z = xor b (f z) := by
        intro z hz
        rw [C.eval_simplifyWith lin' inMap gateOv z (hin_ev z hz) (fun _ _ h => by cases h)]
        exact hcomp z (Q.variety_addConst_subset w hw_free a hz).1
      have ⟨hw_dead, hDead_pres, hFree_lin, hFree_inMap⟩ :=
        dead_pres_of_stepForb C Q lin' inMap gateOv w hlin_w hlin_forb hzero_w huniq_forb
      have hdead' : ∀ i ∈ Q'.elimSet, inDeg C' i = 0 := by
        intro i hi; change i ∈ insert w Q.elimSet at hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hw_dead
        · exact hDead_pres i (hdead i hi')
      have hw_const : S_ov.env (.input (Fin.castAdd C.linSize w)) = .const a :=
        b2SimplifyProgramOv_env_input_const inMap gateOv C.nl (Fin.castAdd C.linSize w) a hin_w
      have ⟨hM_elim, c_M, hM_const⟩ : M ∈ S_ov.eliminated ∧ ∃ c_M, S_ov.env (.gate M) = .const c_M := by
        rcases hctrl with ⟨hl, hc⟩ | ⟨hr, hc⟩
        · exact b2SimplifyProgramOv_env_const_of_left_ctrl inMap gateOv C.nl M a c_m (by rw [hl, hw_const]) hc
        · exact b2SimplifyProgramOv_env_const_of_right_ctrl inMap gateOv C.nl M a c_m (by rw [hr, hw_const]) hc
      have hbase_drop : ∃ K_good K_other : Finset (Fin C.nlSize),
          K_good ⊆ S_ov.eliminated ∧ K_other ⊆ S_ov.eliminated ∧ Disjoint K_good K_other ∧
          (∀ u ∈ K_good, ∃ c : Bool, S_ov.env (.gate u) = .const c) ∧
          13 ≤ 5 * linDeg C w + 5 * K_good.card + 4 * K_other.card := by
        by_cases hwl1 : 1 ≤ linDeg C w
        · obtain ⟨B, hMB_lt, _, hB_elim⟩ :=
            exists_consumer_of_const_env C Q hnorm Q' hS hf b lin' inMap gateOv hcomp' M c_M hM_const
          have hBM : B ≠ M := fun h => by rw [h] at hMB_lt; omega
          refine ⟨{M}, {B}, Finset.singleton_subset_iff.mpr hM_elim, Finset.singleton_subset_iff.mpr hB_elim,
            by simp [hBM.symm], fun u hu => by rw [Finset.mem_singleton.mp hu]; exact ⟨c_M, hM_const⟩, ?_⟩
          rw [Finset.card_singleton, Finset.card_singleton]; omega
        · have hw_nl2 : 2 ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize w)) := by unfold inDeg at hw2; omega
          obtain ⟨H, hHM, hHr⟩ := exists_other_reader_of_nlPortDeg_ge_two C.nl (fun u => (hnorm.hN1c u).1)
            (.input (Fin.castAdd C.linSize w)) hw_nl2 M
          obtain ⟨K_g, K_o, h1, h2, h3, h4, h5⟩ := gate_gain_13_of_const_M_and_reader C Q hnorm Q' hS hf b
            lin' inMap gateOv hcomp' M H hHM c_M hM_elim hM_const (.input (Fin.castAdd C.linSize w)) (by simp) a hw_const hHr
          exact ⟨K_g, K_o, h1, h2, h3, h4, by omega⟩
      obtain ⟨K_good, K_other, hKg, hKo, hKd, hKc, hbase_ge13⟩ := hbase_drop
      have hvw_w : 9 ≤ varWeight C Q w := varWeight_ge_nine C Q w (by omega)
      have hQ'_rhs : Q'.rhsSet ⊆ Q.rhsSet := Finset.erase_subset w Q.rhsSet
      rcases htr_res (.inl v) r_v rfl with hbonus | ⟨hv_lin'_1, hv_uniq_in'⟩
      · have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' (linDeg C w + 1) hbonus
          K_good K_other hKg hKo hKd {w} ∅ ∅ ∅ (by simp)
          (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hw_dead)
          (fun _ h => by cases h) (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0)
          (fun _ h => by cases h) hDead_pres
          (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu)
          (fun u hu _ _ _ _ _ hhit _ => by obtain ⟨c_u, hcu⟩ := hKc u hu; rw [hcu] at hhit; simp at hhit)
        simp only [Finset.sum_singleton, Finset.card_empty, Finset.empty_inter, add_zero] at hdrop
        exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
      · have hv_uniq_in := hv_uniq_in' hvw
        have ⟨hall0_v, hnl'_v⟩ := b2SimplifyProgramOv_unique_source_no_hit inMap gateOv C.nl
          (Fin.castAdd L' v) (Fin.castAdd C.linSize v) hv_uniq_in M
          (unique_reader_of_nlPortDeg_eq_one C.nl (.input (Fin.castAdd C.linSize v)) hv_nl_eq1 M hvM)
          (by
            rcases hvM with hl | hr
            · exact Or.inr (fun h => (hnorm.hN1c M).1 (hl.trans h.symm))
            · exact Or.inl (fun h => (hnorm.hN1c M).1 (h.trans hr.symm)))
          (by rw [hM_const]; rfl)
        dsimp only [S_ov] at hM_elim
        simp only [hM_elim, ↓reduceIte] at hnl'_v
        have hv_nl'_0 : nlPortDeg C'.nl (.input (Fin.castAdd L' v)) = 0 := by
          change nlPortDeg (b2SimplifyProgramOv inMap gateOv C.nl).program (.input (Fin.castAdd L' v)) = 0; omega
        have hv_out'_0 : outUses C'.out (.input (Fin.castAdd L' v)) = 0 :=
          outUses_simplifyWith_eq_zero_of_hits_zero C lin' inMap gateOv
            (Fin.castAdd L' v) (Fin.castAdd C.linSize v) hv_uniq_in hv_out0 (fun u => Or.inr (hall0_v u))
        have hv_deg'_1 : inDeg C' v = 1 := by
          unfold inDeg; change linDeg C' v + nlPortDeg C'.nl (.input (Fin.castAdd L' v)) +
            outUses C'.out (.input (Fin.castAdd L' v)) = 1
          change (Finset.univ.filter fun r : Fin L' => .inl v ∈ (lin'.eqs r).wires).card + _ + _ = 1
          omega
        have hv_nrq' : v ∉ Q'.rhsSet := fun hm => hv_nrq (hQ'_rhs hm)
        have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' (linDeg C w) hdLin
          K_good K_other hKg hKo hKd {w} {v} ∅ ∅ (by simp [hvw.symm])
          (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hw_dead)
          (fun z hz => by rw [Finset.mem_singleton.mp hz]; dsimp only [C'] at hv_deg'_1; exact ⟨by omega, by omega, hv_nrq, hv_nrq'⟩)
          (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0) (fun _ h => by cases h) hDead_pres
          (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu)
          (fun u hu _ _ _ _ _ hhit _ => by obtain ⟨c_u, hcu⟩ := hKc u hu; rw [hcu] at hhit; simp at hhit)
        simp only [Finset.sum_singleton, Finset.card_singleton, Finset.card_empty, Finset.empty_inter, add_zero] at hdrop
        -- Now `v ∈ freeDeg1Inputs C' Q'` with `linDeg C' v = 1` ⇒ fire `n4_rule0_lin_i1free_erasure` (`+4`)!!
        have hv_free' : v ∈ freeDeg1Inputs C' Q' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_deg'_1, hv_nrq'⟩
        have hv_lin'_eq1 : linDeg C' v = 1 := hv_lin'_1
        obtain ⟨C'', Q'', c₀, L_mask, hvL, hQe'', _, hQv'', hd'', _, hp'', hev''⟩ :=
          n4_rule0_lin_i1free_erasure C' Q' v hv_free' hv_lin'_eq1 hdead'
        refine ⟨C'', Q'', fun z => f (affSingleInv v c₀ L_mask z), hf.comp_affSingleInv v c₀ L_mask hvL,
          by dsimp only [C'] at hp''; omega, fun i hi => hd'' i (hdead' i (hQe'' ▸ hi)),
          fun z hz => by rw [hev'' z]; exact hcomp' _ ((hQv'' z).mp hz)⟩
  -- Helper for C4c (`v ∈ Q.rhsSet`, `1 ≤ linDeg v`, AND `w ∉ Q.rhsSet → linDeg w = 0`)!
  have do_C4c : ∀ (v w : Fin n), v ≠ w →
      inDeg C v = 2 → inDeg C w = 2 →
      outUses C.out (.input (Fin.castAdd C.linSize v)) = 0 →
      outUses C.out (.input (Fin.castAdd C.linSize w)) = 0 →
      ((C.nl.lines M).left = .input (Fin.castAdd C.linSize v) ∨
       (C.nl.lines M).right = .input (Fin.castAdd C.linSize v)) →
      ((C.nl.lines M).left = .input (Fin.castAdd C.linSize w) ∨
       (C.nl.lines M).right = .input (Fin.castAdd C.linSize w)) →
      1 ≤ linDeg C v → v ∈ Q.rhsSet → (w ∉ Q.rhsSet → linDeg C w = 0) →
      HasQuadStep25 (d := d) C Q b := by
    intro v w hvw hv2 hw2 hv_out0 hw_out0 hvM hwM hv_lin1 hv_rq hw_imp
    have hv_free : v ∉ Q.elimSet := fun hm => by have := hdead v hm; omega
    have hvw_v : varWeight C Q v = 10 := varWeight_eq_ten_of_mem_rhs C Q v (by omega) hv_rq
    have hM_pair : ((C.nl.lines M).left = .input (Fin.castAdd C.linSize v) ∧
                    (C.nl.lines M).right = .input (Fin.castAdd C.linSize w)) ∨
                   ((C.nl.lines M).left = .input (Fin.castAdd C.linSize w) ∧
                    (C.nl.lines M).right = .input (Fin.castAdd C.linSize v)) := by
      rcases hvM with h1 | h2 <;> rcases hwM with h3 | h4
      · exact absurd (Fin.ext (by simpa using congrArg Fin.val (B2Wire.input.inj (h1.symm.trans h3)))) hvw
      · exact Or.inl ⟨h1, h4⟩
      · exact Or.inr ⟨h3, h2⟩
      · exact absurd (Fin.ext (by simpa using congrArg Fin.val (B2Wire.input.inj (h2.symm.trans h4)))) hvw
    by_cases hw_rq : w ∈ Q.rhsSet
    · -- Both `v, w ∈ Q.rhsSet`: check if sole consumer `B` triggers C5 (`P4`), else `const(v)` gives `25`!
      have hM_out0_cand : ∀ (a : Bool), ∃ B : Fin C.nlSize,
          M.val < B.val ∧ ((C.nl.lines B).left = .gate M ∨ (C.nl.lines B).right = .gate M) := by
        intro _
        obtain ⟨a₀, c_m, hctrl⟩ := hctrl_of v hvM
        obtain ⟨L', lin', inMap, _, _, _, hin_v, _, _, hin_ev, _⟩ :=
          build_const_step C Q hnorm.hN1d v hv_free a₀ (stepForb C Q) (stepForb_linDeg_zero C Q hnorm.hN4)
            none (fun _ _ h => by cases h)
        let Q' := Q.addConst v hv_free a₀
        let gateOv : Fin C.nlSize → Option Bool := fun _ => none
        have hcomp' : ∀ z ∈ Q'.variety, (C.simplifyWith lin' inMap gateOv).eval z = xor b (f z) := fun z hz => by
          rw [C.eval_simplifyWith lin' inMap gateOv z (hin_ev z hz) (fun _ _ h => by cases h)]
          exact hcomp z (Q.variety_addConst_subset v hv_free a₀ hz).1
        have hv_c := b2SimplifyProgramOv_env_input_const inMap gateOv C.nl (Fin.castAdd C.linSize v) a₀ hin_v
        have ⟨_, c_M, hM_c⟩ : M ∈ (b2SimplifyProgramOv inMap gateOv C.nl).eliminated ∧
            ∃ c_M, (b2SimplifyProgramOv inMap gateOv C.nl).env (.gate M) = .const c_M := by
          rcases hctrl with ⟨hl, hc⟩ | ⟨hr, hc⟩
          · exact b2SimplifyProgramOv_env_const_of_left_ctrl inMap gateOv C.nl M a₀ c_m (by rw [hl, hv_c]) hc
          · exact b2SimplifyProgramOv_env_const_of_right_ctrl inMap gateOv C.nl M a₀ c_m (by rw [hr, hv_c]) hc
        obtain ⟨B, hlt, hBr, _⟩ :=
          exists_consumer_of_const_env C Q hnorm Q' hS hf b lin' inMap gateOv hcomp' M c_M hM_c
        exact ⟨B, hlt, hBr⟩
      obtain ⟨B, hMB_lt, hB_rM⟩ := hM_out0_cand false
      by_cases hC5 : (∃ z ∈ freeDeg1Inputs C Q,
          ((C.nl.lines B).left = .input (Fin.castAdd C.linSize z) ∨
           (C.nl.lines B).right = .input (Fin.castAdd C.linSize z))) ∧ 2 ≤ wireUseCount C (.gate B)
      · obtain ⟨⟨z, hz_f, hB_rz⟩, hB2⟩ := hC5
        have hB_pair : ((C.nl.lines B).left = .gate M ∧ (C.nl.lines B).right = .input (Fin.castAdd C.linSize z)) ∨
            ((C.nl.lines B).left = .input (Fin.castAdd C.linSize z) ∧ (C.nl.lines B).right = .gate M) := by
          rcases hB_rM with h1 | h2 <;> rcases hB_rz with h3 | h4
          · exact absurd (h1.symm.trans h3) (by simp)
          · exact Or.inl ⟨h1, h4⟩
          · exact Or.inr ⟨h3, h2⟩
          · exact absurd (h2.symm.trans h4) (by simp)
        exact step_case_C5_P4 C Q hnorm hS hf b hdead hcomp hpos x y z hxy (by omega) (by omega)
          hMand hMl hMr hM_use1 B hz_f hB_pair hB2
      · -- Not C5: run `const(v := ctrl_v(M))`!
        have hnotC5 : (∀ z ∈ freeDeg1Inputs C Q,
            (C.nl.lines B).left ≠ .input (Fin.castAdd C.linSize z) ∧
            (C.nl.lines B).right ≠ .input (Fin.castAdd C.linSize z)) ∨ wireUseCount C (.gate B) = 1 := by
          by_cases h2 : 2 ≤ wireUseCount C (.gate B)
          · left; intro z hz
            by_contra hbad; push Not at hbad
            exact hC5 ⟨⟨z, hz, by by_cases hl : (C.nl.lines B).left = .input (Fin.castAdd C.linSize z); exact Or.inl hl; exact Or.inr (hbad hl)⟩, h2⟩
          · right; have := hnorm.hN1a B; omega
        obtain ⟨a, c_m, hctrl⟩ := hctrl_of v hvM
        obtain ⟨L', lin', inMap, hdLin, hlin_v, hlin_forb, hin_v, hzero_v, huniq_forb, hin_ev, _⟩ :=
          build_const_step C Q hnorm.hN1d v hv_free a (stepForb C Q) (stepForb_linDeg_zero C Q hnorm.hN4)
            none (fun _ _ h => by cases h)
        let Q' := Q.addConst v hv_free a
        let gateOv : Fin C.nlSize → Option Bool := fun _ => none
        let C' := C.simplifyWith lin' inMap gateOv
        let S_ov := b2SimplifyProgramOv inMap gateOv C.nl
        have hcomp' : ∀ z ∈ Q'.variety, C'.eval z = xor b (f z) := by
          intro z hz
          rw [C.eval_simplifyWith lin' inMap gateOv z (hin_ev z hz) (fun _ _ h => by cases h)]
          exact hcomp z (Q.variety_addConst_subset v hv_free a hz).1
        have ⟨hv_dead, hDead_pres, hFree_lin, hFree_inMap⟩ :=
          dead_pres_of_stepForb C Q lin' inMap gateOv v hlin_v hlin_forb hzero_v huniq_forb
        have hdead' : ∀ i ∈ Q'.elimSet, inDeg C' i = 0 := by
          intro i hi; change i ∈ insert v Q.elimSet at hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact hv_dead
          · exact hDead_pres i (hdead i hi')
        have hv_const := b2SimplifyProgramOv_env_input_const inMap gateOv C.nl (Fin.castAdd C.linSize v) a hin_v
        have ⟨hM_elim, c_M, hM_const⟩ : M ∈ S_ov.eliminated ∧ ∃ c_M, S_ov.env (.gate M) = .const c_M := by
          rcases hctrl with ⟨hl, hc⟩ | ⟨hr, hc⟩
          · exact b2SimplifyProgramOv_env_const_of_left_ctrl inMap gateOv C.nl M a c_m (by rw [hl, hv_const]) hc
          · exact b2SimplifyProgramOv_env_const_of_right_ctrl inMap gateOv C.nl M a c_m (by rw [hr, hv_const]) hc
        have hBM : B ≠ M := fun h => by rw [h] at hMB_lt; omega
        have hB_elim : B ∈ S_ov.eliminated := b2SimplifyProgramOv_mem_elim_of_arg_const inMap gateOv C.nl B c_M
          (by rcases hB_rM with hl | hr <;> [exact Or.inl (by rw [hl, hM_const]); exact Or.inr (by rw [hr, hM_const])])
        have hQ'_rhs : Q'.rhsSet ⊆ Q.rhsSet := Finset.erase_subset v Q.rhsSet
        have hFree_lin0 : ∀ z ∈ freeDeg1Inputs C Q, linDeg C' z = 0 := fun z hz => by
          have := hFree_lin z hz; have := hnorm.hN4 z hz; dsimp only [C']; omega
        rcases hGood_safe_of_not_C5 C Q hnorm lin' inMap gateOv hFree_lin0 hFree_inMap B hB_elim hnotC5 with
          hB_safe | ⟨D, hBD_lt, _, _, hD_elim⟩
        · have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' (linDeg C v) hdLin
            {M, B} ∅ (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
            (Finset.empty_subset _) (Finset.disjoint_empty_right _) {v} ∅ ∅ ∅ (by simp)
            (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hv_dead)
            (fun _ h => by cases h) (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0)
            (fun _ h => by cases h) hDead_pres
            (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu)
            (fun u hu z hz _ _ h2 hhit hread => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · rw [hM_const] at hhit; simp at hhit
              · exact hB_safe z hz h2 hhit hread)
          simp only [Finset.card_pair hBM.symm, Finset.sum_singleton, Finset.card_empty,
            Finset.empty_inter, mul_zero, add_zero] at hdrop
          exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
        · have hDM : D ≠ M := fun h => by rw [h] at hBD_lt; omega
          have hDB : D ≠ B := fun h => by rw [h] at hBD_lt; omega
          have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' (linDeg C v) hdLin
            {M} {B, D} (Finset.singleton_subset_iff.mpr hM_elim)
            (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
            (by rw [Finset.disjoint_singleton_left]; simp [hBM.symm, hDM.symm]) {v} ∅ ∅ ∅ (by simp)
            (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hv_dead)
            (fun _ h => by cases h) (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0)
            (fun _ h => by cases h) hDead_pres
            (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu)
            (fun u hu _ _ _ _ _ hhit _ => by rw [Finset.mem_singleton.mp hu] at hhit; rw [hM_const] at hhit; simp at hhit)
          simp only [Finset.card_singleton, Finset.card_pair hDB.symm, Finset.sum_singleton,
            Finset.card_empty, Finset.empty_inter, add_zero] at hdrop
          exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
    · -- `w ∉ Q.rhsSet`, so `linDeg C w = 0`, `nlPortDeg C.nl w = 2` (readers `M` and `G_w ≠ M`)!
      have hw_lin0 : linDeg C w = 0 := hw_imp hw_rq
      have hw_nl2 : nlPortDeg C.nl (.input (Fin.castAdd C.linSize w)) = 2 := by unfold inDeg at hw2; omega
      obtain ⟨G_w, hGwM, hGw_r⟩ := exists_other_reader_of_nlPortDeg_ge_two C.nl (fun u => (hnorm.hN1c u).1)
        (.input (Fin.castAdd C.linSize w)) (by omega) M
      have hreads_w : ∀ u : Fin C.nlSize,
          ((C.nl.lines u).left = .input (Fin.castAdd C.linSize w) ∨
           (C.nl.lines u).right = .input (Fin.castAdd C.linSize w)) → u = M ∨ u = G_w := by
        intro u hu
        by_contra hne; push Not at hne
        have hsub : ({M, G_w, u} : Finset (Fin C.nlSize)) ⊆
            Finset.univ.filter (fun g => (C.nl.lines g).left = .input (Fin.castAdd C.linSize w) ∨
              (C.nl.lines g).right = .input (Fin.castAdd C.linSize w)) := by
          intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
        have hc3 : ({M, G_w, u} : Finset (Fin C.nlSize)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hGwM.symm, Ne.symm hne.1]), Finset.card_pair (Ne.symm hne.2)]
        have hle := Finset.card_le_card hsub
        rw [hc3, ← nlPortDeg_eq_card_readers C.nl (fun g => (hnorm.hN1c g).1)] at hle; omega
      obtain ⟨a, c_m, hctrl⟩ := hctrl_of v hvM
      let Forb := insert w (stepForb C Q)
      have hForb : ∀ i ∈ Forb, linDeg C i = 0 := by
        intro i hi; rcases Finset.mem_insert.mp hi with hi_eq | hi'
        · rw [hi_eq]; exact hw_lin0
        · exact stepForb_linDeg_zero C Q hnorm.hN4 i hi'
      obtain ⟨L', lin', inMap, hdLin, hlin_v, hlin_forb, hin_v, hzero_v, huniq_forb, hin_ev, _⟩ :=
        build_const_step C Q hnorm.hN1d v hv_free a Forb hForb none (fun _ _ h => by cases h)
      let Q' := Q.addConst v hv_free a
      let gateOv : Fin C.nlSize → Option Bool := fun _ => none
      let C' := C.simplifyWith lin' inMap gateOv
      let S_ov := b2SimplifyProgramOv inMap gateOv C.nl
      have hcomp' : ∀ z ∈ Q'.variety, C'.eval z = xor b (f z) := by
        intro z hz
        rw [C.eval_simplifyWith lin' inMap gateOv z (hin_ev z hz) (fun _ _ h => by cases h)]
        exact hcomp z (Q.variety_addConst_subset v hv_free a hz).1
      have ⟨hv_dead, hDead_pres, hFree_lin, hFree_inMap⟩ :=
        dead_pres_of_stepForb C Q lin' inMap gateOv v hlin_v
          (fun i hi => hlin_forb i (Finset.mem_insert_of_mem hi)) hzero_v
          (fun i hi => huniq_forb i (Finset.mem_insert_of_mem hi))
      have hdead' : ∀ i ∈ Q'.elimSet, inDeg C' i = 0 := by
        intro i hi; change i ∈ insert v Q.elimSet at hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hv_dead
        · exact hDead_pres i (hdead i hi')
      have hv_const := b2SimplifyProgramOv_env_input_const inMap gateOv C.nl (Fin.castAdd C.linSize v) a hin_v
      have ⟨hM_elim, c_M, hM_const⟩ : M ∈ S_ov.eliminated ∧ ∃ c_M, S_ov.env (.gate M) = .const c_M := by
        rcases hctrl with ⟨hl, hc⟩ | ⟨hr, hc⟩
        · exact b2SimplifyProgramOv_env_const_of_left_ctrl inMap gateOv C.nl M a c_m (by rw [hl, hv_const]) hc
        · exact b2SimplifyProgramOv_env_const_of_right_ctrl inMap gateOv C.nl M a c_m (by rw [hr, hv_const]) hc
      obtain ⟨B, hMB_lt, hB_rM, hB_elim⟩ :=
        exists_consumer_of_const_env C Q hnorm Q' hS hf b lin' inMap gateOv hcomp' M c_M hM_const
      have hBM : B ≠ M := fun h => by rw [h] at hMB_lt; omega
      -- By `hnorm.hN3a`, `B ≠ G_w`!
      have hGwB : G_w ≠ B := by
        intro heq; subst heq
        have hB_pair : ((C.nl.lines G_w).left = .gate M ∧ (C.nl.lines G_w).right = .input (Fin.castAdd C.linSize w)) ∨
            ((C.nl.lines G_w).left = .input (Fin.castAdd C.linSize w) ∧ (C.nl.lines G_w).right = .gate M) := by
          rcases hB_rM with h1 | h2 <;> rcases hGw_r with h3 | h4
          · exact absurd (h1.symm.trans h3) (by simp)
          · exact Or.inl ⟨h1, h4⟩
          · exact Or.inr ⟨h3, h2⟩
          · exact absurd (h2.symm.trans h4) (by simp)
        exact hnorm.hN3a M G_w (.input (Fin.castAdd C.linSize w)) (.input (Fin.castAdd C.linSize v))
          hM_use1 hM_pair.symm hB_pair
      have hQ'_rhs : Q'.rhsSet ⊆ Q.rhsSet := Finset.erase_subset v Q.rhsSet
      by_cases hGw_el : G_w ∈ S_ov.eliminated
      · have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' (linDeg C v) hdLin
          {M} {B, G_w} (Finset.singleton_subset_iff.mpr hM_elim)
          (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
          (by rw [Finset.disjoint_singleton_left]; simp [hBM.symm, hGwM.symm]) {v} ∅ ∅ ∅ (by simp)
          (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hv_dead)
          (fun _ h => by cases h) (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0)
          (fun _ h => by cases h) hDead_pres
          (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu)
          (fun u hu _ _ _ _ _ hhit _ => by rw [Finset.mem_singleton.mp hu] at hhit; rw [hM_const] at hhit; simp at hhit)
        simp only [Finset.card_singleton, Finset.card_pair hGwB.symm, Finset.sum_singleton,
          Finset.card_empty, Finset.empty_inter, add_zero] at hdrop
        exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
      · -- `G_w` is KEPT ⇒ `w ∈ Dropped (+1)` ⇒ `10 + 5 + 5 + 4 + 1 = 25`!
        have hw_uniq_in := huniq_forb w (Finset.mem_insert_self w _) hvw.symm
        have ⟨hall0_w, hnl'_w⟩ := b2SimplifyProgramOv_deg2_one_elim_one_kept inMap gateOv C.nl
          (Fin.castAdd L' w) (Fin.castAdd C.linSize w) hw_uniq_in M G_w
          hM_elim (by rw [hM_const]; rfl) hGw_el hreads_w (hnorm.hN1c G_w).1
        have hw_out'_0 : outUses C'.out (.input (Fin.castAdd L' w)) = 0 :=
          outUses_simplifyWith_eq_zero_of_hits_zero C lin' inMap gateOv
            (Fin.castAdd L' w) (Fin.castAdd C.linSize w) hw_uniq_in hw_out0 (fun u => Or.inr (hall0_w u))
        have hw_lin'_0 : linDeg C' w = 0 := (linDeg_eq_zero_iff C' w).mpr (hlin_forb w (Finset.mem_insert_self w _))
        have hw_deg'_le1 : inDeg C' w ≤ 1 := by
          unfold inDeg; change linDeg C' w + nlPortDeg (b2SimplifyProgramOv inMap gateOv C.nl).program (.input (Fin.castAdd L' w)) +
            outUses C'.out (.input (Fin.castAdd L' w)) ≤ 1; omega
        have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' (linDeg C v) hdLin
          {M} {B} (Finset.singleton_subset_iff.mpr hM_elim) (Finset.singleton_subset_iff.mpr hB_elim)
          (by simp [hBM.symm]) {v} {w} ∅ ∅ (by simp [hvw])
          (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hv_dead)
          (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact ⟨by omega, hw_deg'_le1, hw_rq, fun hm => hw_rq (hQ'_rhs hm)⟩)
          (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0) (fun _ h => by cases h) hDead_pres
          (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu)
          (fun u hu _ _ _ _ _ hhit _ => by rw [Finset.mem_singleton.mp hu] at hhit; rw [hM_const] at hhit; simp at hhit)
        simp only [Finset.card_singleton, Finset.sum_singleton, Finset.card_empty, Finset.empty_inter, add_zero] at hdrop
        exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
  -- Dispatch between `x` and `y`!
  by_cases hx_lin : 1 ≤ linDeg C x
  · by_cases hx_rq : x ∈ Q.rhsSet
    · by_cases hy_lin : 1 ≤ linDeg C y
      · by_cases hy_rq : y ∈ Q.rhsSet
        · exact do_C4c x y hxy hx2 hy2 hx_out0 hy_out0 (Or.inl hMl) (Or.inr hMr) hx_lin hx_rq (fun h => absurd hy_rq h)
        · exact do_C4b y x hxy.symm hy2 hx2 hy_out0 hx_out0 (Or.inr hMr) (Or.inl hMl) hy_lin hy_rq
      · exact do_C4c x y hxy hx2 hy2 hx_out0 hy_out0 (Or.inl hMl) (Or.inr hMr) hx_lin hx_rq (fun _ => by omega)
    · exact do_C4b x y hxy hx2 hy2 hx_out0 hy_out0 (Or.inl hMl) (Or.inr hMr) hx_lin hx_rq
  · have hy_lin : 1 ≤ linDeg C y := by rcases hlin with h | h; exact absurd h hx_lin; exact h
    by_cases hy_rq : y ∈ Q.rhsSet
    · exact do_C4c y x hxy.symm hy2 hx2 hy_out0 hx_out0 (Or.inr hMr) (Or.inl hMl) hy_lin hy_rq (fun _ => by omega)
    · exact do_C4b y x hxy.symm hy2 hx2 hy_out0 hx_out0 (Or.inr hMr) (Or.inl hMl) hy_lin hy_rq

/-- **Cases C6 & C7 (Residual Double-`xy` & Residual Isolated):**
`M = ⟨0, hpos⟩` reads `x ≠ y`, `inDeg x = inDeg y = 2`, `linDeg x = linDeg y = 0`, `wireUseCount M = 1`
with sole consumer `B` satisfying `hnotC5` (`ΔΨ ≥ 25`)! -/
theorem step_case_C6_C7 {n S d : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (hnorm : IsNormalizedN1N6 C Q) (hS : S + d < n)
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f n d) (b : Bool)
    (hdead : ∀ i ∈ Q.elimSet, inDeg C i = 0)
    (hcomp : ∀ x ∈ Q.variety, C.eval x = xor b (f x))
    (hpos : 0 < C.nlSize) (x y : Fin n) (hxy : x ≠ y)
    (hx2 : inDeg C x = 2) (hy2 : inDeg C y = 2)
    (hx_lin0 : linDeg C x = 0) (hy_lin0 : linDeg C y = 0)
    (hMand : isAndTypeB2Op (C.nl.lines ⟨0, hpos⟩).op = true)
    (hMl : (C.nl.lines ⟨0, hpos⟩).left = .input (Fin.castAdd C.linSize x))
    (hMr : (C.nl.lines ⟨0, hpos⟩).right = .input (Fin.castAdd C.linSize y))
    (hM_use1 : wireUseCount C (.gate ⟨0, hpos⟩) = 1)
    (B : Fin C.nlSize) (hB_rM : (C.nl.lines B).left = .gate ⟨0, hpos⟩ ∨ (C.nl.lines B).right = .gate ⟨0, hpos⟩)
    (hnotC5 : (∀ z ∈ freeDeg1Inputs C Q,
        (C.nl.lines B).left ≠ .input (Fin.castAdd C.linSize z) ∧
        (C.nl.lines B).right ≠ .input (Fin.castAdd C.linSize z)) ∨
      wireUseCount C (.gate B) = 1) :
    HasQuadStep25 (d := d) C Q b := by
  classical
  let M : Fin C.nlSize := ⟨0, hpos⟩
  have hx_free : x ∉ Q.elimSet := fun hm => by have := hdead x hm; omega
  have hy_free : y ∉ Q.elimSet := fun hm => by have := hdead y hm; omega
  have hx_out0 := outUses_input_eq_zero_of_normalized C Q hS hf b hcomp x hx_free
  have hy_out0 := outUses_input_eq_zero_of_normalized C Q hS hf b hcomp y hy_free
  have hx_nl2 : nlPortDeg C.nl (.input (Fin.castAdd C.linSize x)) = 2 := by unfold inDeg at hx2; omega
  have hy_nl2 : nlPortDeg C.nl (.input (Fin.castAdd C.linSize y)) = 2 := by unfold inDeg at hy2; omega
  obtain ⟨G_x, hGxM, hGx_r⟩ := exists_other_reader_of_nlPortDeg_ge_two C.nl (fun u => (hnorm.hN1c u).1)
    (.input (Fin.castAdd C.linSize x)) (by omega) M
  obtain ⟨G_y, hGyM, hGy_r⟩ := exists_other_reader_of_nlPortDeg_ge_two C.nl (fun u => (hnorm.hN1c u).1)
    (.input (Fin.castAdd C.linSize y)) (by omega) M
  have hMB_lt : M.val < B.val := by
    rcases hB_rM with hl | hr <;> [have := C.nl.lines_left_lt B; have := C.nl.lines_right_lt B] <;>
      [rw [hl] at this; rw [hr] at this] <;> exact this
  have hBM : B ≠ M := fun h => by rw [h] at hMB_lt; omega
  have hM_nl_ge1 : 1 ≤ nlPortDeg C.nl (.gate M) := by
    have hle := Finset.single_le_sum (f := fun u : Fin C.nlSize =>
      (if (C.nl.lines u).left = .gate M then 1 else 0) +
      (if (C.nl.lines u).right = .gate M then 1 else 0))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ B)
    change _ ≤ nlPortDeg C.nl (.gate M) at hle
    rcases hB_rM with hl | hr
    · rw [hl] at hle; simp [M] at hle; dsimp only [M]; omega
    · rw [hr] at hle; simp [M] at hle; dsimp only [M]; omega
  have hM_nl1 : nlPortDeg C.nl (.gate M) = 1 := by
    change nlPortDeg C.nl (.gate M) + outUses C.out (.gate M) = 1 at hM_use1; omega
  have hM_uniq_B := unique_reader_of_nlPortDeg_eq_one C.nl (.gate M) hM_nl1 B hB_rM
  have hGxB : G_x ≠ B := by
    intro heq; subst heq
    have hpair : ((C.nl.lines G_x).left = .gate M ∧ (C.nl.lines G_x).right = .input (Fin.castAdd C.linSize x)) ∨
        ((C.nl.lines G_x).left = .input (Fin.castAdd C.linSize x) ∧ (C.nl.lines G_x).right = .gate M) := by
      rcases hB_rM with h1 | h2 <;> rcases hGx_r with h3 | h4
      · exact absurd (h1.symm.trans h3) (by simp)
      · exact Or.inl ⟨h1, h4⟩
      · exact Or.inr ⟨h3, h2⟩
      · exact absurd (h2.symm.trans h4) (by simp)
    exact hnorm.hN3a M G_x (.input (Fin.castAdd C.linSize x)) (.input (Fin.castAdd C.linSize y))
      hM_use1 (Or.inl ⟨hMl, hMr⟩) hpair
  have hGyB : G_y ≠ B := by
    intro heq; subst heq
    have hpair : ((C.nl.lines G_y).left = .gate M ∧ (C.nl.lines G_y).right = .input (Fin.castAdd C.linSize y)) ∨
        ((C.nl.lines G_y).left = .input (Fin.castAdd C.linSize y) ∧ (C.nl.lines G_y).right = .gate M) := by
      rcases hB_rM with h1 | h2 <;> rcases hGy_r with h3 | h4
      · exact absurd (h1.symm.trans h3) (by simp)
      · exact Or.inl ⟨h1, h4⟩
      · exact Or.inr ⟨h3, h2⟩
      · exact absurd (h2.symm.trans h4) (by simp)
    exact hnorm.hN3a M G_y (.input (Fin.castAdd C.linSize y)) (.input (Fin.castAdd C.linSize x))
      hM_use1 (Or.inr ⟨hMl, hMr⟩) hpair
  have hM_no_free : ∀ z ∈ freeDeg1Inputs C Q,
      (C.nl.lines M).left ≠ .input (Fin.castAdd C.linSize z) ∧
      (C.nl.lines M).right ≠ .input (Fin.castAdd C.linSize z) := by
    intro z hz
    have hz1 : inDeg C z = 1 := (Finset.mem_filter.mp hz).2.1
    rw [hMl, hMr]; constructor <;> intro h <;>
      [have : x = z := Fin.ext (by simpa using congrArg Fin.val (B2Wire.input.inj h));
       have : y = z := Fin.ext (by simpa using congrArg Fin.val (B2Wire.input.inj h))] <;>
      [rw [this] at hx2; rw [this] at hy2] <;> omega
  have hreads_of_2 : ∀ (v : Fin n) (G_v : Fin C.nlSize),
      nlPortDeg C.nl (.input (Fin.castAdd C.linSize v)) = 2 → G_v ≠ M →
      ((C.nl.lines M).left = .input (Fin.castAdd C.linSize v) ∨ (C.nl.lines M).right = .input (Fin.castAdd C.linSize v)) →
      ((C.nl.lines G_v).left = .input (Fin.castAdd C.linSize v) ∨ (C.nl.lines G_v).right = .input (Fin.castAdd C.linSize v)) →
      ∀ u : Fin C.nlSize,
        ((C.nl.lines u).left = .input (Fin.castAdd C.linSize v) ∨ (C.nl.lines u).right = .input (Fin.castAdd C.linSize v)) →
        u = M ∨ u = G_v := by
    intro v G_v hv2 hGM hMr' hGr' u hu
    by_contra hne; push Not at hne
    have hsub : ({M, G_v, u} : Finset (Fin C.nlSize)) ⊆
        Finset.univ.filter (fun g => (C.nl.lines g).left = .input (Fin.castAdd C.linSize v) ∨
          (C.nl.lines g).right = .input (Fin.castAdd C.linSize v)) := by
      intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
    have hc3 : ({M, G_v, u} : Finset (Fin C.nlSize)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hGM.symm, Ne.symm hne.1]), Finset.card_pair (Ne.symm hne.2)]
    have hle := Finset.card_le_card hsub
    rw [hc3, ← nlPortDeg_eq_card_readers C.nl (fun g => (hnorm.hN1c g).1)] at hle; omega
  have hreads_x := hreads_of_2 x G_x hx_nl2 hGxM (Or.inl hMl) hGx_r
  have hreads_y := hreads_of_2 y G_y hy_nl2 hGyM (Or.inr hMr) hGy_r
  have hctrl_M : ∀ (v : Fin n),
      ((C.nl.lines M).left = .input (Fin.castAdd C.linSize v) ∨
       (C.nl.lines M).right = .input (Fin.castAdd C.linSize v)) →
      ∃ a c_m : Bool,
        (((C.nl.lines M).left = .input (Fin.castAdd C.linSize v) ∧ ∀ b', (C.nl.lines M).op a b' = c_m) ∨
         ((C.nl.lines M).right = .input (Fin.castAdd C.linSize v) ∧ ∀ a', (C.nl.lines M).op a' a = c_m)) := by
    intro v hv
    rcases hv with hl | hr
    · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_left hMand; exact ⟨a, c, Or.inl ⟨hl, hc⟩⟩
    · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_right hMand; exact ⟨a, c, Or.inr ⟨hr, hc⟩⟩
  by_cases hGeq : G_x = G_y
  · -- **CASE C6 (`G_x = G_y` — Residual Double-`xy`):**
    let G := G_x
    have hGy_eq : G_y = G := hGeq.symm
    have hG_rx : (C.nl.lines G).left = .input (Fin.castAdd C.linSize x) ∨
        (C.nl.lines G).right = .input (Fin.castAdd C.linSize x) := hGx_r
    have hG_ry : (C.nl.lines G).left = .input (Fin.castAdd C.linSize y) ∨
        (C.nl.lines G).right = .input (Fin.castAdd C.linSize y) := hGy_eq ▸ hGy_r
    have hG_pair : ((C.nl.lines G).left = .input (Fin.castAdd C.linSize x) ∧
                    (C.nl.lines G).right = .input (Fin.castAdd C.linSize y)) ∨
                   ((C.nl.lines G).left = .input (Fin.castAdd C.linSize y) ∧
                    (C.nl.lines G).right = .input (Fin.castAdd C.linSize x)) := by
      rcases hG_rx with h1 | h2 <;> rcases hG_ry with h3 | h4
      · exact absurd (Fin.ext (by simpa using congrArg Fin.val (B2Wire.input.inj (h1.symm.trans h3)))) hxy
      · exact Or.inl ⟨h1, h4⟩
      · exact Or.inr ⟨h3, h2⟩
      · exact absurd (Fin.ext (by simpa using congrArg Fin.val (B2Wire.input.inj (h2.symm.trans h4)))) hxy
    have hG_and : isAndTypeB2Op (C.nl.lines G).op = true := by
      rcases (isEssentialB2Op_iff_linear_or_andType (C.nl.lines G).op).mp (hnorm.hN1c G).2 with hlin | hand
      · rcases hG_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (hnorm.hN0 G hlin _ _ h1 h2) id
        · exact absurd (hnorm.hN0 G hlin _ _ h1 h2) id
      · exact hand
    have hG_no_free : ∀ z ∈ freeDeg1Inputs C Q,
        (C.nl.lines G).left ≠ .input (Fin.castAdd C.linSize z) ∧
        (C.nl.lines G).right ≠ .input (Fin.castAdd C.linSize z) := by
      intro z hz
      have hz1 : inDeg C z = 1 := (Finset.mem_filter.mp hz).2.1
      rcases hG_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> constructor <;> intro h <;>
        (try have : x = z := Fin.ext (by simpa using congrArg Fin.val (B2Wire.input.inj h))) <;>
        (try have : y = z := Fin.ext (by simpa using congrArg Fin.val (B2Wire.input.inj h))) <;>
        (try rw [this] at hx2) <;> (try rw [this] at hy2) <;> omega
    have hG_no_B : (C.nl.lines G).left ≠ .gate B ∧ (C.nl.lines G).right ≠ .gate B := by
      rcases hG_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp
    have hB_no_G : (C.nl.lines B).left ≠ .gate G ∧ (C.nl.lines B).right ≠ .gate G := by
      constructor <;> intro h
      · have hB_p : ((C.nl.lines B).left = .gate M ∧ (C.nl.lines B).right = .gate G) ∨
            ((C.nl.lines B).left = .gate G ∧ (C.nl.lines B).right = .gate M) := by
          rcases hB_rM with h1 | h2
          · exact absurd (B2Wire.gate.inj (h1.symm.trans h)) hGxM.symm
          · exact Or.inr ⟨h, h2⟩
        exact hnorm.hN3c M B G (.input (Fin.castAdd C.linSize x)) (.input (Fin.castAdd C.linSize y))
          hM_use1 hGxM.symm (Or.inl ⟨hMl, hMr⟩) hG_pair hB_p
      · have hB_p : ((C.nl.lines B).left = .gate M ∧ (C.nl.lines B).right = .gate G) ∨
            ((C.nl.lines B).left = .gate G ∧ (C.nl.lines B).right = .gate M) := by
          rcases hB_rM with h1 | h2
          · exact Or.inl ⟨h1, h⟩
          · exact absurd (B2Wire.gate.inj (h2.symm.trans h)) hGxM.symm
        exact hnorm.hN3c M B G (.input (Fin.castAdd C.linSize x)) (.input (Fin.castAdd C.linSize y))
          hM_use1 hGxM.symm (Or.inl ⟨hMl, hMr⟩) hG_pair hB_p
    by_cases hG2 : 2 ≤ wireUseCount C (.gate G)
    · -- C6b: `const(x := ctrl_x(G))` ⇒ `x (9) + M (5) + G (5) + H₁, H₂ (8) = 27 ≥ 25`!
      have hctrlG : ∃ a c_g : Bool,
          (((C.nl.lines G).left = .input (Fin.castAdd C.linSize x) ∧ ∀ b', (C.nl.lines G).op a b' = c_g) ∨
           ((C.nl.lines G).right = .input (Fin.castAdd C.linSize x) ∧ ∀ a', (C.nl.lines G).op a' a = c_g)) := by
        rcases hG_rx with hl | hr
        · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_left hG_and; exact ⟨a, c, Or.inl ⟨hl, hc⟩⟩
        · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_right hG_and; exact ⟨a, c, Or.inr ⟨hr, hc⟩⟩
      obtain ⟨a, c_g, hctrl⟩ := hctrlG
      obtain ⟨L', lin', inMap, hdLin, hlin_x, hlin_forb, hin_x, hzero_x, huniq_forb, hin_ev, _⟩ :=
        build_const_step C Q hnorm.hN1d x hx_free a (stepForb C Q) (stepForb_linDeg_zero C Q hnorm.hN4)
          none (fun _ _ h => by cases h)
      let Q' := Q.addConst x hx_free a
      let gateOv : Fin C.nlSize → Option Bool := fun _ => none
      let C' := C.simplifyWith lin' inMap gateOv
      let S_ov := b2SimplifyProgramOv inMap gateOv C.nl
      have hcomp' : ∀ z ∈ Q'.variety, C'.eval z = xor b (f z) := by
        intro z hz
        rw [C.eval_simplifyWith lin' inMap gateOv z (hin_ev z hz) (fun _ _ h => by cases h)]
        exact hcomp z (Q.variety_addConst_subset x hx_free a hz).1
      have ⟨hx_dead, hDead_pres, hFree_lin, hFree_inMap⟩ :=
        dead_pres_of_stepForb C Q lin' inMap gateOv x hlin_x hlin_forb hzero_x huniq_forb
      have hdead' : ∀ i ∈ Q'.elimSet, inDeg C' i = 0 := by
        intro i hi; change i ∈ insert x Q.elimSet at hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hx_dead
        · exact hDead_pres i (hdead i hi')
      have hx_const := b2SimplifyProgramOv_env_input_const inMap gateOv C.nl (Fin.castAdd C.linSize x) a hin_x
      have hM_elim : M ∈ S_ov.eliminated :=
        b2SimplifyProgramOv_mem_elim_of_arg_const inMap gateOv C.nl M a (Or.inl (by rw [hMl, hx_const]))
      have ⟨hG_elim, c_G, hG_const⟩ : G ∈ S_ov.eliminated ∧ ∃ c_G, S_ov.env (.gate G) = .const c_G := by
        rcases hctrl with ⟨hl, hc⟩ | ⟨hr, hc⟩
        · exact b2SimplifyProgramOv_env_const_of_left_ctrl inMap gateOv C.nl G a c_g (by rw [hl, hx_const]) hc
        · exact b2SimplifyProgramOv_env_const_of_right_ctrl inMap gateOv C.nl G a c_g (by rw [hr, hx_const]) hc
      have hG_out0 := outUses_eq_zero_of_const_env C Q' hS hf b lin' inMap gateOv hcomp' (.gate G) c_G hG_const
      have hG_nl2 : 2 ≤ nlPortDeg C.nl (.gate G) := by unfold wireUseCount at hG2; omega
      obtain ⟨H₁, H₂, h12, hH1, hH2⟩ :=
        exists_two_readers_of_nlPortDeg_ge_two C.nl (fun u => (hnorm.hN1c u).1) (.gate G) hG_nl2
      have hlt1 : G.val < H₁.val := by
        rcases hH1 with hl | hr <;> [have := C.nl.lines_left_lt H₁; have := C.nl.lines_right_lt H₁] <;>
          [rw [hl] at this; rw [hr] at this] <;> exact this
      have hlt2 : G.val < H₂.val := by
        rcases hH2 with hl | hr <;> [have := C.nl.lines_left_lt H₂; have := C.nl.lines_right_lt H₂] <;>
          [rw [hl] at this; rw [hr] at this] <;> exact this
      have h1G : H₁ ≠ G := fun h => by rw [h] at hlt1; omega
      have h2G : H₂ ≠ G := fun h => by rw [h] at hlt2; omega
      have h1M : H₁ ≠ M := fun h => by rw [h] at hlt1; change G.val < 0 at hlt1; omega
      have h2M : H₂ ≠ M := fun h => by rw [h] at hlt2; change G.val < 0 at hlt2; omega
      have hH1_el : H₁ ∈ S_ov.eliminated := b2SimplifyProgramOv_mem_elim_of_arg_const inMap gateOv C.nl H₁ c_G
        (by rcases hH1 with hl | hr <;> [exact Or.inl (by rw [hl, hG_const]); exact Or.inr (by rw [hr, hG_const])])
      have hH2_el : H₂ ∈ S_ov.eliminated := b2SimplifyProgramOv_mem_elim_of_arg_const inMap gateOv C.nl H₂ c_G
        (by rcases hH2 with hl | hr <;> [exact Or.inl (by rw [hl, hG_const]); exact Or.inr (by rw [hr, hG_const])])
      have hvw_x : 9 ≤ varWeight C Q x := varWeight_ge_nine C Q x (by omega)
      have hQ'_rhs : Q'.rhsSet ⊆ Q.rhsSet := Finset.erase_subset x Q.rhsSet
      have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' 0 (by omega)
        {M, G} {H₁, H₂}
        (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
        (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
        (by rw [Finset.disjoint_left]; intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
            rcases hu with rfl | rfl
            · push Not; exact ⟨h1M.symm, h2M.symm⟩
            · push Not; exact ⟨h1G.symm, h2G.symm⟩)
        {x} ∅ ∅ ∅ (by simp)
        (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hx_dead)
        (fun _ h => by cases h) (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0)
        (fun _ h => by cases h) hDead_pres
        (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu)
        (fun u hu z hz _ _ _ _ hread => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · have ⟨h1, h2⟩ := hM_no_free z hz; rcases hread with hl | hr <;> [exact h1 hl; exact h2 hr]
          · have ⟨h1, h2⟩ := hG_no_free z hz; rcases hread with hl | hr <;> [exact h1 hl; exact h2 hr])
      have hGM : G ≠ M := hGxM
      simp only [Finset.card_pair hGM.symm, Finset.card_pair h12, Finset.sum_singleton,
        Finset.card_empty, Finset.empty_inter, mul_zero, add_zero] at hdrop
      exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
    · -- C6c: `wireUseCount C (.gate G) = 1`! Pick `v ∈ {x, y}` preferring `v ∈ Q.rhsSet`!
      have hG_use1 : wireUseCount C (.gate G) = 1 := by have := hnorm.hN1a G; omega
      have do_C6c : ∀ (v w : Fin n), v ≠ w →
          inDeg C v = 2 → inDeg C w = 2 → linDeg C w = 0 →
          outUses C.out (.input (Fin.castAdd C.linSize w)) = 0 →
          ((C.nl.lines M).left = .input (Fin.castAdd C.linSize v) ∨ (C.nl.lines M).right = .input (Fin.castAdd C.linSize v)) →
          ((C.nl.lines G).left = .input (Fin.castAdd C.linSize v) ∨ (C.nl.lines G).right = .input (Fin.castAdd C.linSize v)) →
          (∀ u : Fin C.nlSize, ((C.nl.lines u).left = .input (Fin.castAdd C.linSize w) ∨
            (C.nl.lines u).right = .input (Fin.castAdd C.linSize w)) → u = M ∨ u = G) →
          (v ∈ Q.rhsSet ∨ w ∉ Q.rhsSet) → HasQuadStep25 (d := d) C Q b := by
        intro v w hvw hv2 hw2 hw_lin0 hw_out0 hvM hvG hreads_w hpref
        have hv_free : v ∉ Q.elimSet := fun hm => by have := hdead v hm; omega
        obtain ⟨a, c_m, hctrl⟩ := hctrl_M v hvM
        let Forb := insert w (stepForb C Q)
        have hForb : ∀ i ∈ Forb, linDeg C i = 0 := by
          intro i hi; rcases Finset.mem_insert.mp hi with hi_eq | hi'
          · rw [hi_eq]; exact hw_lin0
          · exact stepForb_linDeg_zero C Q hnorm.hN4 i hi'
        obtain ⟨L', lin', inMap, hdLin, hlin_v, hlin_forb, hin_v, hzero_v, huniq_forb, hin_ev, _⟩ :=
          build_const_step C Q hnorm.hN1d v hv_free a Forb hForb none (fun _ _ h => by cases h)
        let Q' := Q.addConst v hv_free a
        let gateOv : Fin C.nlSize → Option Bool := fun _ => none
        let C' := C.simplifyWith lin' inMap gateOv
        let S_ov := b2SimplifyProgramOv inMap gateOv C.nl
        have hcomp' : ∀ z ∈ Q'.variety, C'.eval z = xor b (f z) := by
          intro z hz
          rw [C.eval_simplifyWith lin' inMap gateOv z (hin_ev z hz) (fun _ _ h => by cases h)]
          exact hcomp z (Q.variety_addConst_subset v hv_free a hz).1
        have ⟨hv_dead, hDead_pres, hFree_lin, hFree_inMap⟩ :=
          dead_pres_of_stepForb C Q lin' inMap gateOv v hlin_v
            (fun i hi => hlin_forb i (Finset.mem_insert_of_mem hi)) hzero_v
            (fun i hi => huniq_forb i (Finset.mem_insert_of_mem hi))
        have hdead' : ∀ i ∈ Q'.elimSet, inDeg C' i = 0 := by
          intro i hi; change i ∈ insert v Q.elimSet at hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact hv_dead
          · exact hDead_pres i (hdead i hi')
        have hv_const := b2SimplifyProgramOv_env_input_const inMap gateOv C.nl (Fin.castAdd C.linSize v) a hin_v
        have ⟨hM_elim, c_M, hM_const⟩ : M ∈ S_ov.eliminated ∧ ∃ c_M, S_ov.env (.gate M) = .const c_M := by
          rcases hctrl with ⟨hl, hc⟩ | ⟨hr, hc⟩
          · exact b2SimplifyProgramOv_env_const_of_left_ctrl inMap gateOv C.nl M a c_m (by rw [hl, hv_const]) hc
          · exact b2SimplifyProgramOv_env_const_of_right_ctrl inMap gateOv C.nl M a c_m (by rw [hr, hv_const]) hc
        have hG_elim : G ∈ S_ov.eliminated := b2SimplifyProgramOv_mem_elim_of_arg_const inMap gateOv C.nl G a
          (by rcases hvG with hl | hr <;> [exact Or.inl (by rw [hl, hv_const]); exact Or.inr (by rw [hr, hv_const])])
        have hB_elim : B ∈ S_ov.eliminated := b2SimplifyProgramOv_mem_elim_of_arg_const inMap gateOv C.nl B c_M
          (by rcases hB_rM with hl | hr <;> [exact Or.inl (by rw [hl, hM_const]); exact Or.inr (by rw [hr, hM_const])])
        have hvw_v : 9 ≤ varWeight C Q v := varWeight_ge_nine C Q v (by omega)
        have hQ'_rhs : Q'.rhsSet ⊆ Q.rhsSet := Finset.erase_subset v Q.rhsSet
        have hFree_lin0 : ∀ z ∈ freeDeg1Inputs C Q, linDeg C' z = 0 := fun z hz => by
          have := hFree_lin z hz; have := hnorm.hN4 z hz; dsimp only [C']; omega
        rcases hGood_safe_of_not_C5 C Q hnorm lin' inMap gateOv hFree_lin0 hFree_inMap B hB_elim hnotC5 with
          hB_safe | ⟨D, hBD_lt, hDr, _, hD_elim⟩
        · have hGM : G ≠ M := hGxM
          have hc3_MGB : ({M, G, B} : Finset (Fin C.nlSize)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hGM.symm, hBM.symm]), Finset.card_pair hGxB]
          have hMGB_sub : ({M, G, B} : Finset (Fin C.nlSize)) ⊆ S_ov.eliminated := fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption
          have hMGB_safe : ∀ u ∈ ({M, G, B} : Finset (Fin C.nlSize)), ∀ z ∈ freeDeg1Inputs C Q,
              z ∉ ({v} : Finset (Fin n)) → z ∉ (∅ : Finset (Fin n)) → 2 ≤ inDeg C' z →
              symHits (Fin.castAdd L' z) (S_ov.env (.gate u)) = 1 →
              ((C.nl.lines u).left = .input (Fin.castAdd C.linSize z) ∨
               (C.nl.lines u).right = .input (Fin.castAdd C.linSize z)) → False := by
            intro u hu z hz _ _ h2 hhit hread
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · have ⟨h1, h2'⟩ := hM_no_free z hz; rcases hread with hl | hr <;> [exact h1 hl; exact h2' hr]
            · have ⟨h1, h2'⟩ := hG_no_free z hz; rcases hread with hl | hr <;> [exact h1 hl; exact h2' hr]
            · exact hB_safe z hz h2 hhit hread
          rcases hpref with hv_rq | hw_nrq
          · have hvw10 : varWeight C Q v = 10 := varWeight_eq_ten_of_mem_rhs C Q v (by omega) hv_rq
            have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' 0 (by omega)
              {M, G, B} ∅ hMGB_sub (Finset.empty_subset _) (Finset.disjoint_empty_right _)
              {v} ∅ ∅ ∅ (by simp)
              (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hv_dead)
              (fun _ h => by cases h) (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0)
              (fun _ h => by cases h) hDead_pres
              (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu) hMGB_safe
            simp only [hc3_MGB, Finset.sum_singleton, Finset.card_empty, Finset.empty_inter, mul_zero, add_zero] at hdrop
            exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
          · -- `w ∉ Q.rhsSet`: check `G`'s sole consumer (either eliminated `+4`, or `w ∈ Dropped (+1)`)!
            have hw_uniq_in := huniq_forb w (Finset.mem_insert_self w _) hvw.symm
            have hw_lin'_0 : linDeg C' w = 0 := (linDeg_eq_zero_iff C' w).mpr (hlin_forb w (Finset.mem_insert_self w _))
            have hother_w : ∀ u : Fin C.nlSize, u ≠ G →
                ((C.nl.lines u).left = .input (Fin.castAdd C.linSize w) ∨
                 (C.nl.lines u).right = .input (Fin.castAdd C.linSize w)) →
                u ∈ S_ov.eliminated ∧ symHits (Fin.castAdd L' w) (S_ov.env (.gate u)) = 0 := by
              intro u hne hr
              have huM : u = M := by rcases hreads_w u hr with h | h; exact h; exact absurd h hne
              rw [huM]; exact ⟨hM_elim, by rw [hM_const]; rfl⟩
            have finish_w_dropped : inDeg C' w ≤ 1 → HasQuadStep25 (d := d) C Q b := by
              intro hw1
              have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' 0 (by omega)
                {M, G, B} ∅ hMGB_sub (Finset.empty_subset _) (Finset.disjoint_empty_right _)
                {v} {w} ∅ ∅ (by simp [hvw])
                (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hv_dead)
                (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact ⟨by omega, hw1, hw_nrq, fun hm => hw_nrq (hQ'_rhs hm)⟩)
                (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0) (fun _ h => by cases h) hDead_pres
                (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu) hMGB_safe
              simp only [hc3_MGB, Finset.sum_singleton, Finset.card_singleton, Finset.card_empty,
                Finset.empty_inter, mul_zero, add_zero] at hdrop
              exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
            by_cases hG_out0 : outUses C.out (.gate G) = 0
            · have hG_nl1 : nlPortDeg C.nl (.gate G) = 1 := by unfold wireUseCount at hG_use1; omega
              obtain ⟨H, hHr⟩ := exists_reader_of_nlPortDeg_ge_one C.nl (.gate G) (by omega)
              have huniqH := unique_reader_of_nlPortDeg_eq_one C.nl (.gate G) hG_nl1 H hHr
              have hGH_lt : G.val < H.val := by
                rcases hHr with hl | hr <;> [have := C.nl.lines_left_lt H; have := C.nl.lines_right_lt H] <;>
                  [rw [hl] at this; rw [hr] at this] <;> exact this
              have hHG : H ≠ G := fun h => by rw [h] at hGH_lt; omega
              have hHM : H ≠ M := fun h => by rw [h] at hGH_lt; change G.val < 0 at hGH_lt; omega
              have hHB : H ≠ B := fun h => by subst h; rcases hHr with hl | hr <;> [exact hB_no_G.1 hl; exact hB_no_G.2 hr]
              by_cases hHel : H ∈ S_ov.eliminated
              · have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' 0 (by omega)
                  {M, G, B} {H} hMGB_sub (Finset.singleton_subset_iff.mpr hHel)
                  (by rw [Finset.disjoint_singleton_right]; simp [hHM, hHG, hHB])
                  {v} ∅ ∅ ∅ (by simp)
                  (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hv_dead)
                  (fun _ h => by cases h) (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0)
                  (fun _ h => by cases h) hDead_pres
                  (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu) hMGB_safe
                simp only [hc3_MGB, Finset.card_singleton, Finset.sum_singleton, Finset.card_empty,
                  Finset.empty_inter, mul_zero, add_zero] at hdrop
                exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
              · have ⟨hne_z, hnl'_le1⟩ := b2SimplifyProgramOv_sole_consumer_kept inMap gateOv C.nl
                  (Fin.castAdd L' w) (Fin.castAdd C.linSize w) hw_uniq_in G H hG_elim hHel
                  hother_w huniqH (hnorm.hN1c H).1
                have hw_out'_0 := outUses_simplifyWith_eq_zero_of_hits_zero C lin' inMap gateOv
                  (Fin.castAdd L' w) (Fin.castAdd C.linSize w) hw_uniq_in hw_out0
                  (fun u => if hu : u = G then Or.inl (hu ▸ hG_out0) else Or.inr (hne_z u hu))
                refine finish_w_dropped ?_
                unfold inDeg; change linDeg C' w + nlPortDeg (b2SimplifyProgramOv inMap gateOv C.nl).program (.input (Fin.castAdd L' w)) +
                  outUses C'.out (.input (Fin.castAdd L' w)) ≤ 1
                dsimp only [C'] at hw_out'_0 hw_lin'_0 ⊢; omega
            · have hG_nl0 : nlPortDeg C.nl (.gate G) = 0 := by unfold wireUseCount at hG_use1; omega
              have hnl'_0 := nlPortDeg_eq_zero_of_sole_elim_no_consumers inMap gateOv C.nl
                (Fin.castAdd L' w) (Fin.castAdd C.linSize w) hw_uniq_in G hG_elim hG_nl0 hother_w
              have hw_out'_le1 : outUses C'.out (.input (Fin.castAdd L' w)) ≤ 1 := by
                cases C'.out with | const _ => simp [outUses] | wire _ _ => simp only [outUses]; split_ifs <;> omega
              refine finish_w_dropped ?_
              unfold inDeg; change linDeg C' w + nlPortDeg (b2SimplifyProgramOv inMap gateOv C.nl).program (.input (Fin.castAdd L' w)) +
                outUses C'.out (.input (Fin.castAdd L' w)) ≤ 1; omega
        · -- `B` has sole consumer `D ∈ S_ov.eliminated`: `D ≠ M, D ≠ B, D ≠ G` ⇒ `9 + 10 + 8 = 27`!
          have hGM : G ≠ M := hGxM
          have hDM : D ≠ M := fun h => by rw [h] at hBD_lt; omega
          have hDB : D ≠ B := fun h => by rw [h] at hBD_lt; omega
          have hDG : D ≠ G := fun h => by subst h; rcases hDr with hl | hr <;> [exact hG_no_B.1 hl; exact hG_no_B.2 hr]
          have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' 0 (by omega)
            {M, G} {B, D}
            (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
            (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
            (by rw [Finset.disjoint_left]; intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
                rcases hu with rfl | rfl
                · push Not; exact ⟨hBM.symm, hDM.symm⟩
                · push Not; exact ⟨hGxB, hDG.symm⟩)
            {v} ∅ ∅ ∅ (by simp)
            (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hv_dead)
            (fun _ h => by cases h) (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0)
            (fun _ h => by cases h) hDead_pres
            (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu)
            (fun u hu z hz _ _ _ _ hread => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · have ⟨h1, h2⟩ := hM_no_free z hz; rcases hread with hl | hr <;> [exact h1 hl; exact h2 hr]
              · have ⟨h1, h2⟩ := hG_no_free z hz; rcases hread with hl | hr <;> [exact h1 hl; exact h2 hr])
          simp only [Finset.card_pair hGM.symm, Finset.card_pair hDB.symm, Finset.sum_singleton,
            Finset.card_empty, Finset.empty_inter, mul_zero, add_zero] at hdrop
          exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
      by_cases hx_rq : x ∈ Q.rhsSet
      · exact do_C6c x y hxy hx2 hy2 hy_lin0 hy_out0 (Or.inl hMl) hG_rx (fun u hu => by simpa [hGy_eq] using hreads_y u hu) (Or.inl hx_rq)
      · by_cases hy_rq : y ∈ Q.rhsSet
        · exact do_C6c y x hxy.symm hy2 hx2 hx_lin0 hx_out0 (Or.inr hMr) hG_ry hreads_x (Or.inl hy_rq)
        · exact do_C6c x y hxy hx2 hy2 hy_lin0 hy_out0 (Or.inl hMl) hG_rx (fun u hu => by simpa [hGy_eq] using hreads_y u hu) (Or.inr hy_rq)
  · -- **CASE C7 (`G_x ≠ G_y` — Residual Isolated):**
    -- Step C7.0: Peel off if `G_v` reads any `w_f ∈ freeDeg1Inputs C Q` (`31 ≥ 25`)!
    have peel_free : ∀ (v : Fin n) (G_v : Fin C.nlSize),
        inDeg C v = 2 → G_v ≠ M →
        ((C.nl.lines M).left = .input (Fin.castAdd C.linSize v) ∨ (C.nl.lines M).right = .input (Fin.castAdd C.linSize v)) →
        ((C.nl.lines G_v).left = .input (Fin.castAdd C.linSize v) ∨ (C.nl.lines G_v).right = .input (Fin.castAdd C.linSize v)) →
        ∀ w_f ∈ freeDeg1Inputs C Q,
        ((C.nl.lines G_v).left = .input (Fin.castAdd C.linSize w_f) ∨
         (C.nl.lines G_v).right = .input (Fin.castAdd C.linSize w_f)) →
        HasQuadStep25 (d := d) C Q b := by
      intro v G_v hv2 hGvM hvM hGv_rv w_f hwf hGv_rwf
      have hv_free : v ∉ Q.elimSet := fun hm => by have := hdead v hm; omega
      have hwf_deg1 : inDeg C w_f = 1 := (Finset.mem_filter.mp hwf).2.1
      have hwf_lin0 : linDeg C w_f = 0 := hnorm.hN4 w_f hwf
      have hwf_ne_v : w_f ≠ v := fun h => by rw [h] at hwf_deg1; omega
      have hGv_pair : ((C.nl.lines G_v).left = .input (Fin.castAdd C.linSize v) ∧
                       (C.nl.lines G_v).right = .input (Fin.castAdd C.linSize w_f)) ∨
                      ((C.nl.lines G_v).left = .input (Fin.castAdd C.linSize w_f) ∧
                       (C.nl.lines G_v).right = .input (Fin.castAdd C.linSize v)) := by
        rcases hGv_rv with h1 | h2 <;> rcases hGv_rwf with h3 | h4
        · exact absurd (Fin.ext (by simpa using congrArg Fin.val (B2Wire.input.inj (h1.symm.trans h3)))) hwf_ne_v.symm
        · exact Or.inl ⟨h1, h4⟩
        · exact Or.inr ⟨h3, h2⟩
        · exact absurd (Fin.ext (by simpa using congrArg Fin.val (B2Wire.input.inj (h2.symm.trans h4)))) hwf_ne_v.symm
      -- By `hnorm.hN0`, `G_v` reads two primary inputs ⇒ MUST be `AND`-type!
      have hGv_and : isAndTypeB2Op (C.nl.lines G_v).op = true := by
        rcases (isEssentialB2Op_iff_linear_or_andType (C.nl.lines G_v).op).mp (hnorm.hN1c G_v).2 with hlin | hand
        · rcases hGv_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (hnorm.hN0 G_v hlin _ _ h1 h2) id
          · exact absurd (hnorm.hN0 G_v hlin _ _ h1 h2) id
        · exact hand
      have hctrlGv : ∃ a c_g : Bool,
          (((C.nl.lines G_v).left = .input (Fin.castAdd C.linSize v) ∧ ∀ b', (C.nl.lines G_v).op a b' = c_g) ∨
           ((C.nl.lines G_v).right = .input (Fin.castAdd C.linSize v) ∧ ∀ a', (C.nl.lines G_v).op a' a = c_g)) := by
        rcases hGv_rv with hl | hr
        · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_left hGv_and; exact ⟨a, c, Or.inl ⟨hl, hc⟩⟩
        · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_right hGv_and; exact ⟨a, c, Or.inr ⟨hr, hc⟩⟩
      obtain ⟨a, c_g, hctrl⟩ := hctrlGv
      obtain ⟨L', lin', inMap, hdLin, hlin_v, hlin_forb, hin_v, hzero_v, huniq_forb, hin_ev, _⟩ :=
        build_const_step C Q hnorm.hN1d v hv_free a (stepForb C Q) (stepForb_linDeg_zero C Q hnorm.hN4)
          none (fun _ _ h => by cases h)
      let Q' := Q.addConst v hv_free a
      let gateOv : Fin C.nlSize → Option Bool := fun _ => none
      let C' := C.simplifyWith lin' inMap gateOv
      let S_ov := b2SimplifyProgramOv inMap gateOv C.nl
      have hcomp' : ∀ z ∈ Q'.variety, C'.eval z = xor b (f z) := by
        intro z hz
        rw [C.eval_simplifyWith lin' inMap gateOv z (hin_ev z hz) (fun _ _ h => by cases h)]
        exact hcomp z (Q.variety_addConst_subset v hv_free a hz).1
      have ⟨hv_dead, hDead_pres, hFree_lin, hFree_inMap⟩ :=
        dead_pres_of_stepForb C Q lin' inMap gateOv v hlin_v hlin_forb hzero_v huniq_forb
      have hdead' : ∀ i ∈ Q'.elimSet, inDeg C' i = 0 := by
        intro i hi; change i ∈ insert v Q.elimSet at hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hv_dead
        · exact hDead_pres i (hdead i hi')
      have hv_const := b2SimplifyProgramOv_env_input_const inMap gateOv C.nl (Fin.castAdd C.linSize v) a hin_v
      have hM_elim : M ∈ S_ov.eliminated := b2SimplifyProgramOv_mem_elim_of_arg_const inMap gateOv C.nl M a
        (by rcases hvM with hl | hr <;> [exact Or.inl (by rw [hl, hv_const]); exact Or.inr (by rw [hr, hv_const])])
      have ⟨hGv_elim, c_Gv, hGv_const⟩ : G_v ∈ S_ov.eliminated ∧ ∃ c', S_ov.env (.gate G_v) = .const c' := by
        rcases hctrl with ⟨hl, hc⟩ | ⟨hr, hc⟩
        · exact b2SimplifyProgramOv_env_const_of_left_ctrl inMap gateOv C.nl G_v a c_g (by rw [hl, hv_const]) hc
        · exact b2SimplifyProgramOv_env_const_of_right_ctrl inMap gateOv C.nl G_v a c_g (by rw [hr, hv_const]) hc
      obtain ⟨H, hGH_lt, _, hH_elim⟩ :=
        exists_consumer_of_const_env C Q hnorm Q' hS hf b lin' inMap gateOv hcomp' G_v c_Gv hGv_const
      have hHG : H ≠ G_v := fun h => by rw [h] at hGH_lt; omega
      have hHM : H ≠ M := fun h => by rw [h] at hGH_lt; change G_v.val < 0 at hGH_lt; omega
      -- `w_f` becomes DEAD (`inDeg C' w_f = 0`) because `G_v` was its sole reader and became `.const`!
      have hwf_nl_ge1 : 1 ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize w_f)) := by
        have hle := Finset.single_le_sum (f := fun u : Fin C.nlSize =>
          (if (C.nl.lines u).left = .input (Fin.castAdd C.linSize w_f) then 1 else 0) +
          (if (C.nl.lines u).right = .input (Fin.castAdd C.linSize w_f) then 1 else 0))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ G_v)
        change _ ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize w_f)) at hle
        rcases hGv_rwf with hl | hr <;> [simp [hl] at hle; simp [hr] at hle] <;> omega
      have hwf_nl1 : nlPortDeg C.nl (.input (Fin.castAdd C.linSize w_f)) = 1 := by unfold inDeg at hwf_deg1; omega
      have hwf_out0 : outUses C.out (.input (Fin.castAdd C.linSize w_f)) = 0 := by unfold inDeg at hwf_deg1; omega
      have hwf_uniq := huniq_forb w_f (Finset.mem_union_left _ hwf) hwf_ne_v
      have ⟨hall0_wf, hnl'_wf⟩ := b2SimplifyProgramOv_unique_source_no_hit inMap gateOv C.nl
        (Fin.castAdd L' w_f) (Fin.castAdd C.linSize w_f) hwf_uniq G_v
        (unique_reader_of_nlPortDeg_eq_one C.nl (.input (Fin.castAdd C.linSize w_f)) hwf_nl1 G_v hGv_rwf)
        (by
          rcases hGv_rwf with hl | hr
          · exact Or.inr (fun h => (hnorm.hN1c G_v).1 (hl.trans h.symm))
          · exact Or.inl (fun h => (hnorm.hN1c G_v).1 (h.trans hr.symm)))
        (by rw [hGv_const]; rfl)
      dsimp only [S_ov] at hGv_elim
      simp only [hGv_elim, ↓reduceIte] at hnl'_wf
      have hwf_dead : inDeg C' w_f = 0 := by
        rw [inDeg_eq_zero_iff]
        refine ⟨(linDeg_eq_zero_iff C' w_f).mpr (hlin_forb w_f (Finset.mem_union_left _ hwf)),
          by change nlPortDeg (b2SimplifyProgramOv inMap gateOv C.nl).program (.input (Fin.castAdd L' w_f)) = 0; omega,
          outUses_simplifyWith_eq_zero_of_hits_zero C lin' inMap gateOv
            (Fin.castAdd L' w_f) (Fin.castAdd C.linSize w_f) hwf_uniq hwf_out0 (fun u => Or.inr (hall0_wf u))⟩
      have hvw_v : 9 ≤ varWeight C Q v := varWeight_ge_nine C Q v (by omega)
      have hvw_wf : 8 ≤ varWeight C Q w_f := varWeight_ge_eight C Q w_f (by omega)
      have hQ'_rhs : Q'.rhsSet ⊆ Q.rhsSet := Finset.erase_subset v Q.rhsSet
      have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' 0 (by omega)
        {M, G_v} {H}
        (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
        (Finset.singleton_subset_iff.mpr hH_elim)
        (by rw [Finset.disjoint_singleton_right]; simp [hHM, hHG])
        {v, w_f} ∅ ∅ ∅ (by simp)
        (fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
        (fun _ h => by cases h) (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0)
        (fun _ h => by cases h) hDead_pres
        (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu)
        (fun u hu z hz _ _ _ hhit hread => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · have ⟨h1, h2⟩ := hM_no_free z hz; rcases hread with hl | hr <;> [exact h1 hl; exact h2 hr]
          · rw [hGv_const] at hhit; simp at hhit)
      simp only [Finset.card_pair hGvM.symm, Finset.card_singleton, Finset.sum_pair hwf_ne_v.symm,
        Finset.card_empty, Finset.empty_inter, mul_zero, add_zero] at hdrop
      exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
    by_cases hex_fx : ∃ w_f ∈ freeDeg1Inputs C Q,
        (C.nl.lines G_x).left = .input (Fin.castAdd C.linSize w_f) ∨
        (C.nl.lines G_x).right = .input (Fin.castAdd C.linSize w_f)
    · obtain ⟨w_f, hwf, hrwf⟩ := hex_fx
      exact peel_free x G_x hx2 hGxM (Or.inl hMl) hGx_r w_f hwf hrwf
    · by_cases hex_fy : ∃ w_f ∈ freeDeg1Inputs C Q,
          (C.nl.lines G_y).left = .input (Fin.castAdd C.linSize w_f) ∨
          (C.nl.lines G_y).right = .input (Fin.castAdd C.linSize w_f)
      · obtain ⟨w_f, hwf, hrwf⟩ := hex_fy
        exact peel_free y G_y hy2 hGyM (Or.inr hMr) hGy_r w_f hwf hrwf
      · -- NEITHER `G_x` NOR `G_y` reads ANY `w_f ∈ freeDeg1Inputs C Q` ⇒ BOTH are `hGood_safe` (`+5`)!
        have hGx_no_free : ∀ z ∈ freeDeg1Inputs C Q,
            (C.nl.lines G_x).left ≠ .input (Fin.castAdd C.linSize z) ∧
            (C.nl.lines G_x).right ≠ .input (Fin.castAdd C.linSize z) := by
          intro z hz; exact ⟨fun hl => hex_fx ⟨z, hz, Or.inl hl⟩, fun hr => hex_fx ⟨z, hz, Or.inr hr⟩⟩
        have hGy_no_free : ∀ z ∈ freeDeg1Inputs C Q,
            (C.nl.lines G_y).left ≠ .input (Fin.castAdd C.linSize z) ∧
            (C.nl.lines G_y).right ≠ .input (Fin.castAdd C.linSize z) := by
          intro z hz; exact ⟨fun hl => hex_fy ⟨z, hz, Or.inl hl⟩, fun hr => hex_fy ⟨z, hz, Or.inr hr⟩⟩
        -- Main symmetric C7 helper `try_C7(v, w, G_v, G_w)`:
        -- Works whenever EITHER `(v ∈ R ∧ w ∉ R)` OR `((v ∈ R ∨ w ∉ R) ∧ G_v does not read .gate B)`!
        have try_C7 : ∀ (v w : Fin n) (G_v G_w : Fin C.nlSize),
            v ≠ w → inDeg C v = 2 → inDeg C w = 2 → linDeg C w = 0 →
            outUses C.out (.input (Fin.castAdd C.linSize w)) = 0 →
            G_v ≠ M → G_w ≠ M → G_v ≠ B → G_w ≠ B → G_v ≠ G_w →
            ((C.nl.lines M).left = .input (Fin.castAdd C.linSize v) ∨ (C.nl.lines M).right = .input (Fin.castAdd C.linSize v)) →
            ((C.nl.lines G_v).left = .input (Fin.castAdd C.linSize v) ∨ (C.nl.lines G_v).right = .input (Fin.castAdd C.linSize v)) →
            (∀ u : Fin C.nlSize, ((C.nl.lines u).left = .input (Fin.castAdd C.linSize w) ∨
              (C.nl.lines u).right = .input (Fin.castAdd C.linSize w)) → u = M ∨ u = G_w) →
            (∀ z ∈ freeDeg1Inputs C Q, (C.nl.lines G_v).left ≠ .input (Fin.castAdd C.linSize z) ∧
              (C.nl.lines G_v).right ≠ .input (Fin.castAdd C.linSize z)) →
            (∀ z ∈ freeDeg1Inputs C Q, (C.nl.lines G_w).left ≠ .input (Fin.castAdd C.linSize z) ∧
              (C.nl.lines G_w).right ≠ .input (Fin.castAdd C.linSize z)) →
            (v ∈ Q.rhsSet ∧ w ∉ Q.rhsSet) ∨
              ((v ∈ Q.rhsSet ∨ w ∉ Q.rhsSet) ∧
                (((C.nl.lines G_v).left ≠ .gate B ∧ (C.nl.lines G_v).right ≠ .gate B) ∨ 2 ≤ nlPortDeg C.nl (.gate B))) →
            HasQuadStep25 (d := d) C Q b := by
          intro v w G_v G_w hvw hv2 hw2 hw_lin0 hw_out0 hGvM hGwM hGvB hGwB hGvGw
            hvM hGv_rv hreads_w hGv_nf hGw_nf hcond_c7
          have hv_free : v ∉ Q.elimSet := fun hm => by have := hdead v hm; omega
          obtain ⟨a, c_m, hctrl⟩ := hctrl_M v hvM
          let Forb := insert w (stepForb C Q)
          have hForb : ∀ i ∈ Forb, linDeg C i = 0 := by
            intro i hi; rcases Finset.mem_insert.mp hi with hi_eq | hi'
            · rw [hi_eq]; exact hw_lin0
            · exact stepForb_linDeg_zero C Q hnorm.hN4 i hi'
          obtain ⟨L', lin', inMap, hdLin, hlin_v, hlin_forb, hin_v, hzero_v, huniq_forb, hin_ev, _⟩ :=
            build_const_step C Q hnorm.hN1d v hv_free a Forb hForb none (fun _ _ h => by cases h)
          let Q' := Q.addConst v hv_free a
          let gateOv : Fin C.nlSize → Option Bool := fun _ => none
          let C' := C.simplifyWith lin' inMap gateOv
          let S_ov := b2SimplifyProgramOv inMap gateOv C.nl
          have hcomp' : ∀ z ∈ Q'.variety, C'.eval z = xor b (f z) := by
            intro z hz
            rw [C.eval_simplifyWith lin' inMap gateOv z (hin_ev z hz) (fun _ _ h => by cases h)]
            exact hcomp z (Q.variety_addConst_subset v hv_free a hz).1
          have ⟨hv_dead, hDead_pres, hFree_lin, hFree_inMap⟩ :=
            dead_pres_of_stepForb C Q lin' inMap gateOv v hlin_v
              (fun i hi => hlin_forb i (Finset.mem_insert_of_mem hi)) hzero_v
              (fun i hi => huniq_forb i (Finset.mem_insert_of_mem hi))
          have hdead' : ∀ i ∈ Q'.elimSet, inDeg C' i = 0 := by
            intro i hi; change i ∈ insert v Q.elimSet at hi
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact hv_dead
            · exact hDead_pres i (hdead i hi')
          have hv_const := b2SimplifyProgramOv_env_input_const inMap gateOv C.nl (Fin.castAdd C.linSize v) a hin_v
          have ⟨hM_elim, c_M, hM_const⟩ : M ∈ S_ov.eliminated ∧ ∃ c_M, S_ov.env (.gate M) = .const c_M := by
            rcases hctrl with ⟨hl, hc⟩ | ⟨hr, hc⟩
            · exact b2SimplifyProgramOv_env_const_of_left_ctrl inMap gateOv C.nl M a c_m (by rw [hl, hv_const]) hc
            · exact b2SimplifyProgramOv_env_const_of_right_ctrl inMap gateOv C.nl M a c_m (by rw [hr, hv_const]) hc
          have hGv_elim : G_v ∈ S_ov.eliminated := b2SimplifyProgramOv_mem_elim_of_arg_const inMap gateOv C.nl G_v a
            (by rcases hGv_rv with hl | hr <;> [exact Or.inl (by rw [hl, hv_const]); exact Or.inr (by rw [hr, hv_const])])
          have hB_elim : B ∈ S_ov.eliminated := b2SimplifyProgramOv_mem_elim_of_arg_const inMap gateOv C.nl B c_M
            (by rcases hB_rM with hl | hr <;> [exact Or.inl (by rw [hl, hM_const]); exact Or.inr (by rw [hr, hM_const])])
          have hvw_v : 9 ≤ varWeight C Q v := varWeight_ge_nine C Q v (by omega)
          have hQ'_rhs : Q'.rhsSet ⊆ Q.rhsSet := Finset.erase_subset v Q.rhsSet
          by_cases hGw_el : G_w ∈ S_ov.eliminated
          · -- `G_w` ALSO eliminated ⇒ `{M, G_v, G_w} (+15) + {B} (+4) + v (9) = 28 ≥ 25`!
            have hc3 : ({M, G_v, G_w} : Finset (Fin C.nlSize)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hGvM.symm, hGwM.symm]), Finset.card_pair hGvGw]
            have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' 0 (by omega)
              {M, G_v, G_w} {B}
              (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption)
              (Finset.singleton_subset_iff.mpr hB_elim)
              (by rw [Finset.disjoint_singleton_right]; simp [hBM, hGvB.symm, hGwB.symm])
              {v} ∅ ∅ ∅ (by simp)
              (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hv_dead)
              (fun _ h => by cases h) (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0)
              (fun _ h => by cases h) hDead_pres
              (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu)
              (fun u hu z hz _ _ _ _ hread => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl | rfl
                · have ⟨h1, h2⟩ := hM_no_free z hz; rcases hread with hl | hr <;> [exact h1 hl; exact h2 hr]
                · have ⟨h1, h2⟩ := hGv_nf z hz; rcases hread with hl | hr <;> [exact h1 hl; exact h2 hr]
                · have ⟨h1, h2⟩ := hGw_nf z hz; rcases hread with hl | hr <;> [exact h1 hl; exact h2 hr])
            simp only [hc3, Finset.card_singleton, Finset.sum_singleton, Finset.card_empty,
              Finset.empty_inter, mul_zero, add_zero] at hdrop
            exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
          · -- `G_w` is KEPT ⇒ `inDeg C' w ≤ 1` (by `b2SimplifyProgramOv_deg2_one_elim_one_kept`)!
            have hw_uniq_in := huniq_forb w (Finset.mem_insert_self w _) hvw.symm
            have ⟨hall0_w, hnl'_w⟩ := b2SimplifyProgramOv_deg2_one_elim_one_kept inMap gateOv C.nl
              (Fin.castAdd L' w) (Fin.castAdd C.linSize w) hw_uniq_in M G_w
              hM_elim (by rw [hM_const]; rfl) hGw_el hreads_w (hnorm.hN1c G_w).1
            have hw_out'_0 := outUses_simplifyWith_eq_zero_of_hits_zero C lin' inMap gateOv
              (Fin.castAdd L' w) (Fin.castAdd C.linSize w) hw_uniq_in hw_out0 (fun u => Or.inr (hall0_w u))
            have hw_lin'_0 : linDeg C' w = 0 := (linDeg_eq_zero_iff C' w).mpr (hlin_forb w (Finset.mem_insert_self w _))
            have hw_deg'_le1 : inDeg C' w ≤ 1 := by
              unfold inDeg; change linDeg C' w + nlPortDeg (b2SimplifyProgramOv inMap gateOv C.nl).program (.input (Fin.castAdd L' w)) +
                outUses C'.out (.input (Fin.castAdd L' w)) ≤ 1
              dsimp only [C'] at hw_out'_0 hw_lin'_0 ⊢; omega
            have hFree_lin0 : ∀ z ∈ freeDeg1Inputs C Q, linDeg C' z = 0 := fun z hz => by
              have := hFree_lin z hz; have := hnorm.hN4 z hz; dsimp only [C']; omega
            rcases hGood_safe_of_not_C5 C Q hnorm lin' inMap gateOv hFree_lin0 hFree_inMap B hB_elim hnotC5 with
              hB_safe | ⟨D, hBD_lt, hDr, huniqD, hD_elim⟩
            · -- `B` is `hGood_safe` ⇒ `K_good = {M, G_v, B} (+15)`!
              have hc3 : ({M, G_v, B} : Finset (Fin C.nlSize)).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [hGvM.symm, hBM.symm]), Finset.card_pair hGvB]
              have hMGB_sub : ({M, G_v, B} : Finset (Fin C.nlSize)) ⊆ S_ov.eliminated := fun u hu => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption
              have hMGB_safe : ∀ u ∈ ({M, G_v, B} : Finset (Fin C.nlSize)), ∀ z ∈ freeDeg1Inputs C Q,
                  z ∉ ({v} : Finset (Fin n)) → z ∉ (∅ : Finset (Fin n)) → 2 ≤ inDeg C' z →
                  symHits (Fin.castAdd L' z) (S_ov.env (.gate u)) = 1 →
                  ((C.nl.lines u).left = .input (Fin.castAdd C.linSize z) ∨
                   (C.nl.lines u).right = .input (Fin.castAdd C.linSize z)) → False := by
                intro u hu z hz _ _ h2 hhit hread
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl | rfl
                · have ⟨h1, h2'⟩ := hM_no_free z hz; rcases hread with hl | hr <;> [exact h1 hl; exact h2' hr]
                · have ⟨h1, h2'⟩ := hGv_nf z hz; rcases hread with hl | hr <;> [exact h1 hl; exact h2' hr]
                · exact hB_safe z hz h2 hhit hread
              have hor : v ∈ Q.rhsSet ∨ w ∉ Q.rhsSet := by
                rcases hcond_c7 with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact Or.inl h1
                · exact h1
              rcases hor with hv_rq | hw_nrq
              · have hvw10 := varWeight_eq_ten_of_mem_rhs C Q v (by omega) hv_rq
                have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' 0 (by omega)
                  {M, G_v, B} ∅ hMGB_sub (Finset.empty_subset _) (Finset.disjoint_empty_right _)
                  {v} ∅ ∅ ∅ (by simp)
                  (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hv_dead)
                  (fun _ h => by cases h) (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0)
                  (fun _ h => by cases h) hDead_pres
                  (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu) hMGB_safe
                simp only [hc3, Finset.sum_singleton, Finset.card_empty, Finset.empty_inter, mul_zero, add_zero] at hdrop
                exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
              · have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' 0 (by omega)
                  {M, G_v, B} ∅ hMGB_sub (Finset.empty_subset _) (Finset.disjoint_empty_right _)
                  {v} {w} ∅ ∅ (by simp [hvw])
                  (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hv_dead)
                  (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact ⟨by omega, hw_deg'_le1, hw_nrq, fun hm => hw_nrq (hQ'_rhs hm)⟩)
                  (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0) (fun _ h => by cases h) hDead_pres
                  (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu) hMGB_safe
                simp only [hc3, Finset.sum_singleton, Finset.card_singleton, Finset.card_empty,
                  Finset.empty_inter, mul_zero, add_zero] at hdrop
                exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
            · -- `B` has sole consumer `D ∈ S_ov.eliminated`:
              have hDM : D ≠ M := fun h => by rw [h] at hBD_lt; omega
              have hDB : D ≠ B := fun h => by rw [h] at hBD_lt; omega
              by_cases hDGv : D = G_v
              · -- `D = G_v`: by `hcond_c7`, we MUST be in `(v ∈ Q.rhsSet ∧ w ∉ Q.rhsSet)` ⇒ `10 + 1 + 10 + 4 = 25`!
                have ⟨hv_rq, hw_nrq⟩ : v ∈ Q.rhsSet ∧ w ∉ Q.rhsSet := by
                  rcases hcond_c7 with h | ⟨_, hnl_or_2⟩
                  · exact h
                  · exfalso
                    rcases hnl_or_2 with ⟨hnl, hnr⟩ | hnl2
                    · rw [hDGv] at hDr; rcases hDr with hl | hr <;> [exact hnl hl; exact hnr hr]
                    · obtain ⟨u₁, u₂, h12, hu₁, hu₂⟩ :=
                        exists_two_readers_of_nlPortDeg_ge_two C.nl (fun u => (hnorm.hN1c u).1) (.gate B) hnl2
                      exact h12 ((huniqD u₁ hu₁).trans (huniqD u₂ hu₂).symm)
                have hvw10 := varWeight_eq_ten_of_mem_rhs C Q v (by omega) hv_rq
                have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' 0 (by omega)
                  {M, G_v} {B}
                  (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
                  (Finset.singleton_subset_iff.mpr hB_elim)
                  (by rw [Finset.disjoint_singleton_right]; simp [hBM, hGvB.symm])
                  {v} {w} ∅ ∅ (by simp [hvw])
                  (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hv_dead)
                  (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact ⟨by omega, hw_deg'_le1, hw_nrq, fun hm => hw_nrq (hQ'_rhs hm)⟩)
                  (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0) (fun _ h => by cases h) hDead_pres
                  (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu)
                  (fun u hu z hz _ _ _ _ hread => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with rfl | rfl
                    · have ⟨h1, h2⟩ := hM_no_free z hz; rcases hread with hl | hr <;> [exact h1 hl; exact h2 hr]
                    · have ⟨h1, h2⟩ := hGv_nf z hz; rcases hread with hl | hr <;> [exact h1 hl; exact h2 hr])
                simp only [Finset.card_pair hGvM.symm, Finset.card_singleton, Finset.sum_singleton,
                  Finset.card_empty, Finset.empty_inter, mul_zero, add_zero] at hdrop
                exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
              · -- `D ≠ G_v` ⇒ `{M, G_v} (+10) + {B, D} (+8) + v (9) = 27 ≥ 25`!
                have hdrop := quadPot_drop_of_simplifyWith C Q lin' inMap gateOv Q' 0 (by omega)
                  {M, G_v} {B, D}
                  (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
                  (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
                  (by rw [Finset.disjoint_left]; intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
                      rcases hu with rfl | rfl
                      · push Not; exact ⟨hBM.symm, hDM.symm⟩
                      · push Not; exact ⟨hGvB, Ne.symm hDGv⟩)
                  {v} ∅ ∅ ∅ (by simp)
                  (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hv_dead)
                  (fun _ h => by cases h) (fun z hr' hr0 => absurd (hQ'_rhs hr') hr0)
                  (fun _ h => by cases h) hDead_pres
                  (fun u hu _ => hFree_lin u hu) (fun u hu _ => hFree_inMap u hu)
                  (fun u hu z hz _ _ _ _ hread => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with rfl | rfl
                    · have ⟨h1, h2⟩ := hM_no_free z hz; rcases hread with hl | hr <;> [exact h1 hl; exact h2 hr]
                    · have ⟨h1, h2⟩ := hGv_nf z hz; rcases hread with hl | hr <;> [exact h1 hl; exact h2 hr])
                simp only [Finset.card_pair hGvM.symm, Finset.card_pair hDB.symm, Finset.sum_singleton,
                  Finset.card_empty, Finset.empty_inter, mul_zero, add_zero] at hdrop
                exact ⟨C', Q', f, hf, by dsimp only [C']; omega, hdead', hcomp'⟩
        -- Choose `(v, w)` cleanly across all 4 membership combinations of `(x ∈ R, y ∈ R)`!
        by_cases hxy_rq : x ∈ Q.rhsSet ∧ y ∉ Q.rhsSet
        · exact try_C7 x y G_x G_y hxy hx2 hy2 hy_lin0 hy_out0 hGxM hGyM hGxB hGyB hGeq
            (Or.inl hMl) hGx_r hreads_y hGx_no_free hGy_no_free (Or.inl hxy_rq)
        · by_cases hyx_rq : y ∈ Q.rhsSet ∧ x ∉ Q.rhsSet
          · exact try_C7 y x G_y G_x hxy.symm hy2 hx2 hx_lin0 hx_out0 hGyM hGxM hGyB hGxB (Ne.symm hGeq)
              (Or.inr hMr) hGy_r hreads_x hGy_no_free hGx_no_free (Or.inl hyx_rq)
          · -- Either BOTH `∈ Q.rhsSet` or BOTH `∉ Q.rhsSet`!
            have hboth : (x ∈ Q.rhsSet ∨ y ∉ Q.rhsSet) ∧ (y ∈ Q.rhsSet ∨ x ∉ Q.rhsSet) := by
              by_cases hxR : x ∈ Q.rhsSet
              · by_cases hyR : y ∈ Q.rhsSet
                · exact ⟨Or.inl hxR, Or.inl hyR⟩
                · exact absurd ⟨hxR, hyR⟩ hxy_rq
              · by_cases hyR : y ∈ Q.rhsSet
                · exact absurd ⟨hyR, hxR⟩ hyx_rq
                · exact ⟨Or.inr hyR, Or.inr hxR⟩
            by_cases hGx_B : (C.nl.lines G_x).left = .gate B ∨ (C.nl.lines G_x).right = .gate B
            · by_cases hGy_B : (C.nl.lines G_y).left = .gate B ∨ (C.nl.lines G_y).right = .gate B
              · -- BOTH `G_x` and `G_y` read `.gate B` (`G_x ≠ G_y`) ⇒ `2 ≤ nlPortDeg B`!
                have hB_nl2 : 2 ≤ nlPortDeg C.nl (.gate B) := by
                  rw [nlPortDeg_eq_card_readers C.nl (fun u => (hnorm.hN1c u).1) (.gate B)]
                  have hsub : ({G_x, G_y} : Finset (Fin C.nlSize)) ⊆
                      Finset.univ.filter (fun u => (C.nl.lines u).left = .gate B ∨ (C.nl.lines u).right = .gate B) := by
                    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
                  have hle := Finset.card_le_card hsub; rwa [Finset.card_pair hGeq] at hle
                exact try_C7 x y G_x G_y hxy hx2 hy2 hy_lin0 hy_out0 hGxM hGyM hGxB hGyB hGeq
                  (Or.inl hMl) hGx_r hreads_y hGx_no_free hGy_no_free (Or.inr ⟨hboth.1, Or.inr hB_nl2⟩)
              · push Not at hGy_B
                exact try_C7 y x G_y G_x hxy.symm hy2 hx2 hx_lin0 hx_out0 hGyM hGxM hGyB hGxB (Ne.symm hGeq)
                  (Or.inr hMr) hGy_r hreads_x hGy_no_free hGx_no_free (Or.inr ⟨hboth.2, Or.inl ⟨hGy_B.1, hGy_B.2⟩⟩)
            · push Not at hGx_B
              exact try_C7 x y G_x G_y hxy hx2 hy2 hy_lin0 hy_out0 hGxM hGyM hGxB hGyB hGeq
                (Or.inl hMl) hGx_r hreads_y hGx_no_free hGy_no_free (Or.inr ⟨hboth.1, Or.inl ⟨hGx_B.1, hGx_B.2⟩⟩)

/-- **Master `ΔΨ ≥ 25` Single-Variable Elimination Step (`quadPot_step_drop_ge_25`):**
On ANY `N0–N6`-normalized circuit `C` computing `xor b (f x)` on `Q.variety` (`Q : TriangularQuadSystem n S`,
`S + d < n`, `IsQuadraticDisperser f n d`), a single valid `ΔS = 1` substitution (`const`, `aff`, or
`quad` on `z ∉ R(Q)`) strictly drops the 4-term integer potential `quadPot` by **`≥ 25`**! -/
theorem quadPot_step_drop_ge_25 {n S d : ℕ} (C : LinPrefixB2Circuit n)
    (Q : TriangularQuadSystem n S) (hnorm : IsNormalizedN1N6 C Q) (hS : S + d < n)
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f n d) (b : Bool)
    (hdead : ∀ i ∈ Q.elimSet, inDeg C i = 0)
    (hcomp : ∀ x ∈ Q.variety, C.eval x = xor b (f x)) :
    HasQuadStep25 (d := d) C Q b := by
  classical
  have hpos : 0 < C.nlSize := nlSize_pos_of_normalized C Q hnorm hS hf b hdead hcomp
  let M : Fin C.nlSize := ⟨0, hpos⟩
  obtain ⟨a₁, a₂, hMl, hMr, ha12, hMand⟩ := minimal_gate_zero_props C Q hnorm hpos
  by_cases ha1 : a₁.val < n
  · let x : Fin n := ⟨a₁.val, ha1⟩
    have ha1_eq : a₁ = Fin.castAdd C.linSize x := Fin.ext rfl
    rw [ha1_eq] at hMl ha12
    by_cases ha2 : a₂.val < n
    · let y : Fin n := ⟨a₂.val, ha2⟩
      have ha2_eq : a₂ = Fin.castAdd C.linSize y := Fin.ext rfl
      rw [ha2_eq] at hMr ha12
      have hxy : x ≠ y := fun h => ha12 (by rw [h])
      by_cases hC123 : inDeg C x = 1 ∨ inDeg C y = 1 ∨ 3 ≤ inDeg C x ∨ 3 ≤ inDeg C y ∨
          2 ≤ wireUseCount C (.gate M)
      · exact step_case_C1_C2_C3 C Q hnorm hS hf b hdead hcomp M x y hxy hMand hMl hMr hC123
      · push Not at hC123
        obtain ⟨hx_ne1, hy_ne1, hx_lt3, hy_lt3, hM_lt2⟩ := hC123
        have hx_nl1 : 1 ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize x)) := by
          have hle := Finset.single_le_sum (f := fun u : Fin C.nlSize =>
            (if (C.nl.lines u).left = .input (Fin.castAdd C.linSize x) then 1 else 0) +
            (if (C.nl.lines u).right = .input (Fin.castAdd C.linSize x) then 1 else 0))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ M)
          change _ ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize x)) at hle
          rw [hMl] at hle; simp at hle; omega
        have hy_nl1 : 1 ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize y)) := by
          have hle := Finset.single_le_sum (f := fun u : Fin C.nlSize =>
            (if (C.nl.lines u).left = .input (Fin.castAdd C.linSize y) then 1 else 0) +
            (if (C.nl.lines u).right = .input (Fin.castAdd C.linSize y) then 1 else 0))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ M)
          change _ ≤ nlPortDeg C.nl (.input (Fin.castAdd C.linSize y)) at hle
          rw [hMr] at hle; simp at hle; omega
        have hx2 : inDeg C x = 2 := by unfold inDeg at hx_ne1 hx_lt3 ⊢; omega
        have hy2 : inDeg C y = 2 := by unfold inDeg at hy_ne1 hy_lt3 ⊢; omega
        have hM1 : wireUseCount C (.gate M) = 1 := by have := hnorm.hN1a M; omega
        by_cases hlin : 1 ≤ linDeg C x ∨ 1 ≤ linDeg C y
        · exact step_case_C4_lin C Q hnorm hS hf b hdead hcomp hpos x y hxy hx2 hy2 hMand hMl hMr hM1 hlin
        · push Not at hlin
          have hx_lin0 : linDeg C x = 0 := by omega
          have hy_lin0 : linDeg C y = 0 := by omega
          -- Extract `M`'s unique consumer `B` (`outUses C.out (.gate M) = 0` via a dummy `const(x)` step!)
          have hB_ex : ∃ B : Fin C.nlSize,
              (C.nl.lines B).left = .gate M ∨ (C.nl.lines B).right = .gate M := by
            have hx_free : x ∉ Q.elimSet := fun hm => by have := hdead x hm; omega
            obtain ⟨a, c_m, hc, _⟩ := andType_exists_controlling_left hMand
            obtain ⟨L', lin', inMap, _, _, _, hin_x, _, _, hin_ev, _⟩ :=
              build_const_step C Q hnorm.hN1d x hx_free a (stepForb C Q) (stepForb_linDeg_zero C Q hnorm.hN4)
                none (fun _ _ h => by cases h)
            let Q' := Q.addConst x hx_free a
            let gateOv : Fin C.nlSize → Option Bool := fun _ => none
            have hcomp' : ∀ z ∈ Q'.variety, (C.simplifyWith lin' inMap gateOv).eval z = xor b (f z) := fun z hz => by
              rw [C.eval_simplifyWith lin' inMap gateOv z (hin_ev z hz) (fun _ _ h => by cases h)]
              exact hcomp z (Q.variety_addConst_subset x hx_free a hz).1
            have hx_c := b2SimplifyProgramOv_env_input_const inMap gateOv C.nl (Fin.castAdd C.linSize x) a hin_x
            have ⟨_, c_M, hM_c⟩ :=
              b2SimplifyProgramOv_env_const_of_left_ctrl inMap gateOv C.nl M a c_m (by rw [hMl, hx_c]) hc
            obtain ⟨B, _, hBr, _⟩ :=
              exists_consumer_of_const_env C Q hnorm Q' hS hf b lin' inMap gateOv hcomp' M c_M hM_c
            exact ⟨B, hBr⟩
          obtain ⟨B, hB_rM⟩ := hB_ex
          by_cases hC5 : (∃ z ∈ freeDeg1Inputs C Q,
              ((C.nl.lines B).left = .input (Fin.castAdd C.linSize z) ∨
               (C.nl.lines B).right = .input (Fin.castAdd C.linSize z))) ∧ 2 ≤ wireUseCount C (.gate B)
          · obtain ⟨⟨z, hz_f, hB_rz⟩, hB2⟩ := hC5
            have hB_pair : ((C.nl.lines B).left = .gate M ∧ (C.nl.lines B).right = .input (Fin.castAdd C.linSize z)) ∨
                ((C.nl.lines B).left = .input (Fin.castAdd C.linSize z) ∧ (C.nl.lines B).right = .gate M) := by
              rcases hB_rM with h1 | h2 <;> rcases hB_rz with h3 | h4
              · exact absurd (h1.symm.trans h3) (by simp)
              · exact Or.inl ⟨h1, h4⟩
              · exact Or.inr ⟨h3, h2⟩
              · exact absurd (h2.symm.trans h4) (by simp)
            exact step_case_C5_P4 C Q hnorm hS hf b hdead hcomp hpos x y z hxy (by omega) (by omega)
              hMand hMl hMr hM1 B hz_f hB_pair hB2
          · have hnotC5 : (∀ z ∈ freeDeg1Inputs C Q,
                (C.nl.lines B).left ≠ .input (Fin.castAdd C.linSize z) ∧
                (C.nl.lines B).right ≠ .input (Fin.castAdd C.linSize z)) ∨ wireUseCount C (.gate B) = 1 := by
              by_cases h2 : 2 ≤ wireUseCount C (.gate B)
              · left; intro z hz
                by_contra hbad; push Not at hbad
                exact hC5 ⟨⟨z, hz, by by_cases hl : (C.nl.lines B).left = .input (Fin.castAdd C.linSize z); exact Or.inl hl; exact Or.inr (hbad hl)⟩, h2⟩
              · right; have := hnorm.hN1a B; omega
            exact step_case_C6_C7 C Q hnorm hS hf b hdead hcomp hpos x y hxy hx2 hy2 hx_lin0 hy_lin0
              hMand hMl hMr hM1 B hB_rM hnotC5
    · let g : Fin C.linSize := ⟨a₂.val - n, by have := a₂.isLt; omega⟩
      have ha2_eq : a₂ = Fin.natAdd n g := Fin.ext (by simp [g]; omega)
      rw [ha2_eq] at hMr
      exact step_case_B_P1c_P2b C Q hnorm hS hf b hdead hcomp M x g hMand (Or.inl ⟨hMl, hMr⟩)
  · let g₁ : Fin C.linSize := ⟨a₁.val - n, by have := a₁.isLt; omega⟩
    have ha1_eq : a₁ = Fin.natAdd n g₁ := Fin.ext (by simp [g₁]; omega)
    rw [ha1_eq] at hMl ha12
    by_cases ha2 : a₂.val < n
    · let x : Fin n := ⟨a₂.val, ha2⟩
      have ha2_eq : a₂ = Fin.castAdd C.linSize x := Fin.ext rfl
      rw [ha2_eq] at hMr
      exact step_case_B_P1c_P2b C Q hnorm hS hf b hdead hcomp M x g₁ hMand (Or.inr ⟨hMl, hMr⟩)
    · let g₂ : Fin C.linSize := ⟨a₂.val - n, by have := a₂.isLt; omega⟩
      have ha2_eq : a₂ = Fin.natAdd n g₂ := Fin.ext (by simp [g₂]; omega)
      rw [ha2_eq] at hMr ha12
      have hg12 : g₁ ≠ g₂ := fun h => ha12 (by rw [h])
      exact step_case_A_P2a C Q hnorm hS hf b hdead hcomp M g₁ g₂ hg12 hMand hMl hMr

/-! ### 4.4 Global Potential Induction, `16/5 · n - 5d = 3.20n - 5d` Headline Theorem, & Master Capstone -/

/-- **Global Potential Induction (`quadPot_induction_ge_25`):**
Every `LinPrefixB2Circuit n` computing `xor b (f x)` on `Q.variety` (`Q : TriangularQuadSystem n S`,
`S + d + k ≤ n`, `IsQuadraticDisperser f n d`) satisfies **`25 * k ≤ quadPot C Q`**! -/
theorem quadPot_induction_ge_25 {n d : ℕ} :
    ∀ (k : ℕ) {S : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n S),
      S + d + k ≤ n →
      ∀ {f : (Fin n → Bool) → Bool}, IsQuadraticDisperser f n d → ∀ (b : Bool),
      (∀ i ∈ Q.elimSet, inDeg C i = 0) →
      (∀ x ∈ Q.variety, C.eval x = xor b (f x)) →
      25 * k ≤ quadPot C Q
  | 0, _, _, _, _, _, _, _, _, _ => by simp
  | k + 1, S, C, Q, hbound, f, hf, b, hdead, hcomp => by
      obtain ⟨C₁, Q₁, f₁, hnorm₁, hf₁, hpot₁, hdead₁, hcomp₁⟩ :=
        exists_normalized_N1N6 b (quadPot C Q) C.nlSize C Q f (le_refl _) (fun _ => le_refl _) hf hdead hcomp
      obtain ⟨C₂, Q₂, f₂, hf₂, hpot₂, hdead₂, hcomp₂⟩ :=
        quadPot_step_drop_ge_25 C₁ Q₁ hnorm₁ (by omega) hf₁ b hdead₁ hcomp₁
      have hih := quadPot_induction_ge_25 k C₂ Q₂ (by omega) hf₂ b hdead₂ hcomp₂
      omega

/-- **Headline Wave 28A Theorem (`quadDisperser_b2_size_ge_3_2n`):**
Every full-16-gate `B2Circuit n 1` (built directly on `RhoFloor.FullBasisGateElimFloor.B2Circuit`)
computing `xor b (f x)` for an `(n, n, 2^d)`-quadratic disperser `f` (`d ≤ n`) has gate complexity
**`C.size ≥ (16/5) · n - 5 · d = 3.20 · n - 5 · d`**, stated cleanly in exact natural-number form:
**`16 * n ≤ 5 * C.size + 25 * d`**! -/
theorem quadDisperser_b2_size_ge_3_2n {n d : ℕ} (hdn : d ≤ n)
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f n d)
    (b : Bool) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = xor b (f x)) :
    16 * n ≤ 5 * C.size + 25 * d := by
  let C₀ : LinPrefixB2Circuit n := B2Circuit.toLinPrefix C
  have hinit : quadPot C₀ (TriangularQuadSystem.empty n) ≤ 5 * C.size + 9 * n := by
    have h := quadPot_le_initial C₀
    rwa [B2Circuit.toLinPrefix_size] at h
  have hind := quadPot_induction_ge_25 (n - d) C₀ (TriangularQuadSystem.empty n)
    (by omega) hf b (fun _ h => by cases h)
    (fun x _ => by rw [B2Circuit.toLinPrefix_eval]; exact hcomp x)
  omega

/-- **Unconditional Non-Vacuous `3.20n - O(log n)` Existence Corollary (`exists_func_b2_size_ge_3_2n_sub_log`):**
Whenever `d ≤ n` and `n * (n * n + n + 1) + 1 < 2 ^ d` (which holds for `d = ⌈3 log₂ n⌉ + 2 = O(log n)`),
there EXISTS a Boolean function `f : (Fin n → Bool) → Bool` which is BOTH an `(n, n, 2^d)`-quadratic
disperser AND a `d`-dimensional affine disperser, AND whose every full-`B_2` circuit satisfies
**`16 * n ≤ 5 * C.size + 25 * d`** (i.e. `C.size ≥ 3.20n - 5d`)! -/
theorem exists_func_b2_size_ge_3_2n_sub_log {n d : ℕ} (hdn : d ≤ n)
    (hbudget : n * (n * n + n + 1) + 1 < 2 ^ d) :
    ∃ f : (Fin n → Bool) → Bool,
      IsQuadraticDisperser f n d ∧
      IsAffineDisperser f d ∧
      ∀ (b : Bool) (C : B2Circuit n 1),
        (∀ x : Fin n → Bool, C.eval x 0 = xor b (f x)) →
        16 * n ≤ 5 * C.size + 25 * d := by
  obtain ⟨f, hf⟩ := exists_quadDisperser_of_budget hdn hbudget
  exact ⟨f, hf, isAffineDisperser_of_isQuadraticDisperser hf,
    fun b C hcomp => quadDisperser_b2_size_ge_3_2n hdn hf b C hcomp⟩

/-- **Wave 28A Master Capstone (`wave28a_quadDisperser_3_20n_master`):**
Bundles all flagship machine-checked results of Sketch 19 in `RhoFloor.QuadDisperserGateElimFloor`:
1. Exact variety cardinality `triangularQuadSystem_card_variety : (Q.variety).card = 2 ^ (n - S)`;
2. Affine-disperser implication `isAffineDisperser_of_isQuadraticDisperser`;
3. Counting existence `exists_quadDisperser_of_budget`;
4. Full-`B_2` `16/5 · n - 5d = 3.20n - 5d` lower bound `quadDisperser_b2_size_ge_3_2n`;
5. Unconditional `3.20n - O(log n)` existence `exists_func_b2_size_ge_3_2n_sub_log`;
6. Exact strict rate separation `16/5 = 3.20 > 19/6 ≈ 3.167 > 3.11 > 3.10 > 5/2 = 2.50`
   (encoded in cross-multiplied exact natural arithmetic:
   `16 * 6 > 19 * 5 ∧ 16 * 100 > 311 * 5 ∧ 16 * 100 > 310 * 5 ∧ 16 * 2 > 5 * 5`).

**Honest Scope Note:** While probabilistic counting yields `(n, n, 2^{O(log n)})`-quadratic dispersers
(giving unconditional `3.20n - O(log n)` existence), constructing explicit `P`-computable
`(n, n, 2^{o(n)})`-quadratic dispersers remains open. This theorem does NOT claim an explicit
`P`-computable record past Li–Yang's `3.10n` affine-disperser lower bound. -/
theorem wave28a_quadDisperser_3_20n_master :
    (∀ {n S : ℕ} (Q : TriangularQuadSystem n S), (Q.variety).card = 2 ^ (n - S)) ∧
    (∀ {n d : ℕ} {f : (Fin n → Bool) → Bool}, IsQuadraticDisperser f n d → IsAffineDisperser f d) ∧
    (∀ {n s d : ℕ}, d ≤ n → s * (n * n + n + 1) + 1 < 2 ^ d →
      ∃ f : (Fin n → Bool) → Bool, IsQuadraticDisperser f s d) ∧
    (∀ {n d : ℕ}, d ≤ n → ∀ {f : (Fin n → Bool) → Bool}, IsQuadraticDisperser f n d →
      ∀ (b : Bool) (C : B2Circuit n 1),
        (∀ x : Fin n → Bool, C.eval x 0 = xor b (f x)) →
        16 * n ≤ 5 * C.size + 25 * d) ∧
    (∀ {n d : ℕ}, d ≤ n → n * (n * n + n + 1) + 1 < 2 ^ d →
      ∃ f : (Fin n → Bool) → Bool,
        IsQuadraticDisperser f n d ∧ IsAffineDisperser f d ∧
        ∀ (b : Bool) (C : B2Circuit n 1),
          (∀ x : Fin n → Bool, C.eval x 0 = xor b (f x)) →
          16 * n ≤ 5 * C.size + 25 * d) ∧
    (16 * 6 > 19 * 5 ∧ 16 * 100 > 311 * 5 ∧ 16 * 100 > 310 * 5 ∧ 16 * 2 > 5 * 5) :=
  ⟨triangularQuadSystem_card_variety,
   isAffineDisperser_of_isQuadraticDisperser,
   exists_quadDisperser_of_budget,
   quadDisperser_b2_size_ge_3_2n,
   exists_func_b2_size_ge_3_2n_sub_log,
   by decide⟩

end RhoFloor.QuadDisperserGateElimFloor
