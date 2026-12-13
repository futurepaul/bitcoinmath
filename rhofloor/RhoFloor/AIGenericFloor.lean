module

public import RhoFloor.Secp256k1
public import RhoFloor.Compression
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Perm

/-!
# Auxiliary-Input Generic Group Model (AI-GGM) Floor for Bitcoin's `secp256k1`

This module formalizes the **Auxiliary-Input Generic Group Model** (Corrigan-Gibbs & Kogan,
EUROCRYPT 2018; Bernstein & Lange, ASIACRYPT 2013) and proves the tight preprocessing time–space
tradeoff directly on Bitcoin's exact curve `Secp256k1.Subgroup`:

$$S \cdot T^2 = \Omega(\epsilon \cdot n)$$

## Model (Labeled Handle-Closed AI-GGM)
For a prime-order cyclic group `ZMod N` and label space `L` (`|L| = N`):
1. **Unbounded Offline Preprocessing (`preprocess : (ZMod N ≃ L) → Fin (2 ^ S)`):**
   Inspects the *entire* random group encoding bijection `σ : ZMod N ≃ L` and outputs an `S`-bit
   cheat sheet / precomputed dictionary `a : Fin (2 ^ S)`.
2. **Adaptive Online Phase (`online : Fin (2 ^ S) → L → L → GenericTree N L (ZMod N) 2 T`):**
   Given the cheat sheet `a`, generator label `σ(1)`, and target label `σ(x)`, the online algorithm
   inspects the actual label strings (allowing arbitrary dictionary lookups, distinguished-point
   checks, and adaptive branching — strictly encompassing Pollard's Rho and Bernstein–Lange's
   `O(n^(1/3))` attack!), performs at most `T` adaptive affine group operations
   `c₀ • G + ∑ j, coeffs j • handle_j` (subsuming `add`, `neg`, `smul`, and `label(c₀)`), and
   outputs its discrete-log guess `x̂ : ZMod N`.

## Proof Architecture (Zero `sorry`, Pure Exact `ℕ` Counting)
1. **Advice Amplification (`RhoFloor.Compression.advice_amplification_bound`):**
   Converts any `S`-bit preprocessing adversary winning on fraction `ε` of `(σ, x)` pairs into a
   **fixed-advice (no-advice)** `u`-instance adversary winning on fraction `≥ ε^u / 2^S` of
   `(σ, x₁, ..., xᵤ)` tuples.
2. **Exact Backward-Induction Compression Bound (`multiTree_win_card_le`):**
   Tracks the `ZMod N`-subspace `W ≤ (Fin u → ZMod N)` spanned by linear collision differences
   (`Submodule.finrank_sup_span_singleton`). Using Pascal's identity and `(N - s) * (N - s - 1)! = (N - s)!`,
   proves by structural induction on remaining steps that any `M`-step `u`-instance no-advice
   generic tree wins on at most `N! * ∑ d ≤ u, M.choose d * M^d` pairs `(σ, x⃗)`.
3. **Instantiation on Bitcoin's `secp256k1` (`secp256k1_ai_ggm_tradeoff`,
   `secp256k1_ai_ggm_half_tradeoff`, `secp256k1_ai_ggm_balanced_gt_2pow83`):**
   * Exact tradeoff: `winCount ≤ 12 * (S + 1) * (T + 1)^2 * n!` (i.e. `ε ≤ 12 (S+1)(T+1)^2 / n`).
   * For `Pr ≥ 1/2`: `n ≤ 24 * (S + 1) * (T + 1)^2`.
   * Balanced dictionary/circuit (`S ≤ T`): `T ≥ 16894184494798096190281216 > 2 ^ 83` (tight up
     to small constants against Bernstein–Lange's `O(n^(1/3)) ≈ 2^85.3` ceiling!).
-/

@[expose] public section

namespace RhoFloor.AIGenericFloor

open RhoFloor.Secp256k1
open RhoFloor.Compression

/-! ## 1. Affine linear forms over `ZMod N` in `u` unknowns -/

/-- An affine linear form `const + ∑ i, lin i * X_i` in `u` unknowns over `ZMod N`. -/
structure AffineForm (N u : ℕ) where
  const : ZMod N
  lin : Fin u → ZMod N

namespace AffineForm

/-- Evaluate an affine form at a vector `x : Fin u → ZMod N`. -/
def eval {N u : ℕ} (f : AffineForm N u) (x : Fin u → ZMod N) : ZMod N :=
  f.const + ∑ i : Fin u, f.lin i * x i

/-- Constant affine form `c`. -/
def constForm {N u : ℕ} (c : ZMod N) : AffineForm N u :=
  ⟨c, 0⟩

/-- Coordinate variable affine form `X_i`. -/
def varForm {N u : ℕ} (i : Fin u) : AffineForm N u :=
  ⟨0, Pi.single i 1⟩

/-- Affine linear combination `c₀ + ∑ j, coeffs j * forms j`. -/
def comb {N u k : ℕ} (c₀ : ZMod N) (coeffs : Fin k → ZMod N)
    (forms : Fin k → AffineForm N u) : AffineForm N u where
  const := c₀ + ∑ j : Fin k, coeffs j * (forms j).const
  lin := fun i => ∑ j : Fin k, coeffs j * (forms j).lin i

@[simp]
theorem eval_constForm {N u : ℕ} (c : ZMod N) (x : Fin u → ZMod N) :
    (constForm c).eval x = c := by
  simp [eval, constForm]

@[simp]
theorem eval_varForm {N u : ℕ} (i : Fin u) (x : Fin u → ZMod N) :
    (varForm i).eval x = x i := by
  simp [eval, varForm, Pi.single_apply]

theorem eval_comb {N u k : ℕ} (c₀ : ZMod N) (coeffs : Fin k → ZMod N)
    (forms : Fin k → AffineForm N u) (x : Fin u → ZMod N) :
    (comb c₀ coeffs forms).eval x = c₀ + ∑ j : Fin k, coeffs j * (forms j).eval x := by
  unfold eval comb
  simp only [Finset.sum_mul, Finset.mul_sum, mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hterm : ∀ j : Fin k, ∑ i : Fin u, coeffs j * (forms j).lin i * x i =
      ∑ i : Fin u, coeffs j * ((forms j).lin i * x i) := fun j =>
    Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  simp_rw [hterm]
  ring

end AffineForm

/-! ## 2. Labeled generic decision trees & AI-GGM adversary model -/

/-- A deterministic labeled generic algorithm with `k` handles currently in scope and `rem`
remaining adaptive group-operation queries. At each step, the algorithm chooses an affine
combination `c₀ + ∑ j, coeffs j * handle_j` (covering `add`, `neg`, `smul`, and `label(c₀)`),
receives the raw label `ℓ : L` of the resulting group element, and branches arbitrarily on `ℓ`. -/
inductive GenericTree (N : ℕ) (L Out : Type) : ℕ → ℕ → Type where
  | done {k : ℕ} (out : Out) : GenericTree N L Out k 0
  | step {k rem : ℕ}
      (c₀ : ZMod N) (coeffs : Fin k → ZMod N)
      (next : L → GenericTree N L Out (k + 1) rem) :
      GenericTree N L Out k (rem + 1)

/-- Execute a `GenericTree` against encoding bijection `σ : ZMod N ≃ L` with current handle
values `vals : Fin k → ZMod N`. -/
def GenericTree.run {N : ℕ} {L Out : Type} {k rem : ℕ}
    (σ : ZMod N ≃ L) (vals : Fin k → ZMod N) : GenericTree N L Out k rem → Out
  | .done out => out
  | .step c₀ coeffs next =>
      let v : ZMod N := c₀ + ∑ j : Fin k, coeffs j * vals j
      (next (σ v)).run σ (Fin.snoc vals v)

/-- **Auxiliary-Input Generic Group Model (AI-GGM) Adversary** with `S`-bit preprocessing advice
and `T` online group operations over `ZMod N` with label space `L`. -/
structure AIGenericAdversary (N : ℕ) (L : Type) (S T : ℕ) where
  /-- Unbounded offline preprocessing inspecting the entire group encoding `σ`. -/
  preprocess : (ZMod N ≃ L) → Fin (2 ^ S)
  /-- Adaptive `T`-query online solver given advice `a`, generator label `σ(1)`, and target `σ(x)`. -/
  online : Fin (2 ^ S) → L → L → GenericTree N L (ZMod N) 2 T

/-- Run the online phase of an `AIGenericAdversary` with a specified advice string `a` on
encoding `σ` and target scalar `x`. -/
def runOnline {N : ℕ} {L : Type} {S T : ℕ} (A : AIGenericAdversary N L S T)
    (a : Fin (2 ^ S)) (σ : ZMod N ≃ L) (x : ZMod N) : ZMod N :=
  (A.online a (σ 1) (σ x)).run σ ![1, x]

/-- Number of challenges `x : ZMod N` solved by `online a` under encoding `σ`. -/
noncomputable def onlineWinCount {N : ℕ} [NeZero N] {L : Type} {S T : ℕ}
    (A : AIGenericAdversary N L S T) (a : Fin (2 ^ S)) (σ : ZMod N ≃ L) : ℕ :=
  open Classical in
  (Finset.univ.filter fun x : ZMod N => runOnline A a σ x = x).card

/-- Total winning `(σ, x)` pairs across all group encodings `σ : ZMod N ≃ L` and challenges
`x : ZMod N` for an AI-GGM adversary `A`. -/
noncomputable def aiTotalWinCount {N : ℕ} [NeZero N] {L : Type} [Fintype L] [DecidableEq L]
    {S T : ℕ} (A : AIGenericAdversary N L S T) : ℕ :=
  ∑ σ : (ZMod N ≃ L), onlineWinCount A (A.preprocess σ) σ

/-! ## 3. Multi-instance generic trees and parallel compilation -/

/-- A `u`-instance no-advice labeled generic decision tree: each step queries an arbitrary
`AffineForm N u`, receives its label `σ (form.eval x) : L`, and branches arbitrarily on it. -/
inductive MultiTree (N u : ℕ) (L Out : Type) : ℕ → Type where
  | done (out : Out) : MultiTree N u L Out 0
  | step {rem : ℕ} (form : AffineForm N u) (next : L → MultiTree N u L Out rem) :
      MultiTree N u L Out (rem + 1)

/-- Execute a `MultiTree` on encoding `σ : ZMod N ≃ L` and challenge vector `x : Fin u → ZMod N`. -/
def MultiTree.run {N u : ℕ} {L Out : Type} {rem : ℕ}
    (σ : ZMod N ≃ L) (x : Fin u → ZMod N) : MultiTree N u L Out rem → Out
  | .done out => out
  | .step form next => (next (σ (form.eval x))).run σ x

/-- Bind / sequential composition of `MultiTree`s (exact depth addition). -/
def MultiTree.bind {N u : ℕ} {L α β : Type} :
    ∀ {r₁ r₂ : ℕ}, MultiTree N u L α r₁ → (α → MultiTree N u L β r₂) →
      MultiTree N u L β (r₁ + r₂)
  | 0, r₂, .done a, f => cast (congrArg (MultiTree N u L β) (Nat.zero_add r₂).symm) (f a)
  | r₁ + 1, r₂, .step form next, f =>
      cast (congrArg (MultiTree N u L β) (Nat.succ_add r₁ r₂).symm)
        (MultiTree.step form fun ℓ => (next ℓ).bind f)

private theorem MultiTree.run_cast {N u : ℕ} {L Out : Type} {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (σ : ZMod N ≃ L) (x : Fin u → ZMod N) (t : MultiTree N u L Out r₁) :
    (cast (congrArg (MultiTree N u L Out) h) t).run σ x = t.run σ x := by
  subst h; rfl

theorem MultiTree.run_bind {N u : ℕ} {L α β : Type} :
    ∀ {r₁ r₂ : ℕ} (t : MultiTree N u L α r₁) (f : α → MultiTree N u L β r₂)
      (σ : ZMod N ≃ L) (x : Fin u → ZMod N),
      (t.bind f).run σ x = (f (t.run σ x)).run σ x
  | 0, r₂, .done a, f, σ, x => by
      unfold bind
      exact MultiTree.run_cast (Nat.zero_add r₂).symm σ x (f a)
  | r₁ + 1, r₂, .step form next, f, σ, x => by
      simp only [bind, MultiTree.run_cast (Nat.succ_add r₁ r₂).symm, run]
      exact MultiTree.run_bind (next (σ (form.eval x))) f σ x

/-- Compile a single `GenericTree` (running on handles represented by `forms : Fin k → AffineForm N u`)
into a `MultiTree` of identical depth. -/
def compileGenericTree {N u : ℕ} {L Out : Type} :
    ∀ {k rem : ℕ}, (Fin k → AffineForm N u) → GenericTree N L Out k rem → MultiTree N u L Out rem
  | _, 0, _, .done out => .done out
  | _, _ + 1, forms, .step c₀ coeffs next =>
      let fnew := AffineForm.comb c₀ coeffs forms
      .step fnew fun ℓ => compileGenericTree (Fin.snoc forms fnew) (next ℓ)

theorem run_compileGenericTree {N u : ℕ} {L Out : Type} :
    ∀ {k rem : ℕ} (forms : Fin k → AffineForm N u) (t : GenericTree N L Out k rem)
      (σ : ZMod N ≃ L) (x : Fin u → ZMod N),
      (compileGenericTree forms t).run σ x = t.run σ (fun j => (forms j).eval x)
  | _, 0, _, .done _, _, _ => rfl
  | _, _ + 1, forms, .step c₀ coeffs next, σ, x => by
      simp only [compileGenericTree, MultiTree.run, GenericTree.run, AffineForm.eval_comb]
      rw [run_compileGenericTree]
      congr 1
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp [Fin.snoc_last, AffineForm.eval_comb]
      · intro i
        simp [Fin.snoc_castSucc]

/-- Compile a single online run on coordinate `i : Fin u` (given `ℓ₀ = σ(1)`) into a `MultiTree`
of depth `T + 1` (1 step to query `X_i`, followed by `T` query steps). -/
def compileSingleInstance {N u T : ℕ} {L : Type}
    (online : L → L → GenericTree N L (ZMod N) 2 T) (ℓ₀ : L) (i : Fin u) :
    MultiTree N u L (ZMod N) (T + 1) :=
  .step (AffineForm.varForm i) fun ℓᵢ =>
    compileGenericTree ![AffineForm.constForm 1, AffineForm.varForm i] (online ℓ₀ ℓᵢ)

theorem run_compileSingleInstance {N u T : ℕ} {L : Type}
    (online : L → L → GenericTree N L (ZMod N) 2 T)
    (σ : ZMod N ≃ L) (x : Fin u → ZMod N) (i : Fin u) :
    (compileSingleInstance online (σ 1) i).run σ x =
      (online (σ 1) (σ (x i))).run σ ![1, x i] := by
  dsimp only [compileSingleInstance, MultiTree.run]
  rw [AffineForm.eval_varForm, run_compileGenericTree]
  congr 1
  funext j
  fin_cases j <;> simp

/-- Compile `m` sequential instances (indices `0, ..., m - 1` embedded via `f : Fin m → Fin u`)
into a single `MultiTree` of depth `m * (T + 1)`. -/
def compileParallel {N u T : ℕ} {L : Type}
    (online : L → L → GenericTree N L (ZMod N) 2 T) (ℓ₀ : L) :
    ∀ (m : ℕ), (Fin m → Fin u) → MultiTree N u L (Fin m → ZMod N) (m * (T + 1))
  | 0, _ =>
      cast (congrArg (MultiTree N u L (Fin 0 → ZMod N)) (Nat.zero_mul (T + 1)).symm)
        (.done Fin.elim0)
  | m + 1, idx =>
      cast (congrArg (MultiTree N u L (Fin (m + 1) → ZMod N)) (by ring))
        ((compileParallel online ℓ₀ m (fun j => idx j.castSucc)).bind fun prev =>
          (compileSingleInstance online ℓ₀ (idx (Fin.last m))).bind fun lastVal =>
            .done (Fin.snoc prev lastVal))

theorem run_compileParallel {N u T : ℕ} {L : Type}
    (online : L → L → GenericTree N L (ZMod N) 2 T)
    (σ : ZMod N ≃ L) (x : Fin u → ZMod N) :
    ∀ (m : ℕ) (idx : Fin m → Fin u) (j : Fin m),
      (compileParallel online (σ 1) m idx).run σ x j =
        (online (σ 1) (σ (x (idx j)))).run σ ![1, x (idx j)]
  | 0, _, j => Fin.elim0 j
  | m + 1, idx, j => by
      unfold compileParallel
      rw [MultiTree.run_cast (by ring), MultiTree.run_bind, MultiTree.run_bind]
      dsimp only [MultiTree.run]
      refine Fin.lastCases ?_ ?_ j
      · simp [Fin.snoc_last, run_compileSingleInstance]
      · intro i
        simp only [Fin.snoc_castSucc]
        exact run_compileParallel online σ x m (fun k => idx k.castSucc) i

/-! ## 4. Exact Linear-Algebra & Factorial Counting Machinery -/

/-- Exact number of bijections `σ : α ≃ β` extending a prescribed injection on `S : Finset α`:
equals `(|α| - |S|)!`. -/
theorem card_equiv_extending {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (hcard : Fintype.card α = Fintype.card β)
    (S : Finset α) (f : α → β) (hf : Set.InjOn f S) :
    (Finset.univ.filter fun σ : α ≃ β => ∀ a ∈ S, σ a = f a).card =
      (Fintype.card α - S.card).factorial := by
  classical
  let T : Finset β := S.image f
  have hTcard : T.card = S.card := Finset.card_image_of_injOn hf
  let α' := {a : α // a ∉ S}
  let β' := {b : β // b ∉ T}
  have hcard_α' : Fintype.card α' = Fintype.card α - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hcard_β' : Fintype.card β' = Fintype.card α - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hTcard, hcard]
  have heq : Nonempty (α' ≃ β') := Fintype.card_eq.mp (hcard_α'.trans hcard_β'.symm)
  obtain ⟨e₀⟩ := heq
  -- Explicit bijection between extending equivalences and `α' ≃ β'`.
  let toRest : {σ : α ≃ β // ∀ a ∈ S, σ a = f a} → (α' ≃ β') := fun ⟨σ, hσ⟩ =>
    { toFun := fun ⟨a, ha⟩ => ⟨σ a, by
        intro hmem
        rw [Finset.mem_image] at hmem
        rcases hmem with ⟨a₀, ha₀, hfa₀⟩
        have h1 : σ a₀ = f a₀ := hσ a₀ ha₀
        have : a = a₀ := σ.injective (hfa₀.symm.trans h1.symm)
        exact ha (this ▸ ha₀)⟩
      invFun := fun ⟨b, hb⟩ => ⟨σ.symm b, by
        intro hmem
        have : b = f (σ.symm b) := by
          have := hσ (σ.symm b) hmem
          simpa using this
        exact hb (Finset.mem_image.mpr ⟨σ.symm b, hmem, this.symm⟩)⟩
      left_inv := fun ⟨a, _⟩ => by ext; simp
      right_inv := fun ⟨b, _⟩ => by ext; simp }
  have hinj : Function.Injective toRest := by
    rintro ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ hEq
    ext a
    by_cases ha : a ∈ S
    · rw [h₁ a ha, h₂ a ha]
    · have := congrArg (fun e : α' ≃ β' => (e ⟨a, ha⟩).val) hEq
      exact this
  have hsurj : Function.Surjective toRest := by
    intro τ
    -- Build `σ : α ≃ β` equal to `f` on `S` and `τ` outside `S`.
    let g : α → β := fun a => if ha : a ∈ S then f a else (τ ⟨a, ha⟩).val
    have hg_inj : Function.Injective g := by
      intro a₁ a₂ h12
      dsimp only [g] at h12
      split_ifs at h12 with h1 h2 h2
      · exact hf h1 h2 h12
      · exfalso
        have hmem : (τ ⟨a₂, h2⟩).val ∈ T := h12 ▸ Finset.mem_image_of_mem f h1
        exact (τ ⟨a₂, h2⟩).property hmem
      · exfalso
        have hmem : (τ ⟨a₁, h1⟩).val ∈ T := h12.symm ▸ Finset.mem_image_of_mem f h2
        exact (τ ⟨a₁, h1⟩).property hmem
      · have hτ : (⟨a₁, h1⟩ : α') = ⟨a₂, h2⟩ := τ.injective (Subtype.ext h12)
        exact congrArg Subtype.val hτ
    have hg_bij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard⟩
    let σ : α ≃ β := Equiv.ofBijective g hg_bij
    have hσ : ∀ a ∈ S, σ a = f a := fun a ha => by
      change g a = f a
      simp [g, ha]
    refine ⟨⟨σ, hσ⟩, ?_⟩
    ext ⟨a, ha⟩
    change g a = (τ ⟨a, ha⟩).val
    simp [g, ha]
  have hcard_sub : Fintype.card {σ : α ≃ β // ∀ a ∈ S, σ a = f a} = Fintype.card (α' ≃ β') :=
    Fintype.card_of_bijective ⟨hinj, hsurj⟩
  have hcard_filt :
      (Finset.univ.filter fun σ : α ≃ β => ∀ a ∈ S, σ a = f a).card =
        Fintype.card {σ : α ≃ β // ∀ a ∈ S, σ a = f a} :=
    (Fintype.card_subtype _).symm
  rw [hcard_filt, hcard_sub]
  have heq_perm : (α' ≃ β') ≃ Equiv.Perm α' :=
    Equiv.equivCongr (Equiv.refl α') e₀.symm
  rw [Fintype.card_congr heq_perm, Fintype.card_perm, hcard_α']

/-- Distinct labels appearing in a transcript history `hist`. -/
def seenLabels {N u : ℕ} {L : Type} [DecidableEq L]
    (hist : List (AffineForm N u × L)) : Finset L :=
  (hist.map Prod.snd).toFinset

/-- A pair `(σ, x)` is consistent with transcript `hist` if `σ (f.eval x) = ℓ` for every
`(f, ℓ) ∈ hist`. -/
def Consistent {N u : ℕ} {L : Type} (hist : List (AffineForm N u × L))
    (σ : ZMod N ≃ L) (x : Fin u → ZMod N) : Prop :=
  ∀ p ∈ hist, σ (p.1.eval x) = p.2

/-- Linear subspace of `Fin u → ZMod N` spanned by all collision differences `f.lin - g.lin`
among pairs `(f, ℓ)` and `(g, ℓ)` sharing the same label in `hist`. -/
noncomputable def constraintSubspace {N u : ℕ} [Fact N.Prime] {L : Type}
    (hist : List (AffineForm N u × L)) : Submodule (ZMod N) (Fin u → ZMod N) :=
  Submodule.span (ZMod N)
    {v : Fin u → ZMod N | ∃ p ∈ hist, ∃ q ∈ hist, p.2 = q.2 ∧ v = p.1.lin - q.1.lin}

/-- Key linear-algebra invariance lemma: if `v ∈ constraintSubspace hist`, then the dot product
`∑ i, v i * x i` takes the *exact same value* on any two points `x₁, x₂` consistent with `hist`. -/
private theorem dot_eq_of_mem_constraintSubspace {N u : ℕ} [Fact N.Prime] {L : Type}
    {hist : List (AffineForm N u × L)}
    {σ₁ σ₂ : ZMod N ≃ L} {x₁ x₂ : Fin u → ZMod N}
    (h₁ : Consistent hist σ₁ x₁) (h₂ : Consistent hist σ₂ x₂)
    {v : Fin u → ZMod N} (hv : v ∈ constraintSubspace hist) :
    ∑ i : Fin u, v i * x₁ i = ∑ i : Fin u, v i * x₂ i := by
  let S : Submodule (ZMod N) (Fin u → ZMod N) :=
    { carrier := {w | ∑ i : Fin u, w i * x₁ i = ∑ i : Fin u, w i * x₂ i}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change ∑ i : Fin u, (a i + b i) * x₁ i = ∑ i : Fin u, (a i + b i) * x₂ i
        simp only [add_mul, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) ha hb
      smul_mem' := fun c {a} ha => by
        change ∑ i : Fin u, (c * a i) * x₁ i = ∑ i : Fin u, (c * a i) * x₂ i
        simp only [mul_assoc, ← Finset.mul_sum]
        exact congrArg (c * ·) ha }
  have hle : constraintSubspace hist ≤ S := by
    rw [constraintSubspace, Submodule.span_le]
    rintro w ⟨p, hp, q, hq, hpq, rfl⟩
    change ∑ i : Fin u, (p.1.lin i - q.1.lin i) * x₁ i =
      ∑ i : Fin u, (p.1.lin i - q.1.lin i) * x₂ i
    have heq₁ : p.1.eval x₁ = q.1.eval x₁ := σ₁.injective ((h₁ p hp).trans (hpq.trans (h₁ q hq).symm))
    have heq₂ : p.1.eval x₂ = q.1.eval x₂ := σ₂.injective ((h₂ p hp).trans (hpq.trans (h₂ q hq).symm))
    unfold AffineForm.eval at heq₁ heq₂
    simp only [sub_mul, Finset.sum_sub_distrib]
    have h1' : ∑ i : Fin u, p.1.lin i * x₁ i - ∑ i : Fin u, q.1.lin i * x₁ i =
        q.1.const - p.1.const := by
      have : p.1.const + ∑ i : Fin u, p.1.lin i * x₁ i =
          q.1.const + ∑ i : Fin u, q.1.lin i * x₁ i := heq₁
      calc ∑ i : Fin u, p.1.lin i * x₁ i - ∑ i : Fin u, q.1.lin i * x₁ i
          = (p.1.const + ∑ i : Fin u, p.1.lin i * x₁ i) - p.1.const -
              ∑ i : Fin u, q.1.lin i * x₁ i := by ring
        _ = (q.1.const + ∑ i : Fin u, q.1.lin i * x₁ i) - p.1.const -
              ∑ i : Fin u, q.1.lin i * x₁ i := by rw [this]
        _ = q.1.const - p.1.const := by ring
    have h2' : ∑ i : Fin u, p.1.lin i * x₂ i - ∑ i : Fin u, q.1.lin i * x₂ i =
        q.1.const - p.1.const := by
      have : p.1.const + ∑ i : Fin u, p.1.lin i * x₂ i =
          q.1.const + ∑ i : Fin u, q.1.lin i * x₂ i := heq₂
      calc ∑ i : Fin u, p.1.lin i * x₂ i - ∑ i : Fin u, q.1.lin i * x₂ i
          = (p.1.const + ∑ i : Fin u, p.1.lin i * x₂ i) - p.1.const -
              ∑ i : Fin u, q.1.lin i * x₂ i := by ring
        _ = (q.1.const + ∑ i : Fin u, q.1.lin i * x₂ i) - p.1.const -
              ∑ i : Fin u, q.1.lin i * x₂ i := by rw [this]
        _ = q.1.const - p.1.const := by ring
    exact h1'.trans h2'.symm
  exact hle hv

/-- Corollary: if `f.lin - g.lin ∈ constraintSubspace hist`, then `f.eval x - g.eval x` is
invariant across all points consistent with `hist`. -/
private theorem eval_sub_eq_of_mem_constraintSubspace {N u : ℕ} [Fact N.Prime] {L : Type}
    {hist : List (AffineForm N u × L)}
    {σ₁ σ₂ : ZMod N ≃ L} {x₁ x₂ : Fin u → ZMod N}
    (h₁ : Consistent hist σ₁ x₁) (h₂ : Consistent hist σ₂ x₂)
    {f g : AffineForm N u} (hv : f.lin - g.lin ∈ constraintSubspace hist) :
    f.eval x₁ - g.eval x₁ = f.eval x₂ - g.eval x₂ := by
  have hdot := dot_eq_of_mem_constraintSubspace h₁ h₂ hv
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at hdot
  unfold AffineForm.eval
  calc f.const + ∑ i : Fin u, f.lin i * x₁ i - (g.const + ∑ i : Fin u, g.lin i * x₁ i)
      = (f.const - g.const) + (∑ i : Fin u, f.lin i * x₁ i - ∑ i : Fin u, g.lin i * x₁ i) := by
        ring
    _ = (f.const - g.const) + (∑ i : Fin u, f.lin i * x₂ i - ∑ i : Fin u, g.lin i * x₂ i) := by
        rw [hdot]
    _ = f.const + ∑ i : Fin u, f.lin i * x₂ i - (g.const + ∑ i : Fin u, g.lin i * x₂ i) := by
        ring

/-- Monotonicity of `constraintSubspace` when extending `hist`. -/
private theorem constraintSubspace_cons_ge {N u : ℕ} [Fact N.Prime] {L : Type}
    (p : AffineForm N u × L) (hist : List (AffineForm N u × L)) :
    constraintSubspace hist ≤ constraintSubspace (p :: hist) := by
  apply Submodule.span_mono
  rintro v ⟨a, ha, b, hb, hab, rfl⟩
  exact ⟨a, List.mem_cons_of_mem p ha, b, List.mem_cons_of_mem p hb, hab, rfl⟩

/-- The `finrank` of `constraintSubspace hist` never exceeds `u`. -/
private theorem finrank_constraintSubspace_le {N u : ℕ} [Fact N.Prime] {L : Type}
    (hist : List (AffineForm N u × L)) :
    Module.finrank (ZMod N) (constraintSubspace hist) ≤ u :=
  (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun (ZMod N))

/-- Combinatorial weight function `∑ d ≤ k, rem.choose d * M ^ d` used in the Pascal backward
induction. -/
def treeBound (M rem k : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (k + 1), rem.choose d * M ^ d

theorem treeBound_mono_k {M rem k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    treeBound M rem k₁ ≤ treeBound M rem k₂ := by
  unfold treeBound
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)

theorem treeBound_mono_rem {M rem₁ rem₂ k : ℕ} (hr : rem₁ ≤ rem₂) :
    treeBound M rem₁ k ≤ treeBound M rem₂ k := by
  unfold treeBound
  exact Finset.sum_le_sum fun d _ => Nat.mul_le_mul_right _ (Nat.choose_le_choose d hr)

/-- **Pascal's Identity for `treeBound`:**
`treeBound M rem (k + 1) + M * treeBound M rem k = treeBound M (rem + 1) (k + 1)`. -/
theorem treeBound_pascal (M rem k : ℕ) :
    treeBound M rem (k + 1) + M * treeBound M rem k = treeBound M (rem + 1) (k + 1) := by
  unfold treeBound
  conv_lhs =>
    arg 1
    rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, pow_zero, mul_one]
  rw [Finset.mul_sum]
  have hshift : ∑ d ∈ Finset.range (k + 1), M * (rem.choose d * M ^ d) =
      ∑ d ∈ Finset.range (k + 1), rem.choose d * M ^ (d + 1) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [pow_succ']; ring
  rw [hshift]
  have hcombine :
      (∑ d ∈ Finset.range (k + 1), rem.choose (d + 1) * M ^ (d + 1)) +
        (∑ d ∈ Finset.range (k + 1), rem.choose d * M ^ (d + 1)) =
      ∑ d ∈ Finset.range (k + 1), (rem + 1).choose (d + 1) * M ^ (d + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Nat.choose_succ_succ, add_mul, add_comm (rem.choose d * M ^ (d + 1))]
  linarith

/-- Set of winning `(σ, x)` pairs extending `hist` for a `MultiTree`. -/
noncomputable def goodPairs {N u : ℕ} [NeZero N] {L : Type} [Fintype L] [DecidableEq L]
    {rem : ℕ} (tree : MultiTree N u L (Fin u → ZMod N) rem)
    (hist : List (AffineForm N u × L)) : Finset ((ZMod N ≃ L) × (Fin u → ZMod N)) :=
  open Classical in
  Finset.univ.filter fun p => Consistent hist p.1 p.2 ∧ tree.run p.1 p.2 = p.2

theorem mem_goodPairs {N u : ℕ} [NeZero N] {L : Type} [Fintype L] [DecidableEq L]
    {rem : ℕ} {tree : MultiTree N u L (Fin u → ZMod N) rem}
    {hist : List (AffineForm N u × L)} {p : (ZMod N ≃ L) × (Fin u → ZMod N)} :
    p ∈ goodPairs tree hist ↔ Consistent hist p.1 p.2 ∧ tree.run p.1 p.2 = p.2 := by
  classical
  simp [goodPairs]

/-- **Core Backward-Induction Counting Theorem (Exact Compression via Subspace Rank + Pascal):**
For any `rem`-step `MultiTree`, any history `hist` with `s = (seenLabels hist).card`,
`r = finrank (constraintSubspace hist)`, and budget `M` satisfying `hist.length + rem ≤ M + 1`
(so `s ≤ M` at every query step):
`|(goodPairs tree hist)| ≤ (N - s)! * treeBound M rem (u - r)`. -/
theorem multiTree_goodPairs_card_le {N u : ℕ} [Fact N.Prime]
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = N) (M : ℕ) :
    ∀ {rem : ℕ} (tree : MultiTree N u L (Fin u → ZMod N) rem)
      (hist : List (AffineForm N u × L)),
      hist.length + rem ≤ M + 1 →
      (goodPairs tree hist).card ≤
        (N - (seenLabels hist).card).factorial *
          treeBound M rem (u - Module.finrank (ZMod N) (constraintSubspace hist))
  | 0, .done out, hist, _ => by
      classical
      have htb : 1 ≤ treeBound M 0 (u - Module.finrank (ZMod N) (constraintSubspace hist)) := by
        unfold treeBound
        rw [Finset.sum_range_succ']
        simp
      -- Every `(σ, x) ∈ goodPairs (.done out) hist` has `x = out`.
      let S : Finset (ZMod N) := (hist.map fun p => p.1.eval out).toFinset
      by_cases hne : (goodPairs (.done out) hist).Nonempty
      · obtain ⟨⟨σ₀, x₀⟩, h₀⟩ := hne
        rw [mem_goodPairs] at h₀
        rcases h₀ with ⟨hcons₀, hx₀⟩
        dsimp only [MultiTree.run] at hx₀
        subst hx₀
        -- Map `(σ, x)` injectively to `σ` in the extending equivalence filter for `S` and `σ₀`.
        have hScard : S.card = (seenLabels hist).card := by
          unfold seenLabels
          have hmap : (hist.map Prod.snd).toFinset = S.image σ₀ := by
            ext ℓ
            simp only [S, List.mem_toFinset, List.mem_map, Finset.mem_image]
            constructor
            · rintro ⟨p, hp, rfl⟩
              exact ⟨p.1.eval out, ⟨p, hp, rfl⟩, hcons₀ p hp⟩
            · rintro ⟨v, ⟨p, hp, rfl⟩, rfl⟩
              exact ⟨p, hp, (hcons₀ p hp).symm⟩
          rw [hmap, Finset.card_image_of_injective _ σ₀.injective]
        have hsub : (goodPairs (.done out) hist).card ≤
            (Finset.univ.filter fun σ : ZMod N ≃ L => ∀ a ∈ S, σ a = σ₀ a).card := by
          refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
          · intro ⟨σ, x⟩ hx
            simp only [Finset.mem_coe, mem_goodPairs, Finset.mem_filter, Finset.mem_univ,
              true_and, MultiTree.run] at hx ⊢
            rcases hx with ⟨hcons, rfl⟩
            intro a ha
            simp only [S, List.mem_toFinset, List.mem_map] at ha
            rcases ha with ⟨p, hp, rfl⟩
            exact (hcons p hp).trans (hcons₀ p hp).symm
          · intro ⟨σ₁, x₁⟩ h₁ ⟨σ₂, x₂⟩ h₂ hfst
            simp only [Finset.mem_coe, mem_goodPairs, MultiTree.run] at h₁ h₂
            exact Prod.ext hfst (h₁.2.symm.trans h₂.2)
        have hcardZ : Fintype.card (ZMod N) = Fintype.card L := by rw [ZMod.card, hcardL]
        have hext := card_equiv_extending hcardZ S σ₀ (σ₀.injective.injOn)
        rw [ZMod.card, hScard] at hext
        calc (goodPairs (.done out) hist).card
            ≤ (N - (seenLabels hist).card).factorial := hext ▸ hsub
          _ = (N - (seenLabels hist).card).factorial * 1 := (mul_one _).symm
          _ ≤ (N - (seenLabels hist).card).factorial *
                treeBound M 0 (u - Module.finrank (ZMod N) (constraintSubspace hist)) :=
              Nat.mul_le_mul_left _ htb
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
  | rem + 1, .step form next, hist, hlen => by
      classical
      set s := (seenLabels hist).card with hs_def
      set W := constraintSubspace hist with hW_def
      set r := Module.finrank (ZMod N) W with hr_def
      have hr_le : r ≤ u := finrank_constraintSubspace_le hist
      have hlen_next : ∀ ℓ : L, ((form, ℓ) :: hist).length + rem ≤ M + 1 := fun _ => by
        simp only [List.length_cons]; omega
      -- Helper: any `(σ, x) ∈ goodPairs (step form next) hist` lands in `goodPairs (next (σ (form.eval x))) ((form, _) :: hist)`.
      have hstep_mem : ∀ p ∈ goodPairs (.step form next) hist,
          p ∈ goodPairs (next (p.1 (form.eval p.2))) ((form, p.1 (form.eval p.2)) :: hist) := by
        intro ⟨σ, x⟩ hp
        rw [mem_goodPairs] at hp ⊢
        refine ⟨?_, hp.2⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · rfl
        · exact hp.1 q hq'
      -- Case split: is there a forced collision (`form.lin - g.lin ∈ W` realized by some good pair)?
      by_cases hforced : ∃ q ∈ hist, form.lin - q.1.lin ∈ W ∧
          ∃ p₀ ∈ goodPairs (.step form next) hist, form.eval p₀.2 = q.1.eval p₀.2
      · -- Subcase A: Forced collision — EVERY good pair hits label `q.2`.
        rcases hforced with ⟨q, hq_mem, hlin_mem, ⟨σ₀, x₀⟩, hp₀, heval₀⟩
        rw [mem_goodPairs] at hp₀
        have hsub : goodPairs (.step form next) hist ⊆
            goodPairs (next q.2) ((form, q.2) :: hist) := by
          intro ⟨σ, x⟩ hp
          have hmem := hstep_mem ⟨σ, x⟩ hp
          rw [mem_goodPairs] at hp
          have hdiff := eval_sub_eq_of_mem_constraintSubspace hp.1 hp₀.1 hlin_mem
          have heq_eval : form.eval x = q.1.eval x := sub_eq_zero.mp (hdiff.trans (sub_eq_zero.mpr heval₀))
          have hℓ : σ (form.eval x) = q.2 := by rw [heq_eval]; exact hp.1 q hq_mem
          simpa only [hℓ] using hmem
        have hseen_eq : seenLabels ((form, q.2) :: hist) = seenLabels hist := by
          ext ℓ
          simp only [seenLabels, List.map_cons, List.toFinset_cons, Finset.mem_insert,
            List.mem_toFinset, List.mem_map]
          constructor
          · rintro (rfl | h)
            · exact ⟨q, hq_mem, rfl⟩
            · exact h
          · exact Or.inr
        have hr_ge : r ≤ Module.finrank (ZMod N) (constraintSubspace ((form, q.2) :: hist)) :=
          Submodule.finrank_mono (constraintSubspace_cons_ge (form, q.2) hist)
        have hih := multiTree_goodPairs_card_le hcardL M (next q.2) ((form, q.2) :: hist) (hlen_next q.2)
        rw [hseen_eq] at hih
        calc (goodPairs (.step form next) hist).card
            ≤ (goodPairs (next q.2) ((form, q.2) :: hist)).card := Finset.card_le_card hsub
          _ ≤ (N - s).factorial *
                treeBound M rem (u - Module.finrank (ZMod N) (constraintSubspace ((form, q.2) :: hist))) := hih
          _ ≤ (N - s).factorial * treeBound M rem (u - r) :=
              Nat.mul_le_mul_left _ (treeBound_mono_k (by omega))
          _ ≤ (N - s).factorial * treeBound M (rem + 1) (u - r) :=
              Nat.mul_le_mul_left _ (treeBound_mono_rem (Nat.le_succ rem))
      · -- Subcase B: Unforced step — partition by fresh vs. seen next label `ℓ : L`.
        push Not at hforced
        have hcover : goodPairs (.step form next) hist ⊆
            (Finset.univ : Finset L).biUnion fun ℓ =>
              goodPairs (next ℓ) ((form, ℓ) :: hist) := by
          intro p hp
          rw [Finset.mem_biUnion]
          exact ⟨p.1 (form.eval p.2), Finset.mem_univ _, hstep_mem p hp⟩
        have hpart : (goodPairs (.step form next) hist).card ≤
            ∑ ℓ : L, (goodPairs (next ℓ) ((form, ℓ) :: hist)).card :=
          le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
        -- Split `∑ ℓ : L` into `ℓ ∉ seenLabels hist` (fresh) and `ℓ ∈ seenLabels hist` (seen).
        let freshL : Finset L := Finset.univ \ seenLabels hist
        have hsplit : ∑ ℓ : L, (goodPairs (next ℓ) ((form, ℓ) :: hist)).card =
            (∑ ℓ ∈ freshL, (goodPairs (next ℓ) ((form, ℓ) :: hist)).card) +
              (∑ ℓ ∈ seenLabels hist, (goodPairs (next ℓ) ((form, ℓ) :: hist)).card) := by
          have hunion : freshL ∪ seenLabels hist = Finset.univ := by
            ext ℓ; simp only [freshL, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
            exact iff_true_intro (or_comm.mp (Classical.em _))
          have hdisj : Disjoint freshL (seenLabels hist) := Finset.sdiff_disjoint
          rw [← Finset.sum_union hdisj, hunion]
        -- Part 1: Fresh labels (`ℓ ∉ seenLabels hist`) contribute `≤ (N - s)! * treeBound M rem (u - r)`.
        have hfresh_card : freshL.card = N - s := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardL]
        have hfresh_bound :
            ∑ ℓ ∈ freshL, (goodPairs (next ℓ) ((form, ℓ) :: hist)).card ≤
              (N - s).factorial * treeBound M rem (u - r) := by
          by_cases hsN : N ≤ s
          · have h0 : freshL.card = 0 := by omega
            have hemp : freshL = ∅ := Finset.card_eq_zero.mp h0
            rw [hemp, Finset.sum_empty]
            exact Nat.zero_le _
          · have hs_lt : s < N := by omega
            have hterm : ∀ ℓ ∈ freshL,
                (goodPairs (next ℓ) ((form, ℓ) :: hist)).card ≤
                  (N - (s + 1)).factorial * treeBound M rem (u - r) := by
              intro ℓ hℓ
              have hnotmem : ℓ ∉ seenLabels hist := (Finset.mem_sdiff.mp hℓ).2
              have hseen_succ : (seenLabels ((form, ℓ) :: hist)).card = s + 1 := by
                have heq : seenLabels ((form, ℓ) :: hist) = insert ℓ (seenLabels hist) := by
                  ext x; simp [seenLabels]
                rw [heq, Finset.card_insert_of_notMem hnotmem]
              have hr_ge : r ≤ Module.finrank (ZMod N) (constraintSubspace ((form, ℓ) :: hist)) :=
                Submodule.finrank_mono (constraintSubspace_cons_ge (form, ℓ) hist)
              have hih := multiTree_goodPairs_card_le hcardL M (next ℓ) ((form, ℓ) :: hist) (hlen_next ℓ)
              rw [hseen_succ] at hih
              exact le_trans hih (Nat.mul_le_mul_left _ (treeBound_mono_k (by omega)))
            calc ∑ ℓ ∈ freshL, (goodPairs (next ℓ) ((form, ℓ) :: hist)).card
                ≤ ∑ _ℓ ∈ freshL, ((N - (s + 1)).factorial * treeBound M rem (u - r)) :=
                  Finset.sum_le_sum hterm
              _ = freshL.card * ((N - (s + 1)).factorial * treeBound M rem (u - r)) := by
                  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
              _ = ((N - s) * (N - (s + 1)).factorial) * treeBound M rem (u - r) := by
                  rw [hfresh_card]; ring
              _ = (N - s).factorial * treeBound M rem (u - r) := by
                  have hsub_eq : N - s = (N - (s + 1)) + 1 := by omega
                  conv_rhs => rw [hsub_eq, Nat.factorial_succ]
                  rw [← hsub_eq]
        -- Part 2: Seen labels (`ℓ ∈ seenLabels hist`) strictly increase `finrank W` (or are empty!).
        have hs_le_M : s ≤ M := by
          have h1 : (seenLabels hist).card ≤ hist.length := by
            unfold seenLabels
            calc (hist.map Prod.snd).toFinset.card
                ≤ (hist.map Prod.snd).length := List.toFinset_card_le _
              _ = hist.length := List.length_map _
          omega
        by_cases hru : r = u
        · -- Rank already maxed out (`r = u`): EVERY seen-label branch is EMPTY!
          have hseen_zero : ∀ ℓ ∈ seenLabels hist,
              (goodPairs (next ℓ) ((form, ℓ) :: hist)).card = 0 := by
            intro ℓ hℓ
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro ⟨σ, x⟩ hmem
            -- Extract `q ∈ hist` with `q.2 = ℓ`.
            have hq_ex : ∃ q ∈ hist, q.2 = ℓ := by
              simpa [seenLabels] using hℓ
            rcases hq_ex with ⟨q, hq_mem, hq_eq⟩
            -- Since `r = u = finrank (Fin u → ZMod N)`, `W = ⊤`, so `form.lin - q.1.lin ∈ W`!
            have hWtop : W = ⊤ :=
              (Submodule.eq_top_iff_finrank_eq).mpr (hru.trans (Module.finrank_fin_fun (ZMod N)).symm)
            have hlin_mem : form.lin - q.1.lin ∈ W := hWtop.symm ▸ Submodule.mem_top
            rw [mem_goodPairs] at hmem
            have hcons_hist : Consistent hist σ x := fun a ha => hmem.1 a (List.mem_cons_of_mem _ ha)
            have hform_eq : σ (form.eval x) = ℓ := hmem.1 (form, ℓ) (List.mem_cons_self ..)
            have hq_val : σ (q.1.eval x) = ℓ := (hcons_hist q hq_mem).trans hq_eq
            have heval_eq : form.eval x = q.1.eval x := σ.injective (hform_eq.trans hq_val.symm)
            have hgood_cur : (σ, x) ∈ goodPairs (.step form next) hist := by
              rw [mem_goodPairs]
              exact ⟨hcons_hist, by dsimp only [MultiTree.run]; rw [hform_eq]; exact hmem.2⟩
            exact hforced q hq_mem hlin_mem (σ, x) hgood_cur heval_eq
          have hseen_sum : ∑ ℓ ∈ seenLabels hist, (goodPairs (next ℓ) ((form, ℓ) :: hist)).card = 0 :=
            Finset.sum_eq_zero hseen_zero
          rw [hsplit, hseen_sum, add_zero] at hpart
          exact le_trans hpart (le_trans hfresh_bound
            (Nat.mul_le_mul_left _ (treeBound_mono_rem (Nat.le_succ rem))))
        · -- Rank `r < u`: every nonempty seen-label branch has `finrank W' ≥ r + 1`.
          have hr_lt : r < u := lt_of_le_of_ne hr_le hru
          have hseen_term : ∀ ℓ ∈ seenLabels hist,
              (goodPairs (next ℓ) ((form, ℓ) :: hist)).card ≤
                (N - s).factorial * treeBound M rem (u - (r + 1)) := by
            intro ℓ hℓ
            by_cases hne : (goodPairs (next ℓ) ((form, ℓ) :: hist)).Nonempty
            · obtain ⟨⟨σ, x⟩, hmem⟩ := hne
              have hq_ex : ∃ q ∈ hist, q.2 = ℓ := by simpa [seenLabels] using hℓ
              rcases hq_ex with ⟨q, hq_mem, hq_eq⟩
              rw [mem_goodPairs] at hmem
              have hcons_hist : Consistent hist σ x := fun a ha => hmem.1 a (List.mem_cons_of_mem _ ha)
              have hform_eq : σ (form.eval x) = ℓ := hmem.1 (form, ℓ) (List.mem_cons_self ..)
              have hq_val : σ (q.1.eval x) = ℓ := (hcons_hist q hq_mem).trans hq_eq
              have heval_eq : form.eval x = q.1.eval x := σ.injective (hform_eq.trans hq_val.symm)
              have hgood_cur : (σ, x) ∈ goodPairs (.step form next) hist := by
                rw [mem_goodPairs]
                exact ⟨hcons_hist, by dsimp only [MultiTree.run]; rw [hform_eq]; exact hmem.2⟩
              -- By `hforced`, `form.lin - q.1.lin ∉ W`!
              have hnotmemW : form.lin - q.1.lin ∉ W := fun hmemW =>
                hforced q hq_mem hmemW (σ, x) hgood_cur heval_eq
              -- Hence `W ⊔ span {form.lin - q.1.lin} ≤ constraintSubspace ((form, ℓ) :: hist)`.
              have hsup_le : W ⊔ Submodule.span (ZMod N) {form.lin - q.1.lin} ≤
                  constraintSubspace ((form, ℓ) :: hist) := by
                refine sup_le (constraintSubspace_cons_ge (form, ℓ) hist) ?_
                rw [Submodule.span_singleton_le_iff_mem]
                apply Submodule.subset_span
                exact ⟨(form, ℓ), List.mem_cons_self .., q, List.mem_cons_of_mem _ hq_mem,
                  hq_eq.symm, rfl⟩
              have hr_succ : r + 1 ≤
                  Module.finrank (ZMod N) (constraintSubspace ((form, ℓ) :: hist)) := by
                rw [← Submodule.finrank_sup_span_singleton hnotmemW]
                exact Submodule.finrank_mono hsup_le
              have hseen_eq : seenLabels ((form, ℓ) :: hist) = seenLabels hist := by
                ext y
                simp only [seenLabels, List.map_cons, List.toFinset_cons, Finset.mem_insert]
                exact ⟨fun h => h.elim (fun hy => hy ▸ hℓ) id, Or.inr⟩
              have hih := multiTree_goodPairs_card_le hcardL M (next ℓ) ((form, ℓ) :: hist) (hlen_next ℓ)
              rw [hseen_eq] at hih
              exact le_trans hih (Nat.mul_le_mul_left _ (treeBound_mono_k (by omega)))
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
              exact Nat.zero_le _
          have hseen_bound :
              ∑ ℓ ∈ seenLabels hist, (goodPairs (next ℓ) ((form, ℓ) :: hist)).card ≤
                M * ((N - s).factorial * treeBound M rem (u - (r + 1))) := by
            calc ∑ ℓ ∈ seenLabels hist, (goodPairs (next ℓ) ((form, ℓ) :: hist)).card
                ≤ ∑ _ℓ ∈ seenLabels hist, ((N - s).factorial * treeBound M rem (u - (r + 1))) :=
                  Finset.sum_le_sum hseen_term
              _ = s * ((N - s).factorial * treeBound M rem (u - (r + 1))) := by
                  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
              _ ≤ M * ((N - s).factorial * treeBound M rem (u - (r + 1))) :=
                  Nat.mul_le_mul_right _ hs_le_M
          have hk_eq : u - r = (u - (r + 1)) + 1 := by omega
          calc (goodPairs (.step form next) hist).card
              ≤ (∑ ℓ ∈ freshL, (goodPairs (next ℓ) ((form, ℓ) :: hist)).card) +
                  (∑ ℓ ∈ seenLabels hist, (goodPairs (next ℓ) ((form, ℓ) :: hist)).card) :=
                hsplit ▸ hpart
            _ ≤ (N - s).factorial * treeBound M rem (u - r) +
                  M * ((N - s).factorial * treeBound M rem (u - (r + 1))) :=
                Nat.add_le_add hfresh_bound hseen_bound
            _ = (N - s).factorial * (treeBound M rem (u - r) + M * treeBound M rem (u - (r + 1))) := by
                ring
            _ = (N - s).factorial * treeBound M (rem + 1) (u - r) := by
                rw [hk_eq, treeBound_pascal]

/-- **Fixed-Advice `u`-Instance Generic Group Bound:**
For any family of depth-`M` `MultiTree`s (one per initial generator label `ℓ₀ : L`), the total
number of winning `(σ, x⃗)` pairs across all `N! * N^u` instances is at most
`N! * treeBound M M u`. -/
theorem multiTree_total_win_le {N u M : ℕ} [Fact N.Prime]
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = N)
    (trees : L → MultiTree N u L (Fin u → ZMod N) M) :
    (Finset.univ.filter fun p : (ZMod N ≃ L) × (Fin u → ZMod N) =>
      (trees (p.1 1)).run p.1 p.2 = p.2).card ≤
      N.factorial * treeBound M M u := by
  classical
  have hcover : (Finset.univ.filter fun p : (ZMod N ≃ L) × (Fin u → ZMod N) =>
      (trees (p.1 1)).run p.1 p.2 = p.2) ⊆
      (Finset.univ : Finset L).biUnion fun ℓ₀ =>
        goodPairs (trees ℓ₀) [(AffineForm.constForm 1, ℓ₀)] := by
    intro ⟨σ, x⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_biUnion]
    refine ⟨σ 1, Finset.mem_univ _, ?_⟩
    rw [mem_goodPairs]
    refine ⟨?_, hp⟩
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    simp [AffineForm.eval_constForm]
  have hbound_each : ∀ ℓ₀ : L,
      (goodPairs (trees ℓ₀) [(AffineForm.constForm 1, ℓ₀)]).card ≤
        (N - 1).factorial * treeBound M M u := by
    intro ℓ₀
    have h := multiTree_goodPairs_card_le hcardL M (trees ℓ₀) [(AffineForm.constForm 1, ℓ₀)]
      (by simp; omega)
    have hseen : (seenLabels [(AffineForm.constForm (N := N) (u := u) 1, ℓ₀)]).card = 1 := by
      simp [seenLabels]
    rw [hseen] at h
    exact le_trans h (Nat.mul_le_mul_left _ (treeBound_mono_k (Nat.sub_le _ _)))
  have hN_pos : 0 < N := (Fact.out : N.Prime).pos
  calc (Finset.univ.filter fun p : (ZMod N ≃ L) × (Fin u → ZMod N) =>
        (trees (p.1 1)).run p.1 p.2 = p.2).card
      ≤ ∑ ℓ₀ : L, (goodPairs (trees ℓ₀) [(AffineForm.constForm 1, ℓ₀)]).card :=
        le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
    _ ≤ ∑ _ℓ₀ : L, ((N - 1).factorial * treeBound M M u) :=
        Finset.sum_le_sum fun ℓ₀ _ => hbound_each ℓ₀
    _ = N * ((N - 1).factorial * treeBound M M u) := by
        rw [Finset.sum_const, Finset.card_univ, hcardL, nsmul_eq_mul, Nat.cast_id]
    _ = (N * (N - 1).factorial) * treeBound M M u := by ring
    _ = N.factorial * treeBound M M u := by
        have hN : N = (N - 1) + 1 := by omega
        conv_rhs => rw [hN, Nat.factorial_succ]
        rw [← hN]

/-! ## 5. Elementary `treeBound` Ceiling & The AI-GGM `S * T^2 = Ω(ε * N)` Tradeoff -/

/-- Elementary pure-`ℕ` bound on `treeBound M M u` whenever `u ≤ M` and `1 ≤ u`:
`u! * treeBound M M u ≤ (u + 1) * M ^ (2 * u)`. -/
private theorem factorial_mul_treeBound_le {M u : ℕ} (hu : 1 ≤ u) (hM : u ≤ M) :
    u.factorial * treeBound M M u ≤ (u + 1) * M ^ (2 * u) := by
  unfold treeBound
  rw [Finset.mul_sum]
  have hterm : ∀ d ∈ Finset.range (u + 1),
      u.factorial * (M.choose d * M ^ d) ≤ M ^ (2 * u) := by
    intro d hd
    rw [Finset.mem_range] at hd
    have hdu : d ≤ u := by omega
    have hdiv : d.factorial ∣ u.factorial := Nat.factorial_dvd_factorial hdu
    -- `u! = d! * (u! / d!)`, and `u! / d! ≤ u ^ (u - d) ≤ M ^ (2 * (u - d))`!
    have hquot : u.factorial / d.factorial ≤ u ^ (u - d) := by
      have hfact_le : ∀ k : ℕ, (d + k).factorial ≤ (d + k) ^ k * d.factorial := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.add_succ, Nat.factorial_succ, pow_succ']
          calc (d + k + 1) * (d + k).factorial
              ≤ (d + k + 1) * ((d + k) ^ k * d.factorial) := Nat.mul_le_mul_left _ ih
            _ ≤ (d + k + 1) * ((d + k + 1) ^ k * d.factorial) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) k))
            _ = (d + k + 1) * (d + k + 1) ^ k * d.factorial := by ring
      have hle := hfact_le (u - d)
      rw [Nat.add_sub_of_le hdu] at hle
      exact Nat.div_le_of_le_mul (by rwa [mul_comm])
    have hchoose : d.factorial * M.choose d ≤ M ^ d := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow M d
    have hM2 : u ^ (u - d) ≤ M ^ (2 * (u - d)) := by
      calc u ^ (u - d)
          ≤ M ^ (u - d) := Nat.pow_le_pow_left hM _
        _ ≤ M ^ (2 * (u - d)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hcancel : u.factorial / d.factorial * d.factorial = u.factorial :=
      Nat.div_mul_cancel hdiv
    calc u.factorial * (M.choose d * M ^ d)
        = (u.factorial / d.factorial * d.factorial) * (M.choose d * M ^ d) := by rw [hcancel]
      _ = (u.factorial / d.factorial) * (d.factorial * M.choose d) * M ^ d := by ring
      _ ≤ M ^ (2 * (u - d)) * M ^ d * M ^ d :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_trans hquot hM2) hchoose)
      _ = M ^ (2 * (u - d) + d + d) := by rw [← pow_add, ← pow_add]
      _ = M ^ (2 * u) := by congr 1; omega
  calc ∑ d ∈ Finset.range (u + 1), u.factorial * (M.choose d * M ^ d)
      ≤ ∑ _d ∈ Finset.range (u + 1), M ^ (2 * u) := Finset.sum_le_sum hterm
    _ = (u + 1) * M ^ (2 * u) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]

/-- Combining `factorial_mul_treeBound_le` with Stirling `u^u ≤ 3^u * u!`:
`u ^ u * treeBound M M u ≤ (u + 1) * (3 * M ^ 2) ^ u`. -/
private theorem pow_mul_treeBound_le {M u : ℕ} (hu : 1 ≤ u) (hM : u ≤ M) :
    u ^ u * treeBound M M u ≤ (u + 1) * (3 * M ^ 2) ^ u := by
  calc u ^ u * treeBound M M u
      ≤ (3 ^ u * u.factorial) * treeBound M M u :=
        Nat.mul_le_mul_right _ (pow_self_le_three_pow_mul_factorial u)
    _ = 3 ^ u * (u.factorial * treeBound M M u) := by ring
    _ ≤ 3 ^ u * ((u + 1) * M ^ (2 * u)) :=
        Nat.mul_le_mul_left _ (factorial_mul_treeBound_le hu hM)
    _ = (u + 1) * (3 ^ u * (M ^ 2) ^ u) := by rw [pow_mul]; ring
    _ = (u + 1) * (3 * M ^ 2) ^ u := by rw [← mul_pow]

/-- **Main AI-GGM Preprocessing Tradeoff (General Prime-Order Group `ZMod N`):**
For *every* prime `N`, label space `L` of size `N`, advice budget `S` bits, online query budget
`T`, and AI-GGM adversary `A : AIGenericAdversary N L S T`, its total winning `(σ, x)` count
satisfies:

$$\text{aiTotalWinCount}(A) \le 12 \cdot (S + 1) \cdot (T + 1)^2 \cdot N!$$

Dividing both sides by `N! * N` gives the tight Corrigan-Gibbs–Kogan (EUROCRYPT 2018) bound:
$$\Pr_{\sigma, x}[A \text{ solves } x] \le \frac{12 \cdot (S + 1) \cdot (T + 1)^2}{N}.$$ -/
theorem ai_ggm_tradeoff {N : ℕ} [Fact N.Prime]
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = N)
    {S T : ℕ} (A : AIGenericAdversary N L S T) :
    aiTotalWinCount A ≤ 12 * (S + 1) * (T + 1) ^ 2 * N.factorial := by
  classical
  set u := S + 1 with hu_def
  set M := u * (T + 1) with hM_def
  have hu_pos : 1 ≤ u := by omega
  have hM_ge_u : u ≤ M := Nat.le_mul_of_pos_right u (Nat.succ_pos T)
  have hcardEquiv : Fintype.card (ZMod N ≃ L) = N.factorial := by
    have hcardZ : Fintype.card (ZMod N) = Fintype.card L := by rw [ZMod.card, hcardL]
    obtain ⟨e₀⟩ := Fintype.card_eq.mp hcardZ
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (ZMod N)) e₀.symm),
      Fintype.card_perm, ZMod.card]
  -- Step 1: Shannon Advice Amplification (`Compression.advice_amplification_bound`).
  obtain ⟨aStar, haStar⟩ :=
    advice_amplification_bound A.preprocess (fun a σ => onlineWinCount A a σ) u hu_pos
  change (aiTotalWinCount A) ^ u ≤
    Fintype.card (ZMod N ≃ L) ^ (u - 1) * Fintype.card (Fin (2 ^ S)) *
      ∑ σ : (ZMod N ≃ L), (onlineWinCount A aStar σ) ^ u at haStar
  rw [hcardEquiv, Fintype.card_fin] at haStar
  -- Step 2: Interpret `∑ σ, (onlineWinCount A aStar σ) ^ u` as the winning count of the
  -- `u`-fold compiled `MultiTree` `compileParallel (A.online aStar) ℓ₀ u id`.
  let trees : L → MultiTree N u L (Fin u → ZMod N) M := fun ℓ₀ =>
    compileParallel (A.online aStar) ℓ₀ u id
  have hparallel_eq :
      ∑ σ : (ZMod N ≃ L), (onlineWinCount A aStar σ) ^ u =
        (Finset.univ.filter fun p : (ZMod N ≃ L) × (Fin u → ZMod N) =>
          (trees (p.1 1)).run p.1 p.2 = p.2).card := by
    have hfiber : ∀ σ : (ZMod N ≃ L),
        (onlineWinCount A aStar σ) ^ u =
          (Finset.univ.filter fun x : Fin u → ZMod N => (trees (σ 1)).run σ x = x).card := by
      intro σ
      let Wσ : Finset (ZMod N) := Finset.univ.filter fun x : ZMod N => runOnline A aStar σ x = x
      have hset : (Finset.univ.filter fun x : Fin u → ZMod N => (trees (σ 1)).run σ x = x) =
          Fintype.piFinset (fun _ : Fin u => Wσ) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
          trees, funext_iff]
        refine forall_congr' fun j => ?_
        rw [run_compileParallel]
        dsimp only [Wσ, id]
        rw [Finset.mem_filter]
        simp [runOnline]
      rw [hset, Fintype.card_piFinset]
      simp [onlineWinCount, Wσ]
    simp_rw [hfiber]
    have hprod :
        (Finset.univ.filter fun p : (ZMod N ≃ L) × (Fin u → ZMod N) =>
          (trees (p.1 1)).run p.1 p.2 = p.2) =
        (Finset.univ : Finset (ZMod N ≃ L)).biUnion fun σ =>
          (Finset.univ.filter fun x : Fin u → ZMod N => (trees (σ 1)).run σ x = x).image
            (fun x => (σ, x)) := by
      ext ⟨σ, x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · intro h; exact ⟨σ, x, h, rfl⟩
      · rintro ⟨σ', x', hx', hEq⟩
        cases hEq
        exact hx'
    rw [hprod, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.card_image_of_injective]
      intro x₁ x₂ h; exact (Prod.mk.inj h).2
    · intro σ₁ _ σ₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨σ, x⟩ h₁ h₂
      simp only [Finset.mem_image] at h₁ h₂
      rcases h₁ with ⟨_, _, h1⟩
      rcases h₂ with ⟨_, _, h2⟩
      exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
  -- Step 3: Apply the exact backward-induction counting theorem `multiTree_total_win_le`.
  have hmulti := multiTree_total_win_le hcardL trees
  rw [← hparallel_eq] at hmulti
  -- Step 4: Multiply by `u ^ u` and simplify in pure `ℕ` using `pow_mul_treeBound_le`.
  have hpow_ineq : (u * aiTotalWinCount A) ^ u ≤
      (u * (12 * u * (T + 1) ^ 2 * N.factorial)) ^ u := by
    have hNpow : N.factorial ^ (u - 1) * N.factorial = N.factorial ^ u := by
      rw [← pow_succ, Nat.sub_add_cancel hu_pos]
    have h4pow : 2 ^ S * (u + 1) ≤ 4 ^ u := by
      simpa only [hu_def] using two_pow_mul_add_two_le_four_pow_succ S
    have hM2 : 3 * M ^ 2 = 3 * u ^ 2 * (T + 1) ^ 2 := by
      rw [hM_def]; ring
    calc (u * aiTotalWinCount A) ^ u
        = u ^ u * (aiTotalWinCount A) ^ u := mul_pow _ _ _
      _ ≤ u ^ u * (N.factorial ^ (u - 1) * 2 ^ S * (N.factorial * treeBound M M u)) :=
          Nat.mul_le_mul_left _ (le_trans haStar (Nat.mul_le_mul_left _ hmulti))
      _ = (N.factorial ^ (u - 1) * N.factorial) * 2 ^ S * (u ^ u * treeBound M M u) := by ring
      _ ≤ N.factorial ^ u * 2 ^ S * ((u + 1) * (3 * M ^ 2) ^ u) := by
          rw [hNpow]
          exact Nat.mul_le_mul_left _ (pow_mul_treeBound_le hu_pos hM_ge_u)
      _ = (2 ^ S * (u + 1)) * (3 * M ^ 2) ^ u * N.factorial ^ u := by ring
      _ ≤ 4 ^ u * (3 * M ^ 2) ^ u * N.factorial ^ u :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4pow)
      _ = (4 * (3 * M ^ 2) * N.factorial) ^ u := by rw [← mul_pow, ← mul_pow]
      _ = (u * (12 * u * (T + 1) ^ 2 * N.factorial)) ^ u := by
          rw [hM2]; congr 1; ring
  -- Step 5: Take the `u`-th root and cancel `u > 0`.
  have hroot : u * aiTotalWinCount A ≤ u * (12 * u * (T + 1) ^ 2 * N.factorial) := by
    by_contra hlt
    push Not at hlt
    have hstrict := Nat.pow_lt_pow_left hlt (by omega : u ≠ 0)
    omega
  exact Nat.le_of_mul_le_mul_left hroot (by omega)

/-- General fractional tradeoff: if an AI-GGM adversary wins on at least a `pNum / pDen`
fraction of all `N! * N` instances `(σ, x)`, then `pNum * N ≤ pDen * 12 * (S + 1) * (T + 1) ^ 2`. -/
theorem ai_ggm_frac_tradeoff {N : ℕ} [Fact N.Prime]
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = N)
    {S T pNum pDen : ℕ} (A : AIGenericAdversary N L S T)
    (hprob : pNum * (N.factorial * N) ≤ pDen * aiTotalWinCount A) :
    pNum * N ≤ pDen * (12 * (S + 1) * (T + 1) ^ 2) := by
  have hbound := ai_ggm_tradeoff hcardL A
  have h1 : pNum * (N.factorial * N) ≤
      pDen * (12 * (S + 1) * (T + 1) ^ 2 * N.factorial) :=
    le_trans hprob (Nat.mul_le_mul_left pDen hbound)
  have h2 : N.factorial * (pNum * N) ≤
      N.factorial * (pDen * (12 * (S + 1) * (T + 1) ^ 2)) := by
    calc N.factorial * (pNum * N)
        = pNum * (N.factorial * N) := mul_left_comm _ _ _
      _ ≤ pDen * (12 * (S + 1) * (T + 1) ^ 2 * N.factorial) := h1
      _ = N.factorial * (pDen * (12 * (S + 1) * (T + 1) ^ 2)) := by
          rw [mul_comm (12 * (S + 1) * (T + 1) ^ 2) N.factorial, mul_left_comm]
  exact Nat.le_of_mul_le_mul_left h2 (Nat.factorial_pos N)

/-- General half-probability tradeoff (abstract `N` so `N.factorial` is never reduced). -/
theorem ai_ggm_half_tradeoff {N : ℕ} [Fact N.Prime]
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = N)
    {S T : ℕ} (A : AIGenericAdversary N L S T)
    (hprob : N.factorial * N ≤ 2 * aiTotalWinCount A) :
    N ≤ 24 * (S + 1) * (T + 1) ^ 2 := by
  have h := ai_ggm_frac_tradeoff hcardL A (pNum := 1) (pDen := 2) (by rw [one_mul]; exact hprob)
  rw [one_mul] at h
  calc N ≤ 2 * (12 * (S + 1) * (T + 1) ^ 2) := h
    _ = 24 * (S + 1) * (T + 1) ^ 2 := by ring

/-! ## 6. Concrete Instantiation on Bitcoin's `secp256k1` (`N = Secp256k1.n`) -/

/-- **AI-GGM Tradeoff on Bitcoin's `secp256k1`:**
Any generic adversary with an `S`-bit precomputed cheat sheet / dictionary on `Secp256k1.Subgroup`
and `T` online group queries solves ECDLP with probability `ε` satisfying:
`pNum * n ≤ pDen * 12 * (S + 1) * (T + 1) ^ 2`. -/
theorem secp256k1_ai_ggm_tradeoff
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = Secp256k1.n)
    {S T pNum pDen : ℕ} (A : AIGenericAdversary Secp256k1.n L S T)
    (hprob : pNum * (Secp256k1.n.factorial * Secp256k1.n) ≤ pDen * aiTotalWinCount A) :
    pNum * Secp256k1.n ≤ pDen * (12 * (S + 1) * (T + 1) ^ 2) :=
  ai_ggm_frac_tradeoff hcardL A hprob

/-- **Half-Probability AI-GGM Tradeoff on `secp256k1`:**
Achieving success probability `≥ 1/2` on Bitcoin's `secp256k1` with `S` bits of preprocessing
and `T` online group operations requires `24 * (S + 1) * (T + 1)^2 ≥ n > 2^255`. -/
theorem secp256k1_ai_ggm_half_tradeoff
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = Secp256k1.n)
    {S T : ℕ} (A : AIGenericAdversary Secp256k1.n L S T)
    (hprob : Secp256k1.n.factorial * Secp256k1.n ≤ 2 * aiTotalWinCount A) :
    Secp256k1.n ≤ 24 * (S + 1) * (T + 1) ^ 2 :=
  ai_ggm_half_tradeoff hcardL A hprob

/-- Concrete balanced preprocessing threshold for `secp256k1`:
`16894184494798096190281216 ≈ (n / 24)^(1/3) > 2 ^ 83`. -/
def aiBalancedThreshold : ℕ := 16894184494798096190281216

theorem aiBalancedThreshold_gt_2pow83 : 2 ^ 83 < aiBalancedThreshold := by decide

/-- Pure arithmetic step for the balanced `secp256k1` threshold (isolated from `n.factorial`). -/
private theorem balanced_threshold_of_tradeoff {S T : ℕ} (hST : S ≤ T)
    (h : Secp256k1.n ≤ 24 * (S + 1) * (T + 1) ^ 2) :
    aiBalancedThreshold ≤ T := by
  have hcube : Secp256k1.n ≤ 24 * (T + 1) ^ 3 := by
    calc Secp256k1.n
        ≤ 24 * (S + 1) * (T + 1) ^ 2 := h
      _ ≤ 24 * (T + 1) * (T + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 24 (by omega))
      _ = 24 * (T + 1) ^ 3 := by ring
  by_contra hlt
  push Not at hlt
  have hle : T + 1 ≤ aiBalancedThreshold := by omega
  have hmono : 24 * (T + 1) ^ 3 ≤ 24 * aiBalancedThreshold ^ 3 :=
    Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left hle 3)
  have htoo_small : 24 * aiBalancedThreshold ^ 3 < Secp256k1.n := by decide
  omega

/-- **Balanced Dictionary / Non-Uniform Floor on Bitcoin's `secp256k1` (`> 2^83`):**
When the cheat-sheet size `S` and online query budget `T` are balanced (`S ≤ T`), solving
`secp256k1` ECDLP with probability `≥ 1/2` in the Auxiliary-Input Generic Group Model requires
`T ≥ 16894184494798096190281216 > 2 ^ 83` — matching Bernstein & Lange's `O(n^(1/3)) ≈ 2^85.3`
distinguished-point ceiling up to a small constant factor. -/
theorem secp256k1_ai_ggm_balanced_threshold
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = Secp256k1.n)
    {S T : ℕ} (hST : S ≤ T) (A : AIGenericAdversary Secp256k1.n L S T)
    (hprob : Secp256k1.n.factorial * Secp256k1.n ≤ 2 * aiTotalWinCount A) :
    aiBalancedThreshold ≤ T :=
  balanced_threshold_of_tradeoff hST (secp256k1_ai_ggm_half_tradeoff hcardL A hprob)

/-- Corollary: balanced AI-GGM adversaries solving `secp256k1` with probability `≥ 1/2` need
strictly more than `2 ^ 83` online group operations (and/or bits of precomputed dictionary). -/
theorem secp256k1_ai_ggm_balanced_gt_2pow83
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = Secp256k1.n)
    {S T : ℕ} (hST : S ≤ T) (A : AIGenericAdversary Secp256k1.n L S T)
    (hprob : Secp256k1.n.factorial * Secp256k1.n ≤ 2 * aiTotalWinCount A) :
    2 ^ 83 < T :=
  lt_of_lt_of_le aiBalancedThreshold_gt_2pow83
    (secp256k1_ai_ggm_balanced_threshold hcardL hST A hprob)

private theorem balanced_129_of_tradeoff {S T : ℕ} (hST : S ≤ T)
    (htr : Secp256k1.n ≤ 129 * (12 * (S + 1) * (T + 1) ^ 2)) :
    2 ^ 81 < T := by
  have h2 : Secp256k1.n ≤ 1548 * (S + 1) * (T + 1) ^ 2 := by
    calc Secp256k1.n ≤ 129 * (12 * (S + 1) * (T + 1) ^ 2) := htr
      _ = 1548 * (S + 1) * (T + 1) ^ 2 := by ring
  have hcube : Secp256k1.n ≤ 1548 * (T + 1) ^ 3 := by
    calc Secp256k1.n
        ≤ 1548 * (S + 1) * (T + 1) ^ 2 := h2
      _ ≤ 1548 * (T + 1) * (T + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1548 (by omega))
      _ = 1548 * (T + 1) ^ 3 := by ring
  by_contra hlt
  push Not at hlt
  have hle : T + 1 ≤ 2 ^ 81 + 1 := by omega
  have hmono : 1548 * (T + 1) ^ 3 ≤ 1548 * (2 ^ 81 + 1) ^ 3 :=
    Nat.mul_le_mul_left 1548 (Nat.pow_le_pow_left hle 3)
  have htoo_small : 1548 * (2 ^ 81 + 1) ^ 3 < Secp256k1.n := by decide
  omega

/-- General `1 / pDen`-probability tradeoff (abstract `N` so `N.factorial` is never reduced). -/
private theorem ai_ggm_unit_frac_tradeoff {N : ℕ} [Fact N.Prime]
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = N)
    {S T pDen : ℕ} (A : AIGenericAdversary N L S T)
    (hprob : N.factorial * N ≤ pDen * aiTotalWinCount A) :
    N ≤ pDen * (12 * (S + 1) * (T + 1) ^ 2) := by
  have h := ai_ggm_frac_tradeoff hcardL A (pNum := 1) (pDen := pDen) (by rw [one_mul]; exact hprob)
  rwa [one_mul] at h

/-- Matched-probability corollary (`Pr ≥ 1/129`, exact match to `CircuitCeilings.secp256k1_bernstein_lange_ceiling`):
every balanced (`S ≤ T`) AI-GGM adversary solving `secp256k1` with probability `≥ 1/129` needs
strictly more than `2 ^ 81` online group operations (pinning the matched-probability balanced AI-GGM
vise strictly between `2 ^ 81` and `2 ^ 87` in the identical `AIGenericAdversary` model). -/
theorem secp256k1_ai_ggm_balanced_129_gt_2pow81
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = Secp256k1.n)
    {S T : ℕ} (hST : S ≤ T) (A : AIGenericAdversary Secp256k1.n L S T)
    (hprob : Secp256k1.n.factorial * Secp256k1.n ≤ 129 * aiTotalWinCount A) :
    2 ^ 81 < T :=
  balanced_129_of_tradeoff hST (ai_ggm_unit_frac_tradeoff hcardL A hprob)

private theorem online_half_of_tradeoff {T : ℕ}
    (h : Secp256k1.n ≤ 24 * (0 + 1) * (T + 1) ^ 2) :
    2 ^ 125 < T := by
  by_contra hlt
  push Not at hlt
  have hle : T + 1 ≤ 2 ^ 125 + 1 := by omega
  have hmono : 24 * (0 + 1) * (T + 1) ^ 2 ≤ 24 * 1 * (2 ^ 125 + 1) ^ 2 := by
    have hp : (T + 1) ^ 2 ≤ (2 ^ 125 + 1) ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have htoo_small : 24 * 1 * (2 ^ 125 + 1) ^ 2 < Secp256k1.n := by decide
  omega

/-- Zero-advice (`S = 0`) labeled AI-GGM online floor (matching `CircuitCeilings.secp256k1_bsgs_ceiling`
in the identical `AIGenericAdversary` model): achieving `Pr ≥ 1/2` with `S = 0` advice requires
strictly more than `2 ^ 125` online group operations. -/
theorem secp256k1_ai_ggm_online_gt_2pow125
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = Secp256k1.n)
    {T : ℕ} (A : AIGenericAdversary Secp256k1.n L 0 T)
    (hprob : Secp256k1.n.factorial * Secp256k1.n ≤ 2 * aiTotalWinCount A) :
    2 ^ 125 < T :=
  online_half_of_tradeoff (secp256k1_ai_ggm_half_tradeoff hcardL A hprob)

end RhoFloor.AIGenericFloor
