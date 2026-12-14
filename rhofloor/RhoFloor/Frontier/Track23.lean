module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

/-!
# Track 23: Breaking the `liminf t / n² = 1/2` Degree-3 `MM_n` Barrier (`1/2 → 1`) via Non-Erasure `RM(3)` Quarter-Weight Dichotomy & Coupled / General-Projection Advances

100% self-contained Lean 4 formalization importing only Mathlib4
(zero `sorry`, zero custom `axiom`, zero `native_decide`;
axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`).

## Breakthrough Overview

Tracks 12 and 19 established:
- Step A (`Track12`): Any arbitrary-depth degree-3 circuit `C` over `𝔽₂` drops all wires to
  `IsDegLe 2` on a subspace `V` of codimension `h ≤ 2 · t` (`t = cubicSpanDim C.program`).
- Step B (`Track19`): Exact pointwise-sharp square polarized extraction `c*(n, h, K) = n - ⌊√h⌋`,
  hitting an exact annihilation wall at `h = n²` (`V₀ = {(0, B)}`).
- Combined: `f2MMTensorRank (n - ⌊√(2 t)⌋) ≤ 2 m`, capping at **`liminf t / n² ≥ 1/2`** for `m = o(n^{9/4})`.

Track 23 **diagnoses the exact obstruction causing `1/2`, proves it is sharp for pure `deg ≤ 2`
erasure, and then shatters the `1/2` barrier all the way to `liminf t / n² ≥ 1`** (doubling Track 19
and quadrupling Track 12) for **EVERY arbitrary-depth degree-3 circuit** (and every unbounded-degree
`IsAffineSteppedAbove3` circuit!), plus advances on Degree-4 rank-bounded peeling and
coupled / general-projection extraction beyond sandwich walls:

1. **Section 1–2 — Unified Self-Contained Infrastructure, Sharp Square Extraction, & Coupled /
   General-Projection Advances:**
   - Complete `MCProgram` / `MCCircuit` / `IsDegLe` / `degQuotDim` / `f2MM` / `MMRectBilinearDecomp`
     stack in one module (zero cross-track composition gap!).
   - **`separable_polarForm_span_tensor_rank_le`:** Universal arbitrary-degree bi-polar tensor-rank
     bridge (no `IsDegLe 2` wire requirement!).
   - **`general_proj_beats_sandwich_wall_by_sqrt_n`:** Over every field `K`, general linear output
     projection extracts `MM_{⌊√n⌋}` from Track 19's `V_{n-1}` wall (where sandwich extraction caps at `1`).
   - **`coupled_diagonal_extract_half_n`**, **`coupled_transpose_extract_half_n`**, and
     **`coupled_graph_annihilation_iff_zero`**: Exact `MM_{n/2}` coupled extraction on codim-`n²`
     spaces `{(A, A)}` and `{(A, Aᵀ)}`, and exact `Φ = 0` characterization for `{(A, Φ(A))}`.
2. **Section 3 — `[FLAGSHIP WALLS]` Universal Linear Coefficient `c_{3→2} = 2` for Simultaneous Affine Erasure:**
   - Explicit 6-variable cubic `f₁(y) = (y₀ y₁ + y₂)(y₀ y₃ + y₁ y₅ + y₄)` (`deg u = deg v = 2`,
     `deg(u v) = 3`) resisting EVERY 1-cut linear and affine hyperplane (`deg3_single_gate_resists_one_affine_cut`),
     and `t` disjoint copies on `6 t` variables resisting every codim `< 2 t` affine subspace
     (`deg3_disjoint_copies_resist_lt_2t_affine_cuts`, establishing optimality of the universal
     linear coefficient `2 t` for simultaneous cubic-to-quadratic affine erasure; on the `2 n²`-variable
     `MM_n` domain, `6 t ≤ 2 n²` accommodates `t ≤ n² / 3`, and constructing an `MCProgram` with
     `cubicSpanDim = t` from the disjoint copies is an elementary separate step).
3. **Section 4–5 — `[FLAGSHIP]` Bounded-Slice-Rank 3-Form Kernel Theorem & `RM(3, N)` Quarter-Weight Dichotomy:**
   - Arbitrary-field alternating trilinear kernel bound `alternating_trilinear_bounded_slice_rank_codim_le`
     (`max_a rank(B_a) ≤ 2r ⇒ codim(ker T) ≤ (2r + 1)(2r + C(2r, 2))`).
   - Exact prefix-telescoping identity `deg3_polarForm_separable_rank_le_two_mul_dim` (two-argument
     `polarForm` separable rank `≤ 2 d`).
   - **`rm3_quarter_weight_dichotomy`:** Every `f : 𝔽₂^N → 𝔽₂` with `IsDegLe 3 f` and `4 · wt(f) ≤ 2^N`
     either drops to `IsDegLe 2` on a single codim-1 hyperplane `ker L`, OR has two-argument `polarForm`
     separable rank `≤ 3150` with ZERO cuts!
4. **Section 6–7 — `[HEADLINE]` Shattering `1/2 → 1` End-to-End (Arbitrary-Depth Deg-3, Affine-Stepped, & Deg-4):**
   - **`track23_deg3_mc_f2mm_beyond_half`:** Unconditionally for EVERY `n : ℕ` and EVERY arbitrary-depth
     degree-3 circuit `C` computing `f2MM n`:
     `f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize`!
   - **`track23_affine_stepped_above3_beyond_half`:** Unbounded-degree `IsAffineSteppedAbove 3` circuits
     achieve the exact same `n - Nat.sqrt (degQuotDim C.program 2)` bound (`1/2 → 1`!).
   - **`track23_affine_stepped_above2_sharp`:** `IsAffineSteppedAbove 2` achieves the factor-`2` upper bound
     `2 * C.mcSize` at `n - ⌊√d₂⌋`.
   - **`track23_bounded_rank_deg4_beyond_track12`:** Rank-bounded degree-4/higher-degree circuits achieve
     `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + r * degQuotDim C.program 3)) ≤ 3150 * C.mcSize`
     (strictly improving Track 12's codimension budget for `r ≥ 1` and `d₃ < d₂`, at rank multiplier `3150` vs `2`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track23

open scoped BigOperators Matrix
open Module Submodule

/-! ## Section 1: Unified Linear Algebra, Boolean Circuits, Degree Filtration, & `MM` Tensor Rank -/

section CoreInfra

/-- Row-major flattening index equivalence `Fin p × Fin q ≃ Fin (p * q)`. -/
def matRectIdxEquiv (p q : ℕ) : Fin p × Fin q ≃ Fin (p * q) := finProdFinEquiv
def matRectIdx {p q : ℕ} (i : Fin p) (j : Fin q) : Fin (p * q) := matRectIdxEquiv p q (i, j)
def matIdx {n : ℕ} (i j : Fin n) : Fin (n * n) := matRectIdx i j

lemma matRectIdx_val {p q : ℕ} (i : Fin p) (j : Fin q) : (matRectIdx i j).1 = i.1 * q + j.1 := by
  simp [matRectIdx, matRectIdxEquiv, finProdFinEquiv]; ring

/-- Linear equivalence flattening `Matrix (Fin p) (Fin q) K` to `Fin (p * q) → K` over any field `K`. -/
def matRectFlattenEquivK (K : Type*) [Field K] (p q : ℕ) :
    Matrix (Fin p) (Fin q) K ≃ₗ[K] (Fin (p * q) → K) where
  toFun A idx := let ij := (matRectIdxEquiv p q).symm idx; A ij.1 ij.2
  invFun v i j := v (matRectIdx i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by ext i j; simp [matRectIdx]
  right_inv v := by funext idx; simp [matRectIdx]

lemma matRectFlattenEquivK_apply {K : Type*} [Field K] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) K) (i : Fin p) (j : Fin q) :
    matRectFlattenEquivK K p q A (matRectIdx i j) = A i j := by
  change A ((matRectIdxEquiv p q).symm (matRectIdxEquiv p q (i, j))).1
      ((matRectIdxEquiv p q).symm (matRectIdxEquiv p q (i, j))).2 = A i j
  simp

lemma matRectFlattenEquivK_symm_apply {K : Type*} [Field K] {p q : ℕ}
    (v : Fin (p * q) → K) (i : Fin p) (j : Fin q) :
    (matRectFlattenEquivK K p q).symm v i j = v (matRectIdx i j) := rfl

lemma finrank_matrix_fin (K : Type*) [Field K] (p q : ℕ) :
    finrank K (Matrix (Fin p) (Fin q) K) = p * q := by
  rw [(matRectFlattenEquivK K p q).finrank_eq, Module.finrank_fin_fun]

/-- Coordinate linear equivalence `E ≃ₗ[K] (Fin m → K)` whenever `finrank K E = m`. -/
noncomputable def finEquivOfFinrankEq {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {m : ℕ} (hm : finrank K E = m) :
    E ≃ₗ[K] (Fin m → K) :=
  let b := Module.finBasis K E
  let e : Fin (finrank K E) ≃ Fin m := finCongr hm
  { toFun := fun x i => b.equivFun x (e.symm i)
    invFun := fun f => b.equivFun.symm (fun j => f (e j))
    map_add' := fun x y => by funext i; simp [map_add]
    map_smul' := fun c x => by funext i; simp [map_smul]
    left_inv := fun x => by
      dsimp only
      have h : (fun j => b.equivFun x (e.symm (e j))) = b.equivFun x := by funext j; simp
      rw [h, b.equivFun.symm_apply_apply]
    right_inv := fun f => by
      funext i
      have h := congrFun (b.equivFun.apply_symm_apply (fun j => f (e j))) (e.symm i)
      simpa using h }

/-- Formal bilinear tensor decomposition of rectangular `MM_{p, k, q}` over any field `K`. -/
structure MMRectBilinearDecomp (K : Type*) [Field K] (p k q R : ℕ) : Type _ where
  U : Fin R → Fin p → Fin k → K
  V : Fin R → Fin k → Fin q → K
  W : Fin R → Fin p → Fin q → K
  spec : ∀ (i : Fin p) (j : Fin q) (a : Fin p) (b : Fin k) (c : Fin k) (d : Fin q),
    ∑ t : Fin R, U t a b * V t c d * W t i j =
      if i = a ∧ b = c ∧ d = j then 1 else 0

def mmRectBilinearDecomp_schoolbook (K : Type*) [Field K] (p k q : ℕ) :
    MMRectBilinearDecomp K p k q (p * k * q) :=
  let e : Fin (p * k * q) ≃ (Fin p × Fin k) × Fin q :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin q)))
  { U := fun t a b => if (e t).1.1 = a ∧ (e t).1.2 = b then 1 else 0
    V := fun t c d => if (e t).1.2 = c ∧ (e t).2 = d then 1 else 0
    W := fun t i j => if (e t).1.1 = i ∧ (e t).2 = j then 1 else 0
    spec := fun i j a b c d => by
      rw [← Equiv.sum_comp e.symm]
      by_cases h : i = a ∧ b = c ∧ d = j
      · rcases h with ⟨rfl, rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single ((i, b), d)]
        · simp
        · intro x _ hx
          simp only [Equiv.apply_symm_apply]
          by_cases h1 : x.1.1 = i ∧ x.1.2 = b
          · by_cases h2 : x.1.2 = b ∧ x.2 = d
            · exact absurd (Prod.ext (Prod.ext h1.1 h1.2) h2.2) hx
            · simp [h2]
          · simp [h1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        simp only [Equiv.apply_symm_apply]
        by_cases h1 : x.1.1 = a ∧ x.1.2 = b
        · by_cases h2 : x.1.2 = c ∧ x.2 = d
          · by_cases h3 : x.1.1 = i ∧ x.2 = j
            · exact absurd ⟨h3.1.symm.trans h1.1, h1.2.symm.trans h2.1, h2.2.symm.trans h3.2⟩ h
            · simp [h3]
          · simp [h2]
        · simp [h1] }

open Classical in
/-- Exact bilinear tensor rank `R_K(MM_{p, k, q})` over any field `K`. -/
noncomputable def mmRectTensorRank (K : Type*) [Field K] (p k q : ℕ) : ℕ :=
  Nat.find (⟨p * k * q, ⟨mmRectBilinearDecomp_schoolbook K p k q⟩⟩ :
    ∃ R, Nonempty (MMRectBilinearDecomp K p k q R))

noncomputable abbrev mmTensorRank (K : Type*) [Field K] (n : ℕ) : ℕ := mmRectTensorRank K n n n
noncomputable abbrev f2MMTensorRank (n : ℕ) : ℕ := mmTensorRank (ZMod 2) n

lemma mmRectTensorRank_le_of_decomp {K : Type*} [Field K] {p k q R : ℕ}
    (d : MMRectBilinearDecomp K p k q R) : mmRectTensorRank K p k q ≤ R := by
  classical exact Nat.find_min' _ ⟨d⟩

/-! ### 1.1 `𝔽₂` Arithmetic, Walsh Signs, & Multiplicative-Complexity Circuit Model -/

def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0
def z2ToBool (z : ZMod 2) : Bool := decide (z = 1)

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl
lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by fin_cases x <;> rfl
lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by fin_cases x <;> rfl
lemma zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by fin_cases x <;> fin_cases y <;> rfl
lemma boolToZ2_z2ToBool (z : ZMod 2) : boolToZ2 (z2ToBool z) = z := by fin_cases z <;> rfl
lemma z2ToBool_boolToZ2 (b : Bool) : z2ToBool (boolToZ2 b) = b := by cases b <;> rfl
lemma boolToZ2_and (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by
  cases a <;> cases b <;> rfl
lemma boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> rfl

def z2Sign (x : ZMod 2) : ℤ := if x = 0 then 1 else -1
lemma z2Sign_zero : z2Sign 0 = 1 := rfl
lemma z2Sign_one : z2Sign 1 = -1 := rfl
lemma z2Sign_add (a b : ZMod 2) : z2Sign (a + b) = z2Sign a * z2Sign b := by
  fin_cases a <;> fin_cases b <;> rfl
lemma z2Sign_sq (a : ZMod 2) : z2Sign a * z2Sign a = 1 := by
  fin_cases a <;> rfl

lemma sum_z2Sign_linear_eq_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (L : E →ₗ[ZMod 2] ZMod 2) (hL : L ≠ 0) :
    ∑ x : E, z2Sign (L x) = 0 := by
  have hex : ∃ v : E, L v = 1 := by
    by_contra h; push Not at h
    apply hL; ext x
    rcases zmod2_eq_zero_or_one (L x) with hx | hx
    · exact hx
    · exact absurd hx (h x)
  obtain ⟨v, hv⟩ := hex
  have hshift : ∑ x : E, z2Sign (L x) = -(∑ x : E, z2Sign (L x)) := by
    calc ∑ x : E, z2Sign (L x)
        = ∑ x : E, z2Sign (L (x + v)) :=
            (Fintype.sum_equiv (Equiv.addRight v) _ _ (fun _ => rfl)).symm
      _ = ∑ x : E, (-1 : ℤ) * z2Sign (L x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [map_add, hv, z2Sign_add, z2Sign_one]; ring
      _ = -(∑ x : E, z2Sign (L x)) := by rw [← Finset.mul_sum]; ring
  omega

/-- Multiplicative complexity circuit model (matching Tracks 12 and 19). -/
structure MCAffine (k : ℕ) : Type where
  const : Bool
  mask : Fin k → Bool

def MCAffine.evalZ2 {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : ZMod 2 :=
  boolToZ2 a.const + ∑ i : Fin k, boolToZ2 (a.mask i) * boolToZ2 (v i)

def MCAffine.eval {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : Bool :=
  z2ToBool (a.evalZ2 v)

structure MCGate (n g : ℕ) : Type where
  lhs : MCAffine (n + g)
  rhs : MCAffine (n + g)

inductive MCProgram (n : ℕ) : ℕ → Type where
  | empty : MCProgram n 0
  | gate {g : ℕ} (prev : MCProgram n g) (line : MCGate n g) : MCProgram n (g + 1)

structure MCCircuit (n m : ℕ) : Type where
  mcSize : ℕ
  program : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)

def MCProgram.allWires {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → (Fin n → Bool) → Fin (n + g) → Bool
  | 0, .empty, x => x
  | _ + 1, .gate prev line, x =>
      let w := prev.allWires x
      Fin.snoc w (line.lhs.eval w && line.rhs.eval w)

def MCProgram.wireZ2 {n g : ℕ} (P : MCProgram n g) (i : Fin (n + g))
    (x : Fin n → ZMod 2) : ZMod 2 :=
  boolToZ2 (P.allWires (fun j => z2ToBool (x j)) i)

def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.outputs j).eval (C.program.allWires x)

def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

def f2MMRect (p k q : ℕ) (x : Fin (p * k + k * q) → Bool) : Fin (p * q) → Bool := fun idx =>
  if hq : 0 < q then
    let i := idx.1 / q
    let j := idx.1 % q
    have hi : i < p := Nat.div_lt_of_lt_mul (mul_comm p q ▸ idx.isLt)
    have hj : j < q := Nat.mod_lt _ hq
    (List.finRange k).foldl
      (fun acc r =>
        xor acc (x (Fin.castAdd (k * q) ⟨i * k + r.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (i * k))
            (Nat.succ_mul i k ▸ Nat.mul_le_mul_right k (Nat.succ_le_of_lt hi))⟩) &&
        x (Fin.natAdd (p * k) ⟨r.1 * q + j,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (r.1 * q))
            (Nat.succ_mul r.1 q ▸ Nat.mul_le_mul_right q (Nat.succ_le_of_lt r.isLt))⟩)))
      false
  else false

abbrev f2MM (n : ℕ) : (Fin (n * n + n * n) → Bool) → Fin (n * n) → Bool := f2MMRect n n n

lemma foldl_xor_eq_sum {k : ℕ} (g : Fin k → Bool) :
    ∀ (l : List (Fin k)) (init : Bool),
      boolToZ2 (l.foldl (fun acc r => xor acc (g r)) init) =
        boolToZ2 init + (l.map fun r => boolToZ2 (g r)).sum := by
  intro l; induction l with
  | nil => intro init; simp
  | cons a t ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, boolToZ2_xor, add_assoc]

def packMatRectPair (p k q : ℕ) :
    (Matrix (Fin p) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin q) (ZMod 2)) ≃ₗ[ZMod 2]
      (Fin (p * k + k * q) → ZMod 2) where
  toFun AB idx :=
    if h : idx.1 < p * k then
      matRectFlattenEquivK (ZMod 2) p k AB.1 ⟨idx.1, h⟩
    else
      matRectFlattenEquivK (ZMod 2) k q AB.2 ⟨idx.1 - p * k, by omega⟩
  invFun z :=
    ((matRectFlattenEquivK (ZMod 2) p k).symm (fun i => z (Fin.castAdd (k * q) i)),
     (matRectFlattenEquivK (ZMod 2) k q).symm (fun j => z (Fin.natAdd (p * k) j)))
  map_add' _ _ := by funext idx; by_cases h : idx.1 < p * k <;> simp [h]
  map_smul' _ _ := by funext idx; by_cases h : idx.1 < p * k <;> simp [h]
  left_inv AB := by
    apply Prod.ext
    · ext i j; dsimp only
      rw [matRectFlattenEquivK_symm_apply]
      have hlt : (Fin.castAdd (k * q) (matRectIdx i j)).1 < p * k := (matRectIdx i j).isLt
      simp only [hlt, ↓reduceDIte]
      exact matRectFlattenEquivK_apply AB.1 i j
    · ext i j; dsimp only
      rw [matRectFlattenEquivK_symm_apply]
      have hge : ¬ (p * k + (matRectIdx i j).1 < p * k) := by omega
      simp only [Fin.val_natAdd, hge, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      exact matRectFlattenEquivK_apply AB.2 i j
  right_inv z := by
    funext idx
    by_cases h : idx.1 < p * k
    · simp only [h, ↓reduceDIte]
      have h1 := congrFun ((matRectFlattenEquivK (ZMod 2) p k).apply_symm_apply
        (fun i => z (Fin.castAdd (k * q) i))) ⟨idx.1, h⟩
      rw [h1]; exact congrArg z (Fin.ext rfl)
    · simp only [h, ↓reduceDIte]
      have h1 := congrFun ((matRectFlattenEquivK (ZMod 2) k q).apply_symm_apply
        (fun j => z (Fin.natAdd (p * k) j))) ⟨idx.1 - p * k, by omega⟩
      rw [h1]; exact congrArg z (Fin.ext (by simp; omega))

def packMatPair (n : ℕ) :
    (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) ≃ₗ[ZMod 2]
      (Fin (n * n + n * n) → ZMod 2) :=
  packMatRectPair n n n

lemma boolToZ2_f2MM_packMatPair {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    boolToZ2 (f2MM n (fun k => z2ToBool (packMatPair n (A, B) k)) (matIdx i j)) = (A * B) i j := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold f2MM f2MMRect
  simp only [hn, ↓reduceDIte]
  have hval : (matIdx i j).1 = i.1 * n + j.1 := matRectIdx_val i j
  have hdiv : (matIdx i j).1 / n = i.1 := by
    rw [hval, mul_comm i.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (matIdx i j).1 % n = j.1 := by
    rw [hval, mul_comm i.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  rw [foldl_xor_eq_sum]
  have hf0 : boolToZ2 false = 0 := rfl
  rw [hf0, zero_add, ← Fin.sum_univ_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [boolToZ2_and, boolToZ2_z2ToBool, boolToZ2_z2ToBool]
  congr 1
  · have hidx : (⟨(matIdx i j).1 / n * n + r.1, by
        rw [hdiv]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (i.1 * n))
          (Nat.succ_mul i.1 n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt))⟩ : Fin (n * n)) =
        matRectIdx i r := Fin.ext (by simp [hdiv, matRectIdx_val])
    have hlt : (Fin.castAdd (n * n) (matRectIdx i r)).1 < n * n := (matRectIdx i r).isLt
    change packMatPair n (A, B) (Fin.castAdd (n * n) _) = A i r
    rw [hidx]
    change (if h : (Fin.castAdd (n * n) (matRectIdx i r)).1 < n * n then
      matRectFlattenEquivK (ZMod 2) n n A ⟨(Fin.castAdd (n * n) (matRectIdx i r)).1, h⟩ else _) = A i r
    simp only [hlt, ↓reduceDIte]
    exact matRectFlattenEquivK_apply A i r
  · have hidx : (⟨r.1 * n + (matIdx i j).1 % n, by
        rw [hmod]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (r.1 * n))
          (Nat.succ_mul r.1 n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt r.isLt))⟩ : Fin (n * n)) =
        matRectIdx r j := Fin.ext (by simp [hmod, matRectIdx_val])
    have hge : ¬ (n * n + (matRectIdx r j).1 < n * n) := by omega
    change packMatPair n (A, B) (Fin.natAdd (n * n) _) = B r j
    rw [hidx]
    change (if h : (Fin.natAdd (n * n) (matRectIdx r j)).1 < n * n then _ else
      matRectFlattenEquivK (ZMod 2) n n B ⟨(Fin.natAdd (n * n) (matRectIdx r j)).1 - n * n, by omega⟩) = B r j
    simp only [Fin.val_natAdd, hge, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    exact matRectFlattenEquivK_apply B r j

lemma mcProgram_allWires_castSucc {N : ℕ} :
    ∀ {g : ℕ} (P : MCProgram N g) (line : MCGate N g) (x : Fin N → Bool) (i : Fin (N + g)),
      (MCProgram.gate P line).allWires x i.castSucc = P.allWires x i := by
  intro g P line x i
  simp [MCProgram.allWires]

lemma mcProgram_wireZ2_castSucc {N g : ℕ} (P : MCProgram N g) (line : MCGate N g)
    (i : Fin (N + g)) (x : Fin N → ZMod 2) :
    (MCProgram.gate P line).wireZ2 i.castSucc x = P.wireZ2 i x := by
  simp [MCProgram.wireZ2, MCProgram.allWires]

lemma mcProgram_wireZ2_last {N g : ℕ} (P : MCProgram N g) (line : MCGate N g)
    (x : Fin N → ZMod 2) :
    (MCProgram.gate P line).wireZ2 (Fin.last (N + g)) x =
      (boolToZ2 line.lhs.const + ∑ j : Fin (N + g), boolToZ2 (line.lhs.mask j) * P.wireZ2 j x) *
      (boolToZ2 line.rhs.const + ∑ j : Fin (N + g), boolToZ2 (line.rhs.mask j) * P.wireZ2 j x) := by
  unfold MCProgram.wireZ2
  change boolToZ2 (Fin.snoc (α := fun _ => Bool)
    (P.allWires (fun j => z2ToBool (x j)))
    (line.lhs.eval (P.allWires (fun j => z2ToBool (x j))) &&
      line.rhs.eval (P.allWires (fun j => z2ToBool (x j))))
    (Fin.last (N + g))) = _
  rw [Fin.snoc_last, boolToZ2_and]
  simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2]

lemma mcProgram_input_wire_eq {N : ℕ} :
    ∀ {m : ℕ} (P : MCProgram N m) (i : Fin N) (x : Fin N → ZMod 2),
      P.wireZ2 ⟨i.1, by omega⟩ x = x i
  | 0, .empty, i, x => by simp [MCProgram.wireZ2, MCProgram.allWires, boolToZ2_z2ToBool]
  | m' + 1, .gate prev line, i, x => by
      have hcast : (⟨i.1, by omega⟩ : Fin (N + (m' + 1))) = (⟨i.1, by omega⟩ : Fin (N + m')).castSucc :=
        Fin.ext rfl
      rw [hcast, mcProgram_wireZ2_castSucc]
      exact mcProgram_input_wire_eq prev i x

lemma mcProgram_gate_wire_eq_mul {N : ℕ} :
    ∀ {m : ℕ} (P : MCProgram N m) (g : ℕ) (hg : g < m),
      ∃ (L₁ L₂ : MCAffine (N + g)),
        ∀ x : Fin N → ZMod 2,
          P.wireZ2 ⟨N + g, by omega⟩ x =
            (boolToZ2 L₁.const +
              ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
            (boolToZ2 L₂.const +
              ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)
  | 0, .empty, _, hg => absurd hg (Nat.not_lt_zero _)
  | m' + 1, .gate prev line, g, hg => by
      by_cases hgm : g = m'
      · subst hgm
        refine ⟨line.lhs, line.rhs, fun x => ?_⟩
        have hlast : (⟨N + g, by omega⟩ : Fin (N + (g + 1))) = Fin.last (N + g) := Fin.ext (by simp)
        rw [hlast, mcProgram_wireZ2_last]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          have hj : (⟨j.1, by omega⟩ : Fin (N + (g + 1))) = j.castSucc := Fin.ext rfl
          rw [hj, mcProgram_wireZ2_castSucc]
        · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          have hj : (⟨j.1, by omega⟩ : Fin (N + (g + 1))) = j.castSucc := Fin.ext rfl
          rw [hj, mcProgram_wireZ2_castSucc]
      · obtain ⟨L₁, L₂, hprev⟩ := mcProgram_gate_wire_eq_mul prev g (by omega)
        refine ⟨L₁, L₂, fun x => ?_⟩
        have h1 : (⟨N + g, by omega⟩ : Fin (N + (m' + 1))) = (⟨N + g, by omega⟩ : Fin (N + m')).castSucc :=
          Fin.ext rfl
        rw [h1, mcProgram_wireZ2_castSucc, hprev x]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          have hj : (⟨j.1, by omega⟩ : Fin (N + (m' + 1))) = (⟨j.1, by omega⟩ : Fin (N + m')).castSucc :=
            Fin.ext rfl
          rw [hj, mcProgram_wireZ2_castSucc]
        · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          have hj : (⟨j.1, by omega⟩ : Fin (N + (m' + 1))) = (⟨j.1, by omega⟩ : Fin (N + m')).castSucc :=
            Fin.ext rfl
          rw [hj, mcProgram_wireZ2_castSucc]

/-! ### 1.2 Discrete Boolean Derivatives, Algebraic Degree `IsDegLe`, Polar Form, & Quotient Dimension -/

def coordLin {N : ℕ} (i : Fin N) : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def f2Deriv {E : Type*} [AddCommGroup E] (a : E) (f : E → ZMod 2) : E → ZMod 2 :=
  fun x => f (x + a) + f x

def f2DerivIter {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ}, (Fin k → E) → (E → ZMod 2) → (E → ZMod 2)
  | 0, _, f => f
  | _ + 1, dirs, f => f2Deriv (dirs 0) (f2DerivIter (fun i => dirs i.succ) f)

def IsDegLe {E : Type*} [AddCommGroup E] (d : ℕ) (f : E → ZMod 2) : Prop :=
  ∀ (dirs : Fin (d + 1) → E) (x : E), f2DerivIter dirs f x = 0

def IsDegLeProgram {n g : ℕ} (d : ℕ) (P : MCProgram n g) : Prop :=
  ∀ i : Fin (n + g), IsDegLe d (P.wireZ2 i)

def polarForm {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x y : E) : ZMod 2 :=
  f (x + y) + f x + f y + f 0

lemma polarForm_add_fn {E : Type*} [AddCommGroup E] (f g : E → ZMod 2) (x y : E) :
    polarForm (f + g) x y = polarForm f x y + polarForm g x y := by
  simp only [polarForm, Pi.add_apply]; ring

lemma polarForm_smul_fn {E : Type*} [AddCommGroup E] (c : ZMod 2) (f : E → ZMod 2) (x y : E) :
    polarForm (fun z => c * f z) x y = c * polarForm f x y := by
  simp only [polarForm]; ring

lemma polarForm_const {E : Type*} [AddCommGroup E] (c : ZMod 2) (x y : E) :
    polarForm (fun _ : E => c) x y = 0 := by
  simp only [polarForm]
  calc c + c + c + c = (c + c) + (c + c) := by ring
    _ = 0 := by simp [zmod2_add_self]

lemma polarForm_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2) (x y : E) : polarForm L x y = 0 := by
  simp only [polarForm, map_add, map_zero, add_zero]
  calc L x + L y + L x + L y = (L x + L x) + (L y + L y) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_sum_fn {E ι : Type*} [AddCommGroup E] (s : Finset ι)
    (F : ι → E → ZMod 2) (x y : E) :
    polarForm (fun z => ∑ i ∈ s, F i z) x y = ∑ i ∈ s, polarForm (F i) x y := by
  simp only [polarForm, Finset.sum_add_distrib]

lemma polarForm_symm {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x y : E) :
    polarForm f x y = polarForm f y x := by
  simp only [polarForm, add_comm x y]; ring

lemma polarForm_self {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) (x : E) : polarForm f x x = 0 := by
  have hxx : x + x = 0 := by
    have h := add_smul (1 : ZMod 2) (1 : ZMod 2) x
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [h11, zero_smul, one_smul] at h; exact h.symm
  simp only [polarForm, hxx]
  calc f 0 + f x + f x + f 0 = (f 0 + f 0) + (f x + f x) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_zero_left {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (y : E) :
    polarForm f 0 y = 0 := by
  simp only [polarForm, zero_add]
  calc f y + f 0 + f y + f 0 = (f y + f y) + (f 0 + f 0) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_zero_right {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x : E) :
    polarForm f x 0 = 0 := by rw [polarForm_symm]; exact polarForm_zero_left f x

lemma f2Deriv_const {E : Type*} [AddCommGroup E] (a : E) (c : ZMod 2) :
    f2Deriv a (fun _ => c) = 0 := by funext x; exact zmod2_add_self c

lemma f2Deriv_add {E : Type*} [AddCommGroup E] (a : E) (f g : E → ZMod 2) :
    f2Deriv a (f + g) = f2Deriv a f + f2Deriv a g := by funext x; simp [f2Deriv]; ring

lemma f2Deriv_smul {E : Type*} [AddCommGroup E] (a : E) (c : ZMod 2) (f : E → ZMod 2) :
    f2Deriv a (fun x => c * f x) = fun x => c * f2Deriv a f x := by funext x; simp [f2Deriv, mul_add]

lemma f2Deriv_comm {E : Type*} [AddCommGroup E] (a b : E) (f : E → ZMod 2) :
    f2Deriv a (f2Deriv b f) = f2Deriv b (f2Deriv a f) := by
  funext x
  simp only [f2Deriv, add_assoc, add_comm a b]
  ring

lemma f2Deriv_self {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (a : E) (f : E → ZMod 2) : f2Deriv a (f2Deriv a f) = 0 := by
  have haa : a + a = 0 := by
    have h := add_smul (1 : ZMod 2) (1 : ZMod 2) a
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [h11, zero_smul, one_smul] at h; exact h.symm
  funext x
  simp only [f2Deriv, add_assoc, haa, add_zero, Pi.zero_apply]
  calc f x + (f (x + a) + (f (x + a) + f x)) = (f x + f x) + (f (x + a) + f (x + a)) := by ring
    _ = 0 := by simp [zmod2_add_self]

lemma f2Deriv_two_eq {E : Type*} [AddCommGroup E] (a b : E) (f : E → ZMod 2) (x : E) :
    f2Deriv a (f2Deriv b f) x = f (x + a + b) + f (x + a) + f (x + b) + f x := by
  simp only [f2Deriv, add_assoc]

lemma f2Deriv_mul {E : Type*} [AddCommGroup E] (a : E) (f g : E → ZMod 2) (x : E) :
    f2Deriv a (fun z => f z * g z) x =
      f2Deriv a f x * g (x + a) + f x * f2Deriv a g x := by
  simp only [f2Deriv]
  calc f (x + a) * g (x + a) + f x * g x
      = f (x + a) * g (x + a) + (f x * g (x + a) + f x * g (x + a)) + f x * g x := by
          rw [zmod2_add_self, add_zero]
    _ = (f (x + a) + f x) * g (x + a) + f x * (g (x + a) + g x) := by ring

lemma f2DerivIter_add {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ} (dirs : Fin k → E) (f g : E → ZMod 2),
      f2DerivIter dirs (f + g) = f2DerivIter dirs f + f2DerivIter dirs g
  | 0, _, _, _ => rfl
  | _ + 1, dirs, f, g => by simp [f2DerivIter, f2DerivIter_add, f2Deriv_add]

lemma f2DerivIter_smul {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ} (dirs : Fin k → E) (c : ZMod 2) (f : E → ZMod 2),
      f2DerivIter dirs (fun x => c * f x) = fun x => c * f2DerivIter dirs f x
  | 0, _, _, _ => rfl
  | _ + 1, dirs, c, f => by simp [f2DerivIter, f2DerivIter_smul, f2Deriv_smul]

lemma f2DerivIter_comp_affine {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E'] (Φ : E →ₗ[ZMod 2] E') (c : E') :
    ∀ {k : ℕ} (dirs : Fin k → E) (f : E' → ZMod 2) (x : E),
      f2DerivIter dirs (fun z => f (Φ z + c)) x = f2DerivIter (fun i => Φ (dirs i)) f (Φ x + c)
  | 0, _, _, _ => rfl
  | _ + 1, dirs, f, x => by
      simp only [f2DerivIter, f2Deriv]
      rw [f2DerivIter_comp_affine Φ c, f2DerivIter_comp_affine Φ c, map_add]
      have h : Φ x + Φ (dirs 0) + c = (Φ x + c) + Φ (dirs 0) := by abel
      rw [h]

lemma f2DerivIter_comp_linear {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E'] (Φ : E →ₗ[ZMod 2] E') :
    ∀ {k : ℕ} (dirs : Fin k → E) (f : E' → ZMod 2) (x : E),
      f2DerivIter dirs (fun z => f (Φ z)) x = f2DerivIter (fun i => Φ (dirs i)) f (Φ x) := by
  intro k dirs f x
  simpa using f2DerivIter_comp_affine Φ 0 dirs f x

lemma isDegLe_const {E : Type*} [AddCommGroup E] (d : ℕ) (c : ZMod 2) :
    IsDegLe d (fun _ : E => c) := by
  induction d with
  | zero => intro dirs x; simp [f2DerivIter, f2Deriv, zmod2_add_self]
  | succ d ih =>
      intro dirs x
      have h0 : f2DerivIter (fun i : Fin (d + 1) => dirs i.succ) (fun _ : E => c) = 0 :=
        funext fun y => ih (fun i => dirs i.succ) y
      change f2Deriv (dirs 0) (f2DerivIter (fun i : Fin (d + 1) => dirs i.succ) (fun _ : E => c)) x = 0
      rw [h0]; simp [f2Deriv]

lemma isDegLe_add {E : Type*} [AddCommGroup E] {d : ℕ} {f g : E → ZMod 2}
    (hf : IsDegLe d f) (hg : IsDegLe d g) : IsDegLe d (f + g) := fun dirs x => by
  rw [f2DerivIter_add, Pi.add_apply, hf dirs x, hg dirs x, add_zero]

lemma isDegLe_smul {E : Type*} [AddCommGroup E] {d : ℕ} (c : ZMod 2) {f : E → ZMod 2}
    (hf : IsDegLe d f) : IsDegLe d (fun x => c * f x) := fun dirs x => by
  rw [f2DerivIter_smul]; dsimp only; rw [hf dirs x, mul_zero]

lemma isDegLe_sum {E ι : Type*} [AddCommGroup E] {d : ℕ} (s : Finset ι)
    (F : ι → E → ZMod 2) (hF : ∀ i ∈ s, IsDegLe d (F i)) :
    IsDegLe d (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDegLe_const d (0 : ZMod 2)
  | @insert a t ha ih =>
      have hfun : (fun x => ∑ i ∈ insert a t, F i x) = F a + (fun x => ∑ i ∈ t, F i x) := by
        funext x; simp [Finset.sum_insert ha]
      rw [hfun]
      exact isDegLe_add (hF a (Finset.mem_insert_self a t))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma isDegLe_mono {E : Type*} [AddCommGroup E] {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {f : E → ZMod 2} (hf : IsDegLe d₁ f) : IsDegLe d₂ f := by
  induction hd with
  | refl => exact hf
  | @step m _ ih =>
      intro dirs x
      have h0 : f2DerivIter (fun i : Fin (m + 1) => dirs i.succ) f = 0 :=
        funext fun y => ih (fun i => dirs i.succ) y
      change f2Deriv (dirs 0) (f2DerivIter (fun i : Fin (m + 1) => dirs i.succ) f) x = 0
      rw [h0]; simp [f2Deriv]

lemma isDegLe_comp_affine {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E'] {d : ℕ}
    (Φ : E →ₗ[ZMod 2] E') (c : E') {f : E' → ZMod 2} (hf : IsDegLe d f) :
    IsDegLe d (fun z => f (Φ z + c)) := fun dirs x => by
  rw [f2DerivIter_comp_affine]; exact hf _ _

lemma isDegLe_comp_linear {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E'] {d : ℕ}
    (Φ : E →ₗ[ZMod 2] E') {f : E' → ZMod 2} (hf : IsDegLe d f) :
    IsDegLe d (fun z => f (Φ z)) := fun dirs x => by
  rw [f2DerivIter_comp_linear]; exact hf _ _

lemma isDegLe_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (d : ℕ) (hd : 1 ≤ d) (L : E →ₗ[ZMod 2] ZMod 2) : IsDegLe d L := by
  refine isDegLe_mono hd ?_
  intro dirs x
  change f2Deriv (dirs 0) (f2Deriv (dirs 1) L) x = 0
  have h1 : f2Deriv (dirs 1) L = fun _ => L (dirs 1) := by
    funext y; simp only [f2Deriv, map_add]
    calc L y + L (dirs 1) + L y = (L y + L y) + L (dirs 1) := by ring
      _ = L (dirs 1) := by rw [zmod2_add_self, zero_add]
  rw [h1, f2Deriv_const]; rfl

lemma isDegLe_deriv {E : Type*} [AddCommGroup E] {d : ℕ} {f : E → ZMod 2}
    (hf : IsDegLe (d + 1) f) (a : E) : IsDegLe d (f2Deriv a f) := by
  intro dirs x
  have hcomm : ∀ {k : ℕ} (ds : Fin k → E) (g : E → ZMod 2),
      f2DerivIter ds (f2Deriv a g) = f2Deriv a (f2DerivIter ds g) := by
    intro k ds g
    induction k with
    | zero => rfl
    | succ k ih =>
        simp only [f2DerivIter]
        rw [ih, f2Deriv_comm]
  rw [hcomm]
  let dirs' : Fin (d + 2) → E := Fin.cons a dirs
  have h := hf dirs' x
  simpa [f2DerivIter, dirs'] using h

lemma isDegLe_iff_deriv {E : Type*} [AddCommGroup E] {d : ℕ} {f : E → ZMod 2} :
    IsDegLe (d + 1) f ↔ ∀ a : E, IsDegLe d (f2Deriv a f) := by
  constructor
  · exact fun hf a => isDegLe_deriv hf a
  · intro h dirs x
    change f2Deriv (dirs 0) (f2DerivIter (fun i => dirs i.succ) f) x = 0
    have hcomm : ∀ {k : ℕ} (ds : Fin k → E) (a : E) (g : E → ZMod 2),
        f2Deriv a (f2DerivIter ds g) = f2DerivIter ds (f2Deriv a g) := by
      intro k ds a g
      induction k with
      | zero => rfl
      | succ k ih =>
          simp only [f2DerivIter]
          rw [f2Deriv_comm, ih]
    rw [hcomm]
    exact h (dirs 0) (fun i => dirs i.succ) x

lemma isDegLe_mul {E : Type*} [AddCommGroup E] :
    ∀ {d₁ d₂ : ℕ} {f g : E → ZMod 2},
      IsDegLe d₁ f → IsDegLe d₂ g → IsDegLe (d₁ + d₂) (fun x => f x * g x) := by
  intro d₁ d₂
  induction hsum : d₁ + d₂ using Nat.strong_induction_on generalizing d₁ d₂ with
  | ind s ih =>
      intro f g hf hg
      rcases d₁ with _ | d₁'
      · -- d₁ = 0: f is constant!
        have hfc : ∀ x, f x = f 0 := fun x => by
          have h0 := hf ![x] 0
          change f (0 + x) + f 0 = 0 at h0
          rw [zero_add] at h0
          calc f x = (f x + f 0) + f 0 := by
                calc f x = f x + (f 0 + f 0) := by rw [zmod2_add_self, add_zero]
                  _ = _ := by ring
            _ = f 0 := by rw [h0, zero_add]
        have heq : (fun x => f x * g x) = fun x => f 0 * g x := funext fun x => by rw [hfc x]
        rw [heq, ← hsum, zero_add]
        exact isDegLe_smul (f 0) hg
      · rcases d₂ with _ | d₂'
        · have hgc : ∀ x, g x = g 0 := fun x => by
            have h0 := hg ![x] 0
            change g (0 + x) + g 0 = 0 at h0
            rw [zero_add] at h0
            calc g x = (g x + g 0) + g 0 := by
                  calc g x = g x + (g 0 + g 0) := by rw [zmod2_add_self, add_zero]
                    _ = _ := by ring
              _ = g 0 := by rw [h0, zero_add]
          have heq : (fun x => f x * g x) = fun x => g 0 * f x :=
            funext fun x => by rw [hgc x, mul_comm]
          rw [heq, ← hsum, add_zero]
          exact isDegLe_smul (g 0) hf
        · have hrew : s = (d₁' + d₂' + 1) + 1 := by omega
          rw [hrew, isDegLe_iff_deriv]
          intro a
          have hfun : f2Deriv a (fun x => f x * g x) =
              (fun x => f2Deriv a f x * g (x + a)) + (fun x => f x * f2Deriv a g x) :=
            funext fun x => f2Deriv_mul a f g x
          rw [hfun]
          have hshift : IsDegLe (d₂' + 1) (fun x => g (x + a)) := fun dirs x => by
            have hsh : ∀ {k : ℕ} (ds : Fin k → E) (h : E → ZMod 2) (z : E),
                f2DerivIter ds (fun y => h (y + a)) z = f2DerivIter ds h (z + a) := by
              intro k ds h z
              induction k generalizing z with
              | zero => rfl
              | succ k ihk =>
                  simp only [f2DerivIter, f2Deriv, ihk]
                  have he : z + ds 0 + a = z + a + ds 0 := by abel
                  rw [he]
            rw [hsh]; exact hg dirs (x + a)
          have h1 : IsDegLe (d₁' + (d₂' + 1)) (fun x => f2Deriv a f x * g (x + a)) :=
            ih (d₁' + (d₂' + 1)) (by omega) rfl (isDegLe_deriv hf a) hshift
          have h2 : IsDegLe ((d₁' + 1) + d₂') (fun x => f x * f2Deriv a g x) :=
            ih ((d₁' + 1) + d₂') (by omega) rfl hf (isDegLe_deriv hg a)
          exact isDegLe_add (isDegLe_mono (by omega) h1) (isDegLe_mono (by omega) h2)

lemma polarForm_eq_zero_iff_affine {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) :
    (∀ x y, polarForm f x y = 0) ↔ ∃ (L : E →ₗ[ZMod 2] ZMod 2) (c : ZMod 2), ∀ x, f x = L x + c := by
  constructor
  · intro h0
    let L : E →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => f x + f 0
        map_add' := fun x y => by
          have h := h0 x y
          unfold polarForm at h
          calc f (x + y) + f 0
              = (f (x + y) + f x + f y + f 0) + (f x + f 0) + (f y + f 0) := by
                  calc f (x + y) + f 0
                      = f (x + y) + f 0 + (f x + f x) + (f y + f y) + (f 0 + f 0) := by
                          rw [zmod2_add_self, zmod2_add_self, zmod2_add_self, add_zero, add_zero, add_zero]
                    _ = _ := by ring
            _ = (f x + f 0) + (f y + f 0) := by rw [h, zero_add]
        map_smul' := fun c x => by
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · simp [zmod2_add_self]
          · simp }
    refine ⟨L, f 0, fun x => ?_⟩
    change f x = (f x + f 0) + f 0
    rw [add_assoc, zmod2_add_self, add_zero]
  · rintro ⟨L, c, hLc⟩ x y
    simp only [polarForm, hLc, map_add, map_zero, zero_add]
    calc L x + L y + c + (L x + c) + (L y + c) + c
        = (L x + L x) + (L y + L y) + (c + c) + (c + c) := by ring
      _ = 0 := by simp [zmod2_add_self]

lemma isDegLe_one_iff_affine {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) :
    IsDegLe 1 f ↔ ∃ (L : E →ₗ[ZMod 2] ZMod 2) (c : ZMod 2), ∀ x, f x = L x + c := by
  rw [← polarForm_eq_zero_iff_affine]
  constructor
  · intro hf x y
    have h := hf ![x, y] 0
    change f2Deriv x (f2Deriv y f) 0 = 0 at h
    rw [f2Deriv_two_eq, zero_add, zero_add] at h
    exact h
  · intro hpf dirs x
    change f2Deriv (dirs 0) (f2Deriv (dirs 1) f) x = 0
    rw [f2Deriv_two_eq]
    have h1 := hpf (x + dirs 0) (dirs 1)
    have h2 := hpf x (dirs 1)
    unfold polarForm at h1 h2
    calc f (x + dirs 0 + dirs 1) + f (x + dirs 0) + f (x + dirs 1) + f x
        = (f (x + dirs 0 + dirs 1) + f (x + dirs 0) + f (dirs 1) + f 0) +
          (f (x + dirs 1) + f x + f (dirs 1) + f 0) := by
            calc f (x + dirs 0 + dirs 1) + f (x + dirs 0) + f (x + dirs 1) + f x
                = f (x + dirs 0 + dirs 1) + f (x + dirs 0) + f (x + dirs 1) + f x +
                  (f (dirs 1) + f (dirs 1)) + (f 0 + f 0) := by
                    rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
              _ = _ := by ring
      _ = 0 := by rw [h1, h2, add_zero]

/-- Submodule of functions `V → 𝔽₂` of algebraic degree `≤ d`. -/
def degLeSubmodule {N : ℕ} (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (d : ℕ) :
    Submodule (ZMod 2) (V → ZMod 2) where
  carrier := { f | IsDegLe d f }
  zero_mem' := isDegLe_const d 0
  add_mem' hf hg := isDegLe_add hf hg
  smul_mem' c _ hf := isDegLe_smul c hf

/-- Quotient dimension of the wire span of `P` restricted to `V`, modulo degree `≤ d`. -/
noncomputable def degQuotDimOn {N m : ℕ} (P : MCProgram N m) (d : ℕ)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1)))

/-- Global quotient dimension of `P` modulo degree `≤ d`. -/
noncomputable def degQuotDim {N m : ℕ} (P : MCProgram N m) (d : ℕ) : ℕ :=
  Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) d)
          (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => P.wireZ2 i x.1)))

/-- `cubicSpanDim P := degQuotDim P 2` (exact dimension of wire span mod `deg ≤ 2`). -/
noncomputable abbrev cubicSpanDim {N m : ℕ} (P : MCProgram N m) : ℕ := degQuotDim P 2

lemma degQuotDimOn_top {N m : ℕ} (P : MCProgram N m) (d : ℕ) :
    degQuotDimOn P d ⊤ = degQuotDim P d := rfl

/-- Restriction map on degree quotients when `V₁ ≤ V`: proves both monotonicity and strict drop
for ANY linear combination of wires that drops to `IsDegLe d` on `V₁`! -/
lemma degQuotDimOn_le_of_le {N m : ℕ} (P : MCProgram N m) (d : ℕ)
    {V₁ V : Submodule (ZMod 2) (Fin N → ZMod 2)} (hle : V₁ ≤ V) :
    degQuotDimOn P d V₁ ≤ degQuotDimOn P d V := by
  let S_V := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (N + m) =>
      Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1))
  let S_V₁ := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (N + m) =>
      Submodule.Quotient.mk (p := degLeSubmodule V₁ d) (fun x : V₁ => P.wireZ2 i x.1))
  let res : (V → ZMod 2) →ₗ[ZMod 2] (V₁ → ZMod 2) :=
    { toFun := fun f x => f (Submodule.inclusion hle x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_le : degLeSubmodule V d ≤ (degLeSubmodule V₁ d).comap res := fun f hf =>
    isDegLe_comp_linear (Submodule.inclusion hle) hf
  let qmap : ((V → ZMod 2) ⧸ degLeSubmodule V d) →ₗ[ZMod 2]
      ((V₁ → ZMod 2) ⧸ degLeSubmodule V₁ d) :=
    Submodule.mapQ (degLeSubmodule V d) (degLeSubmodule V₁ d) res hres_le
  have hmap_eq : S_V.map qmap = S_V₁ := by
    dsimp only [S_V, S_V₁]
    rw [Submodule.map_span]
    congr 1; ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rfl
  change Module.finrank (ZMod 2) S_V₁ ≤ Module.finrank (ZMod 2) S_V
  rw [← hmap_eq]
  let φ : S_V →ₗ[ZMod 2] ((V₁ → ZMod 2) ⧸ degLeSubmodule V₁ d) := qmap.comp S_V.subtype
  have hrg : LinearMap.range φ = S_V.map qmap := by
    ext y; simp [φ, LinearMap.mem_range, Submodule.mem_map]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrg] at hrn
  omega

/-- **Generalized Strict Quotient-Dimension Drop:**
If ANY function `f : V → 𝔽₂` lies in `span{wireZ2 i|_V}` (modulo `deg ≤ d`), fails `IsDegLe d` on `V`,
and satisfies `IsDegLe d` on `V₁ ≤ V`, then `degQuotDimOn P d V₁ + 1 ≤ degQuotDimOn P d V`! -/
lemma degQuotDimOn_strict_drop_span {N m : ℕ} (P : MCProgram N m) (d : ℕ)
    {V₁ V : Submodule (ZMod 2) (Fin N → ZMod 2)} (hle : V₁ ≤ V)
    (f : V → ZMod 2)
    (hmem : Submodule.Quotient.mk (p := degLeSubmodule V d) f ∈
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin (N + m) =>
          Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1)))
    (hnot : ¬ IsDegLe d f)
    (hyes : IsDegLe d (fun x : V₁ => f (Submodule.inclusion hle x))) :
    degQuotDimOn P d V₁ + 1 ≤ degQuotDimOn P d V := by
  let S_V := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (N + m) =>
      Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1))
  let S_V₁ := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (N + m) =>
      Submodule.Quotient.mk (p := degLeSubmodule V₁ d) (fun x : V₁ => P.wireZ2 i x.1))
  let res : (V → ZMod 2) →ₗ[ZMod 2] (V₁ → ZMod 2) :=
    { toFun := fun g x => g (Submodule.inclusion hle x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_le : degLeSubmodule V d ≤ (degLeSubmodule V₁ d).comap res := fun g hg =>
    isDegLe_comp_linear (Submodule.inclusion hle) hg
  let qmap : ((V → ZMod 2) ⧸ degLeSubmodule V d) →ₗ[ZMod 2]
      ((V₁ → ZMod 2) ⧸ degLeSubmodule V₁ d) :=
    Submodule.mapQ (degLeSubmodule V d) (degLeSubmodule V₁ d) res hres_le
  have hmap_eq : S_V.map qmap = S_V₁ := by
    dsimp only [S_V, S_V₁]
    rw [Submodule.map_span]
    congr 1; ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rfl
  let φ : S_V →ₗ[ZMod 2] ((V₁ → ZMod 2) ⧸ degLeSubmodule V₁ d) := qmap.comp S_V.subtype
  have hrg : LinearMap.range φ = S_V₁ := by
    rw [← hmap_eq]; ext y; simp [φ, LinearMap.mem_range, Submodule.mem_map]
  let qf : S_V := ⟨Submodule.Quotient.mk (p := degLeSubmodule V d) f, hmem⟩
  have hqf_ne : qf ≠ 0 := by
    intro h0
    have hval : Submodule.Quotient.mk (p := degLeSubmodule V d) f = 0 := congrArg Subtype.val h0
    rw [Submodule.Quotient.mk_eq_zero] at hval
    exact hnot hval
  have hqf_ker : qf ∈ LinearMap.ker φ := by
    change qmap (Submodule.Quotient.mk (p := degLeSubmodule V d) f) = 0
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hyes
  have hker_pos : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := by
    have hne_bot : LinearMap.ker φ ≠ ⊥ := by
      intro hbot; rw [hbot] at hqf_ker; exact hqf_ne hqf_ker
    have h0 : Module.finrank (ZMod 2) (LinearMap.ker φ) ≠ 0 := fun hz =>
      hne_bot (Submodule.finrank_eq_zero.mp hz)
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrg] at hrn
  change Module.finrank (ZMod 2) S_V₁ + 1 ≤ Module.finrank (ZMod 2) S_V
  omega

end CoreInfra

/-! ## Section 2: Sharp Square Polarized Extraction (`c = n - ⌊√h⌋`), Universal Separable-Rank Bridge, & Coupled / General-Projection Advances -/

section SharpExtractionAndCoupled

/-- Dual-Free Rank-Nullity Split over EVERY field `K`. -/
theorem polarized_rank_nullity_split {K : Type*} [Field K] {n : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K)) :
    ∃ (V_A V_B : Submodule K (Matrix (Fin n) (Fin n) K))
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K),
      finrank K V_A + finrank K V_B = finrank K V ∧
      (∀ A ∈ V_A, (A, (0 : Matrix (Fin n) (Fin n) K)) ∈ V) ∧
      (∀ B ∈ V_B, (Λ B, B) ∈ V) := by
  let φ₂ : V →ₗ[K] Matrix (Fin n) (Fin n) K :=
    (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)).comp V.subtype
  let V_B : Submodule K (Matrix (Fin n) (Fin n) K) := LinearMap.range φ₂
  let V_A : Submodule K (Matrix (Fin n) (Fin n) K) :=
    V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))
  let eKer : V_A ≃ₗ[K] LinearMap.ker φ₂ :=
    { toFun := fun A => ⟨⟨(A.1, 0), A.2⟩, rfl⟩
      invFun := fun x => ⟨x.1.1.1, by
        change (x.1.1.1, (0 : Matrix (Fin n) (Fin n) K)) ∈ V
        have h0 : x.1.1.2 = 0 := x.2
        have hx : (x.1.1.1, x.1.1.2) ∈ V := x.1.2
        rwa [h0] at hx⟩
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (Prod.ext rfl (add_zero _).symm))
      map_smul' := fun c _ => Subtype.ext (Subtype.ext (Prod.ext rfl (smul_zero c).symm))
      left_inv := fun _ => rfl
      right_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · rfl
        · exact x.2.symm }
  have hsum : finrank K V_A + finrank K V_B = finrank K V := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ₂
    rw [← eKer.finrank_eq] at hrn
    change finrank K V_B + finrank K V_A = finrank K V at hrn
    omega
  have hφ₂_surj : Function.Surjective φ₂.rangeRestrict := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  obtain ⟨secB, hsecB⟩ := LinearMap.exists_rightInverse_of_surjective φ₂.rangeRestrict
    (LinearMap.range_eq_top.mpr hφ₂_surj)
  let Λsub : V_B →ₗ[K] Matrix (Fin n) (Fin n) K :=
    (LinearMap.fst K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)).comp
      (V.subtype.comp secB)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl V_B
  let Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    Λsub.comp (Submodule.projectionOnto V_B C hC)
  refine ⟨V_A, V_B, Λ, hsum, fun A hA => hA, fun B hB => ?_⟩
  have hproj : Submodule.projectionOnto V_B C hC B = ⟨B, hB⟩ :=
    Submodule.projectionOnto_apply_left hC ⟨B, hB⟩
  have hΛB : Λ B = (secB ⟨B, hB⟩).1.1 := by
    change Λsub (Submodule.projectionOnto V_B C hC B) = (secB ⟨B, hB⟩).1.1
    rw [hproj]; rfl
  have hsec_snd : (secB ⟨B, hB⟩).1.2 = B := by
    have h := LinearMap.congr_fun hsecB ⟨B, hB⟩
    exact congrArg Subtype.val h
  have hmem : ((secB ⟨B, hB⟩).1.1, (secB ⟨B, hB⟩).1.2) ∈ V := (secB ⟨B, hB⟩).2
  rwa [← hΛB, hsec_snd] at hmem

/-- Row-filtration submodules `F r = {A ∈ W | ∀ i < r, A i = 0}` for `W ≤ Mat_{n × d}(K)`. -/
def rowFiltSub {K : Type*} [Field K] {n d : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin d) K)) (r : ℕ) :
    Submodule K (Matrix (Fin n) (Fin d) K) where
  carrier := { A | A ∈ W ∧ ∀ i : Fin n, i.1 < r → A i = 0 }
  zero_mem' := ⟨W.zero_mem, fun _ _ => rfl⟩
  add_mem' h1 h2 := ⟨W.add_mem h1.1 h2.1, fun i hi => by
    funext j; simp [Matrix.add_apply, h1.2 i hi, h2.2 i hi]⟩
  smul_mem' c _ h := ⟨W.smul_mem c h.1, fun i hi => by
    funext j; simp [Matrix.smul_apply, h.2 i hi]⟩

def rowFiltRowMap {K : Type*} [Field K] {n d : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin d) K)) (i : Fin n) :
    rowFiltSub W i.1 →ₗ[K] (Fin d → K) where
  toFun A := A.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rowFiltPivotSpace {K : Type*} [Field K] {n d : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin d) K)) (i : Fin n) :
    Submodule K (Fin d → K) :=
  LinearMap.range (rowFiltRowMap W i)

def rowFiltEvalT {K : Type*} [Field K] {n d k : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin d) K))
    (T : Matrix (Fin d) (Fin k) K) (i : Fin n) :
    rowFiltPivotSpace W i →ₗ[K] (Fin k → K) where
  toFun v r := dotProduct v.1 (fun j => T j r)
  map_add' _ _ := by funext r; exact add_dotProduct _ _ _
  map_smul' c v := by
    funext r
    change dotProduct (c • v.1) (fun j => T j r) = c * dotProduct v.1 (fun j => T j r)
    rw [smul_dotProduct, smul_eq_mul]

lemma sum_finrank_rowFiltPivotSpace {K : Type*} [Field K] {n d : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin d) K)) :
    ∑ i : Fin n, finrank K (rowFiltPivotSpace W i) = finrank K W := by
  have hF_step : ∀ r : ℕ, (hr : r < n) →
      finrank K (rowFiltPivotSpace W ⟨r, hr⟩) + finrank K (rowFiltSub W (r + 1)) =
        finrank K (rowFiltSub W r) := by
    intro r hr
    let i : Fin n := ⟨r, hr⟩
    let eKer : LinearMap.ker (rowFiltRowMap W i) ≃ₗ[K] rowFiltSub W (r + 1) :=
      { toFun := fun A => ⟨A.1.1, A.1.2.1, fun j hj => by
          by_cases hlt : j.1 < r
          · exact A.1.2.2 j hlt
          · have hji : j = i := Fin.ext (by change j.1 = r; omega)
            subst hji; exact A.2⟩
        invFun := fun A => ⟨⟨A.1, A.2.1, fun j hj => A.2.2 j (Nat.lt_succ_of_lt hj)⟩,
          A.2.2 i (show i.1 < r + 1 by change r < r + 1; omega)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker (rowFiltRowMap W i)
    rwa [eKer.finrank_eq] at hrn
  have hF0 : finrank K (rowFiltSub W 0) = finrank K W := by
    have heq : rowFiltSub W 0 = W := by
      ext A; change (A ∈ W ∧ ∀ i : Fin n, i.1 < 0 → A i = 0) ↔ A ∈ W
      exact ⟨fun h => h.1, fun h => ⟨h, fun _ hi => by omega⟩⟩
    rw [heq]
  have hFn : finrank K (rowFiltSub W n) = 0 := by
    have heq : rowFiltSub W n = ⊥ := by
      ext A; change (A ∈ W ∧ ∀ i : Fin n, i.1 < n → A i = 0) ↔ A = 0
      constructor
      · intro h; ext i j; exact congrFun (h.2 i i.isLt) j
      · intro h; subst h; exact ⟨W.zero_mem, fun _ _ => rfl⟩
    rw [heq, finrank_bot]
  have htel : ∀ r : ℕ, r ≤ n →
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), finrank K (rowFiltPivotSpace W i)) +
        finrank K (rowFiltSub W r) = finrank K W := by
    intro r; induction r with
    | zero => intro _; simp [hF0]
    | succ r ih =>
        intro hr
        have hfilt : Finset.univ.filter (fun i : Fin n => i.1 < r + 1) =
            insert ⟨r, by omega⟩ (Finset.univ.filter (fun i : Fin n => i.1 < r)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h; by_cases hlt : i.1 < r
            · exact Or.inr hlt
            · exact Or.inl (Fin.ext (by change i.1 = r; omega))
          · rintro (rfl | hlt)
            · change r < r + 1; omega
            · omega
        have hnot : (⟨r, by omega⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.1 < r) := by simp
        rw [hfilt, Finset.sum_insert hnot]
        have h1 := ih (by omega)
        have h2 := hF_step r (by omega)
        omega
  have h := htel n (le_refl n)
  have hall : Finset.univ.filter (fun i : Fin n => i.1 < n) = Finset.univ := by ext i; simp
  rw [hall, hFn, add_zero] at h; exact h

lemma row_filtration_backsub_of_good_T {K : Type*} [Field K] {n d k p : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin d) K))
    (T : Matrix (Fin d) (Fin k) K)
    (goodSet : Finset (Fin n))
    (hgood : ∀ i ∈ goodSet, Function.Surjective (rowFiltEvalT W T i))
    (hcard : p ≤ goodSet.card) :
    ∃ (P : Matrix (Fin p) (Fin n) K)
      (Φ : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin d) K),
      (∀ X, Φ X ∈ W) ∧ (∀ X, P * Φ X * T = X) := by
  classical
  let emb : Fin goodSet.card ↪o Fin n := goodSet.orderEmbOfFin rfl
  let idx : Fin p → Fin n := fun a => emb ⟨a.1, lt_of_lt_of_le a.isLt hcard⟩
  have hidx_mono : ∀ {a₁ a₂ : Fin p}, a₁.1 < a₂.1 → (idx a₁).1 < (idx a₂).1 := fun h =>
    emb.strictMono (by exact h)
  have hidx_good : ∀ a : Fin p, Function.Surjective (rowFiltEvalT W T (idx a)) := fun a =>
    hgood (idx a) (goodSet.orderEmbOfFin_mem rfl ⟨a.1, lt_of_lt_of_le a.isLt hcard⟩)
  let Pmat : Matrix (Fin p) (Fin n) K := Matrix.of fun a j => if j = idx a then 1 else 0
  let ψ : ∀ a : Fin p, rowFiltSub W (idx a).1 →ₗ[K] (Fin k → K) := fun a =>
    { toFun := fun A r => dotProduct (A.1 (idx a)) (fun j => T j r)
      map_add' := fun _ _ => by funext r; exact add_dotProduct _ _ _
      map_smul' := fun c A => by
        funext r
        change dotProduct (c • A.1 (idx a)) (fun j => T j r) =
          c * dotProduct (A.1 (idx a)) (fun j => T j r)
        rw [smul_dotProduct, smul_eq_mul] }
  have hψ_surj : ∀ a : Fin p, Function.Surjective (ψ a) := by
    intro a y; obtain ⟨⟨v, hv⟩, hvy⟩ := hidx_good a y; rcases hv with ⟨A, rfl⟩; exact ⟨A, hvy⟩
  have hex_sec : ∀ a : Fin p, ∃ sec : (Fin k → K) →ₗ[K] rowFiltSub W (idx a).1,
      ∀ y, ψ a (sec y) = y := fun a => by
    obtain ⟨sec, hsec⟩ := LinearMap.exists_rightInverse_of_surjective (ψ a)
      (LinearMap.range_eq_top.mpr (hψ_surj a))
    exact ⟨sec, fun y => LinearMap.congr_fun hsec y⟩
  choose sec hsec using hex_sec
  have hex_build : ∀ (r : ℕ), r ≤ p →
      ∃ build : Matrix (Fin p) (Fin k) K →ₗ[K] W,
        ∀ (X : Matrix (Fin p) (Fin k) K) (a : Fin p), a.1 < r → ∀ j : Fin k,
          dotProduct ((build X).1 (idx a)) (fun c => T c j) = X a j := by
    intro r; induction r with
    | zero => exact fun _ => ⟨0, fun _ _ ha => by omega⟩
    | succ r ih =>
        intro hr
        obtain ⟨prev, hprev⟩ := ih (by omega)
        let a_cur : Fin p := ⟨r, by omega⟩
        let resid : Matrix (Fin p) (Fin k) K →ₗ[K] (Fin k → K) :=
          { toFun := fun X j => X a_cur j - dotProduct ((prev X).1 (idx a_cur)) (fun c => T c j)
            map_add' := fun X₁ X₂ => by
              funext j
              have hrow : (prev (X₁ + X₂)).1 (idx a_cur) =
                  (prev X₁).1 (idx a_cur) + (prev X₂).1 (idx a_cur) := by rw [map_add]; rfl
              change (X₁ a_cur j + X₂ a_cur j) -
                  dotProduct ((prev (X₁ + X₂)).1 (idx a_cur)) (fun c => T c j) =
                (X₁ a_cur j - dotProduct ((prev X₁).1 (idx a_cur)) (fun c => T c j)) +
                (X₂ a_cur j - dotProduct ((prev X₂).1 (idx a_cur)) (fun c => T c j))
              rw [hrow, add_dotProduct]; ring
            map_smul' := fun s X => by
              funext j
              have hrow : (prev (s • X)).1 (idx a_cur) = s • (prev X).1 (idx a_cur) := by
                rw [map_smul]; rfl
              change s * X a_cur j - dotProduct ((prev (s • X)).1 (idx a_cur)) (fun c => T c j) =
                s * (X a_cur j - dotProduct ((prev X).1 (idx a_cur)) (fun c => T c j))
              rw [hrow, smul_dotProduct, smul_eq_mul]; ring }
        let liftF : rowFiltSub W (idx a_cur).1 →ₗ[K] W :=
          { toFun := fun A => ⟨A.1, A.2.1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        refine ⟨prev + liftF.comp ((sec a_cur).comp resid), fun X a ha j => ?_⟩
        set stepA : rowFiltSub W (idx a_cur).1 := sec a_cur (resid X)
        have hrow_add : ((prev + liftF.comp ((sec a_cur).comp resid)) X).1 (idx a) =
            (prev X).1 (idx a) + stepA.1 (idx a) := rfl
        rw [hrow_add, add_dotProduct]
        by_cases hlt : a.1 < r
        · have hzero : stepA.1 (idx a) = 0 := stepA.2.2 (idx a) (hidx_mono hlt)
          rw [hzero, zero_dotProduct, add_zero]; exact hprev X a hlt j
        · have ha_eq : a = a_cur := Fin.ext (by change a.1 = r; omega)
          subst ha_eq
          have hhit : dotProduct (stepA.1 (idx a_cur)) (fun c => T c j) = resid X j :=
            congrFun (hsec a_cur (resid X)) j
          rw [hhit]
          change dotProduct ((prev X).1 (idx a_cur)) (fun c => T c j) +
            (X a_cur j - dotProduct ((prev X).1 (idx a_cur)) (fun c => T c j)) = X a_cur j
          ring
  obtain ⟨buildP, hbuildP⟩ := hex_build p (le_refl p)
  let Φ : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin d) K := W.subtype.comp buildP
  refine ⟨Pmat, Φ, fun X => (buildP X).2, fun X => ?_⟩
  ext a j; rw [Matrix.mul_apply]
  have hPA : ∀ c : Fin d, (Pmat * Φ X) a c = (Φ X) (idx a) c := fun c => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (idx a)]
    · simp [Pmat]
    · intro r _ hne; simp [Pmat, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hPA]; exact hbuildP X a a.isLt j

lemma nat_add_one_le_two_pow : ∀ r : ℕ, r + 1 ≤ 2 ^ r
  | 0 => by simp
  | r + 1 => by
      have ih := nat_add_one_le_two_pow r
      have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
      omega

lemma finfield_line_proj_weight_ineq {Q k s m : ℕ}
    (hQ : 2 ≤ Q) (hkm : k ≤ m) (hks : k ≤ s) (hsm : s ≤ m + 1) :
    (m - k + 2) * (Q ^ s - 1) ≤ (s + 1 - k) * (Q ^ (m + 1) - 1) := by
  let r : ℕ := m + 1 - s
  let a : ℕ := s + 1 - k
  have ha_pos : 1 ≤ a := by dsimp only [a]; omega
  have hmk : m - k + 2 = r + a := by dsimp only [r, a]; omega
  have hsr : s + r = m + 1 := by dsimp only [r]; omega
  have hQ_pos : 1 ≤ Q := by omega
  have hQr_ge : r + 1 ≤ Q ^ r :=
    le_trans (nat_add_one_le_two_pow r) (Nat.pow_le_pow_left hQ r)
  have hra_le : r + a ≤ a * Q ^ r := by
    have h1 : r ≤ a * r := Nat.le_mul_of_pos_left r ha_pos
    have h2 : r + a ≤ a * (r + 1) := by rw [mul_add, mul_one]; omega
    exact le_trans h2 (Nat.mul_le_mul_left a hQr_ge)
  have hQr_sub : Q ^ r * (Q ^ s - 1) ≤ Q ^ (m + 1) - 1 := by
    have hQs_pos : 1 ≤ Q ^ s := Nat.one_le_pow s Q hQ_pos
    have hprod : Q ^ r * (Q ^ s - 1) + Q ^ r = Q ^ (m + 1) := by
      calc Q ^ r * (Q ^ s - 1) + Q ^ r
          = Q ^ r * ((Q ^ s - 1) + 1) := by rw [mul_add, mul_one]
        _ = Q ^ r * Q ^ s := by rw [Nat.sub_add_cancel hQs_pos]
        _ = Q ^ (r + s) := (pow_add Q r s).symm
        _ = Q ^ (m + 1) := by rw [add_comm, hsr]
    omega
  rw [hmk]
  calc (r + a) * (Q ^ s - 1)
      ≤ (a * Q ^ r) * (Q ^ s - 1) := Nat.mul_le_mul_right _ hra_le
    _ = a * (Q ^ r * (Q ^ s - 1)) := by ring
    _ ≤ a * (Q ^ (m + 1) - 1) := Nat.mul_le_mul_left a hQr_sub

lemma exists_notMem_finset_proper_submodules {K E ι : Type*} [Field K] [Infinite K]
    [AddCommGroup E] [Module K E]
    (J : Finset ι) (S : ι → Submodule K E) (hproper : ∀ i ∈ J, S i ≠ ⊤) :
    ∃ v : E, ∀ i ∈ J, v ∉ S i := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨0, fun _ hi => absurd hi (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
      obtain ⟨u, hu⟩ := ih fun i hi => hproper i (Finset.mem_insert_of_mem hi)
      by_cases hua : u ∉ S a
      · exact ⟨u, fun i hi => by
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact hua
          · exact hu i his⟩
      · push Not at hua
        have hex_w : ∃ w : E, w ∉ S a := by
          by_contra hall; push Not at hall
          exact hproper a (Finset.mem_insert_self a s) (Submodule.eq_top_iff'.mpr hall)
        obtain ⟨w, hw⟩ := hex_w
        have huniq : ∀ i ∈ s, ∀ t₁ t₂ : K, u + t₁ • w ∈ S i → u + t₂ • w ∈ S i → t₁ = t₂ := by
          intro i hi t₁ t₂ h1 h2
          by_contra hne
          have hsub : (t₁ - t₂) • w ∈ S i := by
            have hd := (S i).sub_mem h1 h2
            have heq : (u + t₁ • w) - (u + t₂ • w) = (t₁ - t₂) • w := by rw [sub_smul]; abel
            rwa [heq] at hd
          have hw_in : w ∈ S i := by
            have hne0 : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
            have hsm := (S i).smul_mem (t₁ - t₂)⁻¹ hsub
            rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at hsm
          have hu_in : u ∈ S i := by
            have hd := (S i).sub_mem h1 ((S i).smul_mem t₁ hw_in)
            simpa using hd
          exact hu i hi hu_in
        let bad : Finset K := insert (0 : K) (s.image fun i =>
          if h : ∃ t : K, u + t • w ∈ S i then Classical.choose h else 0)
        obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
        refine ⟨u + t • w, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · intro hmem
          have ht0 : t ≠ 0 := fun h0 => ht (Finset.mem_insert.mpr (Or.inl h0))
          have htw : t • w ∈ S i := by
            have hd := (S i).sub_mem hmem hua; simpa using hd
          have hw_in : w ∈ S i := by
            have hsm := (S i).smul_mem t⁻¹ htw
            rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at hsm
          exact hw hw_in
        · intro hmem
          have hex_t : ∃ t' : K, u + t' • w ∈ S i := ⟨t, hmem⟩
          let t₀ : K := Classical.choose hex_t
          have ht₀ : u + t₀ • w ∈ S i := Classical.choose_spec hex_t
          have heq : t = t₀ := huniq i his t t₀ hmem ht₀
          apply ht
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, his, ?_⟩)
          simp only [hex_t, ↓reduceDIte]; exact heq.symm

lemma exists_linMap_dim_pred_weight_step {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {n k m : ℕ}
    (hkm : k ≤ m) (hE : finrank K E = m + 1)
    (S : Fin n → Submodule K E) :
    ∃ π : E →ₗ[K] (Fin m → K),
      (m - k + 1) * (∑ i : Fin n, (finrank K (S i) + 1 - k)) ≤
        (m - k + 2) * (∑ i : Fin n, (finrank K ((S i).map π) + 1 - k)) := by
  classical
  have hproj_of_ne : ∀ (v : E), v ≠ 0 →
      ∃ π : E →ₗ[K] (Fin m → K),
        ∀ i : Fin n,
          (finrank K ((S i).map π) + 1 - k) +
            (if v ∈ S i ∧ k ≤ finrank K (S i) then 1 else 0) =
            finrank K (S i) + 1 - k := by
    intro v hv
    let Lv : Submodule K E := Submodule.span K {v}
    have hLv_dim : finrank K Lv = 1 := finrank_span_singleton hv
    have hQ_dim : finrank K (E ⧸ Lv) = m := by
      have hq := Submodule.finrank_quotient_add_finrank Lv; omega
    let eQ : (E ⧸ Lv) ≃ₗ[K] (Fin m → K) := finEquivOfFinrankEq hQ_dim
    let π : E →ₗ[K] (Fin m → K) := eQ.toLinearMap.comp Lv.mkQ
    refine ⟨π, fun i => ?_⟩
    have hmap_dim : finrank K ((S i).map π) = finrank K ((S i).map Lv.mkQ) := by
      dsimp only [π]; rw [Submodule.map_comp]; exact eQ.finrank_map_eq ((S i).map Lv.mkQ)
    let φ : S i →ₗ[K] (E ⧸ Lv) := Lv.mkQ.comp (S i).subtype
    have hrg : LinearMap.range φ = (S i).map Lv.mkQ := by
      ext y; simp [φ, LinearMap.mem_range, Submodule.mem_map]
    let eKer : LinearMap.ker φ ≃ₗ[K] ↥(S i ⊓ Lv) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, (Submodule.Quotient.mk_eq_zero Lv).mp x.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, (Submodule.Quotient.mk_eq_zero Lv).mpr x.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrg, eKer.finrank_eq] at hrn
    by_cases hvS : v ∈ S i
    · have hinf : S i ⊓ Lv = Lv :=
        inf_eq_right.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvS))
      have hdim_sub : finrank K ((S i).map π) + 1 = finrank K (S i) := by
        rw [hmap_dim]; rw [hinf, hLv_dim] at hrn; exact hrn
      by_cases hks : k ≤ finrank K (S i)
      · simp only [hvS, hks, and_self, ↓reduceIte]; omega
      · simp only [hvS, hks, and_false, ↓reduceIte]; omega
    · have hinf : S i ⊓ Lv = ⊥ := by
        rw [eq_bot_iff]; rintro x ⟨hxS, hxLv⟩
        change x ∈ Submodule.span K {v} at hxLv
        rw [Submodule.mem_span_singleton] at hxLv; rcases hxLv with ⟨c, rfl⟩
        by_cases hc : c = 0
        · simp [hc]
        · have hv_in : v ∈ S i := by
            have hsm := (S i).smul_mem c⁻¹ hxS
            rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsm
          exact absurd hv_in hvS
      have hdim_eq : finrank K ((S i).map π) = finrank K (S i) := by
        rw [hmap_dim]; rw [hinf, finrank_bot, add_zero] at hrn; exact hrn
      simp only [hvS, false_and, ↓reduceIte, hdim_eq, add_zero]
  by_cases hfin : Finite K
  · have : Fintype K := Fintype.ofFinite K
    let eE : E ≃ₗ[K] (Fin (m + 1) → K) := finEquivOfFinrankEq hE
    have : Fintype E := Fintype.ofEquiv (Fin (m + 1) → K) eE.symm.toEquiv
    let Q : ℕ := Fintype.card K
    have hQ_ge2 : 2 ≤ Q := Fintype.one_lt_card
    have hcardE : Fintype.card E = Q ^ (m + 1) := by
      simpa [Q, hE] using Module.card_eq_pow_finrank (K := K) (V := E)
    let Ω : Finset E := Finset.univ.filter (· ≠ 0)
    have hΩ_card : Ω.card = Q ^ (m + 1) - 1 := by
      have h0 : (0 : E) ∈ (Finset.univ : Finset E) := Finset.mem_univ 0
      have hfilt : Ω = Finset.univ.erase 0 := by ext v; simp [Ω]
      rw [hfilt, Finset.card_erase_of_mem h0, Finset.card_univ, hcardE]
    have hΩ_pos : 0 < Ω.card := by
      rw [hΩ_card]
      have hpow : 2 ≤ Q ^ (m + 1) :=
        le_trans hQ_ge2 (by simpa using Nat.pow_le_pow_right (by omega : 0 < Q) (by omega : 1 ≤ m + 1))
      omega
    let πOf : ∀ v : E, E →ₗ[K] (Fin m → K) := fun v =>
      if hv : v ≠ 0 then Classical.choose (hproj_of_ne v hv) else 0
    have hπOf : ∀ v ∈ Ω, ∀ i : Fin n,
        (finrank K ((S i).map (πOf v)) + 1 - k) +
          (if v ∈ S i ∧ k ≤ finrank K (S i) then 1 else 0) =
          finrank K (S i) + 1 - k := by
      intro v hv i
      have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
      have hπ_eq : πOf v = Classical.choose (hproj_of_ne v hv0) := by dsimp only [πOf]; split_ifs; rfl
      rw [hπ_eq]; exact Classical.choose_spec (hproj_of_ne v hv0) i
    have hrow_avg : ∀ i : Fin n,
        (m - k + 1) * (finrank K (S i) + 1 - k) * Ω.card ≤
          (m - k + 2) * ∑ v ∈ Ω, (finrank K ((S i).map (πOf v)) + 1 - k) := by
      intro i
      by_cases hks : k ≤ finrank K (S i)
      · have hsm : finrank K (S i) ≤ m + 1 := by have h1 := Submodule.finrank_le (S i); omega
        have hdrop_card : (Ω.filter fun v => v ∈ S i).card = Q ^ finrank K (S i) - 1 := by
          have hfilt : Ω.filter (fun v => v ∈ S i) =
              (Finset.univ.filter fun v : E => v ∈ S i).erase 0 := by ext v; simp [Ω, and_comm]
          have h0 : (0 : E) ∈ Finset.univ.filter (fun v : E => v ∈ S i) := by simp
          rw [hfilt, Finset.card_erase_of_mem h0, ← Fintype.card_subtype]
          simpa [Q] using congrArg (· - 1) (Module.card_eq_pow_finrank (K := K) (V := S i))
        have hsum_id :
            (∑ v ∈ Ω, (finrank K ((S i).map (πOf v)) + 1 - k)) + (Q ^ finrank K (S i) - 1) =
              (finrank K (S i) + 1 - k) * Ω.card := by
          rw [← hdrop_card]
          have h1 : (Ω.filter fun v => v ∈ S i).card =
              ∑ v ∈ Ω, (if v ∈ S i ∧ k ≤ finrank K (S i) then 1 else 0) := by
            rw [Finset.card_filter]; refine Finset.sum_congr rfl fun v _ => by simp [hks]
          rw [h1, ← Finset.sum_add_distrib]
          calc ∑ v ∈ Ω, ((finrank K ((S i).map (πOf v)) + 1 - k) +
                (if v ∈ S i ∧ k ≤ finrank K (S i) then 1 else 0))
              = ∑ _v ∈ Ω, (finrank K (S i) + 1 - k) := Finset.sum_congr rfl fun v hv => hπOf v hv i
            _ = (finrank K (S i) + 1 - k) * Ω.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hineq := finfield_line_proj_weight_ineq hQ_ge2 hkm hks hsm
        rw [← hΩ_card] at hineq
        have hmul := congrArg (fun x => (m - k + 2) * x) hsum_id
        rw [mul_add] at hmul
        have hsplit : (m - k + 2) * ((finrank K (S i) + 1 - k) * Ω.card) =
            (m - k + 1) * (finrank K (S i) + 1 - k) * Ω.card +
              (finrank K (S i) + 1 - k) * Ω.card := by ring
        omega
      · have hw0 : finrank K (S i) + 1 - k = 0 := by omega
        rw [hw0, mul_zero, zero_mul]; exact Nat.zero_le _
    have htot_avg :
        (m - k + 1) * (∑ i : Fin n, (finrank K (S i) + 1 - k)) * Ω.card ≤
          ∑ v ∈ Ω, (m - k + 2) * (∑ i : Fin n, (finrank K ((S i).map (πOf v)) + 1 - k)) := by
      calc (m - k + 1) * (∑ i : Fin n, (finrank K (S i) + 1 - k)) * Ω.card
          = ∑ i : Fin n, (m - k + 1) * (finrank K (S i) + 1 - k) * Ω.card := by
              rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ ∑ i : Fin n, (m - k + 2) * ∑ v ∈ Ω, (finrank K ((S i).map (πOf v)) + 1 - k) :=
              Finset.sum_le_sum fun i _ => hrow_avg i
        _ = (m - k + 2) * ∑ i : Fin n, ∑ v ∈ Ω, (finrank K ((S i).map (πOf v)) + 1 - k) := by
              rw [← Finset.mul_sum]
        _ = (m - k + 2) * ∑ v ∈ Ω, ∑ i : Fin n, (finrank K ((S i).map (πOf v)) + 1 - k) := by
              rw [Finset.sum_comm]
        _ = ∑ v ∈ Ω, (m - k + 2) * ∑ i : Fin n, (finrank K ((S i).map (πOf v)) + 1 - k) := by
              rw [Finset.mul_sum]
    have hex_v : ∃ v ∈ Ω,
        (m - k + 1) * (∑ i : Fin n, (finrank K (S i) + 1 - k)) ≤
          (m - k + 2) * (∑ i : Fin n, (finrank K ((S i).map (πOf v)) + 1 - k)) := by
      by_contra hall; push Not at hall
      have hsum_lt :
          ∑ v ∈ Ω, (m - k + 2) * (∑ i : Fin n, (finrank K ((S i).map (πOf v)) + 1 - k)) <
            ∑ _v ∈ Ω, (m - k + 1) * (∑ i : Fin n, (finrank K (S i) + 1 - k)) :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hΩ_pos) hall
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at hsum_lt; omega
    obtain ⟨v, _, hv⟩ := hex_v; exact ⟨πOf v, hv⟩
  · have : Infinite K := not_finite_iff_infinite.mp hfin
    let J : Finset (Option (Fin n)) :=
      insert none ((Finset.univ.filter fun i : Fin n => S i ≠ ⊤).image some)
    let Sext : Option (Fin n) → Submodule K E
      | none => ⊥
      | some i => S i
    have hproper : ∀ o ∈ J, Sext o ≠ ⊤ := by
      intro o ho; rcases Finset.mem_insert.mp ho with rfl | himg
      · intro htop
        have h0 : finrank K E = 0 := by rw [← finrank_top (R := K) (M := E), ← htop, finrank_bot]
        omega
      · rcases Finset.mem_image.mp himg with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2
    obtain ⟨v, hv_not⟩ := exists_notMem_finset_proper_submodules J Sext hproper
    have hv0 : v ≠ 0 := fun h0 => hv_not none (Finset.mem_insert_self none _) (by simp [Sext, h0])
    obtain ⟨π, hπ⟩ := hproj_of_ne v hv0
    refine ⟨π, ?_⟩
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases htop : S i = ⊤
    · have hdimS : finrank K (S i) = m + 1 := by rw [htop, finrank_top, hE]
      have hhi := hπ i
      have hv_in : v ∈ S i := by rw [htop]; trivial
      have hcond : v ∈ S i ∧ k ≤ finrank K (S i) := ⟨hv_in, by omega⟩
      have hite : (if v ∈ S i ∧ k ≤ finrank K (S i) then 1 else 0) = 1 :=
        ite_eq_left_iff.mpr fun h => absurd hcond h
      rw [hite, hdimS] at hhi; rw [hdimS]
      have hLHS : m + 1 + 1 - k = m - k + 2 := by omega
      have hRHS : finrank K ((S i).map π) + 1 - k = m - k + 1 := by omega
      rw [hLHS, hRHS, mul_comm]
    · have hv_out : v ∉ S i :=
        hv_not (some i) (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, htop⟩, rfl⟩))
      have hhi := hπ i
      simp only [hv_out, false_and, ↓reduceIte, add_zero] at hhi
      rw [hhi]; exact Nat.mul_le_mul_right _ (by omega)

lemma exists_linMap_to_fin_k_weight {K : Type*} [Field K] {n k : ℕ} :
    ∀ (r : ℕ) (S : Fin n → Submodule K (Fin (k + r) → K)),
      ∃ π : (Fin (k + r) → K) →ₗ[K] (Fin k → K),
        ∑ i : Fin n, (finrank K (S i) + 1 - k) ≤
          (r + 1) * ∑ i : Fin n, (finrank K ((S i).map π) + 1 - k) := by
  intro r; induction r with
  | zero =>
      intro S; refine ⟨LinearMap.id, ?_⟩
      rw [zero_add, one_mul]
      exact le_of_eq (Finset.sum_congr rfl fun i _ => by rw [Submodule.map_id]; rfl)
  | succ r ih =>
      intro S
      have hE' : finrank K (Fin (k + (r + 1)) → K) = (k + r) + 1 := by
        rw [Module.finrank_fin_fun]; omega
      obtain ⟨π₁, hπ₁⟩ := exists_linMap_dim_pred_weight_step (by omega : k ≤ k + r) hE' S
      obtain ⟨π₂, hπ₂⟩ := ih (fun i => (S i).map π₁)
      refine ⟨π₂.comp π₁, ?_⟩
      have hπ₂' : ∑ i : Fin n, (finrank K ((S i).map π₁) + 1 - k) ≤
          (r + 1) * ∑ i : Fin n, (finrank K ((S i).map (π₂.comp π₁)) + 1 - k) := by
        have hsum_eq :
            ∑ i : Fin n, (finrank K (((S i).map π₁).map π₂) + 1 - k) =
            ∑ i : Fin n, (finrank K ((S i).map (π₂.comp π₁)) + 1 - k) :=
          Finset.sum_congr rfl fun i _ => by rw [Submodule.map_comp]
        rwa [hsum_eq] at hπ₂
      have hstep : (r + 1) * ∑ i : Fin n, (finrank K (S i) + 1 - k) ≤
          (r + 1) * ((r + 2) * ∑ i : Fin n, (finrank K ((S i).map (π₂.comp π₁)) + 1 - k)) := by
        have h1 : k + r - k + 1 = r + 1 := by omega
        have h2 : k + r - k + 2 = r + 2 := by omega
        rw [h1, h2] at hπ₁
        calc (r + 1) * ∑ i : Fin n, (finrank K (S i) + 1 - k)
            ≤ (r + 2) * ∑ i : Fin n, (finrank K ((S i).map π₁) + 1 - k) := hπ₁
          _ ≤ (r + 2) * ((r + 1) * ∑ i : Fin n, (finrank K ((S i).map (π₂.comp π₁)) + 1 - k)) :=
                Nat.mul_le_mul_left (r + 2) hπ₂'
          _ = (r + 1) * ((r + 2) * ∑ i : Fin n, (finrank K ((S i).map (π₂.comp π₁)) + 1 - k)) := by ring
      exact Nat.le_of_mul_le_mul_left hstep (Nat.succ_pos r)

/-- Exact Pointwise-Sharp Rectangular Extraction over EVERY field `K`. -/
theorem rect_row_filtration_sharp {K : Type*} [Field K] {n d k p : ℕ}
    (hk_pos : 1 ≤ k) (hk_le : k ≤ d) (hp_le : p ≤ n)
    (W : Submodule K (Matrix (Fin n) (Fin d) K))
    (hcodim : n * d - finrank K W < (n - p + 1) * (d - k + 1)) :
    ∃ (P : Matrix (Fin p) (Fin n) K)
      (T : Matrix (Fin d) (Fin k) K)
      (Φ : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin d) K),
      (∀ X, Φ X ∈ W) ∧ (∀ X, P * Φ X * T = X) := by
  classical
  by_cases hp0 : p = 0
  · subst hp0
    exact ⟨0, 0, 0, fun _ => W.zero_mem, fun X => by ext i j; exact Fin.elim0 i⟩
  · have hp_pos : 1 ≤ p := by omega
    have hdk : k + (d - k) = d := Nat.add_sub_cancel' hk_le
    let eCast : (Fin d → K) ≃ₗ[K] (Fin (k + (d - k)) → K) :=
      finEquivOfFinrankEq (by rw [Module.finrank_fin_fun]; exact hdk.symm)
    obtain ⟨π₀, hπ₀⟩ :=
      exists_linMap_to_fin_k_weight (d - k) (fun i => (rowFiltPivotSpace W i).map eCast.toLinearMap)
    let π : (Fin d → K) →ₗ[K] (Fin k → K) := π₀.comp eCast.toLinearMap
    have hπ : ∑ i : Fin n, (finrank K (rowFiltPivotSpace W i) + 1 - k) ≤
        (d - k + 1) * ∑ i : Fin n, (finrank K ((rowFiltPivotSpace W i).map π) + 1 - k) := by
      have hLHS : ∑ i : Fin n, (finrank K ((rowFiltPivotSpace W i).map eCast.toLinearMap) + 1 - k) =
          ∑ i : Fin n, (finrank K (rowFiltPivotSpace W i) + 1 - k) :=
        Finset.sum_congr rfl fun i _ => by rw [eCast.finrank_map_eq]
      have hRHS :
          ∑ i : Fin n, (finrank K (((rowFiltPivotSpace W i).map eCast.toLinearMap).map π₀) + 1 - k) =
          ∑ i : Fin n, (finrank K ((rowFiltPivotSpace W i).map π) + 1 - k) :=
        Finset.sum_congr rfl fun i _ => by rw [← Submodule.map_comp]
      rwa [hLHS, hRHS] at hπ₀
    let T : Matrix (Fin d) (Fin k) K := Matrix.of fun j r => π (Pi.single j 1) r
    have hπ_eq : ∀ (v : Fin d → K) (r : Fin k), π v r = dotProduct v (fun j => T j r) := by
      intro v r
      have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : K) := by
        ext j'; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      simp [Finset.sum_apply, map_smul, dotProduct, T]
    have hrange_eq : ∀ i : Fin n,
        LinearMap.range (rowFiltEvalT W T i) = (rowFiltPivotSpace W i).map π := by
      intro i; ext y; simp only [LinearMap.mem_range, Submodule.mem_map]
      constructor
      · rintro ⟨⟨v, hv⟩, rfl⟩; exact ⟨v, hv, funext fun r => hπ_eq v r⟩
      · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, funext fun r => (hπ_eq v r).symm⟩
    let goodSet : Finset (Fin n) :=
      Finset.univ.filter fun i : Fin n => Function.Surjective (rowFiltEvalT W T i)
    have hsum_good :
        ∑ i : Fin n, (finrank K ((rowFiltPivotSpace W i).map π) + 1 - k) = goodSet.card := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ => ?_
      have hle_k : finrank K ((rowFiltPivotSpace W i).map π) ≤ k := by
        have h1 := Submodule.finrank_le ((rowFiltPivotSpace W i).map π)
        rwa [Module.finrank_fin_fun] at h1
      by_cases hsurj : Function.Surjective (rowFiltEvalT W T i)
      · have htop : (rowFiltPivotSpace W i).map π = ⊤ := by
          rw [← hrange_eq i]; exact LinearMap.range_eq_top.mpr hsurj
        have hdim_k : finrank K ((rowFiltPivotSpace W i).map π) = k := by
          rw [htop, finrank_top, Module.finrank_fin_fun]
        simp only [hsurj, ↓reduceIte, hdim_k]; omega
      · have hlt_k : finrank K ((rowFiltPivotSpace W i).map π) < k := by
          by_contra hge
          have heq_k : finrank K ((rowFiltPivotSpace W i).map π) = k := by omega
          have htop : (rowFiltPivotSpace W i).map π = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact heq_k)
          rw [← hrange_eq i, LinearMap.range_eq_top] at htop; exact hsurj htop
        simp only [hsurj, ↓reduceIte]; omega
    rw [hsum_good] at hπ
    have hW_bound : finrank K W ≤ (d - k + 1) * goodSet.card + n * (k - 1) := by
      have h1 : finrank K W ≤
          (∑ i : Fin n, (finrank K (rowFiltPivotSpace W i) + 1 - k)) + n * (k - 1) := by
        rw [← sum_finrank_rowFiltPivotSpace W]
        calc ∑ i : Fin n, finrank K (rowFiltPivotSpace W i)
            ≤ ∑ i : Fin n, ((finrank K (rowFiltPivotSpace W i) + 1 - k) + (k - 1)) :=
              Finset.sum_le_sum fun i _ => by omega
          _ = (∑ i : Fin n, (finrank K (rowFiltPivotSpace W i) + 1 - k)) + n * (k - 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul]
      omega
    have hW_le : finrank K W ≤ n * d := by
      have h1 := Submodule.finrank_le W; rwa [finrank_matrix_fin] at h1
    have hnd_id : (n - p + 1) * (d - k + 1) + (p - 1) * (d - k + 1) + n * (k - 1) = n * d := by
      have hn_split : (n - p + 1) + (p - 1) = n := by omega
      have hd_split : (d - k + 1) + (k - 1) = d := by omega
      calc (n - p + 1) * (d - k + 1) + (p - 1) * (d - k + 1) + n * (k - 1)
          = ((n - p + 1) + (p - 1)) * (d - k + 1) + n * (k - 1) := by rw [← add_mul]
        _ = n * (d - k + 1) + n * (k - 1) := by rw [hn_split]
        _ = n * ((d - k + 1) + (k - 1)) := by rw [← mul_add]
        _ = n * d := by rw [hd_split]
    have hlt_mul : (d - k + 1) * (p - 1) < (d - k + 1) * goodSet.card := by
      have h1 : (p - 1) * (d - k + 1) < (d - k + 1) * goodSet.card := by omega
      rwa [mul_comm] at h1
    have hcard_ge : p ≤ goodSet.card := by
      have hlt : p - 1 < goodSet.card := Nat.lt_of_mul_lt_mul_left hlt_mul; omega
    obtain ⟨P, Φ, hΦW, hPΦT⟩ := row_filtration_backsub_of_good_T W T goodSet
      (fun i hi => (Finset.mem_filter.mp hi).2) hcard_ge
    exact ⟨P, T, Φ, hΦW, hPΦT⟩

/-- Exact Pointwise-Sharp Square Polarized Extraction `c = n - Nat.sqrt h` over EVERY field `K`. -/
theorem polarized_sharp_square_extraction {K : Type*} [Field K] {n h : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hcodim : (n * n + n * n) - finrank K V ≤ h) :
    let c := n - Nat.sqrt h
    ∃ (ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin c) (Fin n) K)
      (Q : Matrix (Fin n) (Fin c) K),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  intro c
  by_cases hc0 : c = 0
  · refine ⟨0, 0, 0, 0, 0, fun _ _ => by simp only [LinearMap.zero_apply, add_zero]; exact V.zero_mem, fun X Y => ?_⟩
    ext i j; exact Fin.elim0 (hc0 ▸ i)
  · have hc_pos : 1 ≤ c := by omega
    have hsqrt_lt : Nat.sqrt h < n := by omega
    let D : ℕ := Nat.sqrt h + 1
    have hD_pos : 0 < D := Nat.succ_pos _
    have hh_lt_DD : h < D * D := Nat.lt_succ_sqrt h
    have hnc1 : n - c + 1 = D := by dsimp only [c, D]; omega
    obtain ⟨V_A, V_B, Λ, hsum_dim, hVA_mem, hVB_mem⟩ := polarized_rank_nullity_split V
    have hVA_le : finrank K V_A ≤ n * n := by have h1 := Submodule.finrank_le V_A; rwa [finrank_matrix_fin] at h1
    have hVB_le : finrank K V_B ≤ n * n := by have h1 := Submodule.finrank_le V_B; rwa [finrank_matrix_fin] at h1
    set h_A : ℕ := n * n - finrank K V_A
    set h_B : ℕ := n * n - finrank K V_B
    have hh_sum : h_A + h_B ≤ h := by omega
    let a : ℕ := h_A / D
    let w : ℕ := n - a
    have ha_lt_D : a < D := Nat.div_lt_of_lt_mul (lt_of_le_of_lt (by omega : h_A ≤ h) hh_lt_DD)
    have hc_le_w : c ≤ w := by dsimp only [c, w]; omega
    have hw_pos : 1 ≤ w := le_trans hc_pos hc_le_w
    have hw_le_n : w ≤ n := Nat.sub_le n a
    have hc_le_n : c ≤ n := le_trans hc_le_w hw_le_n
    have hstage1 : n * n - finrank K V_A < (n - c + 1) * (n - w + 1) := by
      have hnw1 : n - w + 1 = a + 1 := by dsimp only [w]; omega
      rw [hnc1, hnw1]; exact Nat.lt_mul_div_succ h_A hD_pos
    obtain ⟨P, T, Φ_A, hΦA_in, hPΦAT⟩ := rect_row_filtration_sharp hw_pos hw_le_n hc_le_n V_A hstage1
    let mulT : Matrix (Fin w) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
      { toFun := fun C => T * C
        map_add' := fun C₁ C₂ => Matrix.mul_add T C₁ C₂
        map_smul' := fun s C => Matrix.mul_smul T s C }
    have hmulT_inj : Function.Injective mulT := by
      rw [injective_iff_map_eq_zero]; intro C hTC; change T * C = 0 at hTC
      ext r j
      let i₀ : Fin c := ⟨0, hc_pos⟩
      let Z : Matrix (Fin c) (Fin w) K := Matrix.single i₀ r (1 : K)
      have hZC0 : Z * C = 0 := by
        calc Z * C = (P * Φ_A Z * T) * C := by rw [hPΦAT Z]
          _ = P * Φ_A Z * (T * C) := by simp [Matrix.mul_assoc]
          _ = 0 := by rw [hTC, Matrix.mul_zero]
      have hent : (Z * C) i₀ j = C r j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single r]
        · simp [Z, Matrix.single]
        · intro r' _ hne; simp [Z, Matrix.single, hne.symm]
        · intro hm; exact absurd (Finset.mem_univ r) hm
      rw [← hent, hZC0]; rfl
    let W_C : Submodule K (Matrix (Fin w) (Fin n) K) := V_B.comap mulT
    have hWC_dim : w * n ≤ finrank K W_C + h_B := by
      let fWC : W_C →ₗ[K] ↥(V_B ⊓ LinearMap.range mulT) :=
        { toFun := fun C => ⟨mulT C.1, C.2, C.1, rfl⟩
          map_add' := fun _ _ => Subtype.ext (map_add mulT _ _)
          map_smul' := fun s _ => Subtype.ext (map_smul mulT s _) }
      let eWC : W_C ≃ₗ[K] ↥(V_B ⊓ LinearMap.range mulT) :=
        LinearEquiv.ofBijective fWC
          ⟨fun C₁ C₂ h => Subtype.ext (hmulT_inj (congrArg Subtype.val h)),
           fun ⟨M, hMVB, C, hCM⟩ => ⟨⟨C, by change mulT C ∈ V_B; rwa [hCM]⟩, Subtype.ext hCM⟩⟩
      have hrange_dim : finrank K (LinearMap.range mulT) = w * n := by
        rw [LinearMap.finrank_range_of_inj hmulT_inj, finrank_matrix_fin]
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq V_B (LinearMap.range mulT)
      have hsup_le : finrank K ↥(V_B ⊔ LinearMap.range mulT) ≤ n * n := by
        have h1 := Submodule.finrank_le (V_B ⊔ LinearMap.range mulT); rwa [finrank_matrix_fin] at h1
      rw [hrange_dim, ← eWC.finrank_eq] at hsup; omega
    let transpEquiv : Matrix (Fin w) (Fin n) K ≃ₗ[K] Matrix (Fin n) (Fin w) K :=
      { toFun := fun C => Cᵀ, invFun := fun M => Mᵀ
        map_add' := fun _ _ => Matrix.transpose_add _ _
        map_smul' := fun _ _ => Matrix.transpose_smul _ _
        left_inv := fun _ => Matrix.transpose_transpose _
        right_inv := fun _ => Matrix.transpose_transpose _ }
    let W_CT : Submodule K (Matrix (Fin n) (Fin w) K) := W_C.map transpEquiv.toLinearMap
    have hWCT_dim : finrank K W_CT = finrank K W_C := transpEquiv.finrank_map_eq W_C
    have hstage2 : n * w - finrank K W_CT < (n - c + 1) * (w - c + 1) := by
      have hwc1 : w - c + 1 = D - a := by dsimp only [c, w, D]; omega
      have hDa_le : D * a ≤ h_A := Nat.mul_div_le h_A D
      have hDD_split : D * a + D * (D - a) = D * D := by
        rw [← mul_add, Nat.add_sub_cancel' (le_of_lt ha_lt_D)]
      have hhB_lt : h_B < D * (D - a) := by omega
      have hcodim_WCT : n * w - finrank K W_CT ≤ h_B := by rw [hWCT_dim, mul_comm n w]; omega
      rw [hnc1, hwc1]; exact lt_of_le_of_lt hcodim_WCT hhB_lt
    obtain ⟨QT, MLT, Ψ_CT, hΨCT_in, hQTΨMLT⟩ := rect_row_filtration_sharp hc_pos hc_le_w hc_le_n W_CT hstage2
    let Q : Matrix (Fin n) (Fin c) K := QTᵀ
    let M_left : Matrix (Fin c) (Fin w) K := MLTᵀ
    let Ψ_C : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin w) (Fin n) K :=
      { toFun := fun Y => (Ψ_CT Yᵀ)ᵀ
        map_add' := fun Y₁ Y₂ => by rw [Matrix.transpose_add, map_add, Matrix.transpose_add]
        map_smul' := fun s Y => by rw [Matrix.transpose_smul, map_smul, Matrix.transpose_smul]; rfl }
    have hΨC_in_WC : ∀ Y, Ψ_C Y ∈ W_C := fun Y => by
      rcases hΨCT_in Yᵀ with ⟨C, hC, hCT⟩
      have heq : Ψ_C Y = C := by change (Ψ_CT Yᵀ)ᵀ = C; rw [← hCT]; exact Matrix.transpose_transpose C
      rwa [heq]
    have hMΨQ : ∀ Y, M_left * Ψ_C Y * Q = Y := fun Y => by
      calc M_left * Ψ_C Y * Q = MLTᵀ * (Ψ_CT Yᵀ)ᵀ * QTᵀ := rfl
        _ = (QT * (Ψ_CT Yᵀ * MLT))ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (QT * Ψ_CT Yᵀ * MLT)ᵀ := by rw [Matrix.mul_assoc]
        _ = (Yᵀ)ᵀ := by rw [hQTΨMLT Yᵀ]
        _ = Y := Matrix.transpose_transpose Y
    let ΦA' : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
      { toFun := fun X => Φ_A (X * M_left)
        map_add' := fun X₁ X₂ => by rw [Matrix.add_mul, map_add]
        map_smul' := fun s X => by rw [Matrix.smul_mul, map_smul]; rfl }
    let ΦB' : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
      { toFun := fun Y => T * Ψ_C Y
        map_add' := fun Y₁ Y₂ => by rw [map_add, Matrix.mul_add]
        map_smul' := fun s Y => by rw [map_smul, Matrix.mul_smul]; rfl }
    refine ⟨ΦA', ΦB', Λ, P, Q, fun X Y => ?_, fun X Y => ?_⟩
    · have hA : (ΦA' X, (0 : Matrix (Fin n) (Fin n) K)) ∈ V :=
        hVA_mem (ΦA' X) (hΦA_in (X * M_left))
      have hB : (Λ (ΦB' Y), ΦB' Y) ∈ V := hVB_mem (ΦB' Y) (hΨC_in_WC Y)
      simpa only [Prod.mk_add_mk, zero_add] using V.add_mem hA hB
    · calc P * (ΦA' X * ΦB' Y) * Q
          = P * (Φ_A (X * M_left) * (T * Ψ_C Y)) * Q := rfl
        _ = (P * Φ_A (X * M_left) * T) * (Ψ_C Y * Q) := by simp [Matrix.mul_assoc]
        _ = (X * M_left) * (Ψ_C Y * Q) := by rw [hPΦAT (X * M_left)]
        _ = X * (M_left * Ψ_C Y * Q) := by simp [Matrix.mul_assoc]
        _ = X * Y := by rw [hMΨQ Y]

lemma sub_sqrt_ge_half_gap {num den n h : ℕ}
    (hden : 0 < den) (hnd : num < den) (hfrac : den * h ≤ num * (n * n)) :
    ((den - num) * n) / (2 * den) ≤ n - Nat.sqrt h := by
  set δ : ℕ := den - num
  set s : ℕ := (δ * n) / (2 * den)
  have hnum_add_δ : num + δ = den := Nat.add_sub_cancel' (le_of_lt hnd)
  have hs_mul : 2 * den * s ≤ δ * n := Nat.mul_div_le (δ * n) (2 * den)
  have hs_le_n : s ≤ n := by
    have h1 : 2 * den * s ≤ 2 * den * n :=
      le_trans hs_mul (Nat.mul_le_mul_right n (by omega))
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hlin : (den + num) * n ≤ 2 * den * (n - s) := by
    have hmul_sub : 2 * den * (n - s) + 2 * den * s = 2 * den * n := by
      rw [← mul_add, Nat.sub_add_cancel hs_le_n]
    have hdn : (den + num) * n + δ * n = 2 * den * n := by
      calc (den + num) * n + δ * n = (den + (num + δ)) * n := by ring
        _ = (den + den) * n := by rw [hnum_add_δ]
        _ = 2 * den * n := by ring
    omega
  have hsq : (2 * den) * (2 * den) * h ≤ (2 * den) * (2 * den) * ((n - s) * (n - s)) := by
    have h1 : (2 * den) * (2 * den) * h ≤ 4 * den * num * (n * n) := by
      calc (2 * den) * (2 * den) * h = 4 * den * (den * h) := by ring
        _ ≤ 4 * den * (num * (n * n)) := Nat.mul_le_mul_left (4 * den) hfrac
        _ = 4 * den * num * (n * n) := by ring
    have h2 : 4 * den * num ≤ (den + num) * (den + num) := by
      have hsq_diff : (den + num) * (den + num) = 4 * den * num + δ * δ := by
        calc (den + num) * (den + num) = (num + δ + num) * (num + δ + num) := by rw [← hnum_add_δ]
          _ = 4 * (num + δ) * num + δ * δ := by ring
          _ = 4 * den * num + δ * δ := by rw [hnum_add_δ]
      omega
    have h3 : 4 * den * num * (n * n) ≤ ((den + num) * n) * ((den + num) * n) := by
      calc 4 * den * num * (n * n) ≤ ((den + num) * (den + num)) * (n * n) := Nat.mul_le_mul_right _ h2
        _ = ((den + num) * n) * ((den + num) * n) := by ring
    have h4 : ((den + num) * n) * ((den + num) * n) ≤ (2 * den * (n - s)) * (2 * den * (n - s)) :=
      Nat.mul_le_mul hlin hlin
    calc (2 * den) * (2 * den) * h ≤ ((den + num) * n) * ((den + num) * n) := le_trans h1 h3
      _ ≤ (2 * den * (n - s)) * (2 * den * (n - s)) := h4
      _ = (2 * den) * (2 * den) * ((n - s) * (n - s)) := by ring
  have hh_le_sq : h ≤ (n - s) * (n - s) := Nat.le_of_mul_le_mul_left hsq (by positivity)
  have hsqrt_le : Nat.sqrt h ≤ n - s :=
    calc Nat.sqrt h ≤ Nat.sqrt ((n - s) * (n - s)) := Nat.sqrt_le_sqrt hh_le_sq
      _ = n - s := Nat.sqrt_eq (n - s)
  omega

/-- **`[INFRA — UNIVERSAL ARBITRARY-DEGREE SEPARABLE-RANK BI-POLAR BRIDGE]`:**
If an `MCCircuit C` computes `f2MM n`, and on a subspace `V ≤ 𝔽₂^{2n²}` of codimension `≤ h`
every wire's `polarForm` (NO `IsDegLe 2` requirement!) lies in the span of `R` separable products
`G r p₁ * H r p₂`, then unconditionally **`f2MMTensorRank (n - Nat.sqrt h) ≤ R`**! -/
theorem separable_polarForm_span_tensor_rank_le {n h R : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (hcodim : (n * n + n * n) - finrank (ZMod 2) V ≤ h)
    (G H : Fin R → V → ZMod 2)
    (hspan : ∀ w : Fin (n * n + n * n + C.mcSize), ∃ coeff : Fin R → ZMod 2,
      ∀ x y : V, polarForm (fun z : V => C.program.wireZ2 w z.1) x y =
        ∑ r : Fin R, coeff r * (G r x * H r y)) :
    f2MMTensorRank (n - Nat.sqrt h) ≤ R := by
  classical
  let Vmat : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    V.comap (packMatPair n).toLinearMap
  have hVmat_dim : finrank (ZMod 2) Vmat = finrank (ZMod 2) V := by
    have heq : Vmat.map (packMatPair n).toLinearMap = V := by
      ext z; simp only [Submodule.mem_map, Vmat, Submodule.mem_comap]
      exact ⟨fun ⟨p, hp, hpz⟩ => hpz ▸ hp, fun hz => ⟨(packMatPair n).symm z, by simpa using hz, by simp⟩⟩
    rw [← heq, (packMatPair n).finrank_map_eq]
  have hcodim_mat : (n * n + n * n) - finrank (ZMod 2) Vmat ≤ h := by rw [hVmat_dim]; exact hcodim
  obtain ⟨ΦA, ΦB, Λ, P, Q, hMem, hEx⟩ := polarized_sharp_square_extraction Vmat hcodim_mat
  let c : ℕ := n - Nat.sqrt h
  have hA_in : ∀ X : Matrix (Fin c) (Fin c) (ZMod 2), packMatPair n (ΦA X, 0) ∈ V := fun X => by
    have h : (ΦA X, (0 : Matrix (Fin n) (Fin n) (ZMod 2))) ∈ Vmat := by simpa [map_zero] using hMem X 0
    exact h
  have hB_in : ∀ Y : Matrix (Fin c) (Fin c) (ZMod 2), packMatPair n (Λ (ΦB Y), ΦB Y) ∈ V := fun Y => by
    have h : (Λ (ΦB Y), ΦB Y) ∈ Vmat := by simpa [map_zero] using hMem 0 Y
    exact h
  -- Express each output entry `(A * B) i j` as affine combination of wires -> polarForm in `span(G_r * H_r)`
  choose coeff hcoeff using hspan
  let outCoeff : Fin n → Fin n → Fin R → ZMod 2 := fun i j r =>
    ∑ w : Fin (n * n + n * n + C.mcSize),
      boolToZ2 ((C.outputs (matIdx i j)).mask w) * coeff w r
  have hout_pf : ∀ (i j : Fin n) (x y : V),
      polarForm (fun z : V => ((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2 |> fun M => M i j) x y =
        ∑ r : Fin R, outCoeff i j r * (G r x * H r y) := by
    intro i j x y
    have hfun : (fun z : V => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) i j) =
        fun z : V => boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w z.1 := by
      funext z
      have h1 := boolToZ2_f2MM_packMatPair ((packMatPair n).symm z.1).1 ((packMatPair n).symm z.1).2 i j
      rw [LinearEquiv.apply_symm_apply] at h1
      rw [← h1]
      have h2 := congrFun (hcomp (fun k => z2ToBool (z.1 k))) (matIdx i j)
      rw [← h2]
      change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (z.1 k)))) = _
      simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
    rw [hfun]
    have hsplit : (fun z : V => boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w z.1) =
        (fun _ : V => boolToZ2 (C.outputs (matIdx i j)).const) +
        (fun z : V => ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w z.1) := rfl
    rw [hsplit, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
    calc ∑ w : Fin (n * n + n * n + C.mcSize),
            polarForm (fun z : V => boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w z.1) x y
        = ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * ∑ r : Fin R, coeff w r * (G r x * H r y) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [polarForm_smul_fn, hcoeff w x y]
      _ = ∑ r : Fin R, (∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * coeff w r) * (G r x * H r y) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
  -- Assemble the `MMRectBilinearDecomp (ZMod 2) c c c R` directly from `G`, `H`, and `P * W * Q`!
  let p₁ : Matrix (Fin c) (Fin c) (ZMod 2) → V := fun X => ⟨packMatPair n (ΦA X, 0), hA_in X⟩
  let p₂ : Matrix (Fin c) (Fin c) (ZMod 2) → V := fun Y => ⟨packMatPair n (Λ (ΦB Y), ΦB Y), hB_in Y⟩
  exact mmRectTensorRank_le_of_decomp
    { U := fun r a b => G r (p₁ (Matrix.single a b 1))
      V := fun r c' d => H r (p₂ (Matrix.single c' d 1))
      W := fun r i j => ∑ s : Fin n, ∑ t : Fin n, P i s * outCoeff s t r * Q t j
      spec := fun i j a b c' d => by
        let X : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.single a b 1
        let Y : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.single c' d 1
        -- On `p₁ X` and `p₂ Y`, the polar form of `(A * B) s t` is literally `(ΦA X * ΦB Y) s t`!
        have hpf_entry : ∀ s t : Fin n,
            polarForm (fun z : V => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) s t)
              (p₁ X) (p₂ Y) = (ΦA X * ΦB Y) s t := by
          intro s t
          have hadd : (p₁ X + p₂ Y).1 = packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y) := by
            change packMatPair n (ΦA X, 0) + packMatPair n (Λ (ΦB Y), ΦB Y) = _
            rw [← map_add]; simp
          have h0 : ((0 : V).1) = packMatPair n (0, 0) := by
            change (0 : Fin (n * n + n * n) → ZMod 2) = packMatPair n (0, 0); exact (map_zero _).symm
          dsimp only [polarForm]
          rw [hadd, h0]
          change (((packMatPair n).symm (packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y))).1 *
              ((packMatPair n).symm (packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y))).2) s t +
            (((packMatPair n).symm (packMatPair n (ΦA X, 0))).1 *
              ((packMatPair n).symm (packMatPair n (ΦA X, 0))).2) s t +
            (((packMatPair n).symm (packMatPair n (Λ (ΦB Y), ΦB Y))).1 *
              ((packMatPair n).symm (packMatPair n (Λ (ΦB Y), ΦB Y))).2) s t +
            (((packMatPair n).symm (packMatPair n (0, 0))).1 *
              ((packMatPair n).symm (packMatPair n (0, 0))).2) s t = (ΦA X * ΦB Y) s t
          simp only [LinearEquiv.symm_apply_apply, Matrix.add_mul, Matrix.mul_zero,
            Matrix.add_apply, Matrix.zero_apply, add_zero]
          calc (ΦA X * ΦB Y) s t + (Λ (ΦB Y) * ΦB Y) s t + (Λ (ΦB Y) * ΦB Y) s t
              = (ΦA X * ΦB Y) s t + ((Λ (ΦB Y) * ΦB Y) s t + (Λ (ΦB Y) * ΦB Y) s t) := by ring
            _ = (ΦA X * ΦB Y) s t := by rw [zmod2_add_self, add_zero]
        have hLHS : ∑ r : Fin R, G r (p₁ X) * H r (p₂ Y) *
              (∑ s : Fin n, ∑ t : Fin n, P i s * outCoeff s t r * Q t j) =
            (P * (ΦA X * ΦB Y) * Q) i j := by
          calc ∑ r : Fin R, G r (p₁ X) * H r (p₂ Y) *
                (∑ s : Fin n, ∑ t : Fin n, P i s * outCoeff s t r * Q t j)
              = ∑ s : Fin n, ∑ t : Fin n, P i s *
                  (∑ r : Fin R, outCoeff s t r * (G r (p₁ X) * H r (p₂ Y))) * Q t j := by
                  simp_rw [Finset.mul_sum, Finset.sum_mul]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun s _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun t _ => ?_
                  refine Finset.sum_congr rfl fun r _ => by ring
            _ = ∑ s : Fin n, ∑ t : Fin n, P i s * (ΦA X * ΦB Y) s t * Q t j := by
                  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
                  rw [← hout_pf s t (p₁ X) (p₂ Y), hpf_entry s t]
            _ = (P * (ΦA X * ΦB Y) * Q) i j := by
                  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
                  rw [Finset.sum_comm]
        rw [hLHS, hEx X Y, Matrix.mul_apply]
        by_cases hcond : i = a ∧ b = c' ∧ d = j
        · rcases hcond with ⟨rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [Finset.sum_eq_single b]
          · simp [X, Y, Matrix.single]
          · intro r _ hrb; simp [X, Y, Matrix.single, hrb.symm]
          · intro hm; exact absurd (Finset.mem_univ b) hm
        · simp only [hcond, ↓reduceIte]
          refine Finset.sum_eq_zero fun r _ => ?_
          simp only [X, Y, Matrix.single, Matrix.of_apply]
          by_cases h1 : a = i ∧ b = r
          · by_cases h2 : c' = r ∧ d = j
            · exact absurd ⟨h1.1.symm, h1.2.trans h2.1.symm, h2.2⟩ hcond
            · simp [h2]
          · simp [h1] }

/-! ### 2.1 `[ADVANCES]` General Linear Projection Beyond Track 19's Sandwich Wall & Coupled Codim-`n²` Extraction -/

/-- **`[ADVANCE — GENERAL LINEAR PROJECTION BEATS TRACK 19'S SANDWICH WALL BY √n]`:**
Over **EVERY field `K`** and EVERY `n ≥ 1`, on Track 19's exact `D = n - 1` block obstruction
`V_{n-1} = {(A, B) | ∀ i, j < n - 1, A i j = 0}` (`codim = (n - 1)²`), where Track 19 proved
sandwich extraction `P (ΦA X * ΦB Y) Q = X Y` caps at `c = 1`, explicit general linear output
projection `π : Mat_n(K) →ₗ[K] Mat_c(K)` extracts exact **`MM_{⌊√n⌋}`**! -/
theorem general_proj_beats_sandwich_wall_by_sqrt_n (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    let c := Nat.sqrt n
    let V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
      { carrier := { p | ∀ i j : Fin n, i.1 < n - 1 → j.1 < n - 1 → p.1 i j = 0 }
        zero_mem' := fun _ _ _ _ => rfl
        add_mem' := fun hp hq i j hi hj => by simp [Matrix.add_apply, hp i j hi hj, hq i j hi hj]
        smul_mem' := fun s _ hp i j hi hj => by simp [Matrix.smul_apply, hp i j hi hj] }
    (n * n + n * n) - finrank K V = (n - 1) * (n - 1) ∧
    ∃ (ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (π : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin c) (Fin c) K),
      (∀ X Y, (ΦA X, ΦB Y) ∈ V) ∧
      (∀ X Y, π (ΦA X * ΦB Y) = X * Y) := by
  intro c V
  have hcc_le : c * c ≤ n := Nat.sqrt_le n
  -- Codimension = (n - 1)^2
  let D : ℕ := n - 1
  have hD_le : D ≤ n := Nat.sub_le n 1
  let res : (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) →ₗ[K] Matrix (Fin D) (Fin D) K :=
    { toFun := fun p a b => p.1 ⟨a.1, lt_of_lt_of_le a.isLt hD_le⟩ ⟨b.1, lt_of_lt_of_le b.isLt hD_le⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker res = V := by
    ext p; constructor
    · intro hp i j hi hj
      have h := congrArg (fun M : Matrix (Fin D) (Fin D) K => M ⟨i.1, hi⟩ ⟨j.1, hj⟩) hp
      exact h
    · intro hp; ext a b; exact hp ⟨a.1, lt_of_lt_of_le a.isLt hD_le⟩ ⟨b.1, lt_of_lt_of_le b.isLt hD_le⟩ a.isLt b.isLt
  have hsurj : Function.Surjective res := fun M => by
    let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
      if hi : i.1 < D then if hj : j.1 < D then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0
    refine ⟨(A, 0), ?_⟩; ext a b
    change A ⟨a.1, lt_of_lt_of_le a.isLt hD_le⟩ ⟨b.1, lt_of_lt_of_le b.isLt hD_le⟩ = M a b
    simp [A, a.isLt, b.isLt]
  have hcodim : (n * n + n * n) - finrank K V = D * D := by
    have hrn := LinearMap.finrank_range_add_finrank_ker res
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_matrix_fin, hker,
      Module.finrank_prod, finrank_matrix_fin] at hrn
    omega
  refine ⟨hcodim, ?_⟩
  -- Embed `vec(X)` into last row `n - 1` of `A`, and `I_c ⊗ Y` into top-left `c^2 × c^2` of `B`!
  let lastRow : Fin n := ⟨n - 1, by omega⟩
  let ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => Matrix.of fun i j =>
        if i = lastRow then
          if hj : j.1 < c * c then
            let ab := (matRectIdxEquiv c c).symm ⟨j.1, hj⟩
            X ab.1 ab.2
          else 0
        else 0
      map_add' := fun X₁ X₂ => by ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun s X => by ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp }
  let ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun Y => Matrix.of fun r s =>
        if hr : r.1 < c * c then
          if hs : s.1 < c * c then
            let ir := (matRectIdxEquiv c c).symm ⟨r.1, hr⟩
            let js := (matRectIdxEquiv c c).symm ⟨s.1, hs⟩
            if ir.1 = js.1 then Y ir.2 js.2 else 0
          else 0
        else 0
      map_add' := fun Y₁ Y₂ => by ext r s; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun t Y => by ext r s; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp }
  let π : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin c) (Fin c) K :=
    { toFun := fun M => Matrix.of fun i j => M lastRow ⟨(matRectIdx i j).1, lt_of_lt_of_le (matRectIdx i j).isLt hcc_le⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨ΦA, ΦB, π, fun X Y i j hi _ => ?_, fun X Y => ?_⟩
  · have hne : i ≠ lastRow := fun h => by have := congrArg Fin.val h; simp [lastRow] at this; omega
    dsimp only [ΦA, LinearMap.coe_mk, AddHom.coe_mk]; simp [hne]
  · ext i j
    change (ΦA X * ΦB Y) lastRow ⟨(matRectIdx i j).1, lt_of_lt_of_le (matRectIdx i j).isLt hcc_le⟩ = (X * Y) i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let emb : Fin c → Fin n := fun k => ⟨(matRectIdx i k).1, lt_of_lt_of_le (matRectIdx i k).isLt hcc_le⟩
    have hemb_inj : Function.Injective emb := by
      intro k₁ k₂ h
      have h1 : matRectIdx i k₁ = matRectIdx i k₂ := Fin.ext (by
        have hv := congrArg Fin.val h; exact hv)
      exact congrArg Prod.snd ((matRectIdxEquiv c c).injective h1)
    have hsum_sub :
        ∑ r : Fin n, ΦA X lastRow r * ΦB Y r ⟨(matRectIdx i j).1, lt_of_lt_of_le (matRectIdx i j).isLt hcc_le⟩ =
        ∑ r ∈ Finset.univ.image emb,
          ΦA X lastRow r * ΦB Y r ⟨(matRectIdx i j).1, lt_of_lt_of_le (matRectIdx i j).isLt hcc_le⟩ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr_not => ?_
      by_cases hlt : r.1 < c * c
      · let ab := (matRectIdxEquiv c c).symm ⟨r.1, hlt⟩
        have hjs : (matRectIdxEquiv c c).symm ⟨(matRectIdx i j).1, (matRectIdx i j).isLt⟩ = (i, j) := by
          have : (⟨(matRectIdx i j).1, (matRectIdx i j).isLt⟩ : Fin (c * c)) = matRectIdx i j := Fin.ext rfl
          rw [this]; exact (matRectIdxEquiv c c).symm_apply_apply (i, j)
        by_cases hab1 : ab.1 = i
        · exfalso; apply hr_not
          refine Finset.mem_image.mpr ⟨ab.2, Finset.mem_univ _, ?_⟩
          apply Fin.ext; change (matRectIdx i ab.2).1 = r.1
          rw [← hab1]
          have h1 : matRectIdx ab.1 ab.2 = ⟨r.1, hlt⟩ := (matRectIdxEquiv c c).apply_symm_apply ⟨r.1, hlt⟩
          exact congrArg Fin.val h1
        · have hB0 : ΦB Y r ⟨(matRectIdx i j).1, lt_of_lt_of_le (matRectIdx i j).isLt hcc_le⟩ = 0 := by
            dsimp only [ΦB, LinearMap.coe_mk, AddHom.coe_mk]
            simp only [Matrix.of_apply, hlt, ↓reduceDIte, (matRectIdx i j).isLt, hjs]
            change (if ab.1 = i then Y ab.2 j else 0) = 0
            simp [hab1]
          rw [hB0, mul_zero]
      · have hA0 : ΦA X lastRow r = 0 := by
          dsimp only [ΦA, LinearMap.coe_mk, AddHom.coe_mk]; simp [hlt]
        rw [hA0, zero_mul]
    rw [hsum_sub, Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hA_val : ΦA X lastRow (emb k) = X i k := by
      have hk_lt : (emb k).1 < c * c := (matRectIdx i k).isLt
      change (if lastRow = lastRow then
        if hj : (emb k).1 < c * c then
          X ((matRectIdxEquiv c c).symm ⟨(emb k).1, hj⟩).1 ((matRectIdxEquiv c c).symm ⟨(emb k).1, hj⟩).2
        else 0 else 0) = X i k
      simp only [↓reduceIte, hk_lt, ↓reduceDIte]
      have heq : (⟨(emb k).1, hk_lt⟩ : Fin (c * c)) = matRectIdxEquiv c c (i, k) := Fin.ext rfl
      rw [heq, (matRectIdxEquiv c c).symm_apply_apply]
    have hB_val : ΦB Y (emb k) ⟨(matRectIdx i j).1, lt_of_lt_of_le (matRectIdx i j).isLt hcc_le⟩ = Y k j := by
      have hk_lt : (emb k).1 < c * c := (matRectIdx i k).isLt
      have hj_lt : (matRectIdx i j).1 < c * c := (matRectIdx i j).isLt
      change (if hr : (emb k).1 < c * c then
        if hs : (matRectIdx i j).1 < c * c then
          if ((matRectIdxEquiv c c).symm ⟨(emb k).1, hr⟩).1 =
              ((matRectIdxEquiv c c).symm ⟨(matRectIdx i j).1, hs⟩).1 then
            Y ((matRectIdxEquiv c c).symm ⟨(emb k).1, hr⟩).2
              ((matRectIdxEquiv c c).symm ⟨(matRectIdx i j).1, hs⟩).2
          else 0 else 0 else 0) = Y k j
      simp only [hk_lt, hj_lt, ↓reduceDIte]
      have heq1 : (⟨(emb k).1, hk_lt⟩ : Fin (c * c)) = matRectIdxEquiv c c (i, k) := Fin.ext rfl
      have heq2 : (⟨(matRectIdx i j).1, hj_lt⟩ : Fin (c * c)) = matRectIdxEquiv c c (i, j) := Fin.ext rfl
      rw [heq1, heq2, (matRectIdxEquiv c c).symm_apply_apply, (matRectIdxEquiv c c).symm_apply_apply]
      simp
    rw [hA_val, hB_val]

/-- **`[ADVANCE — COUPLED DIAGONAL EXTRACTION AT CODIM n²]`:**
On the codimension-`n²` diagonal subspace `W_diag = {(A, A)} ≤ Mat_{2m}(K)²` (which contains
NO nonzero polarized rectangle `V_A × V_B`), coupled linear extraction `A₁(X) * B₂(Y) + A₂(Y) * B₁(X)`
extracts exact **`MM_m` (`c = n / 2`)** over EVERY field `K`! -/
theorem coupled_diagonal_extract_half_n (K : Type*) [Field K] (m : ℕ) :
    let n := m + m
    let W : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
      { carrier := { p | p.1 = p.2 }
        zero_mem' := rfl
        add_mem' := fun h1 h2 => congrArg₂ (· + ·) h1 h2
        smul_mem' := fun s _ h => congrArg (s • ·) h }
    (n * n + n * n) - finrank K W = n * n ∧
    ∃ (A₁ A₂ : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin m) (Fin n) K) (Q : Matrix (Fin n) (Fin m) K),
      (∀ X, (A₁ X, A₁ X) ∈ W) ∧ (∀ Y, (A₂ Y, A₂ Y) ∈ W) ∧
      (∀ X Y, P * (A₁ X * A₂ Y + A₂ Y * A₁ X) * Q = X * Y) := by
  intro n W
  let eW : W ≃ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun p => p.1.1, invFun := fun A => ⟨(A, A), rfl⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨A, B⟩, h⟩ => by cases h; rfl
      right_inv := fun _ => rfl }
  have hcodim : (n * n + n * n) - finrank K W = n * n := by
    rw [eW.finrank_eq, finrank_matrix_fin]; omega
  let A₁ : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => Matrix.of fun i j =>
        if hi : i.1 < m then if hj : m ≤ j.1 then X ⟨i.1, hi⟩ ⟨j.1 - m, by omega⟩ else 0 else 0
      map_add' := fun X₁ X₂ => by ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun s X => by ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp }
  let A₂ : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun Y => Matrix.of fun i j =>
        if hi : m ≤ i.1 then if hj : j.1 < m then Y ⟨i.1 - m, by omega⟩ ⟨j.1, hj⟩ else 0 else 0
      map_add' := fun Y₁ Y₂ => by ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun s Y => by ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp }
  let P : Matrix (Fin m) (Fin n) K := Matrix.of fun i j => if j.1 = i.1 then 1 else 0
  let Q : Matrix (Fin n) (Fin m) K := Matrix.of fun i j => if i.1 = j.1 then 1 else 0
  refine ⟨hcodim, A₁, A₂, P, Q, fun _ => rfl, fun _ => rfl, fun X Y => ?_⟩
  ext i j
  have hP : ∀ M : Matrix (Fin n) (Fin n) K, (P * M * Q) i j = M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by
    intro M
    have hPM : ∀ t : Fin n, (P * M) i t = M ⟨i.1, by omega⟩ t := fun t => by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i.1, by omega⟩]
      · simp [P]
      · intro r _ hne; have hval : r.1 ≠ i.1 := fun h => hne (Fin.ext h); simp [P, hval]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j.1, by omega⟩]
    · rw [hPM]; simp [Q]
    · intro t _ hne; have hval : t.1 ≠ j.1 := fun h => hne (Fin.ext h); simp [Q, hval]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hP, Matrix.add_apply]
  have h21 : (A₂ Y * A₁ X) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = 0 := by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ => ?_
    have hhi : ¬ (m ≤ i.1) := by omega
    dsimp only [A₂, LinearMap.coe_mk, AddHom.coe_mk]; simp [hhi]
  have h12 : (A₁ X * A₂ Y) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = (X * Y) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let emb : Fin m → Fin n := fun k => ⟨m + k.1, by omega⟩
    have hemb_inj : Function.Injective emb := fun k₁ k₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
    have hsub :
        ∑ r : Fin n, A₁ X ⟨i.1, by omega⟩ r * A₂ Y r ⟨j.1, by omega⟩ =
        ∑ r ∈ Finset.univ.image emb, A₁ X ⟨i.1, by omega⟩ r * A₂ Y r ⟨j.1, by omega⟩ := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      by_cases hge : m ≤ r.1
      · exfalso; apply hr; exact Finset.mem_image.mpr ⟨⟨r.1 - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [emb]; omega)⟩
      · dsimp only [A₁, LinearMap.coe_mk, AddHom.coe_mk]; simp [hge]
    rw [hsub, Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmk : m ≤ (emb k).1 := by dsimp [emb]; omega
    have hsubk : (⟨(emb k).1 - m, by omega⟩ : Fin m) = k := Fin.ext (by dsimp [emb]; omega)
    dsimp only [A₁, A₂, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Matrix.of_apply, i.isLt, j.isLt, hmk, ↓reduceDIte, hsubk]
  rw [h12, h21, add_zero]

/-- **`[ADVANCE — COUPLED TRANSPOSE EXTRACTION AT CODIM n²]`:**
On the codimension-`n²` transpose subspace `W_trans = {(A, Aᵀ)} ≤ Mat_{2m}(K)²`, coupled linear
extraction `A₁(X) * A₂(Y)ᵀ + A₂(Y) * A₁(X)ᵀ` extracts exact **`MM_m` (`c = n / 2`)** over EVERY field `K`! -/
theorem coupled_transpose_extract_half_n (K : Type*) [Field K] (m : ℕ) :
    let n := m + m
    let W : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
      { carrier := { p | p.2 = p.1ᵀ }
        zero_mem' := by simp
        add_mem' := fun h1 h2 => by
          change _ + _ = (_ + _)ᵀ; rw [Matrix.transpose_add, ← h1, ← h2]
        smul_mem' := fun s _ h => by
          change s • _ = (s • _)ᵀ; rw [Matrix.transpose_smul, ← h] }
    (n * n + n * n) - finrank K W = n * n ∧
    ∃ (A₁ A₂ : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin m) (Fin n) K) (Q : Matrix (Fin n) (Fin m) K),
      (∀ X, (A₁ X, (A₁ X)ᵀ) ∈ W) ∧ (∀ Y, (A₂ Y, (A₂ Y)ᵀ) ∈ W) ∧
      (∀ X Y, P * (A₁ X * (A₂ Y)ᵀ + A₂ Y * (A₁ X)ᵀ) * Q = X * Y) := by
  intro n W
  let eW : W ≃ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun p => p.1.1, invFun := fun A => ⟨(A, Aᵀ), rfl⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨A, B⟩, h⟩ => by
        apply Subtype.ext; apply Prod.ext; rfl; exact h.symm
      right_inv := fun _ => rfl }
  have hcodim : (n * n + n * n) - finrank K W = n * n := by
    rw [eW.finrank_eq, finrank_matrix_fin]; omega
  -- `A₁ X = [[0, X], [0, 0]]`, `A₂ Y = [[0, 0], [0, Yᵀ]]` -> `A₁ * A₂ᵀ = [[0, X*Y], [0, 0]]`, `A₂ * A₁ᵀ = [[0, 0], [(X*Y)ᵀ, 0]]`!
  let A₁ : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => Matrix.of fun i j =>
        if hi : i.1 < m then if hj : m ≤ j.1 then X ⟨i.1, hi⟩ ⟨j.1 - m, by omega⟩ else 0 else 0
      map_add' := fun X₁ X₂ => by ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun s X => by ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp }
  let A₂ : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun Y => Matrix.of fun i j =>
        if hi : m ≤ i.1 then if hj : m ≤ j.1 then Y ⟨j.1 - m, by omega⟩ ⟨i.1 - m, by omega⟩ else 0 else 0
      map_add' := fun Y₁ Y₂ => by ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun s Y => by ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp }
  let P : Matrix (Fin m) (Fin n) K := Matrix.of fun i j => if j.1 = i.1 then 1 else 0
  let Q : Matrix (Fin n) (Fin m) K := Matrix.of fun i j => if i.1 = m + j.1 then 1 else 0
  refine ⟨hcodim, A₁, A₂, P, Q, fun _ => rfl, fun _ => rfl, fun X Y => ?_⟩
  ext i j
  have hP : ∀ M : Matrix (Fin n) (Fin n) K, (P * M * Q) i j = M ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩ := by
    intro M
    have hPM : ∀ t : Fin n, (P * M) i t = M ⟨i.1, by omega⟩ t := fun t => by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i.1, by omega⟩]
      · simp [P]
      · intro r _ hne; have hval : r.1 ≠ i.1 := fun h => hne (Fin.ext h); simp [P, hval]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨m + j.1, by omega⟩]
    · rw [hPM]; simp [Q]
    · intro t _ hne; have hval : t.1 ≠ m + j.1 := fun h => hne (Fin.ext h); simp [Q, hval]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hP, Matrix.add_apply]
  have h21 : (A₂ Y * (A₁ X)ᵀ) ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩ = 0 := by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ => ?_
    have hhi : ¬ (m ≤ i.1) := by omega
    dsimp only [A₂, LinearMap.coe_mk, AddHom.coe_mk]; simp [hhi]
  have h12 : (A₁ X * (A₂ Y)ᵀ) ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩ = (X * Y) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let emb : Fin m → Fin n := fun k => ⟨m + k.1, by omega⟩
    have hemb_inj : Function.Injective emb := fun k₁ k₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
    have hsub :
        ∑ r : Fin n, A₁ X ⟨i.1, by omega⟩ r * (A₂ Y)ᵀ r ⟨m + j.1, by omega⟩ =
        ∑ r ∈ Finset.univ.image emb, A₁ X ⟨i.1, by omega⟩ r * (A₂ Y)ᵀ r ⟨m + j.1, by omega⟩ := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      by_cases hge : m ≤ r.1
      · exfalso; apply hr; exact Finset.mem_image.mpr ⟨⟨r.1 - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [emb]; omega)⟩
      · dsimp only [A₁, LinearMap.coe_mk, AddHom.coe_mk]; simp [hge]
    rw [hsub, Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmk : m ≤ (emb k).1 := by dsimp [emb]; omega
    have hmj : m ≤ m + j.1 := by omega
    have hsubk : (⟨(emb k).1 - m, by omega⟩ : Fin m) = k := Fin.ext (by dsimp [emb]; omega)
    have hsubj : (⟨m + j.1 - m, by omega⟩ : Fin m) = j := Fin.ext (by change m + j.1 - m = j.1; omega)
    dsimp only [A₁, A₂, Matrix.transpose_apply, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Matrix.of_apply, i.isLt, hmk, hmj, ↓reduceDIte, hsubk, hsubj]
  rw [h12, h21, add_zero]

/-- **`[ADVANCE — EXACT COUPLED GRAPH ANNIHILATION CHARACTERIZATION OVER EVERY FIELD K]`:**
For EVERY field `K`, EVERY `n ≥ 2`, and EVERY linear map `Φ : Mat_n(K) →ₗ[K] Mat_n(K)`:
the coupled cross-product `A₁ * Φ(A₂) + A₂ * Φ(A₁)` vanishes identically on `Mat_n(K)` if and only
if `Φ = 0`! -/
theorem coupled_graph_annihilation_iff_zero {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (Φ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K) :
    (∀ A B : Matrix (Fin n) (Fin n) K, A * Φ B + B * Φ A = 0) ↔ Φ = 0 := by
  constructor
  · intro hall
    -- Let `M := Φ 1`. Setting `A = 1` gives `Φ B = - (B * M)`.
    have hΦ_eq : ∀ B : Matrix (Fin n) (Fin n) K, Φ B = -(B * Φ 1) := fun B => by
      have h := hall 1 B
      rw [Matrix.one_mul] at h
      exact eq_neg_of_add_eq_zero_left h
    -- Wait: setting `A = B = 1` gives `2 * Φ 1 = 0`, and for general `A, B`, `A * B * Φ 1 + B * A * Φ 1 = 0`!
    -- Even better (char-free!): for any `i ≠ j`, take `A = E_{i, i}`, `B = E_{i, j}`:
    -- `A * B = E_{i, j}` while `B * A = 0`! So `E_{i, j} * Φ 1 = 0` for all `i ≠ j` -> `Φ 1 = 0`!
    have hM0 : Φ 1 = 0 := by
      ext r c
      -- Pick `i ≠ r` (possible since `n ≥ 2`!)
      have hex : ∃ i : Fin n, i ≠ r := by
        by_cases hr0 : r.1 = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp [hr0] at this⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
      obtain ⟨i, hir⟩ := hex
      let A : Matrix (Fin n) (Fin n) K := Matrix.single i i 1
      let B : Matrix (Fin n) (Fin n) K := Matrix.single i r 1
      have hAB : A * B = Matrix.single i r 1 := by
        ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp only [A, B, Matrix.single, Matrix.of_apply]
          by_cases h1 : i = a <;> by_cases h2 : r = b <;> simp [h1, h2]
        · intro k _ hki; simp [A, Matrix.single, hki.symm]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      have hBA : B * A = 0 := by
        ext a b; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ => ?_
        simp only [A, B, Matrix.single, Matrix.of_apply]
        by_cases h1 : i = a ∧ r = k
        · have hne : i ≠ k := h1.2 ▸ hir
          simp [hne]
        · simp [h1]
      have h0 := hall A B
      rw [hΦ_eq B, hΦ_eq A, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hAB, hBA, Matrix.zero_mul, neg_zero, add_zero, neg_eq_zero] at h0
      have hent := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i c) h0
      rw [Matrix.mul_apply, Finset.sum_eq_single r] at hent
      · simpa [Matrix.single] using hent
      · intro k _ hkr; simp [Matrix.single, hkr.symm]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    ext B i j
    rw [hΦ_eq B, hM0, Matrix.mul_zero, neg_zero]; rfl
  · rintro rfl A B; simp

end SharpExtractionAndCoupled

/-! ## Section 3: `[FLAGSHIP WALLS]` Exact Sharp `c_{3→2} = 2` Affine-Erasure Wall -/

section SharpCubicErasureWall

/-- Left quadratic factor `u(y) = y₀ y₁ + y₂` of the sharp 6-variable cubic wall `f₁`. -/
def deg3WallLeft (y : Fin 6 → ZMod 2) : ZMod 2 := y 0 * y 1 + y 2

/-- Right quadratic factor `v(y) = y₀ y₃ + y₁ y₅ + y₄` of the sharp 6-variable cubic wall `f₁`. -/
def deg3WallRight (y : Fin 6 → ZMod 2) : ZMod 2 := y 0 * y 3 + y 1 * y 5 + y 4

/-- Explicit 6-variable degree-3 product `f₁(y) = (y₀ y₁ + y₂)(y₀ y₃ + y₁ y₅ + y₄)`
proving the exact `c_{3→2} = 2` affine-erasure wall. -/
def deg3WallFn (y : Fin 6 → ZMod 2) : ZMod 2 := deg3WallLeft y * deg3WallRight y

lemma deg3WallFn_expand (y : Fin 6 → ZMod 2) :
    deg3WallFn y =
      y 0 * y 1 * y 3 + y 0 * y 1 * y 5 + y 0 * y 1 * y 4 +
      y 0 * y 2 * y 3 + y 1 * y 2 * y 5 + y 2 * y 4 := by
  unfold deg3WallFn deg3WallLeft deg3WallRight
  have h0 : y 0 * y 0 = y 0 := zmod2_mul_self _
  have h1 : y 1 * y 1 = y 1 := zmod2_mul_self _
  calc (y 0 * y 1 + y 2) * (y 0 * y 3 + y 1 * y 5 + y 4)
      = (y 0 * y 0) * y 1 * y 3 + y 0 * (y 1 * y 1) * y 5 + y 0 * y 1 * y 4 +
        y 0 * y 2 * y 3 + y 1 * y 2 * y 5 + y 2 * y 4 := by ring
    _ = y 0 * y 1 * y 3 + y 0 * y 1 * y 5 + y 0 * y 1 * y 4 +
        y 0 * y 2 * y 3 + y 1 * y 2 * y 5 + y 2 * y 4 := by rw [h0, h1]

lemma deg3Wall_degrees :
    IsDegLe 2 deg3WallLeft ∧ IsDegLe 2 deg3WallRight ∧ IsDegLe 3 deg3WallFn := by
  have hlin : ∀ i : Fin 6, IsDegLe 1 (fun y : Fin 6 → ZMod 2 => y i) := fun i =>
    isDegLe_linear 1 le_rfl (coordLin i)
  have hmul2 : ∀ i j : Fin 6, IsDegLe 2 (fun y : Fin 6 → ZMod 2 => y i * y j) := fun i j =>
    isDegLe_mul (hlin i) (hlin j)
  have hmul3 : ∀ i j k : Fin 6, IsDegLe 3 (fun y : Fin 6 → ZMod 2 => y i * y j * y k) := fun i j k =>
    isDegLe_mul (hmul2 i j) (hlin k)
  refine ⟨?_, ?_, ?_⟩
  · exact isDegLe_add (hmul2 0 1) (isDegLe_mono (by omega) (hlin 2))
  · exact isDegLe_add (isDegLe_add (hmul2 0 3) (hmul2 1 5)) (isDegLe_mono (by omega) (hlin 4))
  · have heq : deg3WallFn = fun y =>
        y 0 * y 1 * y 3 + y 0 * y 1 * y 5 + y 0 * y 1 * y 4 +
        y 0 * y 2 * y 3 + y 1 * y 2 * y 5 + y 2 * y 4 := funext deg3WallFn_expand
    rw [heq]
    exact isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_add
      (hmul3 0 1 3) (hmul3 0 1 5)) (hmul3 0 1 4)) (hmul3 0 2 3)) (hmul3 1 2 5))
      (isDegLe_mono (by omega) (hmul2 2 4))

/-- Explicit 3-linear permanent for a monomial `y i * y j * y k` over `𝔽₂`. -/
def perm3 (i j k : Fin 6) (a b c : Fin 6 → ZMod 2) : ZMod 2 :=
  a i * b j * c k + a i * b k * c j + a j * b i * c k +
  a j * b k * c i + a k * b i * c j + a k * b j * c i

lemma f2Deriv_three_mon3 (i j k : Fin 6) (a b c x : Fin 6 → ZMod 2) :
    f2Deriv a (f2Deriv b (f2Deriv c (fun y : Fin 6 → ZMod 2 => y i * y j * y k))) x =
      perm3 i j k a b c := by
  have h1 : ∀ y : Fin 6 → ZMod 2,
      f2Deriv c (fun z : Fin 6 → ZMod 2 => z i * z j * z k) y =
        (c i * y j * y k + y i * c j * y k + y i * y j * c k) +
        (c i * c j * y k + c i * y j * c k + y i * c j * c k + c i * c j * c k) := fun y => by
    simp only [f2Deriv, Pi.add_apply]
    calc (y i + c i) * (y j + c j) * (y k + c k) + y i * y j * y k
        = (y i * y j * y k + y i * y j * y k) +
          ((c i * y j * y k + y i * c j * y k + y i * y j * c k) +
           (c i * c j * y k + c i * y j * c k + y i * c j * c k + c i * c j * c k)) := by ring
      _ = _ := by rw [zmod2_add_self, zero_add]
  have h2 : ∀ y : Fin 6 → ZMod 2,
      f2Deriv b (f2Deriv c (fun z : Fin 6 → ZMod 2 => z i * z j * z k)) y =
        (c i * b j * y k + c i * y j * b k + b i * c j * y k + y i * c j * b k +
         b i * y j * c k + y i * b j * c k) +
        (c i * b j * b k + b i * c j * b k + b i * b j * c k +
         c i * c j * b k + c i * b j * c k + b i * c j * c k) := fun y => by
    change f2Deriv c (fun z => z i * z j * z k) (y + b) + f2Deriv c (fun z => z i * z j * z k) y = _
    rw [h1 (y + b), h1 y]
    simp only [Pi.add_apply]
    set S := c i * y j * y k + y i * c j * y k + y i * y j * c k +
      c i * c j * y k + c i * y j * c k + y i * c j * c k + c i * c j * c k
    calc (c i * (y j + b j) * (y k + b k) + (y i + b i) * c j * (y k + b k) +
            (y i + b i) * (y j + b j) * c k) +
          (c i * c j * (y k + b k) + c i * (y j + b j) * c k + (y i + b i) * c j * c k + c i * c j * c k) +
          ((c i * y j * y k + y i * c j * y k + y i * y j * c k) +
           (c i * c j * y k + c i * y j * c k + y i * c j * c k + c i * c j * c k))
        = (S + S) +
          ((c i * b j * y k + c i * y j * b k + b i * c j * y k + y i * c j * b k +
            b i * y j * c k + y i * b j * c k) +
           (c i * b j * b k + b i * c j * b k + b i * b j * c k +
            c i * c j * b k + c i * b j * c k + b i * c j * c k)) := by dsimp only [S]; ring
      _ = _ := by rw [zmod2_add_self, zero_add]
  change f2Deriv b (f2Deriv c (fun z => z i * z j * z k)) (x + a) +
      f2Deriv b (f2Deriv c (fun z => z i * z j * z k)) x = perm3 i j k a b c
  rw [h2 (x + a), h2 x]
  simp only [Pi.add_apply, perm3]
  set T := c i * b j * x k + c i * x j * b k + b i * c j * x k + x i * c j * b k +
    b i * x j * c k + x i * b j * c k + c i * b j * b k + b i * c j * b k +
    b i * b j * c k + c i * c j * b k + c i * b j * c k + b i * c j * c k
  calc (c i * b j * (x k + a k) + c i * (x j + a j) * b k + b i * c j * (x k + a k) +
          (x i + a i) * c j * b k + b i * (x j + a j) * c k + (x i + a i) * b j * c k) +
        (c i * b j * b k + b i * c j * b k + b i * b j * c k +
         c i * c j * b k + c i * b j * c k + b i * c j * c k) +
        ((c i * b j * x k + c i * x j * b k + b i * c j * x k + x i * c j * b k +
          b i * x j * c k + x i * b j * c k) +
         (c i * b j * b k + b i * c j * b k + b i * b j * c k +
          c i * c j * b k + c i * b j * c k + b i * c j * c k))
      = (T + T) + (a i * b j * c k + a i * b k * c j + a j * b i * c k +
          a j * b k * c i + a k * b i * c j + a k * b j * c i) := by dsimp only [T]; ring
    _ = _ := by rw [zmod2_add_self, zero_add]

lemma f2Deriv_three_deg3WallFn (a b c x : Fin 6 → ZMod 2) :
    f2Deriv a (f2Deriv b (f2Deriv c deg3WallFn)) x =
      perm3 0 1 3 a b c + perm3 0 1 5 a b c + perm3 0 1 4 a b c +
      perm3 0 2 3 a b c + perm3 1 2 5 a b c := by
  have heq : deg3WallFn =
      ((((((fun y : Fin 6 → ZMod 2 => y 0 * y 1 * y 3) +
            fun y => y 0 * y 1 * y 5) +
            fun y => y 0 * y 1 * y 4) +
            fun y => y 0 * y 2 * y 3) +
            fun y => y 1 * y 2 * y 5) +
            fun y => y 2 * y 4) := funext deg3WallFn_expand
  have h24 : f2Deriv a (f2Deriv b (f2Deriv c (fun y : Fin 6 → ZMod 2 => y 2 * y 4))) x = 0 := by
    have hdeg : IsDegLe 2 (fun y : Fin 6 → ZMod 2 => y 2 * y 4) :=
      isDegLe_mul (isDegLe_linear 1 le_rfl (coordLin 2)) (isDegLe_linear 1 le_rfl (coordLin 4))
    exact hdeg ![a, b, c] x
  rw [heq]
  simp only [f2Deriv_add, Pi.add_apply, f2Deriv_three_mon3, h24, add_zero]

/-- **`[FLAGSHIP WALL — EXACT SINGLE-GATE c_{3→2} = 2 AFFINE-ERASURE WALL]`:**
The 6-variable cubic product `deg3WallFn(y) = (y₀ y₁ + y₂)(y₀ y₃ + y₁ y₅ + y₄)` has:
1. `IsDegLe 2 deg3WallLeft`, `IsDegLe 2 deg3WallRight`, `IsDegLe 3 deg3WallFn`;
2. Drops to `IsDegLe 2` in `2` cuts (`y₀ = y₂ = 0`);
3. **Resists EVERY codimension-`≤ 1` affine subspace `x₀ + V` (`5 ≤ finrank V`)** for dropping to `IsDegLe 2`! -/
theorem deg3_single_gate_resists_one_affine_cut :
    (IsDegLe 2 deg3WallLeft ∧ IsDegLe 2 deg3WallRight ∧ IsDegLe 3 deg3WallFn) ∧
    (∃ V₂ : Submodule (ZMod 2) (Fin 6 → ZMod 2),
      6 - finrank (ZMod 2) V₂ ≤ 2 ∧
      IsDegLe 2 (fun y : V₂ => deg3WallFn y.1)) ∧
    (∀ (V : Submodule (ZMod 2) (Fin 6 → ZMod 2)) (x₀ : Fin 6 → ZMod 2),
      6 - finrank (ZMod 2) V ≤ 1 →
      ¬ IsDegLe 2 (fun y : V => deg3WallFn (y.1 + x₀))) := by
  refine ⟨deg3Wall_degrees, ?_, ?_⟩
  · -- Upper bound: 2 cuts `y 0 = 0` and `y 2 = 0` make `deg3WallLeft = 0`, hence `deg3WallFn = 0`!
    let V₂ : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
      LinearMap.ker (coordLin (0 : Fin 6)) ⊓ LinearMap.ker (coordLin (2 : Fin 6))
    refine ⟨V₂, ?_, ?_⟩
    · let π₂ : (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
        { toFun := fun y i => if i = 0 then y 0 else y 2
          map_add' := fun _ _ => by funext i; simp only [Pi.add_apply]; split_ifs <;> rfl
          map_smul' := fun _ _ => by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl }
      have hker : LinearMap.ker π₂ = V₂ := by
        ext y; simp only [LinearMap.mem_ker, V₂, Submodule.mem_inf, coordLin, LinearMap.coe_mk, AddHom.coe_mk]
        constructor
        · intro h; exact ⟨by simpa [π₂] using congrFun h 0, by simpa [π₂] using congrFun h 1⟩
        · rintro ⟨h0, h2⟩; funext i; fin_cases i <;> simp [π₂, h0, h2]
      have hrn := LinearMap.finrank_range_add_finrank_ker π₂
      have hrg : finrank (ZMod 2) (LinearMap.range π₂) ≤ 2 := by
        have h := Submodule.finrank_le (LinearMap.range π₂); simpa [Module.finrank_fin_fun] using h
      rw [hker, Module.finrank_fin_fun] at hrn; omega
    · have h0 : (fun y : V₂ => deg3WallFn y.1) = fun _ => 0 := by
        funext y
        have hy0 : y.1 0 = 0 := y.2.1
        have hy2 : y.1 2 = 0 := y.2.2
        simp [deg3WallFn, deg3WallLeft, hy0, hy2]
      rw [h0]; exact isDegLe_const 2 0
  · -- Lower bound: EVERY codim ≤ 1 subspace `V` contains `a, b, c ∈ V` with 3rd derivative `= 1`!
    intro V x₀ hcodim hdeg2
    -- Any `V ≤ 𝔽₂^6` with `6 - finrank V ≤ 1` contains `ker L` for some `L : (Fin 6 → ZMod 2) →ₗ ZMod 2`!
    have hexL : ∃ L : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2, LinearMap.ker L ≤ V := by
      by_cases htop : V = ⊤
      · exact ⟨0, by rw [htop]; exact le_top⟩
      · have hdimV : finrank (ZMod 2) V = 5 := by
          have hlt : finrank (ZMod 2) V < 6 := by
            by_contra hge
            have hle : finrank (ZMod 2) V ≤ 6 := by
              have h := Submodule.finrank_le V; rwa [Module.finrank_fin_fun] at h
            exact htop (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))
          omega
        have hq : finrank (ZMod 2) ((Fin 6 → ZMod 2) ⧸ V) = 1 := by
          have h := Submodule.finrank_quotient_add_finrank V
          rw [Module.finrank_fin_fun] at h; omega
        let eQ : ((Fin 6 → ZMod 2) ⧸ V) ≃ₗ[ZMod 2] (Fin 1 → ZMod 2) := finEquivOfFinrankEq hq
        let L : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (coordLin (0 : Fin 1)).comp (eQ.toLinearMap.comp V.mkQ)
        refine ⟨L, fun y hy => ?_⟩
        have hL0 : L y = 0 := hy
        have heq0 : eQ (V.mkQ y) = 0 := by funext i; fin_cases i; exact hL0
        have hmk0 : V.mkQ y = 0 := eQ.injective (by simpa using heq0)
        exact (Submodule.Quotient.mk_eq_zero V).mp hmk0
    obtain ⟨L, hker_le⟩ := hexL
    -- Sufficient: find `a, b, c ∈ ker L` with `f2Deriv a (f2Deriv b (f2Deriv c deg3WallFn)) x₀ = 1`!
    suffices hex : ∃ a b c : Fin 6 → ZMod 2, L a = 0 ∧ L b = 0 ∧ L c = 0 ∧
        perm3 0 1 3 a b c + perm3 0 1 5 a b c + perm3 0 1 4 a b c +
        perm3 0 2 3 a b c + perm3 1 2 5 a b c = 1 by
      obtain ⟨a, b, c, ha, hb, hc, hval⟩ := hex
      have h0 := hdeg2 ![⟨a, hker_le ha⟩, ⟨b, hker_le hb⟩, ⟨c, hker_le hc⟩] 0
      have hcomp := f2DerivIter_comp_affine V.subtype x₀
        (![⟨a, hker_le ha⟩, ⟨b, hker_le hb⟩, ⟨c, hker_le hc⟩] : Fin 3 → V) deg3WallFn 0
      change f2DerivIter (![⟨a, hker_le ha⟩, ⟨b, hker_le hb⟩, ⟨c, hker_le hc⟩] : Fin 3 → V)
        (fun z : V => deg3WallFn (V.subtype z + x₀)) 0 = 0 at h0
      rw [hcomp] at h0
      change f2Deriv a (f2Deriv b (f2Deriv c deg3WallFn)) (0 + x₀) = 0 at h0
      rw [zero_add, f2Deriv_three_deg3WallFn, hval] at h0
      exact absurd h0 (by decide)
    -- Pure algebraic witness construction in terms of `c_i := L (Pi.single i 1)`!
    let e : Fin 6 → (Fin 6 → ZMod 2) := fun i => Pi.single i 1
    let w : Fin 6 → ZMod 2 := fun i => L (e i)
    -- Helper: evaluate `T₁(a, b, c)` cleanly on `e i` and sums of `e i`
    rcases zmod2_eq_zero_or_one (w 4) with hw4 | hw4
    · -- Case 1: `w 4 = 0`, so `e 4 ∈ ker L`!
      rcases zmod2_eq_zero_or_one (w 0) with hw0 | hw0 <;>
      rcases zmod2_eq_zero_or_one (w 1) with hw1 | hw1
      · -- (w 0, w 1) = (0, 0): take `e 0, e 1, e 4`!
        refine ⟨e 0, e 1, e 4, hw0, hw1, hw4, ?_⟩; decide
      · -- (w 0, w 1) = (0, 1):
        rcases zmod2_eq_zero_or_one (w 2) with hw2 | hw2
        · rcases zmod2_eq_zero_or_one (w 3) with hw3 | hw3
          · -- `w 0 = w 2 = w 3 = 0`: take `e 0, e 2, e 3`!
            refine ⟨e 0, e 2, e 3, hw0, hw2, hw3, ?_⟩; decide
          · -- `w 3 = 1`: take `e 0, e 1 + e 3, e 4`!
            refine ⟨e 0, e 1 + e 3, e 4, hw0, by rw [map_add]; change w 1 + w 3 = 0; rw [hw1, hw3]; rfl, hw4, ?_⟩
            decide
        · -- `w 2 = 1`: take `e 0, e 1 + e 2, e 4`!
          refine ⟨e 0, e 1 + e 2, e 4, hw0, by rw [map_add]; change w 1 + w 2 = 0; rw [hw1, hw2]; rfl, hw4, ?_⟩
          decide
      · -- (w 0, w 1) = (1, 0):
        rcases zmod2_eq_zero_or_one (w 2) with hw2 | hw2
        · rcases zmod2_eq_zero_or_one (w 5) with hw5 | hw5
          · -- `w 1 = w 2 = w 5 = 0`: take `e 1, e 2, e 5`!
            refine ⟨e 1, e 2, e 5, hw1, hw2, hw5, ?_⟩; decide
          · -- `w 5 = 1`: take `e 0 + e 5, e 1, e 4`!
            refine ⟨e 0 + e 5, e 1, e 4, by rw [map_add]; change w 0 + w 5 = 0; rw [hw0, hw5]; rfl, hw1, hw4, ?_⟩
            decide
        · -- `w 2 = 1`: take `e 0 + e 2, e 1, e 4`!
          refine ⟨e 0 + e 2, e 1, e 4, by rw [map_add]; change w 0 + w 2 = 0; rw [hw0, hw2]; rfl, hw1, hw4, ?_⟩
          decide
      · -- (w 0, w 1) = (1, 1): `e 0 + e 1 ∈ ker L`!
        have h01 : L (e 0 + e 1) = 0 := by rw [map_add]; change w 0 + w 1 = 0; rw [hw0, hw1]; rfl
        rcases zmod2_eq_zero_or_one (w 2) with hw2 | hw2
        · rcases zmod2_eq_zero_or_one (w 3) with hw3 | hw3
          · -- `w 2 = w 3 = 0`: take `e 0 + e 1, e 2, e 3`!
            refine ⟨e 0 + e 1, e 2, e 3, h01, hw2, hw3, ?_⟩; decide
          · -- `w 3 = 1`: take `e 0 + e 3, e 0 + e 1, e 4`!
            refine ⟨e 0 + e 3, e 0 + e 1, e 4, by rw [map_add]; change w 0 + w 3 = 0; rw [hw0, hw3]; rfl, h01, hw4, ?_⟩
            decide
        · -- `w 2 = 1`: take `e 0 + e 2, e 0 + e 1, e 4`!
          refine ⟨e 0 + e 2, e 0 + e 1, e 4, by rw [map_add]; change w 0 + w 2 = 0; rw [hw0, hw2]; rfl, h01, hw4, ?_⟩
          decide
    · -- Case 2: `w 4 = 1`! Take `v_0 = e 0 + w 0 • e 4`, `v_2 = e 2 + w 2 • e 4`, `v_3 = e 3 + w 3 • e 4`!
      -- All three have coordinate `1` equal to `0`, so ONLY `perm3 0 2 3` survives = `1`!
      let v0 : Fin 6 → ZMod 2 := e 0 + w 0 • e 4
      let v2 : Fin 6 → ZMod 2 := e 2 + w 2 • e 4
      let v3 : Fin 6 → ZMod 2 := e 3 + w 3 • e 4
      have hLv : ∀ i : Fin 6, L (e i + w i • e 4) = 0 := fun i => by
        rw [map_add, map_smul]; change w i + w i * w 4 = 0; rw [hw4, mul_one, zmod2_add_self]
      refine ⟨v0, v2, v3, hLv 0, hLv 2, hLv 3, ?_⟩
      have hv0 : v0 0 = 1 ∧ v0 1 = 0 ∧ v0 2 = 0 ∧ v0 3 = 0 := by
        simp [v0, e]
      have hv2 : v2 0 = 0 ∧ v2 1 = 0 ∧ v2 2 = 1 ∧ v2 3 = 0 := by
        simp [v2, e]
      have hv3 : v3 0 = 0 ∧ v3 1 = 0 ∧ v3 2 = 0 ∧ v3 3 = 1 := by
        simp [v3, e]
      simp [perm3, hv0.1, hv0.2.1, hv0.2.2.1, hv0.2.2.2,
        hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2,
        hv3.1, hv3.2.1, hv3.2.2.1, hv3.2.2.2]

/-- Block projection of `Fin (6 * t) → ZMod 2` onto the `b`-th 6-coordinate block. -/
def blockProj6 (t : ℕ) (b : Fin t) : (Fin (6 * t) → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2) where
  toFun z j := z ⟨6 * b.1 + j.1, by
    have hb : b.1 + 1 ≤ t := b.isLt
    have hj : j.1 < 6 := j.isLt
    have : 6 * (b.1 + 1) ≤ 6 * t := Nat.mul_le_mul_left 6 hb
    omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **`[FLAGSHIP WALL — UNIVERSAL LINEAR COEFFICIENT 2t FOR SIMULTANEOUS CUBIC AFFINE ERASURE]`:**
For EVERY `t : ℕ`, the `t` disjoint copies `z ↦ deg3WallFn (blockProj6 t b z)` (`b : Fin t`)
on `𝔽₂^{6t}` resist **EVERY** affine subspace `x₀ + V` of codimension **`< 2 * t`** for
simultaneously dropping all `t` functions to `IsDegLe 2`!
This proves optimality of the universal linear coefficient `2 * t` for simultaneous degree-3
to degree-2 affine erasure in general ambient dimension (`6 t` variables; inside the `2 n²`-variable
`MM_n` domain, `6 t ≤ 2 n²` accommodates `t ≤ n² / 3`, not `n² / 2`). Constructing an `MCProgram`
with `cubicSpanDim = t` from these `t` disjoint copies is an elementary separate step not
formalized in this theorem. -/
theorem deg3_disjoint_copies_resist_lt_2t_affine_cuts (t : ℕ)
    (V : Submodule (ZMod 2) (Fin (6 * t) → ZMod 2))
    (x₀ : Fin (6 * t) → ZMod 2)
    (hcodim : 6 * t - finrank (ZMod 2) V < 2 * t) :
    ∃ b : Fin t, ¬ IsDegLe 2 (fun y : V => deg3WallFn (blockProj6 t b (y.1 + x₀))) := by
  classical
  -- Map `V` into `∏ b : Fin t, R b` where `R b := V.map (blockProj6 t b)`!
  let R : Fin t → Submodule (ZMod 2) (Fin 6 → ZMod 2) := fun b => V.map (blockProj6 t b)
  let pack : V →ₗ[ZMod 2] (∀ b : Fin t, R b) :=
    { toFun := fun y b => ⟨blockProj6 t b y.1, y.1, y.2, rfl⟩
      map_add' := fun _ _ => by funext b; exact Subtype.ext (map_add (blockProj6 t b) _ _)
      map_smul' := fun s _ => by funext b; exact Subtype.ext (map_smul (blockProj6 t b) s _) }
  have hpack_inj : Function.Injective pack := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    apply Subtype.ext; funext idx
    let b : Fin t := ⟨idx.1 / 6, Nat.div_lt_of_lt_mul (by omega)⟩
    let j : Fin 6 := ⟨idx.1 % 6, Nat.mod_lt _ (by omega)⟩
    have hbj : blockProj6 t b y.1 j = 0 := by
      have hb0 := congrArg Subtype.val (congrFun hy b)
      exact congrFun hb0 j
    have hidx : (⟨6 * b.1 + j.1, by
        have hb : b.1 + 1 ≤ t := b.isLt; have hj : j.1 < 6 := j.isLt
        have : 6 * (b.1 + 1) ≤ 6 * t := Nat.mul_le_mul_left 6 hb; omega⟩ : Fin (6 * t)) = idx := by
      apply Fin.ext; dsimp [b, j]; exact Nat.div_add_mod idx.1 6
    have hy0 : y.1 idx = 0 := by simpa only [blockProj6, LinearMap.coe_mk, AddHom.coe_mk, hidx] using hbj
    exact hy0
  have hdimV_le : finrank (ZMod 2) V ≤ ∑ b : Fin t, finrank (ZMod 2) (R b) := by
    calc finrank (ZMod 2) V
        = finrank (ZMod 2) (LinearMap.range pack) := (LinearMap.finrank_range_of_inj hpack_inj).symm
      _ ≤ finrank (ZMod 2) (∀ b : Fin t, R b) := Submodule.finrank_le _
      _ = ∑ b : Fin t, finrank (ZMod 2) (R b) := Module.finrank_pi_fintype (ZMod 2)
  have hR_le : ∀ b : Fin t, finrank (ZMod 2) (R b) ≤ 6 := fun b => by
    have h := Submodule.finrank_le (R b); rwa [Module.finrank_fin_fun] at h
  have hsum_codim : ∑ b : Fin t, (6 - finrank (ZMod 2) (R b)) < 2 * t := by
    have hadd : (∑ b : Fin t, (6 - finrank (ZMod 2) (R b))) + (∑ b : Fin t, finrank (ZMod 2) (R b)) = 6 * t := by
      rw [← Finset.sum_add_distrib]
      calc ∑ b : Fin t, ((6 - finrank (ZMod 2) (R b)) + finrank (ZMod 2) (R b))
          = ∑ _b : Fin t, 6 := Finset.sum_congr rfl fun b _ => Nat.sub_add_cancel (hR_le b)
        _ = 6 * t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    omega
  -- By pigeonhole, some block `b₀` has `6 - finrank (R b₀) ≤ 1`!
  have hex_b : ∃ b : Fin t, 6 - finrank (ZMod 2) (R b) ≤ 1 := by
    by_contra hall; push Not at hall
    have hge : 2 * t ≤ ∑ b : Fin t, (6 - finrank (ZMod 2) (R b)) := by
      calc 2 * t = ∑ _b : Fin t, 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        _ ≤ ∑ b : Fin t, (6 - finrank (ZMod 2) (R b)) := Finset.sum_le_sum fun b _ => hall b
    omega
  obtain ⟨b₀, hb₀⟩ := hex_b
  refine ⟨b₀, fun hdeg2 => ?_⟩
  -- Pull back along a linear right inverse `sec : R b₀ →ₗ V` of `blockProj6 t b₀|_V`!
  let projV : V →ₗ[ZMod 2] R b₀ :=
    { toFun := fun y => ⟨blockProj6 t b₀ y.1, y.1, y.2, rfl⟩
      map_add' := fun _ _ => Subtype.ext (map_add (blockProj6 t b₀) _ _)
      map_smul' := fun s _ => Subtype.ext (map_smul (blockProj6 t b₀) s _) }
  have hsurj : Function.Surjective projV := by
    rintro ⟨w, v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩
  obtain ⟨sec, hsec⟩ := LinearMap.exists_rightInverse_of_surjective projV (LinearMap.range_eq_top.mpr hsurj)
  have hdeg_R : IsDegLe 2 (fun u : R b₀ => deg3WallFn (u.1 + blockProj6 t b₀ x₀)) := by
    have heq : (fun u : R b₀ => deg3WallFn (u.1 + blockProj6 t b₀ x₀)) =
        fun u : R b₀ => (fun y : V => deg3WallFn (blockProj6 t b₀ (y.1 + x₀))) (sec u) := by
      funext u
      have hu : blockProj6 t b₀ (sec u).1 = u.1 := congrArg Subtype.val (LinearMap.congr_fun hsec u)
      dsimp only
      rw [map_add (blockProj6 t b₀), hu]
    rw [heq]
    exact isDegLe_comp_linear sec (f := fun y : V => deg3WallFn (blockProj6 t b₀ (y.1 + x₀))) hdeg2
  exact deg3_single_gate_resists_one_affine_cut.2.2 (R b₀) (blockProj6 t b₀ x₀) hb₀ hdeg_R

end SharpCubicErasureWall

/-! ## Section 4: Alternating Rank Parity, Arbitrary-Field Bounded-Slice-Rank 3-Form Kernel Theorem, & Prefix-Telescoping `polarForm` Rank -/

section AlternatingFormsAndTelescoping

/-- Skew-symmetry of any alternating bilinear map `B : E →ₗ[K] E →ₗ[K] K` over EVERY field `K`. -/
lemma alternating_skew {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (B : E →ₗ[K] E →ₗ[K] K) (halt : ∀ x, B x x = 0) (x y : E) :
    B y x = -(B x y) := by
  have h := halt (x + y)
  simp only [map_add, LinearMap.add_apply, halt x, halt y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Over EVERY field `K`, the rank of an alternating bilinear map `B : E →ₗ[K] E →ₗ[K] K` is ALWAYS even! -/
theorem even_finrank_range_alternating {K : Type*} [Field K] :
    ∀ (d : ℕ) {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
      (_hd : finrank K E = d)
      (B : E →ₗ[K] E →ₗ[K] K) (_halt : ∀ x, B x x = 0),
      Even (finrank K (LinearMap.range B)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro E _ _ _ hd B halt
      by_cases h0 : B = 0
      · subst h0; rw [LinearMap.range_zero, finrank_bot]; exact ⟨0, rfl⟩
      · have hex : ∃ u v : E, B u v ≠ 0 := by
          by_contra hall; push Not at hall
          apply h0; ext u v; exact hall u v
        obtain ⟨u, v, huv⟩ := hex
        -- Orthogonal complement `H = ker (B u) ⊓ ker (B v)` has `finrank H = d - 2`!
        let H : Submodule K E := LinearMap.ker (B u) ⊓ LinearMap.ker (B v)
        let φ : E →ₗ[K] (Fin 2 → K) :=
          { toFun := fun x i => if i = 0 then B u x else B v x
            map_add' := fun x y => by funext i; simp only [Pi.add_apply, map_add]; split_ifs <;> rfl
            map_smul' := fun c x => by funext i; simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl }
        have hker_φ : LinearMap.ker φ = H := by
          ext x; simp only [LinearMap.mem_ker, H, Submodule.mem_inf]
          constructor
          · intro h; exact ⟨by simpa [φ] using congrFun h 0, by simpa [φ] using congrFun h 1⟩
          · rintro ⟨h1, h2⟩; funext i; fin_cases i <;> simp [φ, h1, h2]
        have hsurj_φ : Function.Surjective φ := fun w => by
          let x : E := ((B v u)⁻¹ * w 1) • u + ((B u v)⁻¹ * w 0) • v
          have hvu : B v u ≠ 0 := by rw [alternating_skew B halt]; exact neg_ne_zero.mpr huv
          refine ⟨x, ?_⟩
          funext i; fin_cases i
          · change B u x = w 0
            simp only [x, map_add, map_smul, halt u, smul_eq_mul, mul_zero, zero_add]
            rw [mul_comm _ (w 0), mul_assoc, inv_mul_cancel₀ huv, mul_one]
          · change B v x = w 1
            simp only [x, map_add, map_smul, halt v, smul_eq_mul, mul_zero, add_zero]
            rw [mul_comm _ (w 1), mul_assoc, inv_mul_cancel₀ hvu, mul_one]
        have hH_dim : finrank K H + 2 = d := by
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          rw [LinearMap.range_eq_top.mpr hsurj_φ, finrank_top, Module.finrank_fin_fun, hker_φ, hd] at hrn
          omega
        -- Restrict `B` to `H`: `B_H : H →ₗ H →ₗ K`
        let BH : H →ₗ[K] H →ₗ[K] K :=
          { toFun := fun x => (B x.1).comp H.subtype
            map_add' := fun x y => by ext z; change B (x.1 + y.1) z.1 = B x.1 z.1 + B y.1 z.1; rw [map_add]; rfl
            map_smul' := fun c x => by ext z; change B (c • x.1) z.1 = c * B x.1 z.1; rw [map_smul]; rfl }
        have hBH_alt : ∀ x : H, BH x x = 0 := fun x => halt x.1
        have hBH_even : Even (finrank K (LinearMap.range BH)) :=
          ih (finrank K H) (by omega) rfl BH hBH_alt
        -- Show `ker B ≃ₗ[K] ker BH`, so `finrank (range B) = finrank (range BH) + 2`!
        have hker_le_H : LinearMap.ker B ≤ H := fun x hx => by
          have hBx : B x = 0 := hx
          have hux : B u x = 0 := by rw [alternating_skew B halt, hBx]; simp
          have hvx : B v x = 0 := by rw [alternating_skew B halt, hBx]; simp
          exact ⟨hux, hvx⟩
        have hker_eq : ∀ x : H, x ∈ LinearMap.ker BH ↔ x.1 ∈ LinearMap.ker B := fun x => by
          constructor
          · intro hx
            ext y
            -- Decompose `y = a • u + b • v + h` with `h ∈ H`!
            have hvu : B v u ≠ 0 := by rw [alternating_skew B halt]; exact neg_ne_zero.mpr huv
            let a : K := (B v u)⁻¹ * B v y
            let b : K := (B u v)⁻¹ * B u y
            let h : E := y - (a • u + b • v)
            have hh_mem : h ∈ H := by
              constructor
              · change B u h = 0
                simp only [h, map_sub, map_add, map_smul, halt u, smul_eq_mul, mul_zero, zero_add, b]
                rw [mul_comm _ (B u y), mul_assoc, inv_mul_cancel₀ huv, mul_one, sub_self]
              · change B v h = 0
                simp only [h, map_sub, map_add, map_smul, halt v, smul_eq_mul, mul_zero, add_zero, a]
                rw [mul_comm _ (B v y), mul_assoc, inv_mul_cancel₀ hvu, mul_one, sub_self]
            have hy_eq : y = a • u + b • v + h := by simp [h]
            have hxu : B x.1 u = 0 := by rw [alternating_skew B halt, x.2.1, neg_zero]
            have hxv : B x.1 v = 0 := by rw [alternating_skew B halt, x.2.2, neg_zero]
            have hxh : B x.1 h = 0 := LinearMap.congr_fun hx ⟨h, hh_mem⟩
            rw [hy_eq, map_add, map_add, map_smul, map_smul, hxu, hxv, hxh]; simp
          · intro hx; ext z; exact LinearMap.congr_fun hx z.1
        let eKer : LinearMap.ker BH ≃ₗ[K] LinearMap.ker B :=
          { toFun := fun x => ⟨x.1.1, (hker_eq x.1).mp x.2⟩
            invFun := fun x => ⟨⟨x.1, hker_le_H x.2⟩, (hker_eq ⟨x.1, hker_le_H x.2⟩).mpr x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hrnB := LinearMap.finrank_range_add_finrank_ker B
        have hrnBH := LinearMap.finrank_range_add_finrank_ker BH
        rw [hd] at hrnB
        rw [eKer.finrank_eq] at hrnBH
        have hrk_eq : finrank K (LinearMap.range B) = finrank K (LinearMap.range BH) + 2 := by omega
        rw [hrk_eq]
        rcases hBH_even with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩

/-- **`[ADVANCE — ARBITRARY-FIELD BOUNDED-SLICE-RANK ALTERNATING 3-FORM KERNEL THEOREM]`:**
Over **EVERY field `K`** (finite or infinite, any characteristic), let `T : E →ₗ[K] E →ₗ[K] E →ₗ[K] K`
be an alternating trilinear form (`∀ x y, T x x y = 0` and `∀ x y, T x y y = 0`) on a finite-dimensional
space `E`. If every 2-form slice `T a : E →ₗ[K] E →ₗ[K] K` has `finrank K (LinearMap.range (T a)) ≤ M`,
then the kernel `ker T = { a | T a = 0 }` satisfies:
$$ \operatorname{finrank}_K E - \operatorname{finrank}_K (\ker T) \;\le\; (M + 1) \cdot \left(M + \frac{M (M - 1)}{2}\right). $$
Proved in pure elementary linear algebra via our Schur-complement nondegeneracy argument (zero matrices!). -/
theorem alternating_trilinear_bounded_slice_rank_codim_le {K E : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] {M : ℕ}
    (T : E →ₗ[K] E →ₗ[K] E →ₗ[K] K)
    (halt12 : ∀ x y : E, T x x y = 0)
    (halt23 : ∀ x y : E, T x y y = 0)
    (hrk : ∀ a : E, finrank K (LinearMap.range (T a)) ≤ M) :
    finrank K E - finrank K (LinearMap.ker T) ≤ (M + 1) * (M + M * (M - 1) / 2) := by
  classical
  -- Alternatingness in (1,2) and (2,3) gives skew-symmetry in all pairs!
  have hskew23 : ∀ x y z : E, T x z y = -(T x y z) := fun x y z =>
    alternating_skew (T x) (halt23 x) y z
  have hskew12 : ∀ x y z : E, T y x z = -(T x y z) := fun x y z => by
    have h := halt12 (x + y) z
    simp only [map_add, LinearMap.add_apply, halt12 x z, halt12 y z, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hskew13 : ∀ x y z : E, T z y x = -(T x y z) := fun x y z => by
    calc T z y x = -(T y z x) := hskew12 y z x
      _ = -(-(T y x z)) := by rw [hskew23 y x z]
      _ = T y x z := neg_neg _
      _ = -(T x y z) := hskew12 x y z
  -- Choose `a₀ ∈ E` achieving the maximum slice rank `m ≤ M`!
  have hex_max : ∃ a₀ : E, ∀ b : E, finrank K (LinearMap.range (T b)) ≤ finrank K (LinearMap.range (T a₀)) := by
    let S : Set ℕ := { k | ∃ a : E, finrank K (LinearMap.range (T a)) = k }
    have hne : S.Nonempty := ⟨finrank K (LinearMap.range (T 0)), 0, rfl⟩
    have hbdd : BddAbove S := ⟨M, by rintro k ⟨a, rfl⟩; exact hrk a⟩
    let m₀ := sSup S
    have hm₀_mem : m₀ ∈ S := Nat.sSup_mem hne hbdd
    rcases hm₀_mem with ⟨a₀, ha₀⟩
    refine ⟨a₀, fun b => ?_⟩
    rw [ha₀]
    exact le_csSup hbdd ⟨b, rfl⟩
  obtain ⟨a₀, ha₀_max⟩ := hex_max
  set m : ℕ := finrank K (LinearMap.range (T a₀))
  have hm_le_M : m ≤ M := hrk a₀
  let W : Submodule K E := LinearMap.ker (T a₀)
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  have hUW : IsCompl U W := hWU.symm
  have hU_dim : finrank K U = m := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hUW
    have h2 := LinearMap.finrank_range_add_finrank_ker (T a₀)
    change finrank K U + finrank K W = finrank K E at h1
    change m + finrank K W = finrank K E at h2
    omega
  -- `T a₀` is nondegenerate on `U × U`!
  have hU_nondeg : ∀ u ∈ U, (∀ u' ∈ U, T a₀ u u' = 0) → u = 0 := by
    intro u hu h0
    have huW : u ∈ W := by
      change T a₀ u = 0
      ext x
      have hsup : x ∈ U ⊔ W := by rw [hUW.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hsup with ⟨u', hu', w', hw', rfl⟩
      change T a₀ u (u' + w') = 0
      rw [map_add, h0 u' hu', zero_add]
      have hw0 : T a₀ w' u = 0 := LinearMap.congr_fun hw' u
      rw [hskew23 a₀ u w'] at hw0
      exact neg_eq_zero.mp hw0
    have hbot : u ∈ U ⊓ W := ⟨hu, huW⟩
    rwa [hUW.inf_eq_bot, Submodule.mem_bot] at hbot
  -- Define `W₁ := { w ∈ W | ∀ u₁ ∈ U, ∀ u₂ ∈ U, T w u₁ u₂ = 0 }`!
  let W₁ : Submodule K E :=
    { carrier := { w | w ∈ W ∧ ∀ u₁ ∈ U, ∀ u₂ ∈ U, T w u₁ u₂ = 0 }
      zero_mem' := ⟨W.zero_mem, fun _ _ _ _ => by simp⟩
      add_mem' := fun h1 h2 => ⟨W.add_mem h1.1 h2.1, fun u₁ hu₁ u₂ hu₂ => by
        simp [h1.2 u₁ hu₁ u₂ hu₂, h2.2 u₁ hu₁ u₂ hu₂]⟩
      smul_mem' := fun c _ h => ⟨W.smul_mem c h.1, fun u₁ hu₁ u₂ hu₂ => by
        simp [h.2 u₁ hu₁ u₂ hu₂]⟩ }
  -- Bound `codim_W(W₁) ≤ m * (m - 1) / 2` using a basis of `U` and strictly ordered pairs `i < j`!
  let bU : Module.Basis (Fin m) K U := (Module.finBasis K U).reindex (finCongr hU_dim)
  let Pairs := { p : Fin m × Fin m // p.1.1 < p.2.1 }
  let evPairs : W →ₗ[K] (Pairs → K) :=
    { toFun := fun w p => T w.1 (bU p.1.1).1 (bU p.1.2).1
      map_add' := fun _ _ => by funext p; simp
      map_smul' := fun _ _ => by funext p; simp }
  have hker_evPairs : ∀ w : W, w ∈ LinearMap.ker evPairs ↔ w.1 ∈ W₁ := fun w => by
    constructor
    · intro hw
      refine ⟨w.2, fun u₁ hu₁ u₂ hu₂ => ?_⟩
      -- Expand `u₁, u₂` in basis `bU`!
      have hbasis_zero : ∀ i j : Fin m, T w.1 (bU i).1 (bU j).1 = 0 := fun i j => by
        rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
        · exact congrFun hw ⟨(i, j), hlt⟩
        · have hij : i = j := Fin.ext heq; subst hij; exact halt23 w.1 (bU i).1
        · have hj : T w.1 (bU j).1 (bU i).1 = 0 := congrFun hw ⟨(j, i), hgt⟩
          rw [hskew23 w.1 (bU j).1 (bU i).1, hj, neg_zero]
      have h1 : (⟨u₁, hu₁⟩ : U) = ∑ i : Fin m, bU.repr ⟨u₁, hu₁⟩ i • bU i := (bU.sum_repr ⟨u₁, hu₁⟩).symm
      have h2 : (⟨u₂, hu₂⟩ : U) = ∑ j : Fin m, bU.repr ⟨u₂, hu₂⟩ j • bU j := (bU.sum_repr ⟨u₂, hu₂⟩).symm
      have hu₁_eq : u₁ = ∑ i : Fin m, bU.repr ⟨u₁, hu₁⟩ i • (bU i).1 := by
        have := congrArg Subtype.val h1; simpa only [Submodule.coe_sum, SetLike.val_smul] using this
      have hu₂_eq : u₂ = ∑ j : Fin m, bU.repr ⟨u₂, hu₂⟩ j • (bU j).1 := by
        have := congrArg Subtype.val h2; simpa only [Submodule.coe_sum, SetLike.val_smul] using this
      rw [hu₁_eq, hu₂_eq, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, smul_eq_mul]
      refine mul_eq_zero_of_right _ ?_
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hbasis_zero i j, mul_zero]
    · intro hw; funext p; exact hw.2 (bU p.1.1).1 (bU p.1.1).2 (bU p.1.2).1 (bU p.1.2).2
  have hcard_pairs : Fintype.card Pairs = m * (m - 1) / 2 := by
    have h1 : 2 * Fintype.card Pairs + m = m * m := by
      let S_lt := Finset.univ.filter (fun p : Fin m × Fin m => p.1.1 < p.2.1)
      let S_gt := Finset.univ.filter (fun p : Fin m × Fin m => p.2.1 < p.1.1)
      let S_eq := Finset.univ.filter (fun p : Fin m × Fin m => p.1.1 = p.2.1)
      have hcard_lt : Fintype.card Pairs = S_lt.card := Fintype.card_subtype _
      have hswap : S_gt.card = S_lt.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
          simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      have heq_card : S_eq.card = m := by
        calc S_eq.card = (Finset.univ : Finset (Fin m)).card := by
              refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
              · intro p _; exact Finset.mem_univ _
              · intro p₁ hp₁ p₂ hp₂ h
                simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
                have h12 : p₁.2 = p₂.2 := Fin.ext (by have := congrArg Fin.val h; omega)
                exact Prod.ext h h12
              · intro i _; refine ⟨(i, i), ?_, rfl⟩; simp [S_eq]
          _ = m := by simp
      have hpart : S_lt.card + S_gt.card + S_eq.card = m * m := by
        have hdisj1 : Disjoint S_lt S_gt := Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega
        have hdisj2 : Disjoint (S_lt ∪ S_gt) S_eq :=
          Finset.disjoint_left.mpr fun p hp1 hp2 => by
            simp only [Finset.mem_union, S_lt, S_gt, S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
            omega
        have hunion : S_lt ∪ S_gt ∪ S_eq = Finset.univ := by
          ext p; simp only [Finset.mem_union, S_lt, S_gt, S_eq, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion]
        simp [Fintype.card_prod]
      omega
    have hmul : m * (m - 1) + m = m * m := by
      rcases m with _ | m'
      · simp
      · simp; ring
    omega
  have hW₁_codim : finrank K E - finrank K W₁ ≤ m + m * (m - 1) / 2 := by
    let eW₁ : LinearMap.ker evPairs ≃ₗ[K] W₁ :=
      { toFun := fun w => ⟨w.1.1, (hker_evPairs w.1).mp w.2⟩
        invFun := fun w => ⟨⟨w.1, w.2.1⟩, (hker_evPairs ⟨w.1, w.2.1⟩).mpr w.2⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker evPairs
    have hrg_le : finrank K (LinearMap.range evPairs) ≤ Fintype.card Pairs := by
      have h := Submodule.finrank_le (LinearMap.range evPairs)
      rwa [Module.finrank_pi K] at h
    have hW_dim : finrank K W + m = finrank K E := by
      have h := LinearMap.finrank_range_add_finrank_ker (T a₀)
      change m + finrank K W = finrank K E at h; omega
    rw [eW₁.finrank_eq] at hrn
    omega
  -- **THE 10-LINE SCHUR-COMPLEMENT ORTHOGONALITY LEMMA:**
  -- For every `w ∈ W₁` and every `v₂ ∈ W` with `∀ u ∈ U, T w u v₂ = 0`, we have `∀ v₁ ∈ W, T w v₁ v₂ = 0`!
  have hSchur : ∀ w ∈ W₁, ∀ v₂ ∈ W, (∀ u ∈ U, T w u v₂ = 0) → ∀ v₁ ∈ W, T w v₁ v₂ = 0 := by
    intro w hw v₂ hv₂ horth v₁ hv₁
    by_contra hne
    let B : E →ₗ[K] E →ₗ[K] K := T (a₀ + w)
    have hB_eq : ∀ x y, B x y = T a₀ x y + T w x y := fun x y => by simp [B]
    -- `B` agrees with `T a₀` on `U × U`, hence `ψ : U →ₗ Dual K U` is injective ⇒ bijective!
    let ψ : U →ₗ[K] Module.Dual K U :=
      { toFun := fun u => (B u.1).comp U.subtype
        map_add' := fun _ _ => by ext u'; simp [map_add]
        map_smul' := fun _ _ => by ext u'; simp [map_smul] }
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      apply Subtype.ext
      refine hU_nondeg u.1 u.2 fun u' hu' => ?_
      have h0 : B u.1 u' = 0 := LinearMap.congr_fun hu ⟨u', hu'⟩
      rw [hB_eq, hw.2 u.1 u.2 u' hu', add_zero] at h0
      exact h0
    have hψ_surj : Function.Surjective ψ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ψ
      rw [LinearMap.ker_eq_bot.mpr hψ_inj, finrank_bot, add_zero] at hrn
      have hdual : finrank K (Module.Dual K U) = finrank K U := by
        change finrank K (U →ₗ[K] K) = finrank K U
        rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
      have htop : LinearMap.range ψ = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hdual]; exact hrn)
      exact LinearMap.range_eq_top.mp htop
    -- Choose `u₁ ∈ U` with `∀ u' ∈ U, B u₁ u' = -(B v₁ u')`, set `v₁' := v₁ + u₁`!
    let rhs : Module.Dual K U :=
      { toFun := fun u' => -(B v₁ u'.1)
        map_add' := fun _ _ => by simp [map_add, add_comm]
        map_smul' := fun _ _ => by simp [map_smul] }
    obtain ⟨u₁, hu₁⟩ := hψ_surj rhs
    let v₁' : E := v₁ + u₁.1
    have hBv₂_U : ∀ u ∈ U, B u v₂ = 0 := fun u hu => by
      rw [hB_eq, horth u hu, add_zero]
      have hv₂0 : T a₀ v₂ u = 0 := LinearMap.congr_fun hv₂ u
      rw [hskew23 a₀ u v₂] at hv₂0
      exact neg_eq_zero.mp hv₂0
    have hBv₁'_U : ∀ u ∈ U, B v₁' u = 0 := fun u hu => by
      have h1 : B u₁.1 u = -(B v₁ u) := LinearMap.congr_fun hu₁ ⟨u, hu⟩
      simp only [v₁', map_add, LinearMap.add_apply, h1, add_neg_cancel]
    have hBv₁'_v₂ : B v₁' v₂ ≠ 0 := by
      have h1 : B v₁ v₂ = T w v₁ v₂ := by
        rw [hB_eq]
        have hv₁0 : T a₀ v₁ v₂ = 0 := LinearMap.congr_fun hv₁ v₂
        rw [hv₁0, zero_add]
      have h2 : B u₁.1 v₂ = 0 := hBv₂_U u₁.1 u₁.2
      simp only [v₁', map_add, LinearMap.add_apply, h1, h2, add_zero]
      exact hne
    -- Now `B` is injective on `U ⊔ span {v₁'}`, which has dimension `m + 1 > m`, contradiction!
    have hv₁'_notU : v₁' ∉ U := fun hmem => hBv₁'_v₂ (hBv₂_U v₁' hmem)
    let S_big : Submodule K E := U ⊔ Submodule.span K {v₁'}
    have hS_dim : finrank K S_big = m + 1 := by
      have hinf : U ⊓ Submodule.span K {v₁'} = ⊥ := by
        rw [eq_bot_iff]; rintro x ⟨hxU, hxsp⟩
        change x ∈ Submodule.span K {v₁'} at hxsp
        rw [Submodule.mem_span_singleton] at hxsp; rcases hxsp with ⟨c, rfl⟩
        by_cases hc : c = 0
        · simp [hc]
        · exfalso; apply hv₁'_notU
          have := U.smul_mem c⁻¹ hxU
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span K {v₁'})
      have hv₁'_ne : v₁' ≠ 0 := fun h0 => hv₁'_notU (h0 ▸ U.zero_mem)
      rw [hinf, finrank_bot, add_zero, hU_dim, finrank_span_singleton hv₁'_ne] at hsup
      exact hsup
    let B_big : S_big →ₗ[K] (E →ₗ[K] K) := B.comp S_big.subtype
    have hB_big_inj : Function.Injective B_big := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, hx⟩ hBx
      apply Subtype.ext
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, y, hy, rfl⟩
      rw [Submodule.mem_span_singleton] at hy; rcases hy with ⟨c, rfl⟩
      have hev2 : B (u + c • v₁') v₂ = 0 := LinearMap.congr_fun hBx v₂
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hBv₂_U u hu, zero_add,
        smul_eq_mul] at hev2
      have hc0 : c = 0 := (mul_eq_zero.mp hev2).resolve_right hBv₁'_v₂
      subst hc0; simp only [zero_smul, add_zero] at hBx ⊢
      refine hU_nondeg u hu fun u' hu' => ?_
      have h0 : B u u' = 0 := LinearMap.congr_fun hBx u'
      rw [hB_eq, hw.2 u hu u' hu', add_zero] at h0
      exact h0
    have hrk_ge : m + 1 ≤ finrank K (LinearMap.range B) := by
      have hle : LinearMap.range B_big ≤ LinearMap.range B := by
        rintro φ ⟨x, rfl⟩; exact ⟨x.1, rfl⟩
      calc m + 1 = finrank K S_big := hS_dim.symm
        _ = finrank K (LinearMap.range B_big) := (LinearMap.finrank_range_of_inj hB_big_inj).symm
        _ ≤ finrank K (LinearMap.range B) := Submodule.finrank_mono hle
    have hrk_le : finrank K (LinearMap.range B) ≤ m := ha₀_max (a₀ + w)
    omega
  -- Pick complement `Z₀` of `W₁` inside `W`, then `Z := U ⊔ Z₀`!
  let W₁_in_W : Submodule K W := W₁.comap W.subtype
  obtain ⟨Z₀_in_W, hW₁Z₀⟩ := Submodule.exists_isCompl W₁_in_W
  have hZ₀W : IsCompl Z₀_in_W W₁_in_W := hW₁Z₀.symm
  let Z₀ : Submodule K E := Z₀_in_W.map W.subtype
  let Z : Submodule K E := U ⊔ Z₀
  have hZ_sup : Z ⊔ W₁ = ⊤ := by
    rw [eq_top_iff]; intro x _
    have h1 : x ∈ U ⊔ W := by rw [hUW.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp h1 with ⟨u, hu, w, hw, rfl⟩
    have h2 : (⟨w, hw⟩ : W) ∈ Z₀_in_W ⊔ W₁_in_W := by rw [hZ₀W.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp h2 with ⟨z₀, hz₀, w₁, hw₁, hw_eq⟩
    have hw_val : z₀.1 + w₁.1 = w := congrArg Subtype.val hw_eq
    rw [← hw_val, ← add_assoc]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup hu ⟨z₀, hz₀, rfl⟩) hw₁
  have hZ_dim : finrank K Z ≤ finrank K E - finrank K W₁ := by
    have hZ₀_dim : finrank K Z₀ + finrank K W₁ = finrank K W := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hZ₀W
      have h2 : finrank K W₁_in_W = finrank K W₁ := by
        let e : W₁_in_W ≃ₗ[K] W₁ :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        exact e.finrank_eq
      rw [← Submodule.finrank_map_subtype_eq W Z₀_in_W, h2] at h1
      exact h1
    have hU_W : finrank K U + finrank K W = finrank K E := Submodule.finrank_add_eq_of_isCompl hUW
    have hZ_le : finrank K Z ≤ finrank K U + finrank K Z₀ := by
      change finrank K ↥(U ⊔ Z₀) ≤ _
      have h := Submodule.finrank_sup_add_finrank_inf_eq U Z₀; omega
    omega
  set dZ : ℕ := finrank K Z
  let bZ : Module.Basis (Fin dZ) K Z := Module.finBasis K Z
  let πZ : E →ₗ[K] (Fin dZ → (E →ₗ[K] K)) :=
    { toFun := fun x i => T (bZ i).1 x
      map_add' := fun _ _ => by funext i; exact map_add (T (bZ i).1) _ _
      map_smul' := fun _ _ => by funext i; exact map_smul (T (bZ i).1) _ _ }
  let W₃ : Submodule K E := W₁ ⊓ LinearMap.ker πZ
  have hW₃_ker : W₃ ≤ LinearMap.ker T := by
    intro v₂ hv₂
    have hv₂_W₁ : v₂ ∈ W₁ := hv₂.1
    have hv₂_Z : ∀ z ∈ Z, T z v₂ = 0 := by
      intro z hz
      have hrepr : (⟨z, hz⟩ : Z) = ∑ i : Fin dZ, bZ.repr ⟨z, hz⟩ i • bZ i := (bZ.sum_repr ⟨z, hz⟩).symm
      have hz_eq : z = ∑ i : Fin dZ, bZ.repr ⟨z, hz⟩ i • (bZ i).1 := by
        have := congrArg Subtype.val hrepr; simpa only [Submodule.coe_sum, SetLike.val_smul] using this
      rw [hz_eq, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply]
      have hi0 : T (bZ i).1 v₂ = 0 := congrFun hv₂.2 i
      rw [hi0, smul_zero]
    change T v₂ = 0
    ext x y
    have hx : x ∈ Z ⊔ W₁ := by rw [hZ_sup]; trivial
    have hy : y ∈ Z ⊔ W₁ := by rw [hZ_sup]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨z₁, hz₁, w₁, hw₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨z₂, hz₂, w₂, hw₂, rfl⟩
    have h1 : T v₂ z₁ (z₂ + w₂) = 0 := by
      have hz : T z₁ v₂ (z₂ + w₂) = 0 := LinearMap.congr_fun (hv₂_Z z₁ hz₁) (z₂ + w₂)
      rw [hskew12 v₂ z₁ (z₂ + w₂)] at hz
      exact neg_eq_zero.mp hz
    have h2 : T v₂ w₁ z₂ = 0 := by
      have hsw : T v₂ w₁ z₂ = T z₂ v₂ w₁ := by
        calc T v₂ w₁ z₂ = -(T z₂ w₁ v₂) := hskew13 z₂ w₁ v₂
          _ = -(-(T z₂ v₂ w₁)) := by rw [hskew23 z₂ v₂ w₁]
          _ = T z₂ v₂ w₁ := neg_neg _
      have hz : T z₂ v₂ w₁ = 0 := LinearMap.congr_fun (hv₂_Z z₂ hz₂) w₁
      rw [hsw, hz]
    have h3 : T v₂ w₁ w₂ = 0 := by
      have horth : ∀ u ∈ U, T w₁ u v₂ = 0 := fun u hu => by
        have hsw : T w₁ u v₂ = T u v₂ w₁ := by
          calc T w₁ u v₂ = -(T u w₁ v₂) := hskew12 u w₁ v₂
            _ = -(-(T u v₂ w₁)) := by rw [hskew23 u v₂ w₁]
            _ = T u v₂ w₁ := neg_neg _
        have hz : T u v₂ w₁ = 0 := LinearMap.congr_fun (hv₂_Z u (Submodule.mem_sup_left hu)) w₁
        rw [hsw, hz]
      have h0 := hSchur w₁ hw₁ v₂ hv₂_W₁.1 horth w₂ hw₂.1
      have hswap : T v₂ w₁ w₂ = T w₁ w₂ v₂ := by
        calc T v₂ w₁ w₂ = -(T w₁ v₂ w₂) := hskew12 w₁ v₂ w₂
          _ = -(-(T w₁ w₂ v₂)) := by rw [hskew23 w₁ w₂ v₂]
          _ = T w₁ w₂ v₂ := neg_neg _
      rw [hswap]; exact h0
    change T v₂ (z₁ + w₁) (z₂ + w₂) = 0
    rw [map_add (T v₂), LinearMap.add_apply, h1, zero_add, map_add, h2, h3, add_zero]
  have hker_πZ_codim : finrank K E - finrank K (LinearMap.ker πZ) ≤ dZ * m := by
    let imProd : Submodule K (Fin dZ → (E →ₗ[K] K)) :=
      Submodule.pi Set.univ fun i : Fin dZ => LinearMap.range (T (bZ i).1)
    have hrg_le : LinearMap.range πZ ≤ imProd := by
      rintro f ⟨x, rfl⟩ i _; exact ⟨x, rfl⟩
    have hrg_dim : finrank K (LinearMap.range πZ) ≤ dZ * m := by
      calc finrank K (LinearMap.range πZ)
          ≤ finrank K imProd := Submodule.finrank_mono hrg_le
        _ = ∑ i : Fin dZ, finrank K (LinearMap.range (T (bZ i).1)) := by
            let ePi : imProd ≃ₗ[K] (∀ i : Fin dZ, LinearMap.range (T (bZ i).1)) :=
              { toFun := fun f i => ⟨f.1 i, f.2 i trivial⟩
                invFun := fun g => ⟨fun i => (g i).1, fun i _ => (g i).2⟩
                map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
                left_inv := fun _ => rfl, right_inv := fun _ => rfl }
            have : ∀ i : Fin dZ, Module.Free K ↥(LinearMap.range (T (bZ i).1)) :=
              fun i => Module.Free.of_divisionRing K ↥(LinearMap.range (T (bZ i).1))
            rw [ePi.finrank_eq]
            exact Module.finrank_pi_fintype K (M := fun i : Fin dZ => ↥(LinearMap.range (T (bZ i).1)))
        _ ≤ ∑ _i : Fin dZ, m := Finset.sum_le_sum fun i _ => ha₀_max (bZ i).1
        _ = dZ * m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hrn := LinearMap.finrank_range_add_finrank_ker πZ
    omega
  have hW₃_codim : finrank K E - finrank K W₃ ≤ (m + 1) * (m + m * (m - 1) / 2) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W₁ (LinearMap.ker πZ)
    have hsup_le : finrank K ↥(W₁ ⊔ LinearMap.ker πZ) ≤ finrank K E := Submodule.finrank_le _
    have h1 : finrank K E - finrank K W₃ ≤ (finrank K E - finrank K W₁) + (finrank K E - finrank K (LinearMap.ker πZ)) := by
      change finrank K E - finrank K ↥(W₁ ⊓ LinearMap.ker πZ) ≤ _; omega
    have h2 : dZ ≤ m + m * (m - 1) / 2 := le_trans hZ_dim hW₁_codim
    have h3 : dZ * m ≤ (m + m * (m - 1) / 2) * m := Nat.mul_le_mul_right m h2
    have h4 : (m + m * (m - 1) / 2) + (m + m * (m - 1) / 2) * m = (m + 1) * (m + m * (m - 1) / 2) := by ring
    omega
  have hmono_M : (m + 1) * (m + m * (m - 1) / 2) ≤ (M + 1) * (M + M * (M - 1) / 2) := by
    have h1 : m * (m - 1) ≤ M * (M - 1) := Nat.mul_le_mul hm_le_M (Nat.sub_le_sub_right hm_le_M 1)
    have h2 : m * (m - 1) / 2 ≤ M * (M - 1) / 2 := Nat.div_le_div_right h1
    exact Nat.mul_le_mul (by omega) (by omega)
  have hker_ge : finrank K W₃ ≤ finrank K (LinearMap.ker T) := Submodule.finrank_mono hW₃_ker
  omega

/-- Bilinearity of `polarForm q` for any `IsDegLe 2` function `q : E → ZMod 2`. -/
lemma polarForm_bilinear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {q : E → ZMod 2} (hq : IsDegLe 2 q) :
    ∃ B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2, ∀ x y, B x y = polarForm q x y := by
  have hadd_left : ∀ x₁ x₂ y : E, polarForm q (x₁ + x₂) y = polarForm q x₁ y + polarForm q x₂ y := by
    intro x₁ x₂ y
    have h0 := hq ![x₁, x₂, y] 0
    change f2Deriv x₁ (f2Deriv x₂ (f2Deriv y q)) 0 = 0 at h0
    simp only [f2Deriv, zero_add] at h0
    have hcomm : q (x₁ + (x₂ + y)) + q (x₁ + x₂) + q (x₁ + y) + q x₁ +
        (q (x₂ + y) + q x₂ + q y + q 0) = 0 := by
      simpa [add_assoc, add_comm, add_left_comm] using h0
    unfold polarForm
    have hsum : q (x₁ + x₂ + y) + q (x₁ + x₂) + q y + q 0 +
        ((q (x₁ + y) + q x₁ + q y + q 0) + (q (x₂ + y) + q x₂ + q y + q 0)) = 0 := by
      rw [add_assoc x₁ x₂ y]
      calc q (x₁ + (x₂ + y)) + q (x₁ + x₂) + q y + q 0 +
            ((q (x₁ + y) + q x₁ + q y + q 0) + (q (x₂ + y) + q x₂ + q y + q 0))
          = (q (x₁ + (x₂ + y)) + q (x₁ + x₂) + q (x₁ + y) + q x₁ +
              (q (x₂ + y) + q x₂ + q y + q 0)) + (q y + q y) + (q 0 + q 0) := by ring
        _ = 0 := by simp [hcomm, zmod2_add_self]
    set X := q (x₁ + x₂ + y) + q (x₁ + x₂) + q y + q 0
    set Y := (q (x₁ + y) + q x₁ + q y + q 0) + (q (x₂ + y) + q x₂ + q y + q 0)
    calc X = (X + Y) + Y := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = Y := by rw [hsum, zero_add]
  have hadd_right : ∀ x y₁ y₂ : E, polarForm q x (y₁ + y₂) = polarForm q x y₁ + polarForm q x y₂ := by
    intro x y₁ y₂
    rw [polarForm_symm q x (y₁ + y₂), hadd_left, polarForm_symm q y₁ x, polarForm_symm q y₂ x]
  refine ⟨{
    toFun := fun x =>
      { toFun := fun y => polarForm q x y
        map_add' := hadd_right x
        map_smul' := fun c y => by
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · simp [polarForm_zero_right]
          · simp }
    map_add' := fun x₁ x₂ => by ext y; exact hadd_left x₁ x₂ y
    map_smul' := fun c x => by
      ext y; rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp [polarForm_zero_left]
      · simp }, fun _ _ => rfl⟩

/-- **Exact Trilinear Alternating Form of a Degree-`≤ 3` Function Over `𝔽₂`:**
For `IsDegLe 3 f`, `T(x, y, z) := f2Deriv x (f2Deriv y (f2Deriv z f)) 0` is trilinear, totally symmetric,
alternating, and equals `polarForm (f2Deriv a f) x y`! -/
lemma deg3_trilinear_form {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {f : E → ZMod 2} (hf : IsDegLe 3 f) :
    ∃ T : E →ₗ[ZMod 2] E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2,
      (∀ x y z, T x y z = f2Deriv x (f2Deriv y (f2Deriv z f)) 0) ∧
      (∀ a x y, T a x y = polarForm (f2Deriv a f) x y) ∧
      (∀ x y, T x x y = 0) ∧
      (∀ x y, T x y y = 0) ∧
      (∀ x y z, T x y z = T y x z) ∧
      (∀ x y z, T x y z = T x z y) := by
  have hval_pf : ∀ a x y : E, f2Deriv a (f2Deriv x (f2Deriv y f)) 0 = polarForm (f2Deriv a f) x y := by
    intro a x y
    rw [f2Deriv_comm a x, f2Deriv_comm a y, f2Deriv_two_eq x y (f2Deriv a f) 0]
    simp only [zero_add, polarForm]
  have hbilin : ∀ a : E, ∃ B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2, ∀ x y, B x y = polarForm (f2Deriv a f) x y :=
    fun a => polarForm_bilinear (isDegLe_deriv hf a)
  choose B hB using hbilin
  have hsymm12 : ∀ a b c : E, B a b c = B b a c := fun a b c => by
    rw [hB, hB, ← hval_pf, ← hval_pf, f2Deriv_comm a b]
  have hsymm23 : ∀ a b c : E, B a b c = B a c b := fun a b c => by
    rw [hB, hB, polarForm_symm]
  have hadd1 : ∀ a₁ a₂ b c : E, B (a₁ + a₂) b c = B a₁ b c + B a₂ b c := fun a₁ a₂ b c => by
    rw [hsymm12 (a₁ + a₂) b c, map_add, LinearMap.add_apply, hsymm12 b a₁ c, hsymm12 b a₂ c]
  have hsmul1 : ∀ (s : ZMod 2) (a b c : E), B (s • a) b c = s * B a b c := fun s a b c => by
    rw [hsymm12 (s • a) b c, map_smul, LinearMap.smul_apply, smul_eq_mul, hsymm12 b a c]
  let T : E →ₗ[ZMod 2] E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2 :=
    { toFun := B
      map_add' := fun a₁ a₂ => by ext b c; exact hadd1 a₁ a₂ b c
      map_smul' := fun s a => by ext b c; exact hsmul1 s a b c }
  refine ⟨T, fun x y z => by change B x y z = _; rw [hB, hval_pf], fun a x y => hB a x y,
    fun x y => by change B x x y = 0; rw [hB, ← hval_pf, f2Deriv_self]; rfl,
    fun x y => by change B x y y = 0; rw [hB, polarForm_self],
    hsymm12, hsymm23⟩

/-- **`[INFRA — 8-LINE PREFIX-TELESCOPING SEPARABLE POLAR-FORM RANK ≤ 2d]`:**
For EVERY `d : ℕ` and EVERY `f : (Fin d → ZMod 2) → ZMod 2` with `IsDegLe 3 f`, there exist
`G, H : Fin (2 * d) → (Fin d → ZMod 2) → ZMod 2` such that for ALL `x, y : Fin d → ZMod 2`:
$$ \operatorname{polarForm} f\; x\; y \;=\; \sum_{k : \operatorname{Fin}(2 * d)} G k x \cdot H k y. $$ -/
theorem deg3_polarForm_separable_rank_le_two_mul_dim {d : ℕ}
    {f : (Fin d → ZMod 2) → ZMod 2} (hf : IsDegLe 3 f) :
    ∃ (G H : Fin (2 * d) → (Fin d → ZMod 2) → ZMod 2),
      ∀ x y : Fin d → ZMod 2, polarForm f x y = ∑ k : Fin (2 * d), G k x * H k y := by
  obtain ⟨T, _, hT_pf, _, _, _, _⟩ := deg3_trilinear_form hf
  -- Prefix vector `pref x r` = coordinates `< r` of `x`, `0` elsewhere
  let pref : (Fin d → ZMod 2) → ℕ → (Fin d → ZMod 2) := fun x r i => if i.1 < r then x i else 0
  let e : Fin d → (Fin d → ZMod 2) := fun k => Pi.single k 1
  have hpref_zero : ∀ x, pref x 0 = 0 := fun x => by funext i; simp [pref]
  have hpref_d : ∀ x, pref x d = x := fun x => by funext i; simp [pref, i.isLt]
  have hpref_step : ∀ (x : Fin d → ZMod 2) (k : Fin d),
      pref x (k.1 + 1) = pref x k.1 + x k • e k := fun x k => by
    funext i; simp only [pref, Pi.add_apply, Pi.smul_apply, e, Pi.single_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik; simp
    · have hne : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
      have hiff : i.1 < k.1 + 1 ↔ i.1 < k.1 := by omega
      simp [hik, hiff]
  -- Telescoping sum for `polarForm f x y`!
  have htel : ∀ x y : Fin d → ZMod 2,
      polarForm f x y = ∑ k : Fin d,
        x k * ((f2Deriv (e k) f y + f2Deriv (e k) f 0) + T (e k) (pref x k.1) y) := by
    intro x y
    -- Show by induction on `r ≤ d` that `polarForm f (pref x r) y = ∑_{k < r} ...`!
    have hind : ∀ r : ℕ, r ≤ d →
        polarForm f (pref x r) y =
          ∑ k ∈ Finset.univ.filter (fun k : Fin d => k.1 < r),
            x k * ((f2Deriv (e k) f y + f2Deriv (e k) f 0) + T (e k) (pref x k.1) y) := by
      intro r; induction r with
      | zero => intro _; rw [hpref_zero, polarForm_zero_left]; simp
      | succ r ih =>
          intro hr
          let k₀ : Fin d := ⟨r, by omega⟩
          have hfilt : Finset.univ.filter (fun k : Fin d => k.1 < r + 1) =
              insert k₀ (Finset.univ.filter (fun k : Fin d => k.1 < r)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro hk; by_cases hlt : k.1 < r
              · exact Or.inr hlt
              · exact Or.inl (Fin.ext (by change k.1 = r; omega))
            · rintro (rfl | hlt)
              · change r < r + 1; omega
              · omega
          have hnot : k₀ ∉ Finset.univ.filter (fun k : Fin d => k.1 < r) := by simp [k₀]
          rw [hfilt, Finset.sum_insert hnot, ← ih (by omega)]
          have hstep_eq : pref x (r + 1) = pref x r + x k₀ • e k₀ := hpref_step x k₀
          rw [hstep_eq]
          rcases zmod2_eq_zero_or_one (x k₀) with hx0 | hx1
          · rw [hx0, zero_smul, add_zero, zero_mul, zero_add]
          · rw [hx1, one_smul, one_mul, hT_pf]
            simp only [polarForm, f2Deriv]
            have hadd_comm : pref x r + e k₀ + y = pref x r + y + e k₀ := by abel
            rw [hadd_comm]
            set LHS := f (pref x r + y + e k₀) + f (pref x r + e k₀) + f y + f 0
            set RHS := (f (y + e k₀) + f y + (f (0 + e k₀) + f 0) +
              (f (pref x r + y + e k₀) + f (pref x r + y) +
                (f (pref x r + e k₀) + f (pref x r)) +
                (f (y + e k₀) + f y) + (f (0 + e k₀) + f 0))) +
              (f (pref x r + y) + f (pref x r) + f y + f 0)
            have hsum0 : LHS + RHS = 0 := by
              set A := f (pref x r + y + e k₀)
              set B := f (pref x r + e k₀)
              set C := f (pref x r + y)
              set D := f (pref x r)
              set P := f (y + e k₀)
              set Q := f y
              set R := f (0 + e k₀)
              set S := f 0
              calc (A + B + Q + S) + ((P + Q + (R + S) + (A + C + (B + D) + (P + Q) + (R + S))) + (C + D + Q + S))
                  = (A + A) + (B + B) + (C + C) + (D + D) + (P + P) + (Q + Q) + (Q + Q) + (R + R) + (S + S) + (S + S) := by ring
                _ = 0 := by simp [zmod2_add_self]
            change LHS = RHS
            calc LHS = (LHS + RHS) + RHS := by rw [add_assoc, zmod2_add_self, add_zero]
              _ = RHS := by rw [hsum0, zero_add]
    have h := hind d (le_refl d)
    have hall : Finset.univ.filter (fun k : Fin d => k.1 < d) = Finset.univ := by ext k; simp
    rwa [hpref_d, hall] at h
  -- Expand `y = ∑ j : Fin d, y j • e j` inside `T (e k) (pref x k) y`!
  let G : Fin (2 * d) → (Fin d → ZMod 2) → ZMod 2 := fun idx x =>
    if h : idx.1 < d then x ⟨idx.1, h⟩
    else ∑ k : Fin d, x k * T (e k) (pref x k.1) (e ⟨idx.1 - d, by omega⟩)
  let H : Fin (2 * d) → (Fin d → ZMod 2) → ZMod 2 := fun idx y =>
    if h : idx.1 < d then f2Deriv (e ⟨idx.1, h⟩) f y + f2Deriv (e ⟨idx.1, h⟩) f 0
    else y ⟨idx.1 - d, by omega⟩
  refine ⟨G, H, fun x y => ?_⟩
  rw [htel x y]
  have hy_exp : y = ∑ j : Fin d, y j • e j := by
    ext i; simp [Finset.sum_apply, e, Pi.single_apply]
  -- Split `∑ idx : Fin (2 * d)` into `0..d-1` and `d..2d-1`
  let splitEquiv : Fin d ⊕ Fin d ≃ Fin (2 * d) :=
    { toFun := fun s => match s with
        | Sum.inl k => ⟨k.1, by omega⟩
        | Sum.inr j => ⟨d + j.1, by omega⟩
      invFun := fun idx => if h : idx.1 < d then Sum.inl ⟨idx.1, h⟩ else Sum.inr ⟨idx.1 - d, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl k => simp [k.isLt]
        | inr j =>
            dsimp only
            have hge : ¬ (d + j.1 < d) := by omega
            simp only [hge, ↓reduceDIte]
            congr 1; exact Fin.ext (by change d + j.1 - d = j.1; omega)
      right_inv := fun idx => by
        by_cases h : idx.1 < d
        · simp [h]
        · dsimp only; simp only [h, ↓reduceDIte]
          exact Fin.ext (by change d + (idx.1 - d) = idx.1; omega) }
  rw [← Equiv.sum_comp splitEquiv, Fintype.sum_sum_type]
  have hleft : ∑ k : Fin d, G (splitEquiv (Sum.inl k)) x * H (splitEquiv (Sum.inl k)) y =
      ∑ k : Fin d, x k * (f2Deriv (e k) f y + f2Deriv (e k) f 0) :=
    Finset.sum_congr rfl fun k _ => by
      dsimp only [splitEquiv, G, H, Equiv.coe_fn_mk]
      simp [k.isLt]
  have hright : ∑ j : Fin d, G (splitEquiv (Sum.inr j)) x * H (splitEquiv (Sum.inr j)) y =
      ∑ k : Fin d, x k * T (e k) (pref x k.1) y := by
    have h1 : ∑ j : Fin d, G (splitEquiv (Sum.inr j)) x * H (splitEquiv (Sum.inr j)) y =
        ∑ j : Fin d, (∑ k : Fin d, x k * T (e k) (pref x k.1) (e j)) * y j :=
      Finset.sum_congr rfl fun j _ => by
        dsimp only [splitEquiv, G, H, Equiv.coe_fn_mk]
        have hge : ¬ (d + j.1 < d) := by omega
        simp [hge]
    rw [h1]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs => rw [hy_exp, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]; ring
  rw [hleft, hright, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

end AlternatingFormsAndTelescoping

/-!
## Section 5: The RM(3, N) Quarter-Weight Dichotomy (Self-Contained Proof)

In this section we prove our central Boolean-function theorem `rm3_quarter_weight_dichotomy`:
for **every** `N : ℕ` and **every** `f : (Fin N → ZMod 2) → ZMod 2` with `IsDegLe 3 f` and
`4 * wtZ2 f ≤ 2 ^ N`:
- **Either** `f` collapses to `IsDegLe 2` on a single hyperplane `LinearMap.ker L` (1-cut),
- **Or** `polarForm f` has separable rank `≤ 3150` (a universal constant independent of `N`!).

Zero external theorems (no Kasami–Tokura citation, no Dickson classification library) are imported:
everything is proved from scratch in pure elementary `ℤ`-Walsh sums, Parseval convolution, and the
Section 4 bounded-slice-rank alternating 3-form kernel theorem.
-/

section RM3QuarterWeightDichotomy

open Module

/-- Hamming weight of a Boolean function `f : E → ZMod 2`. -/
def wtZ2 {E : Type*} [Fintype E] (f : E → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun x : E => f x = 1)).card

/-- Total sign sum (zero-frequency Walsh coefficient) `∑ x, (-1)^(f x)` in `ℤ`. -/
def walshZ2 {E : Type*} [Fintype E] (f : E → ZMod 2) : ℤ :=
  ∑ x : E, z2Sign (f x)

lemma walshZ2_eq_card_sub_two_wt {E : Type*} [Fintype E] (f : E → ZMod 2) :
    walshZ2 f = (Fintype.card E : ℤ) - 2 * (wtZ2 f : ℤ) := by
  have hpt : ∀ x : E, z2Sign (f x) = (1 : ℤ) - 2 * (if f x = 1 then (1 : ℤ) else 0) := by
    intro x; rcases zmod2_eq_zero_or_one (f x) with h | h <;> simp [h, z2Sign]
  calc walshZ2 f = ∑ x : E, ((1 : ℤ) - 2 * (if f x = 1 then (1 : ℤ) else 0)) :=
        Finset.sum_congr rfl fun x _ => hpt x
    _ = (∑ _x : E, (1 : ℤ)) - 2 * ∑ x : E, (if f x = 1 then (1 : ℤ) else 0) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (Fintype.card E : ℤ) - 2 * (wtZ2 f : ℤ) := by
        simp [wtZ2, Finset.sum_boole]

lemma walshZ2_sq_eq_sum_deriv {E : Type*} [AddCommGroup E] [Fintype E] (f : E → ZMod 2) :
    (walshZ2 f) ^ 2 = ∑ a : E, walshZ2 (f2Deriv a f) := by
  calc (walshZ2 f) ^ 2
      = (∑ x : E, z2Sign (f x)) * (∑ y : E, z2Sign (f y)) := sq _
    _ = ∑ x : E, ∑ y : E, z2Sign (f x) * z2Sign (f y) := Finset.sum_mul_sum _ _ _ _
    _ = ∑ x : E, ∑ a : E, z2Sign (f x) * z2Sign (f (x + a)) :=
        Finset.sum_congr rfl fun x _ =>
          (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl).symm
    _ = ∑ a : E, ∑ x : E, z2Sign (f2Deriv a f x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
        rw [← z2Sign_add, add_comm (f x) (f (x + a))]; rfl

lemma card_submodule_zmod2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (S : Submodule (ZMod 2) E) [Fintype S] :
    Fintype.card S = 2 ^ finrank (ZMod 2) S := by
  let b := Module.finBasis (ZMod 2) S
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

lemma card_fin_fun_zmod2 (d : ℕ) : Fintype.card (Fin d → ZMod 2) = 2 ^ d := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

lemma walshZ2_sq_le_card_mul_card_ker {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] {q : E → ZMod 2}
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (hB : ∀ x y : E, B x y = polarForm q x y)
    [Fintype (LinearMap.ker B)] :
    (walshZ2 q) ^ 2 ≤ (Fintype.card E : ℤ) * (Fintype.card (LinearMap.ker B) : ℤ) := by
  classical
  rw [walshZ2_sq_eq_sum_deriv]
  have hderiv_eq : ∀ a x : E, f2Deriv a q x = f2Deriv a q 0 + B a x := by
    intro a x
    rw [hB a x]
    unfold f2Deriv polarForm
    have hcomm : x + a = a + x := add_comm x a
    rw [hcomm, zero_add]
    have h1 : (q a + q 0) + (q (a + x) + q a + q x + q 0) =
        q (a + x) + q x + (q a + q a) + (q 0 + q 0) := by ring
    rw [h1, zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  have hterm : ∀ a : E, walshZ2 (f2Deriv a q) ≤
      (if a ∈ LinearMap.ker B then (Fintype.card E : ℤ) else 0) := by
    intro a
    have hfact : walshZ2 (f2Deriv a q) = z2Sign (f2Deriv a q 0) * ∑ x : E, z2Sign (B a x) := by
      unfold walshZ2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hderiv_eq a x, z2Sign_add]
    rw [hfact]
    by_cases ha : a ∈ LinearMap.ker B
    · simp only [ha, ↓reduceIte]
      have hBa : B a = 0 := ha
      have hsum : ∑ x : E, z2Sign (B a x) = (Fintype.card E : ℤ) := by
        simp [hBa, z2Sign_zero]
      rw [hsum]
      have hle1 : z2Sign (f2Deriv a q 0) ≤ 1 := by
        rcases zmod2_eq_zero_or_one (f2Deriv a q 0) with h | h <;> simp [h, z2Sign]
      have hnn : (0 : ℤ) ≤ (Fintype.card E : ℤ) := Nat.cast_nonneg _
      nlinarith
    · simp only [ha, ↓reduceIte]
      have hne : B a ≠ 0 := ha
      rw [sum_z2Sign_linear_eq_zero (B a) hne, mul_zero]
  refine le_trans (Finset.sum_le_sum fun a _ => hterm a) ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : (Finset.univ.filter (fun a : E => a ∈ LinearMap.ker B)).card =
      Fintype.card (LinearMap.ker B) := by
    rw [Fintype.card_of_subtype (Finset.univ.filter (fun a : E => a ∈ LinearMap.ker B)) (by simp)]
  rw [hcard]

lemma walshZ2_deg2_bound_of_rank_ge {d k : ℕ} {q : (Fin d → ZMod 2) → ZMod 2}
    (B : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hB : ∀ x y, B x y = polarForm q x y)
    (hrk : 2 * k ≤ finrank (ZMod 2) (LinearMap.range B)) :
    (2 ^ k : ℤ) * walshZ2 q ≤ (2 ^ d : ℤ) := by
  classical
  have hsq := walshZ2_sq_le_card_mul_card_ker B hB
  rw [card_fin_fun_zmod2, card_submodule_zmod2 (LinearMap.ker B)] at hsq
  have hrn := LinearMap.finrank_range_add_finrank_ker B
  rw [Module.finrank_fin_fun] at hrn
  have hexp : 2 * k + finrank (ZMod 2) (LinearMap.ker B) ≤ d := by omega
  have hpow : (2 : ℤ) ^ (2 * k) * (2 : ℤ) ^ finrank (ZMod 2) (LinearMap.ker B) ≤ (2 : ℤ) ^ d := by
    rw [← pow_add]
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hexp
  have hpow_sq : ((2 ^ k : ℤ) * walshZ2 q) ^ 2 ≤ ((2 ^ d : ℤ)) ^ 2 := by
    calc ((2 ^ k : ℤ) * walshZ2 q) ^ 2
        = (2 : ℤ) ^ (2 * k) * (walshZ2 q) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm k 2]
      _ ≤ (2 : ℤ) ^ (2 * k) * ((2 ^ d : ℤ) * (2 : ℤ) ^ finrank (ZMod 2) (LinearMap.ker B)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast hsq
      _ = (2 ^ d : ℤ) * ((2 : ℤ) ^ (2 * k) * (2 : ℤ) ^ finrank (ZMod 2) (LinearMap.ker B)) := by ring
      _ ≤ (2 ^ d : ℤ) * (2 ^ d : ℤ) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((2 ^ d : ℤ)) ^ 2 := (sq _).symm
  have hd_nn : (0 : ℤ) ≤ (2 ^ d : ℤ) := by positivity
  nlinarith

/-- Any bilinear form over `𝔽₂` with `finrank (range B) ≤ R` admits a separable decomposition
of length `R`. -/
lemma bilinear_separable_of_finrank_range_le {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {R : ℕ}
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (hrk : finrank (ZMod 2) (LinearMap.range B) ≤ R) :
    ∃ (G H : Fin R → E → ZMod 2), ∀ x y : E, B x y = ∑ i : Fin R, G i x * H i y := by
  set r := finrank (ZMod 2) (LinearMap.range B)
  have : Module.Free (ZMod 2) (LinearMap.range B) :=
    Module.Free.of_divisionRing (ZMod 2) (LinearMap.range B)
  let b : Module.Basis (Fin r) (ZMod 2) (LinearMap.range B) := Module.finBasis (ZMod 2) _
  let G : Fin R → E → ZMod 2 := fun i x =>
    if h : i.1 < r then b.repr ⟨B x, ⟨x, rfl⟩⟩ ⟨i.1, h⟩ else 0
  let H : Fin R → E → ZMod 2 := fun i y =>
    if h : i.1 < r then (b ⟨i.1, h⟩).1 y else 0
  refine ⟨G, H, fun x y => ?_⟩
  have hrepr : (⟨B x, ⟨x, rfl⟩⟩ : LinearMap.range B) =
      ∑ j : Fin r, b.repr ⟨B x, ⟨x, rfl⟩⟩ j • b j := (b.sum_repr _).symm
  have hBx : B x = ∑ j : Fin r, b.repr ⟨B x, ⟨x, rfl⟩⟩ j • (b j).1 := by
    have := congrArg Subtype.val hrepr
    simpa only [Submodule.coe_sum, SetLike.val_smul] using this
  have hBxy : B x y = ∑ j : Fin r, b.repr ⟨B x, ⟨x, rfl⟩⟩ j * (b j).1 y := by
    conv_lhs => rw [hBx]
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_apply, smul_eq_mul]
  rw [hBxy]
  symm
  calc ∑ i : Fin R, G i x * H i y
      = ∑ i ∈ Finset.univ.filter (fun i : Fin R => i.1 < r), G i x * H i y := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [G, hi]
    _ = ∑ j : Fin r, b.repr ⟨B x, ⟨x, rfl⟩⟩ j * (b j).1 y := by
        refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j _; exact ⟨⟨j.1, lt_of_lt_of_le j.isLt hrk⟩, by simp [j.isLt], Fin.ext rfl⟩
        · intro i hi; have hlt : i.1 < r := (Finset.mem_filter.mp hi).2; simp [G, H, hlt]

/-- **Light Degree-`≤ 2` Polar-Form Rank Bound:**
Any quadratic function `q : (Fin d → ZMod 2) → ZMod 2` with `4 * wtZ2 q ≤ 2 ^ d` has alternating
bilinear form of rank `≤ 2`, hence `polarForm q` has separable rank `≤ 2`. -/
lemma light_deg2_polarForm_rank_le_two {d : ℕ} {q : (Fin d → ZMod 2) → ZMod 2}
    (hq : IsDegLe 2 q) (hwt : 4 * wtZ2 q ≤ 2 ^ d) :
    ∃ (G H : Fin 2 → (Fin d → ZMod 2) → ZMod 2),
      ∀ x y : Fin d → ZMod 2, polarForm q x y = ∑ i : Fin 2, G i x * H i y := by
  obtain ⟨B, hB⟩ := polarForm_bilinear hq
  have halt : ∀ x, B x x = 0 := fun x => by rw [hB, polarForm_self]
  have heven : Even (finrank (ZMod 2) (LinearMap.range B)) :=
    even_finrank_range_alternating d (Module.finrank_fin_fun (ZMod 2)) B halt
  have hrk_le : finrank (ZMod 2) (LinearMap.range B) ≤ 2 := by
    by_contra hgt
    have hge4 : 2 * 2 ≤ finrank (ZMod 2) (LinearMap.range B) := by
      rcases heven with ⟨t, ht⟩; omega
    have hbd := walshZ2_deg2_bound_of_rank_ge B hB hge4
    have hw_eq := walshZ2_eq_card_sub_two_wt q
    rw [card_fin_fun_zmod2] at hw_eq
    push_cast at hw_eq
    have hwtZ : 4 * (wtZ2 q : ℤ) ≤ (2 ^ d : ℤ) := by exact_mod_cast hwt
    have h2d_pos : (0 : ℤ) < (2 ^ d : ℤ) := by positivity
    norm_num at hbd
    omega
  obtain ⟨G, H, hGH⟩ := bilinear_separable_of_finrank_range_le B hrk_le
  exact ⟨G, H, fun x y => by rw [← hB x y]; exact hGH x y⟩

/-- First-order Walsh transform of a finite set `X ⊆ 𝔽₂^d` at character `u ∈ 𝔽₂^d`. -/
def walsh1 {d : ℕ} (X : Finset (Fin d → ZMod 2)) (u : Fin d → ZMod 2) : ℤ :=
  ∑ x ∈ X, z2Sign (dotProduct u x)

lemma sum_z2Sign_dotProduct {d : ℕ} (v : Fin d → ZMod 2) :
    ∑ u : Fin d → ZMod 2, z2Sign (dotProduct u v) = if v = 0 then (2 ^ d : ℤ) else 0 := by
  by_cases hv : v = 0
  · subst hv
    simp [dotProduct, z2Sign_zero]
  · simp only [hv, ↓reduceIte]
    let L : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun u => dotProduct u v
        map_add' := fun u₁ u₂ => add_dotProduct u₁ u₂ v
        map_smul' := fun c u => by simp [smul_dotProduct] }
    have hL : L ≠ 0 := by
      intro h0
      apply hv; funext i
      have hi : L (Pi.single i 1) = 0 := LinearMap.congr_fun h0 (Pi.single i 1)
      simpa [L, dotProduct, Pi.single_apply] using hi
    exact sum_z2Sign_linear_eq_zero L hL

lemma sum_walsh1_sq {d : ℕ} (S : Finset (Fin d → ZMod 2)) :
    ∑ u : Fin d → ZMod 2, (walsh1 S u) ^ 2 = (2 ^ d : ℤ) * (S.card : ℤ) := by
  calc ∑ u : Fin d → ZMod 2, (walsh1 S u) ^ 2
      = ∑ u : Fin d → ZMod 2, ∑ x ∈ S, ∑ y ∈ S, z2Sign (dotProduct u (x + y)) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [sq, walsh1, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [← z2Sign_add, dotProduct_add]
    _ = ∑ x ∈ S, ∑ y ∈ S, ∑ u : Fin d → ZMod 2, z2Sign (dotProduct u (x + y)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x ∈ S, ∑ y ∈ S, (if x + y = 0 then (2 ^ d : ℤ) else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => sum_z2Sign_dotProduct (x + y)
    _ = ∑ x ∈ S, (2 ^ d : ℤ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have heq : ∀ y : Fin d → ZMod 2, (x + y = 0) ↔ (y = x) := fun y => by
          constructor
          · intro h; funext i
            have hi := congrFun h i
            simp only [Pi.add_apply, Pi.zero_apply] at hi
            rcases zmod2_eq_zero_or_one (x i) with hx0 | hx1 <;>
              rcases zmod2_eq_zero_or_one (y i) with hy0 | hy1 <;> simp_all
          · rintro rfl; funext i; simp [zmod2_add_self]
        simp_rw [heq]
        simp [hx]
    _ = (2 ^ d : ℤ) * (S.card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma sum_walsh1_sq_mul {d : ℕ} (S A : Finset (Fin d → ZMod 2))
    (hsum : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ A) :
    ∑ u : Fin d → ZMod 2, (walsh1 S u) ^ 2 * walsh1 A u = (2 ^ d : ℤ) * (S.card : ℤ) ^ 2 := by
  calc ∑ u : Fin d → ZMod 2, (walsh1 S u) ^ 2 * walsh1 A u
      = ∑ u : Fin d → ZMod 2, ∑ x ∈ S, ∑ y ∈ S, ∑ a ∈ A, z2Sign (dotProduct u (x + y + a)) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [sq, walsh1, walsh1, Finset.sum_mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← z2Sign_add, ← z2Sign_add, dotProduct_add, dotProduct_add]
    _ = ∑ x ∈ S, ∑ y ∈ S, ∑ a ∈ A, ∑ u : Fin d → ZMod 2, z2Sign (dotProduct u (x + y + a)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ x ∈ S, ∑ y ∈ S, ∑ a ∈ A, (if x + y + a = 0 then (2 ^ d : ℤ) else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun a _ => sum_z2Sign_dotProduct (x + y + a)
    _ = ∑ x ∈ S, ∑ _y ∈ S, (2 ^ d : ℤ) := by
        refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
        have heq : ∀ a : Fin d → ZMod 2, (x + y + a = 0) ↔ (a = x + y) := fun a => by
          constructor
          · intro h; funext i
            have hi := congrFun h i
            simp only [Pi.add_apply, Pi.zero_apply] at hi
            rcases zmod2_eq_zero_or_one (x i + y i) with hxy0 | hxy1 <;>
              rcases zmod2_eq_zero_or_one (a i) with ha0 | ha1 <;> simp_all
          · rintro rfl; funext i; simp [zmod2_add_self]
        simp_rw [heq]
        simp [hsum x hx y hy]
    _ = (2 ^ d : ℤ) * (S.card : ℤ) ^ 2 := by
        simp [Finset.sum_const]; ring

/-- **Walsh–Parseval Convolution Pigeonhole:**
If `S + S ⊆ A`, `2 * |A| ≤ 2 ^ d`, and `0 < |S| < 2 ^ d`, then there exists a nonzero character
`u₀ ≠ 0` whose Fourier bias on `A` satisfies `2 * (2 ^ d - |S|) * walsh1 A u₀ ≥ 2 ^ d * |S|`. -/
lemma walsh1_conv_exists_large_character {d : ℕ} (S A : Finset (Fin d → ZMod 2))
    (hsum : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ A)
    (hA : 2 * A.card ≤ 2 ^ d) (hS_pos : 0 < S.card) (hS_lt : S.card < 2 ^ d) :
    ∃ u₀ : Fin d → ZMod 2, u₀ ≠ 0 ∧
      (2 ^ d : ℤ) * (S.card : ℤ) ≤ 2 * ((2 ^ d : ℤ) - (S.card : ℤ)) * walsh1 A u₀ := by
  have hS0 : walsh1 S 0 = (S.card : ℤ) := by simp [walsh1, dotProduct, z2Sign_zero]
  have hA0 : walsh1 A 0 = (A.card : ℤ) := by simp [walsh1, dotProduct, z2Sign_zero]
  let U0 := (Finset.univ : Finset (Fin d → ZMod 2)).erase 0
  have hsum_sq : ∑ u ∈ U0, (walsh1 S u) ^ 2 = ((2 ^ d : ℤ) - (S.card : ℤ)) * (S.card : ℤ) := by
    have h := sum_walsh1_sq S
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d → ZMod 2)), hS0] at h
    change (S.card : ℤ) ^ 2 + ∑ u ∈ U0, (walsh1 S u) ^ 2 = (2 ^ d : ℤ) * (S.card : ℤ) at h
    nlinarith
  have hsum_conv : ∑ u ∈ U0, (walsh1 S u) ^ 2 * walsh1 A u =
      ((2 ^ d : ℤ) - (A.card : ℤ)) * (S.card : ℤ) ^ 2 := by
    have h := sum_walsh1_sq_mul S A hsum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d → ZMod 2)), hS0, hA0] at h
    change (S.card : ℤ) ^ 2 * (A.card : ℤ) + ∑ u ∈ U0, (walsh1 S u) ^ 2 * walsh1 A u =
      (2 ^ d : ℤ) * (S.card : ℤ) ^ 2 at h
    nlinarith
  by_contra hall
  push Not at hall
  have hpos_sum : 0 < ∑ u ∈ U0, (walsh1 S u) ^ 2 := by
    rw [hsum_sq]
    have h1 : (0 : ℤ) < (S.card : ℤ) := by exact_mod_cast hS_pos
    have h2 : (0 : ℤ) < (2 ^ d : ℤ) - (S.card : ℤ) := by
      have : (S.card : ℤ) < (2 ^ d : ℤ) := by exact_mod_cast hS_lt
      omega
    positivity
  have hex_pos : ∃ u ∈ U0, (0 : ℤ) < (walsh1 S u) ^ 2 := by
    by_contra hnone; push Not at hnone
    have hle : ∑ u ∈ U0, (walsh1 S u) ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun u hu => hnone u hu
    omega
  obtain ⟨u₁, hu₁_mem, hu₁_pos⟩ := hex_pos
  have hlt : ∑ u ∈ U0, (walsh1 S u) ^ 2 * (2 * ((2 ^ d : ℤ) - (S.card : ℤ)) * walsh1 A u) <
      ∑ u ∈ U0, (walsh1 S u) ^ 2 * ((2 ^ d : ℤ) * (S.card : ℤ)) := by
    refine Finset.sum_lt_sum ?_ ⟨u₁, hu₁_mem, ?_⟩
    · intro u hu
      have hu_ne : u ≠ 0 := (Finset.mem_erase.mp hu).1
      exact mul_le_mul_of_nonneg_left (le_of_lt (hall u hu_ne)) (sq_nonneg _)
    · have hu₁_ne : u₁ ≠ 0 := (Finset.mem_erase.mp hu₁_mem).1
      exact mul_lt_mul_of_pos_left (hall u₁ hu₁_ne) hu₁_pos
  have hlhs : ∑ u ∈ U0, (walsh1 S u) ^ 2 * (2 * ((2 ^ d : ℤ) - (S.card : ℤ)) * walsh1 A u) =
      2 * ((2 ^ d : ℤ) - (S.card : ℤ)) * (((2 ^ d : ℤ) - (A.card : ℤ)) * (S.card : ℤ) ^ 2) := by
    rw [← hsum_conv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  have hrhs : ∑ u ∈ U0, (walsh1 S u) ^ 2 * ((2 ^ d : ℤ) * (S.card : ℤ)) =
      ((2 ^ d : ℤ) - (S.card : ℤ)) * (2 ^ d : ℤ) * (S.card : ℤ) ^ 2 := by
    rw [← Finset.sum_mul, hsum_sq]; ring
  rw [hlhs, hrhs] at hlt
  have hA_Z : 2 * (A.card : ℤ) ≤ (2 ^ d : ℤ) := by exact_mod_cast hA
  have h1 : (0 : ℤ) ≤ ((2 ^ d : ℤ) - (S.card : ℤ)) := by
    have : (S.card : ℤ) < (2 ^ d : ℤ) := by exact_mod_cast hS_lt
    omega
  have h2 : (0 : ℤ) ≤ (S.card : ℤ) ^ 2 := sq_nonneg _
  have hge : ((2 ^ d : ℤ) - (S.card : ℤ)) * (2 ^ d : ℤ) * (S.card : ℤ) ^ 2 ≤
      2 * ((2 ^ d : ℤ) - (S.card : ℤ)) * (((2 ^ d : ℤ) - (A.card : ℤ)) * (S.card : ℤ) ^ 2) := by
    have hmid : (2 ^ d : ℤ) ≤ 2 * ((2 ^ d : ℤ) - (A.card : ℤ)) := by omega
    have hprod := mul_le_mul_of_nonneg_left hmid h1
    have hprod2 := mul_le_mul_of_nonneg_right hprod h2
    linarith
  omega

/-- Subadditivity of `finrank (range (A + B))` for linear maps. -/
lemma finrank_range_add_le {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K E] [FiniteDimensional K F]
    (A B : E →ₗ[K] F) :
    finrank K (LinearMap.range (A + B)) ≤
      finrank K (LinearMap.range A) + finrank K (LinearMap.range B) := by
  have hle : LinearMap.range (A + B) ≤ LinearMap.range A ⊔ LinearMap.range B := by
    rintro y ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have h1 : finrank K (LinearMap.range (A + B)) ≤ finrank K ↥(LinearMap.range A ⊔ LinearMap.range B) :=
    Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A) (LinearMap.range B)
  omega

/-- Majority-zero lemma: a linear functional over `𝔽₂` that is nonzero on strictly fewer than half
of a finite vector space must be identically zero. -/
lemma linear_eq_zero_of_two_mul_support_lt {K : Type*} [AddCommGroup K] [Module (ZMod 2) K]
    [Fintype K] (φ : K →ₗ[ZMod 2] ZMod 2) [DecidablePred (fun x : K => φ x ≠ 0)]
    (hlt : 2 * (Finset.univ.filter (fun x : K => φ x ≠ 0)).card < Fintype.card K) :
    φ = 0 := by
  by_contra hne
  have hsum := sum_z2Sign_linear_eq_zero φ hne
  have hwt := walshZ2_eq_card_sub_two_wt (fun x : K => φ x)
  have heq_filt : Finset.univ.filter (fun x : K => φ x = 1) =
      Finset.univ.filter (fun x : K => φ x ≠ 0) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (φ x) with h | h <;> simp [h]
  have hwt_eq : wtZ2 (fun x : K => φ x) = (Finset.univ.filter (fun x : K => φ x ≠ 0)).card := by
    simp [wtZ2, heq_filt]
  have hw0 : walshZ2 (fun x : K => φ x) = 0 := hsum
  rw [hw0, hwt_eq] at hwt
  omega

/-- Rank-4 contradiction helper: if `B = T h` pairs `(aStar, e₁) ↦ 1` and `(x, y) ↦ 1` while
`aStar` is orthogonal to `x, y`, then `finrank (range (T h)) ≥ 4`. -/
private lemma rank4_of_symp_pair_and_perp {d : ℕ}
    (T : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (halt23 : ∀ x y, T x y y = 0) (hsymm23 : ∀ x y z, T x y z = T x z y)
    (h aStar e₁ x y : Fin d → ZMod 2)
    (hTae1 : T h aStar e₁ = 1) (hTax : T h aStar x = 0) (hTay : T h aStar y = 0)
    (hTxy : T h x y = 1) :
    4 ≤ finrank (ZMod 2) (LinearMap.range (T h)) := by
  let x' : Fin d → ZMod 2 := x + (T h e₁ x) • aStar
  let y' : Fin d → ZMod 2 := y + (T h e₁ y) • aStar
  let v : Fin 4 → (Fin d → ZMod 2) := ![aStar, e₁, x', y']
  have hv01 : T h (v 0) (v 1) = 1 := hTae1
  have hv02 : T h (v 0) (v 2) = 0 := by
    change T h aStar (x + (T h e₁ x) • aStar) = 0
    rw [map_add, map_smul, hTax, halt23, smul_zero, add_zero]
  have hv03 : T h (v 0) (v 3) = 0 := by
    change T h aStar (y + (T h e₁ y) • aStar) = 0
    rw [map_add, map_smul, hTay, halt23, smul_zero, add_zero]
  have hv12 : T h (v 1) (v 2) = 0 := by
    change T h e₁ (x + (T h e₁ x) • aStar) = 0
    rw [map_add, map_smul, hsymm23 h e₁ aStar, hTae1, smul_eq_mul, mul_one, zmod2_add_self]
  have hv13 : T h (v 1) (v 3) = 0 := by
    change T h e₁ (y + (T h e₁ y) • aStar) = 0
    rw [map_add, map_smul, hsymm23 h e₁ aStar, hTae1, smul_eq_mul, mul_one, zmod2_add_self]
  have hv23 : T h (v 2) (v 3) = 1 := by
    change T h (x + (T h e₁ x) • aStar) (y + (T h e₁ y) • aStar) = 1
    rw [map_add (T h), map_smul (T h), LinearMap.add_apply, LinearMap.smul_apply,
      map_add, map_add, map_smul, map_smul, hTxy, hsymm23 h x aStar, hTax, hTay, halt23]
    simp
  let Ψ : (Fin 4 → ZMod 2) →ₗ[ZMod 2] LinearMap.range (T h) :=
    { toFun := fun c => ⟨T h (∑ i : Fin 4, c i • v i), ⟨∑ i : Fin 4, c i • v i, rfl⟩⟩
      map_add' := fun c₁ c₂ => by
        apply Subtype.ext; change T h _ = T h _ + T h _
        rw [← map_add]; congr 1; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, add_smul]
      map_smul' := fun s c => by
        apply Subtype.ext; change T h _ = s • T h _
        rw [← map_smul]; congr 1; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, smul_smul] }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hc0 : ∀ z, T h (∑ i : Fin 4, c i • v i) z = 0 := fun z =>
      LinearMap.congr_fun (congrArg Subtype.val hc) z
    have hexp : ∀ z, c 0 * T h (v 0) z + c 1 * T h (v 1) z +
        c 2 * T h (v 2) z + c 3 * T h (v 3) z = 0 := fun z => by
      have hz := hc0 z
      rw [map_sum, LinearMap.sum_apply, Fin.sum_univ_four] at hz
      simpa [map_smul, LinearMap.smul_apply, smul_eq_mul, add_assoc] using hz
    funext i; fin_cases i
    · have h0 := hexp (v 1)
      rw [hv01, halt23, hsymm23 h (v 2) (v 1), hv12, hsymm23 h (v 3) (v 1), hv13] at h0
      simpa using h0
    · have h0 := hexp (v 0)
      rw [halt23, hsymm23 h (v 1) (v 0), hv01, hsymm23 h (v 2) (v 0), hv02,
        hsymm23 h (v 3) (v 0), hv03] at h0
      simpa using h0
    · have h0 := hexp (v 3)
      rw [hv03, hv13, hv23, halt23] at h0; simpa using h0
    · have h0 := hexp (v 2)
      rw [hv02, hv12, halt23, hsymm23 h (v 3) (v 2), hv23] at h0; simpa using h0
  calc 4 = finrank (ZMod 2) (Fin 4 → ZMod 2) := (Module.finrank_fin_fun (ZMod 2)).symm
    _ = finrank (ZMod 2) (LinearMap.range Ψ) := (LinearMap.finrank_range_of_inj hΨ_inj).symm
    _ ≤ finrank (ZMod 2) (LinearMap.range (T h)) := Submodule.finrank_le _

/-- 8-case symmetry knockout: if a totally symmetric alternating trilinear form `T` on `H`
vanishes whenever `B h x = 0` and `B h y = 0` (for an alternating symmetric bilinear form `B` on `H`),
then `T` vanishes identically on `H`. -/
private lemma alternating_trilinear_eight_case_knockout {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    (T : H →ₗ[ZMod 2] H →ₗ[ZMod 2] H →ₗ[ZMod 2] ZMod 2)
    (halt12 : ∀ x y, T x x y = 0)
    (hsymm12 : ∀ x y z, T x y z = T y x z) (hsymm23 : ∀ x y z, T x y z = T x z y)
    (B : H →ₗ[ZMod 2] H →ₗ[ZMod 2] ZMod 2)
    (hB_symm : ∀ x y, B x y = B y x) (hB_alt : ∀ x, B x x = 0)
    (hKill : ∀ h x y : H, B h x = 0 → B h y = 0 → T h x y = 0) :
    ∀ h x y : H, T h x y = 0 := by
  intro h x y
  rcases zmod2_eq_zero_or_one (B h x) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (B h y) with h2 | h2 <;>
    rcases zmod2_eq_zero_or_one (B x y) with h3 | h3
  · exact hKill h x y h1 h2
  · exact hKill h x y h1 h2
  · rw [hsymm12]
    exact hKill x h y (by rw [hB_symm]; exact h1) h3
  · have h0 := hKill (h + x) x y
      (by rw [map_add, LinearMap.add_apply, h1, hB_alt, add_zero])
      (by rw [map_add, LinearMap.add_apply, h2, h3, zmod2_add_self])
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, halt12, add_zero] at h0
    exact h0
  · have h0 := hKill y h x (by rw [hB_symm]; exact h2) (by rw [hB_symm]; exact h3)
    rw [hsymm12 h x y, hsymm23 x h y, hsymm12 x y h, hsymm23 y x h]
    exact h0
  · have h0 := hKill (h + y) x y
      (by rw [map_add, LinearMap.add_apply, h1, hB_symm y x, h3, zmod2_add_self])
      (by rw [map_add, LinearMap.add_apply, h2, hB_alt, add_zero])
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hsymm23 y x y, halt12, add_zero] at h0
    exact h0
  · have h0 := hKill (x + y) h x
      (by rw [map_add, LinearMap.add_apply, hB_symm x h, h1, hB_symm y h, h2, zmod2_add_self])
      (by rw [map_add, LinearMap.add_apply, hB_alt, hB_symm y x, h3, add_zero])
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hsymm23 x h x, halt12, zero_add] at h0
    rw [hsymm12 h x y, hsymm23 x h y, hsymm12 x y h, hsymm23 y x h]
    exact h0
  · have h0 := hKill (h + x + y) h x
      (by rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        hB_alt, hB_symm x h, h1, hB_symm y h, h2, zero_add, zmod2_add_self])
      (by rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        h1, hB_alt, hB_symm y x, h3, add_zero, zmod2_add_self])
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.add_apply, halt12, zero_add, hsymm23 x h x, halt12, zero_add] at h0
    rw [hsymm12 h x y, hsymm23 x h y, hsymm12 x y h, hsymm23 y x h]
    exact h0

open scoped Classical in
/-- Majority-zero orthogonality killer on a hyperplane `H`: if `S ∩ H` has density `≥ 649/702`
and `ker B_H` has density `≤ 1/65536` inside `H`, and every `u ∈ (S ∩ H) \ ker B_H` kills `T u x y`
when `B_H u x = B_H u y = 0`, then EVERY `h ∈ H` with `B_H h x = B_H h y = 0` kills `T h x y`. -/
private lemma rm3_majority_kill_on_hyperplane {d : ℕ}
    (T : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (aStar : Fin d → ZMod 2)
    (H : Submodule (ZMod 2) (Fin d → ZMod 2))
    (S : Finset (Fin d → ZMod 2))
    (B_H : H →ₗ[ZMod 2] H →ₗ[ZMod 2] ZMod 2)
    (hB_H_def : ∀ h₁ h₂ : H, B_H h₁ h₂ = T aStar h₁.1 h₂.1)
    (hB_H_symm : ∀ h₁ h₂ : H, B_H h₁ h₂ = B_H h₂ h₁)
    (hSH_density : 649 * Fintype.card H ≤ 702 * (S.filter (fun x => x ∈ H)).card)
    (hker_BH_card : 65536 * Fintype.card (LinearMap.ker B_H) ≤ Fintype.card H)
    (hRank4 : ∀ h x y : H, h.1 ∈ S → h ∉ LinearMap.ker B_H →
      B_H h x = 0 → B_H h y = 0 → T h.1 x.1 y.1 = 0) :
    ∀ h x y : H, B_H h x = 0 → B_H h y = 0 → T h.1 x.1 y.1 = 0 := by
  intro h x y hBx hBy
  let SH := S.filter (fun u => u ∈ H)
  -- Single-level submodule of `Fin d → ZMod 2` (avoids nested-submodule typeclass overhead)!
  let Kxy : Submodule (ZMod 2) (Fin d → ZMod 2) :=
    H ⊓ LinearMap.ker (T aStar x.1) ⊓ LinearMap.ker (T aStar y.1)
  let πxy : H →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun u i => if i = 0 then B_H x u else B_H y u
      map_add' := fun u₁ u₂ => by funext i; simp only [Pi.add_apply, map_add]; split_ifs <;> rfl
      map_smul' := fun c u => by funext i; simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl }
  have hker_map : (LinearMap.ker πxy).map H.subtype = Kxy := by
    ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, Kxy, Submodule.mem_inf]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h1 : B_H x u = 0 := by simpa [πxy] using congrFun hu 0
      have h2 : B_H y u = 0 := by simpa [πxy] using congrFun hu 1
      rw [hB_H_def] at h1 h2
      exact ⟨⟨u.2, h1⟩, h2⟩
    · rintro ⟨⟨hvH, hvx⟩, hvy⟩
      refine ⟨⟨v, hvH⟩, ?_, rfl⟩
      funext i; fin_cases i
      · change B_H x ⟨v, hvH⟩ = 0; rw [hB_H_def]; exact hvx
      · change B_H y ⟨v, hvH⟩ = 0; rw [hB_H_def]; exact hvy
  have hKxy_card : Fintype.card H ≤ 4 * Fintype.card Kxy := by
    have hrn := LinearMap.finrank_range_add_finrank_ker πxy
    have hrg_le : finrank (ZMod 2) (LinearMap.range πxy) ≤ 2 := by
      have := Submodule.finrank_le (LinearMap.range πxy)
      rwa [Module.finrank_fin_fun] at this
    have hdim_eq : finrank (ZMod 2) Kxy = finrank (ZMod 2) (LinearMap.ker πxy) := by
      rw [← hker_map, Submodule.finrank_map_subtype_eq]
    rw [card_submodule_zmod2 H, card_submodule_zmod2 Kxy]
    calc 2 ^ finrank (ZMod 2) H
        ≤ 2 ^ (2 + finrank (ZMod 2) Kxy) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 4 * 2 ^ finrank (ZMod 2) Kxy := by rw [pow_add]; norm_num
  let φ : Kxy →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u => T u.1 x.1 y.1
      map_add' := fun u₁ u₂ => by change T (u₁.1 + u₂.1) x.1 y.1 = _; simp [map_add]
      map_smul' := fun c u => by change T (c • u.1) x.1 y.1 = _; simp [map_smul] }
  have hbad_le : (Finset.univ.filter (fun u : Kxy => φ u ≠ 0)).card ≤
      (Fintype.card H - SH.card) + Fintype.card (LinearMap.ker B_H) := by
    let Bad := Finset.univ.filter (fun u : Kxy => φ u ≠ 0)
    let Bad1 := Bad.filter (fun u => u.1 ∉ S)
    let Bad2 := Bad.filter (fun u => (⟨u.1, u.2.1.1⟩ : H) ∈ LinearMap.ker B_H)
    have hsub : Bad ⊆ Bad1 ∪ Bad2 := by
      intro u hu
      rw [Finset.mem_union]
      by_cases huS : u.1 ∈ S
      · right
        have hker : (⟨u.1, u.2.1.1⟩ : H) ∈ LinearMap.ker B_H := by
          by_contra hnk
          have hBxu : B_H ⟨u.1, u.2.1.1⟩ x = 0 := by rw [hB_H_symm, hB_H_def]; exact u.2.1.2
          have hByu : B_H ⟨u.1, u.2.1.1⟩ y = 0 := by rw [hB_H_symm, hB_H_def]; exact u.2.2
          exact (Finset.mem_filter.mp hu).2 (hRank4 ⟨u.1, u.2.1.1⟩ x y huS hnk hBxu hByu)
        exact Finset.mem_filter.mpr ⟨hu, hker⟩
      · left; exact Finset.mem_filter.mpr ⟨hu, huS⟩
    have hBad1_le : Bad1.card ≤ Fintype.card H - SH.card := by
      let H_not_S := (Finset.univ : Finset H).filter (fun u => u.1 ∉ S)
      have hinj : Bad1.card ≤ H_not_S.card :=
        Finset.card_le_card_of_injOn (fun u : Kxy => (⟨u.1, u.2.1.1⟩ : H))
          (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
          (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : H → Fin d → ZMod 2) h))
      have hSH_le : SH.card ≤ ((Finset.univ : Finset H).filter (fun u => u.1 ∈ S)).card :=
        Finset.card_le_card_of_injOn (fun v => if hv : v ∈ H then (⟨v, hv⟩ : H) else 0)
          (fun v hv => by
            rcases Finset.mem_filter.mp hv with ⟨hvS, hvH⟩
            simp [hvH, hvS])
          (fun v₁ hv₁ v₂ hv₂ heq => by
            have h1 : v₁ ∈ H := (Finset.mem_filter.mp hv₁).2
            have h2 : v₂ ∈ H := (Finset.mem_filter.mp hv₂).2
            simp only [h1, h2, ↓reduceDIte] at heq
            exact congrArg Subtype.val heq)
      have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset H))
        (p := fun u : H => u.1 ∈ S)
      rw [Finset.card_univ] at hsplit
      change ((Finset.univ : Finset H).filter (fun u => u.1 ∈ S)).card + H_not_S.card = Fintype.card H at hsplit
      omega
    have hBad2_le : Bad2.card ≤ Fintype.card (LinearMap.ker B_H) := by
      rw [Fintype.card_of_subtype (Finset.univ.filter (fun v : H => v ∈ LinearMap.ker B_H)) (by simp)]
      exact Finset.card_le_card_of_injOn (fun u : Kxy => (⟨u.1, u.2.1.1⟩ : H))
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : H → Fin d → ZMod 2) h))
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hBad1_le hBad2_le))
  have hlt : 2 * (Finset.univ.filter (fun u : Kxy => φ u ≠ 0)).card < Fintype.card Kxy := by
    have hH_pos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
    change 649 * Fintype.card H ≤ 702 * SH.card at hSH_density
    omega
  have hφ0 : φ = 0 := linear_eq_zero_of_two_mul_support_lt φ hlt
  have hh_mem : h.1 ∈ Kxy := by
    refine ⟨⟨h.2, ?_⟩, ?_⟩
    · change T aStar x.1 h.1 = 0; rw [← hB_H_def, hB_H_symm]; exact hBx
    · change T aStar y.1 h.1 = 0; rw [← hB_H_def, hB_H_symm]; exact hBy
  have h0 := LinearMap.congr_fun hφ0 ⟨h.1, hh_mem⟩
  rw [LinearMap.zero_apply] at h0
  exact h0

/-- Pullback of `IsDegLe 2` along a linear map `π : E₁ →ₗ E₂` restricted to `ker (L₂ ∘ π)`. -/
private lemma isDegLe_pullback_ker {E₁ E₂ : Type*} [AddCommGroup E₁] [Module (ZMod 2) E₁]
    [AddCommGroup E₂] [Module (ZMod 2) E₂]
    (π : E₁ →ₗ[ZMod 2] E₂) (f₁ : E₁ → ZMod 2) (f₂ : E₂ → ZMod 2)
    (hfac : ∀ x, f₁ x = f₂ (π x)) (L₂ : E₂ →ₗ[ZMod 2] ZMod 2)
    (hL₂ : IsDegLe 2 (fun y : LinearMap.ker L₂ => f₂ y.1)) :
    IsDegLe 2 (fun x : LinearMap.ker (L₂.comp π) => f₁ x.1) := by
  let π_ker : LinearMap.ker (L₂.comp π) →ₗ[ZMod 2] LinearMap.ker L₂ :=
    { toFun := fun x => ⟨π x.1, x.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add π _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul π _ _) }
  intro dirs x
  have h : (fun z : LinearMap.ker (L₂.comp π) => f₁ z.1) =
      fun z => (fun y : LinearMap.ker L₂ => f₂ y.1) (π_ker z) := by
    funext z; exact hfac z.1
  rw [h, f2DerivIter_comp_linear π_ker dirs (fun y : LinearMap.ker L₂ => f₂ y.1) x]
  exact hL₂ (fun i => π_ker (dirs i)) (π_ker x)

/-- **Core Quarter-Weight Dichotomy (Nondegenerate Trilinear Kernel Case `ker T = ⊥`):**
If `IsDegLe 3 f`, `4 * wtZ2 f ≤ 2 ^ d`, and the alternating trilinear form `T` of `f` has `ker T = ⊥`,
then either `f` drops to `IsDegLe 2` on a hyperplane `ker L`, or `polarForm f` has separable rank
`≤ 3150`. -/
lemma rm3_quarter_weight_dichotomy_ker_bot {d : ℕ} {f : (Fin d → ZMod 2) → ZMod 2}
    (hf : IsDegLe 3 f) (hwt : 4 * wtZ2 f ≤ 2 ^ d)
    (T : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hT_val : ∀ x y z, T x y z = f2Deriv x (f2Deriv y (f2Deriv z f)) 0)
    (hT_pf : ∀ a x y, T a x y = polarForm (f2Deriv a f) x y)
    (halt12 : ∀ x y, T x x y = 0) (halt23 : ∀ x y, T x y y = 0)
    (hsymm12 : ∀ x y z, T x y z = T y x z) (hsymm23 : ∀ x y z, T x y z = T x z y)
    (hker_bot : LinearMap.ker T = ⊥) :
    (∃ L : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      IsDegLe 2 (fun x : LinearMap.ker L => f x.1)) ∨
    (∃ (G H : Fin 3150 → (Fin d → ZMod 2) → ZMod 2),
      ∀ x y : Fin d → ZMod 2, polarForm f x y = ∑ k : Fin 3150, G k x * H k y) := by
  classical
  -- Split on whether all slice ranks are `≤ 14` (Branch 1) or some `a*` has slice rank `≥ 16` (Branch 2)!
  by_cases hbdd : ∀ a : Fin d → ZMod 2, finrank (ZMod 2) (LinearMap.range (T a)) ≤ 14
  · -- **BRANCH 1:** All slice ranks `≤ 14` ⇒ `d ≤ 15 * 105 = 1575` ⇒ `polarForm` rank `≤ 2d ≤ 3150`!
    right
    have hcodim := alternating_trilinear_bounded_slice_rank_codim_le T halt12 halt23 hbdd
    rw [Module.finrank_fin_fun, hker_bot, finrank_bot, Nat.sub_zero] at hcodim
    have hd_le : d ≤ 1575 := by omega
    obtain ⟨G0, H0, hGH0⟩ := deg3_polarForm_separable_rank_le_two_mul_dim hf
    let G : Fin 3150 → (Fin d → ZMod 2) → ZMod 2 := fun k x =>
      if h : k.1 < 2 * d then G0 ⟨k.1, h⟩ x else 0
    let H : Fin 3150 → (Fin d → ZMod 2) → ZMod 2 := fun k y =>
      if h : k.1 < 2 * d then H0 ⟨k.1, h⟩ y else 0
    refine ⟨G, H, fun x y => ?_⟩
    rw [hGH0 x y]
    symm
    calc ∑ k : Fin 3150, G k x * H k y
        = ∑ k ∈ Finset.univ.filter (fun k : Fin 3150 => k.1 < 2 * d), G k x * H k y := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp [G, hk]
      _ = ∑ j : Fin (2 * d), G0 j x * H0 j y := by
          refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
          · intro k hk; have hlt : k.1 < 2 * d := (Finset.mem_filter.mp hk).2; simp [G, H, hlt]
  · -- **BRANCH 2:** Some `a*` has slice rank `≥ 16` ⇒ Walsh + Parseval + 8-case knockout yields 1-cut!
    left
    push Not at hbdd
    obtain ⟨aStar, haStar_gt⟩ := hbdd
    have hrk_even : ∀ a : Fin d → ZMod 2, Even (finrank (ZMod 2) (LinearMap.range (T a))) := fun a =>
      even_finrank_range_alternating d (Module.finrank_fin_fun (ZMod 2)) (T a) (halt23 a)
    have haStar_ge16 : 16 ≤ finrank (ZMod 2) (LinearMap.range (T aStar)) := by
      rcases hrk_even aStar with ⟨t, ht⟩; omega
    have hd_ge16 : 16 ≤ d := by
      have hle : finrank (ZMod 2) (LinearMap.range (T aStar)) ≤ d := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (T aStar)
        rw [Module.finrank_fin_fun] at hrn; omega
      omega
    -- Subadditivity of slice ranks over `ZMod 2`
    have hrk_add : ∀ x y : Fin d → ZMod 2,
        finrank (ZMod 2) (LinearMap.range (T (x + y))) ≤
          finrank (ZMod 2) (LinearMap.range (T x)) + finrank (ZMod 2) (LinearMap.range (T y)) :=
      fun x y => by rw [map_add]; exact finrank_range_add_le (T x) (T y)
    have hrk_shift : ∀ w : Fin d → ZMod 2,
        finrank (ZMod 2) (LinearMap.range (T aStar)) ≤
          finrank (ZMod 2) (LinearMap.range (T (aStar + w))) + finrank (ZMod 2) (LinearMap.range (T w)) := by
      intro w
      have hxeq : aStar = (aStar + w) + w := by
        funext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
      conv_lhs => rw [hxeq]
      exact hrk_add (aStar + w) w
    have hrk_zero_iff : ∀ a : Fin d → ZMod 2,
        finrank (ZMod 2) (LinearMap.range (T a)) = 0 ↔ a = 0 := fun a => by
      constructor
      · intro h0
        have hrg : LinearMap.range (T a) = ⊥ := Submodule.finrank_eq_zero.mp h0
        have hTa : T a = 0 := LinearMap.range_eq_bot.mp hrg
        have hmem : a ∈ LinearMap.ker T := hTa
        rwa [hker_bot, Submodule.mem_bot] at hmem
      · rintro rfl; rw [map_zero, LinearMap.range_zero, finrank_bot]
    -- Define sets `A` (rank ≤ 4), `S` (rank = 2), `B4` (rank = 4) and their `a*`-translates!
    let A : Finset (Fin d → ZMod 2) :=
      Finset.univ.filter (fun w => finrank (ZMod 2) (LinearMap.range (T w)) ≤ 4)
    let S : Finset (Fin d → ZMod 2) :=
      Finset.univ.filter (fun w => finrank (ZMod 2) (LinearMap.range (T w)) = 2)
    let B4 : Finset (Fin d → ZMod 2) :=
      Finset.univ.filter (fun w => finrank (ZMod 2) (LinearMap.range (T w)) = 4)
    let A04 : Finset (Fin d → ZMod 2) := insert 0 B4
    let aA : Finset (Fin d → ZMod 2) := A.image (fun w => aStar + w)
    let aS : Finset (Fin d → ZMod 2) := S.image (fun w => aStar + w)
    let aA04 : Finset (Fin d → ZMod 2) := A04.image (fun w => aStar + w)
    have hshift_inj : Function.Injective (fun w : Fin d → ZMod 2 => aStar + w) := add_right_injective aStar
    have haA_card : aA.card = A.card := Finset.card_image_of_injective A hshift_inj
    have haS_card : aS.card = S.card := Finset.card_image_of_injective S hshift_inj
    have haA04_card : aA04.card = A04.card := Finset.card_image_of_injective A04 hshift_inj
    have h0_not_B4 : (0 : Fin d → ZMod 2) ∉ B4 := by
      simp only [B4, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [(hrk_zero_iff 0).mpr rfl]; omega
    have hA04_card : A04.card = B4.card + 1 := Finset.card_insert_of_notMem h0_not_B4
    have hA_card_split : A.card = 1 + S.card + B4.card := by
      have hdisj1 : Disjoint S B4 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have h0_not_SB : (0 : Fin d → ZMod 2) ∉ S ∪ B4 := by
        simp only [Finset.mem_union, S, B4, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [(hrk_zero_iff 0).mpr rfl]; omega
      have hA_eq : A = insert 0 (S ∪ B4) := by
        ext w; simp only [A, Finset.mem_insert, Finset.mem_union, S, B4, Finset.mem_filter,
          Finset.mem_univ, true_and]
        rcases hrk_even w with ⟨t, ht⟩
        constructor
        · intro hle
          have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
          rcases this with rfl | rfl | rfl
          · left; exact (hrk_zero_iff w).mp (by omega)
          · right; left; omega
          · right; right; omega
        · rintro (rfl | h2 | h4)
          · rw [(hrk_zero_iff 0).mpr rfl]; omega
          · omega
          · omega
      rw [hA_eq, Finset.card_insert_of_notMem h0_not_SB, Finset.card_union_of_disjoint hdisj1]
      omega
    have hA_disj_aA : Disjoint A aA := by
      refine Finset.disjoint_left.mpr fun a ha ha' => ?_
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rcases Finset.mem_image.mp ha' with ⟨w, hw, rfl⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hsh := hrk_shift w
      omega
    have h2A_le : 2 * A.card ≤ 2 ^ d := by
      have hunion : (A ∪ aA).card ≤ (Finset.univ : Finset (Fin d → ZMod 2)).card :=
        Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hA_disj_aA, haA_card, Finset.card_univ, card_fin_fun_zmod2] at hunion
      omega
    -- Pointwise Walsh bound for `128 * walshZ2 (f2Deriv a f)`!
    have hpt_walsh : ∀ a : Fin d → ZMod 2,
        128 * walshZ2 (f2Deriv a f) ≤ (2 ^ d : ℤ) * (16
          + (if a = 0 then (112 : ℤ) else 0)
          + (if a ∈ S then (48 : ℤ) else 0)
          + (if a ∈ B4 then (16 : ℤ) else 0)
          - (if a ∈ aS then (15 : ℤ) else 0)
          - (if a ∈ aA04 then (14 : ℤ) else 0)) := by
      intro a
      have hB_a : ∀ x y, T a x y = polarForm (f2Deriv a f) x y := hT_pf a
      have hnot_aA_of_A : a ∈ A → a ∉ aS ∧ a ∉ aA04 := fun ha => by
        have hna : a ∉ aA := Finset.disjoint_left.mp hA_disj_aA ha
        refine ⟨fun h => hna ?_, fun h => hna ?_⟩
        · rcases Finset.mem_image.mp h with ⟨w, hw, rfl⟩
          exact Finset.mem_image_of_mem _ (by simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; omega)
        · rcases Finset.mem_image.mp h with ⟨w, hw, rfl⟩
          refine Finset.mem_image_of_mem _ ?_
          simp only [A04, Finset.mem_insert, B4, A, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          rcases hw with rfl | h4
          · rw [(hrk_zero_iff 0).mpr rfl]; omega
          · omega
      by_cases ha0 : a = 0
      · subst ha0
        have haA : (0 : Fin d → ZMod 2) ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(hrk_zero_iff 0).mpr rfl]; omega
        obtain ⟨hn1, hn2⟩ := hnot_aA_of_A haA
        have h0_not_S : (0 : Fin d → ZMod 2) ∉ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(hrk_zero_iff 0).mpr rfl]; omega
        simp only [↓reduceIte, h0_not_S, h0_not_B4, hn1, hn2]
        have hw0 : walshZ2 (f2Deriv 0 f) = (2 ^ d : ℤ) := by
          have : ∀ x, f2Deriv 0 f x = 0 := fun x => by simp [f2Deriv, zmod2_add_self]
          simp [walshZ2, this, z2Sign_zero]
        rw [hw0]; linarith
      · by_cases haS : a ∈ S
        · have haA : a ∈ A := by
            simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and] at haS ⊢; omega
          obtain ⟨hn1, hn2⟩ := hnot_aA_of_A haA
          have hnB4 : a ∉ B4 := by
            simp only [S, B4, Finset.mem_filter, Finset.mem_univ, true_and] at haS ⊢; omega
          simp only [ha0, haS, hnB4, hn1, hn2, ↓reduceIte]
          have hbd := walshZ2_deg2_bound_of_rank_ge (k := 1) (T a) hB_a (by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at haS; omega)
          norm_num at hbd; linarith
        · by_cases haB4 : a ∈ B4
          · have haA : a ∈ A := by
              simp only [A, B4, Finset.mem_filter, Finset.mem_univ, true_and] at haB4 ⊢; omega
            obtain ⟨hn1, hn2⟩ := hnot_aA_of_A haA
            simp only [ha0, haS, haB4, hn1, hn2, ↓reduceIte]
            have hbd := walshZ2_deg2_bound_of_rank_ge (k := 2) (T a) hB_a (by
              simp only [B4, Finset.mem_filter, Finset.mem_univ, true_and] at haB4; omega)
            norm_num at hbd; linarith
          · by_cases haaS : a ∈ aS
            · have hnaA04 : a ∉ aA04 := by
                intro hmem
                rcases Finset.mem_image.mp haaS with ⟨w₁, hw₁, heq1⟩
                rcases Finset.mem_image.mp hmem with ⟨w₂, hw₂, heq2⟩
                have hw_eq : w₁ = w₂ := hshift_inj (heq1.trans heq2.symm)
                subst hw_eq
                simp only [S, A04, Finset.mem_insert, B4, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
                rcases hw₂ with rfl | h4
                · rw [(hrk_zero_iff 0).mpr rfl] at hw₁; omega
                · omega
              simp only [ha0, haS, haB4, haaS, hnaA04, ↓reduceIte]
              rcases Finset.mem_image.mp haaS with ⟨w, hw, rfl⟩
              have hsh := hrk_shift w
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
              have hbd := walshZ2_deg2_bound_of_rank_ge (k := 7) (T (aStar + w)) hB_a (by omega)
              norm_num at hbd; linarith
            · by_cases haa04 : a ∈ aA04
              · simp only [ha0, haS, haB4, haaS, haa04, ↓reduceIte]
                rcases Finset.mem_image.mp haa04 with ⟨w, hw, rfl⟩
                have hsh := hrk_shift w
                have hw_le4 : finrank (ZMod 2) (LinearMap.range (T w)) ≤ 4 := by
                  simp only [A04, Finset.mem_insert, B4, Finset.mem_filter, Finset.mem_univ, true_and] at hw
                  rcases hw with rfl | h4
                  · rw [(hrk_zero_iff 0).mpr rfl]; omega
                  · omega
                have hbd := walshZ2_deg2_bound_of_rank_ge (k := 6) (T (aStar + w)) hB_a (by omega)
                norm_num at hbd; linarith
              · simp only [ha0, haS, haB4, haaS, haa04, ↓reduceIte]
                have hge6 : 2 * 3 ≤ finrank (ZMod 2) (LinearMap.range (T a)) := by
                  rcases hrk_even a with ⟨t, ht⟩
                  have hne0 : finrank (ZMod 2) (LinearMap.range (T a)) ≠ 0 :=
                    fun h => ha0 ((hrk_zero_iff a).mp h)
                  have hne2 : finrank (ZMod 2) (LinearMap.range (T a)) ≠ 2 := by
                    simpa [S] using haS
                  have hne4 : finrank (ZMod 2) (LinearMap.range (T a)) ≠ 4 := by
                    simpa [B4] using haB4
                  omega
                have hbd := walshZ2_deg2_bound_of_rank_ge (k := 3) (T a) hB_a hge6
                norm_num at hbd; linarith
    -- Sum the pointwise Walsh bound over all `a` to get `25 * 2^d ≤ 52 * S.card`!
    have hS_lower : 25 * 2 ^ d ≤ 52 * S.card := by
      have hsum_le := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hpt_walsh a
      rw [← Finset.mul_sum, ← walshZ2_sq_eq_sum_deriv, ← Finset.mul_sum] at hsum_le
      have hrhs_eval : ∑ a : Fin d → ZMod 2, ((16 : ℤ)
            + (if a = 0 then (112 : ℤ) else 0)
            + (if a ∈ S then (48 : ℤ) else 0)
            + (if a ∈ B4 then (16 : ℤ) else 0)
            - (if a ∈ aS then (15 : ℤ) else 0)
            - (if a ∈ aA04 then (14 : ℤ) else 0))
          = 16 * (2 ^ d : ℤ) + 112 + 48 * (S.card : ℤ) + 16 * (B4.card : ℤ)
            - 15 * (aS.card : ℤ) - 14 * (aA04.card : ℤ) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, card_fin_fun_zmod2, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter]
        push_cast; ring
      rw [hrhs_eval, haS_card, haA04_card, hA04_card] at hsum_le
      push_cast at hsum_le
      have hwt_sq : 32 * ((2 ^ d : ℤ) * (2 ^ d : ℤ)) ≤ 128 * (walshZ2 f) ^ 2 := by
        have hw := walshZ2_eq_card_sub_two_wt f
        rw [card_fin_fun_zmod2] at hw
        push_cast at hw
        have hwtZ : 4 * (wtZ2 f : ℤ) ≤ (2 ^ d : ℤ) := by exact_mod_cast hwt
        have h2w : (2 ^ d : ℤ) ≤ 2 * walshZ2 f := by omega
        nlinarith
      have h2d_pos : (0 : ℤ) < (2 ^ d : ℤ) := by positivity
      have h15 : 15 * (2 ^ d : ℤ) ≤ 96 + 31 * (S.card : ℤ) := by
        have h2AZ : 2 * (A.card : ℤ) ≤ (2 ^ d : ℤ) := by exact_mod_cast h2A_le
        have hAspl : (A.card : ℤ) = 1 + (S.card : ℤ) + (B4.card : ℤ) := by exact_mod_cast hA_card_split
        have hcomb : 32 * (2 ^ d : ℤ) ≤ 16 * (2 ^ d : ℤ) + 112 + 48 * (S.card : ℤ) +
            16 * (B4.card : ℤ) - 15 * (S.card : ℤ) - 14 * ((B4.card : ℤ) + 1) := by
          nlinarith
        omega
      have h2d_ge : (65536 : ℤ) ≤ (2 ^ d : ℤ) := by
        have : 2 ^ 16 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd_ge16
        exact_mod_cast this
      have h25Z : 25 * (2 ^ d : ℤ) ≤ 52 * (S.card : ℤ) := by omega
      exact_mod_cast h25Z
    -- Apply Walsh–Parseval convolution pigeonhole to `S + S ⊆ A`!
    have hSS_sub_A : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ A := by
      intro x hx y hy
      simp only [S, A, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
      have h := hrk_add x y; omega
    have hS_pos : 0 < S.card := by
      have : 0 < 2 ^ d := by positivity
      omega
    have hS_lt : S.card < 2 ^ d := by omega
    obtain ⟨u₀, hu₀_ne, hu₀_bias⟩ :=
      walsh1_conv_exists_large_character S A hSS_sub_A h2A_le hS_pos hS_lt
    -- Deduce `25 * 2^d ≤ 54 * walsh1 A u₀`!
    have h54_bias : 25 * (2 ^ d : ℤ) ≤ 54 * walsh1 A u₀ := by
      have hS_loZ : 25 * (2 ^ d : ℤ) ≤ 52 * (S.card : ℤ) := by exact_mod_cast hS_lower
      have hdiff_pos : (0 : ℤ) < (2 ^ d : ℤ) - (S.card : ℤ) := by
        have hltZ : (S.card : ℤ) < (2 ^ d : ℤ) := by exact_mod_cast hS_lt
        omega
      have h2d_pos : (0 : ℤ) < (2 ^ d : ℤ) := by positivity
      nlinarith
    -- Define hyperplane `H = ker L_E` where `L_E x = dotProduct u₀ x`!
    let L_E : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => dotProduct u₀ x
        map_add' := fun x y => dotProduct_add u₀ x y
        map_smul' := fun c x => by simp [dotProduct_smul] }
    have hL_E_ne : L_E ≠ 0 := by
      intro h0
      apply hu₀_ne; funext i
      have hi : L_E (Pi.single i 1) = 0 := LinearMap.congr_fun h0 (Pi.single i 1)
      simpa [L_E, dotProduct, Pi.single_apply] using hi
    let H : Submodule (ZMod 2) (Fin d → ZMod 2) := LinearMap.ker L_E
    have hH_dim : finrank (ZMod 2) H + 1 = d := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L_E
      rw [Module.finrank_fin_fun] at hrn
      have hrg1 : finrank (ZMod 2) (LinearMap.range L_E) = 1 := by
        have hne_bot : LinearMap.range L_E ≠ ⊥ := fun h => hL_E_ne (LinearMap.range_eq_bot.mp h)
        have hle : finrank (ZMod 2) (LinearMap.range L_E) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range L_E)
          rwa [Module.finrank_self] at this
        have hne0 : finrank (ZMod 2) (LinearMap.range L_E) ≠ 0 := fun h =>
          hne_bot (Submodule.finrank_eq_zero.mp h)
        omega
      change finrank (ZMod 2) (LinearMap.range L_E) + finrank (ZMod 2) H = d at hrn
      omega
    have hH_card : 2 * Fintype.card H = 2 ^ d := by
      rw [card_submodule_zmod2 H]
      calc 2 * 2 ^ finrank (ZMod 2) H = 2 ^ (finrank (ZMod 2) H + 1) := by rw [pow_succ, mul_comm]
        _ = 2 ^ d := by rw [hH_dim]
    -- Bound `|S ∩ H|` from below: `649 * |H| ≤ 702 * |S ∩ H|`!
    let SH : Finset (Fin d → ZMod 2) := S.filter (fun x => x ∈ H)
    have hSH_density : 649 * Fintype.card H ≤ 702 * SH.card := by
      let A_in := A.filter (fun x => x ∈ H)
      let A_out := A.filter (fun x => x ∉ H)
      have hA_walsh : walsh1 A u₀ = (A_in.card : ℤ) - (A_out.card : ℤ) := by
        unfold walsh1
        have hpt : ∀ x : Fin d → ZMod 2,
            z2Sign (dotProduct u₀ x) = (if x ∈ H then (1 : ℤ) else 0) - (if x ∉ H then (1 : ℤ) else 0) := by
          intro x
          by_cases hx : x ∈ H
          · have h0 : dotProduct u₀ x = 0 := hx
            simp [hx, h0, z2Sign_zero]
          · have h1 : dotProduct u₀ x = 1 := by
              rcases zmod2_eq_zero_or_one (dotProduct u₀ x) with h0 | h1
              · exact absurd h0 hx
              · exact h1
            simp [hx, h1, z2Sign_one]
        calc ∑ x ∈ A, z2Sign (dotProduct u₀ x)
            = ∑ x ∈ A, ((if x ∈ H then (1 : ℤ) else 0) - (if x ∉ H then (1 : ℤ) else 0)) :=
              Finset.sum_congr rfl fun x _ => hpt x
          _ = (∑ x ∈ A, if x ∈ H then (1 : ℤ) else 0) - (∑ x ∈ A, if x ∉ H then (1 : ℤ) else 0) :=
              Finset.sum_sub_distrib _ _
          _ = (A_in.card : ℤ) - (A_out.card : ℤ) := by
              rw [Finset.sum_boole, Finset.sum_boole]
      have hA_split : A_in.card + A_out.card = A.card := Finset.card_filter_add_card_filter_not _
      have h54_out : 54 * A_out.card ≤ 2 ^ d := by
        have h2out : 2 * (A_out.card : ℤ) = (A.card : ℤ) - walsh1 A u₀ := by omega
        have h2AZ : 2 * (A.card : ℤ) ≤ (2 ^ d : ℤ) := by exact_mod_cast h2A_le
        have : 54 * (A_out.card : ℤ) ≤ (2 ^ d : ℤ) := by omega
        exact_mod_cast this
      let S_out := S.filter (fun x => x ∉ H)
      have hS_out_le : S_out.card ≤ A_out.card := by
        refine Finset.card_le_card fun x hx => ?_
        simp only [S_out, A_out, S, A, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨by omega, hx.2⟩
      have hS_split : SH.card + S_out.card = S.card := Finset.card_filter_add_card_filter_not _
      omega
    -- Show `aStar ∉ H`!
    have haStar_notH : aStar ∉ H := by
      intro haH
      let aSH : Finset (Fin d → ZMod 2) := SH.image (fun s => aStar + s)
      have haSH_card : aSH.card = SH.card := Finset.card_image_of_injective SH hshift_inj
      have hdisj : Disjoint SH aSH := by
        refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
        simp only [SH, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
        rcases Finset.mem_image.mp hx2 with ⟨s, hs, rfl⟩
        simp only [SH, S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hsh := hrk_shift s; omega
      have hsub_H : ∀ x ∈ SH ∪ aSH, x ∈ H := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact (Finset.mem_filter.mp hx1).2
        · rcases Finset.mem_image.mp hx2 with ⟨s, hs, rfl⟩
          exact H.add_mem haH (Finset.mem_filter.mp hs).2
      have hcard_le : (SH ∪ aSH).card ≤ Fintype.card H := by
        rw [Fintype.card_of_subtype (Finset.univ.filter (fun x : Fin d → ZMod 2 => x ∈ H)) (by simp)]
        exact Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub_H x hx⟩
      rw [Finset.card_union_of_disjoint hdisj, haSH_card] at hcard_le
      have hH_pos : 0 < Fintype.card H := by omega
      omega
    -- Restrict `T aStar` to `H`: `B_H : H →ₗ H →ₗ ZMod 2` has `2^16 * |ker B_H| ≤ |H|`!
    let B_H : H →ₗ[ZMod 2] H →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun h => (T aStar h.1).comp H.subtype
        map_add' := fun h₁ h₂ => by ext h₃; change T aStar (h₁.1 + h₂.1) h₃.1 = _; simp [map_add]
        map_smul' := fun c h₁ => by ext h₃; change T aStar (c • h₁.1) h₃.1 = _; simp [map_smul] }
    have hB_H_symm : ∀ h₁ h₂ : H, B_H h₁ h₂ = B_H h₂ h₁ := fun h₁ h₂ => hsymm23 aStar h₁.1 h₂.1
    have hB_H_alt : ∀ h : H, B_H h h = 0 := fun h => halt23 aStar h.1
    have hker_BH_card : 65536 * Fintype.card (LinearMap.ker B_H) ≤ Fintype.card H := by
      have hmap_le : (LinearMap.ker B_H).map H.subtype ≤ LinearMap.ker (T aStar) := by
        rintro x ⟨h, hh, rfl⟩
        change T aStar h.1 = 0
        refine LinearMap.ext fun y => ?_
        have hLa : L_E aStar = 1 := by
          rcases zmod2_eq_zero_or_one (L_E aStar) with h0 | h1
          · exact absurd h0 haStar_notH
          · exact h1
        let yH : Fin d → ZMod 2 := y + L_E y • aStar
        have hyH_mem : yH ∈ H := by
          change L_E (y + L_E y • aStar) = 0
          rw [map_add, map_smul, hLa, smul_eq_mul, mul_one, zmod2_add_self]
        have hy_eq : y = yH + L_E y • aStar := by
          dsimp only [yH]; funext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
        change T aStar h.1 y = 0
        rw [hy_eq, map_add, map_smul, smul_eq_mul]
        have h1 : T aStar h.1 yH = 0 := LinearMap.congr_fun hh ⟨yH, hyH_mem⟩
        have h2 : T aStar h.1 aStar = 0 := by rw [hsymm23, halt12]
        rw [h1, h2, mul_zero, add_zero]
      have haStar_ker : aStar ∈ LinearMap.ker (T aStar) := by
        change T aStar aStar = 0; exact LinearMap.ext fun y => halt12 aStar y
      have haStar_not_map : aStar ∉ (LinearMap.ker B_H).map H.subtype := by
        rintro ⟨h, _, heq⟩; exact haStar_notH (heq ▸ h.2)
      have hsup_le : (LinearMap.ker B_H).map H.subtype ⊔ Submodule.span (ZMod 2) {aStar} ≤
          LinearMap.ker (T aStar) :=
        sup_le hmap_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr haStar_ker))
      have hinf_bot : (LinearMap.ker B_H).map H.subtype ⊓ Submodule.span (ZMod 2) {aStar} = ⊥ := by
        rw [eq_bot_iff]; rintro x ⟨hx1, hx2⟩
        change x ∈ Submodule.span (ZMod 2) {aStar} at hx2
        rw [Submodule.mem_span_singleton] at hx2; rcases hx2 with ⟨c, rfl⟩
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp
        · simp only [one_smul] at hx1; exact absurd hx1 haStar_not_map
      have haStar_ne0 : aStar ≠ 0 := fun h0 => haStar_notH (h0 ▸ H.zero_mem)
      have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq
        ((LinearMap.ker B_H).map H.subtype) (Submodule.span (ZMod 2) {aStar})
      rw [hinf_bot, finrank_bot, add_zero, Submodule.finrank_map_subtype_eq,
        finrank_span_singleton haStar_ne0] at hdim_sup
      have hker_le_ker : finrank (ZMod 2) (LinearMap.ker B_H) + 1 ≤
          finrank (ZMod 2) (LinearMap.ker (T aStar)) := by
        have := Submodule.finrank_mono hsup_le; omega
      have hrn := LinearMap.finrank_range_add_finrank_ker (T aStar)
      rw [Module.finrank_fin_fun] at hrn
      have hdim_le : 16 + finrank (ZMod 2) (LinearMap.ker B_H) ≤ finrank (ZMod 2) H := by omega
      rw [card_submodule_zmod2 (LinearMap.ker B_H), card_submodule_zmod2 H]
      calc 65536 * 2 ^ finrank (ZMod 2) (LinearMap.ker B_H)
          = 2 ^ (16 + finrank (ZMod 2) (LinearMap.ker B_H)) := by rw [pow_add]; norm_num
        _ ≤ 2 ^ finrank (ZMod 2) H := Nat.pow_le_pow_right (by norm_num) hdim_le
    -- Apply `rank4_of_symp_pair_and_perp`!
    have hRank4 : ∀ h x y : H, h.1 ∈ S → h ∉ LinearMap.ker B_H →
        B_H h x = 0 → B_H h y = 0 → T h.1 x.1 y.1 = 0 := by
      intro h x y hhS hhNotKer hBx hBy
      by_contra hne
      have hTxy : T h.1 x.1 y.1 = 1 := by
        rcases zmod2_eq_zero_or_one (T h.1 x.1 y.1) with h0 | h1
        · exact absurd h0 hne
        · exact h1
      have hex_e1 : ∃ e₁ : H, B_H h e₁ = 1 := by
        by_contra hnone; push Not at hnone
        apply hhNotKer; exact LinearMap.ext fun e₁ => by
          rcases zmod2_eq_zero_or_one (B_H h e₁) with h0 | h1
          · exact h0
          · exact absurd h1 (hnone e₁)
      obtain ⟨e₁, he₁⟩ := hex_e1
      have hrk4 := rank4_of_symp_pair_and_perp T halt23 hsymm23 h.1 aStar e₁.1 x.1 y.1
        (by rw [hsymm12]; exact he₁) (by rw [hsymm12]; exact hBx) (by rw [hsymm12]; exact hBy) hTxy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hhS
      omega
    -- **Majority-Zero Step:** Apply `rm3_majority_kill_on_hyperplane`!
    have hKill : ∀ h x y : H, B_H h x = 0 → B_H h y = 0 → T h.1 x.1 y.1 = 0 :=
      rm3_majority_kill_on_hyperplane T aStar H S B_H (fun _ _ => rfl) hB_H_symm hSH_density hker_BH_card hRank4
    -- Apply `alternating_trilinear_eight_case_knockout` on `H`!
    let T_H : H →ₗ[ZMod 2] H →ₗ[ZMod 2] H →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun u =>
          { toFun := fun v => (T u.1 v.1).comp H.subtype
            map_add' := fun _ _ => LinearMap.ext fun _ => by change T _ (_ + _) _ = _; simp [map_add]
            map_smul' := fun _ _ => LinearMap.ext fun _ => by change T _ (_ • _) _ = _; simp [map_smul] }
        map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by
          change T (_ + _) _ _ = _; simp [map_add]
        map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by
          change T (_ • _) _ _ = _; simp [map_smul] }
    have hT_zero_H : ∀ h x y : H, T h.1 x.1 y.1 = 0 :=
      alternating_trilinear_eight_case_knockout T_H
        (fun x y => halt12 x.1 y.1) (fun x y z => hsymm12 x.1 y.1 z.1) (fun x y z => hsymm23 x.1 y.1 z.1)
        B_H hB_H_symm hB_H_alt hKill
    -- Conclude `IsDegLe 2 (fun v : H => f v.1)`!
    refine ⟨L_E, fun v x => ?_⟩
    have hcomp := f2DerivIter_comp_linear H.subtype v f x
    change f2DerivIter v (fun u : H => f (H.subtype u)) x = 0
    rw [hcomp]
    -- `f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f))` is `IsDegLe 0`, hence constant!
    have hdeg0 : IsDegLe 0 (f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f))) :=
      isDegLe_deriv (isDegLe_deriv (isDegLe_deriv hf (v 2).1) (v 1).1) (v 0).1
    have hconst : ∀ z, f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f)) z =
        f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f)) 0 := fun z => by
      have hz := hdeg0 ![z] 0
      change f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f)) (0 + z) +
          f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f)) 0 = 0 at hz
      rw [zero_add] at hz
      calc f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f)) z
          = (f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f)) z +
              f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f)) 0) +
              f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f)) 0 := by
            rw [add_assoc, zmod2_add_self, add_zero]
        _ = f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f)) 0 := by rw [hz, zero_add]
    change f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f)) x.1 = 0
    rw [hconst x.1, ← hT_val (v 0).1 (v 1).1 (v 2).1]
    exact hT_zero_H (v 0) (v 1) (v 2)

/-- Case 2a of `rm3_quarter_weight_dichotomy`: a direction `a` has nonzero affine derivative `f2Deriv a f`. -/
private lemma rm3_quarter_weight_case_nonper {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2}
    (hf : IsDegLe 3 f) (hwt : 4 * wtZ2 f ≤ 2 ^ N)
    (a : Fin N → ZMod 2) (hpf0 : ∀ x y, polarForm (f2Deriv a f) x y = 0)
    (hda_ne : f2Deriv a f ≠ 0) :
    ∃ L : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      IsDegLe 2 (fun x : LinearMap.ker L => f x.1) := by
  classical
  obtain ⟨L, c, haff⟩ := (polarForm_eq_zero_iff_affine (f2Deriv a f)).mp hpf0
  have hLa : L a = 0 := by
    have hself : f2Deriv a (f2Deriv a f) 0 = 0 := congrFun (f2Deriv_self a f) 0
    change f2Deriv a f (0 + a) + f2Deriv a f 0 = 0 at hself
    rw [zero_add, haff a, haff 0, map_zero, zero_add] at hself
    calc L a = (L a + c) + c := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = 0 := hself
  by_cases hL0 : L = 0
  · exfalso
    have hc1 : c = 1 := by
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · exfalso; apply hda_ne; funext x; rw [haff x, hL0]; simp
      · rfl
    have hflip : ∀ x, f (x + a) = f x + 1 := fun x => by
      have h := haff x
      rw [hL0, LinearMap.zero_apply, zero_add, hc1] at h
      unfold f2Deriv at h
      calc f (x + a) = (f (x + a) + f x) + f x := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = 1 + f x := by rw [h]
        _ = f x + 1 := add_comm _ _
    let S1 := Finset.univ.filter (fun x : Fin N → ZMod 2 => f x = 1)
    let S0 := Finset.univ.filter (fun x : Fin N → ZMod 2 => f x ≠ 1)
    have hcard_eq : S1.card = S0.card := by
      refine Finset.card_bij (fun x _ => x + a) ?_ ?_ ?_
      · intro x hx
        simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [hflip x, hx, zmod2_add_self]; decide
      · intro x₁ _ x₂ _ h; exact add_right_cancel h
      · intro y hy
        refine ⟨y + a, ?_, by funext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]⟩
        simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rcases zmod2_eq_zero_or_one (f y) with h0 | h1
        · rw [hflip y, h0, zero_add]
        · exact absurd h1 hy
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun x : Fin N → ZMod 2 => f x = 1)
    rw [Finset.card_univ, card_fin_fun_zmod2] at htot
    change S1.card + S0.card = 2 ^ N at htot
    have h2N_pos : 0 < 2 ^ N := by positivity
    change 4 * S1.card ≤ 2 ^ N at hwt
    omega
  · have hex_v : ∃ v : Fin N → ZMod 2, L v = 1 := by
      by_contra hnone; push Not at hnone
      apply hL0; exact LinearMap.ext fun x => by
        rcases zmod2_eq_zero_or_one (L x) with h0 | h1
        · exact h0
        · exact absurd h1 (hnone x)
    obtain ⟨v, hv⟩ := hex_v
    let C1 := Finset.univ.filter (fun x : Fin N → ZMod 2 => L x + c = 1)
    let C0 := Finset.univ.filter (fun x : Fin N → ZMod 2 => L x + c ≠ 1)
    have hC_eq : C1.card = C0.card := by
      refine Finset.card_bij (fun x _ => x + v) ?_ ?_ ?_
      · intro x hx
        simp only [C1, C0, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [map_add, hv, add_right_comm, hx, zmod2_add_self]; decide
      · intro x₁ _ x₂ _ h; exact add_right_cancel h
      · intro y hy
        refine ⟨y + v, ?_, by funext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]⟩
        simp only [C1, C0, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rcases zmod2_eq_zero_or_one (L y + c) with h0 | h1
        · rw [map_add, hv, add_right_comm, h0, zero_add]
        · exact absurd h1 hy
    have hC_tot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun x : Fin N → ZMod 2 => L x + c = 1)
    rw [Finset.card_univ, card_fin_fun_zmod2] at hC_tot
    change C1.card + C0.card = 2 ^ N at hC_tot
    let C1_1 := C1.filter (fun x => f x = 1)
    let C1_0 := C1.filter (fun x => f x ≠ 1)
    have hC1_eq : C1_1.card = C1_0.card := by
      refine Finset.card_bij (fun x _ => x + a) ?_ ?_ ?_
      · intro x hx
        simp only [C1_1, C1_0, C1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have hLx : L (x + a) + c = 1 := by rw [map_add, hLa, add_zero]; exact hx.1
        have hfx : f (x + a) = 0 := by
          have hd := haff x; rw [hx.1] at hd; unfold f2Deriv at hd
          rw [hx.2] at hd
          rcases zmod2_eq_zero_or_one (f (x + a)) with h0 | h1
          · exact h0
          · rw [h1, zmod2_add_self] at hd; exact absurd hd (by decide)
        exact ⟨hLx, by rw [hfx]; decide⟩
      · intro x₁ _ x₂ _ h; exact add_right_cancel h
      · intro y hy
        refine ⟨y + a, ?_, by funext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]⟩
        simp only [C1_1, C1_0, C1, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have hLy : L (y + a) + c = 1 := by rw [map_add, hLa, add_zero]; exact hy.1
        have hfy0 : f y = 0 := by
          rcases zmod2_eq_zero_or_one (f y) with h0 | h1
          · exact h0
          · exact absurd h1 hy.2
        have hfya : f (y + a) = 1 := by
          have hd := haff y; rw [hy.1] at hd; unfold f2Deriv at hd
          rw [hfy0, add_zero] at hd; exact hd
        exact ⟨hLy, hfya⟩
    have hC1_tot := Finset.card_filter_add_card_filter_not (s := C1) (p := fun x => f x = 1)
    change C1_1.card + C1_0.card = C1.card at hC1_tot
    let C0_1 := C0.filter (fun x => f x = 1)
    have hwt_split : C1_1.card + C0_1.card = wtZ2 f := by
      have hdisj : Disjoint C1_1 C0_1 := Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [C1_1, C0_1, C1, C0, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h2.1 h1.1
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext x
      simp only [Finset.mem_union, C1_1, C0_1, C1, C0, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hC0_empty : C0_1.card = 0 := by omega
    have hf_zero_C0 : ∀ x, L x + c = 0 → f x = 0 := by
      intro x hx
      by_contra hne
      have hfx1 : f x = 1 := by
        rcases zmod2_eq_zero_or_one (f x) with h0 | h1
        · exact absurd h0 hne
        · exact h1
      have hmem : x ∈ C0_1 := by
        simp only [C0_1, C0, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [hx]; decide, hfx1⟩
      have hpos : 0 < C0_1.card := Finset.card_pos.mpr ⟨x, hmem⟩
      omega
    refine ⟨L, ?_⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · have hf0 : (fun x : LinearMap.ker L => f x.1) = fun _ => 0 := by
        funext x; exact hf_zero_C0 x.1 (by rw [x.2, add_zero])
      rw [hf0]; exact isDegLe_const 2 0
    · have hf_eq : (fun x : LinearMap.ker L => f x.1) = fun x => f2Deriv v f x.1 := by
        funext x
        have hxv : f (x.1 + v) = 0 := hf_zero_C0 (x.1 + v) (by
          rw [map_add, x.2, hv, zero_add, zmod2_add_self])
        unfold f2Deriv; rw [hxv, zero_add]
      rw [hf_eq]
      exact isDegLe_comp_linear (LinearMap.ker L).subtype (isDegLe_deriv hf v)

/-- Case 2b of `rm3_quarter_weight_dichotomy`: `f` is periodic on `ker T`, factoring through a complement `E`. -/
private lemma rm3_quarter_weight_case_per {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2}
    (hf : IsDegLe 3 f) (hwt : 4 * wtZ2 f ≤ 2 ^ N)
    (T : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hT_val : ∀ x y z, T x y z = f2Deriv x (f2Deriv y (f2Deriv z f)) 0)
    (hper : ∀ a ∈ LinearMap.ker T, ∀ x, f (x + a) = f x) :
    (∃ L : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      IsDegLe 2 (fun x : LinearMap.ker L => f x.1)) ∨
    (∃ (G H : Fin 3150 → (Fin N → ZMod 2) → ZMod 2),
      ∀ x y : Fin N → ZMod 2, polarForm f x y = ∑ k : Fin 3150, G k x * H k y) := by
  classical
  let K₀ : Submodule (ZMod 2) (Fin N → ZMod 2) := LinearMap.ker T
  obtain ⟨E, hKE⟩ := Submodule.exists_isCompl K₀
  have hEK : IsCompl E K₀ := hKE.symm
  set d := finrank (ZMod 2) E
  let bE : Module.Basis (Fin d) (ZMod 2) E := Module.finBasis (ZMod 2) E
  let eE : E ≃ₗ[ZMod 2] (Fin d → ZMod 2) := bE.equivFun
  let π₀ : (Fin N → ZMod 2) →ₗ[ZMod 2] E := E.projectionOnto K₀ hEK
  let π : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) := eE.toLinearMap.comp π₀
  let ι : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) := E.subtype.comp eE.symm.toLinearMap
  have hπ_ι : ∀ z, π (ι z) = z := fun z => by
    change eE (π₀ (eE.symm z).1) = z
    rw [Submodule.projectionOnto_apply_left hEK (eE.symm z)]
    exact eE.apply_symm_apply z
  have hker_diff : ∀ x, x + (π₀ x).1 ∈ K₀ := fun x => by
    have hsup : x ∈ E ⊔ K₀ := by rw [hEK.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hsup with ⟨e, he, k, hk, rfl⟩
    have hproj : π₀ (e + k) = ⟨e, he⟩ := by
      rw [map_add, Submodule.projectionOnto_apply_left hEK ⟨e, he⟩,
        Submodule.projectionOnto_apply_right hEK ⟨k, hk⟩, add_zero]
    rw [hproj]
    have heq : (e + k) + e = k := by
      funext i; simp only [Pi.add_apply]; rw [add_comm (e i), add_assoc, zmod2_add_self, add_zero]
    rw [heq]; exact hk
  let fE : (Fin d → ZMod 2) → ZMod 2 := fun z => f (ι z)
  have hf_factor : ∀ x, f x = fE (π x) := fun x => by
    have hk := hker_diff x
    have hx : x = (π₀ x).1 + (x + (π₀ x).1) := by
      funext i; simp only [Pi.add_apply]; rw [add_left_comm, zmod2_add_self, add_zero]
    conv_lhs => rw [hx]
    rw [hper (x + (π₀ x).1) hk (π₀ x).1]
    change f (π₀ x).1 = f (eE.symm (eE (π₀ x))).1
    rw [eE.symm_apply_apply]
  have hfE_deg : IsDegLe 3 fE := isDegLe_comp_linear ι hf
  have hfE_wt : 4 * wtZ2 fE ≤ 2 ^ d := by
    let φ : (Fin N → ZMod 2) ≃ (Fin d → ZMod 2) × K₀ :=
      { toFun := fun x => (π x, ⟨x + (π₀ x).1, hker_diff x⟩)
        invFun := fun p => ι p.1 + p.2.1
        left_inv := fun x => by
          change (eE.symm (eE (π₀ x))).1 + (x + (π₀ x).1) = x
          rw [eE.symm_apply_apply]
          funext i; simp only [Pi.add_apply]; rw [add_left_comm, zmod2_add_self, add_zero]
        right_inv := fun p => by
          apply Prod.ext
          · change π (ι p.1 + p.2.1) = p.1
            rw [map_add, hπ_ι]
            have h0 : π p.2.1 = 0 := by
              change eE (π₀ p.2.1) = 0
              rw [Submodule.projectionOnto_apply_right hEK p.2, map_zero]
            rw [h0, add_zero]
          · apply Subtype.ext
            change (ι p.1 + p.2.1) + (π₀ (ι p.1 + p.2.1)).1 = p.2.1
            have hproj : π₀ (ι p.1 + p.2.1) = eE.symm p.1 := by
              rw [map_add]
              change E.projectionOnto K₀ hEK (eE.symm p.1).1 + E.projectionOnto K₀ hEK p.2.1 = eE.symm p.1
              rw [Submodule.projectionOnto_apply_left hEK (eE.symm p.1),
                Submodule.projectionOnto_apply_right hEK p.2, add_zero]
            rw [hproj]
            funext i; simp only [Pi.add_apply]
            change (eE.symm p.1).1 i + p.2.1 i + (eE.symm p.1).1 i = p.2.1 i
            rw [add_right_comm, zmod2_add_self, zero_add] }
    have hcard_prod : 2 ^ N = 2 ^ d * Fintype.card K₀ := by
      rw [← card_fin_fun_zmod2 N, Fintype.card_congr φ, Fintype.card_prod, card_fin_fun_zmod2 d]
    have hwt_prod : wtZ2 f = wtZ2 fE * Fintype.card K₀ := by
      unfold wtZ2
      rw [← Finset.card_univ (α := K₀), ← Finset.card_product]
      refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change fE (π x) = 1; rwa [← hf_factor x]
      · intro x₁ _ x₂ _ h; exact φ.injective h
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1
        refine ⟨φ.symm p, ?_, φ.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hf_factor (φ.symm p)]
        have hπp : π (φ.symm p) = p.1 := congrArg Prod.fst (φ.apply_symm_apply p)
        rwa [hπp]
    have hK_pos : 0 < Fintype.card K₀ := Fintype.card_pos_iff.mpr ⟨0⟩
    rw [hwt_prod, hcard_prod] at hwt
    exact Nat.le_of_mul_le_mul_right (by linarith) hK_pos
  obtain ⟨T_E, hTE_val, hTE_pf, hTE_alt12, hTE_alt23, hTE_symm12, hTE_symm23⟩ :=
    deg3_trilinear_form hfE_deg
  have hTE_ker_bot : LinearMap.ker T_E = ⊥ := by
    rw [eq_bot_iff]; intro z hz
    have hT_ιz : T (ι z) = 0 := LinearMap.ext fun x => LinearMap.ext fun y => by
      change T (ι z) x y = 0
      rw [hT_val (ι z) x y]
      have hfac : ∀ a b c : Fin N → ZMod 2,
          f2Deriv a (f2Deriv b (f2Deriv c f)) 0 =
            f2Deriv (π a) (f2Deriv (π b) (f2Deriv (π c) fE)) 0 := fun a b c => by
        simp only [f2Deriv, hf_factor, map_add, map_zero]
      rw [hfac (ι z) x y, hπ_ι z, ← hTE_val z (π x) (π y)]
      exact LinearMap.congr_fun (LinearMap.congr_fun hz (π x)) (π y)
    have hmemK : ι z ∈ K₀ := hT_ιz
    have hmemE : ι z ∈ E := (eE.symm z).2
    have hbot : ι z ∈ E ⊓ K₀ := ⟨hmemE, hmemK⟩
    rw [hEK.inf_eq_bot, Submodule.mem_bot] at hbot
    have h0 : eE.symm z = 0 := Subtype.ext hbot
    have hz0 : z = 0 := by
      calc z = eE (eE.symm z) := (eE.apply_symm_apply z).symm
        _ = 0 := by rw [h0, map_zero]
    rw [hz0]; exact Submodule.zero_mem ⊥
  rcases rm3_quarter_weight_dichotomy_ker_bot hfE_deg hfE_wt T_E hTE_val hTE_pf
      hTE_alt12 hTE_alt23 hTE_symm12 hTE_symm23 hTE_ker_bot with
    ⟨L_E, hL_E⟩ | ⟨G_E, H_E, hGH_E⟩
  · left
    exact ⟨L_E.comp π, isDegLe_pullback_ker π f fE hf_factor L_E hL_E⟩
  · right
    refine ⟨fun k x => G_E k (π x), fun k y => H_E k (π y), fun x y => ?_⟩
    have hpf_eq : polarForm f x y = polarForm fE (π x) (π y) := by
      simp only [polarForm, hf_factor, map_add, map_zero]
    rw [hpf_eq, hGH_E (π x) (π y)]

/-- **`[MAIN STRUCTURE THEOREM — RM(3, N) QUARTER-WEIGHT DICHOTOMY]`:**
For EVERY `N : ℕ` and EVERY cubic Boolean function `f : (Fin N → ZMod 2) → ZMod 2` (`IsDegLe 3 f`)
of weight at most a quarter (`4 * wtZ2 f ≤ 2 ^ N`):
- **Either** `f` drops to `IsDegLe 2` on a single linear hyperplane `LinearMap.ker L` (`1`-cut),
- **Or** the two-argument `polarForm f` admits a separable decomposition of universal constant rank `≤ 3150`.

This is the exact non-erasure engine that breaks Track 12 + Track 19's `liminf t / n² = 1/2` barrier! -/
theorem rm3_quarter_weight_dichotomy {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2}
    (hf : IsDegLe 3 f) (hwt : 4 * wtZ2 f ≤ 2 ^ N) :
    (∃ L : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      IsDegLe 2 (fun x : LinearMap.ker L => f x.1)) ∨
    (∃ (G H : Fin 3150 → (Fin N → ZMod 2) → ZMod 2),
      ∀ x y : Fin N → ZMod 2, polarForm f x y = ∑ k : Fin 3150, G k x * H k y) := by
  classical
  obtain ⟨T, hT_val, hT_pf, _, _, _, _⟩ := deg3_trilinear_form hf
  by_cases hnonper : ∃ a ∈ LinearMap.ker T, f2Deriv a f ≠ 0
  · obtain ⟨a, haK, hda_ne⟩ := hnonper
    have hpf0 : ∀ x y, polarForm (f2Deriv a f) x y = 0 := fun x y => by
      rw [← hT_pf a x y]; exact LinearMap.congr_fun (LinearMap.congr_fun haK x) y
    exact Or.inl (rm3_quarter_weight_case_nonper hf hwt a hpf0 hda_ne)
  · push Not at hnonper
    have hper : ∀ a ∈ LinearMap.ker T, ∀ x, f (x + a) = f x := fun a ha x => by
      have h0 : f (x + a) + f x = 0 := congrFun (hnonper a ha) x
      calc f (x + a) = (f (x + a) + f x) + f x := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = f x := by rw [h0, zero_add]
    exact rm3_quarter_weight_case_per hf hwt T hT_val hper

end RM3QuarterWeightDichotomy

/-!
## Section 6: Non-Erasure 1-Cut Peeling & Shattering the Degree-3 `liminf t / n² = 1/2` Barrier

Combining Section 5 (`rm3_quarter_weight_dichotomy` and `light_deg2_polarForm_rank_le_two`) with
Section 2 (`separable_polarForm_span_tensor_rank_le`), we prove:
1. `deg3_non_erasure_one_cut_peeling`: on any subspace `V` where all wires of an `MCProgram` have
   `IsDegLe 3`, we find `W ≤ V` with `codim_V(W) ≤ degQuotDimOn P 2 V` such that every wire's
   `polarForm` on `W` lies in the span of `3150 * m` separable products `G r x * H r y`.
2. `track23_deg3_mc_f2mm_beyond_half`: for EVERY arbitrary-depth degree-3 `MCCircuit C` computing
   `f2MM n`, **`f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize`**!
3. `track23_deg3_mc_f2mm_linear_scale`: for ANY rational ratio `num / den < 1` (arbitrarily close
   to `1`, shattering Track 19's `1/2` barrier), `den * cubicSpanDim C.program ≤ num * n²` forces a
   linear-scale matrix-multiplication tensor-rank lower bound `c ≥ ((den - num) * n) / (2 * den)`.
-/

section Degree3BeyondHalf

open Module

/-- **Four-Fiber Pigeonhole:** For any two Boolean functions `u, v : (Fin d → ZMod 2) → ZMod 2`,
at least one of the 4 shifted products `(u + a) * (v + b)` has Hamming weight at most `2^d / 4`. -/
lemma exists_quarter_weight_fiber {d : ℕ} (u v : (Fin d → ZMod 2) → ZMod 2) :
    ∃ a b : ZMod 2, 4 * wtZ2 (fun x => (u x + a) * (v x + b)) ≤ 2 ^ d := by
  let F : ZMod 2 → ZMod 2 → Finset (Fin d → ZMod 2) := fun a b =>
    Finset.univ.filter (fun x => (u x + a) * (v x + b) = 1)
  have hmem : ∀ a b x, x ∈ F a b ↔ u x = a + 1 ∧ v x = b + 1 := fun a b x => by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (u x) with hu | hu <;>
      rcases zmod2_eq_zero_or_one (v x) with hv | hv <;>
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      simp [hu, hv, zmod2_add_self]
  have hdisj : ∀ a₁ b₁ a₂ b₂ : ZMod 2, (a₁, b₁) ≠ (a₂, b₂) → Disjoint (F a₁ b₁) (F a₂ b₂) := by
    intro a₁ b₁ a₂ b₂ hne
    refine Finset.disjoint_left.mpr fun x h1 h2 => hne ?_
    rw [hmem] at h1 h2
    have ha : a₁ = a₂ := by
      have h : a₁ + 1 = a₂ + 1 := h1.1.symm.trans h2.1
      calc a₁ = (a₁ + 1) + 1 := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = (a₂ + 1) + 1 := by rw [h]
        _ = a₂ := by rw [add_assoc, zmod2_add_self, add_zero]
    have hb : b₁ = b₂ := by
      have h : b₁ + 1 = b₂ + 1 := h1.2.symm.trans h2.2
      calc b₁ = (b₁ + 1) + 1 := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = (b₂ + 1) + 1 := by rw [h]
        _ = b₂ := by rw [add_assoc, zmod2_add_self, add_zero]
    exact Prod.ext ha hb
  have hsum_le : (F 0 0).card + (F 0 1).card + (F 1 0).card + (F 1 1).card ≤ 2 ^ d := by
    have hd1 : Disjoint (F 0 0) (F 0 1) := hdisj 0 0 0 1 (by decide)
    have hd2 : Disjoint (F 0 0 ∪ F 0 1) (F 1 0) :=
      Finset.disjoint_union_left.mpr ⟨hdisj 0 0 1 0 (by decide), hdisj 0 1 1 0 (by decide)⟩
    have hd3 : Disjoint ((F 0 0 ∪ F 0 1) ∪ F 1 0) (F 1 1) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hdisj 0 0 1 1 (by decide), hdisj 0 1 1 1 (by decide)⟩,
          hdisj 1 0 1 1 (by decide)⟩
    have hcard := Finset.card_le_univ (((F 0 0 ∪ F 0 1) ∪ F 1 0) ∪ F 1 1)
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, card_fin_fun_zmod2] at hcard
    exact hcard
  by_contra hall
  push Not at hall
  have h00 : 2 ^ d < 4 * (F 0 0).card := hall 0 0
  have h01 : 2 ^ d < 4 * (F 0 1).card := hall 0 1
  have h10 : 2 ^ d < 4 * (F 1 0).card := hall 1 0
  have h11 : 2 ^ d < 4 * (F 1 1).card := hall 1 1
  omega

/-- Helper: any affine combination of wires of `P` restricted to `V` lies in the span of wire
classes modulo `degLeSubmodule V d`. -/
lemma affine_wire_comb_mem_degQuot_span {N m d : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2))
    (c : ZMod 2) (coeff : Fin (N + m) → ZMod 2) :
    Submodule.Quotient.mk (p := degLeSubmodule V d)
        (fun x : V => c + ∑ j : Fin (N + m), coeff j * P.wireZ2 j x.1) ∈
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin (N + m) =>
          Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1)) := by
  have hsplit : (fun x : V => c + ∑ j : Fin (N + m), coeff j * P.wireZ2 j x.1) =
      (fun _ : V => c) + ∑ j : Fin (N + m), coeff j • (fun x : V => P.wireZ2 j x.1) := by
    funext x; simp [Finset.sum_apply, smul_eq_mul]
  rw [hsplit, Submodule.Quotient.mk_add]
  have hc0 : Submodule.Quotient.mk (p := degLeSubmodule V d) (fun _ : V => c) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (isDegLe_const d c)
  rw [hc0, zero_add]
  change (degLeSubmodule V d).mkQ (∑ j : Fin (N + m), coeff j • (fun x : V => P.wireZ2 j x.1)) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Pointwise-lambda form of `isDegLe_add` (syntactically matches `fun x => f x + g x` with zero unfolding). -/
lemma isDegLe_add_fun {E : Type*} [AddCommGroup E] {d : ℕ} {f g : E → ZMod 2}
    (hf : IsDegLe d f) (hg : IsDegLe d g) : IsDegLe d (fun x => f x + g x) :=
  fun dirs x => by
    have h := congrFun (f2DerivIter_add dirs f g) x
    change f2DerivIter dirs (fun z => f z + g z) x = f2DerivIter dirs f x + f2DerivIter dirs g x at h
    rw [h, hf dirs x, hg dirs x, add_zero]

/-- General affine combination of `IsDegLe d` functions on any `AddCommGroup E`. -/
lemma isDegLe_affine_comb {E : Type*} [AddCommGroup E] {d k : ℕ}
    (c : ZMod 2) (mask : Fin k → ZMod 2) (F : Fin k → E → ZMod 2)
    (hdeg : ∀ j : Fin k, IsDegLe d (F j)) :
    IsDegLe d (fun x : E => c + ∑ j : Fin k, mask j * F j x) :=
  isDegLe_add_fun (isDegLe_const d c)
    (isDegLe_sum Finset.univ (fun j x => mask j * F j x)
      fun j _ => isDegLe_smul (mask j) (hdeg j))

/-- Helper: any affine combination of wires of `P` restricted to `V` is `IsDegLe d` if all
participating wires are `IsDegLe d` on `V`. -/
lemma isDegLe_affine_wire_comb {N m d : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2))
    (c : ZMod 2) (k : ℕ) (hk : k ≤ N + m) (mask : Fin k → ZMod 2)
    (hdeg : ∀ j : Fin k, IsDegLe d (fun x : V => P.wireZ2 ⟨j.1, by omega⟩ x.1)) :
    IsDegLe d (fun x : V => c + ∑ j : Fin k, mask j * P.wireZ2 ⟨j.1, by omega⟩ x.1) :=
  isDegLe_affine_comb (E := V) c mask (fun j x => P.wireZ2 ⟨j.1, by omega⟩ x.1) hdeg

/-- Fast restriction of `IsDegLe d` to a smaller submodule `V₁ ≤ V` without higher-order unification. -/
private lemma isDegLe_restrict_le {N d : ℕ} {V₁ V : Submodule (ZMod 2) (Fin N → ZMod 2)} (hle : V₁ ≤ V)
    (g : (Fin N → ZMod 2) → ZMod 2) (hg : IsDegLe d (fun x : V => g x.1)) :
    IsDegLe d (fun x : V₁ => g x.1) := fun dirs x => by
  have h := f2DerivIter_comp_linear (Submodule.inclusion hle) dirs (fun y : V => g y.1) x
  change f2DerivIter dirs (fun z : V₁ => g (Submodule.inclusion hle z).1) x = 0
  rw [h]; exact hg _ _

/-- **Single-Gate Non-Erasure Dichotomy on a Subspace `V`:**
Given `P : MCProgram N m` whose wires are all `IsDegLe 3` on `V`, and any gate `g : Fin m` with
operands `u, v` (`wireZ2 (N + g) = u * v`):
- **Either** there exists a single-cut subspace `V₁ ≤ V` (`finrank V - finrank V₁ ≤ 1`) strictly
  dropping `degQuotDimOn P 2` (`degQuotDimOn P 2 V₁ + 1 ≤ degQuotDimOn P 2 V`),
- **Or** some fiber `(u + a) * (v + b)` has `polarForm` separable rank `≤ 3150` on `V`. -/
private lemma gate_fiber_dichotomy_on_subspace {N m : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hdeg3 : ∀ i : Fin (N + m), IsDegLe 3 (fun x : V => P.wireZ2 i x.1))
    (g : Fin m) (L₁ L₂ : MCAffine (N + g.1))
    (hgate : ∀ x : Fin N → ZMod 2,
      P.wireZ2 ⟨N + g.1, by omega⟩ x =
        (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) :
    (∃ V₁ : Submodule (ZMod 2) (Fin N → ZMod 2), V₁ ≤ V ∧
      finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 ∧
      degQuotDimOn P 2 V₁ + 1 ≤ degQuotDimOn P 2 V) ∨
    (∃ (a b : ZMod 2) (G H : Fin 3150 → V → ZMod 2),
      ∀ x y : V,
        polarForm (fun z : V =>
          ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
          ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b)) x y =
        ∑ r : Fin 3150, G r x * H r y) := by
  classical
  let u : V → ZMod 2 := fun z =>
    boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
  let v : V → ZMod 2 := fun z =>
    boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
  set d := finrank (ZMod 2) V
  let eV : V ≃ₗ[ZMod 2] (Fin d → ZMod 2) := (Module.finBasis (ZMod 2) V).equivFun
  let u' : (Fin d → ZMod 2) → ZMod 2 := fun t => u (eV.symm t)
  let v' : (Fin d → ZMod 2) → ZMod 2 := fun t => v (eV.symm t)
  obtain ⟨a, b, hwt⟩ := exists_quarter_weight_fiber u' v'
  let f : V → ZMod 2 := fun z => (u z + a) * (v z + b)
  let f' : (Fin d → ZMod 2) → ZMod 2 := fun t => (u' t + a) * (v' t + b)
  have hf_eq_f' : ∀ z : V, f z = f' (eV z) := fun z => by
    change (u z + a) * (v z + b) = (u (eV.symm (eV z)) + a) * (v (eV.symm (eV z)) + b)
    rw [eV.symm_apply_apply]
  have hf_expand : ∀ z : V, f z = P.wireZ2 ⟨N + g.1, by omega⟩ z.1 + b * u z + a * v z + a * b := fun z => by
    change (u z + a) * (v z + b) = _
    rw [hgate z.1]; change (u z + a) * (v z + b) = u z * v z + b * u z + a * v z + a * b; ring
  have hu_deg3 : IsDegLe 3 u :=
    isDegLe_affine_wire_comb P V (boolToZ2 L₁.const) (N + g.1) (by omega)
      (fun j => boolToZ2 (L₁.mask j)) (fun j => hdeg3 ⟨j.1, by omega⟩)
  have hv_deg3 : IsDegLe 3 v :=
    isDegLe_affine_wire_comb P V (boolToZ2 L₂.const) (N + g.1) (by omega)
      (fun j => boolToZ2 (L₂.mask j)) (fun j => hdeg3 ⟨j.1, by omega⟩)
  have hf_deg3 : IsDegLe 3 f := by
    have hfn : f = fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1 + b * u z + a * v z + a * b :=
      funext hf_expand
    rw [hfn]
    exact isDegLe_add_fun (isDegLe_add_fun (isDegLe_add_fun (hdeg3 ⟨N + g.1, by omega⟩)
      (isDegLe_smul b hu_deg3)) (isDegLe_smul a hv_deg3)) (isDegLe_const 3 (a * b))
  have hf'_deg3 : IsDegLe 3 f' := fun dirs x => by
    have h := f2DerivIter_comp_linear eV.symm.toLinearMap dirs f x
    change f2DerivIter dirs f' x = f2DerivIter (fun i => eV.symm (dirs i)) f (eV.symm x) at h
    rw [h]; exact hf_deg3 _ _
  -- First check if `f'` is ALREADY `IsDegLe 2`: if so, `light_deg2_polarForm_rank_le_two` gives rank ≤ 2 ≤ 3150!
  by_cases hf2 : IsDegLe 2 f'
  · right
    obtain ⟨G2, H2, hGH2⟩ := light_deg2_polarForm_rank_le_two hf2 hwt
    let G : Fin 3150 → V → ZMod 2 := fun r z => if h : r.1 < 2 then G2 ⟨r.1, h⟩ (eV z) else 0
    let H : Fin 3150 → V → ZMod 2 := fun r z => if h : r.1 < 2 then H2 ⟨r.1, h⟩ (eV z) else 0
    refine ⟨a, b, G, H, fun x y => ?_⟩
    have hpf : polarForm f x y = polarForm f' (eV x) (eV y) := by
      simp only [polarForm, hf_eq_f', map_add, map_zero]
    change polarForm f x y = _
    rw [hpf, hGH2 (eV x) (eV y)]
    symm
    calc ∑ r : Fin 3150, G r x * H r y
        = ∑ r ∈ Finset.univ.filter (fun r : Fin 3150 => r.1 < 2), G r x * H r y := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          dsimp only [G, H]; simp only [hr, ↓reduceDIte, zero_mul]
      _ = ∑ j : Fin 2, G2 j (eV x) * H2 j (eV y) := by
          refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro r₁ _ r₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
          · intro r hr; have hlt : r.1 < 2 := (Finset.mem_filter.mp hr).2; dsimp only [G, H]; simp only [hlt, ↓reduceDIte]
  · -- `¬ IsDegLe 2 f'`: invoke `rm3_quarter_weight_dichotomy`!
    rcases rm3_quarter_weight_dichotomy hf'_deg3 hwt with ⟨L', hL'⟩ | ⟨G', H', hGH'⟩
    · left
      let L_V : V →ₗ[ZMod 2] ZMod 2 := L'.comp eV.toLinearMap
      let V₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := (LinearMap.ker L_V).map V.subtype
      have hle : V₁ ≤ V := by rintro _ ⟨z, _, rfl⟩; exact z.2
      have hcodim1 : finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 := by
        have hdim_eq : finrank (ZMod 2) V₁ = finrank (ZMod 2) (LinearMap.ker L_V) :=
          Submodule.finrank_map_subtype_eq V (LinearMap.ker L_V)
        have hrn := LinearMap.finrank_range_add_finrank_ker L_V
        have hrg_le : finrank (ZMod 2) (LinearMap.range L_V) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range L_V)
          rwa [Module.finrank_self] at this
        omega
      have hf_not2 : ¬ IsDegLe 2 f := fun h2 => hf2 fun dirs x => by
        have h := f2DerivIter_comp_linear eV.symm.toLinearMap dirs f x
        change f2DerivIter dirs f' x = f2DerivIter (fun i => eV.symm (dirs i)) f (eV.symm x) at h
        rw [h]; exact h2 _ _
      have hf_on_V1 : IsDegLe 2 (fun x : V₁ => f (Submodule.inclusion hle x)) := by
        let φ : V₁ →ₗ[ZMod 2] LinearMap.ker L' :=
          { toFun := fun x => ⟨eV (Submodule.inclusion hle x), by
              rcases x.2 with ⟨z, hz, hzx⟩
              have hzeq : Submodule.inclusion hle x = z := Subtype.ext hzx.symm
              rw [hzeq]; exact hz⟩
            map_add' := fun _ _ => Subtype.ext (by simp [map_add])
            map_smul' := fun _ _ => Subtype.ext (by simp [map_smul]) }
        intro dirs x
        have hfun : (fun z : V₁ => f (Submodule.inclusion hle z)) =
            fun z => (fun y : LinearMap.ker L' => f' y.1) (φ z) := by
          funext z; exact hf_eq_f' (Submodule.inclusion hle z)
        rw [hfun, f2DerivIter_comp_linear φ dirs (fun y : LinearMap.ker L' => f' y.1) x]
        exact hL' _ _
      -- Show `f` is an affine combination of wires of `P`, hence in `span{wireZ2 i|_V}` mod `degLeSubmodule V 2`!
      have hf_mem : Submodule.Quotient.mk (p := degLeSubmodule V 2) f ∈
          Submodule.span (ZMod 2)
            (Set.range fun i : Fin (N + m) =>
              Submodule.Quotient.mk (p := degLeSubmodule V 2) (fun x : V => P.wireZ2 i x.1)) := by
        let c0 : ZMod 2 := b * boolToZ2 L₁.const + a * boolToZ2 L₂.const + a * b
        let coeff : Fin (N + m) → ZMod 2 := fun i =>
          (if i.1 = N + g.1 then (1 : ZMod 2) else 0) +
          (if h : i.1 < N + g.1 then b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0)
        have hcomb : f = fun z : V => c0 + ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 := by
          funext z
          rw [hf_expand z]
          have hsum_split : ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 =
              P.wireZ2 ⟨N + g.1, by omega⟩ z.1 +
              (b * ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 +
               a * ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := by
            have h1 : ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 =
                (∑ i : Fin (N + m), (if i.1 = N + g.1 then (1 : ZMod 2) else 0) * P.wireZ2 i z.1) +
                (∑ i : Fin (N + m), (if h : i.1 < N + g.1 then
                  b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by simp only [coeff]; ring
            rw [h1]
            have hleft : ∑ i : Fin (N + m), (if i.1 = N + g.1 then (1 : ZMod 2) else 0) * P.wireZ2 i z.1 =
                P.wireZ2 ⟨N + g.1, by omega⟩ z.1 := by
              have heq : ∀ i : Fin (N + m), (if i.1 = N + g.1 then (1 : ZMod 2) else 0) * P.wireZ2 i z.1 =
                  if i = ⟨N + g.1, by omega⟩ then P.wireZ2 i z.1 else 0 := fun i => by
                by_cases hi : i = ⟨N + g.1, by omega⟩
                · subst hi; simp
                · have hne : i.1 ≠ N + g.1 := fun h => hi (Fin.ext h)
                  simp [hi, hne]
              simp_rw [heq]; simp
            have hright : ∑ i : Fin (N + m), (if h : i.1 < N + g.1 then
                  b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1 =
                b * ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 +
                a * ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
              calc ∑ i : Fin (N + m), (if h : i.1 < N + g.1 then
                      b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1
                  = ∑ i ∈ Finset.univ.filter (fun i : Fin (N + m) => i.1 < N + g.1),
                      (if h : i.1 < N + g.1 then
                        b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1 := by
                    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                    simp [hi]
                _ = ∑ j : Fin (N + g.1),
                      (b * boolToZ2 (L₁.mask j) + a * boolToZ2 (L₂.mask j)) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
                    refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
                    · intro _ _; exact Finset.mem_univ _
                    · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                    · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
                    · intro i hi; have hlt : i.1 < N + g.1 := (Finset.mem_filter.mp hi).2; simp [hlt]
                _ = b * ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 +
                    a * ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
                    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun j _ => by ring
            rw [hleft, hright]
          rw [hsum_split]
          dsimp only [c0, u, v]; ring
        rw [hcomb]
        exact affine_wire_comb_mem_degQuot_span P V c0 coeff
      have hdrop := degQuotDimOn_strict_drop_span P 2 hle f hf_mem hf_not2 hf_on_V1
      exact ⟨V₁, hle, hcodim1, hdrop⟩
    · right
      refine ⟨a, b, fun r z => G' r (eV z), fun r z => H' r (eV z), fun x y => ?_⟩
      have hpf : polarForm f x y = polarForm f' (eV x) (eV y) := by
        simp only [polarForm, hf_eq_f', map_add, map_zero]
      change polarForm f x y = _
      rw [hpf, hGH' (eV x) (eV y)]

/-- **`[KEY PEELING THEOREM — NON-ERASURE 1-CUT PEELING FOR DEGREE-3 CIRCUITS]`:**
On ANY subspace `V ≤ 𝔽₂^N` where every wire of `P : MCProgram N m` has `IsDegLe 3`, there exist
a subspace `W ≤ V` with `finrank V - finrank W ≤ degQuotDimOn P 2 V` (at most **1 cut per cubic
quotient dimension**, beating the sharp `2`-cut erasure wall!) and `3150 * m` separable factors
`G, H : Fin (3150 * m) → W → ZMod 2` spanning the `polarForm` of EVERY wire of `P` on `W`. -/
theorem deg3_non_erasure_one_cut_peeling {N m : ℕ} (P : MCProgram N m) :
    ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin N → ZMod 2)),
      degQuotDimOn P 2 V = k →
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : V => P.wireZ2 i x.1)) →
      ∃ (W : Submodule (ZMod 2) (Fin N → ZMod 2)), W ≤ V ∧
        finrank (ZMod 2) V - finrank (ZMod 2) W ≤ k ∧
        ∃ (G H : Fin (3150 * m) → W → ZMod 2),
          ∀ w : Fin (N + m), ∃ coeff : Fin (3150 * m) → ZMod 2,
            ∀ x y : W, polarForm (fun z : W => P.wireZ2 w z.1) x y =
              ∑ r : Fin (3150 * m), coeff r * (G r x * H r y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro V hk hdeg3
      by_cases hcut : ∃ V₁ : Submodule (ZMod 2) (Fin N → ZMod 2), V₁ ≤ V ∧
          finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 ∧
          degQuotDimOn P 2 V₁ + 1 ≤ degQuotDimOn P 2 V
      · obtain ⟨V₁, hle1, hcodim1, hdrop⟩ := hcut
        have hdeg3_V1 : ∀ i : Fin (N + m), IsDegLe 3 (fun x : V₁ => P.wireZ2 i x.1) := fun i =>
          isDegLe_restrict_le hle1 (P.wireZ2 i) (hdeg3 i)
        obtain ⟨W, hleW, hcodimW, G, H, hspan⟩ :=
          ih (degQuotDimOn P 2 V₁) (by omega) V₁ rfl hdeg3_V1
        have hle_tot : W ≤ V := le_trans hleW hle1
        have hV1_le : finrank (ZMod 2) V₁ ≤ finrank (ZMod 2) V := Submodule.finrank_mono hle1
        have hW_le : finrank (ZMod 2) W ≤ finrank (ZMod 2) V₁ := Submodule.finrank_mono hleW
        exact ⟨W, hle_tot, by omega, G, H, hspan⟩
      · -- No gate triggers a 1-cut: EVERY gate `g : Fin m` has a fiber of `polarForm` rank `≤ 3150` on `V`!
        have hgate_data : ∀ g : Fin m,
            ∃ (L₁ L₂ : MCAffine (N + g.1)) (a b : ZMod 2) (G_g H_g : Fin 3150 → V → ZMod 2),
              (∀ x : Fin N → ZMod 2,
                P.wireZ2 ⟨N + g.1, by omega⟩ x =
                  (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
                  (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
              (∀ x y : V,
                polarForm (fun z : V =>
                  ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
                  ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b)) x y =
                ∑ r : Fin 3150, G_g r x * H_g r y) := by
          intro g
          obtain ⟨L₁, L₂, hgate⟩ := mcProgram_gate_wire_eq_mul P g.1 g.isLt
          rcases gate_fiber_dichotomy_on_subspace P V hdeg3 g L₁ L₂ hgate with hc | hsep
          · exact absurd hc hcut
          · obtain ⟨a, b, G_g, H_g, hpf⟩ := hsep
            exact ⟨L₁, L₂, a, b, G_g, H_g, hgate, hpf⟩
        choose L₁ L₂ a b Gg Hg hgate hpf using hgate_data
        -- Pack `(Gg, Hg)` across `g : Fin m` into `G, H : Fin (3150 * m) → V → ZMod 2` via `finProdFinEquiv`!
        let eIdx : Fin 3150 × Fin m ≃ Fin (3150 * m) := finProdFinEquiv
        let G : Fin (3150 * m) → V → ZMod 2 := fun r => Gg (eIdx.symm r).2 (eIdx.symm r).1
        let H : Fin (3150 * m) → V → ZMod 2 := fun r => Hg (eIdx.symm r).2 (eIdx.symm r).1
        refine ⟨V, le_refl V, by omega, G, H, ?_⟩
        -- Strong induction on wire index `idx < N + m`!
        have hwire_span : ∀ idx : ℕ, (hidx : idx < N + m) →
            ∃ coeff : Fin (3150 * m) → ZMod 2,
              ∀ x y : V, polarForm (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) x y =
                ∑ r : Fin (3150 * m), coeff r * (G r x * H r y) := by
          intro idx
          induction idx using Nat.strong_induction_on with
          | ind idx ih_w =>
              intro hidx
              by_cases hin : idx < N
              · -- Input wire: linear, so `polarForm = 0`!
                refine ⟨fun _ => 0, fun x y => ?_⟩
                have hlin : (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) =
                    fun z => (coordLin ⟨idx, hin⟩).comp V.subtype z := by
                  funext z; exact mcProgram_input_wire_eq P ⟨idx, hin⟩ z.1
                rw [hlin, polarForm_linear]; simp
              · -- Gate wire `idx = N + g`!
                let g : Fin m := ⟨idx - N, by omega⟩
                have hg_eq : N + g.1 = idx := by dsimp only [g]; omega
                have hprev : ∀ j : Fin (N + g.1), ∃ c : Fin (3150 * m) → ZMod 2,
                    ∀ x y : V, polarForm (fun z : V => P.wireZ2 ⟨j.1, by omega⟩ z.1) x y =
                      ∑ r : Fin (3150 * m), c r * (G r x * H r y) := fun j =>
                  ih_w j.1 (by omega) (by omega)
                choose cprev hcprev using hprev
                let c_u : Fin (3150 * m) → ZMod 2 := fun r =>
                  ∑ j : Fin (N + g.1), boolToZ2 ((L₁ g).mask j) * cprev j r
                let c_v : Fin (3150 * m) → ZMod 2 := fun r =>
                  ∑ j : Fin (N + g.1), boolToZ2 ((L₂ g).mask j) * cprev j r
                let c_f : Fin (3150 * m) → ZMod 2 := fun r =>
                  if (eIdx.symm r).2 = g then 1 else 0
                let coeff : Fin (3150 * m) → ZMod 2 := fun r =>
                  c_f r + b g * c_u r + a g * c_v r
                refine ⟨coeff, fun x y => ?_⟩
                let u_g : V → ZMod 2 := fun z =>
                  boolToZ2 (L₁ g).const + ∑ j : Fin (N + g.1), boolToZ2 ((L₁ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
                let v_g : V → ZMod 2 := fun z =>
                  boolToZ2 (L₂ g).const + ∑ j : Fin (N + g.1), boolToZ2 ((L₂ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
                let f_g : V → ZMod 2 := fun z => (u_g z + a g) * (v_g z + b g)
                have hpf_u : polarForm u_g x y = ∑ r : Fin (3150 * m), c_u r * (G r x * H r y) := by
                  have hsp : u_g = (fun _ : V => boolToZ2 (L₁ g).const) +
                      (fun z : V => ∑ j : Fin (N + g.1), boolToZ2 ((L₁ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := rfl
                  rw [hsp, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
                  calc ∑ j : Fin (N + g.1),
                          polarForm (fun z : V => boolToZ2 ((L₁ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) x y
                      = ∑ j : Fin (N + g.1),
                          boolToZ2 ((L₁ g).mask j) * ∑ r : Fin (3150 * m), cprev j r * (G r x * H r y) :=
                        Finset.sum_congr rfl fun j _ => by rw [polarForm_smul_fn, hcprev j x y]
                    _ = ∑ r : Fin (3150 * m), c_u r * (G r x * H r y) := by
                        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun r _ => ?_
                        dsimp only [c_u]; rw [Finset.sum_mul]
                        refine Finset.sum_congr rfl fun j _ => by ring
                have hpf_v : polarForm v_g x y = ∑ r : Fin (3150 * m), c_v r * (G r x * H r y) := by
                  have hsp : v_g = (fun _ : V => boolToZ2 (L₂ g).const) +
                      (fun z : V => ∑ j : Fin (N + g.1), boolToZ2 ((L₂ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := rfl
                  rw [hsp, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
                  calc ∑ j : Fin (N + g.1),
                          polarForm (fun z : V => boolToZ2 ((L₂ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) x y
                      = ∑ j : Fin (N + g.1),
                          boolToZ2 ((L₂ g).mask j) * ∑ r : Fin (3150 * m), cprev j r * (G r x * H r y) :=
                        Finset.sum_congr rfl fun j _ => by rw [polarForm_smul_fn, hcprev j x y]
                    _ = ∑ r : Fin (3150 * m), c_v r * (G r x * H r y) := by
                        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun r _ => ?_
                        dsimp only [c_v]; rw [Finset.sum_mul]
                        refine Finset.sum_congr rfl fun j _ => by ring
                have hpf_f : polarForm f_g x y = ∑ r : Fin (3150 * m), c_f r * (G r x * H r y) := by
                  rw [hpf g x y, ← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
                  symm
                  calc ∑ q : Fin 3150, ∑ g' : Fin m,
                          c_f (eIdx (q, g')) * (G (eIdx (q, g')) x * H (eIdx (q, g')) y)
                      = ∑ q : Fin 3150, ∑ g' : Fin m,
                          (if g' = g then (1 : ZMod 2) else 0) * (Gg g' q x * Hg g' q y) := by
                        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun g' _ => ?_
                        simp [c_f, G, H]
                    _ = ∑ q : Fin 3150, Gg g q x * Hg g q y := by
                        refine Finset.sum_congr rfl fun q _ => ?_
                        have : ∀ g' : Fin m, (if g' = g then (1 : ZMod 2) else 0) * (Gg g' q x * Hg g' q y) =
                            if g' = g then Gg g' q x * Hg g' q y else 0 := fun g' => by split_ifs <;> simp
                        simp_rw [this]; simp
                have hw_eq : (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) =
                    fun z : V => f_g z + b g * u_g z + a g * v_g z + a g * b g := by
                  funext z
                  have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g.1, by omega⟩ := Fin.ext hg_eq.symm
                  rw [hidx_eq, hgate g z.1]
                  dsimp only [f_g, u_g, v_g]
                  have hmul : (u_g z + a g) * (v_g z + b g) =
                      u_g z * v_g z + b g * u_g z + a g * v_g z + a g * b g := by ring
                  rw [hmul]
                  calc u_g z * v_g z
                      = u_g z * v_g z + (b g * u_g z + b g * u_g z) + (a g * v_g z + a g * v_g z) +
                        (a g * b g + a g * b g) := by simp [zmod2_add_self]
                    _ = u_g z * v_g z + b g * u_g z + a g * v_g z + a g * b g + b g * u_g z + a g * v_g z + a g * b g := by ring
                rw [hw_eq]
                have hsp1 : (fun z : V => f_g z + b g * u_g z + a g * v_g z + a g * b g) =
                    ((f_g + fun z => b g * u_g z) + fun z => a g * v_g z) + fun _ => a g * b g := rfl
                rw [hsp1, polarForm_add_fn, polarForm_const, add_zero, polarForm_add_fn, polarForm_add_fn,
                  polarForm_smul_fn, polarForm_smul_fn, hpf_f, hpf_u, hpf_v]
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun r _ => by dsimp only [coeff]; ring
        exact fun w => hwire_span w.1 w.2

/-- **`[MAIN BREAKTHROUGH THEOREM — SHATTERING TRACK 19'S liminf t / n² = 1/2 BARRIER]`:**
For **EVERY** `n : ℕ` and **EVERY** arbitrary-depth degree-3 multiplicative-complexity circuit
`C : MCCircuit (n * n + n * n) (n * n)` computing `f2MM n` over `𝔽₂`:
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{\mathrm{cubicSpanDim}(C)} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C). $$
No factor-of-2 penalty on `cubicSpanDim`: the extraction stays strictly positive all the way to
`cubicSpanDim C < n²` (instead of hitting Track 19's `n² / 2` wall)! -/
theorem track23_deg3_mc_f2mm_beyond_half {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hdeg3 : IsDegLeProgram 3 C.program) :
    f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize := by
  have hdeg3_top : ∀ i : Fin (n * n + n * n + C.mcSize),
      IsDegLe 3 (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => C.program.wireZ2 i x.1) :=
    fun i => isDegLe_comp_linear (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)).subtype (hdeg3 i)
  obtain ⟨W, _, hcodimW, G, H, hspan⟩ :=
    deg3_non_erasure_one_cut_peeling C.program (cubicSpanDim C.program) ⊤ rfl hdeg3_top
  rw [finrank_top, Module.finrank_fin_fun] at hcodimW
  exact separable_polarForm_span_tensor_rank_le C hcomp W hcodimW G H hspan

/-- **`[LINEAR-SCALE COROLLARY — ANY RATIO num / den < 1]`:**
For ANY `num < den` (e.g. `num = 99, den = 100`, arbitrarily close to `1`!), if a degree-3
`MCCircuit C` computes `f2MM n` with `den * cubicSpanDim C.program ≤ num * (n * n)`, then:
1. `((den - num) * n) / (2 * den) ≤ n - Nat.sqrt (cubicSpanDim C.program)`, AND
2. `f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize`. -/
theorem track23_deg3_mc_f2mm_linear_scale {n num den : ℕ}
    (hnum : num < den)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hdeg3 : IsDegLeProgram 3 C.program)
    (hbound : den * cubicSpanDim C.program ≤ num * (n * n)) :
    ((den - num) * n) / (2 * den) ≤ n - Nat.sqrt (cubicSpanDim C.program) ∧
    f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize :=
  ⟨sub_sqrt_ge_half_gap (by omega) hnum hbound, track23_deg3_mc_f2mm_beyond_half C hcomp hdeg3⟩

end Degree3BeyondHalf

/-!
## Section 7: Unbounded-Degree `IsAffineSteppedAbove 3`, Factor-2 `IsAffineSteppedAbove 2`,
## and Front B Bounded-Rank Degree-4 (`d₂ + r · d₃`)

We extend the Section 6 breakthrough far beyond degree 3:
1. `track23_affine_stepped_above3_beyond_half`: For EVERY unbounded-degree circuit satisfying
   `IsAffineSteppedAbove 3` (each wire exceeding degree 3 admits an equivalent factorization through
   earlier wires with at least one affine factor), we peel all `> 3` gates in `≤ 1` cut per `d₂`-drop
   and compose with `deg3_non_erasure_one_cut_peeling` to get
   `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize` (breaking `1/2 → 1`
   with ZERO extra penalty from degree-`> 3` wires!).
2. `track23_affine_stepped_above2_sharp`: For EVERY arbitrary-depth `IsAffineSteppedAbove 2` circuit
   (each wire exceeding degree 2 admits an equivalent factorization through earlier wires with an
   affine factor), peeling to `IsDegLe 2` + four-fiber `light_deg2_polarForm_rank_le_two` yields the
   factor-`2` tensor-rank upper bound:
   `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 2 * C.mcSize`
   (matching Track 19's degree-2 rank multiplier `2`; this is a factor-`2` upper bound, not an
   optimality claim for the constant `2` in `MM` circuits).
3. `track23_bounded_rank_deg4_beyond_track12`: For EVERY unbounded-degree circuit satisfying
   `IsRankBoundedAbove3 r` (each wire exceeding degree 3 admits an equivalent factorization through
   earlier wires with a quadratic factor of symplectic half-rank `≤ r`),
   we prove via a self-contained isotropic-subspace induction (`alternating_exists_isotropic_codim_le`)
   and the two-level potential `Φ = d₂ + r · d₃`:
   `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + r * degQuotDim C.program 3)) ≤ 3150 * C.mcSize`,
   strictly improving Track 12's codimension budget `2 * d₂ + (r - 1) * d₃` for `r ≥ 1` and `d₃ < d₂`
   (at rank multiplier `3150` vs `2`, saving a full factor of 2 on all degree-3 quotient wires and
   breaking `1/2 → 1` whenever `r * d₃ = o(n²)` — in particular for fixed `r` and `d₃ = o(n²)`!).
-/

section UnboundedDegreeAndDeg4

open Module

/-- Existential affine-stepped property above degree `d`: every gate wire exceeding degree `d`
admits an equivalent factorization `w_g = u * v` as products of affine combinations of earlier wires
`< N + g`, where at least one factor is affine (`IsDegLe 1`). (Note: this existential formulation
is strictly broader than requiring the physical gate operands `line.lhs, line.rhs` themselves to
satisfy `IsDegLe 1`.) -/
def IsAffineSteppedAbove {N m : ℕ} (d : ℕ) (P : MCProgram N m) : Prop :=
  ∀ (g : ℕ) (hg : g < m),
    ¬ IsDegLe d (P.wireZ2 ⟨N + g, by omega⟩) →
    ∃ (L₁ L₂ : MCAffine (N + g)),
      (∀ x : Fin N → ZMod 2,
        P.wireZ2 ⟨N + g, by omega⟩ x =
          (boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
          (boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      (IsDegLe 1 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∨
       IsDegLe 1 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))

/-- Quadratic function of symplectic half-rank `≤ r`: `IsDegLe 2 f` and its alternating bilinear
polar form has rank `≤ 2 * r`. -/
def HasSympHalfRankLe {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (r : ℕ) (f : E → ZMod 2) : Prop :=
  IsDegLe 2 f ∧ ∃ B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2,
    (∀ x y, B x y = polarForm f x y) ∧ finrank (ZMod 2) (LinearMap.range B) ≤ 2 * r

/-- Existential bounded-rank property above degree 3: every gate wire exceeding degree 3 admits an
equivalent factorization `w_g = u * v` as products of affine combinations of earlier wires `< N + g`,
where at least one factor is quadratic of symplectic half-rank `≤ r`. (This existential formulation
is strictly broader than requiring the physical gate operands themselves to satisfy `HasSympHalfRankLe r`.) -/
def IsRankBoundedAbove3 {N m : ℕ} (r : ℕ) (P : MCProgram N m) : Prop :=
  ∀ (g : ℕ) (hg : g < m),
    ¬ IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) →
    ∃ (L₁ L₂ : MCAffine (N + g)),
      (∀ x : Fin N → ZMod 2,
        P.wireZ2 ⟨N + g, by omega⟩ x =
          (boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
          (boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      (HasSympHalfRankLe r (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∨
       HasSympHalfRankLe r (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))

/-- **Isotropic Subspace Existence (Pure Induction on `r`):**
Any alternating bilinear form `B : E →ₗ E →ₗ 𝔽₂` of rank `≤ 2 * r` vanishes identically on a
subspace `I ≤ E` of codimension `≤ r`. -/
theorem alternating_exists_isotropic_codim_le :
    ∀ (r : ℕ) {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
      (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (_halt : ∀ x, B x x = 0)
      (_hrk : finrank (ZMod 2) (LinearMap.range B) ≤ 2 * r),
      ∃ I : Submodule (ZMod 2) E,
        finrank (ZMod 2) E - finrank (ZMod 2) I ≤ r ∧ ∀ x ∈ I, ∀ y ∈ I, B x y = 0 := by
  intro r
  induction r with
  | zero =>
      intro E _ _ _ B _ hrk
      have hrg : LinearMap.range B = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have hB0 : B = 0 := LinearMap.range_eq_bot.mp hrg
      refine ⟨⊤, by rw [finrank_top]; omega, fun x _ y _ => by simp [hB0]⟩
  | succ r ih =>
      intro E _ _ _ B halt hrk
      by_cases hB0 : B = 0
      · refine ⟨⊤, by rw [finrank_top]; omega, fun x _ y _ => by simp [hB0]⟩
      · have hex : ∃ u v : E, B u v = 1 := by
          by_contra hall; push Not at hall
          apply hB0; exact LinearMap.ext fun u => LinearMap.ext fun v => by
            rcases zmod2_eq_zero_or_one (B u v) with h0 | h1
            · exact h0
            · exact absurd h1 (hall u v)
        obtain ⟨u, v, huv⟩ := hex
        have hsymm : ∀ x y, B x y = B y x := fun x y => by
          have h := alternating_skew B halt x y
          rw [zmod2_neg_eq] at h; exact h.symm
        have hvu : B v u = 1 := by rw [hsymm]; exact huv
        let H : Submodule (ZMod 2) E := LinearMap.ker (B u) ⊓ LinearMap.ker (B v)
        let φ : E →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
          { toFun := fun x i => if i = 0 then B u x else B v x
            map_add' := fun _ _ => by funext i; simp only [Pi.add_apply, map_add]; split_ifs <;> rfl
            map_smul' := fun _ _ => by funext i; simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl }
        have hker_φ : LinearMap.ker φ = H := by
          ext x; simp only [LinearMap.mem_ker, H, Submodule.mem_inf]
          constructor
          · intro h; exact ⟨by simpa [φ] using congrFun h 0, by simpa [φ] using congrFun h 1⟩
          · rintro ⟨h1, h2⟩; funext i; fin_cases i <;> simp [φ, h1, h2]
        have hsurj_φ : Function.Surjective φ := fun w => by
          refine ⟨w 1 • u + w 0 • v, ?_⟩
          funext i; fin_cases i
          · change B u (w 1 • u + w 0 • v) = w 0
            simp [map_add, map_smul, halt u, huv]
          · change B v (w 1 • u + w 0 • v) = w 1
            simp [map_add, map_smul, halt v, hvu]
        have hH_dim : finrank (ZMod 2) H + 2 = finrank (ZMod 2) E := by
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          rw [LinearMap.range_eq_top.mpr hsurj_φ, finrank_top, Module.finrank_fin_fun, hker_φ] at hrn
          omega
        let BH : H →ₗ[ZMod 2] H →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun x => (B x.1).comp H.subtype
            map_add' := fun _ _ => LinearMap.ext fun _ => by change B (_ + _) _ = _; simp [map_add]
            map_smul' := fun _ _ => LinearMap.ext fun _ => by change B (_ • _) _ = _; simp [map_smul] }
        have hBH_alt : ∀ x : H, BH x x = 0 := fun x => halt x.1
        have hker_le_H : LinearMap.ker B ≤ H := fun x hx => by
          have hBx : B x = 0 := hx
          refine ⟨?_, ?_⟩
          · change B u x = 0; rw [hsymm]; exact LinearMap.congr_fun hBx u
          · change B v x = 0; rw [hsymm]; exact LinearMap.congr_fun hBx v
        have hker_eq : ∀ x : H, x ∈ LinearMap.ker BH ↔ x.1 ∈ LinearMap.ker B := fun x => by
          constructor
          · intro hx
            refine LinearMap.ext fun y => ?_
            let h : E := y + B v y • u + B u y • v
            have hh_mem : h ∈ H := by
              constructor
              · change B u (y + B v y • u + B u y • v) = 0
                simp [map_add, map_smul, halt u, huv, zmod2_add_self]
              · change B v (y + B v y • u + B u y • v) = 0
                simp [map_add, map_smul, halt v, hvu, add_right_comm, zmod2_add_self]
            have hy_eq : y = h + B v y • u + B u y • v := by
              dsimp only [h]
              have h2 : ∀ z : E, z + z = 0 := fun z => by
                have := add_smul (1 : ZMod 2) (1 : ZMod 2) z
                have h11 : (1 : ZMod 2) + 1 = 0 := rfl
                rw [h11, zero_smul, one_smul] at this; exact this.symm
              calc y = y + (B v y • u + B v y • u) + (B u y • v + B u y • v) := by rw [h2, h2, add_zero, add_zero]
                _ = (y + B v y • u + B u y • v) + B v y • u + B u y • v := by abel
            change B x.1 y = 0
            rw [hy_eq, map_add, map_add, map_smul, map_smul]
            have hxu : B x.1 u = 0 := by rw [hsymm]; exact x.2.1
            have hxv : B x.1 v = 0 := by rw [hsymm]; exact x.2.2
            have hxh : B x.1 h = 0 := LinearMap.congr_fun hx ⟨h, hh_mem⟩
            rw [hxh, hxu, hxv]; simp
          · intro hx; exact LinearMap.ext fun z => LinearMap.congr_fun hx z.1
        let eKer : LinearMap.ker BH ≃ₗ[ZMod 2] LinearMap.ker B :=
          { toFun := fun x => ⟨x.1.1, (hker_eq x.1).mp x.2⟩
            invFun := fun x => ⟨⟨x.1, hker_le_H x.2⟩, (hker_eq ⟨x.1, hker_le_H x.2⟩).mpr x.2⟩
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have hBH_rk : finrank (ZMod 2) (LinearMap.range BH) ≤ 2 * r := by
          have hrnB := LinearMap.finrank_range_add_finrank_ker B
          have hrnBH := LinearMap.finrank_range_add_finrank_ker BH
          rw [eKer.finrank_eq] at hrnBH
          omega
        obtain ⟨I_H, hIH_codim, hIH_iso⟩ := ih BH hBH_alt hBH_rk
        let I : Submodule (ZMod 2) E := I_H.map H.subtype ⊔ Submodule.span (ZMod 2) {u}
        have hu_not_H : u ∉ H := fun huH => by
          have : B v u = 0 := huH.2
          rw [hvu] at this; exact absurd this (by decide)
        have hu_not_map : u ∉ I_H.map H.subtype := fun hmem => by
          rcases hmem with ⟨z, _, hzu⟩; exact hu_not_H (hzu ▸ z.2)
        have hu_ne0 : u ≠ 0 := fun h0 => hu_not_H (h0 ▸ H.zero_mem)
        have hinf_bot : I_H.map H.subtype ⊓ Submodule.span (ZMod 2) {u} = ⊥ := by
          rw [eq_bot_iff]; rintro x ⟨hx1, hx2⟩
          change x ∈ Submodule.span (ZMod 2) {u} at hx2
          rw [Submodule.mem_span_singleton] at hx2; rcases hx2 with ⟨c, rfl⟩
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · simp
          · simp only [one_smul] at hx1; exact absurd hx1 hu_not_map
        have hI_dim : finrank (ZMod 2) I = finrank (ZMod 2) I_H + 1 := by
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq (I_H.map H.subtype) (Submodule.span (ZMod 2) {u})
          rw [hinf_bot, finrank_bot, add_zero, Submodule.finrank_map_subtype_eq,
            finrank_span_singleton hu_ne0] at hsup
          exact hsup
        refine ⟨I, by omega, fun x hx y hy => ?_⟩
        rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
        rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
        rcases hx₁ with ⟨hx1, hx1_mem, rfl⟩
        rcases hy₁ with ⟨hy1, hy1_mem, rfl⟩
        rw [Submodule.mem_span_singleton] at hx₂ hy₂
        rcases hx₂ with ⟨cx, rfl⟩
        rcases hy₂ with ⟨cy, rfl⟩
        rw [map_add B, map_smul B, LinearMap.add_apply, LinearMap.smul_apply,
          map_add, map_add, map_smul, map_smul]
        have h11 : B hx1.1 hy1.1 = 0 := hIH_iso hx1 hx1_mem hy1 hy1_mem
        have h12 : B hx1.1 u = 0 := by rw [hsymm]; exact hx1.2.1
        have h21 : B u hy1.1 = 0 := hy1.2.1
        have h22 : B u u = 0 := halt u
        change (B hx1.1 hy1.1 + cy • B hx1.1 u) + cx • (B u hy1.1 + cy • B u u) = 0
        rw [h11, h12, h21, h22]; simp

/-- A quadratic function of symplectic half-rank `≤ r` becomes constant on a subspace of
codimension `≤ r + 1`. -/
lemma hasSympHalfRankLe_const_on_codim_le {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {r : ℕ} {f : E → ZMod 2}
    (hf : HasSympHalfRankLe r f) :
    ∃ (K : Submodule (ZMod 2) E) (c : ZMod 2),
      finrank (ZMod 2) E - finrank (ZMod 2) K ≤ r + 1 ∧ ∀ x ∈ K, f x = c := by
  obtain ⟨_, B, hB, hrk⟩ := hf
  have halt : ∀ x, B x x = 0 := fun x => by rw [hB, polarForm_self]
  obtain ⟨I, hI_codim, hI_iso⟩ := alternating_exists_isotropic_codim_le r B halt hrk
  have hpf0 : ∀ x y : I, polarForm (fun z : I => f z.1) x y = 0 := fun x y => by
    change polarForm f x.1 y.1 = 0
    rw [← hB x.1 y.1]
    exact hI_iso x.1 x.2 y.1 y.2
  obtain ⟨L, c, haff⟩ := (polarForm_eq_zero_iff_affine (fun z : I => f z.1)).mp hpf0
  let K : Submodule (ZMod 2) E := (LinearMap.ker L).map I.subtype
  have hK_dim : finrank (ZMod 2) I - finrank (ZMod 2) K ≤ 1 := by
    have hdim := Submodule.finrank_map_subtype_eq I (LinearMap.ker L)
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hrg : finrank (ZMod 2) (LinearMap.range L) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range L)
      rwa [Module.finrank_self] at this
    change finrank (ZMod 2) K = finrank (ZMod 2) (LinearMap.ker L) at hdim
    omega
  have hI_le : finrank (ZMod 2) I ≤ finrank (ZMod 2) E := Submodule.finrank_le I
  have hK_le : finrank (ZMod 2) K ≤ finrank (ZMod 2) I := by
    rw [Submodule.finrank_map_subtype_eq]; exact Submodule.finrank_le _
  refine ⟨K, c, by omega, fun x hx => ?_⟩
  rcases hx with ⟨z, hz, rfl⟩
  have hz0 : L z = 0 := hz
  have h := haff z
  rw [hz0, zero_add] at h
  exact h

/-- Restriction of `HasSympHalfRankLe r` to any linear subspace `V` preserves symplectic half-rank `≤ r`. -/
lemma hasSympHalfRankLe_restrict {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {r : ℕ} {f : E → ZMod 2}
    (hf : HasSympHalfRankLe r f) (V : Submodule (ZMod 2) E) :
    HasSympHalfRankLe r (fun z : V => f z.1) := by
  obtain ⟨hf2, B, hB, hrk⟩ := hf
  let BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => (B x.1).comp V.subtype
      map_add' := fun _ _ => LinearMap.ext fun _ => by change B (_ + _) _ = _; simp [map_add]
      map_smul' := fun _ _ => LinearMap.ext fun _ => by change B (_ • _) _ = _; simp [map_smul] }
  refine ⟨isDegLe_comp_linear V.subtype hf2, BV, fun x y => hB x.1 y.1, ?_⟩
  -- `range BV` is a linear image of `(B.comp V.subtype).range ≤ B.range`, so `finrank (range BV) ≤ finrank (range B)`!
  let res : (E →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun φ => φ.comp V.subtype
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  have hrg_le : LinearMap.range BV ≤ (LinearMap.range B).map res := by
    rintro ψ ⟨x, rfl⟩
    exact ⟨B x.1, ⟨x.1, rfl⟩, rfl⟩
  have hmap_le : finrank (ZMod 2) ((LinearMap.range B).map res) ≤ finrank (ZMod 2) (LinearMap.range B) :=
    Submodule.finrank_map_le res (LinearMap.range B)
  exact le_trans (Submodule.finrank_mono hrg_le) (le_trans hmap_le hrk)

/-- Any affine function (`IsDegLe 1`) has `HasSympHalfRankLe 0`. -/
lemma hasSympHalfRankLe_zero_of_isDegLe_one {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {f : E → ZMod 2} (hf : IsDegLe 1 f) : HasSympHalfRankLe 0 f := by
  obtain ⟨L, c, haff⟩ := (isDegLe_one_iff_affine f).mp hf
  have hpf0 : ∀ x y, polarForm f x y = 0 := (polarForm_eq_zero_iff_affine f).mpr ⟨L, c, haff⟩
  refine ⟨isDegLe_mono (by omega) hf, 0, fun x y => (hpf0 x y).symm, ?_⟩
  rw [LinearMap.range_zero, finrank_bot]

/-- **Two-Level Potential Peeling for `IsRankBoundedAbove3 r` (Unbounded Degree!):**
Starting from any subspace `V`, peels ALL gates exceeding degree 3 down to a subspace `W ≤ V` on
which every wire of `P` has `IsDegLe 3`, paying at most `(d₂(V) - d₂(W)) + r * (d₃(V) - d₃(W))`
in codimension! -/
private lemma peel_above3_rank_bounded {N m r : ℕ} (P : MCProgram N m)
    (hr : IsRankBoundedAbove3 r P) :
    ∀ (Φ : ℕ) (V : Submodule (ZMod 2) (Fin N → ZMod 2)),
      degQuotDimOn P 2 V + r * degQuotDimOn P 3 V = Φ →
      ∃ W : Submodule (ZMod 2) (Fin N → ZMod 2), W ≤ V ∧
        finrank (ZMod 2) V - finrank (ZMod 2) W + degQuotDimOn P 2 W + r * degQuotDimOn P 3 W ≤ Φ ∧
        ∀ i : Fin (N + m), IsDegLe 3 (fun x : W => P.wireZ2 i x.1) := by
  intro Φ
  induction Φ using Nat.strong_induction_on with
  | ind Φ ih =>
      intro V hΦ
      by_cases hall : ∀ i : Fin (N + m), IsDegLe 3 (fun x : V => P.wireZ2 i x.1)
      · exact ⟨V, le_refl V, by omega, hall⟩
      · -- Pick the FIRST gate `g₀ < m` whose wire fails `IsDegLe 3` on `V`!
        have hex_g : ∃ g : ℕ, ∃ hg : g < m, ¬ IsDegLe 3 (fun x : V => P.wireZ2 ⟨N + g, by omega⟩ x.1) := by
          push Not at hall
          obtain ⟨i, hi⟩ := hall
          by_cases hin : i.1 < N
          · exfalso; apply hi
            have hlin : (fun x : V => P.wireZ2 i x.1) = fun x => (coordLin ⟨i.1, hin⟩).comp V.subtype x := by
              funext x; exact mcProgram_input_wire_eq P ⟨i.1, hin⟩ x.1
            rw [hlin]; exact isDegLe_linear 3 (by omega) _
          · exact ⟨i.1 - N, by omega, by
              have heq : (⟨N + (i.1 - N), by omega⟩ : Fin (N + m)) = i := Fin.ext (by dsimp only; omega)
              rwa [heq]⟩
        classical
        let g₀ : ℕ := Nat.find hex_g
        have hg₀_spec : ∃ hg : g₀ < m, ¬ IsDegLe 3 (fun x : V => P.wireZ2 ⟨N + g₀, by omega⟩ x.1) :=
          Nat.find_spec hex_g
        obtain ⟨hg₀, hnot3_V⟩ := hg₀_spec
        have hprev_deg3 : ∀ j : Fin (N + g₀), IsDegLe 3 (fun x : V => P.wireZ2 ⟨j.1, by omega⟩ x.1) := by
          intro j
          by_cases hjn : j.1 < N
          · have hlin : (fun x : V => P.wireZ2 ⟨j.1, by omega⟩ x.1) =
                fun x => (coordLin ⟨j.1, hjn⟩).comp V.subtype x := by
              funext x; exact mcProgram_input_wire_eq P ⟨j.1, hjn⟩ x.1
            rw [hlin]; exact isDegLe_linear 3 (by omega) _
          · by_contra hnot
            have hlt : j.1 - N < g₀ := by omega
            have hmem : ∃ hg : j.1 - N < m, ¬ IsDegLe 3 (fun x : V => P.wireZ2 ⟨N + (j.1 - N), by omega⟩ x.1) :=
              ⟨by omega, by
                have heq : (⟨N + (j.1 - N), by omega⟩ : Fin (N + m)) = ⟨j.1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rwa [heq]⟩
            exact Nat.find_min hex_g hlt hmem
        have hnot3_glob : ¬ IsDegLe 3 (P.wireZ2 ⟨N + g₀, by omega⟩) := fun h3 =>
          hnot3_V (isDegLe_comp_linear V.subtype h3)
        obtain ⟨L₁, L₂, hgate, hsymp⟩ := hr g₀ hg₀ hnot3_glob
        -- WLOG pick the bounded-rank operand `u_op` and the other operand `v_op`!
        have hex_cut : ∃ (K : Submodule (ZMod 2) (Fin N → ZMod 2)) (c : ZMod 2) (L_other : MCAffine (N + g₀)),
            K ≤ V ∧ finrank (ZMod 2) V - finrank (ZMod 2) K ≤ r + 1 ∧
            ∀ x : K, P.wireZ2 ⟨N + g₀, by omega⟩ x.1 =
              c * (boolToZ2 L_other.const +
                ∑ j : Fin (N + g₀), boolToZ2 (L_other.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) := by
          rcases hsymp with h1 | h2
          · obtain ⟨K_V, c, hcodimK, hconst⟩ := hasSympHalfRankLe_const_on_codim_le (hasSympHalfRankLe_restrict h1 V)
            let K : Submodule (ZMod 2) (Fin N → ZMod 2) := K_V.map V.subtype
            refine ⟨K, c, L₂, by rintro _ ⟨z, _, rfl⟩; exact z.2, ?_, fun x => ?_⟩
            · rw [Submodule.finrank_map_subtype_eq]; exact hcodimK
            · rcases x.2 with ⟨z, hz, hzx⟩
              have hzx' : z.1 = x.1 := hzx
              rw [← hzx', hgate z.1, hconst z hz]
          · obtain ⟨K_V, c, hcodimK, hconst⟩ := hasSympHalfRankLe_const_on_codim_le (hasSympHalfRankLe_restrict h2 V)
            let K : Submodule (ZMod 2) (Fin N → ZMod 2) := K_V.map V.subtype
            refine ⟨K, c, L₁, by rintro _ ⟨z, _, rfl⟩; exact z.2, ?_, fun x => ?_⟩
            · rw [Submodule.finrank_map_subtype_eq]; exact hcodimK
            · rcases x.2 with ⟨z, hz, hzx⟩
              have hzx' : z.1 = x.1 := hzx
              rw [← hzx', hgate z.1, hconst z hz, mul_comm]
        obtain ⟨K, c, L_other, hleK, hcodimK, hwg_K⟩ := hex_cut
        let v_op : V → ZMod 2 := fun z =>
          boolToZ2 L_other.const + ∑ j : Fin (N + g₀), boolToZ2 (L_other.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
        have hv_deg3 : IsDegLe 3 v_op :=
          isDegLe_affine_wire_comb P V (boolToZ2 L_other.const) (N + g₀) (by omega)
            (fun j => boolToZ2 (L_other.mask j)) hprev_deg3
        -- Drop #1: `degQuotDimOn P 3 K + 1 ≤ degQuotDimOn P 3 V` via `w_{g₀}`!
        have hdrop3 : degQuotDimOn P 3 K + 1 ≤ degQuotDimOn P 3 V := by
          refine degQuotDimOn_strict_drop_span P 3 hleK
            (fun z : V => P.wireZ2 ⟨N + g₀, by omega⟩ z.1)
            (Submodule.subset_span ⟨⟨N + g₀, by omega⟩, rfl⟩) hnot3_V ?_
          have hfn : (fun x : K => P.wireZ2 ⟨N + g₀, by omega⟩ (Submodule.inclusion hleK x).1) =
              fun x : K => c * v_op (Submodule.inclusion hleK x) := funext fun x => hwg_K x
          rw [hfn]
          exact isDegLe_smul c (isDegLe_comp_linear (Submodule.inclusion hleK) hv_deg3)
        -- Drop #2: `degQuotDimOn P 2 K + 1 ≤ degQuotDimOn P 2 V` via `h := w_{g₀} + c * v_op`!
        let h_diff : V → ZMod 2 := fun z => P.wireZ2 ⟨N + g₀, by omega⟩ z.1 + c * v_op z
        have hh_not2 : ¬ IsDegLe 2 h_diff := by
          intro hh2
          apply hnot3_V
          have heq : (fun z : V => P.wireZ2 ⟨N + g₀, by omega⟩ z.1) = fun z => h_diff z + c * v_op z := by
            funext z; dsimp only [h_diff]; rw [add_assoc, zmod2_add_self, add_zero]
          rw [heq]
          exact isDegLe_add (isDegLe_mono (by omega) hh2) (isDegLe_smul c hv_deg3)
        have hh_zero_K : IsDegLe 2 (fun x : K => h_diff (Submodule.inclusion hleK x)) := by
          have h0 : (fun x : K => h_diff (Submodule.inclusion hleK x)) = fun _ => 0 := by
            funext x; dsimp only [h_diff]; change P.wireZ2 ⟨N + g₀, by omega⟩ x.1 + c * v_op (Submodule.inclusion hleK x) = 0
            rw [hwg_K x]; exact zmod2_add_self _
          rw [h0]; exact isDegLe_const 2 0
        have hh_mem2 : Submodule.Quotient.mk (p := degLeSubmodule V 2) h_diff ∈
            Submodule.span (ZMod 2)
              (Set.range fun i : Fin (N + m) =>
                Submodule.Quotient.mk (p := degLeSubmodule V 2) (fun x : V => P.wireZ2 i x.1)) := by
          let c0 : ZMod 2 := c * boolToZ2 L_other.const
          let coeff : Fin (N + m) → ZMod 2 := fun i =>
            (if i.1 = N + g₀ then (1 : ZMod 2) else 0) +
            (if h : i.1 < N + g₀ then c * boolToZ2 (L_other.mask ⟨i.1, h⟩) else 0)
          have hcomb : h_diff = fun z : V => c0 + ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 := by
            funext z; dsimp only [h_diff, v_op, c0]
            have h1 : ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 =
                (∑ i : Fin (N + m), (if i.1 = N + g₀ then (1 : ZMod 2) else 0) * P.wireZ2 i z.1) +
                (∑ i : Fin (N + m), (if h : i.1 < N + g₀ then c * boolToZ2 (L_other.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by simp only [coeff]; ring
            rw [h1]
            have hleft : ∑ i : Fin (N + m), (if i.1 = N + g₀ then (1 : ZMod 2) else 0) * P.wireZ2 i z.1 =
                P.wireZ2 ⟨N + g₀, by omega⟩ z.1 := by
              have heq : ∀ i : Fin (N + m), (if i.1 = N + g₀ then (1 : ZMod 2) else 0) * P.wireZ2 i z.1 =
                  if i = ⟨N + g₀, by omega⟩ then P.wireZ2 i z.1 else 0 := fun i => by
                by_cases hi : i = ⟨N + g₀, by omega⟩
                · subst hi; simp
                · have hne : i.1 ≠ N + g₀ := fun h => hi (Fin.ext h)
                  simp [hi, hne]
              simp_rw [heq]; simp
            have hright : ∑ i : Fin (N + m), (if h : i.1 < N + g₀ then c * boolToZ2 (L_other.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1 =
                c * ∑ j : Fin (N + g₀), boolToZ2 (L_other.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
              calc ∑ i : Fin (N + m), (if h : i.1 < N + g₀ then c * boolToZ2 (L_other.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1
                  = ∑ i ∈ Finset.univ.filter (fun i : Fin (N + m) => i.1 < N + g₀),
                      (if h : i.1 < N + g₀ then c * boolToZ2 (L_other.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1 := by
                    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
                _ = ∑ j : Fin (N + g₀), (c * boolToZ2 (L_other.mask j)) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
                    refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
                    · intro _ _; exact Finset.mem_univ _
                    · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                    · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
                    · intro i hi; have hlt : i.1 < N + g₀ := (Finset.mem_filter.mp hi).2; simp [hlt]
                _ = c * ∑ j : Fin (N + g₀), boolToZ2 (L_other.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            rw [hleft, hright]; ring
          rw [hcomb]
          exact affine_wire_comb_mem_degQuot_span P V c0 coeff
        have hdrop2 : degQuotDimOn P 2 K + 1 ≤ degQuotDimOn P 2 V :=
          degQuotDimOn_strict_drop_span P 2 hleK h_diff hh_mem2 hh_not2 hh_zero_K
        have hΦ_drop : degQuotDimOn P 2 K + r * degQuotDimOn P 3 K + (r + 1) ≤ Φ := by
          have hr_mul : r * (degQuotDimOn P 3 K + 1) ≤ r * degQuotDimOn P 3 V :=
            Nat.mul_le_mul_left r hdrop3
          have hr_eq : r * (degQuotDimOn P 3 K + 1) = r * degQuotDimOn P 3 K + r := by ring
          omega
        obtain ⟨W, hleW, hcodimW, hallW⟩ :=
          ih (degQuotDimOn P 2 K + r * degQuotDimOn P 3 K) (by omega) K rfl
        have hK_le : finrank (ZMod 2) K ≤ finrank (ZMod 2) V := Submodule.finrank_mono hleK
        have hW_le : finrank (ZMod 2) W ≤ finrank (ZMod 2) K := Submodule.finrank_mono hleW
        exact ⟨W, le_trans hleW hleK, by omega, hallW⟩

/-- **`[FRONT B BREAKTHROUGH — BOUNDED-RANK DEGREE-4 / HIGHER-DEGREE BEYOND TRACK 12]`:**
For EVERY `n, r : ℕ` and EVERY unbounded-degree circuit `C` computing `f2MM n` satisfying
`IsRankBoundedAbove3 r C.program` (every wire exceeding degree 3 admits an equivalent factorization
through earlier wires with a quadratic factor of symplectic half-rank `≤ r`):
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_2(C) + r \cdot d_3(C)} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C). $$
Strictly improves Track 12's codimension budget `2 * d₂ + (r - 1) * d₃` for `r ≥ 1` and `d₃ < d₂`
(at rank multiplier `3150` vs `2`), saving a full factor of 2 on all degree-3 quotient wires and
breaking `1/2 → 1` whenever `r * d₃ = o(n²)` (in particular for fixed `r` and `d₃ = o(n²)`). -/
theorem track23_bounded_rank_deg4_beyond_track12 {n r : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hr : IsRankBoundedAbove3 r C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + r * degQuotDim C.program 3)) ≤
      3150 * C.mcSize := by
  obtain ⟨V_mid, _, hpot, hall3⟩ :=
    peel_above3_rank_bounded C.program hr (degQuotDim C.program 2 + r * degQuotDim C.program 3) ⊤ rfl
  obtain ⟨W, hleW, hcodimW, G, H, hspan⟩ :=
    deg3_non_erasure_one_cut_peeling C.program (degQuotDimOn C.program 2 V_mid) V_mid rfl hall3
  have htop_dim : finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) =
      n * n + n * n := by rw [finrank_top, Module.finrank_fin_fun]
  have hVmid_le : finrank (ZMod 2) V_mid ≤ n * n + n * n := by
    have := Submodule.finrank_le V_mid; rwa [Module.finrank_fin_fun] at this
  have hW_le : finrank (ZMod 2) W ≤ finrank (ZMod 2) V_mid := Submodule.finrank_mono hleW
  rw [htop_dim] at hpot
  have hcodim_tot : (n * n + n * n) - finrank (ZMod 2) W ≤
      degQuotDim C.program 2 + r * degQuotDim C.program 3 := by omega
  exact separable_polarForm_span_tensor_rank_le C hcomp W hcodim_tot G H hspan

/-- **`[UNBOUNDED-DEGREE AFFINE-STEPPED ABOVE 3 — FULL 1/2 → 1 BREAKTHROUGH]`:**
For EVERY `n : ℕ` and EVERY unbounded-degree circuit `C` computing `f2MM n` satisfying
`IsAffineSteppedAbove 3 C.program` (existential equivalent factorization with an affine factor):
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_2(C)} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C). $$
Zero extra codimension penalty from degree-`> 3` wires! -/
theorem track23_affine_stepped_above3_beyond_half {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hstep : IsAffineSteppedAbove 3 C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize := by
  have hr0 : IsRankBoundedAbove3 0 C.program := fun g hg hnot => by
    obtain ⟨L₁, L₂, hgate, h1 | h2⟩ := hstep g hg hnot
    · exact ⟨L₁, L₂, hgate, Or.inl (hasSympHalfRankLe_zero_of_isDegLe_one h1)⟩
    · exact ⟨L₁, L₂, hgate, Or.inr (hasSympHalfRankLe_zero_of_isDegLe_one h2)⟩
  simpa using track23_bounded_rank_deg4_beyond_track12 (r := 0) C hcomp hr0

/-- Peeling `IsAffineSteppedAbove 2` down to all-`IsDegLe 2` wires in `≤ degQuotDimOn P 2 V` cuts! -/
private lemma peel_above2_affine_stepped {N m : ℕ} (P : MCProgram N m)
    (hstep : IsAffineSteppedAbove 2 P) :
    ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin N → ZMod 2)),
      degQuotDimOn P 2 V = k →
      ∃ W : Submodule (ZMod 2) (Fin N → ZMod 2), W ≤ V ∧
        finrank (ZMod 2) V - finrank (ZMod 2) W ≤ k ∧
        ∀ i : Fin (N + m), IsDegLe 2 (fun x : W => P.wireZ2 i x.1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro V hk
      by_cases hall : ∀ i : Fin (N + m), IsDegLe 2 (fun x : V => P.wireZ2 i x.1)
      · exact ⟨V, le_refl V, by omega, hall⟩
      · have hex_g : ∃ g : ℕ, ∃ hg : g < m, ¬ IsDegLe 2 (fun x : V => P.wireZ2 ⟨N + g, by omega⟩ x.1) := by
          push Not at hall
          obtain ⟨i, hi⟩ := hall
          by_cases hin : i.1 < N
          · exfalso; apply hi
            have hlin : (fun x : V => P.wireZ2 i x.1) = fun x => (coordLin ⟨i.1, hin⟩).comp V.subtype x := by
              funext x; exact mcProgram_input_wire_eq P ⟨i.1, hin⟩ x.1
            rw [hlin]; exact isDegLe_linear 2 (by omega) _
          · exact ⟨i.1 - N, by omega, by
              have heq : (⟨N + (i.1 - N), by omega⟩ : Fin (N + m)) = i := Fin.ext (by dsimp only; omega)
              rwa [heq]⟩
        classical
        let g₀ : ℕ := Nat.find hex_g
        obtain ⟨hg₀, hnot2_V⟩ := Nat.find_spec hex_g
        have hprev_deg2 : ∀ j : Fin (N + g₀), IsDegLe 2 (fun x : V => P.wireZ2 ⟨j.1, by omega⟩ x.1) := by
          intro j
          by_cases hjn : j.1 < N
          · have hlin : (fun x : V => P.wireZ2 ⟨j.1, by omega⟩ x.1) =
                fun x => (coordLin ⟨j.1, hjn⟩).comp V.subtype x := by
              funext x; exact mcProgram_input_wire_eq P ⟨j.1, hjn⟩ x.1
            rw [hlin]; exact isDegLe_linear 2 (by omega) _
          · by_contra hnot
            have hlt : j.1 - N < g₀ := by omega
            have hmem : ∃ hg : j.1 - N < m, ¬ IsDegLe 2 (fun x : V => P.wireZ2 ⟨N + (j.1 - N), by omega⟩ x.1) :=
              ⟨by omega, by
                have heq : (⟨N + (j.1 - N), by omega⟩ : Fin (N + m)) = ⟨j.1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rwa [heq]⟩
            exact Nat.find_min hex_g hlt hmem
        have hnot2_glob : ¬ IsDegLe 2 (P.wireZ2 ⟨N + g₀, by omega⟩) := fun h2 =>
          hnot2_V (isDegLe_comp_linear V.subtype h2)
        obtain ⟨L₁, L₂, hgate, haff⟩ := hstep g₀ hg₀ hnot2_glob
        have hex_cut : ∃ (K : Submodule (ZMod 2) (Fin N → ZMod 2)) (c : ZMod 2) (L_other : MCAffine (N + g₀)),
            K ≤ V ∧ finrank (ZMod 2) V - finrank (ZMod 2) K ≤ 1 ∧
            ∀ x : K, P.wireZ2 ⟨N + g₀, by omega⟩ x.1 =
              c * (boolToZ2 L_other.const +
                ∑ j : Fin (N + g₀), boolToZ2 (L_other.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) := by
          rcases haff with h1 | h2
          · obtain ⟨K_V, c, hcodimK, hconst⟩ :=
              hasSympHalfRankLe_const_on_codim_le (hasSympHalfRankLe_restrict (hasSympHalfRankLe_zero_of_isDegLe_one h1) V)
            let K : Submodule (ZMod 2) (Fin N → ZMod 2) := K_V.map V.subtype
            refine ⟨K, c, L₂, by rintro _ ⟨z, _, rfl⟩; exact z.2, ?_, fun x => ?_⟩
            · rw [Submodule.finrank_map_subtype_eq]; exact hcodimK
            · rcases x.2 with ⟨z, hz, hzx⟩; have hzx' : z.1 = x.1 := hzx; rw [← hzx', hgate z.1, hconst z hz]
          · obtain ⟨K_V, c, hcodimK, hconst⟩ :=
              hasSympHalfRankLe_const_on_codim_le (hasSympHalfRankLe_restrict (hasSympHalfRankLe_zero_of_isDegLe_one h2) V)
            let K : Submodule (ZMod 2) (Fin N → ZMod 2) := K_V.map V.subtype
            refine ⟨K, c, L₁, by rintro _ ⟨z, _, rfl⟩; exact z.2, ?_, fun x => ?_⟩
            · rw [Submodule.finrank_map_subtype_eq]; exact hcodimK
            · rcases x.2 with ⟨z, hz, hzx⟩; have hzx' : z.1 = x.1 := hzx; rw [← hzx', hgate z.1, hconst z hz, mul_comm]
        obtain ⟨K, c, L_other, hleK, hcodimK, hwg_K⟩ := hex_cut
        let v_op : V → ZMod 2 := fun z =>
          boolToZ2 L_other.const + ∑ j : Fin (N + g₀), boolToZ2 (L_other.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
        have hv_deg2 : IsDegLe 2 v_op :=
          isDegLe_affine_wire_comb P V (boolToZ2 L_other.const) (N + g₀) (by omega)
            (fun j => boolToZ2 (L_other.mask j)) hprev_deg2
        have hdrop2 : degQuotDimOn P 2 K + 1 ≤ degQuotDimOn P 2 V := by
          refine degQuotDimOn_strict_drop_span P 2 hleK
            (fun z : V => P.wireZ2 ⟨N + g₀, by omega⟩ z.1)
            (Submodule.subset_span ⟨⟨N + g₀, by omega⟩, rfl⟩) hnot2_V ?_
          have hfn : (fun x : K => P.wireZ2 ⟨N + g₀, by omega⟩ (Submodule.inclusion hleK x).1) =
              fun x : K => c * v_op (Submodule.inclusion hleK x) := funext fun x => hwg_K x
          rw [hfn]
          exact isDegLe_smul c (isDegLe_comp_linear (Submodule.inclusion hleK) hv_deg2)
        obtain ⟨W, hleW, hcodimW, hallW⟩ := ih (degQuotDimOn P 2 K) (by omega) K rfl
        have hK_le : finrank (ZMod 2) K ≤ finrank (ZMod 2) V := Submodule.finrank_mono hleK
        have hW_le : finrank (ZMod 2) W ≤ finrank (ZMod 2) K := Submodule.finrank_mono hleW
        exact ⟨W, le_trans hleW hleK, by omega, hallW⟩

/-- **Arbitrary-Depth Quadratic Wire Span (`2 * m` Separable Rank):**
If ALL wires of `P : MCProgram N m` are `IsDegLe 2` on a subspace `W`, then even if gates multiply
degree-2 operands together, four-fiber pigeonhole + `light_deg2_polarForm_rank_le_two` guarantees
every wire's `polarForm` on `W` lies in the span of `2 * m` separable products! -/
theorem deg2_all_wires_polarForm_span_two_mul_m {N m : ℕ} (P : MCProgram N m)
    (W : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hdeg2 : ∀ i : Fin (N + m), IsDegLe 2 (fun x : W => P.wireZ2 i x.1)) :
    ∃ (G H : Fin (2 * m) → W → ZMod 2),
      ∀ w : Fin (N + m), ∃ coeff : Fin (2 * m) → ZMod 2,
        ∀ x y : W, polarForm (fun z : W => P.wireZ2 w z.1) x y =
          ∑ r : Fin (2 * m), coeff r * (G r x * H r y) := by
  classical
  set d := finrank (ZMod 2) W
  let eW : W ≃ₗ[ZMod 2] (Fin d → ZMod 2) := (Module.finBasis (ZMod 2) W).equivFun
  have hgate_data : ∀ g : Fin m,
      ∃ (L₁ L₂ : MCAffine (N + g.1)) (a b : ZMod 2) (G_g H_g : Fin 2 → W → ZMod 2),
        (∀ x : Fin N → ZMod 2,
          P.wireZ2 ⟨N + g.1, by omega⟩ x =
            (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
            (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
        (∀ x y : W,
          polarForm (fun z : W =>
            ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
            ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b)) x y =
          ∑ r : Fin 2, G_g r x * H_g r y) := by
    intro g
    obtain ⟨L₁, L₂, hgate⟩ := mcProgram_gate_wire_eq_mul P g.1 g.isLt
    let u : W → ZMod 2 := fun z =>
      boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
    let v : W → ZMod 2 := fun z =>
      boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
    obtain ⟨a, b, hwt⟩ := exists_quarter_weight_fiber (fun t => u (eW.symm t)) (fun t => v (eW.symm t))
    let f : W → ZMod 2 := fun z => (u z + a) * (v z + b)
    have hf_deg2 : IsDegLe 2 f := by
      have hfn : f = fun z : W => P.wireZ2 ⟨N + g.1, by omega⟩ z.1 + b * u z + a * v z + a * b := by
        funext z; dsimp only [f]; rw [hgate z.1]; change (u z + a) * (v z + b) = u z * v z + b * u z + a * v z + a * b; ring
      rw [hfn]
      have hu2 : IsDegLe 2 u := isDegLe_affine_wire_comb P W (boolToZ2 L₁.const) (N + g.1) (by omega)
        (fun j => boolToZ2 (L₁.mask j)) (fun j => hdeg2 ⟨j.1, by omega⟩)
      have hv2 : IsDegLe 2 v := isDegLe_affine_wire_comb P W (boolToZ2 L₂.const) (N + g.1) (by omega)
        (fun j => boolToZ2 (L₂.mask j)) (fun j => hdeg2 ⟨j.1, by omega⟩)
      exact isDegLe_add (isDegLe_add (isDegLe_add (hdeg2 ⟨N + g.1, by omega⟩)
        (isDegLe_smul b hu2)) (isDegLe_smul a hv2)) (isDegLe_const 2 (a * b))
    have hf'_deg2 : IsDegLe 2 (fun t => (u (eW.symm t) + a) * (v (eW.symm t) + b)) :=
      isDegLe_comp_linear eW.symm.toLinearMap hf_deg2
    obtain ⟨G2, H2, hGH2⟩ := light_deg2_polarForm_rank_le_two hf'_deg2 hwt
    refine ⟨L₁, L₂, a, b, fun r z => G2 r (eW z), fun r z => H2 r (eW z), hgate, fun x y => ?_⟩
    have hfac : ∀ z : W, f z = (u (eW.symm (eW z)) + a) * (v (eW.symm (eW z)) + b) := fun z => by
      dsimp only [f]; rw [eW.symm_apply_apply]
    have hpf : polarForm f x y = polarForm (fun t => (u (eW.symm t) + a) * (v (eW.symm t) + b)) (eW x) (eW y) := by
      simp only [polarForm, hfac, map_add, map_zero]
    change polarForm f x y = _
    rw [hpf, hGH2 (eW x) (eW y)]
  choose L₁ L₂ a b Gg Hg hgate hpf using hgate_data
  let eIdx : Fin 2 × Fin m ≃ Fin (2 * m) := finProdFinEquiv
  let G : Fin (2 * m) → W → ZMod 2 := fun r => Gg (eIdx.symm r).2 (eIdx.symm r).1
  let H : Fin (2 * m) → W → ZMod 2 := fun r => Hg (eIdx.symm r).2 (eIdx.symm r).1
  refine ⟨G, H, ?_⟩
  have hwire_span : ∀ idx : ℕ, (hidx : idx < N + m) →
      ∃ coeff : Fin (2 * m) → ZMod 2,
        ∀ x y : W, polarForm (fun z : W => P.wireZ2 ⟨idx, hidx⟩ z.1) x y =
          ∑ r : Fin (2 * m), coeff r * (G r x * H r y) := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih_w =>
        intro hidx
        by_cases hin : idx < N
        · refine ⟨fun _ => 0, fun x y => ?_⟩
          have hlin : (fun z : W => P.wireZ2 ⟨idx, hidx⟩ z.1) =
              fun z => (coordLin ⟨idx, hin⟩).comp W.subtype z := by
            funext z; exact mcProgram_input_wire_eq P ⟨idx, hin⟩ z.1
          rw [hlin, polarForm_linear]; simp
        · let g : Fin m := ⟨idx - N, by omega⟩
          have hg_eq : N + g.1 = idx := by dsimp only [g]; omega
          have hprev : ∀ j : Fin (N + g.1), ∃ c : Fin (2 * m) → ZMod 2,
              ∀ x y : W, polarForm (fun z : W => P.wireZ2 ⟨j.1, by omega⟩ z.1) x y =
                ∑ r : Fin (2 * m), c r * (G r x * H r y) := fun j =>
            ih_w j.1 (by omega) (by omega)
          choose cprev hcprev using hprev
          let c_u : Fin (2 * m) → ZMod 2 := fun r =>
            ∑ j : Fin (N + g.1), boolToZ2 ((L₁ g).mask j) * cprev j r
          let c_v : Fin (2 * m) → ZMod 2 := fun r =>
            ∑ j : Fin (N + g.1), boolToZ2 ((L₂ g).mask j) * cprev j r
          let c_f : Fin (2 * m) → ZMod 2 := fun r => if (eIdx.symm r).2 = g then 1 else 0
          let coeff : Fin (2 * m) → ZMod 2 := fun r => c_f r + b g * c_u r + a g * c_v r
          refine ⟨coeff, fun x y => ?_⟩
          let u_g : W → ZMod 2 := fun z =>
            boolToZ2 (L₁ g).const + ∑ j : Fin (N + g.1), boolToZ2 ((L₁ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
          let v_g : W → ZMod 2 := fun z =>
            boolToZ2 (L₂ g).const + ∑ j : Fin (N + g.1), boolToZ2 ((L₂ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
          let f_g : W → ZMod 2 := fun z => (u_g z + a g) * (v_g z + b g)
          have hpf_u : polarForm u_g x y = ∑ r : Fin (2 * m), c_u r * (G r x * H r y) := by
            have hsp : u_g = (fun _ : W => boolToZ2 (L₁ g).const) +
                (fun z : W => ∑ j : Fin (N + g.1), boolToZ2 ((L₁ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := rfl
            rw [hsp, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
            calc ∑ j : Fin (N + g.1),
                    polarForm (fun z : W => boolToZ2 ((L₁ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) x y
                = ∑ j : Fin (N + g.1),
                    boolToZ2 ((L₁ g).mask j) * ∑ r : Fin (2 * m), cprev j r * (G r x * H r y) :=
                  Finset.sum_congr rfl fun j _ => by rw [polarForm_smul_fn, hcprev j x y]
              _ = ∑ r : Fin (2 * m), c_u r * (G r x * H r y) := by
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun r _ => ?_
                  dsimp only [c_u]; rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j _ => by ring
          have hpf_v : polarForm v_g x y = ∑ r : Fin (2 * m), c_v r * (G r x * H r y) := by
            have hsp : v_g = (fun _ : W => boolToZ2 (L₂ g).const) +
                (fun z : W => ∑ j : Fin (N + g.1), boolToZ2 ((L₂ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := rfl
            rw [hsp, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
            calc ∑ j : Fin (N + g.1),
                    polarForm (fun z : W => boolToZ2 ((L₂ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) x y
                = ∑ j : Fin (N + g.1),
                    boolToZ2 ((L₂ g).mask j) * ∑ r : Fin (2 * m), cprev j r * (G r x * H r y) :=
                  Finset.sum_congr rfl fun j _ => by rw [polarForm_smul_fn, hcprev j x y]
              _ = ∑ r : Fin (2 * m), c_v r * (G r x * H r y) := by
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun r _ => ?_
                  dsimp only [c_v]; rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j _ => by ring
          have hpf_f : polarForm f_g x y = ∑ r : Fin (2 * m), c_f r * (G r x * H r y) := by
            rw [hpf g x y, ← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
            symm
            calc ∑ q : Fin 2, ∑ g' : Fin m,
                    c_f (eIdx (q, g')) * (G (eIdx (q, g')) x * H (eIdx (q, g')) y)
                = ∑ q : Fin 2, ∑ g' : Fin m,
                    (if g' = g then (1 : ZMod 2) else 0) * (Gg g' q x * Hg g' q y) := by
                  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun g' _ => ?_
                  simp [c_f, G, H]
              _ = ∑ q : Fin 2, Gg g q x * Hg g q y := by
                  refine Finset.sum_congr rfl fun q _ => ?_
                  have : ∀ g' : Fin m, (if g' = g then (1 : ZMod 2) else 0) * (Gg g' q x * Hg g' q y) =
                      if g' = g then Gg g' q x * Hg g' q y else 0 := fun g' => by split_ifs <;> simp
                  simp_rw [this]; simp
          have hw_eq : (fun z : W => P.wireZ2 ⟨idx, hidx⟩ z.1) =
              fun z : W => f_g z + b g * u_g z + a g * v_g z + a g * b g := by
            funext z
            have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g.1, by omega⟩ := Fin.ext hg_eq.symm
            rw [hidx_eq, hgate g z.1]
            dsimp only [f_g, u_g, v_g]
            have hmul : (u_g z + a g) * (v_g z + b g) =
                u_g z * v_g z + b g * u_g z + a g * v_g z + a g * b g := by ring
            rw [hmul]
            calc u_g z * v_g z
                = u_g z * v_g z + (b g * u_g z + b g * u_g z) + (a g * v_g z + a g * v_g z) +
                  (a g * b g + a g * b g) := by simp [zmod2_add_self]
              _ = u_g z * v_g z + b g * u_g z + a g * v_g z + a g * b g + b g * u_g z + a g * v_g z + a g * b g := by ring
          rw [hw_eq]
          have hsp1 : (fun z : W => f_g z + b g * u_g z + a g * v_g z + a g * b g) =
              ((f_g + fun z => b g * u_g z) + fun z => a g * v_g z) + fun _ => a g * b g := rfl
          rw [hsp1, polarForm_add_fn, polarForm_const, add_zero, polarForm_add_fn, polarForm_add_fn,
            polarForm_smul_fn, polarForm_smul_fn, hpf_f, hpf_u, hpf_v]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by dsimp only [coeff]; ring
  exact fun w => hwire_span w.1 w.2

/-- **`[FACTOR-2 UPPER BOUND — ARBITRARY-DEPTH IsAffineSteppedAbove 2]`:**
For EVERY `n : ℕ` and EVERY arbitrary-depth `MCCircuit C` computing `f2MM n` satisfying
`IsAffineSteppedAbove 2 C.program` (every wire exceeding degree 2 admits an equivalent factorization
through earlier wires with an affine factor):
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_2(C)} \rfloor}\right) \;\le\; 2 \cdot \mathrm{mcSize}(C). $$
Combines 1-cut peeling to `IsDegLe 2` with the arbitrary-depth `light_deg2_polarForm_rank_le_two`
four-fiber bound (zero depth-1 restriction; proves a factor-`2` upper bound matching Track 19's
degree-2 rank multiplier, not optimality of the constant `2` for `MM` circuits). -/
theorem track23_affine_stepped_above2_sharp {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hstep : IsAffineSteppedAbove 2 C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 2 * C.mcSize := by
  obtain ⟨W, _, hcodimW, hall2⟩ :=
    peel_above2_affine_stepped C.program hstep (degQuotDim C.program 2) ⊤ rfl
  rw [finrank_top, Module.finrank_fin_fun] at hcodimW
  obtain ⟨G, H, hspan⟩ := deg2_all_wires_polarForm_span_two_mul_m C.program W hall2
  exact separable_polarForm_span_tensor_rank_le C hcomp W hcodimW G H hspan

end UnboundedDegreeAndDeg4

end RhoFloor.Frontier.Track23
