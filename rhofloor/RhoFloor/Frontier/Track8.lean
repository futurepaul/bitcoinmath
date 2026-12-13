module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic

/-!
# Track 8: Erase Cubic Wires and Keep a Smaller Multiplier
  (Degree-3 `MM_n` Restriction Proof & Guitar-Harmonics Degree-4 Wall)

Self-contained Lean 4 formalization importing only Mathlib4
(zero `sorry`, zero custom `axiom`, zero `native_decide`;
axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`).

## Contents
1. **Section 1 — Core Circuit Model, Iterated Discrete Derivatives `IsDegLe d`, & Tensor Rank**
2. **Section 2 — [ADVANCE B] Standalone Matrix Multiplication Extraction Under `h` Linear Constraints**
3. **Section 3 — [ADVANCE A] Purely Linear Symplectic Basis, Two-Cut Cubic Erasure, & Sharpness**
4. **Section 4 — [MAIN THEOREM] Degree-2 Light-Fiber Bridge, Pullback Circuit, & `R_{𝔽₂}(MM_k) ≤ 2m`**
5. **Section 5 — [GUITAR HARMONICS] Multi-Level Peeling Theorem & Exact Sharp Degree-4 Wall**
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track8

open scoped BigOperators Matrix

/-! ## Section 1: Core Definitions, `MCProgram`, `f2MM`, `IsDegLe`, & `f2MMTensorRank` -/

/-! ### 1.1 Basic `ZMod 2`, `Bool`, and `ceilSqrt` Bridges -/

/-- Map a Boolean bit to `𝔽₂`. -/
def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Map an element of `𝔽₂` to `Bool`. -/
def z2ToBool (z : ZMod 2) : Bool := decide (z = 1)

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

lemma zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, zmod2_neg_eq]

lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · exact absurd rfl hx
  · rfl

lemma boolToZ2_z2ToBool (z : ZMod 2) : boolToZ2 (z2ToBool z) = z := by
  fin_cases z <;> rfl

lemma z2ToBool_boolToZ2 (b : Bool) : z2ToBool (boolToZ2 b) = b := by
  cases b <;> rfl

lemma boolToZ2_and (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by
  cases a <;> cases b <;> rfl

lemma boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> rfl

lemma z2ToBool_eq_iff (a b : ZMod 2) : z2ToBool a = z2ToBool b ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

lemma zmod2_vec_add_self {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (x : E) :
    x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := by rw [← add_smul]
    _ = 0 := by rw [zmod2_one_add_one, zero_smul]

/-- Ceiling integer square root `⌈√h⌉`, exact for all `h : ℕ`. -/
def ceilSqrt (h : ℕ) : ℕ :=
  if h = 0 then 0 else Nat.sqrt (h - 1) + 1

lemma ceilSqrt_zero : ceilSqrt 0 = 0 := rfl

lemma le_ceilSqrt_sq (h : ℕ) : h ≤ ceilSqrt h * ceilSqrt h := by
  unfold ceilSqrt
  split_ifs with h0
  · subst h0; simp
  · have h1 : h - 1 < (Nat.sqrt (h - 1) + 1) * (Nat.sqrt (h - 1) + 1) :=
      Nat.lt_succ_sqrt (h - 1)
    omega

lemma ceilSqrt_le_iff {h ℓ : ℕ} : ceilSqrt h ≤ ℓ ↔ h ≤ ℓ * ℓ := by
  constructor
  · intro hle
    exact le_trans (le_ceilSqrt_sq h) (Nat.mul_le_mul hle hle)
  · intro hsq
    unfold ceilSqrt
    split_ifs with h0
    · exact Nat.zero_le _
    · have hlt : h - 1 < ℓ * ℓ := by omega
      have hsqlt : Nat.sqrt (h - 1) < ℓ := by
        by_contra hge
        push Not at hge
        have h1 : ℓ * ℓ ≤ Nat.sqrt (h - 1) * Nat.sqrt (h - 1) := Nat.mul_le_mul hge hge
        have h2 : Nat.sqrt (h - 1) * Nat.sqrt (h - 1) ≤ h - 1 := Nat.sqrt_le (h - 1)
        omega
      omega

lemma ceilSqrt_mono {h₁ h₂ : ℕ} (h : h₁ ≤ h₂) : ceilSqrt h₁ ≤ ceilSqrt h₂ :=
  ceilSqrt_le_iff.mpr (le_trans h (le_ceilSqrt_sq h₂))

/-! ### 1.2 Multiplicative Complexity Circuit Model (aligned with `Track3Bridge` / `MulMCAllN`) -/

/-- Affine Boolean forms have free wiring in the multiplicative complexity model. -/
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

/-- The `i`-th wire of `P` viewed as a function `(Fin n → 𝔽₂) → 𝔽₂`. -/
def MCProgram.wireZ2 {n g : ℕ} (P : MCProgram n g) (i : Fin (n + g))
    (x : Fin n → ZMod 2) : ZMod 2 :=
  boolToZ2 (P.allWires (fun j => z2ToBool (x j)) i)

def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.outputs j).eval (C.program.allWires x)

def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

/-- Binary matrix multiplication `F2MM_{p,k,q}` (row-major inputs and outputs). -/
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

/-- Square `n × n` binary matrix multiplication `F2MM_n`. -/
abbrev f2MM (n : ℕ) : (Fin (n * n + n * n) → Bool) → Fin (n * n) → Bool := f2MMRect n n n

lemma foldl_xor_eq_sum {k : ℕ} (g : Fin k → Bool) :
    ∀ (l : List (Fin k)) (init : Bool),
      boolToZ2 (l.foldl (fun acc r => xor acc (g r)) init) =
        boolToZ2 init + (l.map fun r => boolToZ2 (g r)).sum := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, boolToZ2_xor, add_assoc]

lemma list_finRange_map_sum {k : ℕ} (h : Fin k → ZMod 2) :
    ((List.finRange k).map h).sum = ∑ r : Fin k, h r := by
  rw [← Fin.sum_univ_def]

/-- Row-major equivalence `Fin n × Fin n ≃ Fin (n * n)` sending `(i, j) ↦ i * n + j`. -/
def matIdxEquiv (n : ℕ) : Fin n × Fin n ≃ Fin (n * n) :=
  finProdFinEquiv

/-- Row-major index `(i, j) ↦ i * n + j` in `Fin (n * n)`. -/
def matIdx {n : ℕ} (i j : Fin n) : Fin (n * n) := matIdxEquiv n (i, j)

lemma matIdx_val {n : ℕ} (i j : Fin n) : (matIdx i j).1 = i.1 * n + j.1 := by
  simp [matIdx, matIdxEquiv, finProdFinEquiv]
  ring

lemma matIdx_inj {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n} (h : matIdx i₁ j₁ = matIdx i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have h' := (matIdxEquiv n).injective h
  exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩

lemma boolToZ2_f2MM_eq_sum (n : ℕ) (x : Fin (n * n + n * n) → ZMod 2) (i j : Fin n) :
    boolToZ2 (f2MM n (fun k => z2ToBool (x k)) (matIdx i j)) =
      ∑ r : Fin n,
        x (Fin.castAdd (n * n) (matIdx i r)) * x (Fin.natAdd (n * n) (matIdx r j)) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold f2MM f2MMRect
  simp only [hn, ↓reduceDIte]
  have hdiv : (i.1 * n + j.1) / n = i.1 := by
    rw [mul_comm i.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (i.1 * n + j.1) % n = j.1 := by
    rw [mul_comm i.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  rw [foldl_xor_eq_sum]
  have hf0 : boolToZ2 false = 0 := rfl
  rw [hf0, zero_add, list_finRange_map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [boolToZ2_and, boolToZ2_z2ToBool, boolToZ2_z2ToBool]
  congr 2
  · apply Fin.ext; simp only [Fin.val_castAdd, matIdx_val, hdiv]
  · apply Fin.ext; simp only [Fin.val_natAdd, matIdx_val, hmod]

/-- Flatten a matrix to `Fin (n * n) → 𝔽₂` via `matIdxEquiv n`. -/
def matFlattenEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod 2) ≃ₗ[ZMod 2] (Fin (n * n) → ZMod 2) where
  toFun A idx := let p := (matIdxEquiv n).symm idx; A p.1 p.2
  invFun v i j := v (matIdx i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by
    ext i j
    simp [matIdx]
  right_inv v := by
    funext idx
    simp [matIdx]

/-- Linear equivalence packing `(A, B)` into `Fin (n * n + n * n) → 𝔽₂`. -/
def packMatPair (n : ℕ) :
    (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) ≃ₗ[ZMod 2]
      (Fin (n * n + n * n) → ZMod 2) where
  toFun p idx :=
    match finSumFinEquiv.symm idx with
    | Sum.inl k => matFlattenEquiv n p.1 k
    | Sum.inr k => matFlattenEquiv n p.2 k
  invFun x :=
    ((matFlattenEquiv n).symm (fun k => x (Fin.castAdd (n * n) k)),
     (matFlattenEquiv n).symm (fun k => x (Fin.natAdd (n * n) k)))
  map_add' p q := by
    funext idx
    simp only [Pi.add_apply]
    cases finSumFinEquiv.symm idx <;> simp [map_add]
  map_smul' c p := by
    funext idx
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    cases finSumFinEquiv.symm idx <;> simp [map_smul]
  left_inv p := by
    rcases p with ⟨A, B⟩
    have hL : ∀ k : Fin (n * n),
        finSumFinEquiv.symm (Fin.castAdd (n * n) k) = Sum.inl k := fun k => by
      rw [← finSumFinEquiv_apply_left (m := n * n) (n := n * n), Equiv.symm_apply_apply]
    have hR : ∀ k : Fin (n * n),
        finSumFinEquiv.symm (Fin.natAdd (n * n) k) = Sum.inr k := fun k => by
      rw [← finSumFinEquiv_apply_right (m := n * n) (n := n * n), Equiv.symm_apply_apply]
    apply Prod.ext
    · ext i j
      change (match finSumFinEquiv.symm (Fin.castAdd (n * n) (matIdx i j)) with
        | Sum.inl k => matFlattenEquiv n A k
        | Sum.inr k => matFlattenEquiv n B k) = A i j
      rw [hL]
      exact congrFun (congrFun ((matFlattenEquiv n).left_inv A) i) j
    · ext i j
      change (match finSumFinEquiv.symm (Fin.natAdd (n * n) (matIdx i j)) with
        | Sum.inl k => matFlattenEquiv n A k
        | Sum.inr k => matFlattenEquiv n B k) = B i j
      rw [hR]
      exact congrFun (congrFun ((matFlattenEquiv n).left_inv B) i) j
  right_inv x := by
    funext idx
    cases h : finSumFinEquiv.symm idx with
    | inl k =>
        have hidx : idx = Fin.castAdd (n * n) k := by
          have h1 := congrArg finSumFinEquiv h
          rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left] at h1
          exact h1
        rw [hidx]
        have hL : finSumFinEquiv.symm (Fin.castAdd (n * n) k) = Sum.inl k := by
          rw [← finSumFinEquiv_apply_left (m := n * n) (n := n * n), Equiv.symm_apply_apply]
        change (match finSumFinEquiv.symm (Fin.castAdd (n * n) k) with
          | Sum.inl k => matFlattenEquiv n ((matFlattenEquiv n).symm (fun r => x (Fin.castAdd (n * n) r))) k
          | Sum.inr k => matFlattenEquiv n ((matFlattenEquiv n).symm (fun r => x (Fin.natAdd (n * n) r))) k) =
          x (Fin.castAdd (n * n) k)
        rw [hL, LinearEquiv.apply_symm_apply]
    | inr k =>
        have hidx : idx = Fin.natAdd (n * n) k := by
          have h1 := congrArg finSumFinEquiv h
          rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right] at h1
          exact h1
        rw [hidx]
        have hR : finSumFinEquiv.symm (Fin.natAdd (n * n) k) = Sum.inr k := by
          rw [← finSumFinEquiv_apply_right (m := n * n) (n := n * n), Equiv.symm_apply_apply]
        change (match finSumFinEquiv.symm (Fin.natAdd (n * n) k) with
          | Sum.inl k => matFlattenEquiv n ((matFlattenEquiv n).symm (fun r => x (Fin.castAdd (n * n) r))) k
          | Sum.inr k => matFlattenEquiv n ((matFlattenEquiv n).symm (fun r => x (Fin.natAdd (n * n) r))) k) =
          x (Fin.natAdd (n * n) k)
        rw [hR]
        exact congrFun ((matFlattenEquiv n).apply_symm_apply (fun r => x (Fin.natAdd (n * n) r))) k

lemma packMatPair_castAdd {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    packMatPair n (A, B) (Fin.castAdd (n * n) (matIdx i j)) = A i j := by
  have hL : finSumFinEquiv.symm (Fin.castAdd (n * n) (matIdx i j)) = Sum.inl (matIdx i j) := by
    rw [← finSumFinEquiv_apply_left (m := n * n) (n := n * n), Equiv.symm_apply_apply]
  change (match finSumFinEquiv.symm (Fin.castAdd (n * n) (matIdx i j)) with
    | Sum.inl k => matFlattenEquiv n A k
    | Sum.inr k => matFlattenEquiv n B k) = A i j
  rw [hL]
  exact congrFun (congrFun ((matFlattenEquiv n).left_inv A) i) j

lemma packMatPair_natAdd {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    packMatPair n (A, B) (Fin.natAdd (n * n) (matIdx i j)) = B i j := by
  have hR : finSumFinEquiv.symm (Fin.natAdd (n * n) (matIdx i j)) = Sum.inr (matIdx i j) := by
    rw [← finSumFinEquiv_apply_right (m := n * n) (n := n * n), Equiv.symm_apply_apply]
  change (match finSumFinEquiv.symm (Fin.natAdd (n * n) (matIdx i j)) with
    | Sum.inl k => matFlattenEquiv n A k
    | Sum.inr k => matFlattenEquiv n B k) = B i j
  rw [hR]
  exact congrFun (congrFun ((matFlattenEquiv n).left_inv B) i) j

lemma boolToZ2_f2MM_packMatPair {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    boolToZ2 (f2MM n (fun k => z2ToBool (packMatPair n (A, B) k)) (matIdx i j)) = (A * B) i j := by
  rw [boolToZ2_f2MM_eq_sum]
  simp only [packMatPair_castAdd, packMatPair_natAdd, Matrix.mul_apply]

/-! ### 1.3 Formal Bilinear Tensor Rank `R_{𝔽₂}(⟨n, n, n⟩)` -/

/-- A formal bilinear tensor decomposition of `⟨n, n, n⟩` over `𝔽₂` of rank `R`. -/
structure F2MMBilinearDecomp (n R : ℕ) : Type where
  U : Fin R → Matrix (Fin n) (Fin n) (ZMod 2)
  V : Fin R → Matrix (Fin n) (Fin n) (ZMod 2)
  W : Fin R → Matrix (Fin n) (Fin n) (ZMod 2)
  spec : ∀ i j a b c d : Fin n,
    ∑ t : Fin R, U t a b * V t c d * W t i j =
      if i = a ∧ b = c ∧ d = j then 1 else 0

/-- Formal bilinear tensor rank `R_{𝔽₂}(⟨n, n, n⟩)` of `n × n` matrix multiplication over `𝔽₂`. -/
noncomputable def f2MMTensorRank (n : ℕ) : ℕ :=
  sInf { R : ℕ | Nonempty (F2MMBilinearDecomp n R) }

lemma f2MMTensorRank_le_of_decomp {n R : ℕ} (D : F2MMBilinearDecomp n R) :
    f2MMTensorRank n ≤ R :=
  Nat.sInf_le ⟨D⟩

/-- Standard schoolbook bilinear decomposition of `⟨n, n, n⟩` of rank `n^3` (certifying nonemptiness). -/
def f2MMBilinearDecomp_schoolbook (n : ℕ) : F2MMBilinearDecomp n (n * n * n) :=
  let e : Fin (n * n * n) ≃ Fin n × Fin n × Fin n :=
    (finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin n)))).trans
      (Equiv.prodAssoc (Fin n) (Fin n) (Fin n))
  { U := fun t a b => if a = (e t).1 ∧ b = (e t).2.1 then 1 else 0
    V := fun t c d => if c = (e t).2.1 ∧ d = (e t).2.2 then 1 else 0
    W := fun t i j => if i = (e t).1 ∧ j = (e t).2.2 then 1 else 0
    spec := fun i j a b c d => by
      by_cases h : i = a ∧ b = c ∧ d = j
      · rcases h with ⟨rfl, rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single (e.symm (i, b, d))]
        · simp
        · intro t _ ht
          have hne : e t ≠ (i, b, d) := fun heq => ht (by rw [← heq, Equiv.symm_apply_apply])
          by_cases h1 : i = (e t).1 ∧ b = (e t).2.1
          · by_cases h2 : b = (e t).2.1 ∧ d = (e t).2.2
            · exact absurd (Prod.ext h1.1.symm (Prod.ext h1.2.symm h2.2.symm)) hne
            · simp [h2]
          · simp [h1]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases h1 : a = (e t).1 ∧ b = (e t).2.1
        · by_cases h2 : c = (e t).2.1 ∧ d = (e t).2.2
          · by_cases h3 : i = (e t).1 ∧ j = (e t).2.2
            · exact absurd ⟨h3.1.trans h1.1.symm, h1.2.trans h2.1.symm, h2.2.trans h3.2.symm⟩ h
            · simp [h3]
          · simp [h2]
        · simp [h1] }

/-- **Monotonicity of `f2MMTensorRank`:** if `k₁ ≤ k₂`, then `R_{𝔽₂}(MM_{k₁}) ≤ R_{𝔽₂}(MM_{k₂})`. -/
theorem f2MMTensorRank_mono {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    f2MMTensorRank k₁ ≤ f2MMTensorRank k₂ := by
  have hne : { R : ℕ | Nonempty (F2MMBilinearDecomp k₂ R) }.Nonempty :=
    ⟨k₂ * k₂ * k₂, ⟨f2MMBilinearDecomp_schoolbook k₂⟩⟩
  have hmem : Nonempty (F2MMBilinearDecomp k₂ (f2MMTensorRank k₂)) := Nat.sInf_mem hne
  rcases hmem with ⟨D⟩
  let D' : F2MMBilinearDecomp k₁ (f2MMTensorRank k₂) :=
    { U := fun t a b => D.U t (Fin.castLE hle a) (Fin.castLE hle b)
      V := fun t c d => D.V t (Fin.castLE hle c) (Fin.castLE hle d)
      W := fun t i j => D.W t (Fin.castLE hle i) (Fin.castLE hle j)
      spec := fun i j a b c d => by
        have hspec := D.spec (Fin.castLE hle i) (Fin.castLE hle j)
          (Fin.castLE hle a) (Fin.castLE hle b) (Fin.castLE hle c) (Fin.castLE hle d)
        rw [hspec]
        by_cases h : i = a ∧ b = c ∧ d = j <;> simp [h, Fin.castLE_inj] }
  exact f2MMTensorRank_le_of_decomp D'

/-! ### 1.4 Iterated Discrete Derivatives, `IsDegLe d`, and `polarForm` -/

/-- Discrete directional derivative over `𝔽₂`. -/
def f2Deriv {E : Type*} [AddCommGroup E] (a : E) (f : E → ZMod 2) : E → ZMod 2 :=
  fun x => f (x + a) + f x

/-- Iterated discrete derivative along a tuple of `k` directions. -/
def f2DerivIter {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ}, (Fin k → E) → (E → ZMod 2) → (E → ZMod 2)
  | 0, _, f => f
  | _ + 1, v, f => f2Deriv (v 0) (f2DerivIter (Fin.tail v) f)

/-- Semantic Boolean degree `≤ d`: all `(d + 1)`-th discrete derivatives vanish. -/
def IsDegLe {E : Type*} [AddCommGroup E] (d : ℕ) (f : E → ZMod 2) : Prop :=
  ∀ v : Fin (d + 1) → E, f2DerivIter v f = 0

/-- Every wire of an `MCProgram` has semantic Boolean degree `≤ d`. -/
def IsDegLeProgram {n g : ℕ} (d : ℕ) (P : MCProgram n g) : Prop :=
  ∀ i : Fin (n + g), IsDegLe d (P.wireZ2 i)

/-- Alternating bilinear polar form of `f : E → 𝔽₂`. -/
def polarForm {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x y : E) : ZMod 2 :=
  f (x + y) + f x + f y + f 0

/-- Symplectic polar matrix of `f : (Fin N → 𝔽₂) → 𝔽₂`. -/
def polarMatrix {N : ℕ} (f : (Fin N → ZMod 2) → ZMod 2) : Matrix (Fin N) (Fin N) (ZMod 2) :=
  fun i j => polarForm f (Pi.single i 1) (Pi.single j 1)

lemma f2Deriv_zero {E : Type*} [AddCommGroup E] (a : E) :
    f2Deriv a (0 : E → ZMod 2) = 0 := by
  funext x; simp [f2Deriv]

lemma f2Deriv_const {E : Type*} [AddCommGroup E] (a : E) (c : ZMod 2) :
    f2Deriv a (fun _ : E => c) = 0 := by
  funext x; exact zmod2_add_self c

lemma f2Deriv_add {E : Type*} [AddCommGroup E] (a : E) (f g : E → ZMod 2) :
    f2Deriv a (f + g) = f2Deriv a f + f2Deriv a g := by
  funext x; simp only [f2Deriv, Pi.add_apply]; ring

lemma f2Deriv_smul {E : Type*} [AddCommGroup E] (a : E) (c : ZMod 2) (f : E → ZMod 2) :
    f2Deriv a (fun x => c * f x) = fun x => c * f2Deriv a f x := by
  funext x; simp only [f2Deriv]; ring

lemma f2Deriv_comm {E : Type*} [AddCommGroup E] (a b : E) (f : E → ZMod 2) :
    f2Deriv a (f2Deriv b f) = f2Deriv b (f2Deriv a f) := by
  funext x
  simp only [f2Deriv]
  have h : x + a + b = x + b + a := by abel
  rw [h]
  ring

lemma f2Deriv_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (a : E) (L : E →ₗ[ZMod 2] ZMod 2) :
    f2Deriv a L = fun _ => L a := by
  funext x
  simp only [f2Deriv, map_add]
  calc L x + L a + L x = (L x + L x) + L a := by ring
    _ = L a := by rw [zmod2_add_self, zero_add]

lemma f2Deriv_comp_affine {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E']
    (Φ : E' →ₗ[ZMod 2] E) (s : E) (a : E') (f : E → ZMod 2) :
    f2Deriv a (fun x => f (Φ x + s)) = fun x => f2Deriv (Φ a) f (Φ x + s) := by
  funext x; simp only [f2Deriv, map_add]; congr 2; abel

lemma f2Deriv_mul {E : Type*} [AddCommGroup E] (a : E) (f g : E → ZMod 2) :
    f2Deriv a (fun x => f x * g x) =
      (fun x => f (x + a) * f2Deriv a g x) + (fun x => f2Deriv a f x * g x) := by
  funext x
  simp only [f2Deriv, Pi.add_apply]
  calc f (x + a) * g (x + a) + f x * g x
      = f (x + a) * g (x + a) + (f (x + a) * g x + f (x + a) * g x) + f x * g x := by
          rw [zmod2_add_self, add_zero]
    _ = f (x + a) * (g (x + a) + g x) + (f (x + a) + f x) * g x := by ring

lemma f2DerivIter_zero {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ} (v : Fin k → E), f2DerivIter v (0 : E → ZMod 2) = 0
  | 0, _ => rfl
  | _ + 1, v => by simp only [f2DerivIter, f2DerivIter_zero (Fin.tail v), f2Deriv_zero]

lemma f2DerivIter_add {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ} (v : Fin k → E) (f g : E → ZMod 2),
      f2DerivIter v (f + g) = f2DerivIter v f + f2DerivIter v g
  | 0, _, _, _ => rfl
  | _ + 1, v, f, g => by
      simp only [f2DerivIter, f2DerivIter_add (Fin.tail v) f g, f2Deriv_add]

lemma f2DerivIter_smul {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ} (v : Fin k → E) (c : ZMod 2) (f : E → ZMod 2),
      f2DerivIter v (fun x => c * f x) = fun x => c * f2DerivIter v f x
  | 0, _, _, _ => rfl
  | _ + 1, v, c, f => by
      simp only [f2DerivIter, f2DerivIter_smul (Fin.tail v) c f, f2Deriv_smul]

lemma f2Deriv_f2DerivIter_comm {E : Type*} [AddCommGroup E] (a : E) :
    ∀ {k : ℕ} (v : Fin k → E) (f : E → ZMod 2),
      f2Deriv a (f2DerivIter v f) = f2DerivIter v (f2Deriv a f)
  | 0, _, _ => rfl
  | _ + 1, v, f => by
      simp only [f2DerivIter]
      rw [f2Deriv_comm, f2Deriv_f2DerivIter_comm a (Fin.tail v) f]

lemma f2DerivIter_comp_affine {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E']
    (Φ : E' →ₗ[ZMod 2] E) (s : E) :
    ∀ {k : ℕ} (v : Fin k → E') (f : E → ZMod 2),
      f2DerivIter v (fun x => f (Φ x + s)) =
        fun x => f2DerivIter (fun i => Φ (v i)) f (Φ x + s)
  | 0, _, _ => rfl
  | _ + 1, v, f => by
      simp only [f2DerivIter]
      rw [f2DerivIter_comp_affine Φ s (Fin.tail v) f, f2Deriv_comp_affine]
      rfl

lemma f2DerivIter_comp_linear {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E']
    (Φ : E' →ₗ[ZMod 2] E) {k : ℕ} (v : Fin k → E') (f : E → ZMod 2) :
    f2DerivIter v (fun x => f (Φ x)) = fun x => f2DerivIter (fun i => Φ (v i)) f (Φ x) := by
  simpa using f2DerivIter_comp_affine Φ 0 v f

lemma isDegLe_succ_iff {E : Type*} [AddCommGroup E] {d : ℕ} {f : E → ZMod 2} :
    IsDegLe (d + 1) f ↔ ∀ a : E, IsDegLe d (f2Deriv a f) := by
  constructor
  · intro hf a w
    rw [← f2Deriv_f2DerivIter_comm]
    have h := hf (Fin.cons a w)
    simpa [f2DerivIter] using h
  · intro hf v
    change f2Deriv (v 0) (f2DerivIter (Fin.tail v) f) = 0
    rw [f2Deriv_f2DerivIter_comm]
    exact hf (v 0) (Fin.tail v)

lemma isDegLe_zero_of_const {E : Type*} [AddCommGroup E] (c : ZMod 2) :
    IsDegLe 0 (fun _ : E => c) := by
  intro v; exact f2Deriv_const (v 0) c

lemma isDegLe_succ {E : Type*} [AddCommGroup E] {d : ℕ} {f : E → ZMod 2}
    (hf : IsDegLe d f) : IsDegLe (d + 1) f := by
  intro v
  change f2Deriv (v 0) (f2DerivIter (Fin.tail v) f) = 0
  rw [hf (Fin.tail v), f2Deriv_zero]

lemma isDegLe_mono {E : Type*} [AddCommGroup E] {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    {f : E → ZMod 2} (hf : IsDegLe d₁ f) : IsDegLe d₂ f := by
  induction hle with
  | refl => exact hf
  | step _ ih => exact isDegLe_succ ih

lemma isDegLe_const {E : Type*} [AddCommGroup E] (d : ℕ) (c : ZMod 2) :
    IsDegLe d (fun _ : E => c) :=
  isDegLe_mono (Nat.zero_le d) (isDegLe_zero_of_const c)

lemma isDegLe_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (d : ℕ) (hd : 1 ≤ d) (L : E →ₗ[ZMod 2] ZMod 2) :
    IsDegLe d L := by
  refine isDegLe_mono hd ?_
  intro v
  simp only [f2DerivIter, f2Deriv_linear, f2Deriv_const]

lemma isDegLe_add {E : Type*} [AddCommGroup E] {d : ℕ} {f g : E → ZMod 2}
    (hf : IsDegLe d f) (hg : IsDegLe d g) : IsDegLe d (f + g) := by
  intro v
  rw [f2DerivIter_add, hf v, hg v, add_zero]

lemma isDegLe_smul {E : Type*} [AddCommGroup E] {d : ℕ} (c : ZMod 2) {f : E → ZMod 2}
    (hf : IsDegLe d f) : IsDegLe d (fun x => c * f x) := by
  intro v
  rw [f2DerivIter_smul, hf v]
  funext x; simp

lemma isDegLe_sum {E ι : Type*} [AddCommGroup E] {d : ℕ} (s : Finset ι)
    (f : ι → E → ZMod 2) (hf : ∀ i ∈ s, IsDegLe d (f i)) :
    IsDegLe d (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDegLe_const (E := E) d 0
  | insert a s ha ih =>
      have h1 : (fun x => ∑ i ∈ insert a s, f i x) = f a + (fun x => ∑ i ∈ s, f i x) := by
        funext x; simp [Finset.sum_insert ha]
      rw [h1]
      exact isDegLe_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isDegLe_comp_affine {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E'] {d : ℕ}
    (Φ : E' →ₗ[ZMod 2] E) (s : E) {f : E → ZMod 2} (hf : IsDegLe d f) :
    IsDegLe d (fun x => f (Φ x + s)) := by
  intro v
  rw [f2DerivIter_comp_affine Φ s v f, hf (fun i => Φ (v i))]
  rfl

lemma isDegLe_comp_linear {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E'] {d : ℕ}
    (Φ : E' →ₗ[ZMod 2] E) {f : E → ZMod 2} (hf : IsDegLe d f) :
    IsDegLe d (fun x => f (Φ x)) := by
  simpa using isDegLe_comp_affine Φ 0 hf

lemma isDegLe_translate {E : Type*} [AddCommGroup E] {d : ℕ} (a : E)
    {f : E → ZMod 2} (hf : IsDegLe d f) :
    IsDegLe d (fun x => f (x + a)) := by
  have htr : ∀ {k : ℕ} (v : Fin k → E) (g : E → ZMod 2),
      f2DerivIter v (fun x => g (x + a)) = fun x => f2DerivIter v g (x + a) := by
    intro k v g
    induction k with
    | zero => rfl
    | succ k ih =>
        change f2Deriv (v 0) (f2DerivIter (Fin.tail v) (fun x => g (x + a))) =
          fun x => f2Deriv (v 0) (f2DerivIter (Fin.tail v) g) (x + a)
        rw [ih (Fin.tail v)]
        funext x; simp only [f2Deriv]
        have h : x + v 0 + a = x + a + v 0 := by abel
        rw [h]
  intro v
  rw [htr v f, hf v]
  rfl

/-- Degree subadditivity under pointwise product: `deg(f) ≤ d₁ ∧ deg(g) ≤ d₂ → deg(f * g) ≤ d₁ + d₂`. -/
lemma isDegLe_mul {E : Type*} [AddCommGroup E] :
    ∀ {d₁ d₂ : ℕ} {f g : E → ZMod 2},
      IsDegLe d₁ f → IsDegLe d₂ g → IsDegLe (d₁ + d₂) (fun x => f x * g x)
  | 0, d₂, f, g, hf, hg => by
      have hconst : ∀ x, f x = f 0 := fun x => by
        have h := congrFun (hf ![x]) 0
        change f (0 + x) + f 0 = 0 at h
        rw [zero_add] at h
        calc f x = (f x + f 0) + f 0 := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = f 0 := by rw [h, zero_add]
      have heq : (fun x => f x * g x) = (fun x => f 0 * g x) := funext fun x => by rw [hconst x]
      rw [heq, zero_add]
      exact isDegLe_smul (f 0) hg
  | d₁ + 1, 0, f, g, hf, hg => by
      have hcomm : (fun x => f x * g x) = (fun x => g x * f x) := funext fun x => mul_comm _ _
      rw [hcomm, add_zero]
      have h0 := isDegLe_mul (d₁ := 0) (d₂ := d₁ + 1) hg hf
      simpa using h0
  | d₁ + 1, d₂ + 1, f, g, hf, hg => by
      have hsum : d₁ + 1 + (d₂ + 1) = (d₁ + d₂ + 1) + 1 := by omega
      rw [hsum, isDegLe_succ_iff]
      intro a
      rw [f2Deriv_mul]
      have h1 : IsDegLe (d₁ + 1 + d₂) (fun x => f (x + a) * f2Deriv a g x) :=
        isDegLe_mul (isDegLe_translate a hf) (isDegLe_succ_iff.mp hg a)
      have h2 : IsDegLe (d₁ + (d₂ + 1)) (fun x => f2Deriv a f x * g x) :=
        isDegLe_mul (isDegLe_succ_iff.mp hf a) hg
      have h1' : IsDegLe (d₁ + d₂ + 1) (fun x => f (x + a) * f2Deriv a g x) := by
        simpa [Nat.add_right_comm] using h1
      have h2' : IsDegLe (d₁ + d₂ + 1) (fun x => f2Deriv a f x * g x) := by
        simpa [Nat.add_assoc] using h2
      exact isDegLe_add h1' h2'

/-- The `𝔽₂`-subspace of Boolean functions on `E` of algebraic degree `≤ d`. -/
def degLeSubmodule (E : Type*) [AddCommGroup E] (d : ℕ) : Submodule (ZMod 2) (E → ZMod 2) where
  carrier := { f | IsDegLe d f }
  zero_mem' := isDegLe_const (E := E) d 0
  add_mem' hf hg := isDegLe_add hf hg
  smul_mem' c _ hf := isDegLe_smul c hf

/-- Coordinate-free dimension `t_d` of the span of all program wires modulo degree `≤ d`.
For `d = 2` and a degree-`≤ 3` program, this is the exact dimension `t` of the span of
all cubic wire parts. -/
noncomputable def degQuotDim {N m : ℕ} (P : MCProgram N m) (d : ℕ) : ℕ :=
  Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule (Fin N → ZMod 2) d) (P.wireZ2 i)))

/-- Dimension `t` of the span of cubic parts of all wires in `P`. -/
noncomputable abbrev cubicSpanDim {N m : ℕ} (P : MCProgram N m) : ℕ := degQuotDim P 2

/-! ## Section 2: [ADVANCE B] Standalone Matrix Multiplication Extraction Under `h` Linear Constraints -/

/-! ### 2.1 Entrywise Matrix Duality over `𝔽₂` -/

/-- Entrywise Frobenius dot product on `n × n` matrices over `𝔽₂`. -/
def matDot {n : ℕ} (M A : Matrix (Fin n) (Fin n) (ZMod 2)) : ZMod 2 :=
  ∑ i : Fin n, ∑ j : Fin n, M i j * A i j

lemma matDot_comm {n : ℕ} (M A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matDot M A = matDot A M := by
  unfold matDot
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma matDot_transpose {n : ℕ} (M A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matDot Mᵀ Aᵀ = matDot M A := by
  unfold matDot
  rw [Finset.sum_comm]
  rfl

lemma matDot_add_left {n : ℕ} (M₁ M₂ A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matDot (M₁ + M₂) A = matDot M₁ A + matDot M₂ A := by
  unfold matDot
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma matDot_add_right {n : ℕ} (M A₁ A₂ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matDot M (A₁ + A₂) = matDot M A₁ + matDot M A₂ := by
  rw [matDot_comm, matDot_add_left, matDot_comm A₁ M, matDot_comm A₂ M]

lemma matDot_smul_left {n : ℕ} (c : ZMod 2) (M A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matDot (c • M) A = c * matDot M A := by
  unfold matDot
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma matDot_smul_right {n : ℕ} (c : ZMod 2) (M A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matDot M (c • A) = c * matDot M A := by
  rw [matDot_comm, matDot_smul_left, matDot_comm]

lemma matDot_outer {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (u v : Fin n → ZMod 2) :
    matDot M (Matrix.of fun i j => u i * v j) = dotProduct (Mᵀ.mulVec u) v := by
  unfold matDot dotProduct
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Orthogonal complement of a vector subspace `W ≤ (Fin n → 𝔽₂)` under `dotProduct`. -/
def vecPerp {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := { x | ∀ w ∈ W, dotProduct w x = 0 }
  zero_mem' w _ := by simp [dotProduct]
  add_mem' hx hy w hw := by rw [dotProduct_add, hx w hw, hy w hw, add_zero]
  smul_mem' c x hx w hw := by rw [dotProduct_smul, hx w hw, smul_zero]

/-- Orthogonal complement of a matrix subspace `H ≤ Matrix (Fin n) (Fin n) 𝔽₂` under `matDot`. -/
def matPerp {n : ℕ} (H : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2))) :
    Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) where
  carrier := { A | ∀ M ∈ H, matDot M A = 0 }
  zero_mem' M _ := by unfold matDot; simp
  add_mem' h1 h2 M hM := by rw [matDot_add_right, h1 M hM, h2 M hM, add_zero]
  smul_mem' c A hA M hM := by rw [matDot_smul_right, hA M hM, mul_zero]

/-- Canonical computable self-duality isomorphism `(Fin n → 𝔽₂) ≃ₗ Dual 𝔽₂ (Fin n → 𝔽₂)`. -/
def vecDotToDual (n : ℕ) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin n → ZMod 2) where
  toFun x :=
    { toFun := fun y => dotProduct x y
      map_add' := fun y₁ y₂ => dotProduct_add x y₁ y₂
      map_smul' := fun c y => by simp [dotProduct_smul] }
  invFun φ i := φ (Pi.single i 1)
  map_add' x₁ x₂ := LinearMap.ext fun y => add_dotProduct x₁ x₂ y
  map_smul' c x := LinearMap.ext fun y => by simp [smul_dotProduct]
  left_inv x := by
    funext i
    simp [dotProduct, Pi.single_apply]
  right_inv φ := by
    apply LinearMap.ext
    intro y
    have hy : y = ∑ i : Fin n, y i • Pi.single i (1 : ZMod 2) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hy, map_sum]
    simp [dotProduct, mul_comm]

lemma vecDotToDual_apply {n : ℕ} (x y : Fin n → ZMod 2) :
    vecDotToDual n x y = dotProduct x y := rfl

lemma finrank_vecPerp_add {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) (vecPerp W) + Module.finrank (ZMod 2) W = n := by
  let Φ : (Fin n → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) W :=
    { toFun := fun x => (vecDotToDual n x).comp W.subtype
      map_add' := fun x₁ x₂ => LinearMap.ext fun w => by simp [vecDotToDual_apply]
      map_smul' := fun c x => LinearMap.ext fun w => by simp [vecDotToDual_apply] }
  have hker : LinearMap.ker Φ = vecPerp W := by
    ext x
    simp only [LinearMap.mem_ker, vecPerp, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro hx w hw
      have h1 := LinearMap.congr_fun hx ⟨w, hw⟩
      simpa [Φ, vecDotToDual_apply, dotProduct_comm] using h1
    · intro hx
      exact LinearMap.ext fun ⟨w, hw⟩ => by
        simpa [Φ, vecDotToDual_apply, dotProduct_comm] using hx w hw
  have hsurj : Function.Surjective Φ := by
    intro ψ
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
    let ψ' : Module.Dual (ZMod 2) (Fin n → ZMod 2) := ψ.comp π
    refine ⟨(vecDotToDual n).symm ψ', LinearMap.ext fun ⟨w, hw⟩ => ?_⟩
    have h1 := LinearMap.congr_fun ((vecDotToDual n).apply_symm_apply ψ') w
    have h2 : π w = ⟨w, hw⟩ := LinearMap.congr_fun hπ ⟨w, hw⟩
    change vecDotToDual n ((vecDotToDual n).symm ψ') w = ψ ⟨w, hw⟩
    rw [h1]
    simp [ψ', h2]
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Subspace.dual_finrank_eq,
      Module.finrank_fin_fun] at hrk
  omega

lemma vecPerp_vecPerp {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    vecPerp (vecPerp W) = W := by
  have hle : W ≤ vecPerp (vecPerp W) := by
    intro w hw x hx
    rw [dotProduct_comm]
    exact hx w hw
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have h1 := finrank_vecPerp_add W
  have h2 := finrank_vecPerp_add (vecPerp W)
  omega

lemma matDot_eq_dotProduct_flatten {n : ℕ} (M A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    matDot M A = dotProduct (matFlattenEquiv n M) (matFlattenEquiv n A) := by
  unfold matDot dotProduct
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (matIdxEquiv n)]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
  have h1 : matFlattenEquiv n M (matIdx i j) = M i j :=
    congrFun (congrFun ((matFlattenEquiv n).left_inv M) i) j
  have h2 : matFlattenEquiv n A (matIdx i j) = A i j :=
    congrFun (congrFun ((matFlattenEquiv n).left_inv A) i) j
  change M i j * A i j = matFlattenEquiv n M (matIdx i j) * matFlattenEquiv n A (matIdx i j)
  rw [h1, h2]

lemma finrank_matPerp_add {n : ℕ} (H : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2))) :
    Module.finrank (ZMod 2) (matPerp H) + Module.finrank (ZMod 2) H = n * n := by
  have hmap : (matPerp H).map (matFlattenEquiv n).toLinearMap =
      vecPerp (H.map (matFlattenEquiv n).toLinearMap) := by
    ext v
    simp only [Submodule.mem_map, vecPerp, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, matPerp]
    constructor
    · rintro ⟨A, hA, rfl⟩ w ⟨M, hM, rfl⟩
      change dotProduct (matFlattenEquiv n M) (matFlattenEquiv n A) = 0
      rw [← matDot_eq_dotProduct_flatten]
      exact hA M hM
    · intro hv
      refine ⟨(matFlattenEquiv n).symm v, fun M hM => ?_, (matFlattenEquiv n).apply_symm_apply v⟩
      rw [matDot_eq_dotProduct_flatten, (matFlattenEquiv n).apply_symm_apply]
      exact hv (matFlattenEquiv n M) ⟨M, hM, rfl⟩
  have h1 : Module.finrank (ZMod 2) (matPerp H) =
      Module.finrank (ZMod 2) (vecPerp (H.map (matFlattenEquiv n).toLinearMap)) := by
    rw [← hmap]
    exact (LinearEquiv.finrank_map_eq (matFlattenEquiv n) (matPerp H)).symm
  have h2 : Module.finrank (ZMod 2) H =
      Module.finrank (ZMod 2) (H.map (matFlattenEquiv n).toLinearMap) :=
    (LinearEquiv.finrank_map_eq (matFlattenEquiv n) H).symm
  rw [h1, h2]
  exact finrank_vecPerp_add (H.map (matFlattenEquiv n).toLinearMap)

lemma matPerp_matPerp {n : ℕ} (H : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2))) :
    matPerp (matPerp H) = H := by
  have hle : H ≤ matPerp (matPerp H) := by
    intro M hM A hA
    rw [matDot_comm]
    exact hA M hM
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have h1 := finrank_matPerp_add H
  have h2 := finrank_matPerp_add (matPerp H)
  omega

lemma matPerp_inf {n : ℕ} (H₁ H₂ : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2))) :
    matPerp (H₁ ⊓ H₂) = matPerp H₁ ⊔ matPerp H₂ := by
  have hle : matPerp H₁ ⊔ matPerp H₂ ≤ matPerp (H₁ ⊓ H₂) := by
    refine sup_le ?_ ?_
    · intro A hA M hM; exact hA M hM.1
    · intro A hA M hM; exact hA M hM.2
  have hsup_perp : matPerp H₁ ⊓ matPerp H₂ = matPerp (H₁ ⊔ H₂) := by
    ext A
    simp only [Submodule.mem_inf, matPerp, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩ M hM
      rw [Submodule.mem_sup] at hM
      rcases hM with ⟨M₁, hM₁, M₂, hM₂, rfl⟩
      rw [matDot_add_left, h1 M₁ hM₁, h2 M₂ hM₂, add_zero]
    · intro h
      exact ⟨fun M hM => h M (Submodule.mem_sup_left hM),
             fun M hM => h M (Submodule.mem_sup_right hM)⟩
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq (matPerp H₁) (matPerp H₂)
  have hdim_H := Submodule.finrank_sup_add_finrank_inf_eq H₁ H₂
  have hp1 := finrank_matPerp_add H₁
  have hp2 := finrank_matPerp_add H₂
  have hp_sup := finrank_matPerp_add (H₁ ⊔ H₂)
  have hp_inf := finrank_matPerp_add (H₁ ⊓ H₂)
  rw [hsup_perp] at hdim_sup
  omega

/-! ### 2.2 Step B(1): Double-Counting / Pigeonhole Rank Drop -/

/-- **Step B(1):** For any matrix subspace `H ≤ 𝔽₂^{n×n}` with `dim(H) ≤ ℓ²`, there exist `ℓ`
row-contraction directions `u : Fin ℓ → 𝔽₂^n` such that every surviving constraint `M ∈ H`
(with `u_aᵀ M = 0` for all `a`) has `rank(M) ≤ ℓ`. -/
theorem stepB_exists_row_cuts_max_rank_le {n ℓ : ℕ}
    (H : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (hdim : Module.finrank (ZMod 2) H ≤ ℓ * ℓ) :
    ∃ u : Fin ℓ → (Fin n → ZMod 2),
      ∀ M ∈ H, (∀ a : Fin ℓ, Mᵀ.mulVec (u a) = 0) → Matrix.rank M ≤ ℓ := by
  classical
  by_cases hℓ : ℓ = 0
  · subst hℓ
    refine ⟨Fin.elim0, fun M hM _ => ?_⟩
    have hbot : H = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)
    subst hbot
    rw [Submodule.mem_bot] at hM
    rw [hM, Matrix.rank_zero]
  · have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero hℓ
    let Bad : Finset (Matrix (Fin n) (Fin n) (ZMod 2)) :=
      Finset.univ.filter fun M => M ∈ H ∧ ℓ + 1 ≤ Matrix.rank M
    by_cases hBad : Bad = ∅
    · refine ⟨fun _ => 0, fun M hM _ => ?_⟩
      by_contra hgt
      push Not at hgt
      have hmem : M ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM, hgt⟩
      rw [hBad] at hmem
      exact Finset.notMem_empty M hmem
    · -- Bad is nonempty, so pick M₀ ∈ Bad to deduce ℓ + 1 ≤ n
      obtain ⟨M₀, hM₀⟩ := Finset.nonempty_iff_ne_empty.mpr hBad
      have hM₀_rk : ℓ + 1 ≤ Matrix.rank M₀ := (Finset.mem_filter.mp hM₀).2.2
      have hM₀_le_n : Matrix.rank M₀ ≤ n := by
        have := Matrix.rank_le_height M₀
        simpa using this
      have hℓn : ℓ + 1 ≤ n := le_trans hM₀_rk hM₀_le_n
      -- Double-count pairs (u, M) with M ∈ Bad and ∀ a, Mᵀ *ᵥ u a = 0
      let countForU : (Fin ℓ → Fin n → ZMod 2) → ℕ := fun u =>
        (Bad.filter fun M => ∀ a : Fin ℓ, Mᵀ.mulVec (u a) = 0).card
      have hswap :
          ∑ u : Fin ℓ → Fin n → ZMod 2, countForU u =
            ∑ M ∈ Bad, (Finset.univ.filter fun u : Fin ℓ → Fin n → ZMod 2 =>
              ∀ a : Fin ℓ, Mᵀ.mulVec (u a) = 0).card := by
        simp only [countForU, Finset.card_filter]
        rw [Finset.sum_comm]
      -- Bound each fiber over M ∈ Bad
      have hfiber : ∀ M ∈ Bad,
          (Finset.univ.filter fun u : Fin ℓ → Fin n → ZMod 2 =>
            ∀ a : Fin ℓ, Mᵀ.mulVec (u a) = 0).card ≤ 2 ^ (ℓ * (n - (ℓ + 1))) := by
        intro M hM
        have hMrk : ℓ + 1 ≤ Matrix.rank M := (Finset.mem_filter.mp hM).2.2
        have heq :
            (Finset.univ.filter fun u : Fin ℓ → Fin n → ZMod 2 =>
              ∀ a : Fin ℓ, Mᵀ.mulVec (u a) = 0).card =
            Fintype.card (Fin ℓ → LinearMap.ker Mᵀ.mulVecLin) := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun u a => ⟨u.1 a, LinearMap.mem_ker.mpr ((Finset.mem_filter.mp u.2).2 a)⟩
              invFun := fun f =>
                ⟨fun a => (f a).1, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, fun a => LinearMap.mem_ker.mp (f a).2⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [heq, Fintype.card_fun, Fintype.card_fin]
        have hker_card : Fintype.card (LinearMap.ker Mᵀ.mulVecLin) =
            2 ^ Module.finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) := by
          have := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker Mᵀ.mulVecLin)
          simpa [Nat.card_eq_fintype_card, ZMod.card] using this
        have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) = n - Matrix.rank M := by
          have hrn := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
          rw [Module.finrank_fin_fun] at hrn
          have hrkT : Module.finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin) = Matrix.rank M := by
            change Matrix.rank Mᵀ = Matrix.rank M
            exact Matrix.rank_transpose M
          rw [hrkT] at hrn
          omega
        rw [hker_card, hker_dim, ← pow_mul, mul_comm (n - Matrix.rank M) ℓ]
        exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left ℓ (Nat.sub_le_sub_left hMrk n))
      -- Bound Bad.card ≤ 2^(ℓ*ℓ)
      have hBad_card : Bad.card ≤ 2 ^ (ℓ * ℓ) := by
        have hsub : Bad.card ≤ Fintype.card H := by
          rw [← Fintype.card_coe]
          let f : Bad → H := fun M => ⟨M.1, (Finset.mem_filter.mp M.2).2.1⟩
          have hf : Function.Injective f := fun a b h =>
            Subtype.ext (congrArg (Subtype.val : H → _) h)
          exact Fintype.card_le_of_injective f hf
        have hH_card : Fintype.card H = 2 ^ Module.finrank (ZMod 2) H := by
          have := Module.card_eq_pow_finrank (K := ZMod 2) (V := H)
          simpa [Nat.card_eq_fintype_card, ZMod.card] using this
        rw [hH_card] at hsub
        exact le_trans hsub (Nat.pow_le_pow_right (by norm_num) hdim)
      -- Total sum is strictly less than 2^(ℓ * n) = card(Fin ℓ → Fin n → ZMod 2)
      have htot_lt : ∑ u : Fin ℓ → Fin n → ZMod 2, countForU u <
          Fintype.card (Fin ℓ → Fin n → ZMod 2) := by
        have hcard_U : Fintype.card (Fin ℓ → Fin n → ZMod 2) = 2 ^ (ℓ * n) := by
          simp [ZMod.card, ← pow_mul, mul_comm]
        rw [hswap, hcard_U]
        calc ∑ M ∈ Bad, (Finset.univ.filter fun u : Fin ℓ → Fin n → ZMod 2 =>
                ∀ a : Fin ℓ, Mᵀ.mulVec (u a) = 0).card
            ≤ ∑ _M ∈ Bad, 2 ^ (ℓ * (n - (ℓ + 1))) := Finset.sum_le_sum hfiber
          _ = Bad.card * 2 ^ (ℓ * (n - (ℓ + 1))) := by simp
          _ ≤ 2 ^ (ℓ * ℓ) * 2 ^ (ℓ * (n - (ℓ + 1))) := Nat.mul_le_mul_right _ hBad_card
          _ = 2 ^ (ℓ * ℓ + ℓ * (n - (ℓ + 1))) := by rw [← pow_add]
          _ < 2 ^ (ℓ * n) := by
              refine Nat.pow_lt_pow_right (by norm_num) ?_
              have h1 : ℓ * ℓ + ℓ * (n - (ℓ + 1)) + ℓ = ℓ * n := by
                have h2 : ℓ + (n - (ℓ + 1)) + 1 = n := by omega
                calc ℓ * ℓ + ℓ * (n - (ℓ + 1)) + ℓ
                    = ℓ * (ℓ + (n - (ℓ + 1)) + 1) := by ring
                  _ = ℓ * n := by rw [h2]
              omega
      -- Pigeonhole: some u has countForU u = 0
      have hex : ∃ u : Fin ℓ → Fin n → ZMod 2, countForU u = 0 := by
        by_contra hall
        push Not at hall
        have hge : Fintype.card (Fin ℓ → Fin n → ZMod 2) ≤
            ∑ u : Fin ℓ → Fin n → ZMod 2, countForU u := by
          calc Fintype.card (Fin ℓ → Fin n → ZMod 2)
              = ∑ _u : Fin ℓ → Fin n → ZMod 2, 1 := by simp
            _ ≤ ∑ u : Fin ℓ → Fin n → ZMod 2, countForU u :=
                Finset.sum_le_sum fun u _ => Nat.pos_of_ne_zero (hall u)
        omega
      rcases hex with ⟨u, hu⟩
      refine ⟨u, fun M hM hMu => ?_⟩
      by_contra hgt
      push Not at hgt
      have hmem : M ∈ Bad.filter fun M => ∀ a : Fin ℓ, Mᵀ.mulVec (u a) = 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM, hgt⟩, hMu⟩
      have hpos : 0 < countForU u := Finset.card_pos.mpr ⟨M, hmem⟩
      omega

/-! ### 2.3 Step B(2) & B(3): Maximal-Rank Rowspace Trap & One-Sided Linear Correction -/

/-- Matrices whose columns all lie in `U ≤ 𝔽₂^n` (i.e. `U ⊗ 𝔽₂^n`). -/
def corrSubspace {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) where
  carrier := { C | ∀ j : Fin n, (fun i => C i j) ∈ U }
  zero_mem' _ := U.zero_mem
  add_mem' h1 h2 j := U.add_mem (h1 j) (h2 j)
  smul_mem' c _ h j := U.smul_mem c (h j)

/-- Matrices whose rows all lie in `V ≤ 𝔽₂^n` (i.e. `𝔽₂^n ⊗ V`). -/
def dataSubspace {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) where
  carrier := { A | ∀ i : Fin n, A i ∈ V }
  zero_mem' _ := V.zero_mem
  add_mem' h1 h2 i := V.add_mem (h1 i) (h2 i)
  smul_mem' c _ h i := V.smul_mem c (h i)

lemma mem_matPerp_corrSubspace_iff {n : ℕ}
    (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    M ∈ matPerp (corrSubspace U) ↔ ∀ x ∈ U, Mᵀ.mulVec x = 0 := by
  constructor
  · intro hM x hx
    funext j
    let C : Matrix (Fin n) (Fin n) (ZMod 2) :=
      Matrix.of fun i c => x i * Pi.single (M := fun _ => ZMod 2) j (1 : ZMod 2) c
    have hC : C ∈ corrSubspace U := by
      intro c
      by_cases hcj : c = j
      · subst hcj
        simpa [C] using hx
      · have hz : (fun i => C i c) = 0 := by
          funext i; simp [C, Pi.single_eq_of_ne hcj]
        rw [hz]; exact U.zero_mem
    have hdot := hM C hC
    rw [matDot_comm, matDot_outer] at hdot
    simpa [dotProduct, Pi.single_apply] using hdot
  · intro hM C hC
    unfold matDot
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := congrFun (hM (fun i => C i j) (hC j)) j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hj
    rw [← hj]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Steps B(1)–B(3) Combined (One-Sided Linear Correction Theorem):**
Given a constraint subspace `H ≤ 𝔽₂^{n×n}` with `dim(H) ≤ ℓ²`, there exist:
- an outer correction subspace `U ≤ 𝔽₂^n` with `dim(U) ≤ 2ℓ`,
- an inner forbidden subspace `W ≤ 𝔽₂^n` with `dim(W) ≤ ℓ`, and
- a linear correction map `Γ : dataSubspace (vecPerp W) →ₗ[𝔽₂] corrSubspace U`
such that every data matrix `A₀` with rows in `W^⊥` satisfies `A₀ + Γ(A₀) ∈ H^⊥`. -/
theorem stepB_one_sided_correction {n ℓ : ℕ}
    (H : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (hdim : Module.finrank (ZMod 2) H ≤ ℓ * ℓ) :
    ∃ (U W : Submodule (ZMod 2) (Fin n → ZMod 2)),
      Module.finrank (ZMod 2) U ≤ 2 * ℓ ∧
      Module.finrank (ZMod 2) W ≤ ℓ ∧
      ∃ Γ : dataSubspace (vecPerp W) →ₗ[ZMod 2] corrSubspace U,
        ∀ A₀ : dataSubspace (vecPerp W), A₀.1 + (Γ A₀).1 ∈ matPerp H := by
  classical
  -- Step B(1): get u : Fin ℓ → 𝔽₂^n such that H' has max rank ≤ ℓ
  obtain ⟨u, hu⟩ := stepB_exists_row_cuts_max_rank_le H hdim
  let H' : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) :=
    { carrier := { M | M ∈ H ∧ ∀ a : Fin ℓ, Mᵀ.mulVec (u a) = 0 }
      zero_mem' := ⟨H.zero_mem, fun _ => by simp⟩
      add_mem' := fun h1 h2 => ⟨H.add_mem h1.1 h2.1, fun a => by
        rw [Matrix.transpose_add, Matrix.add_mulVec, h1.2 a, h2.2 a, add_zero]⟩
      smul_mem' := fun c _ h => ⟨H.smul_mem c h.1, fun a => by
        rw [Matrix.transpose_smul, Matrix.smul_mulVec, h.2 a, smul_zero]⟩ }
  -- Step B(2): choose M_* ∈ H' of maximum rank r ≤ ℓ
  let sH' : Finset (Matrix (Fin n) (Fin n) (ZMod 2)) := Finset.univ.filter (· ∈ H')
  have hsH'_ne : sH'.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, H'.zero_mem⟩⟩
  obtain ⟨Mstar, hMstar_mem, hMstar_max⟩ := Finset.exists_max_image sH' Matrix.rank hsH'_ne
  have hMstar_H' : Mstar ∈ H' := (Finset.mem_filter.mp hMstar_mem).2
  set r := Matrix.rank Mstar
  have hr_le : r ≤ ℓ := hu Mstar hMstar_H'.1 hMstar_H'.2
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.range Mstarᵀ.mulVecLin
  have hW_dim : Module.finrank (ZMod 2) W = r := by
    change Matrix.rank Mstarᵀ = Matrix.rank Mstar
    exact Matrix.rank_transpose Mstar
  let bW : Module.Basis (Fin r) (ZMod 2) W := Module.finBasisOfFinrankEq (ZMod 2) W hW_dim
  have hex_v : ∀ i : Fin r, ∃ v : Fin n → ZMod 2, Mstarᵀ.mulVec v = (bW i).1 := fun i =>
    (bW i).2
  choose v hv using hex_v
  let U₁ : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range u)
  let U₂ : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range v)
  let U : Submodule (ZMod 2) (Fin n → ZMod 2) := U₁ ⊔ U₂
  have hU₁_dim : Module.finrank (ZMod 2) U₁ ≤ ℓ := by
    have h1 := finrank_span_le_card (R := ZMod 2) (Set.range u)
    have h2 : (Set.range u).toFinset.card ≤ ℓ := by
      calc (Set.range u).toFinset.card
          = (Finset.univ.image u).card := by congr 1; ext x; simp
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = ℓ := Fintype.card_fin ℓ
    simpa [Nat.card_eq_fintype_card] using le_trans h1 h2
  have hU₂_dim : Module.finrank (ZMod 2) U₂ ≤ r := by
    have h1 := finrank_span_le_card (R := ZMod 2) (Set.range v)
    have h2 : (Set.range v).toFinset.card ≤ r := by
      calc (Set.range v).toFinset.card
          = (Finset.univ.image v).card := by congr 1; ext x; simp
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = r := Fintype.card_fin r
    simpa [Nat.card_eq_fintype_card] using le_trans h1 h2
  have hU_dim : Module.finrank (ZMod 2) U ≤ 2 * ℓ := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
    show Module.finrank (ZMod 2) ↥(U₁ ⊔ U₂) ≤ 2 * ℓ
    omega
  -- Prove Step B(2) core: every immune N ∈ H ⊓ matPerp (corrSubspace U) has range Nᵀ ≤ W
  have himmune_rowspace : ∀ N ∈ H ⊓ matPerp (corrSubspace U),
      LinearMap.range Nᵀ.mulVecLin ≤ W := by
    intro N ⟨hNH, hNU⟩
    change N ∈ H at hNH
    change N ∈ matPerp (corrSubspace U) at hNU
    rw [mem_matPerp_corrSubspace_iff] at hNU
    have hNH' : N ∈ H' := ⟨hNH, fun a => hNU (u a) (Submodule.mem_sup_left (Submodule.subset_span ⟨a, rfl⟩))⟩
    have hsum_H' : Mstar + N ∈ H' := H'.add_mem hMstar_H' hNH'
    have hsum_rk : Matrix.rank (Mstar + N) ≤ r :=
      hMstar_max (Mstar + N) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_H'⟩)
    have hW_le_sum : W ≤ LinearMap.range (Mstar + N)ᵀ.mulVecLin := by
      intro w hw
      have hw_span : (⟨w, hw⟩ : W) = ∑ i : Fin r, bW.repr ⟨w, hw⟩ i • bW i :=
        (bW.sum_repr ⟨w, hw⟩).symm
      have hw_eq : w = ∑ i : Fin r, bW.repr ⟨w, hw⟩ i • (bW i).1 := by
        calc w = (∑ i : Fin r, bW.repr ⟨w, hw⟩ i • bW i).1 := congrArg Subtype.val hw_span
          _ = ∑ i : Fin r, bW.repr ⟨w, hw⟩ i • (bW i).1 := by
              rw [Submodule.coe_sum]
              rfl
      rw [hw_eq]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      refine ⟨v i, ?_⟩
      change (Mstar + N)ᵀ.mulVec (v i) = (bW i).1
      rw [Matrix.transpose_add, Matrix.add_mulVec, hv i,
          hNU (v i) (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)), add_zero]
    have hsum_dim : Module.finrank (ZMod 2) (LinearMap.range (Mstar + N)ᵀ.mulVecLin) ≤
        Module.finrank (ZMod 2) W := by
      have hrkT : Module.finrank (ZMod 2) (LinearMap.range (Mstar + N)ᵀ.mulVecLin) =
          Matrix.rank (Mstar + N) := by
        change Matrix.rank (Mstar + N)ᵀ = Matrix.rank (Mstar + N)
        exact Matrix.rank_transpose _
      rw [hrkT, hW_dim]
      exact hsum_rk
    have hW_eq_sum : W = LinearMap.range (Mstar + N)ᵀ.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hW_le_sum
        (le_antisymm (Submodule.finrank_mono hW_le_sum) hsum_dim)
    rintro _ ⟨x, rfl⟩
    have h1 : (Mstar + N)ᵀ.mulVecLin x ∈ W := by rw [hW_eq_sum]; exact ⟨x, rfl⟩
    have h2 : Mstarᵀ.mulVecLin x ∈ W := ⟨x, rfl⟩
    have hadd : (Mstar + N)ᵀ.mulVecLin x + Mstarᵀ.mulVecLin x = Nᵀ.mulVecLin x := by
      funext j
      simp only [Matrix.mulVecLin_apply, Pi.add_apply, Matrix.transpose_add, Matrix.add_mulVec]
      calc (Mstarᵀ.mulVec x j + Nᵀ.mulVec x j) + Mstarᵀ.mulVec x j
          = (Mstarᵀ.mulVec x j + Mstarᵀ.mulVec x j) + Nᵀ.mulVec x j := by ring
        _ = Nᵀ.mulVec x j := by rw [zmod2_add_self, zero_add]
    rw [← hadd]
    exact W.add_mem h1 h2
  -- Step B(3): Every A₀ ∈ dataSubspace (vecPerp W) lies in matPerp H ⊔ corrSubspace U
  have hdata_le : dataSubspace (vecPerp W) ≤ matPerp H ⊔ corrSubspace U := by
    intro A₀ hA₀
    have hperp : A₀ ∈ matPerp (H ⊓ matPerp (corrSubspace U)) := by
      intro N hN
      unfold matDot
      refine Finset.sum_eq_zero fun i _ => ?_
      have hrow_W : N i ∈ W := by
        have hmem : Nᵀ.mulVecLin (Pi.single i 1) ∈ W :=
          himmune_rowspace N hN ⟨Pi.single i 1, rfl⟩
        have heq : Nᵀ.mulVecLin (Pi.single i 1) = N i := by
          funext j
          simp
        rwa [heq] at hmem
      exact hA₀ i (N i) hrow_W
    rw [matPerp_inf, matPerp_matPerp] at hperp
    exact hperp
  -- Construct linear correction map Γ via a basis of dataSubspace (vecPerp W)
  let bD := Module.finBasis (ZMod 2) (dataSubspace (vecPerp W))
  have hex_corr : ∀ t, ∃ C : corrSubspace U, (bD t).1 + C.1 ∈ matPerp H := by
    intro t
    have hmem := hdata_le (bD t).2
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨A', hA', C, hC, hsum⟩
    refine ⟨⟨C, hC⟩, ?_⟩
    have heq : (bD t).1 + C = A' := by
      rw [← hsum]
      ext i j
      simp only [Matrix.add_apply]
      calc A' i j + C i j + C i j = A' i j + (C i j + C i j) := by ring
        _ = A' i j := by rw [zmod2_add_self, add_zero]
    rw [heq]
    exact hA'
  choose corrBasis hcorrBasis using hex_corr
  let Γ : dataSubspace (vecPerp W) →ₗ[ZMod 2] corrSubspace U := bD.constr (ZMod 2) corrBasis
  refine ⟨U, W, hU_dim, by omega, Γ, fun A₀ => ?_⟩
  have hrep : A₀ = ∑ t, bD.repr A₀ t • bD t := (bD.sum_repr A₀).symm
  have hA₀_val : A₀.1 = ∑ t, bD.repr A₀ t • (bD t).1 := by
    calc A₀.1 = (∑ t, bD.repr A₀ t • bD t).1 := congrArg Subtype.val hrep
      _ = ∑ t, bD.repr A₀ t • (bD t).1 := by
          rw [Submodule.coe_sum]
          rfl
  have hΓ_val : (Γ A₀).1 = ∑ t, bD.repr A₀ t • (corrBasis t).1 := by
    have h1 : Γ A₀ = ∑ t, bD.repr A₀ t • corrBasis t := by
      conv_lhs => rw [hrep]
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, Module.Basis.constr_basis]
    simpa using congrArg Subtype.val h1
  rw [hA₀_val, hΓ_val, ← Finset.sum_add_distrib]
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [← smul_add]
  exact (matPerp H).smul_mem _ (hcorrBasis t)

/-! ### 2.4 Step B(4): Outer Projections, Inner Dual Lists, & Full Two-Sided `MM_k` Extraction -/

/-- Given `U ≤ 𝔽₂^n` with `dim U ≤ 2ℓ` and `k = n - 2ℓ`, construct `P ∈ 𝔽₂^{k×n}` (rows in `U^⊥`)
and `L ∈ 𝔽₂^{n×k}` such that `P * L = I_k` and `P * C = 0` for all `C ∈ corrSubspace U`. -/
lemma exists_outer_proj_right_inv {n ℓ : ℕ}
    (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hU : Module.finrank (ZMod 2) U ≤ 2 * ℓ) :
    let k := n - 2 * ℓ
    ∃ (P : Matrix (Fin k) (Fin n) (ZMod 2)) (L : Matrix (Fin n) (Fin k) (ZMod 2)),
      (∀ i : Fin k, P i ∈ vecPerp U) ∧ P * L = 1 := by
  intro k
  have hperp_dim : k ≤ Module.finrank (ZMod 2) (vecPerp U) := by
    have := finrank_vecPerp_add U; omega
  let b := Module.finBasis (ZMod 2) (vecPerp U)
  let P : Matrix (Fin k) (Fin n) (ZMod 2) :=
    fun i => (b ⟨i.1, lt_of_lt_of_le i.isLt hperp_dim⟩).1
  have hP_rows : ∀ i : Fin k, P i ∈ vecPerp U := fun i => (b ⟨i.1, _⟩).2
  -- Show P.mulVecLin is surjective by showing rank(Pᵀ) = k
  have hP_surj : Function.Surjective P.mulVecLin := by
    have hli : LinearIndependent (ZMod 2) (fun i : Fin k => P i) := by
      have h1 : LinearIndependent (ZMod 2) (fun i : Fin k => b ⟨i.1, lt_of_lt_of_le i.isLt hperp_dim⟩) :=
        b.linearIndependent.comp (fun i : Fin k => ⟨i.1, lt_of_lt_of_le i.isLt hperp_dim⟩)
          (fun a c h => Fin.ext (by simpa using congrArg Fin.val h))
      exact h1.map' (vecPerp U).subtype (Submodule.ker_subtype _)
    have hker : LinearMap.ker Pᵀ.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      have hsum : ∑ i : Fin k, c i • P i = 0 := by
        funext j
        have hj := congrFun hc j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Pi.zero_apply] at hj
        simpa [Finset.sum_apply, mul_comm] using hj
      have h0 := Fintype.linearIndependent_iff.mp hli c hsum
      funext i; exact h0 i
    have hrkT : Matrix.rank Pᵀ = k := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Pᵀ.mulVecLin
      rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
      exact hrn
    have hrk : Module.finrank (ZMod 2) (LinearMap.range P.mulVecLin) = k := by
      change Matrix.rank P = k
      rw [← Matrix.rank_transpose, hrkT]
    have htop : LinearMap.range P.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hrk, Module.finrank_fin_fun])
    exact LinearMap.range_eq_top.mp htop
  choose colL hcolL using fun j : Fin k => hP_surj (Pi.single j (1 : ZMod 2))
  let L : Matrix (Fin n) (Fin k) (ZMod 2) := fun r j => colL j r
  refine ⟨P, L, hP_rows, ?_⟩
  ext i j
  have hmul : (P * L) i j = P.mulVecLin (colL j) i := by
    rw [Matrix.mul_apply]; rfl
  rw [hmul, hcolL j]
  simp [Matrix.one_apply, Pi.single_apply]

/-- Given inner forbidden subspaces `W_A, W_B ≤ 𝔽₂^n` with `dim W_A ≤ ℓ` and `dim W_B ≤ ℓ`,
and `k = n - 2ℓ`, construct dual lists `S ∈ 𝔽₂^{k×n}` (rows in `W_A^⊥`) and
`T ∈ 𝔽₂^{n×k}` (columns in `W_B^⊥`) satisfying `S * T = I_k`. -/
lemma exists_inner_dual_lists {n ℓ : ℕ}
    (WA WB : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hWA : Module.finrank (ZMod 2) WA ≤ ℓ)
    (hWB : Module.finrank (ZMod 2) WB ≤ ℓ) :
    let k := n - 2 * ℓ
    ∃ (S : Matrix (Fin k) (Fin n) (ZMod 2)) (T : Matrix (Fin n) (Fin k) (ZMod 2)),
      (∀ i : Fin k, S i ∈ vecPerp WA) ∧
      (∀ j : Fin k, (fun r => T r j) ∈ vecPerp WB) ∧
      S * T = 1 := by
  intro k
  let bWB := Module.finBasis (ZMod 2) (vecPerp WB)
  let dB := Module.finrank (ZMod 2) (vecPerp WB)
  let Ψ : vecPerp WA →ₗ[ZMod 2] (Fin dB → ZMod 2) :=
    { toFun := fun x j => dotProduct x.1 (bWB j).1
      map_add' := fun x₁ x₂ => by funext j; exact add_dotProduct _ _ _
      map_smul' := fun c x => by funext j; simp [smul_dotProduct] }
  have hker_le : (LinearMap.ker Ψ).map (vecPerp WA).subtype ≤ WB := by
    rintro v ⟨x, hx, rfl⟩
    change x ∈ LinearMap.ker Ψ at hx
    rw [LinearMap.mem_ker] at hx
    have hmem : x.1 ∈ vecPerp (vecPerp WB) := by
      intro y hy
      have hy_rep : (⟨y, hy⟩ : vecPerp WB) = ∑ j : Fin dB, bWB.repr ⟨y, hy⟩ j • bWB j :=
        (bWB.sum_repr ⟨y, hy⟩).symm
      have hy_eq : y = ∑ j : Fin dB, bWB.repr ⟨y, hy⟩ j • (bWB j).1 := by
        calc y = (∑ j : Fin dB, bWB.repr ⟨y, hy⟩ j • bWB j).1 := congrArg Subtype.val hy_rep
          _ = ∑ j : Fin dB, bWB.repr ⟨y, hy⟩ j • (bWB j).1 := by rw [Submodule.coe_sum]; rfl
      rw [hy_eq, sum_dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [smul_dotProduct, dotProduct_comm]
      have hj := congrFun hx j
      change dotProduct x.1 (bWB j).1 = 0 at hj
      rw [hj, smul_zero]
    rwa [vecPerp_vecPerp] at hmem
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker Ψ) ≤ ℓ := by
    have h1 : Module.finrank (ZMod 2) (LinearMap.ker Ψ) =
        Module.finrank (ZMod 2) ((LinearMap.ker Ψ).map (vecPerp WA).subtype) :=
      (Submodule.finrank_map_subtype_eq (vecPerp WA) (LinearMap.ker Ψ)).symm
    rw [h1]
    exact le_trans (Submodule.finrank_mono hker_le) hWB
  have hrange_dim : k ≤ Module.finrank (ZMod 2) (LinearMap.range Ψ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
    have hWA_perp := finrank_vecPerp_add WA
    omega
  let bR := Module.finBasis (ZMod 2) (LinearMap.range Ψ)
  have hex_s : ∀ i : Fin k, ∃ s : vecPerp WA, Ψ s = (bR ⟨i.1, lt_of_lt_of_le i.isLt hrange_dim⟩).1 :=
    fun i => (bR ⟨i.1, _⟩).2
  choose sVec hsVec using hex_s
  -- Define θ : vecPerp WB →ₗ (Fin k → 𝔽₂) by θ y i = s_i · y, and prove θ is surjective
  let θ : vecPerp WB →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun y i => dotProduct (sVec i).1 y.1
      map_add' := fun y₁ y₂ => by funext i; exact dotProduct_add _ _ _
      map_smul' := fun c y => by funext i; simp [dotProduct_smul] }
  have hθ_surj : Function.Surjective θ := by
    have hperp_bot : vecPerp (LinearMap.range θ) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      have hlin : ∑ i : Fin k, c i • (bR ⟨i.1, lt_of_lt_of_le i.isLt hrange_dim⟩) = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        funext j
        simp only [ZeroMemClass.coe_zero, Pi.zero_apply, Finset.sum_apply, Submodule.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        have hcy := hc (θ (bWB j)) ⟨bWB j, rfl⟩
        have hterm : ∀ i : Fin k, c i * (bR ⟨i.1, lt_of_lt_of_le i.isLt hrange_dim⟩).1 j =
            θ (bWB j) i * c i := fun i => by
          rw [← hsVec i, mul_comm]; rfl
        simp_rw [hterm]
        exact hcy
      have hli : LinearIndependent (ZMod 2)
          (fun i : Fin k => bR ⟨i.1, lt_of_lt_of_le i.isLt hrange_dim⟩) :=
        bR.linearIndependent.comp (fun i : Fin k => ⟨i.1, lt_of_lt_of_le i.isLt hrange_dim⟩)
          (fun a d h => Fin.ext (by simpa using congrArg Fin.val h))
      have h0 := Fintype.linearIndependent_iff.mp hli c hlin
      funext i; exact h0 i
    have hdim_r : Module.finrank (ZMod 2) (LinearMap.range θ) = k := by
      have hp := finrank_vecPerp_add (LinearMap.range θ)
      rw [hperp_bot, finrank_bot, zero_add] at hp
      exact hp
    exact LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq (by rw [hdim_r, Module.finrank_fin_fun]))
  choose tVec htVec using fun j : Fin k => hθ_surj (Pi.single j (1 : ZMod 2))
  let S : Matrix (Fin k) (Fin n) (ZMod 2) := fun i => (sVec i).1
  let T : Matrix (Fin n) (Fin k) (ZMod 2) := fun r j => (tVec j).1 r
  refine ⟨S, T, fun i => (sVec i).2, fun j => (tVec j).2, ?_⟩
  ext i j
  have hmul : (S * T) i j = θ (tVec j) i := by
    rw [Matrix.mul_apply]; rfl
  rw [hmul, htVec j]
  simp [Matrix.one_apply, Pi.single_apply]

lemma mul_corrSubspace_eq_zero {n k : ℕ}
    {U : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {P : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hP : ∀ i : Fin k, P i ∈ vecPerp U)
    {C : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hC : C ∈ corrSubspace U) :
    P * C = 0 := by
  ext i j
  have h := hP i (fun r => C r j) (hC j)
  simpa [Matrix.mul_apply, dotProduct, mul_comm] using h

/-- **[STANDALONE ADVANCE B — Matrix Multiplication Extraction Under `h` Arbitrary Linear Constraints]:**
Given ANY `h` homogeneous linear constraints `f : Fin h → ((𝔽₂^{n×n} × 𝔽₂^{n×n}) →ₗ 𝔽₂)` and
ANY `ℓ : ℕ` with `h ≤ ℓ²`, setting `k = n - 2ℓ`, there exist linear input embeddings
`ΦA, ΦB : 𝔽₂^{k×k} →ₗ 𝔽₂^{n×n}` and output projection matrices `P ∈ 𝔽₂^{k×n}, Q ∈ 𝔽₂^{n×k}`
such that for ALL `X, Y ∈ 𝔽₂^{k×k}`:
1. `(ΦA X, ΦB Y)` satisfies ALL `h` constraints: `∀ s, f s (ΦA X, ΦB Y) = 0`;
2. `P * (ΦA X * ΦB Y) * Q = X * Y` (exact `MM_k` recovered, with all correction and cross terms vanishing!). -/
theorem stepB_mm_extraction {n h ℓ : ℕ} (hℓ : h ≤ ℓ * ℓ)
    (f : Fin h → (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] ZMod 2)) :
    let k := n - 2 * ℓ
    ∃ (ΦA ΦB : Matrix (Fin k) (Fin k) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
      (P : Matrix (Fin k) (Fin n) (ZMod 2))
      (Q : Matrix (Fin n) (Fin k) (ZMod 2)),
      (∀ (X Y : Matrix (Fin k) (Fin k) (ZMod 2)) (s : Fin h), f s (ΦA X, ΦB Y) = 0) ∧
      (∀ X Y : Matrix (Fin k) (Fin k) (ZMod 2), P * (ΦA X * ΦB Y) * Q = X * Y) := by
  intro k
  -- Split each constraint f s (A, B) = matDot (MA s) A + matDot (MB s) B
  let MA : Fin h → Matrix (Fin n) (Fin n) (ZMod 2) :=
    fun s i j => f s (Matrix.single i j 1, 0)
  let MB : Fin h → Matrix (Fin n) (Fin n) (ZMod 2) :=
    fun s i j => f s (0, Matrix.single i j 1)
  have hf_split : ∀ (s : Fin h) (A B : Matrix (Fin n) (Fin n) (ZMod 2)),
      f s (A, B) = matDot (MA s) A + matDot (MB s) B := by
    intro s A B
    have hAB : (A, B) = (A, 0) + (0, B) := by ext <;> simp
    have hmat_sum : ∀ M : Matrix (Fin n) (Fin n) (ZMod 2),
        M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ZMod 2) := fun M => by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hjb; simp [hjb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro i _ hia
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hia]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hAB, map_add]
    congr 1
    · have hpair : (A, (0 : Matrix (Fin n) (Fin n) (ZMod 2))) =
          ∑ i : Fin n, ∑ j : Fin n, A i j • (Matrix.single i j (1 : ZMod 2), 0) := by
        apply Prod.ext
        · conv_lhs => rw [hmat_sum A]
          simp [Prod.fst_sum]
        · simp [Prod.snd_sum]
      rw [hpair, map_sum]
      unfold matDot
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    · have hpair : ((0 : Matrix (Fin n) (Fin n) (ZMod 2)), B) =
          ∑ i : Fin n, ∑ j : Fin n, B i j • (0, Matrix.single i j (1 : ZMod 2)) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · conv_lhs => rw [hmat_sum B]
          simp [Prod.snd_sum]
      rw [hpair, map_sum]
      unfold matDot
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
  -- Constraint subspaces HA = span(MA) and HBT = span(MBᵀ)
  let HA : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) :=
    Submodule.span (ZMod 2) (Set.range MA)
  let HBT : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) :=
    Submodule.span (ZMod 2) (Set.range fun s => (MB s)ᵀ)
  have hHA_dim : Module.finrank (ZMod 2) HA ≤ ℓ * ℓ := by
    have h1 := finrank_span_le_card (R := ZMod 2) (Set.range MA)
    have h2 : (Set.range MA).toFinset.card ≤ h := by
      calc (Set.range MA).toFinset.card
          = (Finset.univ.image MA).card := by congr 1; ext x; simp
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = h := Fintype.card_fin h
    exact le_trans (by simpa [Nat.card_eq_fintype_card] using le_trans h1 h2) hℓ
  have hHBT_dim : Module.finrank (ZMod 2) HBT ≤ ℓ * ℓ := by
    have h1 := finrank_span_le_card (R := ZMod 2) (Set.range fun s => (MB s)ᵀ)
    have h2 : (Set.range fun s => (MB s)ᵀ).toFinset.card ≤ h := by
      calc (Set.range fun s => (MB s)ᵀ).toFinset.card
          = (Finset.univ.image fun s => (MB s)ᵀ).card := by congr 1; ext x; simp
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = h := Fintype.card_fin h
    exact le_trans (by simpa [Nat.card_eq_fintype_card] using le_trans h1 h2) hℓ
  -- Apply Step B one-sided correction to HA and HBT
  obtain ⟨UA, WA, hUA_dim, hWA_dim, ΓA, hΓA⟩ := stepB_one_sided_correction HA hHA_dim
  obtain ⟨UB, WB, hUB_dim, hWB_dim, ΓB, hΓB⟩ := stepB_one_sided_correction HBT hHBT_dim
  -- Outer projections P, L (left) and Qᵀ, Rᵀ (right)
  obtain ⟨P, L, hP_rows, hPL⟩ := exists_outer_proj_right_inv UA hUA_dim
  obtain ⟨QT, RT, hQT_rows, hQTRT⟩ := exists_outer_proj_right_inv UB hUB_dim
  let Q : Matrix (Fin n) (Fin k) (ZMod 2) := QTᵀ
  let R : Matrix (Fin k) (Fin n) (ZMod 2) := RTᵀ
  have hRQ : R * Q = 1 := by
    calc R * Q = RTᵀ * QTᵀ := rfl
      _ = (QT * RT)ᵀ := (Matrix.transpose_mul QT RT).symm
      _ = (1 : Matrix (Fin k) (Fin k) (ZMod 2))ᵀ := by rw [hQTRT]
      _ = 1 := Matrix.transpose_one
  -- Inner dual lists S (rows in WA^⊥) and T (cols in WB^⊥) with S * T = 1
  obtain ⟨S, T, hS_rows, hT_cols, hST⟩ := exists_inner_dual_lists WA WB hWA_dim hWB_dim
  -- Linear data maps X ↦ L * X * S ∈ dataSubspace (vecPerp WA)
  -- and Y ↦ (T * Y * R)ᵀ ∈ dataSubspace (vecPerp WB)
  let dataA : Matrix (Fin k) (Fin k) (ZMod 2) →ₗ[ZMod 2] dataSubspace (vecPerp WA) :=
    { toFun := fun X => ⟨L * X * S, fun i => by
        have hrow : (L * X * S) i = ∑ b : Fin k, (L * X) i b • S b := by
          funext j
          simp [Matrix.mul_apply, Finset.sum_apply]
        rw [hrow]
        exact Submodule.sum_mem _ fun b _ => (vecPerp WA).smul_mem _ (hS_rows b)⟩
      map_add' := fun X₁ X₂ => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c X => Subtype.ext (by simp) }
  let dataBT : Matrix (Fin k) (Fin k) (ZMod 2) →ₗ[ZMod 2] dataSubspace (vecPerp WB) :=
    { toFun := fun Y => ⟨(T * Y * R)ᵀ, fun i => by
        have hrow : (T * Y * R)ᵀ i = ∑ a : Fin k, (Y * R) a i • (fun r => T r a) := by
          funext r
          simp only [Matrix.transpose_apply, Matrix.mul_assoc, Matrix.mul_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun a _ => mul_comm _ _
        rw [hrow]
        exact Submodule.sum_mem _ fun a _ => (vecPerp WB).smul_mem _ (hT_cols a)⟩
      map_add' := fun Y₁ Y₂ => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add])
      map_smul' := fun c Y => Subtype.ext (by simp [Matrix.transpose_smul]) }
  -- Define final linear embeddings ΦA and ΦB
  let ΦA : Matrix (Fin k) (Fin k) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
    { toFun := fun X => (dataA X).1 + (ΓA (dataA X)).1
      map_add' := fun X₁ X₂ => by simp [map_add]; abel
      map_smul' := fun c X => by simp [map_smul] }
  let ΦB : Matrix (Fin k) (Fin k) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
    { toFun := fun Y => T * Y * R + ((ΓB (dataBT Y)).1)ᵀ
      map_add' := fun Y₁ Y₂ => by
        simp only [Matrix.mul_add, Matrix.add_mul, map_add, Submodule.coe_add, Matrix.transpose_add]
        abel
      map_smul' := fun c Y => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, Submodule.coe_smul,
          Matrix.transpose_smul, smul_add, RingHom.id_apply] }
  refine ⟨ΦA, ΦB, P, Q, ?_, ?_⟩
  · -- Verify all h constraints vanish on (ΦA X, ΦB Y)
    intro X Y s
    rw [hf_split s (ΦA X) (ΦB Y)]
    have hA_zero : matDot (MA s) (ΦA X) = 0 :=
      hΓA (dataA X) (MA s) (Submodule.subset_span ⟨s, rfl⟩)
    have hB_zero : matDot (MB s) (ΦB Y) = 0 := by
      rw [← matDot_transpose]
      have hΦBT : (ΦB Y)ᵀ = (dataBT Y).1 + (ΓB (dataBT Y)).1 := by
        simp [ΦB, dataBT, Matrix.transpose_add]
      rw [hΦBT]
      exact hΓB (dataBT Y) (MB s)ᵀ (Submodule.subset_span ⟨s, rfl⟩)
    rw [hA_zero, hB_zero, add_zero]
  · -- Verify exact MM_k recovery: P * (ΦA X * ΦB Y) * Q = X * Y
    intro X Y
    have hPCA : P * (ΓA (dataA X)).1 = 0 := mul_corrSubspace_eq_zero hP_rows (ΓA (dataA X)).2
    have hCBQ : ((ΓB (dataBT Y)).1)ᵀ * Q = 0 := by
      have h1 : QT * (ΓB (dataBT Y)).1 = 0 := mul_corrSubspace_eq_zero hQT_rows (ΓB (dataBT Y)).2
      calc ((ΓB (dataBT Y)).1)ᵀ * Q = ((ΓB (dataBT Y)).1)ᵀ * QTᵀ := rfl
        _ = (QT * (ΓB (dataBT Y)).1)ᵀ := (Matrix.transpose_mul _ _).symm
        _ = (0 : Matrix (Fin k) (Fin n) (ZMod 2))ᵀ := by rw [h1]
        _ = 0 := Matrix.transpose_zero
    have hleft : P * ΦA X = X * S := by
      calc P * ΦA X = P * (L * X * S + (ΓA (dataA X)).1) := rfl
        _ = P * (L * X * S) + P * (ΓA (dataA X)).1 := Matrix.mul_add _ _ _
        _ = P * (L * X * S) := by rw [hPCA, add_zero]
        _ = (P * L) * (X * S) := by simp [Matrix.mul_assoc]
        _ = X * S := by rw [hPL, Matrix.one_mul]
    have hright : ΦB Y * Q = T * Y := by
      calc ΦB Y * Q = (T * Y * R + ((ΓB (dataBT Y)).1)ᵀ) * Q := rfl
        _ = (T * Y * R) * Q + ((ΓB (dataBT Y)).1)ᵀ * Q := Matrix.add_mul _ _ _
        _ = (T * Y * R) * Q := by rw [hCBQ, add_zero]
        _ = (T * Y) * (R * Q) := by simp [Matrix.mul_assoc]
        _ = T * Y := by rw [hRQ, Matrix.mul_one]
    calc P * (ΦA X * ΦB Y) * Q
        = (P * ΦA X) * (ΦB Y * Q) := by simp [Matrix.mul_assoc]
      _ = (X * S) * (T * Y) := by rw [hleft, hright]
      _ = X * (S * T) * Y := by simp [Matrix.mul_assoc]
      _ = X * Y := by rw [hST, Matrix.mul_one]

/-- Corollary of `stepB_mm_extraction` specialized to `ℓ = ceilSqrt h`. -/
theorem stepB_mm_extraction_ceilSqrt {n h : ℕ}
    (f : Fin h → (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] ZMod 2)) :
    let k := n - 2 * ceilSqrt h
    ∃ (ΦA ΦB : Matrix (Fin k) (Fin k) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
      (P : Matrix (Fin k) (Fin n) (ZMod 2))
      (Q : Matrix (Fin n) (Fin k) (ZMod 2)),
      (∀ (X Y : Matrix (Fin k) (Fin k) (ZMod 2)) (s : Fin h), f s (ΦA X, ΦB Y) = 0) ∧
      (∀ X Y : Matrix (Fin k) (Fin k) (ZMod 2), P * (ΦA X * ΦB Y) * Q = X * Y) :=
  stepB_mm_extraction (le_ceilSqrt_sq h) f

/-! ## Section 3: [ADVANCE A] Purely Linear Symplectic Basis & Two-Cut Cubic Erasure -/

/-! ### 3.1 Polar Form Algebra & Quadratic Polynomial Representation -/

/-- Coordinate linear functional on `Fin N → 𝔽₂`. -/
def coordLin {N : ℕ} (i : Fin N) : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pi_eq_sum_single {N : ℕ} (x : Fin N → ZMod 2) :
    x = ∑ i : Fin N, x i • Pi.single i (1 : ZMod 2) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma f2Deriv_two_eq {E : Type*} [AddCommGroup E] (a b : E) (f : E → ZMod 2) (x : E) :
    f2Deriv a (f2Deriv b f) x = f (x + a + b) + f (x + a) + f (x + b) + f x := by
  simp only [f2Deriv]
  have h : x + a + b = x + b + a := by abel
  rw [h]; ring

lemma f2Deriv_three_eq {E : Type*} [AddCommGroup E] (a b c : E) (f : E → ZMod 2) (x : E) :
    f2Deriv a (f2Deriv b (f2Deriv c f)) x =
      f (x + a + b + c) + f (x + a + b) + f (x + a + c) + f (x + b + c) +
      f (x + a) + f (x + b) + f (x + c) + f x := by
  simp only [f2Deriv]
  have h1 : x + a + b + c = x + c + b + a := by abel
  have h2 : x + a + b = x + b + a := by abel
  have h3 : x + a + c = x + c + a := by abel
  have h4 : x + b + c = x + c + b := by abel
  rw [h1, h2, h3, h4]; ring

lemma isDegLe_two_apply {E : Type*} [AddCommGroup E] {f : E → ZMod 2}
    (hf : IsDegLe 2 f) (a b c : E) :
    f2Deriv a (f2Deriv b (f2Deriv c f)) = 0 := by
  simpa [f2DerivIter] using hf ![a, b, c]

lemma polarForm_self {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) (x : E) : polarForm f x x = 0 := by
  unfold polarForm
  rw [zmod2_vec_add_self]
  calc f 0 + f x + f x + f 0 = (f 0 + f 0) + (f x + f x) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_symm {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x y : E) :
    polarForm f x y = polarForm f y x := by
  unfold polarForm; rw [add_comm x y]; ring

lemma polarForm_zero_left {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (y : E) :
    polarForm f 0 y = 0 := by
  unfold polarForm; rw [zero_add]
  calc f y + f 0 + f y + f 0 = (f y + f y) + (f 0 + f 0) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_zero_right {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x : E) :
    polarForm f x 0 = 0 := by
  rw [polarForm_symm, polarForm_zero_left]

lemma polarForm_add_left {E : Type*} [AddCommGroup E] {f : E → ZMod 2} (hf : IsDegLe 2 f)
    (x₁ x₂ y : E) :
    polarForm f (x₁ + x₂) y = polarForm f x₁ y + polarForm f x₂ y := by
  have h := congrFun (isDegLe_two_apply hf x₁ x₂ y) 0
  rw [f2Deriv_three_eq] at h
  simp only [Pi.zero_apply, zero_add] at h
  unfold polarForm
  have hsum :
      (f (x₁ + x₂ + y) + f (x₁ + x₂) + f y + f 0) +
      (f (x₁ + y) + f x₁ + f y + f 0) +
      (f (x₂ + y) + f x₂ + f y + f 0) =
      f (x₁ + x₂ + y) + f (x₁ + x₂) + f (x₁ + y) + f (x₂ + y) +
      f x₁ + f x₂ + f y + f 0 := by
    calc (f (x₁ + x₂ + y) + f (x₁ + x₂) + f y + f 0) +
          (f (x₁ + y) + f x₁ + f y + f 0) +
          (f (x₂ + y) + f x₂ + f y + f 0)
        = f (x₁ + x₂ + y) + f (x₁ + x₂) + f (x₁ + y) + f (x₂ + y) +
          f x₁ + f x₂ + f y + f 0 + (f y + f y) + (f 0 + f 0) := by ring
      _ = _ := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  have hz : polarForm f (x₁ + x₂) y + (polarForm f x₁ y + polarForm f x₂ y) = 0 := by
    unfold polarForm; rw [← add_assoc, hsum, h]
  calc polarForm f (x₁ + x₂) y
      = polarForm f (x₁ + x₂) y + (polarForm f x₁ y + polarForm f x₂ y) +
        (polarForm f x₁ y + polarForm f x₂ y) := by rw [add_assoc, zmod2_add_self, add_zero]
    _ = polarForm f x₁ y + polarForm f x₂ y := by rw [hz, zero_add]

lemma polarForm_add_right {E : Type*} [AddCommGroup E] {f : E → ZMod 2} (hf : IsDegLe 2 f)
    (x y₁ y₂ : E) :
    polarForm f x (y₁ + y₂) = polarForm f x y₁ + polarForm f x y₂ := by
  rw [polarForm_symm, polarForm_add_left hf, polarForm_symm f y₁ x, polarForm_symm f y₂ x]

lemma polarForm_smul_left {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) (c : ZMod 2) (x y : E) :
    polarForm f (c • x) y = c * polarForm f x y := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [polarForm_zero_left]
  · simp

lemma polarForm_smul_right {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) (c : ZMod 2) (x y : E) :
    polarForm f x (c • y) = c * polarForm f x y := by
  rw [polarForm_symm, polarForm_smul_left, polarForm_symm]

lemma polarForm_sum_left {E ι : Type*} [AddCommGroup E] {f : E → ZMod 2} (hf : IsDegLe 2 f)
    (s : Finset ι) (v : ι → E) (y : E) :
    polarForm f (∑ i ∈ s, v i) y = ∑ i ∈ s, polarForm f (v i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polarForm_zero_left]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, polarForm_add_left hf, ih]

lemma polarForm_sum_right {E ι : Type*} [AddCommGroup E] {f : E → ZMod 2} (hf : IsDegLe 2 f)
    (x : E) (s : Finset ι) (v : ι → E) :
    polarForm f x (∑ i ∈ s, v i) = ∑ i ∈ s, polarForm f x (v i) := by
  rw [polarForm_symm, polarForm_sum_left hf]
  refine Finset.sum_congr rfl fun i _ => polarForm_symm _ _ _

lemma polarForm_add_fn {E : Type*} [AddCommGroup E] (f g : E → ZMod 2) (x y : E) :
    polarForm (f + g) x y = polarForm f x y + polarForm g x y := by
  unfold polarForm; simp only [Pi.add_apply]; ring

lemma polarForm_const {E : Type*} [AddCommGroup E] (c : ZMod 2) (x y : E) :
    polarForm (fun _ => c) x y = 0 := by
  unfold polarForm
  calc c + c + c + c = (c + c) + (c + c) := by ring
    _ = 0 := zmod2_add_self _

lemma polarForm_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2) (x y : E) :
    polarForm L x y = 0 := by
  unfold polarForm; simp only [map_add, map_zero, add_zero]
  calc L x + L y + L x + L y = (L x + L x) + (L y + L y) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_smul_fn {E : Type*} [AddCommGroup E] (c : ZMod 2) (f : E → ZMod 2) (x y : E) :
    polarForm (fun z => c * f z) x y = c * polarForm f x y := by
  unfold polarForm; ring

lemma polarForm_sum_fn {E ι : Type*} [AddCommGroup E] (s : Finset ι)
    (f : ι → E → ZMod 2) (x y : E) :
    polarForm (fun z => ∑ i ∈ s, f i z) x y = ∑ i ∈ s, polarForm (f i) x y := by
  unfold polarForm; simp only [← Finset.sum_add_distrib]

lemma polarForm_mul_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L₁ L₂ : E →ₗ[ZMod 2] ZMod 2) (x y : E) :
    polarForm (fun z => L₁ z * L₂ z) x y = L₁ x * L₂ y + L₂ x * L₁ y := by
  unfold polarForm; simp only [map_add, map_zero, mul_zero, add_zero]
  calc (L₁ x + L₁ y) * (L₂ x + L₂ y) + L₁ x * L₂ x + L₁ y * L₂ y
      = L₁ x * L₂ y + L₂ x * L₁ y + (L₁ x * L₂ x + L₁ x * L₂ x) + (L₁ y * L₂ y + L₁ y * L₂ y) := by ring
    _ = L₁ x * L₂ y + L₂ x * L₁ y := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]

lemma polarForm_comp_linear {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E']
    (Φ : E' →ₗ[ZMod 2] E) (f : E → ZMod 2) (x y : E') :
    polarForm (fun z => f (Φ z)) x y = polarForm f (Φ x) (Φ y) := by
  unfold polarForm; simp only [map_add, map_zero]

lemma polarForm_comp_affine {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E']
    (Φ : E' →ₗ[ZMod 2] E) (s : E) {f : E → ZMod 2} (hf : IsDegLe 2 f) (x y : E') :
    polarForm (fun z => f (Φ z + s)) x y = polarForm f (Φ x) (Φ y) := by
  have h := congrFun (isDegLe_two_apply hf s (Φ x) (Φ y)) 0
  rw [f2Deriv_three_eq] at h
  simp only [Pi.zero_apply, zero_add] at h
  have h1 : f (s + Φ x + Φ y) = f (Φ (x + y) + s) := by congr 1; rw [map_add]; abel
  have h2 : f (s + Φ x) = f (Φ x + s) := by congr 1; abel
  have h3 : f (s + Φ y) = f (Φ y + s) := by congr 1; abel
  rw [h1, h2, h3] at h
  unfold polarForm; simp only [map_zero, zero_add]
  have hsum :
      (f (Φ (x + y) + s) + f (Φ x + s) + f (Φ y + s) + f s) +
      (f (Φ x + Φ y) + f (Φ x) + f (Φ y) + f 0) = 0 := by
    calc _ = f (Φ (x + y) + s) + f (Φ x + s) + f (Φ y + s) + f (Φ x + Φ y) +
            f s + f (Φ x) + f (Φ y) + f 0 := by ring
      _ = 0 := h
  set A := f (Φ (x + y) + s) + f (Φ x + s) + f (Φ y + s) + f s
  set B := f (Φ x + Φ y) + f (Φ x) + f (Φ y) + f 0
  calc A = A + (B + B) := by rw [zmod2_add_self, add_zero]
    _ = (A + B) + B := by ring
    _ = B := by rw [hsum, zero_add]

lemma polarForm_eq_sum_polarMatrix {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2} (hf : IsDegLe 2 f)
    (x y : Fin N → ZMod 2) :
    polarForm f x y = ∑ i : Fin N, ∑ j : Fin N, x i * y j * polarMatrix f i j := by
  conv_lhs => rw [pi_eq_sum_single x, pi_eq_sum_single y]
  rw [polarForm_sum_left hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polarForm_sum_right hf]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [polarForm_smul_left, polarForm_smul_right]
  unfold polarMatrix; ring

/-- A function `f : E → 𝔽₂` has vanishing `polarForm` iff it is affine `L x + c`. -/
lemma polarForm_eq_zero_iff_affine {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) :
    polarForm f = 0 ↔ ∃ (L : E →ₗ[ZMod 2] ZMod 2) (c : ZMod 2), ∀ x, f x = L x + c := by
  constructor
  · intro hpf
    let L : E →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => f x + f 0
        map_add' := fun x y => by
          have h0 : f (x + y) + f x + f y + f 0 = 0 := congrFun (congrFun hpf x) y
          calc f (x + y) + f 0
              = f (x + y) + (f x + f x) + (f y + f y) + (f 0 + f 0) + f 0 := by
                  rw [zmod2_add_self, zmod2_add_self, zmod2_add_self, add_zero, add_zero, add_zero]
            _ = (f (x + y) + f x + f y + f 0) + (f x + f 0) + (f y + f 0) := by ring
            _ = (f x + f 0) + (f y + f 0) := by rw [h0, zero_add]
        map_smul' := fun a x => by
          rcases zmod2_eq_zero_or_one a with rfl | rfl
          · simp [zmod2_add_self]
          · simp }
    refine ⟨L, f 0, fun x => ?_⟩
    change f x = f x + f 0 + f 0
    rw [add_assoc, zmod2_add_self, add_zero]
  · rintro ⟨L, c, hf⟩
    funext x y
    change polarForm f x y = 0
    have heq : f = (fun z => L z) + (fun _ => c) := funext hf
    rw [heq, polarForm_add_fn, polarForm_linear, polarForm_const, add_zero]

/-- Explicit degree-`≤ 2` polynomial decomposition of any `IsDegLe 2 f` on `Fin N → 𝔽₂`. -/
lemma isDegLe_two_eq_quad_add_affine {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2}
    (hf : IsDegLe 2 f) :
    ∃ (L : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2),
      ∀ x, f x =
        (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          polarMatrix f i j * x i * x j) + L x + c := by
  let Q : (Fin N → ZMod 2) → ZMod 2 := fun x =>
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      polarMatrix f i j * x i * x j
  have hQ_deg : IsDegLe 2 Q := by
    refine isDegLe_sum Finset.univ _ fun i _ => isDegLe_sum _ _ fun j _ => ?_
    have h : (fun x : Fin N → ZMod 2 => polarMatrix f i j * x i * x j) =
        fun x => polarMatrix f i j * (coordLin i x * coordLin j x) := by
      funext x; simp [coordLin, mul_assoc]
    rw [h]
    exact isDegLe_smul _ (isDegLe_mul (isDegLe_linear 1 le_rfl _) (isDegLe_linear 1 le_rfl _))
  have hQ_polar : ∀ a b : Fin N, polarMatrix Q a b = polarMatrix f a b := by
    intro a b
    unfold polarMatrix
    rw [polarForm_sum_fn]
    have hinner : ∀ i : Fin N,
        polarForm (fun x => ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            polarMatrix f i j * x i * x j)
          (Pi.single a 1) (Pi.single b 1) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          polarMatrix f i j *
            ((Pi.single (M := fun _ => ZMod 2) a (1 : ZMod 2) i) *
             (Pi.single (M := fun _ => ZMod 2) b (1 : ZMod 2) j) +
             (Pi.single (M := fun _ => ZMod 2) a (1 : ZMod 2) j) *
             (Pi.single (M := fun _ => ZMod 2) b (1 : ZMod 2) i)) := by
      intro i
      rw [polarForm_sum_fn]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : (fun x : Fin N → ZMod 2 => polarMatrix f i j * x i * x j) =
          fun x => polarMatrix f i j * (coordLin i x * coordLin j x) := by
        funext x; simp [coordLin, mul_assoc]
      rw [hterm, polarForm_smul_fn, polarForm_mul_linear]; rfl
    simp_rw [hinner]
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [ne_of_lt hab, polarMatrix]
        · intro j hj hjb
          have hja : j ≠ a := ne_of_gt (Finset.mem_filter.mp hj).2
          simp [Pi.single_apply, hjb, hja]
        · intro hb; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩) hb
      · intro i _ hia
        refine Finset.sum_eq_zero fun j hj => ?_
        by_cases hib : i = b
        · have hjgt : b < j := hib ▸ (Finset.mem_filter.mp hj).2
          have hja : j ≠ a := ne_of_gt (lt_trans hab hjgt)
          simp [Pi.single_apply, hia, hja]
        · simp [Pi.single_apply, hia, hib]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · rw [polarForm_self]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      by_cases hia : i = a
      · subst hia; simp [ne_of_gt hij]
      · simp [Pi.single_apply, hia]
    · rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp [ne_of_gt hba, polarMatrix, polarForm_symm]
        · intro j hj hja
          have hjb : j ≠ b := ne_of_gt (Finset.mem_filter.mp hj).2
          simp [Pi.single_apply, hja, hjb]
        · intro ha; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hba⟩) ha
      · intro i _ hib
        refine Finset.sum_eq_zero fun j hj => ?_
        by_cases hia : i = a
        · have hjgt : a < j := hia ▸ (Finset.mem_filter.mp hj).2
          have hjb : j ≠ b := ne_of_gt (lt_trans hba hjgt)
          simp [Pi.single_apply, hib, hjb]
        · simp [Pi.single_apply, hib, hia]
      · intro hb; exact absurd (Finset.mem_univ b) hb
  have hdiff_pf : polarForm (f + Q) = 0 := by
    funext x y
    change polarForm (f + Q) x y = 0
    rw [polarForm_eq_sum_polarMatrix (isDegLe_add hf hQ_deg)]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have hij : polarMatrix (f + Q) i j = 0 := by
      unfold polarMatrix
      rw [polarForm_add_fn]
      change polarMatrix f i j + polarMatrix Q i j = 0
      rw [hQ_polar i j, zmod2_add_self]
    rw [hij, mul_zero]
  rcases (polarForm_eq_zero_iff_affine (f + Q)).mp hdiff_pf with ⟨L, c, hLc⟩
  refine ⟨L, c, fun x => ?_⟩
  have hx := hLc x
  simp only [Pi.add_apply] at hx
  calc f x = Q x + (f x + Q x) := by
        calc f x = f x + (Q x + Q x) := by rw [zmod2_add_self, add_zero]
          _ = Q x + (f x + Q x) := by ring
    _ = Q x + L x + c := by rw [hx, add_assoc]

/-! ### 3.2 Purely Linear Symplectic Basis Theorem over `𝔽₂` -/

/-- Pure homogeneous symplectic quadratic form `∑_{k < r} y_{2k} y_{2k+1}` on `𝔽₂^N`. -/
def sympQuad (N r : ℕ) (hr : 2 * r ≤ N) (y : Fin N → ZMod 2) : ZMod 2 :=
  ∑ k : Fin r, y ⟨2 * k.1, by omega⟩ * y ⟨2 * k.1 + 1, by omega⟩

lemma sympQuad_isDegLe_two {N r : ℕ} (hr : 2 * r ≤ N) :
    IsDegLe 2 (sympQuad N r hr) := by
  refine isDegLe_sum Finset.univ _ fun k _ => ?_
  exact isDegLe_mul (isDegLe_linear 1 le_rfl (coordLin ⟨2 * k.1, by omega⟩))
    (isDegLe_linear 1 le_rfl (coordLin ⟨2 * k.1 + 1, by omega⟩))

lemma polarForm_sympQuad {N r : ℕ} (hr : 2 * r ≤ N) (x y : Fin N → ZMod 2) :
    polarForm (sympQuad N r hr) x y =
      ∑ k : Fin r, (x ⟨2 * k.1, by omega⟩ * y ⟨2 * k.1 + 1, by omega⟩ +
                    x ⟨2 * k.1 + 1, by omega⟩ * y ⟨2 * k.1, by omega⟩) := by
  unfold sympQuad
  rw [polarForm_sum_fn]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact polarForm_mul_linear (coordLin ⟨2 * k.1, by omega⟩) (coordLin ⟨2 * k.1 + 1, by omega⟩) x y

/-- **Purely Linear Symplectic Basis Theorem:**
Every quadratic Boolean function `f : (Fin N → 𝔽₂) → 𝔽₂` (`IsDegLe 2 f`) is linearly equivalent
(with NO affine shift!) to `sympQuad N r hr y + α y + c` for some `2 * r ≤ N`, linear `α`, and `c`. -/
theorem symplectic_linear_basis :
    ∀ (N : ℕ) (f : (Fin N → ZMod 2) → ZMod 2), IsDegLe 2 f →
      ∃ (r : ℕ) (hr : 2 * r ≤ N) (Φ : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2))
        (α : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2),
        ∀ y : Fin N → ZMod 2, f (Φ y) = sympQuad N r hr y + α y + c := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
      intro f hf
      by_cases hpf0 : polarForm f = 0
      · rcases (polarForm_eq_zero_iff_affine f).mp hpf0 with ⟨α, c, hαc⟩
        refine ⟨0, Nat.zero_le N, LinearEquiv.refl (ZMod 2) _, α, c, fun y => ?_⟩
        simp [sympQuad, hαc]
      · -- Find a, b with polarForm f a b = 1
        have hex : ∃ a b : Fin N → ZMod 2, polarForm f a b = 1 := by
          by_contra hall
          push Not at hall
          apply hpf0
          funext a b
          change polarForm f a b = 0
          rcases zmod2_eq_zero_or_one (polarForm f a b) with h0 | h1
          · exact h0
          · exact absurd h1 (hall a b)
        rcases hex with ⟨a, b, hab⟩
        have hba : polarForm f b a = 1 := by rw [polarForm_symm, hab]
        have haa : polarForm f a a = 0 := polarForm_self f a
        have hbb : polarForm f b b = 0 := polarForm_self f b
        -- Symplectic orthogonal complement W = {z | polarForm f a z = 0 ∧ polarForm f b z = 0}
        let π : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
          { toFun := fun x i => if i = 0 then polarForm f b x else polarForm f a x
            map_add' := fun x₁ x₂ => by
              funext i; simp only [Pi.add_apply]; split_ifs <;> exact polarForm_add_right hf _ _ _
            map_smul' := fun c x => by
              funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              split_ifs <;> exact polarForm_smul_right _ _ _ _ }
        let W : Submodule (ZMod 2) (Fin N → ZMod 2) := LinearMap.ker π
        have hπ_surj : Function.Surjective π := by
          intro v
          refine ⟨v 0 • a + v 1 • b, ?_⟩
          funext i
          fin_cases i
          · simp [π, polarForm_add_right hf, polarForm_smul_right, hbb, hba]
          · simp [π, polarForm_add_right hf, polarForm_smul_right, haa, hab]
        have hW_dim_add : Module.finrank (ZMod 2) W + 2 = N := by
          have hrn := LinearMap.finrank_range_add_finrank_ker π
          rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top,
              Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
          change Module.finrank (ZMod 2) (LinearMap.ker π) + 2 = N
          omega
        have hN2 : 2 ≤ N := by omega
        have hW_dim : Module.finrank (ZMod 2) W = N - 2 := by omega
        let ψ : (Fin (N - 2) → ZMod 2) ≃ₗ[ZMod 2] W :=
          (Module.finBasisOfFinrankEq (ZMod 2) W hW_dim).equivFun.symm
        let f' : (Fin (N - 2) → ZMod 2) → ZMod 2 := fun z => f (ψ z).1
        have hf' : IsDegLe 2 f' := isDegLe_comp_linear (W.subtype.comp ψ.toLinearMap) hf
        obtain ⟨r', hr', Φ', α', c', hΦ'⟩ := ih (N - 2) (by omega) f' hf'
        have hmemW : ∀ x : Fin N → ZMod 2,
            x + polarForm f b x • a + polarForm f a x • b ∈ W := by
          intro x
          rw [LinearMap.mem_ker]
          funext i
          fin_cases i
          · simp [π, polarForm_add_right hf, polarForm_smul_right, hbb, hba, zmod2_add_self]
          · simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue,
              polarForm_add_right hf, polarForm_smul_right, haa, hab, mul_zero, mul_one,
              add_zero, Pi.zero_apply]
            exact zmod2_add_self _
        have hW_a : ∀ w : W, polarForm f a w.1 = 0 := fun w => by
          have h := congrFun (LinearMap.mem_ker.mp w.2) 1
          exact h
        have hW_b : ∀ w : W, polarForm f b w.1 = 0 := fun w => by
          have h := congrFun (LinearMap.mem_ker.mp w.2) 0
          exact h
        let tailVec : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin (N - 2) → ZMod 2) :=
          { toFun := fun y i => y ⟨i.1 + 2, by omega⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        let Φ : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2) :=
          { toFun := fun y =>
              y ⟨0, by omega⟩ • a + y ⟨1, by omega⟩ • b + (ψ (Φ' (tailVec y))).1
            invFun := fun x j =>
              if h0 : j.1 = 0 then polarForm f b x
              else if h1 : j.1 = 1 then polarForm f a x
              else (Φ'.symm (ψ.symm ⟨x + polarForm f b x • a + polarForm f a x • b, hmemW x⟩))
                ⟨j.1 - 2, by omega⟩
            map_add' := fun y₁ y₂ => by
              simp only [Pi.add_apply, add_smul, map_add, Submodule.coe_add]
              abel
            map_smul' := fun s y => by
              simp only [Pi.smul_apply, smul_eq_mul, mul_smul, map_smul, Submodule.coe_smul,
                smul_add, RingHom.id_apply]
            left_inv := fun y => by
              funext j
              set x := y ⟨0, by omega⟩ • a + y ⟨1, by omega⟩ • b + (ψ (Φ' (tailVec y))).1
              have hbx : polarForm f b x = y ⟨0, by omega⟩ := by
                simp only [x, polarForm_add_right hf, polarForm_smul_right, hba, hbb, hW_b,
                  mul_one, mul_zero, add_zero]
              have hax : polarForm f a x = y ⟨1, by omega⟩ := by
                simp only [x, polarForm_add_right hf, polarForm_smul_right, haa, hab, hW_a,
                  mul_one, mul_zero, zero_add, add_zero]
              dsimp only
              by_cases h0 : j.1 = 0
              · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
                rw [dite_eq_left h0, hj]
                exact hbx
              · by_cases h1 : j.1 = 1
                · have hj : j = ⟨1, by omega⟩ := Fin.ext h1
                  rw [dite_eq_right h0, dite_eq_left h1, hj]
                  exact hax
                · rw [dite_eq_right h0, dite_eq_right h1]
                  have hsub : (⟨x + polarForm f b x • a + polarForm f a x • b, hmemW x⟩ : W) =
                      ψ (Φ' (tailVec y)) := by
                    apply Subtype.ext
                    change x + polarForm f b x • a + polarForm f a x • b = (ψ (Φ' (tailVec y))).1
                    rw [hbx, hax]
                    dsimp only [x]
                    calc y ⟨0, by omega⟩ • a + y ⟨1, by omega⟩ • b + (ψ (Φ' (tailVec y))).1 +
                          y ⟨0, by omega⟩ • a + y ⟨1, by omega⟩ • b
                        = (y ⟨0, by omega⟩ • a + y ⟨0, by omega⟩ • a) +
                          (y ⟨1, by omega⟩ • b + y ⟨1, by omega⟩ • b) + (ψ (Φ' (tailVec y))).1 := by abel
                      _ = (ψ (Φ' (tailVec y))).1 := by
                          rw [zmod2_vec_add_self, zmod2_vec_add_self, zero_add, zero_add]
                  rw [hsub, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
                  change y ⟨j.1 - 2 + 2, _⟩ = y j
                  congr 1; apply Fin.ext; dsimp only; omega
            right_inv := fun x => by
              let z := Φ'.symm (ψ.symm ⟨x + polarForm f b x • a + polarForm f a x • b, hmemW x⟩)
              have htail : tailVec (fun j : Fin N =>
                  if h0 : j.1 = 0 then polarForm f b x
                  else if h1 : j.1 = 1 then polarForm f a x
                  else z ⟨j.1 - 2, by omega⟩) = z := by
                funext i
                change (if h0 : i.1 + 2 = 0 then polarForm f b x
                  else if h1 : i.1 + 2 = 1 then polarForm f a x
                  else z ⟨i.1 + 2 - 2, by omega⟩) = z i
                have h0 : ¬ i.1 + 2 = 0 := by omega
                have h1 : ¬ i.1 + 2 = 1 := by omega
                simp only [h0, h1, ↓reduceDIte]
                exact congrArg z (Fin.ext (Nat.add_sub_cancel i.1 2))
              dsimp only
              rw [htail]
              have hz : (ψ (Φ' z)).1 = x + polarForm f b x • a + polarForm f a x • b := by
                simp only [z, LinearEquiv.apply_symm_apply]
              have h10 : ¬ (1 : ℕ) = 0 := by omega
              simp only [h10, ↓reduceDIte, hz]
              calc polarForm f b x • a + polarForm f a x • b +
                    (x + polarForm f b x • a + polarForm f a x • b)
                  = x + (polarForm f b x • a + polarForm f b x • a) +
                    (polarForm f a x • b + polarForm f a x • b) := by abel
                _ = x := by rw [zmod2_vec_add_self, zmod2_vec_add_self, add_zero, add_zero] }
        -- Check polarForm (f ∘ Φ) = polarForm (sympQuad N (r' + 1) _)
        have hr1 : 2 * (r' + 1) ≤ N := by omega
        have hpf_eq : polarForm (fun y => f (Φ y) + sympQuad N (r' + 1) hr1 y) = 0 := by
          funext y z
          have hfn : (fun y => f (Φ y) + sympQuad N (r' + 1) hr1 y) =
              (fun y => f (Φ y)) + sympQuad N (r' + 1) hr1 := rfl
          change polarForm (fun y => f (Φ y) + sympQuad N (r' + 1) hr1 y) y z = 0
          rw [hfn, polarForm_add_fn, polarForm_sympQuad]
          have hcomp_pf : polarForm (fun y => f (Φ y)) y z = polarForm f (Φ y) (Φ z) :=
            polarForm_comp_linear Φ.toLinearMap f y z
          rw [hcomp_pf]
          have hΦ_pf : polarForm f (Φ y) (Φ z) =
              (y ⟨0, by omega⟩ * z ⟨1, by omega⟩ + y ⟨1, by omega⟩ * z ⟨0, by omega⟩) +
              polarForm f' (Φ' (tailVec y)) (Φ' (tailVec z)) := by
            change polarForm f
              (y ⟨0, by omega⟩ • a + y ⟨1, by omega⟩ • b + (ψ (Φ' (tailVec y))).1)
              (z ⟨0, by omega⟩ • a + z ⟨1, by omega⟩ • b + (ψ (Φ' (tailVec z))).1) = _
            have hWa_symm : ∀ w : W, polarForm f w.1 a = 0 := fun w => by
              rw [polarForm_symm]; exact hW_a w
            have hWb_symm : ∀ w : W, polarForm f w.1 b = 0 := fun w => by
              rw [polarForm_symm]; exact hW_b w
            simp only [polarForm_add_left hf, polarForm_add_right hf,
              polarForm_smul_left, polarForm_smul_right,
              haa, hab, hba, hbb, hW_a, hW_b, hWa_symm, hWb_symm,
              mul_zero, mul_one, zero_add, add_zero]
            have hf'pf : polarForm f (ψ (Φ' (tailVec y))).1 (ψ (Φ' (tailVec z))).1 =
                polarForm f' (Φ' (tailVec y)) (Φ' (tailVec z)) :=
              (polarForm_comp_linear (W.subtype.comp ψ.toLinearMap) f _ _).symm
            rw [hf'pf]; ring
          have hf'_pf : polarForm f' (Φ' (tailVec y)) (Φ' (tailVec z)) =
              ∑ k : Fin r', (tailVec y ⟨2 * k.1, by omega⟩ * tailVec z ⟨2 * k.1 + 1, by omega⟩ +
                tailVec y ⟨2 * k.1 + 1, by omega⟩ * tailVec z ⟨2 * k.1, by omega⟩) := by
            have hcomp : polarForm (fun w => f' (Φ' w)) (tailVec y) (tailVec z) =
                polarForm f' (Φ' (tailVec y)) (Φ' (tailVec z)) :=
              polarForm_comp_linear Φ'.toLinearMap f' (tailVec y) (tailVec z)
            rw [← hcomp]
            have hfn : (fun w => f' (Φ' w)) =
                (sympQuad (N - 2) r' hr' + fun w => α' w) + (fun _ => c') := funext hΦ'
            rw [hfn, polarForm_add_fn, polarForm_add_fn, polarForm_linear, polarForm_const,
                add_zero, add_zero, polarForm_sympQuad]
          have hsum_split :
              ∑ k : Fin (r' + 1), (y ⟨2 * k.1, by omega⟩ * z ⟨2 * k.1 + 1, by omega⟩ +
                y ⟨2 * k.1 + 1, by omega⟩ * z ⟨2 * k.1, by omega⟩) =
              (y ⟨0, by omega⟩ * z ⟨1, by omega⟩ + y ⟨1, by omega⟩ * z ⟨0, by omega⟩) +
              ∑ k : Fin r', (tailVec y ⟨2 * k.1, by omega⟩ * tailVec z ⟨2 * k.1 + 1, by omega⟩ +
                tailVec y ⟨2 * k.1 + 1, by omega⟩ * tailVec z ⟨2 * k.1, by omega⟩) := by
            rw [Fin.sum_univ_succ]
            congr 1
          rw [hΦ_pf, hf'_pf, hsum_split, zmod2_add_self]
        rcases (polarForm_eq_zero_iff_affine _).mp hpf_eq with ⟨α, c, hαc⟩
        refine ⟨r' + 1, hr1, Φ, α, c, fun y => ?_⟩
        have hy := hαc y
        calc f (Φ y) = sympQuad N (r' + 1) hr1 y + (f (Φ y) + sympQuad N (r' + 1) hr1 y) := by
              calc f (Φ y) = f (Φ y) + (sympQuad N (r' + 1) hr1 y + sympQuad N (r' + 1) hr1 y) := by
                    rw [zmod2_add_self, add_zero]
                _ = _ := by ring
          _ = sympQuad N (r' + 1) hr1 y + α y + c := by rw [hy, add_assoc]

/-! ### 3.3 Fourth Discrete Derivative Coefficient Extraction & Exterior Classification -/

/-- Fourth discrete derivative at `0` along basis directions `e_i, e_j, e_k, e_m`. -/
def deriv4Basis {N : ℕ} (f : (Fin N → ZMod 2) → ZMod 2) (i j k m : Fin N) : ZMod 2 :=
  f2DerivIter ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single m 1] f 0

lemma deriv4Basis_eq_zero_of_isDegLe3 {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2}
    (hf : IsDegLe 3 f) (i j k m : Fin N) : deriv4Basis f i j k m = 0 := by
  unfold deriv4Basis
  rw [hf ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single m 1]]
  rfl

lemma deriv4Basis_add {N : ℕ} (f g : (Fin N → ZMod 2) → ZMod 2) (i j k m : Fin N) :
    deriv4Basis (f + g) i j k m = deriv4Basis f i j k m + deriv4Basis g i j k m := by
  unfold deriv4Basis; rw [f2DerivIter_add]; rfl

lemma deriv4Basis_smul {N : ℕ} (c : ZMod 2) (f : (Fin N → ZMod 2) → ZMod 2) (i j k m : Fin N) :
    deriv4Basis (fun x => c * f x) i j k m = c * deriv4Basis f i j k m := by
  unfold deriv4Basis; rw [f2DerivIter_smul]

lemma deriv4Basis_sum {N : ℕ} {α : Type*} (s : Finset α)
    (f : α → (Fin N → ZMod 2) → ZMod 2) (i j k m : Fin N) :
    deriv4Basis (fun x => ∑ t ∈ s, f t x) i j k m = ∑ t ∈ s, deriv4Basis (f t) i j k m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact deriv4Basis_eq_zero_of_isDegLe3 (isDegLe_const 3 0) i j k m
  | insert a s ha ih =>
      have h1 : (fun x => ∑ t ∈ insert a s, f t x) = f a + (fun x => ∑ t ∈ s, f t x) := by
        funext x; simp [Finset.sum_insert ha]
      rw [h1, deriv4Basis_add, Finset.sum_insert ha, ih]

/-- Exact evaluation of the 4th basis derivative of a 4-variable monomial `y_p y_q y_s y_t`:
for pairwise distinct `i, j, k, m`, it equals `1` iff `{p, q, s, t} = {i, j, k, m}`, else `0`. -/
lemma deriv4Basis_monomial4 {N : ℕ} {i j k m : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (him : i ≠ m) (hjk : j ≠ k) (hjm : j ≠ m) (hkm : k ≠ m)
    (p q s t : Fin N) :
    deriv4Basis (fun y : Fin N → ZMod 2 => y p * y q * y s * y t) i j k m =
      if ({p, q, s, t} : Finset (Fin N)) = {i, j, k, m} then 1 else 0 := by
  -- Pull back along linear map ψ : (Fin 4 → 𝔽₂) →ₗ (Fin N → 𝔽₂) sending z ↦ z 0 • e_i + ...
  let ψ : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) :=
    { toFun := fun z =>
        z 0 • Pi.single i 1 + z 1 • Pi.single j 1 + z 2 • Pi.single k 1 + z 3 • Pi.single m 1
      map_add' := fun z₁ z₂ => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun c z => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
  have hψ0 : ψ (Pi.single 0 1) = Pi.single i 1 := by simp [ψ]
  have hψ1 : ψ (Pi.single 1 1) = Pi.single j 1 := by simp [ψ]
  have hψ2 : ψ (Pi.single 2 1) = Pi.single k 1 := by simp [ψ]
  have hψ3 : ψ (Pi.single 3 1) = Pi.single m 1 := by simp [ψ]
  let g : (Fin 4 → ZMod 2) → ZMod 2 := fun z => ψ z p * ψ z q * ψ z s * ψ z t
  have hpull : deriv4Basis (fun y : Fin N → ZMod 2 => y p * y q * y s * y t) i j k m =
      deriv4Basis g 0 1 2 3 := by
    unfold deriv4Basis
    have hc := congrFun (f2DerivIter_comp_linear ψ
      ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1]
      (fun y : Fin N → ZMod 2 => y p * y q * y s * y t)) 0
    have hv : (fun r : Fin 4 => ψ (![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1] r)) =
        ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single m 1] := by
      funext r; fin_cases r <;> simp [hψ0, hψ1, hψ2, hψ3]
    rw [hv, map_zero] at hc
    exact hc.symm
  rw [hpull]
  -- Evaluate ψ z a for any a ∈ Fin N
  have hcoord : ∀ a : Fin N,
      (∀ z, ψ z a = if a = i then z 0 else if a = j then z 1 else if a = k then z 2
        else if a = m then z 3 else 0) := by
    intro a z
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    by_cases h1 : a = i
    · subst h1; simp [hij, hik, him]
    · by_cases h2 : a = j
      · subst h2; simp [h1, hjk, hjm]
      · by_cases h3 : a = k
        · subst h3; simp [h1, h2, hkm]
        · by_cases h4 : a = m
          · subst h4; simp [h1, h2, h3]
          · simp [h1, h2, h3, h4]
  -- Helper: if any of {p,q,s,t} is outside {i,j,k,m}, g = 0
  have hzero_out : ∀ a : Fin N, a ∉ ({i, j, k, m} : Finset (Fin N)) → ∀ z, ψ z a = 0 := by
    intro a ha z
    rw [hcoord a z]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]
  -- Helper: deriv4Basis of z_a * z_b * z_c * z_d on Fin 4 (instantaneous algebraic proof!)
  have hfin4 : ∀ a b c d : Fin 4,
      deriv4Basis (fun z : Fin 4 → ZMod 2 => z a * z b * z c * z d) 0 1 2 3 =
        if ({a, b, c, d} : Finset (Fin 4)) = Finset.univ then 1 else 0 := by
    intro a b c d
    by_cases huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ
    · simp only [huniv, ↓reduceIte]
      have h0 : (0 : Fin 4) ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; simp
      have h1 : (1 : Fin 4) ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; simp
      have h2 : (2 : Fin 4) ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; simp
      have h3 : (3 : Fin 4) ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; simp
      have heq : (fun z : Fin 4 → ZMod 2 => z a * z b * z c * z d) =
          fun z => z 0 * z 1 * z 2 * z 3 := by
        funext z
        have hzero_iff : ∀ u : Fin 4, z u = 0 → z a * z b * z c * z d = 0 := fun u hu => by
          have hum : u ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hum
          rcases hum with rfl | rfl | rfl | rfl <;> simp [hu]
        rcases zmod2_eq_zero_or_one (z 0) with hz0 | hz0
        · rw [hzero_iff 0 hz0, hz0]; simp
        · rcases zmod2_eq_zero_or_one (z 1) with hz1 | hz1
          · rw [hzero_iff 1 hz1, hz1]; simp
          · rcases zmod2_eq_zero_or_one (z 2) with hz2 | hz2
            · rw [hzero_iff 2 hz2, hz2]; simp
            · rcases zmod2_eq_zero_or_one (z 3) with hz3 | hz3
              · rw [hzero_iff 3 hz3, hz3]; simp
              · have hall1 : ∀ u : Fin 4, z u = 1 := fun u => by
                  fin_cases u <;> assumption
                simp [hall1]
      rw [heq]
      decide
    · simp only [huniv, ↓reduceIte]
      have hex_miss : ∃ r : Fin 4, r ∉ ({a, b, c, d} : Finset (Fin 4)) := by
        by_contra h
        push Not at h
        apply huniv
        ext r; simp [h r]
      rcases hex_miss with ⟨r, hr⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      have hderiv_r : f2Deriv (Pi.single r (1 : ZMod 2))
          (fun z : Fin 4 → ZMod 2 => z a * z b * z c * z d) = 0 := by
        funext z
        simp only [f2Deriv, Pi.add_apply, Pi.zero_apply,
          Pi.single_eq_of_ne (M := fun _ => ZMod 2) (Ne.symm hr.1),
          Pi.single_eq_of_ne (M := fun _ => ZMod 2) (Ne.symm hr.2.1),
          Pi.single_eq_of_ne (M := fun _ => ZMod 2) (Ne.symm hr.2.2.1),
          Pi.single_eq_of_ne (M := fun _ => ZMod 2) (Ne.symm hr.2.2.2),
          add_zero, zmod2_add_self]
      let e0 : Fin 4 → ZMod 2 := Pi.single 0 1
      let e1 : Fin 4 → ZMod 2 := Pi.single 1 1
      let e2 : Fin 4 → ZMod 2 := Pi.single 2 1
      let e3 : Fin 4 → ZMod 2 := Pi.single 3 1
      unfold deriv4Basis
      change f2Deriv e0 (f2Deriv e1 (f2Deriv e2 (f2Deriv e3
          (fun z : Fin 4 → ZMod 2 => z a * z b * z c * z d)))) 0 = 0
      fin_cases r
      · change f2Deriv e0 (fun z : Fin 4 → ZMod 2 => z a * z b * z c * z d) = 0 at hderiv_r
        rw [f2Deriv_comm e0 e1, f2Deriv_comm e0 e2, f2Deriv_comm e0 e3,
            hderiv_r, f2Deriv_zero, f2Deriv_zero, f2Deriv_zero]; rfl
      · change f2Deriv e1 (fun z : Fin 4 → ZMod 2 => z a * z b * z c * z d) = 0 at hderiv_r
        rw [f2Deriv_comm e1 e2, f2Deriv_comm e1 e3,
            hderiv_r, f2Deriv_zero, f2Deriv_zero, f2Deriv_zero]; rfl
      · change f2Deriv e2 (fun z : Fin 4 → ZMod 2 => z a * z b * z c * z d) = 0 at hderiv_r
        rw [f2Deriv_comm e2 e3,
            hderiv_r, f2Deriv_zero, f2Deriv_zero, f2Deriv_zero]; rfl
      · change f2Deriv e3 (fun z : Fin 4 → ZMod 2 => z a * z b * z c * z d) = 0 at hderiv_r
        rw [hderiv_r, f2Deriv_zero, f2Deriv_zero, f2Deriv_zero]; rfl
  by_cases hsub : ({p, q, s, t} : Finset (Fin N)) = {i, j, k, m}
  · simp only [hsub, ↓reduceIte]
    -- Each of p, q, s, t lies in {i, j, k, m}; map to Fin 4
    let idxOf : Fin N → Fin 4 := fun a =>
      if a = i then 0 else if a = j then 1 else if a = k then 2 else 3
    have hmem_all : ∀ a ∈ ({p, q, s, t} : Finset (Fin N)),
        a = i ∨ a = j ∨ a = k ∨ a = m := by
      intro a ha
      rw [hsub] at ha
      simpa using ha
    have hψ_idx : ∀ a ∈ ({p, q, s, t} : Finset (Fin N)), ∀ z, ψ z a = z (idxOf a) := by
      intro a ha z
      rw [hcoord a z]
      rcases hmem_all a ha with rfl | rfl | rfl | rfl
      · simp [idxOf]
      · simp [idxOf, hij.symm]
      · simp [idxOf, hik.symm, hjk.symm]
      · simp [idxOf, him.symm, hjm.symm, hkm.symm]
    have hg_eq : g = fun z => z (idxOf p) * z (idxOf q) * z (idxOf s) * z (idxOf t) := by
      funext z
      dsimp only [g]
      rw [hψ_idx p (by simp) z, hψ_idx q (by simp) z, hψ_idx s (by simp) z, hψ_idx t (by simp) z]
    rw [hg_eq, hfin4]
    have huniv : ({idxOf p, idxOf q, idxOf s, idxOf t} : Finset (Fin 4)) = Finset.univ := by
      have himg : ({p, q, s, t} : Finset (Fin N)).image idxOf = {idxOf p, idxOf q, idxOf s, idxOf t} := by
        simp [Finset.image_insert]
      rw [← himg, hsub]
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
      fin_cases x
      · exact ⟨i, Or.inl rfl, by simp [idxOf]⟩
      · exact ⟨j, Or.inr (Or.inl rfl), by simp [idxOf, hij.symm]⟩
      · exact ⟨k, Or.inr (Or.inr (Or.inl rfl)), by simp [idxOf, hik.symm, hjk.symm]⟩
      · exact ⟨m, Or.inr (Or.inr (Or.inr rfl)), by simp [idxOf, him.symm, hjm.symm, hkm.symm]⟩
    simp [huniv]
  · simp only [hsub, ↓reduceIte]
    -- Either some element of {p,q,s,t} is outside {i,j,k,m} (so g = 0),
    -- or all are inside {i,j,k,m} so {idxOf p, idxOf q, idxOf s, idxOf t} ≠ univ
    by_cases hall : p ∈ ({i, j, k, m} : Finset (Fin N)) ∧ q ∈ ({i, j, k, m} : Finset (Fin N)) ∧
        s ∈ ({i, j, k, m} : Finset (Fin N)) ∧ t ∈ ({i, j, k, m} : Finset (Fin N))
    · let idxOf : Fin N → Fin 4 := fun a =>
        if a = i then 0 else if a = j then 1 else if a = k then 2 else 3
      have hψ_idx : ∀ a ∈ ({i, j, k, m} : Finset (Fin N)), ∀ z, ψ z a = z (idxOf a) := by
        intro a ha z
        rw [hcoord a z]
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · simp [idxOf]
        · simp [idxOf, hij.symm]
        · simp [idxOf, hik.symm, hjk.symm]
        · simp [idxOf, him.symm, hjm.symm, hkm.symm]
      have hg_eq : g = fun z => z (idxOf p) * z (idxOf q) * z (idxOf s) * z (idxOf t) := by
        funext z
        dsimp only [g]
        rw [hψ_idx p hall.1 z, hψ_idx q hall.2.1 z, hψ_idx s hall.2.2.1 z, hψ_idx t hall.2.2.2 z]
      rw [hg_eq, hfin4]
      have hne_univ : ({idxOf p, idxOf q, idxOf s, idxOf t} : Finset (Fin 4)) ≠ Finset.univ := by
        intro huniv
        apply hsub
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hall.1
          · exact hall.2.1
          · exact hall.2.2.1
          · exact hall.2.2.2
        · have hcard4 : ({i, j, k, m} : Finset (Fin N)).card = 4 := by
            simp [Finset.card_insert_of_notMem, hij, hik, him, hjk, hjm, hkm]
          have hcard_img : (({p, q, s, t} : Finset (Fin N)).image idxOf).card = 4 := by
            have himg : ({p, q, s, t} : Finset (Fin N)).image idxOf =
                {idxOf p, idxOf q, idxOf s, idxOf t} := by simp [Finset.image_insert]
            rw [himg, huniv]; decide
          have hle := Finset.card_image_le (s := ({p, q, s, t} : Finset (Fin N))) (f := idxOf)
          omega
      simp [hne_univ]
    · have hg0 : g = 0 := by
        funext z
        dsimp only [g]
        by_cases hp : p ∈ ({i, j, k, m} : Finset (Fin N))
        · by_cases hq : q ∈ ({i, j, k, m} : Finset (Fin N))
          · by_cases hs : s ∈ ({i, j, k, m} : Finset (Fin N))
            · have ht : t ∉ ({i, j, k, m} : Finset (Fin N)) := fun ht => hall ⟨hp, hq, hs, ht⟩
              rw [hzero_out t ht z]; simp
            · rw [hzero_out s hs z]; simp
          · rw [hzero_out q hq z]; simp
        · rw [hzero_out p hp z]; simp
      rw [hg0]
      exact deriv4Basis_eq_zero_of_isDegLe3 (isDegLe_const 3 0) 0 1 2 3

/-- Exterior wedge evaluation for `sympQuad N r hr * B` where `B = ∑_{s < t} b s t * y s * y t`:
1. Any non-paired `(s, t)` disjoint from some pair `{2p, 2p+1}` of `sympQuad` satisfies `b s t = 0`.
2. Any two pairs `{2p, 2p+1}` and `{2q, 2q+1}` (`p < q < r`) satisfy `b (2p) (2p+1) = b (2q) (2q+1)`. -/
lemma sympQuad_wedge_zero_extract {N r : ℕ} (hr : 2 * r ≤ N)
    (b : Fin N → Fin N → ZMod 2)
    (hdeg3 : IsDegLe 3 (fun y : Fin N → ZMod 2 =>
      sympQuad N r hr y *
        ∑ s : Fin N, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t), b s t * y s * y t)) :
    (∀ (p : Fin r) (s t : Fin N), s < t →
      s.1 ≠ 2 * p.1 → s.1 ≠ 2 * p.1 + 1 → t.1 ≠ 2 * p.1 → t.1 ≠ 2 * p.1 + 1 →
      (∀ q : Fin r, ¬ (s.1 = 2 * q.1 ∧ t.1 = 2 * q.1 + 1)) → b s t = 0) ∧
    (∀ (p q : Fin r), p < q →
      b ⟨2 * p.1, by omega⟩ ⟨2 * p.1 + 1, by omega⟩ =
      b ⟨2 * q.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩) := by
  let B : (Fin N → ZMod 2) → ZMod 2 := fun y =>
    ∑ s : Fin N, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t), b s t * y s * y t
  have hexpand : (fun y : Fin N → ZMod 2 => sympQuad N r hr y * B y) =
      fun y => ∑ p : Fin r, ∑ s : Fin N, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t),
        b s t * (y ⟨2 * p.1, by omega⟩ * y ⟨2 * p.1 + 1, by omega⟩ * y s * y t) := by
    funext y
    unfold sympQuad B
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  have hsum_zero : ∀ {i j k m : Fin N},
      i ≠ j → i ≠ k → i ≠ m → j ≠ k → j ≠ m → k ≠ m →
      ∑ p : Fin r, ∑ s : Fin N, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t),
        b s t * (if ({(⟨2 * p.1, by omega⟩ : Fin N), ⟨2 * p.1 + 1, by omega⟩, s, t} : Finset (Fin N)) =
            {i, j, k, m} then (1 : ZMod 2) else 0) = 0 := by
    intro i j k m hij hik him hjk hjm hkm
    have h0 := deriv4Basis_eq_zero_of_isDegLe3 hdeg3 i j k m
    rw [hexpand] at h0
    rw [deriv4Basis_sum] at h0
    simp_rw [deriv4Basis_sum, deriv4Basis_smul,
      deriv4Basis_monomial4 hij hik him hjk hjm hkm] at h0
    exact h0
  constructor
  · -- Part 1: non-paired (s, t) disjoint from pair p
    intro p s t hst hs0 hs1 ht0 ht1 hnotpair
    let i : Fin N := ⟨2 * p.1, by omega⟩
    let j : Fin N := ⟨2 * p.1 + 1, by omega⟩
    have hij : i ≠ j := fun h => by have := congrArg Fin.val h; simp [i, j] at this
    have his : i ≠ s := fun h => hs0 (congrArg Fin.val h).symm
    have hit : i ≠ t := fun h => ht0 (congrArg Fin.val h).symm
    have hjs : j ≠ s := fun h => hs1 (congrArg Fin.val h).symm
    have hjt : j ≠ t := fun h => ht1 (congrArg Fin.val h).symm
    have hst' : s ≠ t := ne_of_lt hst
    have h0 := hsum_zero hij his hit hjs hjt hst'
    rw [Finset.sum_eq_single p] at h0
    · rw [Finset.sum_eq_single s] at h0
      · rw [Finset.sum_eq_single t] at h0
        · simpa [i, j] using h0
        · intro t' ht' ht't
          have hst'_lt : s < t' := (Finset.mem_filter.mp ht').2
          have hne : ({i, j, s, t'} : Finset (Fin N)) ≠ {i, j, s, t} := by
            intro heq
            have htmem : t ∈ ({i, j, s, t'} : Finset (Fin N)) := by rw [heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at htmem
            rcases htmem with h | h | h | h
            · exact hit h.symm
            · exact hjt h.symm
            · exact hst' h.symm
            · exact ht't h.symm
          simp [i, j, hne]
        · intro ht_not; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hst⟩) ht_not
      · intro s' _ hs's
        refine Finset.sum_eq_zero fun t' ht' => ?_
        have hs't' : s' < t' := (Finset.mem_filter.mp ht').2
        have hne : ({i, j, s', t'} : Finset (Fin N)) ≠ {i, j, s, t} := by
          intro heq
          have hsmem : s ∈ ({i, j, s', t'} : Finset (Fin N)) := by rw [heq]; simp
          have htmem : t ∈ ({i, j, s', t'} : Finset (Fin N)) := by rw [heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsmem htmem
          have h1 : s = s' ∨ s = t' := by
            rcases hsmem with h | h | h | h
            · exact absurd h.symm his
            · exact absurd h.symm hjs
            · exact Or.inl h
            · exact Or.inr h
          have h2 : t = s' ∨ t = t' := by
            rcases htmem with h | h | h | h
            · exact absurd h.symm hit
            · exact absurd h.symm hjt
            · exact Or.inl h
            · exact Or.inr h
          rcases h1 with rfl | rfl
          · exact hs's rfl
          · rcases h2 with rfl | rfl
            · exact absurd (lt_trans hst hs't') (lt_irrefl _)
            · exact hst' rfl
        simp [i, j, hne]
      · intro hs_not; exact absurd (Finset.mem_univ s) hs_not
    · intro p' _ hp'p
      refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun t' _ => ?_
      have hne : ({(⟨2 * p'.1, by omega⟩ : Fin N), ⟨2 * p'.1 + 1, by omega⟩, s', t'} : Finset (Fin N)) ≠
          {i, j, s, t} := by
        intro heq
        have hp'0 : (⟨2 * p'.1, by omega⟩ : Fin N) ∈ ({i, j, s, t} : Finset (Fin N)) := by
          rw [← heq]; simp
        have hp'1 : (⟨2 * p'.1 + 1, by omega⟩ : Fin N) ∈ ({i, j, s, t} : Finset (Fin N)) := by
          rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp'0 hp'1
        have hne_p : p'.1 ≠ p.1 := fun h => hp'p (Fin.ext h)
        have h0_st : (⟨2 * p'.1, by omega⟩ : Fin N) = s ∨ (⟨2 * p'.1, by omega⟩ : Fin N) = t := by
          rcases hp'0 with h | h | h | h
          · have := congrArg Fin.val h; simp [i] at this; omega
          · have := congrArg Fin.val h; simp [j] at this; omega
          · exact Or.inl h
          · exact Or.inr h
        have h1_st : (⟨2 * p'.1 + 1, by omega⟩ : Fin N) = s ∨ (⟨2 * p'.1 + 1, by omega⟩ : Fin N) = t := by
          rcases hp'1 with h | h | h | h
          · have := congrArg Fin.val h; simp [i] at this; omega
          · have := congrArg Fin.val h; simp [j] at this; omega
          · exact Or.inl h
          · exact Or.inr h
        rcases h0_st with h0s | h0t <;> rcases h1_st with h1s | h1t
        · have := congrArg Fin.val (h0s.trans h1s.symm); simp at this
        · exact hnotpair p' ⟨(congrArg Fin.val h0s).symm, (congrArg Fin.val h1t).symm⟩
        · have hs_val : s.1 = 2 * p'.1 + 1 := (congrArg Fin.val h1s).symm
          have ht_val : t.1 = 2 * p'.1 := (congrArg Fin.val h0t).symm
          have : s.1 < t.1 := hst
          omega
        · have := congrArg Fin.val (h0t.trans h1t.symm); simp at this
      simp [hne]
    · intro hp_not; exact absurd (Finset.mem_univ p) hp_not
  · -- Part 2: paired terms for p < q < r must be equal
    intro p q hpq
    let i : Fin N := ⟨2 * p.1, by omega⟩
    let j : Fin N := ⟨2 * p.1 + 1, by omega⟩
    let k : Fin N := ⟨2 * q.1, by omega⟩
    let m : Fin N := ⟨2 * q.1 + 1, by omega⟩
    have hpq_lt : p.1 < q.1 := hpq
    have hij : i ≠ j := fun h => by have := congrArg Fin.val h; simp [i, j] at this
    have hik : i ≠ k := fun h => by have := congrArg Fin.val h; simp [i, k] at this; omega
    have him : i ≠ m := fun h => by have := congrArg Fin.val h; simp [i, m] at this; omega
    have hjk : j ≠ k := fun h => by have := congrArg Fin.val h; simp [j, k] at this; omega
    have hjm : j ≠ m := fun h => by have := congrArg Fin.val h; simp [j, m] at this; omega
    have hkm : k ≠ m := fun h => by have := congrArg Fin.val h; simp [k, m] at this
    have h0 := hsum_zero hij hik him hjk hjm hkm
    -- Only p' = p (with (s', t') = (k, m)) and p' = q (with (s', t') = (i, j)) survive!
    have hpair_eval : ∀ (u₁ u₂ u₃ u₄ : Fin N), u₁ < u₂ → u₃ < u₄ →
        u₁ ≠ u₃ → u₁ ≠ u₄ → u₂ ≠ u₃ → u₂ ≠ u₄ →
        (∑ s : Fin N, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t),
          b s t * (if ({u₁, u₂, s, t} : Finset (Fin N)) = {u₁, u₂, u₃, u₄} then (1 : ZMod 2) else 0)) =
        b u₃ u₄ := by
      intro a' b' c' d' hab' hcd' hac' had' hbc' hbd'
      rw [Finset.sum_eq_single c']
      · rw [Finset.sum_eq_single d']
        · simp
        · intro t' ht' ht'd
          have hne : ({a', b', c', t'} : Finset (Fin N)) ≠ {a', b', c', d'} := by
            intro heq
            have hdmem : d' ∈ ({a', b', c', t'} : Finset (Fin N)) := by rw [heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hdmem
            rcases hdmem with h | h | h | h
            · exact had' h.symm
            · exact hbd' h.symm
            · exact ne_of_lt hcd' h.symm
            · exact ht'd h.symm
          simp [hne]
        · intro hd_not; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ d', hcd'⟩) hd_not
      · intro s' _ hs'c
        refine Finset.sum_eq_zero fun t' ht' => ?_
        have hs't' : s' < t' := (Finset.mem_filter.mp ht').2
        have hne : ({a', b', s', t'} : Finset (Fin N)) ≠ {a', b', c', d'} := by
          intro heq
          have hcmem : c' ∈ ({a', b', s', t'} : Finset (Fin N)) := by rw [heq]; simp
          have hdmem : d' ∈ ({a', b', s', t'} : Finset (Fin N)) := by rw [heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcmem hdmem
          have h1 : c' = s' ∨ c' = t' := by
            rcases hcmem with h | h | h | h
            · exact absurd h.symm hac'
            · exact absurd h.symm hbc'
            · exact Or.inl h
            · exact Or.inr h
          have h2 : d' = s' ∨ d' = t' := by
            rcases hdmem with h | h | h | h
            · exact absurd h.symm had'
            · exact absurd h.symm hbd'
            · exact Or.inl h
            · exact Or.inr h
          rcases h1 with rfl | rfl
          · exact hs'c rfl
          · rcases h2 with rfl | rfl
            · exact absurd (lt_trans hcd' hs't') (lt_irrefl _)
            · exact ne_of_lt hcd' rfl
        simp [hne]
      · intro hc_not; exact absurd (Finset.mem_univ c') hc_not
    have hsplit_pq :
        ∑ p' : Fin r, ∑ s : Fin N, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t),
          b s t * (if ({(⟨2 * p'.1, by omega⟩ : Fin N), ⟨2 * p'.1 + 1, by omega⟩, s, t} : Finset (Fin N)) =
              {i, j, k, m} then (1 : ZMod 2) else 0) =
        b k m + b i j := by
      have hpq_ne : p ≠ q := ne_of_lt hpq
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq_ne.symm, Finset.mem_univ q⟩)]
      have hrest :
          ∑ p' ∈ (Finset.univ.erase p).erase q, ∑ s : Fin N,
            ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t),
              b s t * (if ({(⟨2 * p'.1, by omega⟩ : Fin N), ⟨2 * p'.1 + 1, by omega⟩, s, t} : Finset (Fin N)) =
                  {i, j, k, m} then (1 : ZMod 2) else 0) = 0 := by
        refine Finset.sum_eq_zero fun p' hp' => Finset.sum_eq_zero fun s _ =>
          Finset.sum_eq_zero fun t _ => ?_
        have hp'q : p'.1 ≠ q.1 := fun h => (Finset.mem_erase.mp hp').1 (Fin.ext h)
        have hp'p : p'.1 ≠ p.1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hp').2).1 (Fin.ext h)
        have hne : ({(⟨2 * p'.1, by omega⟩ : Fin N), ⟨2 * p'.1 + 1, by omega⟩, s, t} : Finset (Fin N)) ≠
            {i, j, k, m} := by
          intro heq
          have hmem : (⟨2 * p'.1, by omega⟩ : Fin N) ∈ ({i, j, k, m} : Finset (Fin N)) := by
            rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h | h <;>
            (have := congrArg Fin.val h; simp [i, j, k, m] at this; omega)
        simp [hne]
      rw [hrest, add_zero]
      have hij_lt : i < j := by change 2 * p.1 < 2 * p.1 + 1; omega
      have hkm_lt : k < m := by change 2 * q.1 < 2 * q.1 + 1; omega
      congr 1
      · exact hpair_eval i j k m hij_lt hkm_lt hik him hjk hjm
      · have heqset : ({i, j, k, m} : Finset (Fin N)) = {k, m, i, j} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        simp_rw [heqset]
        exact hpair_eval k m i j hkm_lt hij_lt hik.symm hjk.symm him.symm hjm.symm
    rw [hsplit_pq] at h0
    calc b i j = (b k m + b i j) + b k m := by
          calc b i j = (b k m + b k m) + b i j := by rw [zmod2_add_self, zero_add]
            _ = _ := by ring
      _ = b k m := by rw [h0, zero_add]

/-! ### 3.4 Step A Core Lemma: Two Homogeneous Parity Cuts Kill Any Deg-3 Product of Quadratics -/

/-- **Step A Core Lemma (Two-Cut Cubic Erasure):**
If `u, v : (Fin N → 𝔽₂) → 𝔽₂` have `deg(u) ≤ 2`, `deg(v) ≤ 2`, and `deg(u * v) ≤ 3`,
then there exist TWO homogeneous linear functionals `λ₁, λ₂ : (Fin N → 𝔽₂) →ₗ 𝔽₂`
such that on `K = ker λ₁ ⊓ ker λ₂`, `deg((u * v)|_K) ≤ 2`. -/
theorem stepA_single_cubic_two_cuts {N : ℕ} {u v : (Fin N → ZMod 2) → ZMod 2}
    (hu : IsDegLe 2 u) (hv : IsDegLe 2 v) (huv : IsDegLe 3 (fun x => u x * v x)) :
    ∃ (L₁ L₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      IsDegLe 2 (fun x : ↥(LinearMap.ker L₁ ⊓ LinearMap.ker L₂) => u x.1 * v x.1) := by
  -- Put u into purely linear symplectic coordinates y = Φ⁻¹ x: u (Φ y) = sympQuad N r hr y + α y + c₁
  obtain ⟨r, hr, Φ, α, c₁, huΦ⟩ := symplectic_linear_basis N u hu
  let v' : (Fin N → ZMod 2) → ZMod 2 := fun y => v (Φ y)
  have hv' : IsDegLe 2 v' := isDegLe_comp_linear Φ.toLinearMap hv
  obtain ⟨β, c₂, hv'poly⟩ := isDegLe_two_eq_quad_add_affine hv'
  let b : Fin N → Fin N → ZMod 2 := polarMatrix v'
  let A : (Fin N → ZMod 2) → ZMod 2 := sympQuad N r hr
  let B : (Fin N → ZMod 2) → ZMod 2 := fun y =>
    ∑ s : Fin N, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t), b s t * y s * y t
  have hA_deg : IsDegLe 2 A := sympQuad_isDegLe_two hr
  have hB_deg : IsDegLe 2 B := by
    refine isDegLe_sum Finset.univ _ fun s _ => isDegLe_sum _ _ fun t _ => ?_
    have h : (fun y : Fin N → ZMod 2 => b s t * y s * y t) =
        fun y => b s t * (coordLin s y * coordLin t y) := by funext y; simp [coordLin, mul_assoc]
    rw [h]
    exact isDegLe_smul _ (isDegLe_mul (isDegLe_linear 1 le_rfl _) (isDegLe_linear 1 le_rfl _))
  -- Helper: pull back two linear functionals from y-coords to x-coords via Φ⁻¹
  have finish_in_y : ∀ (μ₁ μ₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      IsDegLe 2 (fun y : ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) => u (Φ y.1) * v' y.1) →
      ∃ (L₁ L₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2),
        IsDegLe 2 (fun x : ↥(LinearMap.ker L₁ ⊓ LinearMap.ker L₂) => u x.1 * v x.1) := by
    intro μ₁ μ₂ hK
    let L₁ := μ₁.comp Φ.symm.toLinearMap
    let L₂ := μ₂.comp Φ.symm.toLinearMap
    refine ⟨L₁, L₂, ?_⟩
    let mapK : ↥(LinearMap.ker L₁ ⊓ LinearMap.ker L₂) →ₗ[ZMod 2]
        ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) :=
      { toFun := fun x => ⟨Φ.symm x.1, x.2.1, x.2.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add Φ.symm _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul Φ.symm _ _) }
    have heq : (fun x : ↥(LinearMap.ker L₁ ⊓ LinearMap.ker L₂) => u x.1 * v x.1) =
        fun x => (fun y : ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) => u (Φ y.1) * v' y.1) (mapK x) := by
      funext x
      simp [mapK, v']
    rw [heq]
    exact isDegLe_comp_linear mapK
      (f := fun y : ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) => u (Φ y.1) * v' y.1) hK
  -- Extract IsDegLe 3 (A * B) from IsDegLe 3 (u (Φ ·) * v')
  have hAB_deg3 : IsDegLe 3 (fun y => A y * B y) := by
    have huv' : IsDegLe 3 (fun y => u (Φ y) * v' y) :=
      isDegLe_comp_linear Φ.toLinearMap (f := fun x => u x * v x) huv
    have hrest : IsDegLe 3 (fun y =>
        A y * β y + c₂ * A y + α y * B y + α y * β y + c₂ * α y +
        c₁ * B y + c₁ * β y + c₁ * c₂) := by
      have h1 : IsDegLe 3 (fun y => A y * β y) := isDegLe_mul hA_deg (isDegLe_linear 1 le_rfl β)
      have h2 : IsDegLe 3 (fun y => c₂ * A y) := isDegLe_mono (by omega) (isDegLe_smul c₂ hA_deg)
      have h3 : IsDegLe 3 (fun y => α y * B y) := isDegLe_mul (isDegLe_linear 1 le_rfl α) hB_deg
      have h4 : IsDegLe 3 (fun y => α y * β y) :=
        isDegLe_mono (by omega) (isDegLe_mul (isDegLe_linear 1 le_rfl α) (isDegLe_linear 1 le_rfl β))
      have h5 : IsDegLe 3 (fun y => c₂ * α y) := isDegLe_smul c₂ (isDegLe_linear 3 (by omega) α)
      have h6 : IsDegLe 3 (fun y => c₁ * B y) := isDegLe_mono (by omega) (isDegLe_smul c₁ hB_deg)
      have h7 : IsDegLe 3 (fun y => c₁ * β y) := isDegLe_smul c₁ (isDegLe_linear 3 (by omega) β)
      have h8 : IsDegLe 3 (fun _ : Fin N → ZMod 2 => c₁ * c₂) := isDegLe_const 3 _
      exact isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_add
        (isDegLe_add (isDegLe_add h1 h2) h3) h4) h5) h6) h7) h8
    have hAB_eq : (fun y => A y * B y) =
        (fun y => u (Φ y) * v' y) +
        (fun y => A y * β y + c₂ * A y + α y * B y + α y * β y + c₂ * α y +
          c₁ * B y + c₁ * β y + c₁ * c₂) := by
      funext y
      simp only [Pi.add_apply, huΦ y, hv'poly y]
      change A y * B y = (A y + α y + c₁) * (B y + β y + c₂) + _
      set R := A y * β y + c₂ * A y + α y * B y + α y * β y + c₂ * α y +
        c₁ * B y + c₁ * β y + c₁ * c₂
      have hexp : (A y + α y + c₁) * (B y + β y + c₂) = A y * B y + R := by dsimp only [R]; ring
      rw [hexp, add_assoc, zmod2_add_self, add_zero]
    rw [hAB_eq]
    exact isDegLe_add huv' hrest
  -- Case split on Dickson half-rank r: r = 0, r = 1, r = 2, r ≥ 3
  rcases r with _ | _ | _ | r'
  · -- Case r = 0: A = 0, cut α = 0 makes u constant c₁
    refine finish_in_y α 0 ?_
    have heq : (fun y : ↥(LinearMap.ker α ⊓ LinearMap.ker (0 : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2)) =>
        u (Φ y.1) * v' y.1) = fun y => c₁ * v' y.1 := by
      funext y
      have hα0 : α y.1 = 0 := y.2.1
      rw [huΦ y.1]
      simp [sympQuad, hα0]
    rw [heq]
    exact isDegLe_smul c₁ (isDegLe_comp_linear (Submodule.subtype _) hv')
  · -- Case r = 1: A = y 0 * y 1, cuts y 0 = 0 and α = 0 make u constant c₁
    refine finish_in_y (coordLin ⟨0, by omega⟩) α ?_
    have heq : (fun y : ↥(LinearMap.ker (coordLin ⟨0, by omega⟩) ⊓ LinearMap.ker α) =>
        u (Φ y.1) * v' y.1) = fun y => c₁ * v' y.1 := by
      funext y
      have hy0 : y.1 ⟨0, by omega⟩ = 0 := y.2.1
      have hα0 : α y.1 = 0 := y.2.2
      rw [huΦ y.1]
      simp [sympQuad, hy0, hα0]
    rw [heq]
    exact isDegLe_smul c₁ (isDegLe_comp_linear (Submodule.subtype _) hv')
  · -- Case r = 2: A = y 0 * y 1 + y 2 * y 3
    have ⟨hnonpair, hpair⟩ := sympQuad_wedge_zero_extract hr b hAB_deg3
    -- All terms of B with t ≥ 4 vanish!
    have hout : ∀ s t : Fin N, s < t → 4 ≤ t.1 → b s t = 0 := by
      intro s t hst ht4
      -- Pick a pair p ∈ {0, 1} disjoint from {s, t} (t ≥ 4 is outside both pairs!)
      have hnotpair : ∀ q : Fin 2, ¬ (s.1 = 2 * q.1 ∧ t.1 = 2 * q.1 + 1) := by
        intro q ⟨_, hq⟩; omega
      by_cases hs01 : s.1 = 0 ∨ s.1 = 1
      · exact hnonpair ⟨1, by omega⟩ s t hst (by simp; omega) (by simp; omega)
          (by simp; omega) (by simp; omega) hnotpair
      · exact hnonpair ⟨0, by omega⟩ s t hst (by simp; omega) (by simp; omega)
          (by simp; omega) (by simp; omega) hnotpair
    let i0 : Fin N := ⟨0, by omega⟩
    let i1 : Fin N := ⟨1, by omega⟩
    let i2 : Fin N := ⟨2, by omega⟩
    let i3 : Fin N := ⟨3, by omega⟩
    have hb01_23 : b i0 i1 = b i2 i3 := hpair ⟨0, by omega⟩ ⟨1, by omega⟩ (by change (0 : ℕ) < 1; omega)
    -- Express B explicitly on {i0, i1, i2, i3}
    have hB_eq : ∀ y : Fin N → ZMod 2,
        B y = b i0 i1 * (y i0 * y i1 + y i2 * y i3) +
              b i0 i2 * (y i0 * y i2) + b i0 i3 * (y i0 * y i3) +
              b i1 i2 * (y i1 * y i2) + b i1 i3 * (y i1 * y i3) := by
      intro y
      have hsum_s : ∀ s : Fin N, 4 ≤ s.1 →
          ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t), b s t * y s * y t = 0 := by
        intro s hs
        refine Finset.sum_eq_zero fun t ht => ?_
        have hst : s < t := (Finset.mem_filter.mp ht).2
        rw [hout s t hst (by have : s.1 < t.1 := hst; omega)]; simp
      -- Restrict outer sum to {i0, i1, i2, i3}
      have hB_4 : B y =
          (∑ t ∈ Finset.univ.filter (fun t : Fin N => i0 < t), b i0 t * y i0 * y t) +
          (∑ t ∈ Finset.univ.filter (fun t : Fin N => i1 < t), b i1 t * y i1 * y t) +
          (∑ t ∈ Finset.univ.filter (fun t : Fin N => i2 < t), b i2 t * y i2 * y t) +
          (∑ t ∈ Finset.univ.filter (fun t : Fin N => i3 < t), b i3 t * y i3 * y t) := by
        unfold B
        let S4 : Finset (Fin N) := {i0, i1, i2, i3}
        have hsub_eq :
            ∑ s : Fin N, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t), b s t * y s * y t =
            ∑ s ∈ S4, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t), b s t * y s * y t := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S4) fun s _ hs => ?_
          apply hsum_s s
          by_contra hlt4
          push Not at hlt4
          apply hs
          simp only [S4, Finset.mem_insert, Finset.mem_singleton]
          have : s.1 = 0 ∨ s.1 = 1 ∨ s.1 = 2 ∨ s.1 = 3 := by omega
          rcases this with h | h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
        rw [hsub_eq]
        have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
        have h02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i0, i2] at this
        have h03 : i0 ≠ i3 := fun h => by have := congrArg Fin.val h; simp [i0, i3] at this
        have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i1, i2] at this
        have h13 : i1 ≠ i3 := fun h => by have := congrArg Fin.val h; simp [i1, i3] at this
        have h23 : i2 ≠ i3 := fun h => by have := congrArg Fin.val h; simp [i2, i3] at this
        simp only [S4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true, Finset.sum_singleton]
        ring
      -- Evaluate each of the 4 inner sums (only t < 4 contribute!)
      have eval_inner : ∀ (s : Fin N) (T : Finset (Fin N)),
          (∀ t : Fin N, s < t → t.1 < 4 → t ∈ T) →
          (∀ t ∈ T, s < t) →
          ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t), b s t * y s * y t =
            ∑ t ∈ T, b s t * y s * y t := by
        intro s T hcover hsubT
        symm
        refine Finset.sum_subset (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ t, hsubT t ht⟩) ?_
        intro t ht ht_not
        have hst : s < t := (Finset.mem_filter.mp ht).2
        have ht4 : 4 ≤ t.1 := by
          by_contra hlt4; push Not at hlt4
          exact ht_not (hcover t hst hlt4)
        rw [hout s t hst ht4]; simp
      have hS0 : ∑ t ∈ Finset.univ.filter (fun t : Fin N => i0 < t), b i0 t * y i0 * y t =
          b i0 i1 * y i0 * y i1 + b i0 i2 * y i0 * y i2 + b i0 i3 * y i0 * y i3 := by
        rw [eval_inner i0 {i1, i2, i3}
          (fun t ht hlt4 => by
            have : t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 := by
              have : 0 < t.1 := ht; omega
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases this with h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Fin.ext h)))
          (fun t ht => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl <;> simp [i0, i1, i2, i3])]
        have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i1, i2] at this
        have h13 : i1 ≠ i3 := fun h => by have := congrArg Fin.val h; simp [i1, i3] at this
        have h23 : i2 ≠ i3 := fun h => by have := congrArg Fin.val h; simp [i2, i3] at this
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          h12, h13, h23, or_self, not_false_eq_true, Finset.sum_singleton]
        ring
      have hS1 : ∑ t ∈ Finset.univ.filter (fun t : Fin N => i1 < t), b i1 t * y i1 * y t =
          b i1 i2 * y i1 * y i2 + b i1 i3 * y i1 * y i3 := by
        rw [eval_inner i1 {i2, i3}
          (fun t ht hlt4 => by
            have : t.1 = 2 ∨ t.1 = 3 := by have : 1 < t.1 := ht; omega
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases this with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h))
          (fun t ht => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> simp [i1, i2, i3])]
        have h23 : i2 ≠ i3 := fun h => by have := congrArg Fin.val h; simp [i2, i3] at this
        simp only [Finset.sum_insert, Finset.mem_singleton, h23, not_false_eq_true,
          Finset.sum_singleton]
      have hS2 : ∑ t ∈ Finset.univ.filter (fun t : Fin N => i2 < t), b i2 t * y i2 * y t =
          b i2 i3 * y i2 * y i3 := by
        rw [eval_inner i2 {i3}
          (fun t ht hlt4 => by
            have : t.1 = 3 := by have : 2 < t.1 := ht; omega
            simp only [Finset.mem_singleton]
            exact Fin.ext this)
          (fun t ht => by
            simp only [Finset.mem_singleton] at ht
            subst ht; simp [i2, i3])]
        simp
      have hS3 : ∑ t ∈ Finset.univ.filter (fun t : Fin N => i3 < t), b i3 t * y i3 * y t = 0 := by
        rw [eval_inner i3 ∅
          (fun t ht hlt4 => by have : 3 < t.1 := ht; omega)
          (fun t ht => absurd ht (Finset.notMem_empty t))]
        simp
      rw [hB_4, hS0, hS1, hS2, hS3, ← hb01_23]
      ring
    -- EXACT POINTWISE IDENTITY: A y * B y = (ℓB y + cB) * A y !
    let ℓB : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      (b i0 i2 + b i0 i3) • coordLin i0 +
      (b i1 i2 + b i1 i3) • coordLin i1 +
      (b i0 i2 + b i1 i2) • coordLin i2 +
      (b i0 i3 + b i1 i3) • coordLin i3
    let cB : ZMod 2 := b i0 i1 + b i0 i2 + b i0 i3 + b i1 i2 + b i1 i3
    have hA_eq : ∀ y : Fin N → ZMod 2, A y = y i0 * y i1 + y i2 * y i3 := fun y => by
      simp [A, sympQuad, Fin.sum_univ_two, i0, i1, i2, i3]
    have hAB_exact : ∀ y : Fin N → ZMod 2, A y * B y = (ℓB y + cB) * A y := by
      intro y
      rw [hA_eq y, hB_eq y]
      have h00 : y i0 * y i0 = y i0 := zmod2_mul_self _
      have h11 : y i1 * y i1 = y i1 := zmod2_mul_self _
      have h22 : y i2 * y i2 = y i2 := zmod2_mul_self _
      have h33 : y i3 * y i3 = y i3 := zmod2_mul_self _
      have hid02 : (y i0 * y i1 + y i2 * y i3) * (y i0 * y i2) =
          (y i0 + y i2 + 1) * (y i0 * y i1 + y i2 * y i3) := by
        calc (y i0 * y i1 + y i2 * y i3) * (y i0 * y i2)
            = (y i0 * y i0) * y i1 * y i2 + y i0 * (y i2 * y i2) * y i3 := by ring
          _ = y i0 * y i1 * y i2 + y i0 * y i2 * y i3 := by rw [h00, h22]
          _ = y i0 * y i1 * y i2 + y i0 * y i2 * y i3 +
              ((y i0 * y i1 + y i0 * y i1) + (y i2 * y i3 + y i2 * y i3)) := by
                rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
          _ = (y i0 * y i0) * y i1 + y i0 * y i2 * y i3 + y i2 * y i0 * y i1 + (y i2 * y i2) * y i3 +
              y i0 * y i1 + y i2 * y i3 := by rw [h00, h22]; ring
          _ = (y i0 + y i2 + 1) * (y i0 * y i1 + y i2 * y i3) := by ring
      have hid03 : (y i0 * y i1 + y i2 * y i3) * (y i0 * y i3) =
          (y i0 + y i3 + 1) * (y i0 * y i1 + y i2 * y i3) := by
        calc (y i0 * y i1 + y i2 * y i3) * (y i0 * y i3)
            = (y i0 * y i0) * y i1 * y i3 + y i0 * y i2 * (y i3 * y i3) := by ring
          _ = y i0 * y i1 * y i3 + y i0 * y i2 * y i3 := by rw [h00, h33]
          _ = y i0 * y i1 * y i3 + y i0 * y i2 * y i3 +
              ((y i0 * y i1 + y i0 * y i1) + (y i2 * y i3 + y i2 * y i3)) := by
                rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
          _ = (y i0 * y i0) * y i1 + y i0 * y i2 * y i3 + y i3 * y i0 * y i1 + y i2 * (y i3 * y i3) +
              y i0 * y i1 + y i2 * y i3 := by rw [h00, h33]; ring
          _ = (y i0 + y i3 + 1) * (y i0 * y i1 + y i2 * y i3) := by ring
      have hid12 : (y i0 * y i1 + y i2 * y i3) * (y i1 * y i2) =
          (y i1 + y i2 + 1) * (y i0 * y i1 + y i2 * y i3) := by
        calc (y i0 * y i1 + y i2 * y i3) * (y i1 * y i2)
            = y i0 * (y i1 * y i1) * y i2 + y i1 * (y i2 * y i2) * y i3 := by ring
          _ = y i0 * y i1 * y i2 + y i1 * y i2 * y i3 := by rw [h11, h22]
          _ = y i0 * y i1 * y i2 + y i1 * y i2 * y i3 +
              ((y i0 * y i1 + y i0 * y i1) + (y i2 * y i3 + y i2 * y i3)) := by
                rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
          _ = y i0 * (y i1 * y i1) + y i1 * y i2 * y i3 + y i2 * y i0 * y i1 + (y i2 * y i2) * y i3 +
              y i0 * y i1 + y i2 * y i3 := by rw [h11, h22]; ring
          _ = (y i1 + y i2 + 1) * (y i0 * y i1 + y i2 * y i3) := by ring
      have hid13 : (y i0 * y i1 + y i2 * y i3) * (y i1 * y i3) =
          (y i1 + y i3 + 1) * (y i0 * y i1 + y i2 * y i3) := by
        calc (y i0 * y i1 + y i2 * y i3) * (y i1 * y i3)
            = y i0 * (y i1 * y i1) * y i3 + y i1 * y i2 * (y i3 * y i3) := by ring
          _ = y i0 * y i1 * y i3 + y i1 * y i2 * y i3 := by rw [h11, h33]
          _ = y i0 * y i1 * y i3 + y i1 * y i2 * y i3 +
              ((y i0 * y i1 + y i0 * y i1) + (y i2 * y i3 + y i2 * y i3)) := by
                rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
          _ = y i0 * (y i1 * y i1) + y i1 * y i2 * y i3 + y i3 * y i0 * y i1 + y i2 * (y i3 * y i3) +
              y i0 * y i1 + y i2 * y i3 := by rw [h11, h33]; ring
          _ = (y i1 + y i3 + 1) * (y i0 * y i1 + y i2 * y i3) := by ring
      have hsq : (y i0 * y i1 + y i2 * y i3) * (y i0 * y i1 + y i2 * y i3) =
          y i0 * y i1 + y i2 * y i3 := zmod2_mul_self _
      set T := y i0 * y i1 + y i2 * y i3
      calc T * (b i0 i1 * T + b i0 i2 * (y i0 * y i2) + b i0 i3 * (y i0 * y i3) +
                b i1 i2 * (y i1 * y i2) + b i1 i3 * (y i1 * y i3))
          = b i0 i1 * (T * T) + b i0 i2 * (T * (y i0 * y i2)) + b i0 i3 * (T * (y i0 * y i3)) +
            b i1 i2 * (T * (y i1 * y i2)) + b i1 i3 * (T * (y i1 * y i3)) := by ring
        _ = b i0 i1 * T + b i0 i2 * ((y i0 + y i2 + 1) * T) + b i0 i3 * ((y i0 + y i3 + 1) * T) +
            b i1 i2 * ((y i1 + y i2 + 1) * T) + b i1 i3 * ((y i1 + y i3 + 1) * T) := by
              rw [hsq, hid02, hid03, hid12, hid13]
        _ = (ℓB y + cB) * T := by
            simp only [ℓB, cB, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              coordLin, LinearMap.coe_mk, AddHom.coe_mk]
            ring
    -- Two homogeneous cuts: μ₁ = α, μ₂ = β + ℓB!
    refine finish_in_y α (β + ℓB) ?_
    have heq : (fun y : ↥(LinearMap.ker α ⊓ LinearMap.ker (β + ℓB)) => u (Φ y.1) * v' y.1) =
        fun y => (cB + c₂) * A y.1 + c₁ * B y.1 + c₁ * β y.1 + c₁ * c₂ := by
      funext y
      have hα0 : α y.1 = 0 := y.2.1
      have hβℓ0 : β y.1 + ℓB y.1 = 0 := y.2.2
      rw [huΦ y.1, hv'poly y.1]
      change (A y.1 + α y.1 + c₁) * (B y.1 + β y.1 + c₂) = _
      rw [hα0, add_zero]
      calc (A y.1 + c₁) * (B y.1 + β y.1 + c₂)
          = A y.1 * B y.1 + β y.1 * A y.1 + c₂ * A y.1 + c₁ * B y.1 + c₁ * β y.1 + c₁ * c₂ := by ring
        _ = (ℓB y.1 + cB) * A y.1 + β y.1 * A y.1 + c₂ * A y.1 +
            c₁ * B y.1 + c₁ * β y.1 + c₁ * c₂ := by rw [hAB_exact y.1]
        _ = (β y.1 + ℓB y.1) * A y.1 + (cB + c₂) * A y.1 +
            c₁ * B y.1 + c₁ * β y.1 + c₁ * c₂ := by ring
        _ = (cB + c₂) * A y.1 + c₁ * B y.1 + c₁ * β y.1 + c₁ * c₂ := by rw [hβℓ0, zero_mul, zero_add]
    rw [heq]
    let inc := (LinearMap.ker α ⊓ LinearMap.ker (β + ℓB)).subtype
    exact isDegLe_add (isDegLe_add (isDegLe_add
      (isDegLe_smul (cB + c₂) (isDegLe_comp_linear inc hA_deg))
      (isDegLe_smul c₁ (isDegLe_comp_linear inc hB_deg)))
      (isDegLe_smul c₁ (isDegLe_comp_linear inc (isDegLe_linear 2 (by omega) β))))
      (isDegLe_const 2 _)
  · -- Case r = r' + 3 ≥ 3: B = 0 or B = A!
    have ⟨hnonpair, hpair⟩ := sympQuad_wedge_zero_extract hr b hAB_deg3
    -- Every non-paired (s, t) vanishes because there are ≥ 3 disjoint pairs in A!
    have hall_nonpair : ∀ s t : Fin N, s < t →
        (∀ q : Fin (r' + 3), ¬ (s.1 = 2 * q.1 ∧ t.1 = 2 * q.1 + 1)) → b s t = 0 := by
      intro s t hst hnotpair
      -- Find p ∈ {0, 1, 2} whose pair {2p, 2p+1} avoids both s and t
      have hp_ex : ∃ p : Fin (r' + 3),
          s.1 ≠ 2 * p.1 ∧ s.1 ≠ 2 * p.1 + 1 ∧ t.1 ≠ 2 * p.1 ∧ t.1 ≠ 2 * p.1 + 1 := by
        by_cases h0 : s.1 ≠ 0 ∧ s.1 ≠ 1 ∧ t.1 ≠ 0 ∧ t.1 ≠ 1
        · exact ⟨⟨0, by omega⟩, by simpa using h0⟩
        · by_cases h1 : s.1 ≠ 2 ∧ s.1 ≠ 3 ∧ t.1 ≠ 2 ∧ t.1 ≠ 3
          · exact ⟨⟨1, by omega⟩, by simpa using h1⟩
          · exact ⟨⟨2, by omega⟩, by simp; omega⟩
      rcases hp_ex with ⟨p, h1, h2, h3, h4⟩
      exact hnonpair p s t hst h1 h2 h3 h4 hnotpair
    let c0 : ZMod 2 := b ⟨0, by omega⟩ ⟨1, by omega⟩
    have hall_pair : ∀ q : Fin (r' + 3),
        b ⟨2 * q.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩ = c0 := by
      intro q
      by_cases hq0 : q.1 = 0
      · have h1 : (⟨2 * q.1, by omega⟩ : Fin N) = ⟨0, by omega⟩ := Fin.ext (by simp [hq0])
        have h2 : (⟨2 * q.1 + 1, by omega⟩ : Fin N) = ⟨1, by omega⟩ := Fin.ext (by simp [hq0])
        rw [h1, h2]
      · exact (hpair ⟨0, by omega⟩ q (by change 0 < q.1; omega)).symm
    -- Prove B y = c0 * A y for all y!
    have hB_eq : ∀ y : Fin N → ZMod 2, B y = c0 * A y := by
      intro y
      unfold B A sympQuad
      rw [Finset.mul_sum]
      -- Each pair q < r' + 3 gives s = 2q, t = 2q + 1
      let P_set : Finset (Fin N) := Finset.univ.image (fun q : Fin (r' + 3) => (⟨2 * q.1, by omega⟩ : Fin N))
      have houter :
          ∑ s : Fin N, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t), b s t * y s * y t =
          ∑ s ∈ P_set, ∑ t ∈ Finset.univ.filter (fun t : Fin N => s < t), b s t * y s * y t := by
        symm
        refine Finset.sum_subset (Finset.subset_univ P_set) fun s _ hs => ?_
        refine Finset.sum_eq_zero fun t ht => ?_
        have hst : s < t := (Finset.mem_filter.mp ht).2
        have hnp : ∀ q : Fin (r' + 3), ¬ (s.1 = 2 * q.1 ∧ t.1 = 2 * q.1 + 1) := by
          intro q ⟨hsq, _⟩
          apply hs
          exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, Fin.ext hsq.symm⟩
        rw [hall_nonpair s t hst hnp]; simp
      rw [houter, Finset.sum_image]
      · refine Finset.sum_congr rfl fun q _ => ?_
        let s : Fin N := ⟨2 * q.1, by omega⟩
        let t0 : Fin N := ⟨2 * q.1 + 1, by omega⟩
        rw [Finset.sum_eq_single t0]
        · rw [hall_pair q]; ring
        · intro t ht htt0
          have hst : s < t := (Finset.mem_filter.mp ht).2
          have hnp : ∀ q' : Fin (r' + 3), ¬ (s.1 = 2 * q'.1 ∧ t.1 = 2 * q'.1 + 1) := by
            intro q' ⟨h1, h2⟩
            have hqq' : q.1 = q'.1 := by simp [s] at h1; omega
            apply htt0
            exact Fin.ext (by simp [t0, h2, hqq'])
          rw [hall_nonpair s t hst hnp]; simp
        · intro ht0_not
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t0, by change 2 * q.1 < 2 * q.1 + 1; omega⟩)
            ht0_not
      · intro q₁ _ q₂ _ h
        exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
    rcases zmod2_eq_zero_or_one c0 with hc0 | hc0
    · -- B = 0: cut β = 0 makes v' constant c₂
      refine finish_in_y β 0 ?_
      have heq : (fun y : ↥(LinearMap.ker β ⊓ LinearMap.ker (0 : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2)) =>
          u (Φ y.1) * v' y.1) = fun y => c₂ * u (Φ y.1) := by
        funext y
        have hβ0 : β y.1 = 0 := y.2.1
        rw [hv'poly y.1]
        change u (Φ y.1) * (B y.1 + β y.1 + c₂) = c₂ * u (Φ y.1)
        rw [hB_eq y.1, hc0, zero_mul, hβ0, zero_add, zero_add, mul_comm]
      rw [heq]
      exact isDegLe_smul c₂ (isDegLe_comp_linear (Φ.toLinearMap.comp (Submodule.subtype _)) hu)
    · -- B = A: cut α + β = 0 makes v' = u(Φ ·) + (c₁ + c₂), so uv = (1 + c₁ + c₂) * u(Φ ·)
      refine finish_in_y (α + β) 0 ?_
      have heq : (fun y : ↥(LinearMap.ker (α + β) ⊓ LinearMap.ker (0 : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2)) =>
          u (Φ y.1) * v' y.1) = fun y => (1 + c₁ + c₂) * u (Φ y.1) := by
        funext y
        have hαβ : α y.1 + β y.1 = 0 := y.2.1
        have hβ_eq : β y.1 = α y.1 := by
          calc β y.1 = (α y.1 + β y.1) + α y.1 := by
                calc β y.1 = (α y.1 + α y.1) + β y.1 := by rw [zmod2_add_self, zero_add]
                  _ = _ := by ring
            _ = α y.1 := by rw [hαβ, zero_add]
        have hv_eq : v' y.1 = u (Φ y.1) + (c₁ + c₂) := by
          rw [hv'poly y.1, huΦ y.1]
          change B y.1 + β y.1 + c₂ = (A y.1 + α y.1 + c₁) + (c₁ + c₂)
          rw [hB_eq y.1, hc0, one_mul, hβ_eq]
          calc A y.1 + α y.1 + c₂
              = A y.1 + α y.1 + (c₁ + c₁) + c₂ := by rw [zmod2_add_self, add_zero]
            _ = _ := by ring
        rw [hv_eq]
        calc u (Φ y.1) * (u (Φ y.1) + (c₁ + c₂))
            = u (Φ y.1) * u (Φ y.1) + (c₁ + c₂) * u (Φ y.1) := by ring
          _ = u (Φ y.1) + (c₁ + c₂) * u (Φ y.1) := by rw [zmod2_mul_self]
          _ = (1 + c₁ + c₂) * u (Φ y.1) := by ring
      rw [heq]
      exact isDegLe_smul (1 + c₁ + c₂)
        (isDegLe_comp_linear (Φ.toLinearMap.comp (Submodule.subtype _)) hu)

/-! ### 3.5 General Quotient-Dimension Drop & Iterated Step A on Arbitrary-Depth Degree-3 Programs -/

/-- Dimension of the span of all wires of `P` restricted to a subspace `V`, modulo degree `≤ d`. -/
noncomputable def degQuotDimOn {N m : ℕ} (P : MCProgram N m) (d : ℕ)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1)))

/-- Helper: every gate wire `N + g` of an `MCProgram` is the product of two affine combinations
of earlier wires `< N + g`. -/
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
        have hlast : (⟨N + g, by omega⟩ : Fin (N + (g + 1))) = Fin.last (N + g) :=
          Fin.ext (by simp)
        have h1 : (MCProgram.gate prev line).wireZ2 (Fin.last (N + g)) x =
            line.lhs.evalZ2 (prev.allWires (fun j => z2ToBool (x j))) *
            line.rhs.evalZ2 (prev.allWires (fun j => z2ToBool (x j))) := by
          unfold MCProgram.wireZ2
          change boolToZ2 (Fin.snoc (α := fun _ => Bool)
            (prev.allWires (fun j => z2ToBool (x j)))
            (line.lhs.eval (prev.allWires (fun j => z2ToBool (x j))) &&
              line.rhs.eval (prev.allWires (fun j => z2ToBool (x j))))
            (Fin.last (N + g))) = _
          rw [Fin.snoc_last, boolToZ2_and]
          simp only [MCAffine.eval, boolToZ2_z2ToBool]
        rw [hlast, h1]
        simp only [MCAffine.evalZ2]
        have hprev_wire : ∀ j : Fin (N + g),
            boolToZ2 (prev.allWires (fun r => z2ToBool (x r)) j) =
            (MCProgram.gate prev line).wireZ2 ⟨j.1, by omega⟩ x := fun j => by
          have hcast : (⟨j.1, by omega⟩ : Fin (N + (g + 1))) = j.castSucc := Fin.ext rfl
          simp only [MCProgram.wireZ2, MCProgram.allWires, hcast, Fin.snoc_castSucc]
        simp_rw [hprev_wire]
      · have hlt : g < m' := by omega
        rcases mcProgram_gate_wire_eq_mul prev g hlt with ⟨L₁, L₂, hprev⟩
        refine ⟨L₁, L₂, fun x => ?_⟩
        have h1 : (MCProgram.gate prev line).wireZ2 ⟨N + g, by omega⟩ x =
            prev.wireZ2 ⟨N + g, by omega⟩ x := by
          have hcast : (⟨N + g, by omega⟩ : Fin (N + (m' + 1))) =
              Fin.castSucc (⟨N + g, by omega⟩ : Fin (N + m')) := Fin.ext rfl
          simp only [MCProgram.wireZ2, MCProgram.allWires, hcast, Fin.snoc_castSucc]
        rw [h1, hprev x]
        congr 1 <;>
          (congr 1; refine Finset.sum_congr rfl fun j _ => ?_;
           have h2 : (MCProgram.gate prev line).wireZ2 ⟨j.1, by omega⟩ x =
               prev.wireZ2 ⟨j.1, by omega⟩ x := by
             have hcast : (⟨j.1, by omega⟩ : Fin (N + (m' + 1))) =
                 Fin.castSucc (⟨j.1, by omega⟩ : Fin (N + m')) := Fin.ext rfl
             simp only [MCProgram.wireZ2, MCProgram.allWires, hcast, Fin.snoc_castSucc]
           rw [h2])

/-- Helper: every input wire `r < N` of an `MCProgram` is simply the coordinate projection `x r`. -/
lemma mcProgram_input_wire_eq {N : ℕ} :
    ∀ {m : ℕ} (P : MCProgram N m) (r : Fin N) (x : Fin N → ZMod 2),
      P.wireZ2 ⟨r.1, by omega⟩ x = x r
  | 0, .empty, r, x => by
      simp [MCProgram.wireZ2, MCProgram.allWires, boolToZ2_z2ToBool]
  | m' + 1, .gate prev line, r, x => by
      have hcast : (⟨r.1, by omega⟩ : Fin (N + (m' + 1))) =
          Fin.castSucc (⟨r.1, by omega⟩ : Fin (N + m')) := Fin.ext rfl
      have hstep : (MCProgram.gate prev line).wireZ2 ⟨r.1, by omega⟩ x =
          prev.wireZ2 ⟨r.1, by omega⟩ x := by
        simp only [MCProgram.wireZ2, MCProgram.allWires, hcast, Fin.snoc_castSucc]
      rw [hstep]
      exact mcProgram_input_wire_eq prev r x

/-- Monotonicity of `degQuotDimOn` under subspace restriction, with a strict drop (`+ 1 ≤`)
whenever some wire that was NOT degree `≤ d` on `V` becomes degree `≤ d` on `V₁ ≤ V`! -/
lemma degQuotDimOn_le_of_le {N m : ℕ} (P : MCProgram N m) (d : ℕ)
    {V₁ V : Submodule (ZMod 2) (Fin N → ZMod 2)} (hle : V₁ ≤ V) :
    degQuotDimOn P d V₁ ≤ degQuotDimOn P d V := by
  let inc : V₁ →ₗ[ZMod 2] V := Submodule.inclusion hle
  let pull : (V → ZMod 2) →ₗ[ZMod 2] (V₁ → ZMod 2) :=
    { toFun := fun f x => f (inc x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpull_deg : degLeSubmodule V d ≤ (degLeSubmodule V₁ d).comap pull := fun f hf =>
    isDegLe_comp_linear inc hf
  let Qmap : ((V → ZMod 2) ⧸ degLeSubmodule V d) →ₗ[ZMod 2]
      ((V₁ → ZMod 2) ⧸ degLeSubmodule V₁ d) :=
    Submodule.mapQ (degLeSubmodule V d) (degLeSubmodule V₁ d) pull hpull_deg
  let SV := Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1))
  let SV₁ := Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V₁ d) (fun x : V₁ => P.wireZ2 i x.1))
  have hmap : SV.map Qmap = SV₁ := by
    rw [Submodule.map_span]
    congr 1
    ext q
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rfl
  change Module.finrank (ZMod 2) SV₁ ≤ Module.finrank (ZMod 2) SV
  rw [← hmap]
  exact Submodule.finrank_map_le Qmap SV

lemma degQuotDimOn_strict_drop {N m : ℕ} (P : MCProgram N m) (d : ℕ)
    {V₁ V : Submodule (ZMod 2) (Fin N → ZMod 2)} (hle : V₁ ≤ V)
    (i₀ : Fin (N + m))
    (hnot : ¬ IsDegLe d (fun x : V => P.wireZ2 i₀ x.1))
    (hyes : IsDegLe d (fun x : V₁ => P.wireZ2 i₀ x.1)) :
    degQuotDimOn P d V₁ + 1 ≤ degQuotDimOn P d V := by
  let inc : V₁ →ₗ[ZMod 2] V := Submodule.inclusion hle
  let pull : (V → ZMod 2) →ₗ[ZMod 2] (V₁ → ZMod 2) :=
    { toFun := fun f x => f (inc x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpull_deg : degLeSubmodule V d ≤ (degLeSubmodule V₁ d).comap pull := fun f hf =>
    isDegLe_comp_linear inc hf
  let Qmap : ((V → ZMod 2) ⧸ degLeSubmodule V d) →ₗ[ZMod 2]
      ((V₁ → ZMod 2) ⧸ degLeSubmodule V₁ d) :=
    Submodule.mapQ (degLeSubmodule V d) (degLeSubmodule V₁ d) pull hpull_deg
  let SV := Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1))
  let SV₁ := Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V₁ d) (fun x : V₁ => P.wireZ2 i x.1))
  let R : SV →ₗ[ZMod 2] ((V₁ → ZMod 2) ⧸ degLeSubmodule V₁ d) := Qmap.domRestrict SV
  have hrange : LinearMap.range R = SV₁ := by
    have h1 : LinearMap.range R = SV.map Qmap := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map, R, LinearMap.domRestrict_apply]
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    rw [h1, Submodule.map_span]
    congr 1
    ext q
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rfl
  -- Witness nonzero element in ker R
  let q₀ : SV := ⟨Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i₀ x.1),
    Submodule.subset_span ⟨i₀, rfl⟩⟩
  have hq₀_ne : q₀ ≠ 0 := by
    intro h0
    have hval : Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i₀ x.1) = 0 :=
      congrArg Subtype.val h0
    rw [Submodule.Quotient.mk_eq_zero] at hval
    exact hnot hval
  have hq₀_ker : q₀ ∈ LinearMap.ker R := by
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (p := degLeSubmodule V₁ d) (fun x : V₁ => P.wireZ2 i₀ x.1) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact hyes
  have hker_pos : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker R) := by
    have hbot : LinearMap.ker R ≠ ⊥ := fun h => hq₀_ne (by rwa [h, Submodule.mem_bot] at hq₀_ker)
    have hne0 : Module.finrank (ZMod 2) (LinearMap.ker R) ≠ 0 := by
      intro h0
      exact hbot (Submodule.finrank_eq_zero.mp h0)
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker R
  rw [hrange] at hrn
  change Module.finrank (ZMod 2) SV₁ + 1 ≤ Module.finrank (ZMod 2) SV
  omega

lemma degQuotDimOn_top {N m : ℕ} (P : MCProgram N m) (d : ℕ) :
    degQuotDimOn P d (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) = degQuotDim P d := by
  let e : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) ≃ₗ[ZMod 2] (Fin N → ZMod 2) := Submodule.topEquiv
  let pullE : ((Fin N → ZMod 2) → ZMod 2) ≃ₗ[ZMod 2]
      ((⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) → ZMod 2) :=
    { toFun := fun f x => f (e x)
      invFun := fun g x => g (e.symm x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by funext x; simp
      right_inv := fun g => by funext x; simp }
  have hdeg_map : (degLeSubmodule (Fin N → ZMod 2) d).map pullE.toLinearMap =
      degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) d := by
    ext g
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact isDegLe_comp_linear e.toLinearMap hf
    · intro hg
      refine ⟨pullE.symm g, isDegLe_comp_linear e.symm.toLinearMap hg, pullE.apply_symm_apply g⟩
  let Qe : (((Fin N → ZMod 2) → ZMod 2) ⧸ degLeSubmodule (Fin N → ZMod 2) d) ≃ₗ[ZMod 2]
      (((⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) → ZMod 2) ⧸
        degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) d) :=
    Submodule.Quotient.equiv (degLeSubmodule (Fin N → ZMod 2) d)
      (degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) d) pullE hdeg_map
  have hspan_map :
      (Submodule.span (ZMod 2)
        (Set.range fun i : Fin (N + m) =>
          Submodule.Quotient.mk (p := degLeSubmodule (Fin N → ZMod 2) d) (P.wireZ2 i))).map
        Qe.toLinearMap =
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin (N + m) =>
          Submodule.Quotient.mk (p := degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) d)
            (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => P.wireZ2 i x.1)) := by
    rw [Submodule.map_span]
    congr 1
    ext q
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rfl
  unfold degQuotDimOn degQuotDim
  rw [← hspan_map]
  exact LinearEquiv.finrank_map_eq Qe _

/-- **Iterated Step A (Arbitrary-Depth Degree-3 Cubic Erasure Theorem):**
For ANY `m`-AND arbitrary-depth program `P : MCProgram N m` with `IsDegLeProgram 3 P`,
there exists a linear subspace `V ≤ 𝔽₂^N` of codimension `N - finrank V ≤ 2 * cubicSpanDim P`
on which **EVERY wire of `P` simultaneously has semantic Boolean degree `≤ 2`**! -/
theorem stepA_deg3_program_erasure {N m : ℕ} (P : MCProgram N m)
    (hdeg : IsDegLeProgram 3 P) :
    ∃ V : Submodule (ZMod 2) (Fin N → ZMod 2),
      N - Module.finrank (ZMod 2) V ≤ 2 * cubicSpanDim P ∧
      ∀ i : Fin (N + m), IsDegLe 2 (fun x : V => P.wireZ2 i x.1) := by
  classical
  -- Prove by induction on t for all subspaces V₀ with degQuotDimOn P 2 V₀ ≤ t
  have hgen : ∀ (t : ℕ) (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2)),
      degQuotDimOn P 2 V₀ ≤ t →
      ∃ V : Submodule (ZMod 2) (Fin N → ZMod 2),
        V ≤ V₀ ∧
        Module.finrank (ZMod 2) V₀ - Module.finrank (ZMod 2) V ≤ 2 * t ∧
        ∀ i : Fin (N + m), IsDegLe 2 (fun x : V => P.wireZ2 i x.1) := by
    intro t
    induction t with
    | zero =>
        intro V₀ ht0
        refine ⟨V₀, le_rfl, by omega, fun i => ?_⟩
        have hbot : Submodule.span (ZMod 2)
            (Set.range fun j : Fin (N + m) =>
              Submodule.Quotient.mk (p := degLeSubmodule V₀ 2) (fun x : V₀ => P.wireZ2 j x.1)) = ⊥ :=
          Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero ht0)
        have hmem : Submodule.Quotient.mk (p := degLeSubmodule V₀ 2)
            (fun x : V₀ => P.wireZ2 i x.1) ∈ (⊥ : Submodule (ZMod 2) _) := by
          rw [← hbot]; exact Submodule.subset_span ⟨i, rfl⟩
        rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hmem
        exact hmem
    | succ t ih =>
        intro V₀ ht
        by_cases hall : ∀ i : Fin (N + m), IsDegLe 2 (fun x : V₀ => P.wireZ2 i x.1)
        · exact ⟨V₀, le_rfl, by omega, hall⟩
        · -- Find the FIRST wire i₀ not of degree ≤ 2 on V₀
          have hex : ∃ k : ℕ, ∃ hk : k < N + m,
              ¬ IsDegLe 2 (fun x : V₀ => P.wireZ2 ⟨k, hk⟩ x.1) := by
            push Not at hall
            rcases hall with ⟨i, hi⟩
            exact ⟨i.1, i.isLt, hi⟩
          let k₀ := Nat.find hex
          have hk₀_spec : ∃ hk : k₀ < N + m, ¬ IsDegLe 2 (fun x : V₀ => P.wireZ2 ⟨k₀, hk⟩ x.1) :=
            Nat.find_spec hex
          rcases hk₀_spec with ⟨hk₀_lt, hk₀_not⟩
          have hk₀_min : ∀ k < k₀, ∀ hk : k < N + m,
              IsDegLe 2 (fun x : V₀ => P.wireZ2 ⟨k, hk⟩ x.1) := by
            intro k hlt hk
            by_contra hnot
            exact Nat.find_min hex hlt ⟨hk, hnot⟩
          -- k₀ cannot be an input wire (< N) because input wires are linear
          have hk₀_ge : N ≤ k₀ := by
            by_contra hltN
            push Not at hltN
            apply hk₀_not
            have heq : (fun x : V₀ => P.wireZ2 ⟨k₀, hk₀_lt⟩ x.1) =
                (coordLin ⟨k₀, hltN⟩).comp V₀.subtype := by
              funext x
              exact mcProgram_input_wire_eq P ⟨k₀, hltN⟩ x.1
            rw [heq]
            exact isDegLe_linear 2 (by omega) _
          let g := k₀ - N
          have hg_lt : g < m := by omega
          have hNg : N + g = k₀ := by omega
          rcases mcProgram_gate_wire_eq_mul P g hg_lt with ⟨L₁, L₂, hgate⟩
          let u : V₀ → ZMod 2 := fun x =>
            boolToZ2 L₁.const +
              ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1
          let v : V₀ → ZMod 2 := fun x =>
            boolToZ2 L₂.const +
              ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1
          have hu_deg2 : IsDegLe 2 u :=
            isDegLe_add (isDegLe_const 2 _)
              (isDegLe_sum Finset.univ _ fun j _ =>
                isDegLe_smul _ (hk₀_min j.1 (by omega) (by omega)))
          have hv_deg2 : IsDegLe 2 v :=
            isDegLe_add (isDegLe_const 2 _)
              (isDegLe_sum Finset.univ _ fun j _ =>
                isDegLe_smul _ (hk₀_min j.1 (by omega) (by omega)))
          have huv_eq : (fun x : V₀ => u x * v x) = fun x : V₀ => P.wireZ2 ⟨k₀, hk₀_lt⟩ x.1 := by
            funext x
            have hidx : (⟨N + g, by omega⟩ : Fin (N + m)) = ⟨k₀, hk₀_lt⟩ := Fin.ext hNg
            rw [← hidx, hgate x.1]
          have huv_deg3 : IsDegLe 3 (fun x : V₀ => u x * v x) := by
            rw [huv_eq]
            exact isDegLe_comp_linear V₀.subtype (hdeg ⟨k₀, hk₀_lt⟩)
          -- Transport u, v to Fin d → 𝔽₂ via basis of V₀ and apply Step A Core Lemma
          let d := Module.finrank (ZMod 2) V₀
          let eV₀ : V₀ ≃ₗ[ZMod 2] (Fin d → ZMod 2) := (Module.finBasis (ZMod 2) V₀).equivFun
          obtain ⟨μ₁, μ₂, hcut⟩ := stepA_single_cubic_two_cuts
            (u := fun z => u (eV₀.symm z)) (v := fun z => v (eV₀.symm z))
            (isDegLe_comp_linear eV₀.symm.toLinearMap (f := u) hu_deg2)
            (isDegLe_comp_linear eV₀.symm.toLinearMap (f := v) hv_deg2)
            (isDegLe_comp_linear eV₀.symm.toLinearMap (f := fun x : V₀ => u x * v x) huv_deg3)
          let L₁' : V₀ →ₗ[ZMod 2] ZMod 2 := μ₁.comp eV₀.toLinearMap
          let L₂' : V₀ →ₗ[ZMod 2] ZMod 2 := μ₂.comp eV₀.toLinearMap
          let K : Submodule (ZMod 2) V₀ := LinearMap.ker L₁' ⊓ LinearMap.ker L₂'
          let V₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := K.map V₀.subtype
          have hV₁_le : V₁ ≤ V₀ := Submodule.map_subtype_le V₀ K
          -- Bound codimension drop: finrank V₀ - finrank V₁ ≤ 2
          have hcodim : Module.finrank (ZMod 2) V₀ - Module.finrank (ZMod 2) V₁ ≤ 2 := by
            let π₂ : V₀ →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
              { toFun := fun x i => if i = 0 then L₁' x else L₂' x
                map_add' := fun _ _ => by
                  funext i; simp only [Pi.add_apply]; split_ifs <;> simp
                map_smul' := fun _ _ => by
                  funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
            have hker : LinearMap.ker π₂ = K := by
              ext x
              simp only [LinearMap.mem_ker, K, Submodule.mem_inf]
              constructor
              · intro hx
                exact ⟨by simpa [π₂] using congrFun hx 0, by simpa [π₂] using congrFun hx 1⟩
              · rintro ⟨h1, h2⟩
                funext i; fin_cases i <;> simp [π₂, h1, h2]
            have hrn := LinearMap.finrank_range_add_finrank_ker π₂
            have hrange_le : Module.finrank (ZMod 2) (LinearMap.range π₂) ≤ 2 := by
              have hle := Submodule.finrank_le (LinearMap.range π₂)
              simpa [Module.finrank_fin_fun] using hle
            have hV₁_dim : Module.finrank (ZMod 2) V₁ = Module.finrank (ZMod 2) K :=
              Submodule.finrank_map_subtype_eq V₀ K
            rw [hker] at hrn
            omega
          -- Wire ⟨k₀, hk₀_lt⟩ becomes IsDegLe 2 on V₁!
          have hk₀_yes : IsDegLe 2 (fun x : V₁ => P.wireZ2 ⟨k₀, hk₀_lt⟩ x.1) := by
            let toK : V₁ →ₗ[ZMod 2] ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) :=
              { toFun := fun x =>
                  let hx : ⟨x.1, hV₁_le x.2⟩ ∈ K := by
                    rcases x.2 with ⟨y, hy, hyx⟩
                    have : y = ⟨x.1, hV₁_le x.2⟩ := Subtype.ext hyx
                    rwa [← this]
                  ⟨eV₀ ⟨x.1, hV₁_le x.2⟩, hx.1, hx.2⟩
                map_add' := fun x₁ x₂ => Subtype.ext (by
                  change eV₀ (Submodule.inclusion hV₁_le (x₁ + x₂)) =
                    eV₀ (Submodule.inclusion hV₁_le x₁) + eV₀ (Submodule.inclusion hV₁_le x₂)
                  rw [map_add, map_add])
                map_smul' := fun c x => Subtype.ext (by
                  change eV₀ (Submodule.inclusion hV₁_le (c • x)) =
                    c • eV₀ (Submodule.inclusion hV₁_le x)
                  rw [map_smul, map_smul]) }
            have heq : (fun x : V₁ => P.wireZ2 ⟨k₀, hk₀_lt⟩ x.1) =
                fun x => (fun z : ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) =>
                  u (eV₀.symm z.1) * v (eV₀.symm z.1)) (toK x) := by
              funext x
              have h1 := congrFun huv_eq ⟨x.1, hV₁_le x.2⟩
              dsimp only [toK, LinearMap.coe_mk, AddHom.coe_mk]
              rw [LinearEquiv.symm_apply_apply]
              exact h1.symm
            rw [heq]
            exact isDegLe_comp_linear toK
              (f := fun z : ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) => u (eV₀.symm z.1) * v (eV₀.symm z.1))
              hcut
          -- Dimension strictly drops by ≥ 1!
          have hdrop := degQuotDimOn_strict_drop P 2 hV₁_le ⟨k₀, hk₀_lt⟩ hk₀_not hk₀_yes
          obtain ⟨V₂, hV₂_le, hV₂_codim, hV₂_deg⟩ := ih V₁ (by omega)
          refine ⟨V₂, le_trans hV₂_le hV₁_le, ?_, hV₂_deg⟩
          have hdim_le1 : Module.finrank (ZMod 2) V₁ ≤ Module.finrank (ZMod 2) V₀ :=
            Submodule.finrank_mono hV₁_le
          have hdim_le2 : Module.finrank (ZMod 2) V₂ ≤ Module.finrank (ZMod 2) V₁ :=
            Submodule.finrank_mono hV₂_le
          omega
  obtain ⟨V, _, hcodim, hdeg2⟩ := hgen (cubicSpanDim P) ⊤ (by rw [degQuotDimOn_top])
  have htop : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) = N := by
    rw [finrank_top, Module.finrank_fin_fun]
  rw [htop] at hcodim
  exact ⟨V, hcodim, hdeg2⟩

/-! ### 3.6 Sharpness Witness for Step A (`Test 8`): 0 Single Cuts Work, 2 Cuts Suffice -/

/-- **Step A Sharpness Witness (`Test 8`):**
On `𝔽₂⁶`, `u = x₀x₁ + x₂x₃ + x₄` and `v = x₀x₂ + x₁x₃ + x₅` satisfy `deg(u) ≤ 2`, `deg(v) ≤ 2`,
and `deg(u * v) ≤ 3`, yet NO single homogeneous parity cut reduces `u * v` to degree `≤ 2`,
whereas 2 cuts (`x₄ = 0`, `x₅ + x₀ + x₁ + x₂ + x₃ = 0`) do. -/
theorem stepA_two_cuts_sharp_witness :
    let u : (Fin 6 → ZMod 2) → ZMod 2 := fun x => x 0 * x 1 + x 2 * x 3 + x 4
    let v : (Fin 6 → ZMod 2) → ZMod 2 := fun x => x 0 * x 2 + x 1 * x 3 + x 5
    IsDegLe 2 u ∧ IsDegLe 2 v ∧ IsDegLe 3 (fun x => u x * v x) ∧
    (∀ L : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      ¬ IsDegLe 2 (fun x : LinearMap.ker L => u x.1 * v x.1)) ∧
    (∃ L₁ L₂ : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      IsDegLe 2 (fun x : ↥(LinearMap.ker L₁ ⊓ LinearMap.ker L₂) => u x.1 * v x.1)) := by
  intro u v
  have hu : IsDegLe 2 u :=
    isDegLe_add (isDegLe_add
      (isDegLe_mul (isDegLe_linear 1 le_rfl (coordLin 0)) (isDegLe_linear 1 le_rfl (coordLin 1)))
      (isDegLe_mul (isDegLe_linear 1 le_rfl (coordLin 2)) (isDegLe_linear 1 le_rfl (coordLin 3))))
      (isDegLe_linear 2 (by omega) (coordLin 4))
  have hv : IsDegLe 2 v :=
    isDegLe_add (isDegLe_add
      (isDegLe_mul (isDegLe_linear 1 le_rfl (coordLin 0)) (isDegLe_linear 1 le_rfl (coordLin 2)))
      (isDegLe_mul (isDegLe_linear 1 le_rfl (coordLin 1)) (isDegLe_linear 1 le_rfl (coordLin 3))))
      (isDegLe_linear 2 (by omega) (coordLin 5))
  -- Exact algebraic expansion: u * v has degree 3 (no degree-4 term!)
  have huv_eq : (fun x : Fin 6 → ZMod 2 => u x * v x) = fun x =>
      x 4 * (x 0 * x 2 + x 1 * x 3) +
      (x 5 + x 0 + x 1 + x 2 + x 3) * (x 0 * x 1 + x 2 * x 3) +
      x 4 * x 5 := by
    funext x
    dsimp only [u, v]
    have h0 := zmod2_mul_self (x 0)
    have h1 := zmod2_mul_self (x 1)
    have h2 := zmod2_mul_self (x 2)
    have h3 := zmod2_mul_self (x 3)
    have hA : (x 0 * x 1 + x 2 * x 3) * (x 0 * x 2 + x 1 * x 3) =
        (x 0 + x 1 + x 2 + x 3) * (x 0 * x 1 + x 2 * x 3) := by
      have h0123 : x 0 * x 1 * x 2 * x 3 + x 0 * x 1 * x 2 * x 3 = 0 := zmod2_add_self _
      have h01 : x 0 * x 1 + x 0 * x 1 = 0 := zmod2_add_self _
      have h23 : x 2 * x 3 + x 2 * x 3 = 0 := zmod2_add_self _
      calc (x 0 * x 1 + x 2 * x 3) * (x 0 * x 2 + x 1 * x 3)
          = (x 0 * x 0) * x 1 * x 2 + x 0 * (x 1 * x 1) * x 3 +
            x 0 * (x 2 * x 2) * x 3 + x 1 * x 2 * (x 3 * x 3) := by ring
        _ = x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3 := by
              rw [h0, h1, h2, h3]
        _ = (x 0 * x 1 + x 0 * x 1) + (x 2 * x 3 + x 2 * x 3) +
            x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3 := by
              rw [h01, h23, zero_add, zero_add]
        _ = (x 0 * x 0) * x 1 + x 0 * (x 1 * x 1) + (x 2 * x 2) * x 3 + x 2 * (x 3 * x 3) +
            x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3 := by
              rw [h0, h1, h2, h3]; ring
        _ = (x 0 + x 1 + x 2 + x 3) * (x 0 * x 1 + x 2 * x 3) := by ring
    calc (x 0 * x 1 + x 2 * x 3 + x 4) * (x 0 * x 2 + x 1 * x 3 + x 5)
        = (x 0 * x 1 + x 2 * x 3) * (x 0 * x 2 + x 1 * x 3) +
          x 4 * (x 0 * x 2 + x 1 * x 3) + x 5 * (x 0 * x 1 + x 2 * x 3) + x 4 * x 5 := by ring
      _ = x 4 * (x 0 * x 2 + x 1 * x 3) +
          (x 5 + x 0 + x 1 + x 2 + x 3) * (x 0 * x 1 + x 2 * x 3) + x 4 * x 5 := by
            rw [hA]; ring
  have huv : IsDegLe 3 (fun x => u x * v x) := by
    rw [huv_eq]
    have hL5 : IsDegLe 1 (fun x : Fin 6 → ZMod 2 => x 5 + x 0 + x 1 + x 2 + x 3) :=
      isDegLe_linear 1 le_rfl (coordLin 5 + coordLin 0 + coordLin 1 + coordLin 2 + coordLin 3)
    have hQ1 : IsDegLe 2 (fun x : Fin 6 → ZMod 2 => x 0 * x 2 + x 1 * x 3) :=
      isDegLe_add
        (isDegLe_mul (isDegLe_linear 1 le_rfl (coordLin 0)) (isDegLe_linear 1 le_rfl (coordLin 2)))
        (isDegLe_mul (isDegLe_linear 1 le_rfl (coordLin 1)) (isDegLe_linear 1 le_rfl (coordLin 3)))
    have hQ2 : IsDegLe 2 (fun x : Fin 6 → ZMod 2 => x 0 * x 1 + x 2 * x 3) :=
      isDegLe_add
        (isDegLe_mul (isDegLe_linear 1 le_rfl (coordLin 0)) (isDegLe_linear 1 le_rfl (coordLin 1)))
        (isDegLe_mul (isDegLe_linear 1 le_rfl (coordLin 2)) (isDegLe_linear 1 le_rfl (coordLin 3)))
    exact isDegLe_add (isDegLe_add
      (isDegLe_mul (isDegLe_linear 1 le_rfl (coordLin 4)) hQ1)
      (isDegLe_mul hL5 hQ2))
      (isDegLe_mono (by omega)
        (isDegLe_mul (isDegLe_linear 1 le_rfl (coordLin 4)) (isDegLe_linear 1 le_rfl (coordLin 5))))
  refine ⟨hu, hv, huv, ?_, ?_⟩
  · -- No single linear cut kills u * v to degree ≤ 2!
    intro L hquad
    let c : Fin 6 → ZMod 2 := fun i => L (Pi.single i 1)
    have hL_eq : ∀ x : Fin 6 → ZMod 2, L x = ∑ i : Fin 6, c i * x i := fun x => by
      conv_lhs => rw [pi_eq_sum_single x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    -- Show that for EVERY c : Fin 6 → 𝔽₂, there exist a, b, d ∈ ker(λ) whose 3rd derivative at 0 is 1!
    have hex_triple : ∀ c : Fin 6 → ZMod 2,
        ∃ a b d : Fin 6 → ZMod 2,
          (∑ i : Fin 6, c i * a i) = 0 ∧
          (∑ i : Fin 6, c i * b i) = 0 ∧
          (∑ i : Fin 6, c i * d i) = 0 ∧
          f2Deriv a (f2Deriv b (f2Deriv d (fun x => u x * v x))) 0 = 1 := by
      -- Explicit witness per 6-bit mask c (finite check over 64 values of c, zero native_decide!)
      intro c'
      -- First check: if c' 4 = 0, then either e_4 is in ker and pick a 2D subspace of {0,1,2,3} with B ≠ 0!
      -- Even cleaner: check all 64 cases by splitting c' 0..5 ∈ {0, 1} using a tiny closed-form witness!
      -- Wait: let's provide explicit witnesses for 3 cases covering ALL 64 c'!
      -- Case 1: c' 4 = 0 and c' 0 = 0 and c' 2 = 0 -> (e4, e0, e2) has 3rd deriv = 1!
      -- Actually, on 6 variables: 3rd deriv of u*v at (a, b, d) is the alternating trilinear form T(a, b, d)!
      -- Wait: for ANY vector c' ∈ 𝔽₂⁶, let's simply pick explicit (a, b, d) by case splitting on c' 4, c' 5!
      -- Wait: check T(a, b, d) on basis vectors:
      --   T(e4, e0, e2) = 1, T(e4, e1, e3) = 1
      --   T(e5, e0, e1) = 1, T(e5, e2, e3) = 1
      --   T(e0, e1, e2) = 1, T(e0, e1, e3) = 1, T(e0, e2, e3) = 1, T(e1, e2, e3) = 1
      -- Let's check for ANY c' : Fin 6 → ZMod 2 by fin_cases on each of the 6 coordinates? No, 64 cases
      -- is tiny if we split into a few clean algebraic cases!
      -- Let's check:
      -- Subcase A: c' 4 = 0. Then e4 ∈ ker!
      --   T(e4, b, d) = b 0 * d 2 + b 2 * d 0 + b 1 * d 3 + b 3 * d 1 (nondegenerate rank-4 symplectic form on {0,1,2,3}!).
      --   In a 4D space with a nondegenerate symplectic form, EVERY hyperplane (codim ≤ 1) has dim ≥ 3 > 2,
      --   so it CANNOT be isotropic! Thus ∃ b, d ∈ {0,1,2,3} ∩ ker with T(e4, b, d) = 1!
      --   Specifically:
      --     - if c' 0 = 0 ∧ c' 2 = 0: b = e0, d = e2!
      --     - if c' 1 = 0 ∧ c' 3 = 0: b = e1, d = e3!
      --     - if (c' 0 = 1 ∨ c' 2 = 1) ∧ (c' 1 = 1 ∨ c' 3 = 1):
      --       say c' 0 = 1 ∧ c' 1 = 1: b = e0 + e1, d = e2 + e3? Wait: if c' 2 + c' 3 = 0, use d = e2 + e3 -> T(e4, e0+e1, e2+e3) = 1+1 = 0!
      --       Instead: b = e0 + e1 (if c'0 = c'1 = 1), d = e2 (if c'2 = 0) -> T(e4, e0+e1, e2) = 1!
      -- Subcase B: c' 4 = 1. Then substitute x4 = c'0 x0 + c'1 x1 + c'2 x2 + c'3 x3 + c'5 x5!
      --   In fact, let's check both cleanly using a single explicit table or `decide` on Fin 6!
      --   Wait: `decide` (kernel-reduced, NOT `native_decide`!) over 64 choices of c' works in < 0.1s if
      --   we write an explicit witness function `wit : (Fin 6 → ZMod 2) → (Fin 6 → ZMod 2) × (Fin 6 → ZMod 2) × (Fin 6 → ZMod 2)`!
      let wit : (Fin 6 → ZMod 2) → (Fin 6 → ZMod 2) × (Fin 6 → ZMod 2) × (Fin 6 → ZMod 2) := fun c =>
        -- Pick from basis + pairwise sums (only 21 candidate vectors, or direct formula):
        -- Even simpler: direct 4-branch formula!
        let e : Fin 6 → Fin 6 → ZMod 2 := fun i => Pi.single i 1
        if c 4 = 0 then
          -- a = e 4 ∈ ker; find b, d ∈ span{e0,e1,e2,e3} ∩ ker with B(b, d) = 1
          if c 0 = 0 ∧ c 2 = 0 then (e 4, e 0, e 2)
          else if c 1 = 0 ∧ c 3 = 0 then (e 4, e 1, e 3)
          else if c 0 = 1 ∧ c 1 = 1 ∧ c 2 = 0 then (e 4, e 0 + e 1, e 2)
          else if c 0 = 1 ∧ c 1 = 1 ∧ c 3 = 0 then (e 4, e 0 + e 1, e 3)
          else if c 0 = 1 ∧ c 3 = 1 ∧ c 2 = 0 then (e 4, e 0 + e 3, e 2)
          else if c 0 = 1 ∧ c 3 = 1 ∧ c 1 = 0 then (e 4, e 0 + e 3, e 1)
          else if c 2 = 1 ∧ c 1 = 1 ∧ c 0 = 0 then (e 4, e 2 + e 1, e 0)
          else if c 2 = 1 ∧ c 1 = 1 ∧ c 3 = 0 then (e 4, e 2 + e 1, e 3)
          else if c 2 = 1 ∧ c 3 = 1 ∧ c 0 = 0 then (e 4, e 2 + e 3, e 0)
          else if c 2 = 1 ∧ c 3 = 1 ∧ c 1 = 0 then (e 4, e 2 + e 3, e 1)
          else (e 4, e 0 + e 1, e 1 + e 2) -- c0 = c1 = c2 = c3 = 1! T(e4, e0+e1, e1+e2) = 1!
        else if c 5 = 0 then
          -- a = e 5 ∈ ker; T(e5, b, d) = b0*d1 + b1*d0 + b2*d3 + b3*d2!
          if c 0 = 0 ∧ c 1 = 0 then (e 5, e 0, e 1)
          else if c 2 = 0 ∧ c 3 = 0 then (e 5, e 2, e 3)
          else if c 0 = 1 ∧ c 2 = 1 ∧ c 1 = 0 then (e 5, e 0 + e 2, e 1)
          else if c 0 = 1 ∧ c 2 = 1 ∧ c 3 = 0 then (e 5, e 0 + e 2, e 3)
          else if c 0 = 1 ∧ c 3 = 1 ∧ c 1 = 0 then (e 5, e 0 + e 3, e 1)
          else if c 0 = 1 ∧ c 3 = 1 ∧ c 2 = 0 then (e 5, e 0 + e 3, e 2)
          else if c 1 = 1 ∧ c 2 = 1 ∧ c 0 = 0 then (e 5, e 1 + e 2, e 0)
          else if c 1 = 1 ∧ c 2 = 1 ∧ c 3 = 0 then (e 5, e 1 + e 2, e 3)
          else if c 1 = 1 ∧ c 3 = 1 ∧ c 0 = 0 then (e 5, e 1 + e 3, e 0)
          else if c 1 = 1 ∧ c 3 = 1 ∧ c 2 = 0 then (e 5, e 1 + e 3, e 2)
          else (e 5, e 0 + e 2, e 1 + e 2) -- c0 = c1 = c2 = c3 = 1! T(e5, e0+e2, e1+e2) = 1!
        else
          -- c 4 = 1 and c 5 = 1! So e 4 + e 5 ∈ ker!
          -- T(e4 + e5, b, d) = (b0*d2+b2*d0+b1*d3+b3*d1) + (b0*d1+b1*d0+b2*d3+b3*d2)
          --   = (b0+b3)*(d1+d2) + (b1+b2)*(d0+d3) (wait: check! b0(d1+d2)+b1(d0+d3)+b2(d0+d3)+b3(d1+d2)!)
          -- Wait: that has rank 2 (kernel {e0+e3, e1+e2})!
          -- Better: use vectors b = e_i + c_i * e_4 ∈ ker (for i ∈ {0,1,2,3}) and e4 + e5 ∈ ker!
          -- Check: if c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 -> (e0, e1, e2): T = 1!
          -- What if we check T(e4+e5, b, d) when possible, and otherwise use (e0+c0*e4, e1+c1*e4, e2+c2*e4)?
          let v0 := e 0 + c 0 • e 4
          let v1 := e 1 + c 1 • e 4
          let v2 := e 2 + c 2 • e 4
          let v3 := e 3 + c 3 • e 4
          let w45 := e 4 + e 5
          -- Notice ALL 5 vectors v0, v1, v2, v3, w45 lie in ker(c) since c 4 = c 5 = 1!
          -- Pick whichever triple among them has T = 1:
          if f2Deriv v0 (f2Deriv v1 (f2Deriv v2 (fun x => u x * v x))) 0 = 1 then (v0, v1, v2)
          else if f2Deriv v0 (f2Deriv v1 (f2Deriv v3 (fun x => u x * v x))) 0 = 1 then (v0, v1, v3)
          else if f2Deriv v0 (f2Deriv v2 (f2Deriv v3 (fun x => u x * v x))) 0 = 1 then (v0, v2, v3)
          else if f2Deriv v1 (f2Deriv v2 (f2Deriv v3 (fun x => u x * v x))) 0 = 1 then (v1, v2, v3)
          else if f2Deriv w45 (f2Deriv v0 (f2Deriv v1 (fun x => u x * v x))) 0 = 1 then (w45, v0, v1)
          else if f2Deriv w45 (f2Deriv v0 (f2Deriv v2 (fun x => u x * v x))) 0 = 1 then (w45, v0, v2)
          else (w45, v1, v3)
      have hcheck : ∀ c : Fin 6 → ZMod 2,
          (∑ i : Fin 6, c i * (wit c).1 i) = 0 ∧
          (∑ i : Fin 6, c i * (wit c).2.1 i) = 0 ∧
          (∑ i : Fin 6, c i * (wit c).2.2 i) = 0 ∧
          f2Deriv (wit c).1 (f2Deriv (wit c).2.1 (f2Deriv (wit c).2.2 (fun x => u x * v x))) 0 = 1 := by
        -- Kernel-verified finite check over the 64 elements of Fin 6 → ZMod 2 (NO native_decide!)
        decide
      exact ⟨(wit c').1, (wit c').2.1, (wit c').2.2, hcheck c'⟩
    rcases hex_triple c with ⟨a, b, d, ha, hb, hd, h1⟩
    have ha_ker : a ∈ LinearMap.ker L := by rw [LinearMap.mem_ker, hL_eq]; exact ha
    have hb_ker : b ∈ LinearMap.ker L := by rw [LinearMap.mem_ker, hL_eq]; exact hb
    have hd_ker : d ∈ LinearMap.ker L := by rw [LinearMap.mem_ker, hL_eq]; exact hd
    have h0 := congrFun (isDegLe_two_apply hquad ⟨a, ha_ker⟩ ⟨b, hb_ker⟩ ⟨d, hd_ker⟩) 0
    have heq0 : f2Deriv (⟨a, ha_ker⟩ : LinearMap.ker L)
        (f2Deriv ⟨b, hb_ker⟩ (f2Deriv ⟨d, hd_ker⟩ (fun x : LinearMap.ker L => u x.1 * v x.1))) 0 =
        f2Deriv a (f2Deriv b (f2Deriv d (fun x => u x * v x))) 0 := by
      simp only [f2Deriv_three_eq]; rfl
    rw [heq0, h1] at h0
    change (1 : ZMod 2) = 0 at h0
    exact absurd h0 (by decide)
  · -- 2 cuts suffice: x 4 = 0 and x 5 + x 0 + x 1 + x 2 + x 3 = 0!
    refine ⟨coordLin 4, coordLin 5 + coordLin 0 + coordLin 1 + coordLin 2 + coordLin 3, ?_⟩
    have heq : (fun x : ↥(LinearMap.ker (coordLin 4) ⊓
        LinearMap.ker (coordLin 5 + coordLin 0 + coordLin 1 + coordLin 2 + coordLin 3)) =>
        u x.1 * v x.1) = 0 := by
      funext x
      have hx4 : x.1 4 = 0 := x.2.1
      have hx5 : x.1 5 + x.1 0 + x.1 1 + x.1 2 + x.1 3 = 0 := x.2.2
      have h := congrFun huv_eq x.1
      change u x.1 * v x.1 = 0
      rw [h, hx4, hx5]
      simp
    rw [heq]
    exact isDegLe_const 2 0

/-! ## Section 4: [MAIN THEOREM] Light-Fiber Deg-2 Bridge, Pullback Circuit, & `R_{𝔽₂}(MM_k) ≤ 2m` -/

/-! ### 4.1 Light-Fiber Proof of `deg2_product_polarForm_step` & `deg2_mc_f2mm_ge_half_tensor_rank` -/

/-- Any rank-`≥ 4` quadratic `sympQuad N r hr y + α y + c` (`r ≥ 2`) has Hamming weight
strictly greater than `2^N / 4` (in fact `≥ 6 * 2^(N - 4) = (3/8) * 2^N`). -/
lemma sympQuad_weight_gt_quarter {N r : ℕ} (hr : 2 * r ≤ N) (hr2 : 2 ≤ r)
    (α : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) :
    2 ^ N < 4 * (Finset.univ.filter fun y : Fin N → ZMod 2 =>
      sympQuad N r hr y + α y + c = 1).card := by
  have hN4 : 4 ≤ N := by omega
  -- 4-bit slice bound: for ALL (a₀, a₁, a₂, a₃, c'), wt(z₀z₁ + z₂z₃ + a·z + c') ≥ 6!
  have hslice4 : ∀ (a0 a1 a2 a3 c' : ZMod 2),
      6 ≤ (Finset.univ.filter fun z : Fin 4 → ZMod 2 =>
        z 0 * z 1 + z 2 * z 3 + a0 * z 0 + a1 * z 1 + a2 * z 2 + a3 * z 3 + c' = 1).card := by
    decide
  -- Decompose Fin N → ZMod 2 ≃ (Fin 4 → ZMod 2) × (Fin (N - 4) → ZMod 2)
  let splitEquiv : (Fin N → ZMod 2) ≃ (Fin 4 → ZMod 2) × (Fin (N - 4) → ZMod 2) :=
    { toFun := fun y => (fun i => y ⟨i.1, by omega⟩, fun j => y ⟨j.1 + 4, by omega⟩)
      invFun := fun p k =>
        if hk : k.1 < 4 then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - 4, by omega⟩
      left_inv := fun y => by
        funext k
        by_cases hk : k.1 < 4
        · simp [hk]
        · simp only [hk, ↓reduceDIte]
          exact congrArg y (Fin.ext (by dsimp only; omega))
      right_inv := fun ⟨z, w⟩ => by
        apply Prod.ext
        · funext i; simp [i.isLt]
        · funext j
          have hj : ¬ j.1 + 4 < 4 := by omega
          simp only [hj, ↓reduceDIte]
          exact congrArg w (Fin.ext (Nat.add_sub_cancel j.1 4)) }
  let a0 : ZMod 2 := α (Pi.single ⟨0, by omega⟩ 1)
  let a1 : ZMod 2 := α (Pi.single ⟨1, by omega⟩ 1)
  let a2 : ZMod 2 := α (Pi.single ⟨2, by omega⟩ 1)
  let a3 : ZMod 2 := α (Pi.single ⟨3, by omega⟩ 1)
  -- For each tail w, express q (splitEquiv.symm (z, w)) as z₀z₁ + z₂z₃ + a·z + c'(w)
  let cTail : (Fin (N - 4) → ZMod 2) → ZMod 2 := fun w =>
    (∑ k : Fin r, if hk : 2 ≤ k.1 then
      w ⟨2 * k.1 - 4, by omega⟩ * w ⟨2 * k.1 + 1 - 4, by omega⟩ else 0) +
    (∑ j : Fin (N - 4), α (Pi.single ⟨j.1 + 4, by omega⟩ 1) * w j) + c
  have hq_split : ∀ (z : Fin 4 → ZMod 2) (w : Fin (N - 4) → ZMod 2),
      sympQuad N r hr (splitEquiv.symm (z, w)) + α (splitEquiv.symm (z, w)) + c =
        z 0 * z 1 + z 2 * z 3 + a0 * z 0 + a1 * z 1 + a2 * z 2 + a3 * z 3 + cTail w := by
    intro z w
    let y := splitEquiv.symm (z, w)
    have hy_lt : ∀ i : Fin 4, y ⟨i.1, by omega⟩ = z i := fun i => by
      simp [y, splitEquiv, i.isLt]
    have hy_ge : ∀ (k : Fin N) (_ : 4 ≤ k.1), y k = w ⟨k.1 - 4, by have := k.isLt; omega⟩ := fun k hk => by
      have hnot : ¬ k.1 < 4 := by omega
      simp [y, splitEquiv, hnot]
    -- Split sympQuad N r hr y into k = 0, k = 1, and k ≥ 2
    have hS : sympQuad N r hr y = z 0 * z 1 + z 2 * z 3 +
        ∑ k : Fin r, if hk : 2 ≤ k.1 then
          w ⟨2 * k.1 - 4, by omega⟩ * w ⟨2 * k.1 + 1 - 4, by omega⟩ else 0 := by
      unfold sympQuad
      let k0 : Fin r := ⟨0, by omega⟩
      let k1 : Fin r := ⟨1, by omega⟩
      have hk01 : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; simp [k0, k1] at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ k1⟩)]
      have hrest :
          ∑ k : Fin r, (if hk : 2 ≤ k.1 then
            w ⟨2 * k.1 - 4, by omega⟩ * w ⟨2 * k.1 + 1 - 4, by omega⟩ else 0) =
          ∑ k ∈ (Finset.univ.erase k0).erase k1,
            y ⟨2 * k.1, by omega⟩ * y ⟨2 * k.1 + 1, by omega⟩ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ k1⟩)]
        have h0 : ¬ (2 ≤ k0.1) := by simp [k0]
        have h1 : ¬ (2 ≤ k1.1) := by simp [k1]
        simp only [h0, h1, ↓reduceDIte, zero_add]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : k.1 ≠ 1 := fun hh => (Finset.mem_erase.mp hk).1 (Fin.ext hh)
        have hk0 : k.1 ≠ 0 := fun hh => (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext hh)
        have hk2 : 2 ≤ k.1 := by omega
        simp only [hk2, ↓reduceDIte]
        rw [hy_ge ⟨2 * k.1, by omega⟩ (by simp; omega), hy_ge ⟨2 * k.1 + 1, by omega⟩ (by simp; omega)]
      have ht0 : y ⟨2 * k0.1, by omega⟩ * y ⟨2 * k0.1 + 1, by omega⟩ = z 0 * z 1 := by
        have := hy_lt 0; have := hy_lt 1; simp_all [k0]
      have ht1 : y ⟨2 * k1.1, by omega⟩ * y ⟨2 * k1.1 + 1, by omega⟩ = z 2 * z 3 := by
        have := hy_lt 2; have := hy_lt 3; simp_all [k1]
      rw [hrest, ht0, ht1, ← add_assoc]
    -- Split α y into indices 0..3 and indices ≥ 4
    have hα : α y = a0 * z 0 + a1 * z 1 + a2 * z 2 + a3 * z 3 +
        ∑ j : Fin (N - 4), α (Pi.single ⟨j.1 + 4, by omega⟩ 1) * w j := by
      conv_lhs => rw [pi_eq_sum_single y, map_sum]
      have hterm : ∀ k : Fin N, α (y k • Pi.single k 1) = α (Pi.single k 1) * y k := fun k => by
        rw [map_smul, smul_eq_mul, mul_comm]
      simp_rw [hterm]
      -- Partition Fin N into {0, 1, 2, 3} and {j + 4 | j : Fin (N - 4)}
      let S4 : Finset (Fin N) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
      let Srest : Finset (Fin N) := Finset.univ.image (fun j : Fin (N - 4) => (⟨j.1 + 4, by omega⟩ : Fin N))
      have hunion : (Finset.univ : Finset (Fin N)) = S4 ∪ Srest := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_union, S4, Srest, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_image, true_and, true_iff]
        by_cases hk4 : k.1 < 4
        · left
          have : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
          rcases this with h | h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
        · right
          exact ⟨⟨k.1 - 4, by omega⟩, Fin.ext (by dsimp only; omega)⟩
      have hdisj : Disjoint S4 Srest := by
        rw [Finset.disjoint_left]
        intro k hk4 hkr
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hk4
        simp only [Srest, Finset.mem_image, Finset.mem_univ, true_and] at hkr
        rcases hkr with ⟨j, rfl⟩
        rcases hk4 with h | h | h | h <;> (have := congrArg Fin.val h; simp at this)
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      · have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
        have h02 : (⟨0, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
        have h03 : (⟨0, by omega⟩ : Fin N) ≠ ⟨3, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
        have h12 : (⟨1, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
        have h13 : (⟨1, by omega⟩ : Fin N) ≠ ⟨3, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
        have h23 : (⟨2, by omega⟩ : Fin N) ≠ ⟨3, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
        simp only [S4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true, Finset.sum_singleton]
        have hy0 : y ⟨0, by omega⟩ = z 0 := hy_lt 0
        have hy1 : y ⟨1, by omega⟩ = z 1 := hy_lt 1
        have hy2 : y ⟨2, by omega⟩ = z 2 := hy_lt 2
        have hy3 : y ⟨3, by omega⟩ = z 3 := hy_lt 3
        rw [hy0, hy1, hy2, hy3]
        dsimp only [a0, a1, a2, a3]; ring
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [hy_ge ⟨j.1 + 4, by omega⟩ (by simp)]
          congr 1
        · intro j₁ _ j₂ _ h
          exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
    rw [hS, hα]
    dsimp only [cTail]; ring
  -- Count solutions via product decomposition
  have hcard_eq :
      (Finset.univ.filter fun y : Fin N → ZMod 2 => sympQuad N r hr y + α y + c = 1).card =
      ∑ w : Fin (N - 4) → ZMod 2,
        (Finset.univ.filter fun z : Fin 4 → ZMod 2 =>
          z 0 * z 1 + z 2 * z 3 + a0 * z 0 + a1 * z 1 + a2 * z 2 + a3 * z 3 + cTail w = 1).card := by
    rw [Finset.card_filter, ← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hq_split z w]
  have hge : 6 * 2 ^ (N - 4) ≤
      (Finset.univ.filter fun y : Fin N → ZMod 2 => sympQuad N r hr y + α y + c = 1).card := by
    rw [hcard_eq]
    calc 6 * 2 ^ (N - 4)
        = (Fintype.card (Fin (N - 4) → ZMod 2)) * 6 := by simp [ZMod.card, mul_comm]
      _ = ∑ _w : Fin (N - 4) → ZMod 2, 6 := by simp
      _ ≤ ∑ w : Fin (N - 4) → ZMod 2,
            (Finset.univ.filter fun z : Fin 4 → ZMod 2 =>
              z 0 * z 1 + z 2 * z 3 + a0 * z 0 + a1 * z 1 + a2 * z 2 + a3 * z 3 + cTail w = 1).card :=
          Finset.sum_le_sum fun w _ => hslice4 a0 a1 a2 a3 (cTail w)
  have hpow : 2 ^ N = 16 * 2 ^ (N - 4) := by
    calc 2 ^ N = 2 ^ (4 + (N - 4)) := by congr 1; omega
      _ = 2 ^ 4 * 2 ^ (N - 4) := pow_add 2 4 (N - 4)
      _ = 16 * 2 ^ (N - 4) := by norm_num
  have hpos : 0 < 2 ^ (N - 4) := Nat.pow_pos (by norm_num)
  omega

/-- **Light-Fiber Quadratic Product Step:**
If `u, v, u * v : (Fin N → 𝔽₂) → 𝔽₂` all have degree `≤ 2`, then `polarForm (u * v)` equals
a linear combination of `polarForm u, polarForm v` PLUS a rank-`≤ 2` alternating form
`L₁ x * L₂ y + L₂ x * L₁ y`! -/
theorem deg2_product_polarForm_step {N : ℕ} {u v : (Fin N → ZMod 2) → ZMod 2}
    (hu : IsDegLe 2 u) (hv : IsDegLe 2 v) (hw : IsDegLe 2 (fun x => u x * v x)) :
    ∃ (cu cv : ZMod 2) (L₁ L₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      ∀ x y : Fin N → ZMod 2,
        polarForm (fun z => u z * v z) x y =
          cu * polarForm u x y + cv * polarForm v x y + (L₁ x * L₂ y + L₂ x * L₁ y) := by
  -- The four fiber indicators f11 = uv, f10 = uv + u, f01 = uv + v, f00 = uv + u + v + 1
  -- partition 𝔽₂^N, so one of them has Hamming weight ≤ 2^N / 4!
  let f11 : (Fin N → ZMod 2) → ZMod 2 := fun x => u x * v x
  let f10 : (Fin N → ZMod 2) → ZMod 2 := fun x => u x * v x + u x
  let f01 : (Fin N → ZMod 2) → ZMod 2 := fun x => u x * v x + v x
  let f00 : (Fin N → ZMod 2) → ZMod 2 := fun x => u x * v x + u x + v x + 1
  let wt : ((Fin N → ZMod 2) → ZMod 2) → ℕ := fun f =>
    (Finset.univ.filter fun x => f x = 1).card
  have hsum_wt : wt f11 + wt f10 + wt f01 + wt f00 = 2 ^ N := by
    have hcard : (Fintype.card (Fin N → ZMod 2)) = 2 ^ N := by simp [ZMod.card]
    rw [← hcard]
    simp only [wt, Finset.card_filter, ← Finset.sum_add_distrib]
    trans (∑ _x : Fin N → ZMod 2, 1)
    · refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [f11, f10, f01, f00]
      rcases zmod2_eq_zero_or_one (u x) with hu' | hu' <;>
      rcases zmod2_eq_zero_or_one (v x) with hv' | hv'
      · simp [hu', hv']
      · simp [hu', hv']
      · simp [hu', hv']
      · simp [hu', hv']; decide
    · simp
  -- Any quadratic q with 4 * wt q ≤ 2^N has symplectic half-rank r ≤ 1!
  have hlight : ∀ q : (Fin N → ZMod 2) → ZMod 2, IsDegLe 2 q → 4 * wt q ≤ 2 ^ N →
      ∃ L₁ L₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2,
        ∀ x y, polarForm q x y = L₁ x * L₂ y + L₂ x * L₁ y := by
    intro q hq hwt
    obtain ⟨r, hr, Φ, α, c, hqΦ⟩ := symplectic_linear_basis N q hq
    have hwt_Φ : wt q = (Finset.univ.filter fun y : Fin N → ZMod 2 =>
        sympQuad N r hr y + α y + c = 1).card := by
      unfold wt
      rw [Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp Φ.toEquiv]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [hqΦ y]
    have hr_le1 : r ≤ 1 := by
      by_contra hge
      push Not at hge
      have hgt := sympQuad_weight_gt_quarter hr hge α c
      rw [← hwt_Φ] at hgt
      omega
    rcases r with _ | r'
    · refine ⟨0, 0, fun x y => ?_⟩
      have hcomp := polarForm_comp_linear Φ.toLinearMap q (Φ.symm x) (Φ.symm y)
      rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hcomp
      rw [← hcomp]
      have hfn : (fun z => q (Φ z)) = (fun z => α z) + (fun _ => c) := by
        funext z; simp [hqΦ z, sympQuad]
      rw [hfn, polarForm_add_fn, polarForm_linear, polarForm_const]; simp
    · have hr'0 : r' = 0 := by omega
      subst hr'0
      let L₁ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (coordLin ⟨0, by omega⟩).comp Φ.symm.toLinearMap
      let L₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (coordLin ⟨1, by omega⟩).comp Φ.symm.toLinearMap
      refine ⟨L₁, L₂, fun x y => ?_⟩
      have hcomp := polarForm_comp_linear Φ.toLinearMap q (Φ.symm x) (Φ.symm y)
      rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hcomp
      rw [← hcomp]
      have hfn : (fun z => q (Φ z)) = (sympQuad N 1 hr + fun z => α z) + (fun _ => c) := funext hqΦ
      rw [hfn, polarForm_add_fn, polarForm_add_fn, polarForm_linear, polarForm_const,
          add_zero, add_zero, polarForm_sympQuad]
      simp [L₁, L₂, coordLin]
  -- Pick whichever of f11, f10, f01, f00 has 4 * wt ≤ 2^N
  have hfour : 4 * wt f11 ≤ 2 ^ N ∨ 4 * wt f10 ≤ 2 ^ N ∨ 4 * wt f01 ≤ 2 ^ N ∨ 4 * wt f00 ≤ 2 ^ N := by
    omega
  rcases hfour with h11 | h10 | h01 | h00
  · obtain ⟨L₁, L₂, hpf⟩ := hlight f11 hw h11
    refine ⟨0, 0, L₁, L₂, fun x y => ?_⟩
    simpa [f11] using hpf x y
  · obtain ⟨L₁, L₂, hpf⟩ := hlight f10 (isDegLe_add hw hu) h10
    refine ⟨1, 0, L₁, L₂, fun x y => ?_⟩
    have h := hpf x y
    have hadd : polarForm f10 x y = polarForm (fun z => u z * v z) x y + polarForm u x y :=
      polarForm_add_fn (fun z => u z * v z) u x y
    rw [hadd] at h
    calc polarForm (fun z => u z * v z) x y
        = polarForm u x y + (polarForm (fun z => u z * v z) x y + polarForm u x y) := by
            calc polarForm (fun z => u z * v z) x y
                = polarForm (fun z => u z * v z) x y + (polarForm u x y + polarForm u x y) := by
                    rw [zmod2_add_self, add_zero]
              _ = _ := by ring
      _ = 1 * polarForm u x y + 0 * polarForm v x y + (L₁ x * L₂ y + L₂ x * L₁ y) := by
            rw [h]; ring
  · obtain ⟨L₁, L₂, hpf⟩ := hlight f01 (isDegLe_add hw hv) h01
    refine ⟨0, 1, L₁, L₂, fun x y => ?_⟩
    have h := hpf x y
    have hadd : polarForm f01 x y = polarForm (fun z => u z * v z) x y + polarForm v x y :=
      polarForm_add_fn (fun z => u z * v z) v x y
    rw [hadd] at h
    calc polarForm (fun z => u z * v z) x y
        = polarForm v x y + (polarForm (fun z => u z * v z) x y + polarForm v x y) := by
            calc polarForm (fun z => u z * v z) x y
                = polarForm (fun z => u z * v z) x y + (polarForm v x y + polarForm v x y) := by
                    rw [zmod2_add_self, add_zero]
              _ = _ := by ring
      _ = 0 * polarForm u x y + 1 * polarForm v x y + (L₁ x * L₂ y + L₂ x * L₁ y) := by
            rw [h]; ring
  · obtain ⟨L₁, L₂, hpf⟩ := hlight f00
      (isDegLe_add (isDegLe_add (isDegLe_add hw hu) hv) (isDegLe_const 2 1)) h00
    refine ⟨1, 1, L₁, L₂, fun x y => ?_⟩
    have h := hpf x y
    have hadd : polarForm f00 x y =
        polarForm (fun z => u z * v z) x y + polarForm u x y + polarForm v x y := by
      have hf00 : f00 = ((fun z => u z * v z) + u + v) + (fun _ => 1) := rfl
      rw [hf00, polarForm_add_fn, polarForm_const, add_zero, polarForm_add_fn, polarForm_add_fn]
    rw [hadd] at h
    calc polarForm (fun z => u z * v z) x y
        = polarForm u x y + polarForm v x y +
            (polarForm (fun z => u z * v z) x y + polarForm u x y + polarForm v x y) := by
            calc polarForm (fun z => u z * v z) x y
                = polarForm (fun z => u z * v z) x y +
                  (polarForm u x y + polarForm u x y) + (polarForm v x y + polarForm v x y) := by
                    rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
              _ = _ := by ring
      _ = 1 * polarForm u x y + 1 * polarForm v x y + (L₁ x * L₂ y + L₂ x * L₁ y) := by
            rw [h]; ring

/-- Every wire of an `m`-AND arbitrary-depth `IsDegLeProgram 2` has its polar form in the
`𝔽₂`-span of `m` rank-`≤ 2` alternating bilinear forms `L₁ k x * L₂ k y + L₂ k x * L₁ k y`. -/
theorem deg2_program_polarForm_span {d : ℕ} :
    ∀ {m : ℕ} (P : MCProgram d m), IsDegLeProgram 2 P →
      ∃ (L₁ L₂ : Fin m → ((Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)),
        ∀ w : Fin (d + m), ∃ c : Fin m → ZMod 2,
          ∀ x y : Fin d → ZMod 2,
            polarForm (P.wireZ2 w) x y =
              ∑ k : Fin m, c k * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
  intro m P
  induction P with
  | empty =>
      intro _
      refine ⟨Fin.elim0, Fin.elim0, fun w => ⟨Fin.elim0, fun x y => ?_⟩⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have hw : MCProgram.empty.wireZ2 w = coordLin w := by
        funext z; simp [MCProgram.wireZ2, MCProgram.allWires, boolToZ2_z2ToBool, coordLin]
      rw [hw]; exact polarForm_linear (coordLin w) x y
  | @gate g prev line ih =>
      intro hdeg
      have hprev_eq : ∀ i : Fin (d + g),
          (MCProgram.gate prev line).wireZ2 i.castSucc = prev.wireZ2 i := fun i => by
        funext x; simp [MCProgram.wireZ2, MCProgram.allWires]
      have hdeg_prev : IsDegLeProgram 2 prev := fun i => by
        rw [← hprev_eq i]; exact hdeg i.castSucc
      obtain ⟨L₁, L₂, hspan⟩ := ih hdeg_prev
      let u : (Fin d → ZMod 2) → ZMod 2 :=
        fun z => line.lhs.evalZ2 (prev.allWires (fun j => z2ToBool (z j)))
      let v : (Fin d → ZMod 2) → ZMod 2 :=
        fun z => line.rhs.evalZ2 (prev.allWires (fun j => z2ToBool (z j)))
      have hlast_eq : (MCProgram.gate prev line).wireZ2 (Fin.last (d + g)) = fun z => u z * v z := by
        funext z
        unfold MCProgram.wireZ2
        change boolToZ2 (Fin.snoc (α := fun _ => Bool)
          (prev.allWires (fun j => z2ToBool (z j)))
          (line.lhs.eval (prev.allWires (fun j => z2ToBool (z j))) &&
            line.rhs.eval (prev.allWires (fun j => z2ToBool (z j)))) (Fin.last (d + g))) = _
        rw [Fin.snoc_last, boolToZ2_and]
        simp only [MCAffine.eval, boolToZ2_z2ToBool, u, v]
      have hu_deg : IsDegLe 2 u :=
        isDegLe_add (isDegLe_const 2 _) (isDegLe_sum Finset.univ _ fun i _ =>
          isDegLe_smul _ (hdeg_prev i))
      have hv_deg : IsDegLe 2 v :=
        isDegLe_add (isDegLe_const 2 _) (isDegLe_sum Finset.univ _ fun i _ =>
          isDegLe_smul _ (hdeg_prev i))
      have hw_deg : IsDegLe 2 (fun z => u z * v z) := by
        rw [← hlast_eq]; exact hdeg (Fin.last (d + g))
      have aff_in_span : ∀ A : MCAffine (d + g),
          ∃ c : Fin g → ZMod 2, ∀ x y : Fin d → ZMod 2,
            polarForm (fun z => A.evalZ2 (prev.allWires (fun j => z2ToBool (z j)))) x y =
              ∑ k : Fin g, c k * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
        intro A
        choose coeff hcoeff using hspan
        refine ⟨fun k => ∑ i : Fin (d + g), boolToZ2 (A.mask i) * coeff i k, fun x y => ?_⟩
        have hA : (fun z : Fin d → ZMod 2 => A.evalZ2 (prev.allWires (fun j => z2ToBool (z j)))) =
            (fun _ => boolToZ2 A.const) +
            (fun z => ∑ i : Fin (d + g), boolToZ2 (A.mask i) * prev.wireZ2 i z) := rfl
        rw [hA, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
        have hterm : ∀ i : Fin (d + g),
            polarForm (fun z => boolToZ2 (A.mask i) * prev.wireZ2 i z) x y =
            ∑ k : Fin g, (boolToZ2 (A.mask i) * coeff i k) * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
          intro i
          rw [polarForm_smul_fn, hcoeff i x y, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
      obtain ⟨cu_vec, hcu⟩ := aff_in_span line.lhs
      obtain ⟨cv_vec, hcv⟩ := aff_in_span line.rhs
      obtain ⟨cu, cv, L₁new, L₂new, hstep⟩ := deg2_product_polarForm_step hu_deg hv_deg hw_deg
      refine ⟨Fin.snoc L₁ L₁new, Fin.snoc L₂ L₂new, fun w => ?_⟩
      refine Fin.lastCases ?_ ?_ w
      · refine ⟨Fin.snoc (fun k => cu * cu_vec k + cv * cv_vec k) 1, fun x y => ?_⟩
        change polarForm ((MCProgram.gate prev line).wireZ2 (Fin.last (d + g))) x y = _
        rw [hlast_eq, hstep x y, hcu x y, hcv x y, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      · intro i
        obtain ⟨ci, hci⟩ := hspan i
        refine ⟨Fin.snoc ci 0, fun x y => ?_⟩
        rw [hprev_eq i, hci x y, Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Unconditional degree-2 circuit-to-tensor-rank floor: `R_{𝔽₂}(⟨n, n, n⟩) ≤ 2 * C.mcSize`. -/
theorem deg2_mc_f2mm_ge_half_tensor_rank {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hdeg : IsDegLeProgram 2 C.program)
    (hcomp : C.computes (f2MM n)) :
    f2MMTensorRank n ≤ 2 * C.mcSize := by
  obtain ⟨L₁, L₂, hspan⟩ := deg2_program_polarForm_span C.program hdeg
  choose wireCoeff hwireCoeff using hspan
  let cOut : Fin n → Fin n → Fin C.mcSize → ZMod 2 := fun i j k =>
    ∑ w : Fin (n * n + n * n + C.mcSize),
      boolToZ2 ((C.outputs (matIdx i j)).mask w) * wireCoeff w k
  have hout_pf : ∀ (i j : Fin n) (x y : Fin (n * n + n * n) → ZMod 2),
      polarForm (fun z => boolToZ2 (f2MM n (fun r => z2ToBool (z r)) (matIdx i j))) x y =
        ∑ k : Fin C.mcSize, cOut i j k * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
    intro i j x y
    have hcomp_z : (fun z : Fin (n * n + n * n) → ZMod 2 =>
        boolToZ2 (f2MM n (fun r => z2ToBool (z r)) (matIdx i j))) =
        (fun z => (C.outputs (matIdx i j)).evalZ2 (C.program.allWires (fun r => z2ToBool (z r)))) := by
      funext z
      have h := congrFun (hcomp (fun r => z2ToBool (z r))) (matIdx i j)
      rw [← h]; simp [MCCircuit.eval, MCAffine.eval, boolToZ2_z2ToBool]
    rw [hcomp_z]
    let A := C.outputs (matIdx i j)
    have hA : (fun z : Fin (n * n + n * n) → ZMod 2 => A.evalZ2 (C.program.allWires (fun r => z2ToBool (z r)))) =
        (fun _ => boolToZ2 A.const) +
        (fun z => ∑ w : Fin (n * n + n * n + C.mcSize),
          boolToZ2 (A.mask w) * C.program.wireZ2 w z) := rfl
    rw [hA, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
    have hterm : ∀ w : Fin (n * n + n * n + C.mcSize),
        polarForm (fun z => boolToZ2 (A.mask w) * C.program.wireZ2 w z) x y =
        ∑ k : Fin C.mcSize, (boolToZ2 (A.mask w) * wireCoeff w k) * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
      intro w
      rw [polarForm_smul_fn, hwireCoeff w x y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
  let eA : Fin n → Fin n → (Fin (n * n + n * n) → ZMod 2) := fun a b =>
    Pi.single (Fin.castAdd (n * n) (matIdx a b)) 1
  let eB : Fin n → Fin n → (Fin (n * n + n * n) → ZMod 2) := fun c d =>
    Pi.single (Fin.natAdd (n * n) (matIdx c d)) 1
  have hpf_f2mm_basis : ∀ i j a b c d : Fin n,
      polarForm (fun z => boolToZ2 (f2MM n (fun r => z2ToBool (z r)) (matIdx i j))) (eA a b) (eB c d) =
        if i = a ∧ b = c ∧ d = j then 1 else 0 := by
    intro i j a b c d
    unfold polarForm
    dsimp only
    have hev : ∀ z : Fin (n * n + n * n) → ZMod 2,
        boolToZ2 (f2MM n (fun r => z2ToBool (z r)) (matIdx i j)) =
          ∑ r : Fin n, z (Fin.castAdd (n * n) (matIdx i r)) * z (Fin.natAdd (n * n) (matIdx r j)) :=
      fun z => boolToZ2_f2MM_eq_sum n z i j
    rw [hev, hev, hev, hev]
    have h0 : (∑ r : Fin n, (0 : Fin (n * n + n * n) → ZMod 2) (Fin.castAdd (n * n) (matIdx i r)) *
        (0 : Fin (n * n + n * n) → ZMod 2) (Fin.natAdd (n * n) (matIdx r j))) = 0 := by simp
    have hA0 : (∑ r : Fin n, eA a b (Fin.castAdd (n * n) (matIdx i r)) *
        eA a b (Fin.natAdd (n * n) (matIdx r j))) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : Fin.natAdd (n * n) (matIdx r j) ≠ Fin.castAdd (n * n) (matIdx a b) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [show eA a b (Fin.natAdd (n * n) (matIdx r j)) = 0 from
        Pi.single_eq_of_ne (M := fun _ => ZMod 2) hne (1 : ZMod 2), mul_zero]
    have hB0 : (∑ r : Fin n, eB c d (Fin.castAdd (n * n) (matIdx i r)) *
        eB c d (Fin.natAdd (n * n) (matIdx r j))) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : Fin.castAdd (n * n) (matIdx i r) ≠ Fin.natAdd (n * n) (matIdx c d) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [show eB c d (Fin.castAdd (n * n) (matIdx i r)) = 0 from
        Pi.single_eq_of_ne (M := fun _ => ZMod 2) hne (1 : ZMod 2), zero_mul]
    rw [h0, hA0, hB0, add_zero, add_zero, add_zero]
    have hterm : ∀ r : Fin n,
        (eA a b + eB c d) (Fin.castAdd (n * n) (matIdx i r)) *
        (eA a b + eB c d) (Fin.natAdd (n * n) (matIdx r j)) =
        if (i = a ∧ r = b) ∧ (r = c ∧ j = d) then 1 else 0 := by
      intro r
      have hne1 : Fin.castAdd (n * n) (matIdx i r) ≠ Fin.natAdd (n * n) (matIdx c d) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hne2 : Fin.natAdd (n * n) (matIdx r j) ≠ Fin.castAdd (n * n) (matIdx a b) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hidx_eq : ∀ p₁ q₁ p₂ q₂ : Fin n, matIdx p₁ q₁ = matIdx p₂ q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ :=
        fun _ _ _ _ => ⟨matIdx_inj, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
      simp only [Pi.add_apply, eA, eB, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2,
        add_zero, zero_add, Pi.single_apply, Fin.castAdd_inj, Fin.natAdd_inj, hidx_eq]
      by_cases h1 : i = a ∧ r = b <;> by_cases h2 : r = c ∧ j = d <;> simp [h1, h2]
    simp_rw [hterm]
    rw [Finset.sum_eq_single b]
    · by_cases h : i = a ∧ b = c ∧ d = j
      · rcases h with ⟨rfl, rfl, rfl⟩; simp
      · have hnot : ¬ ((i = a ∧ b = b) ∧ (b = c ∧ j = d)) := by
          rintro ⟨⟨h1, _⟩, ⟨h2, h3⟩⟩; exact h ⟨h1, h2, h3.symm⟩
        rw [ite_eq_right_iff.mpr (fun hh => absurd hh hnot),
            ite_eq_right_iff.mpr (fun hh => absurd hh h)]
    · intro r _ hrb; simp [hrb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  let m := C.mcSize
  let e2 : Fin (2 * m) ≃ Fin 2 × Fin m := finProdFinEquiv.symm
  exact f2MMTensorRank_le_of_decomp {
    U := fun t a b => if (e2 t).1 = 0 then L₁ (e2 t).2 (eA a b) else L₂ (e2 t).2 (eA a b)
    V := fun t c d => if (e2 t).1 = 0 then L₂ (e2 t).2 (eB c d) else L₁ (e2 t).2 (eB c d)
    W := fun t i j => cOut i j (e2 t).2
    spec := fun i j a b c d => by
      rw [← hpf_f2mm_basis i j a b c d, hout_pf i j (eA a b) (eB c d)]
      rw [← Equiv.sum_comp e2.symm]
      simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte,
        Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
  }

/-! ### 4.2 Free-XOR Linear Input Pullback & Linear Output Projection of `MCCircuit` -/

/-- Pull back an affine form `a : MCAffine (N + g)` along a linear input substitution
`Φ : (Fin N' → 𝔽₂) →ₗ (Fin N → 𝔽₂)` (free XORs, preserving gate wires verbatim!). -/
def MCAffine.pullback {N N' g : ℕ}
    (Φ : (Fin N' → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)) (a : MCAffine (N + g)) :
    MCAffine (N' + g) where
  const := a.const
  mask := fun idx =>
    if h : idx.1 < N' then
      z2ToBool (∑ r : Fin N, boolToZ2 (a.mask (Fin.castAdd g r)) * Φ (Pi.single ⟨idx.1, h⟩ 1) r)
    else
      a.mask (Fin.natAdd N ⟨idx.1 - N', by omega⟩)

/-- Pull back an `m`-AND `MCProgram N m` along a linear input map `Φ : 𝔽₂^{N'} →ₗ 𝔽₂^N`
using EXACTLY the same `m` AND gates. -/
def MCProgram.pullback {N N' : ℕ}
    (Φ : (Fin N' → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)) :
    ∀ {m : ℕ}, MCProgram N m → MCProgram N' m
  | 0, .empty => .empty
  | _ + 1, .gate prev line =>
      .gate (prev.pullback Φ) ⟨line.lhs.pullback Φ, line.rhs.pullback Φ⟩

lemma mcAffine_pullback_evalZ2 {N N' g : ℕ}
    (Φ : (Fin N' → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2))
    (a : MCAffine (N + g)) (z : Fin N' → ZMod 2)
    (wOld : Fin (N + g) → Bool) (wNew : Fin (N' + g) → Bool)
    (hInOld : ∀ r : Fin N, boolToZ2 (wOld (Fin.castAdd g r)) = Φ z r)
    (hInNew : ∀ s : Fin N', boolToZ2 (wNew (Fin.castAdd g s)) = z s)
    (hGate : ∀ j : Fin g, wNew (Fin.natAdd N' j) = wOld (Fin.natAdd N j)) :
    (a.pullback Φ).evalZ2 wNew = a.evalZ2 wOld := by
  unfold MCAffine.evalZ2
  congr 1
  -- Split both sums into input part + gate part using Fin.sum_univ_add
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  congr 1
  · -- Input part: ∑ s : Fin N', (∑ r : Fin N, mask_r * Φ e_s r) * z s = ∑ r : Fin N, mask_r * Φ z r
    have hterm_new : ∀ s : Fin N',
        boolToZ2 ((a.pullback Φ).mask (Fin.castAdd g s)) * boolToZ2 (wNew (Fin.castAdd g s)) =
        (∑ r : Fin N, boolToZ2 (a.mask (Fin.castAdd g r)) * Φ (Pi.single s 1) r) * z s := by
      intro s
      rw [hInNew s]
      simp only [MCAffine.pullback, Fin.val_castAdd, s.isLt, ↓reduceDIte, boolToZ2_z2ToBool]
    simp_rw [hterm_new, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hInOld r]
    have hΦr : Φ z r = ∑ s : Fin N', Φ (Pi.single s 1) r * z s := by
      conv_lhs => rw [pi_eq_sum_single z, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hΦr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  · -- Gate part: identical!
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnot : ¬ (Fin.natAdd N' j).1 < N' := by simp
    have hsub : (⟨(Fin.natAdd N' j).1 - N', by omega⟩ : Fin g) = j :=
      Fin.ext (by simp)
    simp only [MCAffine.pullback, hnot, ↓reduceDIte, hsub, hGate j]

lemma mcProgram_pullback_wires {N N' : ℕ}
    (Φ : (Fin N' → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)) :
    ∀ {m : ℕ} (P : MCProgram N m) (z : Fin N' → ZMod 2),
      (∀ s : Fin N', (P.pullback Φ).wireZ2 (Fin.castAdd m s) z = z s) ∧
      (∀ j : Fin m, (P.pullback Φ).wireZ2 (Fin.natAdd N' j) z = P.wireZ2 (Fin.natAdd N j) (Φ z))
  | 0, .empty, z => by
      constructor
      · intro s; simp [MCProgram.pullback, MCProgram.wireZ2, MCProgram.allWires, boolToZ2_z2ToBool]
      · intro j; exact Fin.elim0 j
  | g + 1, .gate prev line, z => by
      have ih := mcProgram_pullback_wires Φ prev z
      have hInOld : ∀ r : Fin N,
          boolToZ2 (prev.allWires (fun i => z2ToBool (Φ z i)) (Fin.castAdd g r)) = Φ z r := by
        intro r
        have h := mcProgram_input_wire_eq prev r (Φ z)
        exact h
      have hInNew : ∀ s : Fin N',
          boolToZ2 ((prev.pullback Φ).allWires (fun i => z2ToBool (z i)) (Fin.castAdd g s)) = z s :=
        ih.1
      have hGate : ∀ j : Fin g,
          (prev.pullback Φ).allWires (fun i => z2ToBool (z i)) (Fin.natAdd N' j) =
          prev.allWires (fun i => z2ToBool (Φ z i)) (Fin.natAdd N j) := by
        intro j
        have hj := ih.2 j
        unfold MCProgram.wireZ2 at hj
        have h1 : z2ToBool (boolToZ2 ((prev.pullback Φ).allWires (fun i => z2ToBool (z i)) (Fin.natAdd N' j))) =
            z2ToBool (boolToZ2 (prev.allWires (fun i => z2ToBool (Φ z i)) (Fin.natAdd N j))) :=
          congrArg z2ToBool hj
        simpa [z2ToBool_boolToZ2] using h1
      constructor
      · intro s
        have hcast : Fin.castAdd (g + 1) s = (Fin.castAdd g s).castSucc := Fin.ext rfl
        simp only [MCProgram.pullback, MCProgram.wireZ2, MCProgram.allWires, hcast, Fin.snoc_castSucc]
        exact ih.1 s
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · -- New gate output at Fin.last g
          have hL1 : Fin.natAdd N' (Fin.last g) = Fin.last (N' + g) := Fin.ext (by simp)
          have hL2 : Fin.natAdd N (Fin.last g) = Fin.last (N + g) := Fin.ext (by simp)
          rw [hL1, hL2]
          unfold MCProgram.wireZ2
          change boolToZ2 (Fin.snoc (α := fun _ => Bool)
            ((prev.pullback Φ).allWires (fun i => z2ToBool (z i)))
            ((line.lhs.pullback Φ).eval ((prev.pullback Φ).allWires (fun i => z2ToBool (z i))) &&
             (line.rhs.pullback Φ).eval ((prev.pullback Φ).allWires (fun i => z2ToBool (z i))))
            (Fin.last (N' + g))) =
            boolToZ2 (Fin.snoc (α := fun _ => Bool)
            (prev.allWires (fun i => z2ToBool (Φ z i)))
            (line.lhs.eval (prev.allWires (fun i => z2ToBool (Φ z i))) &&
             line.rhs.eval (prev.allWires (fun i => z2ToBool (Φ z i))))
            (Fin.last (N + g)))
          rw [Fin.snoc_last, Fin.snoc_last, boolToZ2_and, boolToZ2_and]
          simp only [MCAffine.eval, boolToZ2_z2ToBool]
          rw [mcAffine_pullback_evalZ2 Φ line.lhs z _ _ hInOld hInNew hGate,
              mcAffine_pullback_evalZ2 Φ line.rhs z _ _ hInOld hInNew hGate]
        · intro j'
          have hC1 : Fin.natAdd N' j'.castSucc = (Fin.natAdd N' j').castSucc := Fin.ext rfl
          have hC2 : Fin.natAdd N j'.castSucc = (Fin.natAdd N j').castSucc := Fin.ext rfl
          rw [hC1, hC2]
          simp only [MCProgram.pullback, MCProgram.wireZ2, MCProgram.allWires, Fin.snoc_castSucc]
          exact ih.2 j'

/-- **Standalone Subspace-to-MM Tensor-Rank Reduction (Step B + Deg-2 Bridge):**
For ANY arbitrary-depth Boolean circuit `C` computing `f2MM n` over `𝔽₂`, if there exists a
linear subspace `V ≤ 𝔽₂^{2n²}` of codimension `≤ ℓ²` on which every wire of `C.program` has
semantic Boolean degree `≤ 2`, then
$$R_{\mathbb{F}_2}(\mathrm{MM}_{n - 2\ell}) \le 2 \cdot C.\mathrm{mcSize}.$$
Note: This theorem is completely **degree-agnostic** on `C` outside `V` — ANY method that
reduces wires to degree `≤ 2` on a codimension-`h` subspace plugs straight into it! -/
theorem mm_circuit_deg2_on_subspace_tensor_rank_le {n ℓ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (hcodim : (n * n + n * n) - Module.finrank (ZMod 2) V ≤ ℓ * ℓ)
    (hdeg2 : ∀ i : Fin (n * n + n * n + C.mcSize), IsDegLe 2 (fun x : V => C.program.wireZ2 i x.1)) :
    f2MMTensorRank (n - 2 * ℓ) ≤ 2 * C.mcSize := by
  -- Express V as the common kernel of h = finrank (vecPerp V) ≤ ℓ² linear functionals
  let h := Module.finrank (ZMod 2) (vecPerp V)
  have hh_le : h ≤ ℓ * ℓ := by
    have hp := finrank_vecPerp_add V
    omega
  let bPerp := Module.finBasis (ZMod 2) (vecPerp V)
  let fCons : Fin h → (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
    fun s => (vecDotToDual (n * n + n * n) (bPerp s).1).comp (packMatPair n).toLinearMap
  -- Apply Step B (Matrix Multiplication Extraction) to fCons!
  let k := n - 2 * ℓ
  obtain ⟨ΦA, ΦB, Pmat, Qmat, hCons_zero, hMM_exact⟩ := stepB_mm_extraction hh_le fCons
  -- Package Φ = packMatPair n ∘ (ΦA × ΦB) ∘ (packMatPair k)⁻¹
  let Φpair : (Matrix (Fin k) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin k) (ZMod 2)) →ₗ[ZMod 2]
      (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    LinearMap.prodMap ΦA ΦB
  let Φ : (Fin (k * k + k * k) → ZMod 2) →ₗ[ZMod 2] (Fin (n * n + n * n) → ZMod 2) :=
    (packMatPair n).toLinearMap.comp (Φpair.comp (packMatPair k).symm.toLinearMap)
  -- Show Φ always lands inside V!
  have hΦ_mem : ∀ z : Fin (k * k + k * k) → ZMod 2, Φ z ∈ V := by
    intro z
    rw [← vecPerp_vecPerp V]
    intro w hw
    have hw_rep : (⟨w, hw⟩ : vecPerp V) = ∑ s : Fin h, bPerp.repr ⟨w, hw⟩ s • bPerp s :=
      (bPerp.sum_repr ⟨w, hw⟩).symm
    have hw_eq : w = ∑ s : Fin h, bPerp.repr ⟨w, hw⟩ s • (bPerp s).1 := by
      calc w = (∑ s : Fin h, bPerp.repr ⟨w, hw⟩ s • bPerp s).1 := congrArg Subtype.val hw_rep
        _ = ∑ s : Fin h, bPerp.repr ⟨w, hw⟩ s • (bPerp s).1 := by rw [Submodule.coe_sum]; rfl
    rw [hw_eq, sum_dotProduct]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [smul_dotProduct]
    have hzero : dotProduct (bPerp s).1 (Φ z) = 0 := by
      let p := (packMatPair k).symm z
      have hz := hCons_zero p.1 p.2 s
      simpa [fCons, vecDotToDual_apply, Φ, Φpair, p] using hz
    rw [hzero, smul_zero]
  -- Build the pulled-back & projected circuit C' computing f2MM k with C'.mcSize = C.mcSize!
  let P' : MCProgram (k * k + k * k) C.mcSize := C.program.pullback Φ
  let outPulled : Fin n → Fin n → MCAffine (k * k + k * k + C.mcSize) :=
    fun a b => (C.outputs (matIdx a b)).pullback Φ
  let outProj : Fin (k * k) → MCAffine (k * k + k * k + C.mcSize) := fun idx =>
    let ij := (matIdxEquiv k).symm idx
    { const := z2ToBool (∑ a : Fin n, ∑ b : Fin n,
        Pmat ij.1 a * Qmat b ij.2 * boolToZ2 (outPulled a b).const)
      mask := fun w => z2ToBool (∑ a : Fin n, ∑ b : Fin n,
        Pmat ij.1 a * Qmat b ij.2 * boolToZ2 ((outPulled a b).mask w)) }
  let C' : MCCircuit (k * k + k * k) (k * k) :=
    { mcSize := C.mcSize
      program := P'
      outputs := outProj }
  -- Verify IsDegLeProgram 2 C'.program
  have hC'_deg2 : IsDegLeProgram 2 C'.program := by
    intro i
    by_cases hi : i.1 < k * k + k * k
    · have heq : C'.program.wireZ2 i = coordLin ⟨i.1, hi⟩ := by
        funext z
        have h := (mcProgram_pullback_wires Φ C.program z).1 ⟨i.1, hi⟩
        have hidx : Fin.castAdd C.mcSize ⟨i.1, hi⟩ = i := Fin.ext rfl
        rwa [hidx] at h
      rw [heq]
      exact isDegLe_linear 2 (by omega) _
    · have hi_lt : i.1 < k * k + k * k + C.mcSize := i.isLt
      let j : Fin C.mcSize := ⟨i.1 - (k * k + k * k), by omega⟩
      let ΦV : (Fin (k * k + k * k) → ZMod 2) →ₗ[ZMod 2] V :=
        { toFun := fun z => ⟨Φ z, hΦ_mem z⟩
          map_add' := fun _ _ => Subtype.ext (map_add Φ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul Φ _ _) }
      have heq : C'.program.wireZ2 i =
          fun z => (fun x : V => C.program.wireZ2 (Fin.natAdd (n * n + n * n) j) x.1) (ΦV z) := by
        funext z
        have h := (mcProgram_pullback_wires Φ C.program z).2 j
        have hidx : Fin.natAdd (k * k + k * k) j = i := Fin.ext (by simp [j]; omega)
        rw [← hidx]; exact h
      rw [heq]
      exact isDegLe_comp_linear ΦV
        (f := fun x : V => C.program.wireZ2 (Fin.natAdd (n * n + n * n) j) x.1)
        (hdeg2 (Fin.natAdd (n * n + n * n) j))
  -- Verify C'.computes (f2MM k)
  have hC'_comp : C'.computes (f2MM k) := by
    intro zBool
    let z : Fin (k * k + k * k) → ZMod 2 := fun r => boolToZ2 (zBool r)
    have hzBool : (fun r => z2ToBool (z r)) = zBool := funext fun r => z2ToBool_boolToZ2 _
    funext idx
    let ij := (matIdxEquiv k).symm idx
    have hidx : idx = matIdx ij.1 ij.2 := by
      simp [matIdx, ij]
    rw [← z2ToBool_boolToZ2 (C'.eval zBool idx), ← z2ToBool_boolToZ2 (f2MM k zBool idx)]
    congr 1
    -- Left side: C'.eval zBool idx in ZMod 2 = ∑ a b, Pmat i a * Qmat b j * (ΦA X * ΦB Y) a b
    let XY := (packMatPair k).symm z
    have hz_pack : z = packMatPair k XY := ((packMatPair k).apply_symm_apply z).symm
    have hΦz_pack : Φ z = packMatPair n (ΦA XY.1, ΦB XY.2) := by
      simp [Φ, Φpair, XY]
    have hInOld : ∀ r : Fin (n * n + n * n),
        boolToZ2 (C.program.allWires (fun r' => z2ToBool (Φ z r')) (Fin.castAdd C.mcSize r)) = Φ z r :=
      fun r => mcProgram_input_wire_eq C.program r (Φ z)
    have hInNew : ∀ s : Fin (k * k + k * k),
        boolToZ2 (P'.allWires (fun s' => z2ToBool (z s')) (Fin.castAdd C.mcSize s)) = z s :=
      (mcProgram_pullback_wires Φ C.program z).1
    have hGate : ∀ j' : Fin C.mcSize,
        P'.allWires (fun s' => z2ToBool (z s')) (Fin.natAdd (k * k + k * k) j') =
        C.program.allWires (fun r' => z2ToBool (Φ z r')) (Fin.natAdd (n * n + n * n) j') := by
      intro j'
      have hj := (mcProgram_pullback_wires Φ C.program z).2 j'
      unfold MCProgram.wireZ2 at hj
      have h1 := congrArg z2ToBool hj
      simpa [z2ToBool_boolToZ2] using h1
    have hout_eval : ∀ a b : Fin n,
        (outPulled a b).evalZ2 (P'.allWires zBool) = (ΦA XY.1 * ΦB XY.2) a b := by
      intro a b
      rw [← hzBool]
      rw [mcAffine_pullback_evalZ2 Φ (C.outputs (matIdx a b)) z _ _ hInOld hInNew hGate]
      have hc := congrFun (hcomp (fun r' => z2ToBool (Φ z r'))) (matIdx a b)
      have hc2 : (C.outputs (matIdx a b)).evalZ2 (C.program.allWires (fun r' => z2ToBool (Φ z r'))) =
          boolToZ2 (f2MM n (fun r' => z2ToBool (Φ z r')) (matIdx a b)) := by
        rw [← hc]; simp [MCCircuit.eval, MCAffine.eval, boolToZ2_z2ToBool]
      rw [hc2, hΦz_pack, boolToZ2_f2MM_packMatPair]
    have hLHS : boolToZ2 (C'.eval zBool idx) = (Pmat * (ΦA XY.1 * ΦB XY.2) * Qmat) ij.1 ij.2 := by
      change boolToZ2 ((outProj idx).eval (P'.allWires zBool)) = _
      simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, outProj]
      -- Swap sum over w and sums over a, b
      have hswap :
          (∑ w : Fin (k * k + k * k + C.mcSize),
            (∑ a : Fin n, ∑ b : Fin n, Pmat ij.1 a * Qmat b ij.2 * boolToZ2 ((outPulled a b).mask w)) *
              boolToZ2 (P'.allWires zBool w)) =
          ∑ a : Fin n, ∑ b : Fin n, Pmat ij.1 a * Qmat b ij.2 *
            (∑ w : Fin (k * k + k * k + C.mcSize),
              boolToZ2 ((outPulled a b).mask w) * boolToZ2 (P'.allWires zBool w)) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
      rw [hswap, ← Finset.sum_add_distrib]
      have hcombine : ∀ a : Fin n,
          (∑ b : Fin n, Pmat ij.1 a * Qmat b ij.2 * boolToZ2 (outPulled a b).const) +
          (∑ b : Fin n, Pmat ij.1 a * Qmat b ij.2 *
            ∑ w, boolToZ2 ((outPulled a b).mask w) * boolToZ2 (P'.allWires zBool w)) =
          ∑ b : Fin n, Pmat ij.1 a * Qmat b ij.2 * (ΦA XY.1 * ΦB XY.2) a b := by
        intro a
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hout_eval a b]
        unfold MCAffine.evalZ2; ring
      have hsum_eq :
          (∑ a : Fin n,
            ((∑ b : Fin n, Pmat ij.1 a * Qmat b ij.2 * boolToZ2 (outPulled a b).const) +
             (∑ b : Fin n, Pmat ij.1 a * Qmat b ij.2 *
               ∑ w, boolToZ2 ((outPulled a b).mask w) * boolToZ2 (P'.allWires zBool w)))) =
          ∑ a : Fin n, ∑ b : Fin n, Pmat ij.1 a * Qmat b ij.2 * (ΦA XY.1 * ΦB XY.2) a b :=
        Finset.sum_congr rfl fun a _ => hcombine a
      rw [hsum_eq]
      have hPQ : ∀ (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin (n - 2 * ℓ)),
          (Pmat * M * Qmat) i j = ∑ a : Fin n, ∑ b : Fin n, Pmat i a * Qmat b j * M a b := by
        intro M i j
        rw [Matrix.mul_apply]
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hPQ (ΦA XY.1 * ΦB XY.2) ij.1 ij.2]
    have hRHS : boolToZ2 (f2MM k zBool idx) = (XY.1 * XY.2) ij.1 ij.2 := by
      rw [← hzBool, hz_pack, hidx, boolToZ2_f2MM_packMatPair]
    rw [hLHS, hRHS, hMM_exact XY.1 XY.2]
  -- Apply degree-2 tensor-rank theorem to C'!
  exact deg2_mc_f2mm_ge_half_tensor_rank C' hC'_deg2 hC'_comp

/-- Corollary of `mm_circuit_deg2_on_subspace_tensor_rank_le` with `ℓ = ceilSqrt h`. -/
theorem mm_circuit_deg2_on_codim_subspace_ceilSqrt {n h : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (hcodim : (n * n + n * n) - Module.finrank (ZMod 2) V ≤ h)
    (hdeg2 : ∀ i : Fin (n * n + n * n + C.mcSize), IsDegLe 2 (fun x : V => C.program.wireZ2 i x.1)) :
    f2MMTensorRank (n - 2 * ceilSqrt h) ≤ 2 * C.mcSize :=
  mm_circuit_deg2_on_subspace_tensor_rank_le C hcomp V
    (le_trans hcodim (le_ceilSqrt_sq h)) hdeg2

/-! ### 4.3 [HEADLINE TRACK 8 THEOREM] Degree-3 `MM_n` Tensor-Rank Lower Bound -/

/-- **[HEADLINE TRACK 8 THEOREM — Erase Cubic Wires and Keep a Smaller Multiplier]:**
Let `C` be ANY arbitrary-depth Boolean circuit (`MCCircuit`) computing `n × n` binary matrix
multiplication `f2MM n` with `m = C.mcSize` AND gates, such that every wire has semantic
Boolean degree `≤ 3` (`IsDegLeProgram 3 C.program`). Let `t = cubicSpanDim C.program` be the
`𝔽₂`-dimension of the span of all cubic parts of its wires, and set
$$k = n - 2 \lceil \sqrt{2 t} \rceil.$$
Then unconditionally:
$$R_{\mathbb{F}_2}(\mathrm{MM}_k) \;\le\; 2 m.$$ -/
theorem track8_deg3_mc_f2mm_ge_half_tensor_rank {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hdeg : IsDegLeProgram 3 C.program)
    (hcomp : C.computes (f2MM n)) :
    f2MMTensorRank (n - 2 * ceilSqrt (2 * cubicSpanDim C.program)) ≤ 2 * C.mcSize := by
  obtain ⟨V, hcodim, hdeg2⟩ := stepA_deg3_program_erasure C.program hdeg
  exact mm_circuit_deg2_on_codim_subspace_ceilSqrt C hcomp V hcodim hdeg2

/-- **OpenAI `ω_{𝔽₂} = 9/4` Plug-In Corollary for Degree-3 `MM_n` Circuits:**
Any formal tensor-rank lower bound `R ≤ R_{𝔽₂}(MM_k)` (such as `R = ⌈k^{9/4}⌉` from Act I)
immediately yields `R ≤ 2 * C.mcSize` for every arbitrary-depth degree-`≤ 3` Boolean circuit
computing `f2MM n` with `k = n - 2 * ceilSqrt (2 * cubicSpanDim C.program)`. -/
theorem track8_deg3_mc_f2mm_of_tensor_rank_lb {n R : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hdeg : IsDegLeProgram 3 C.program)
    (hcomp : C.computes (f2MM n))
    (hR : R ≤ f2MMTensorRank (n - 2 * ceilSqrt (2 * cubicSpanDim C.program))) :
    R ≤ 2 * C.mcSize :=
  le_trans hR (track8_deg3_mc_f2mm_ge_half_tensor_rank C hdeg hcomp)

/-! ## Section 5: [GUITAR HARMONICS] Multi-Level Peeling Theorem & Exact Sharp Degree-4 Wall -/

/-! ### 5.1 [ADVANCE] General Multi-Level Peeling & Affine-Stepped Degree-`d` Theorem -/

/-- **General Single-Level Harmonic Peeling Lemma:**
Suppose on a subspace `V₀ ≤ 𝔽₂^N`, every wire of `P` has degree `≤ d + 1`, and whenever the
first wire of `P` exceeding degree `d` on a subspace `V ≤ V₀` is multiplied from two
degree-`≤ d` operands `u, v`, there exists a sub-subspace `V₁ ≤ V` of codimension drop `≤ c`
on which that wire drops to degree `≤ d`. Then ALL wires of `P` drop simultaneously to
degree `≤ d` on a subspace `V* ≤ V₀` of codimension drop `≤ c * degQuotDimOn P d V₀`. -/
theorem guitar_harmonics_peel_one_level {N m : ℕ} (P : MCProgram N m) (d c : ℕ)
    (hd : 1 ≤ d)
    (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hstep : ∀ (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (g : ℕ) (hg : g < m),
      V ≤ V₀ →
      (∀ k < N + g, ∀ hk : k < N + m, IsDegLe d (fun x : V => P.wireZ2 ⟨k, hk⟩ x.1)) →
      ¬ IsDegLe d (fun x : V => P.wireZ2 ⟨N + g, by omega⟩ x.1) →
      ∃ V₁ : Submodule (ZMod 2) (Fin N → ZMod 2),
        V₁ ≤ V ∧
        Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) V₁ ≤ c ∧
        IsDegLe d (fun x : V₁ => P.wireZ2 ⟨N + g, by omega⟩ x.1)) :
    ∃ V : Submodule (ZMod 2) (Fin N → ZMod 2),
      V ≤ V₀ ∧
      Module.finrank (ZMod 2) V₀ - Module.finrank (ZMod 2) V ≤ c * degQuotDimOn P d V₀ ∧
      ∀ i : Fin (N + m), IsDegLe d (fun x : V => P.wireZ2 i x.1) := by
  classical
  have hgen : ∀ (t : ℕ) (V : Submodule (ZMod 2) (Fin N → ZMod 2)),
      V ≤ V₀ → degQuotDimOn P d V ≤ t →
      ∃ V' : Submodule (ZMod 2) (Fin N → ZMod 2),
        V' ≤ V ∧
        Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) V' ≤ c * t ∧
        ∀ i : Fin (N + m), IsDegLe d (fun x : V' => P.wireZ2 i x.1) := by
    intro t
    induction t with
    | zero =>
        intro V _ ht0
        refine ⟨V, le_rfl, by omega, fun i => ?_⟩
        have hbot : Submodule.span (ZMod 2)
            (Set.range fun j : Fin (N + m) =>
              Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 j x.1)) = ⊥ :=
          Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero ht0)
        have hmem : Submodule.Quotient.mk (p := degLeSubmodule V d)
            (fun x : V => P.wireZ2 i x.1) ∈ (⊥ : Submodule (ZMod 2) _) := by
          rw [← hbot]; exact Submodule.subset_span ⟨i, rfl⟩
        rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hmem
        exact hmem
    | succ t ih =>
        intro V hV_le ht
        by_cases hall : ∀ i : Fin (N + m), IsDegLe d (fun x : V => P.wireZ2 i x.1)
        · exact ⟨V, le_rfl, by omega, hall⟩
        · have hex : ∃ k : ℕ, ∃ hk : k < N + m,
              ¬ IsDegLe d (fun x : V => P.wireZ2 ⟨k, hk⟩ x.1) := by
            push Not at hall; rcases hall with ⟨i, hi⟩; exact ⟨i.1, i.isLt, hi⟩
          let k₀ := Nat.find hex
          rcases Nat.find_spec hex with ⟨hk₀_lt, hk₀_not⟩
          have hk₀_min : ∀ k < k₀, ∀ hk : k < N + m,
              IsDegLe d (fun x : V => P.wireZ2 ⟨k, hk⟩ x.1) := by
            intro k hlt hk; by_contra hnot; exact Nat.find_min hex hlt ⟨hk, hnot⟩
          have hk₀_ge : N ≤ k₀ := by
            by_contra hltN
            push Not at hltN
            apply hk₀_not
            have heq : (fun x : V => P.wireZ2 ⟨k₀, hk₀_lt⟩ x.1) =
                (coordLin ⟨k₀, hltN⟩).comp V.subtype := funext fun x =>
              mcProgram_input_wire_eq P ⟨k₀, hltN⟩ x.1
            rw [heq]; exact isDegLe_linear d hd _
          let g := k₀ - N
          have hg_lt : g < m := by omega
          have hNg : (⟨N + g, by omega⟩ : Fin (N + m)) = ⟨k₀, hk₀_lt⟩ := Fin.ext (by dsimp only [g]; omega)
          have hnot_g : ¬ IsDegLe d (fun x : V => P.wireZ2 ⟨N + g, by omega⟩ x.1) := by
            rwa [hNg]
          have hmin_g : ∀ k < N + g, ∀ hk : k < N + m,
              IsDegLe d (fun x : V => P.wireZ2 ⟨k, hk⟩ x.1) := fun k hlt hk =>
            hk₀_min k (by omega) hk
          obtain ⟨V₁, hV₁_le, hV₁_codim, hV₁_yes⟩ := hstep V g hg_lt hV_le hmin_g hnot_g
          have hdrop := degQuotDimOn_strict_drop P d hV₁_le ⟨N + g, by omega⟩ hnot_g hV₁_yes
          obtain ⟨V₂, hV₂_le, hV₂_codim, hV₂_deg⟩ := ih V₁ (le_trans hV₁_le hV_le) (by omega)
          refine ⟨V₂, le_trans hV₂_le hV₁_le, ?_, hV₂_deg⟩
          have hd1 : Module.finrank (ZMod 2) V₁ ≤ Module.finrank (ZMod 2) V := Submodule.finrank_mono hV₁_le
          have hd2 : Module.finrank (ZMod 2) V₂ ≤ Module.finrank (ZMod 2) V₁ := Submodule.finrank_mono hV₂_le
          calc Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) V₂
              = (Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) V₁) +
                (Module.finrank (ZMod 2) V₁ - Module.finrank (ZMod 2) V₂) := by omega
            _ ≤ c + c * t := Nat.add_le_add hV₁_codim hV₂_codim
            _ = c * (t + 1) := by ring
  exact hgen (degQuotDimOn P d V₀) V₀ le_rfl le_rfl

/-- An `MCProgram` is *affine-stepped above degree 3* if every gate wire that exceeds degree `3`
has at least one affine (`IsDegLe 1`) operand (while degree-3 gates remain completely unrestricted!). -/
def IsAffineSteppedAbove3 {N m : ℕ} (P : MCProgram N m) : Prop :=
  ∀ (g : ℕ) (hg : g < m),
    ¬ IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) →
    ∃ (L₁ L₂ : MCAffine (N + g)),
      (∀ x : Fin N → ZMod 2,
        P.wireZ2 ⟨N + g, by omega⟩ x =
          (boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
          (boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      (IsDegLe 1 (fun x : Fin N → ZMod 2 =>
          boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∨
       IsDegLe 1 (fun x : Fin N → ZMod 2 =>
          boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))

/-- An affine (`IsDegLe 1`) function `f : E → 𝔽₂` has vanishing polar form, hence is `L x + c`
and becomes constant `c` on the codimension-`≤ 1` hyperplane `ker L`. -/
lemma isDegLe_one_iff_polarForm_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {f : E → ZMod 2} (hf : IsDegLe 1 f) :
    ∃ (L : E →ₗ[ZMod 2] ZMod 2) (c : ZMod 2), ∀ x : E, f x = L x + c := by
  apply (polarForm_eq_zero_iff_affine f).mp
  funext x y
  have h := congrFun (hf ![x, y]) 0
  change f2Deriv x (f2Deriv y f) 0 = 0 at h
  rw [f2Deriv_two_eq, zero_add, zero_add] at h
  exact h

/-- **[STRONGER UNBOUNDED-DEGREE GUITAR-HARMONICS THEOREM]:**
Suppose an arbitrary-depth `m`-AND Boolean circuit `C` computing `f2MM n` satisfies
`IsAffineSteppedAbove3 C.program` — with **NO global degree cap `d`** and **NO sum over
higher levels**! Taking the first wire exceeding degree `2` on the current subspace `V`:
- if its global degree is `≤ 3`, Step A drops it to degree `≤ 2` in `≤ 2` cuts;
- otherwise, `IsAffineSteppedAbove3` supplies a factorization through earlier wires with at least
  one affine operand, which drops it to degree `≤ 2` in `≤ 1 ≤ 2` cuts!
Applying `guitar_harmonics_peel_one_level` directly with `d = 2, c = 2` yields unconditionally:
$$R_{\mathbb{F}_2}\!\big(\mathrm{MM}_{n - 2\lceil\sqrt{2\,t_{\ge 3}}\rceil}\big) \;\le\; 2m, \qquad t_{\ge 3} = \mathrm{degQuotDim}(P, 2).$$ -/
theorem guitar_harmonics_affine_stepped_unbounded_tensor_rank_le {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (haff : IsAffineSteppedAbove3 C.program)
    (hcomp : C.computes (f2MM n)) :
    f2MMTensorRank (n - 2 * ceilSqrt (2 * degQuotDim C.program 2)) ≤ 2 * C.mcSize := by
  let N := n * n + n * n
  obtain ⟨V₂, _, hV₂_codim, hV₂_deg2⟩ :=
    guitar_harmonics_peel_one_level C.program 2 2 (by omega) ⊤
      (fun V g hg _ hmin _ => by
        by_cases hdeg3 : IsDegLe 3 (C.program.wireZ2 ⟨N + g, by omega⟩)
        · -- Global degree ≤ 3: apply Step A directly (≤ 2 cuts)!
          obtain ⟨L₁, L₂, hgate⟩ := mcProgram_gate_wire_eq_mul C.program g hg
          let u : V → ZMod 2 := fun x =>
            boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x.1
          let v : V → ZMod 2 := fun x =>
            boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x.1
          have hu2 : IsDegLe 2 u := isDegLe_add (isDegLe_const 2 _)
            (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hmin j.1 (by omega) (by omega)))
          have hv2 : IsDegLe 2 v := isDegLe_add (isDegLe_const 2 _)
            (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hmin j.1 (by omega) (by omega)))
          have huv_eq : (fun x : V => u x * v x) = fun x : V => C.program.wireZ2 ⟨N + g, by omega⟩ x.1 :=
            funext fun x => (hgate x.1).symm
          have huv3 : IsDegLe 3 (fun x : V => u x * v x) := by
            rw [huv_eq]
            exact isDegLe_comp_linear V.subtype hdeg3
          let dV := Module.finrank (ZMod 2) V
          let eV : V ≃ₗ[ZMod 2] (Fin dV → ZMod 2) := (Module.finBasis (ZMod 2) V).equivFun
          obtain ⟨μ₁, μ₂, hcut⟩ := stepA_single_cubic_two_cuts
            (u := fun z => u (eV.symm z)) (v := fun z => v (eV.symm z))
            (isDegLe_comp_linear eV.symm.toLinearMap (f := u) hu2)
            (isDegLe_comp_linear eV.symm.toLinearMap (f := v) hv2)
            (isDegLe_comp_linear eV.symm.toLinearMap (f := fun x : V => u x * v x) huv3)
          let L₁' := μ₁.comp eV.toLinearMap
          let L₂' := μ₂.comp eV.toLinearMap
          let K := LinearMap.ker L₁' ⊓ LinearMap.ker L₂'
          let V₁ := K.map V.subtype
          have hV₁_le : V₁ ≤ V := Submodule.map_subtype_le V K
          refine ⟨V₁, hV₁_le, ?_, ?_⟩
          · let π₂ : V →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
              { toFun := fun x i => if i = 0 then L₁' x else L₂' x
                map_add' := fun _ _ => by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
                map_smul' := fun _ _ => by
                  funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
            have hker : LinearMap.ker π₂ = K := by
              ext x; simp only [LinearMap.mem_ker, K, Submodule.mem_inf]
              constructor
              · intro hx; exact ⟨by simpa [π₂] using congrFun hx 0, by simpa [π₂] using congrFun hx 1⟩
              · rintro ⟨h1, h2⟩; funext i; fin_cases i <;> simp [π₂, h1, h2]
            have hrn := LinearMap.finrank_range_add_finrank_ker π₂
            have hrange_le : Module.finrank (ZMod 2) (LinearMap.range π₂) ≤ 2 := by
              have hle := Submodule.finrank_le (LinearMap.range π₂)
              simpa [Module.finrank_fin_fun] using hle
            have hV₁_dim : Module.finrank (ZMod 2) V₁ = Module.finrank (ZMod 2) K :=
              Submodule.finrank_map_subtype_eq V K
            rw [hker] at hrn; omega
          · let toK : V₁ →ₗ[ZMod 2] ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) :=
              { toFun := fun x =>
                  let hx : ⟨x.1, hV₁_le x.2⟩ ∈ K := by
                    rcases x.2 with ⟨y, hy, hyx⟩
                    have : y = ⟨x.1, hV₁_le x.2⟩ := Subtype.ext hyx
                    rwa [← this]
                  ⟨eV ⟨x.1, hV₁_le x.2⟩, hx.1, hx.2⟩
                map_add' := fun x₁ x₂ => Subtype.ext (by
                  change eV (Submodule.inclusion hV₁_le (x₁ + x₂)) =
                    eV (Submodule.inclusion hV₁_le x₁) + eV (Submodule.inclusion hV₁_le x₂)
                  rw [map_add, map_add])
                map_smul' := fun c x => Subtype.ext (by
                  change eV (Submodule.inclusion hV₁_le (c • x)) =
                    c • eV (Submodule.inclusion hV₁_le x)
                  rw [map_smul, map_smul]) }
            have heq : (fun x : V₁ => C.program.wireZ2 ⟨N + g, by omega⟩ x.1) =
                fun x => (fun z : ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) =>
                  u (eV.symm z.1) * v (eV.symm z.1)) (toK x) := by
              funext x
              have h1 := congrFun huv_eq ⟨x.1, hV₁_le x.2⟩
              dsimp only [toK, LinearMap.coe_mk, AddHom.coe_mk]
              rw [LinearEquiv.symm_apply_apply]; exact h1.symm
            rw [heq]
            exact isDegLe_comp_linear toK
              (f := fun z : ↥(LinearMap.ker μ₁ ⊓ LinearMap.ker μ₂) => u (eV.symm z.1) * v (eV.symm z.1))
              hcut
        · -- Global degree > 3: IsAffineSteppedAbove3 gives a factorization through earlier wires
          -- with an affine operand; killing its linear part takes ≤ 1 ≤ 2 cuts!
          obtain ⟨L₁, L₂, hgate, haff_or⟩ := haff g hg hdeg3
          let u : V → ZMod 2 := fun x =>
            boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x.1
          let v : V → ZMod 2 := fun x =>
            boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x.1
          have hu2 : IsDegLe 2 u := isDegLe_add (isDegLe_const 2 _)
            (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hmin j.1 (by omega) (by omega)))
          have hv2 : IsDegLe 2 v := isDegLe_add (isDegLe_const 2 _)
            (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hmin j.1 (by omega) (by omega)))
          have cut_from_affine : ∀ (f_aff f_other : V → ZMod 2),
              IsDegLe 1 f_aff → IsDegLe 2 f_other →
              (∀ x : V, C.program.wireZ2 ⟨N + g, by omega⟩ x.1 = f_aff x * f_other x) →
              ∃ V₁ : Submodule (ZMod 2) (Fin N → ZMod 2),
                V₁ ≤ V ∧
                Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) V₁ ≤ 2 ∧
                IsDegLe 2 (fun x : V₁ => C.program.wireZ2 ⟨N + g, by omega⟩ x.1) := by
            intro f_aff f_other hfa hfo hprod
            obtain ⟨L, c0, hLc⟩ := isDegLe_one_iff_polarForm_zero hfa
            let V₁ := (LinearMap.ker L).map V.subtype
            have hV₁_le : V₁ ≤ V := Submodule.map_subtype_le V (LinearMap.ker L)
            refine ⟨V₁, hV₁_le, ?_, ?_⟩
            · have hrn := LinearMap.finrank_range_add_finrank_ker L
              have hr : Module.finrank (ZMod 2) (LinearMap.range L) ≤ 1 := by
                have hle := Submodule.finrank_le (LinearMap.range L)
                simpa [Module.finrank_self] using hle
              have hdim1 : Module.finrank (ZMod 2) V₁ = Module.finrank (ZMod 2) (LinearMap.ker L) :=
                Submodule.finrank_map_subtype_eq V _
              rw [hdim1]; omega
            · have heq : (fun x : V₁ => C.program.wireZ2 ⟨N + g, by omega⟩ x.1) =
                  fun x => c0 * f_other (Submodule.inclusion hV₁_le x) := by
                funext x
                have hmem : (Submodule.inclusion hV₁_le x) ∈ LinearMap.ker L := by
                  rcases x.2 with ⟨y, hy, hyx⟩
                  have : y = Submodule.inclusion hV₁_le x := Subtype.ext hyx
                  rwa [← this]
                have hL0 : L (Submodule.inclusion hV₁_le x) = 0 := hmem
                have hval : (Submodule.inclusion hV₁_le x).1 = x.1 := rfl
                rw [← hval, hprod _, hLc _, hL0, zero_add]
              rw [heq]
              exact isDegLe_smul c0 (isDegLe_comp_linear (Submodule.inclusion hV₁_le) (f := f_other) hfo)
          rcases haff_or with hu1 | hv1
          · exact cut_from_affine u v
              (isDegLe_comp_linear V.subtype
                (f := fun x : Fin N → ZMod 2 => boolToZ2 L₁.const +
                  ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x) hu1)
              hv2 (fun x => hgate x.1)
          · exact cut_from_affine v u
              (isDegLe_comp_linear V.subtype
                (f := fun x : Fin N → ZMod 2 => boolToZ2 L₂.const +
                  ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x) hv1)
              hu2 (fun x => by rw [hgate x.1, mul_comm]))
  rw [finrank_top, Module.finrank_fin_fun, degQuotDimOn_top] at hV₂_codim
  exact mm_circuit_deg2_on_codim_subspace_ceilSqrt C hcomp V₂ hV₂_codim hV₂_deg2

/-- **[POSITIVE GUITAR-HARMONICS THEOREM — Bounded-Degree Corollary]:**
Immediate corollary of `guitar_harmonics_affine_stepped_unbounded_tensor_rank_le` via
`f2MMTensorRank_mono` and `ceilSqrt_mono`. -/
theorem guitar_harmonics_affine_stepped_deg_d_tensor_rank_le {n d : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (_hdeg : IsDegLeProgram d C.program)
    (haff : IsAffineSteppedAbove3 C.program)
    (hcomp : C.computes (f2MM n)) :
    let h := (∑ j ∈ Finset.Icc 4 d, degQuotDim C.program (j - 1)) + 2 * cubicSpanDim C.program
    f2MMTensorRank (n - 2 * ceilSqrt h) ≤ 2 * C.mcSize := by
  intro h
  have hle_h : 2 * degQuotDim C.program 2 ≤ h := Nat.le_add_left _ _
  have hle_k : n - 2 * ceilSqrt h ≤ n - 2 * ceilSqrt (2 * degQuotDim C.program 2) :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 (ceilSqrt_mono hle_h)) n
  exact le_trans (f2MMTensorRank_mono hle_k)
    (guitar_harmonics_affine_stepped_unbounded_tensor_rank_le C haff hcomp)

/-! ### 5.2 [WALL] Exact Sharp Degree-4 Guitar-Harmonic Wall (`c*(A_r * B_r) = r`) -/

/-- Left disjoint rank-`2r` quadratic `A_r(z) = ∑_{i < r} z_{2i} z_{2i+1}` on `𝔽₂^{4r}`. -/
def quadHalfLeft (r : ℕ) (z : Fin (4 * r) → ZMod 2) : ZMod 2 :=
  ∑ i : Fin r, z ⟨2 * i.1, by omega⟩ * z ⟨2 * i.1 + 1, by omega⟩

/-- Right disjoint rank-`2r` quadratic `B_r(z) = ∑_{i < r} z_{2r+2i} z_{2r+2i+1}` on `𝔽₂^{4r}`. -/
def quadHalfRight (r : ℕ) (z : Fin (4 * r) → ZMod 2) : ZMod 2 :=
  ∑ i : Fin r, z ⟨2 * r + 2 * i.1, by omega⟩ * z ⟨2 * r + 2 * i.1 + 1, by omega⟩

/-- The single degree-4 wire `w_r = A_r * B_r` on `𝔽₂^{4r}` witnessing the sharp Degree-4 Wall. -/
def deg4WallFn (r : ℕ) (z : Fin (4 * r) → ZMod 2) : ZMod 2 :=
  quadHalfLeft r z * quadHalfRight r z

lemma quadHalfLeft_isDegLe_two (r : ℕ) : IsDegLe 2 (quadHalfLeft r) := by
  refine isDegLe_sum Finset.univ _ fun i _ => ?_
  exact isDegLe_mul (isDegLe_linear 1 le_rfl (coordLin ⟨2 * i.1, by omega⟩))
    (isDegLe_linear 1 le_rfl (coordLin ⟨2 * i.1 + 1, by omega⟩))

lemma quadHalfRight_isDegLe_two (r : ℕ) : IsDegLe 2 (quadHalfRight r) := by
  refine isDegLe_sum Finset.univ _ fun i _ => ?_
  exact isDegLe_mul (isDegLe_linear 1 le_rfl (coordLin ⟨2 * r + 2 * i.1, by omega⟩))
    (isDegLe_linear 1 le_rfl (coordLin ⟨2 * r + 2 * i.1 + 1, by omega⟩))

/-- Symplectic pairing involution `J_m` swapping each pair `(2k ↔ 2k+1)` on `𝔽₂^{2m}`. -/
def sympFlip (m : ℕ) : (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2) where
  toFun x i := if h : i.1 % 2 = 0 then x ⟨i.1 + 1, by omega⟩ else x ⟨i.1 - 1, by omega⟩
  invFun x i := if h : i.1 % 2 = 0 then x ⟨i.1 + 1, by omega⟩ else x ⟨i.1 - 1, by omega⟩
  map_add' _ _ := by funext i; simp only [Pi.add_apply]; split_ifs <;> rfl
  map_smul' _ _ := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl
  left_inv x := by
    funext i
    by_cases h : i.1 % 2 = 0
    · have h1 : ¬ (i.1 + 1) % 2 = 0 := by omega
      simp only [h, h1, ↓reduceDIte]
      exact congrArg x (Fin.ext (Nat.add_sub_cancel i.1 1))
    · have h1 : (i.1 - 1) % 2 = 0 := by omega
      simp only [h, h1, ↓reduceDIte]
      exact congrArg x (Fin.ext (by dsimp only; omega))
  right_inv x := by
    funext i
    by_cases h : i.1 % 2 = 0
    · have h1 : ¬ (i.1 + 1) % 2 = 0 := by omega
      simp only [h, h1, ↓reduceDIte]
      exact congrArg x (Fin.ext (Nat.add_sub_cancel i.1 1))
    · have h1 : (i.1 - 1) % 2 = 0 := by omega
      simp only [h, h1, ↓reduceDIte]
      exact congrArg x (Fin.ext (by dsimp only; omega))

lemma polarForm_sympQuad_eq_dotProduct_sympFlip (m : ℕ) (x y : Fin (2 * m) → ZMod 2) :
    polarForm (sympQuad (2 * m) m le_rfl) x y = dotProduct (sympFlip m x) y := by
  rw [polarForm_sympQuad]
  unfold dotProduct
  -- Pair off even and odd indices via equivalence Fin m × Fin 2 ≃ Fin (2 * m)
  let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
    { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun i => (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨k, b⟩ => by
        apply Prod.ext
        · apply Fin.ext; dsimp only; omega
        · apply Fin.ext; dsimp only; omega
      right_inv := fun i => Fin.ext (by dsimp only; omega) }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_two]
  have h0 : (2 * k.1 + (0 : Fin 2).1) % 2 = 0 := by simp
  have h1 : ¬ (2 * k.1 + (1 : Fin 2).1) % 2 = 0 := by simp
  have he0 : e (k, 0) = ⟨2 * k.1, by omega⟩ := Fin.ext (by simp [e])
  have he1 : e (k, 1) = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by simp [e])
  rw [he0, he1]
  simp only [sympFlip, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Nat.mul_mod_right, ↓reduceDIte]
  have hodd : ¬ (2 * k.1 + 1) % 2 = 0 := by omega
  simp only [hodd, ↓reduceDIte]
  have hsub : (⟨2 * k.1 + 1 - 1, by omega⟩ : Fin (2 * m)) = ⟨2 * k.1, by omega⟩ :=
    Fin.ext (Nat.add_sub_cancel _ 1)
  rw [hsub]; ring

/-- Every totally isotropic subspace `Z ≤ 𝔽₂^{2m}` for `sympQuad (2m) m` has `dim Z ≤ m`. -/
lemma isotropic_finrank_le_half {m : ℕ}
    (Z : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2))
    (hiso : ∀ x ∈ Z, ∀ y ∈ Z, polarForm (sympQuad (2 * m) m le_rfl) x y = 0) :
    Module.finrank (ZMod 2) Z ≤ m := by
  have hle : Z.map (sympFlip m).toLinearMap ≤ vecPerp Z := by
    rintro _ ⟨x, hx, rfl⟩ y hy
    change dotProduct y (sympFlip m x) = 0
    rw [dotProduct_comm, ← polarForm_sympQuad_eq_dotProduct_sympFlip]
    exact hiso x hx y hy
  have hdim1 : Module.finrank (ZMod 2) Z = Module.finrank (ZMod 2) (Z.map (sympFlip m).toLinearMap) :=
    (LinearEquiv.finrank_map_eq (sympFlip m) Z).symm
  have hdim2 : Module.finrank (ZMod 2) (vecPerp Z) + Module.finrank (ZMod 2) Z = 2 * m :=
    finrank_vecPerp_add Z
  have hmono := Submodule.finrank_mono hle
  omega

/-- **[SHARP DEGREE-4 GUITAR-HARMONIC WALL — Lower Bound]:**
For EVERY `r ≥ 1`, EVERY linear subspace `K ≤ 𝔽₂^{4r}` of codimension `4r - finrank K < r`,
and EVERY affine shift `s ∈ 𝔽₂^{4r}`, the single degree-4 wire `deg4WallFn r = A_r * B_r`
restricted to `K + s` STILL has exact algebraic degree `4` (`¬ IsDegLe 3`).
Neither homogeneous nor affine parity cuts can drop its degree below `4` in fewer than `r` cuts! -/
theorem deg4_wall_affine_subspace_resists_lt_r_cuts {r : ℕ} (hr1 : 1 ≤ r)
    (K : Submodule (ZMod 2) (Fin (4 * r) → ZMod 2))
    (hcodim : 4 * r - Module.finrank (ZMod 2) K < r)
    (s : Fin (4 * r) → ZMod 2) :
    ¬ IsDegLe 3 (fun x : K => deg4WallFn r (x.1 + s)) := by
  -- Left/right half projections πL, πR : 𝔽₂^{4r} →ₗ 𝔽₂^{2r}
  let πL : (Fin (4 * r) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * r) → ZMod 2) :=
    { toFun := fun z i => z ⟨i.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let πR : (Fin (4 * r) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * r) → ZMod 2) :=
    { toFun := fun z i => z ⟨2 * r + i.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hAL : ∀ z, quadHalfLeft r z = sympQuad (2 * r) r le_rfl (πL z) := fun _ => rfl
  have hBR : ∀ z, quadHalfRight r z = sympQuad (2 * r) r le_rfl (πR z) := fun _ => rfl
  have hAB_sum : ∀ z : Fin (4 * r) → ZMod 2,
      quadHalfLeft r z + quadHalfRight r z = sympQuad (4 * r) (2 * r) (by omega) z := by
    intro z
    unfold quadHalfLeft quadHalfRight sympQuad
    have h2r : 2 * r = r + r := by omega
    rw [← Equiv.sum_comp (finCongr h2r.symm), Fin.sum_univ_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast, Fin.val_natAdd]
    exact congrArg₂ (· * ·)
      (congrArg z (Fin.ext (by dsimp only; omega)))
      (congrArg z (Fin.ext (by dsimp only; omega)))
  -- Helper: isotropic dimension bounds for A_r, B_r, (A_r ∧ B_r), and A_r + B_r
  have hkerL_dim : Module.finrank (ZMod 2) (LinearMap.ker πL) = 2 * r := by
    have hsurj : Function.Surjective πL := fun v =>
      ⟨fun i => if h : i.1 < 2 * r then v ⟨i.1, h⟩ else 0, by funext i; simp [πL, i.isLt]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker πL
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    omega
  have hkerR_dim : Module.finrank (ZMod 2) (LinearMap.ker πR) = 2 * r := by
    have hsurj : Function.Surjective πR := fun v =>
      ⟨fun i => if h : 2 * r ≤ i.1 then v ⟨i.1 - 2 * r, by omega⟩ else 0,
       by funext i; simp [πR]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker πR
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    omega
  have hiso_A : ∀ Z : Submodule (ZMod 2) (Fin (4 * r) → ZMod 2),
      (∀ x ∈ Z, ∀ y ∈ Z, polarForm (quadHalfLeft r) x y = 0) →
      Module.finrank (ZMod 2) Z ≤ 3 * r := by
    intro Z hZ
    have himg : Module.finrank (ZMod 2) (Z.map πL) ≤ r := by
      refine isotropic_finrank_le_half (Z.map πL) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have h := hZ x hx y hy
      rwa [show quadHalfLeft r = fun z => sympQuad (2 * r) r le_rfl (πL z) from funext hAL,
           polarForm_comp_linear] at h
    have hrn := LinearMap.finrank_range_add_finrank_ker (πL.domRestrict Z)
    have hrg : LinearMap.range (πL.domRestrict Z) = Z.map πL := by
      ext y; simp [Submodule.mem_map]
    have hker_le : (LinearMap.ker (πL.domRestrict Z)).map Z.subtype ≤ LinearMap.ker πL := by
      rintro _ ⟨x, hx, rfl⟩; exact hx
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker (πL.domRestrict Z)) ≤ 2 * r := by
      rw [← Submodule.finrank_map_subtype_eq Z _]
      exact le_trans (Submodule.finrank_mono hker_le) (le_of_eq hkerL_dim)
    rw [hrg] at hrn
    omega
  have hiso_B : ∀ Z : Submodule (ZMod 2) (Fin (4 * r) → ZMod 2),
      (∀ x ∈ Z, ∀ y ∈ Z, polarForm (quadHalfRight r) x y = 0) →
      Module.finrank (ZMod 2) Z ≤ 3 * r := by
    intro Z hZ
    have himg : Module.finrank (ZMod 2) (Z.map πR) ≤ r := by
      refine isotropic_finrank_le_half (Z.map πR) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have h := hZ x hx y hy
      rwa [show quadHalfRight r = fun z => sympQuad (2 * r) r le_rfl (πR z) from funext hBR,
           polarForm_comp_linear] at h
    have hrn := LinearMap.finrank_range_add_finrank_ker (πR.domRestrict Z)
    have hrg : LinearMap.range (πR.domRestrict Z) = Z.map πR := by
      ext y; simp [Submodule.mem_map]
    have hker_le : (LinearMap.ker (πR.domRestrict Z)).map Z.subtype ≤ LinearMap.ker πR := by
      rintro _ ⟨x, hx, rfl⟩; exact hx
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker (πR.domRestrict Z)) ≤ 2 * r := by
      rw [← Submodule.finrank_map_subtype_eq Z _]
      exact le_trans (Submodule.finrank_mono hker_le) (le_of_eq hkerR_dim)
    rw [hrg] at hrn
    omega
  have hiso_both : ∀ Z : Submodule (ZMod 2) (Fin (4 * r) → ZMod 2),
      (∀ x ∈ Z, ∀ y ∈ Z, polarForm (quadHalfLeft r) x y = 0) →
      (∀ x ∈ Z, ∀ y ∈ Z, polarForm (quadHalfRight r) x y = 0) →
      Module.finrank (ZMod 2) Z ≤ 2 * r := by
    intro Z hZA hZB
    have himgL : Module.finrank (ZMod 2) (Z.map πL) ≤ r := by
      refine isotropic_finrank_le_half (Z.map πL) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have h := hZA x hx y hy
      rwa [show quadHalfLeft r = fun z => sympQuad (2 * r) r le_rfl (πL z) from funext hAL,
           polarForm_comp_linear] at h
    have himgR : Module.finrank (ZMod 2) (Z.map πR) ≤ r := by
      refine isotropic_finrank_le_half (Z.map πR) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have h := hZB x hx y hy
      rwa [show quadHalfRight r = fun z => sympQuad (2 * r) r le_rfl (πR z) from funext hBR,
           polarForm_comp_linear] at h
    -- πR is injective on Z ⊓ ker πL because πL z = 0 ∧ πR z = 0 → z = 0!
    let K_L : Submodule (ZMod 2) (Fin (4 * r) → ZMod 2) := Z ⊓ LinearMap.ker πL
    have hker_inj : Function.Injective (πR.domRestrict K_L) := by
      intro x₁ x₂ h
      apply Subtype.ext
      funext i
      by_cases hi : i.1 < 2 * r
      · have h1 : πL x₁.1 ⟨i.1, hi⟩ = 0 := congrFun x₁.2.2 ⟨i.1, hi⟩
        have h2 : πL x₂.1 ⟨i.1, hi⟩ = 0 := congrFun x₂.2.2 ⟨i.1, hi⟩
        exact h1.trans h2.symm
      · have hR := congrFun h ⟨i.1 - 2 * r, by omega⟩
        simp only [LinearMap.domRestrict_apply, πR, LinearMap.coe_mk, AddHom.coe_mk] at hR
        have hi_eq : (⟨2 * r + (i.1 - 2 * r), by omega⟩ : Fin (4 * r)) = i :=
          Fin.ext (by dsimp only; omega)
        rwa [hi_eq] at hR
    have hker_le_R : LinearMap.range (πR.domRestrict K_L) ≤ Z.map πR := by
      rintro _ ⟨x, rfl⟩; exact ⟨x.1, x.2.1, rfl⟩
    have hker_dim : Module.finrank (ZMod 2) K_L ≤ r := by
      have heq : Module.finrank (ZMod 2) K_L = Module.finrank (ZMod 2) (LinearMap.range (πR.domRestrict K_L)) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (πR.domRestrict K_L)
        rw [LinearMap.ker_eq_bot.mpr hker_inj, finrank_bot, add_zero] at hrn
        exact hrn.symm
      rw [heq]
      exact le_trans (Submodule.finrank_mono hker_le_R) himgR
    have hrn := LinearMap.finrank_range_add_finrank_ker (πL.domRestrict Z)
    have hrg : LinearMap.range (πL.domRestrict Z) = Z.map πL := by
      ext y; simp [Submodule.mem_map]
    have hker_eq : (LinearMap.ker (πL.domRestrict Z)).map Z.subtype = K_L := by
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply, K_L, Submodule.mem_inf]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
      · rintro ⟨hxZ, hxL⟩; exact ⟨⟨x, hxZ⟩, hxL, rfl⟩
    have hker_dim2 : Module.finrank (ZMod 2) (LinearMap.ker (πL.domRestrict Z)) = Module.finrank (ZMod 2) K_L := by
      rw [← hker_eq]
      exact (Submodule.finrank_map_subtype_eq Z _).symm
    rw [hrg, hker_dim2] at hrn
    omega
  have hiso_AB : ∀ Z : Submodule (ZMod 2) (Fin (4 * r) → ZMod 2),
      (∀ x ∈ Z, ∀ y ∈ Z, polarForm (quadHalfLeft r + quadHalfRight r) x y = 0) →
      Module.finrank (ZMod 2) Z ≤ 2 * r := by
    intro Z hZ
    have hfn : quadHalfLeft r + quadHalfRight r = sympQuad (4 * r) (2 * r) (by omega) := funext hAB_sum
    -- Cast Fin (4 * r) to Fin (2 * (2 * r)) via ring equality
    have h22 : 2 * (2 * r) = 4 * r := by ring
    let eCast : (Fin (4 * r) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * (2 * r)) → ZMod 2) :=
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr h22)
    have hsymp_cast : ∀ x y : Fin (4 * r) → ZMod 2,
        polarForm (sympQuad (2 * (2 * r)) (2 * r) le_rfl) (eCast x) (eCast y) =
        polarForm (quadHalfLeft r + quadHalfRight r) x y := fun x y => by
      rw [hfn, polarForm_sympQuad, polarForm_sympQuad]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [eCast, finCongr]
    have hdim := isotropic_finrank_le_half (Z.map eCast.toLinearMap) (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      change polarForm (sympQuad (2 * (2 * r)) (2 * r) le_rfl) (eCast x) (eCast y) = 0
      rw [hsymp_cast x y]; exact hZ x hx y hy)
    rwa [LinearEquiv.finrank_map_eq] at hdim
  -- Main contradiction proof assuming IsDegLe 3 (fun x : K => deg4WallFn r (x.1 + s))
  intro hdeg3
  have hK_le : Module.finrank (ZMod 2) K ≤ 4 * r := by
    have := Submodule.finrank_le K; simpa [Module.finrank_fin_fun] using this
  -- Handle r = 1 directly: K has finrank 4, so K = ⊤, and deriv4Basis (w (· + s)) 0 1 2 3 = 1!
  by_cases hr_eq1 : r = 1
  · subst hr_eq1
    have hK_top : K = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    have hdeg3_all : IsDegLe 3 (fun z : Fin 4 → ZMod 2 => deg4WallFn 1 (z + s)) := by
      let eTop : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] K :=
        (Submodule.topEquiv.symm).trans (LinearEquiv.ofEq ⊤ K hK_top.symm)
      have heq : (fun z : Fin 4 → ZMod 2 => deg4WallFn 1 (z + s)) =
          fun z => (fun x : K => deg4WallFn 1 (x.1 + s)) (eTop z) := funext fun z => rfl
      rw [heq]
      exact isDegLe_comp_linear eTop.toLinearMap (f := fun x : K => deg4WallFn 1 (x.1 + s)) hdeg3
    have h0 := deriv4Basis_eq_zero_of_isDegLe3 hdeg3_all 0 1 2 3
    -- Expand deg4WallFn 1 (z + s) = (z0 + s0)(z1 + s1)(z2 + s2)(z3 + s3) = z0z1z2z3 + lower deg!
    have hcheck1 : ∀ s' : Fin 4 → ZMod 2,
        deriv4Basis (fun z : Fin 4 → ZMod 2 => deg4WallFn 1 (z + s')) 0 1 2 3 = 1 := by
      decide
    rw [hcheck1 s] at h0
    exact absurd h0 (by decide)
  · have hr2 : 2 ≤ r := by omega
    -- General case r ≥ 2: transport to Fin d → 𝔽₂ via basis of K and symplectic basis of A_r|_K
    let d := Module.finrank (ZMod 2) K
    let eK : (Fin d → ZMod 2) ≃ₗ[ZMod 2] K := (Module.finBasis (ZMod 2) K).equivFun.symm
    let u : (Fin d → ZMod 2) → ZMod 2 := fun z => quadHalfLeft r ((eK z).1 + s)
    let v : (Fin d → ZMod 2) → ZMod 2 := fun z => quadHalfRight r ((eK z).1 + s)
    have hu : IsDegLe 2 u := isDegLe_comp_affine (K.subtype.comp eK.toLinearMap) s (quadHalfLeft_isDegLe_two r)
    have hv : IsDegLe 2 v := isDegLe_comp_affine (K.subtype.comp eK.toLinearMap) s (quadHalfRight_isDegLe_two r)
    have huv : IsDegLe 3 (fun z => u z * v z) :=
      isDegLe_comp_linear eK.toLinearMap (f := fun x : K => deg4WallFn r (x.1 + s)) hdeg3
    obtain ⟨ρ, hρ, Φ, α, c₁, huΦ⟩ := symplectic_linear_basis d u hu
    let ψ : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin (4 * r) → ZMod 2) :=
      K.subtype.comp (eK.toLinearMap.comp Φ.toLinearMap)
    have hψ_inj : Function.Injective ψ :=
      Subtype.val_injective.comp (eK.injective.comp Φ.injective)
    have hψ_range : LinearMap.range ψ = K := by
      ext x
      simp only [LinearMap.mem_range, ψ, LinearMap.comp_apply, Submodule.subtype_apply]
      constructor
      · rintro ⟨y, rfl⟩; exact (eK (Φ y)).2
      · intro hx; exact ⟨Φ.symm (eK.symm ⟨x, hx⟩), by simp⟩
    let v' : (Fin d → ZMod 2) → ZMod 2 := fun y => v (Φ y)
    have hv' : IsDegLe 2 v' := isDegLe_comp_linear Φ.toLinearMap hv
    obtain ⟨β, c₂, hv'poly⟩ := isDegLe_two_eq_quad_add_affine hv'
    let b : Fin d → Fin d → ZMod 2 := polarMatrix v'
    let A : (Fin d → ZMod 2) → ZMod 2 := sympQuad d ρ hρ
    let B : (Fin d → ZMod 2) → ZMod 2 := fun y =>
      ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d => i < j), b i j * y i * y j
    -- Relate polarForm (quadHalfLeft r) (ψ y₁) (ψ y₂) = polarForm A y₁ y₂
    -- and polarForm (quadHalfRight r) (ψ y₁) (ψ y₂) = polarForm v' y₁ y₂!
    have hpfA_ψ : ∀ y₁ y₂ : Fin d → ZMod 2,
        polarForm (quadHalfLeft r) (ψ y₁) (ψ y₂) = polarForm A y₁ y₂ := by
      intro y₁ y₂
      have h1 := polarForm_comp_affine ψ s (quadHalfLeft_isDegLe_two r) y₁ y₂
      have hfn : (fun z => quadHalfLeft r (ψ z + s)) = (A + fun z => α z) + fun _ => c₁ := funext huΦ
      rw [← h1, hfn, polarForm_add_fn, polarForm_add_fn, polarForm_linear, polarForm_const,
          add_zero, add_zero]
    have hpfB_ψ : ∀ y₁ y₂ : Fin d → ZMod 2,
        polarForm (quadHalfRight r) (ψ y₁) (ψ y₂) = polarForm v' y₁ y₂ := by
      intro y₁ y₂
      exact (polarForm_comp_affine ψ s (quadHalfRight_isDegLe_two r) y₁ y₂).symm
    -- Extract IsDegLe 3 (A * B) just as in Step A
    have hA_deg : IsDegLe 2 A := sympQuad_isDegLe_two hρ
    have hB_deg : IsDegLe 2 B := by
      refine isDegLe_sum Finset.univ _ fun i _ => isDegLe_sum _ _ fun j _ => ?_
      have h : (fun y : Fin d → ZMod 2 => b i j * y i * y j) =
          fun y => b i j * (coordLin i y * coordLin j y) := by funext y; simp [coordLin, mul_assoc]
      rw [h]
      exact isDegLe_smul _ (isDegLe_mul (isDegLe_linear 1 le_rfl _) (isDegLe_linear 1 le_rfl _))
    have hAB_deg3 : IsDegLe 3 (fun y => A y * B y) := by
      have huv' : IsDegLe 3 (fun y => u (Φ y) * v' y) :=
        isDegLe_comp_linear Φ.toLinearMap (f := fun z => u z * v z) huv
      have hrest : IsDegLe 3 (fun y =>
          A y * β y + c₂ * A y + α y * B y + α y * β y + c₂ * α y +
          c₁ * B y + c₁ * β y + c₁ * c₂) :=
        isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_add (isDegLe_add
          (isDegLe_mul hA_deg (isDegLe_linear 1 le_rfl β))
          (isDegLe_mono (by omega) (isDegLe_smul c₂ hA_deg)))
          (isDegLe_mul (isDegLe_linear 1 le_rfl α) hB_deg))
          (isDegLe_mono (by omega) (isDegLe_mul (isDegLe_linear 1 le_rfl α) (isDegLe_linear 1 le_rfl β))))
          (isDegLe_smul c₂ (isDegLe_linear 3 (by omega) α)))
          (isDegLe_mono (by omega) (isDegLe_smul c₁ hB_deg)))
          (isDegLe_smul c₁ (isDegLe_linear 3 (by omega) β)))
          (isDegLe_const 3 _)
      have hAB_eq : (fun y => A y * B y) =
          (fun y => u (Φ y) * v' y) +
          (fun y => A y * β y + c₂ * A y + α y * B y + α y * β y + c₂ * α y +
            c₁ * B y + c₁ * β y + c₁ * c₂) := by
        funext y
        simp only [Pi.add_apply, huΦ y, hv'poly y]
        change A y * B y = (A y + α y + c₁) * (B y + β y + c₂) + _
        set R := A y * β y + c₂ * A y + α y * B y + α y * β y + c₂ * α y +
          c₁ * B y + c₁ * β y + c₁ * c₂
        have hexp : (A y + α y + c₁) * (B y + β y + c₂) = A y * B y + R := by dsimp only [R]; ring
        rw [hexp, add_assoc, zmod2_add_self, add_zero]
      rw [hAB_eq]; exact isDegLe_add huv' hrest
    have ⟨hnonpair, hpair⟩ := sympQuad_wedge_zero_extract hρ b hAB_deg3
    -- Case split on symplectic half-rank ρ = 0, 1, 2, ≥ 3!
    rcases ρ with _ | _ | _ | ρ'
    · -- Case ρ = 0: K is totally isotropic for A_r → dim K ≤ 3r, contradiction!
      have hK_iso : ∀ x ∈ K, ∀ y ∈ K, polarForm (quadHalfLeft r) x y = 0 := by
        intro x hx y hy
        rw [← hψ_range] at hx hy
        rcases hx with ⟨y₁, rfl⟩; rcases hy with ⟨y₂, rfl⟩
        rw [hpfA_ψ y₁ y₂, polarForm_sympQuad]; simp
      have := hiso_A K hK_iso
      omega
    · -- Case ρ = 1 (rank 2): Z = ψ({y | y 0 = 0 ∧ y 1 = 0}) has dim d - 2 and is isotropic for BOTH A_r and B_r!
      let Z0 : Submodule (ZMod 2) (Fin d → ZMod 2) :=
        LinearMap.ker (coordLin ⟨0, by omega⟩) ⊓ LinearMap.ker (coordLin ⟨1, by omega⟩)
      let Z := Z0.map ψ
      have hZ_dim : d - 2 ≤ Module.finrank (ZMod 2) Z := by
        have hinj : Module.finrank (ZMod 2) Z = Module.finrank (ZMod 2) Z0 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker (ψ.domRestrict Z0)
          have hrg : LinearMap.range (ψ.domRestrict Z0) = Z := by ext y; simp [Z, Submodule.mem_map]
          have hker0 : LinearMap.ker (ψ.domRestrict Z0) = ⊥ := by
            rw [Submodule.eq_bot_iff]; intro x hx; exact Subtype.ext (hψ_inj (by simpa using hx))
          rw [hrg, hker0, finrank_bot, add_zero] at hrn; exact hrn
        let π₂ : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
          { toFun := fun y i => if i = 0 then y ⟨0, by omega⟩ else y ⟨1, by omega⟩
            map_add' := fun _ _ => by funext i; simp only [Pi.add_apply]; split_ifs <;> rfl
            map_smul' := fun _ _ => by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl }
        have hker : LinearMap.ker π₂ = Z0 := by
          ext y; simp only [LinearMap.mem_ker, Z0, Submodule.mem_inf, coordLin, LinearMap.coe_mk, AddHom.coe_mk]
          constructor
          · intro hy; exact ⟨by simpa [π₂] using congrFun hy 0, by simpa [π₂] using congrFun hy 1⟩
          · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [π₂, h0, h1]
        have hrn := LinearMap.finrank_range_add_finrank_ker π₂
        have hrg : Module.finrank (ZMod 2) (LinearMap.range π₂) ≤ 2 := by
          have := Submodule.finrank_le (LinearMap.range π₂); simpa [Module.finrank_fin_fun] using this
        rw [hker, Module.finrank_fin_fun] at hrn; omega
      have hZ_isoA : ∀ x ∈ Z, ∀ y ∈ Z, polarForm (quadHalfLeft r) x y = 0 := by
        rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
        rw [hpfA_ψ y₁ y₂, polarForm_sympQuad]
        have h10 : y₁ ⟨0, by omega⟩ = 0 := hy₁.1
        have h11 : y₁ ⟨1, by omega⟩ = 0 := hy₁.2
        simp [h10, h11]
      have hZ_isoB : ∀ x ∈ Z, ∀ y ∈ Z, polarForm (quadHalfRight r) x y = 0 := by
        rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
        rw [hpfB_ψ y₁ y₂, polarForm_eq_sum_polarMatrix hv']
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases hi : i.1 < 2
        · have : y₁ i = 0 := by
            have : i.1 = 0 ∨ i.1 = 1 := by omega
            rcases this with h0 | h1
            · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]; exact hy₁.1
            · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]; exact hy₁.2
          simp [this]
        · by_cases hj : j.1 < 2
          · have : y₂ j = 0 := by
              have : j.1 = 0 ∨ j.1 = 1 := by omega
              rcases this with h0 | h1
              · rw [show j = ⟨0, by omega⟩ from Fin.ext h0]; exact hy₂.1
              · rw [show j = ⟨1, by omega⟩ from Fin.ext h1]; exact hy₂.2
            simp [this]
          · -- Both i ≥ 2 and j ≥ 2: polarMatrix v' i j = 0 by hnonpair!
            have hbij : polarMatrix v' i j = 0 := by
              rcases lt_trichotomy i j with hij | rfl | hji
              · exact hnonpair ⟨0, by omega⟩ i j hij (by simp; omega) (by simp; omega)
                  (by simp; omega) (by simp; omega) (fun q ⟨hq, _⟩ => by omega)
              · exact polarForm_self v' _
              · rw [show polarMatrix v' i j = polarMatrix v' j i from polarForm_symm v' _ _]
                exact hnonpair ⟨0, by omega⟩ j i hji (by simp; omega) (by simp; omega)
                  (by simp; omega) (by simp; omega) (fun q ⟨hq, _⟩ => by omega)
            rw [hbij, mul_zero]
      have hle := hiso_both Z hZ_isoA hZ_isoB
      omega
    · -- Case ρ = 2 (rank 4): Z = ψ({y | y 0..3 = 0}) has dim d - 4 and is orthogonal under A_r + B_r to ALL of K!
      let Z0 : Submodule (ZMod 2) (Fin d → ZMod 2) :=
        { carrier := { y | ∀ i : Fin 4, y ⟨i.1, by omega⟩ = 0 }
          zero_mem' := fun _ => rfl
          add_mem' := fun h1 h2 i => by simp [h1 i, h2 i]
          smul_mem' := fun c _ h i => by simp [h i] }
      let Z := Z0.map ψ
      have hZ_dim : d - 4 ≤ Module.finrank (ZMod 2) Z := by
        have hinj : Module.finrank (ZMod 2) Z = Module.finrank (ZMod 2) Z0 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker (ψ.domRestrict Z0)
          have hrg : LinearMap.range (ψ.domRestrict Z0) = Z := by ext y; simp [Z, Submodule.mem_map]
          have hker0 : LinearMap.ker (ψ.domRestrict Z0) = ⊥ := by
            rw [Submodule.eq_bot_iff]; intro x hx; exact Subtype.ext (hψ_inj (by simpa using hx))
          rw [hrg, hker0, finrank_bot, add_zero] at hrn; exact hrn
        rw [hinj]
        let π₄ : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
          { toFun := fun y i => y ⟨i.1, by omega⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hker : LinearMap.ker π₄ = Z0 := by
          ext y; simp only [LinearMap.mem_ker, Z0, Submodule.mem_mk, AddSubmonoid.mem_mk,
            AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
          exact ⟨fun h i => congrFun h i, fun h => funext h⟩
        have hrn := LinearMap.finrank_range_add_finrank_ker π₄
        have hrg : Module.finrank (ZMod 2) (LinearMap.range π₄) ≤ 4 := by
          have := Submodule.finrank_le (LinearMap.range π₄); simpa [Module.finrank_fin_fun] using this
        rw [hker, Module.finrank_fin_fun] at hrn; omega
      -- Every z ∈ Z satisfies polarForm (A_r + B_r) z w = 0 for ALL w ∈ K!
      have hZ_perp_K : ∀ z ∈ Z, ∀ w ∈ K, polarForm (quadHalfLeft r + quadHalfRight r) z w = 0 := by
        rintro _ ⟨y₁, hy₁, rfl⟩ w hw
        rw [← hψ_range] at hw
        rcases hw with ⟨y₂, rfl⟩
        rw [polarForm_add_fn, hpfA_ψ y₁ y₂, hpfB_ψ y₁ y₂]
        have hA0 : polarForm A y₁ y₂ = 0 := by
          rw [polarForm_sympQuad, Fin.sum_univ_two]
          have h0 : y₁ ⟨0, by omega⟩ = 0 := hy₁ 0
          have h1 : y₁ ⟨1, by omega⟩ = 0 := hy₁ 1
          have h2 : y₁ ⟨2, by omega⟩ = 0 := hy₁ 2
          have h3 : y₁ ⟨3, by omega⟩ = 0 := hy₁ 3
          simp [h0, h1, h2, h3]
        have hB0 : polarForm v' y₁ y₂ = 0 := by
          rw [polarForm_eq_sum_polarMatrix hv']
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          by_cases hi : i.1 < 4
          · have : y₁ i = 0 := by
              have hi_eq : i = ⟨(⟨i.1, hi⟩ : Fin 4).1, by omega⟩ := Fin.ext rfl
              rw [hi_eq]; exact hy₁ ⟨i.1, hi⟩
            simp [this]
          · -- i ≥ 4: polarMatrix v' i j = 0 for ALL j (by Step A's rank-4 outside-support vanishing!)
            have hbij : polarMatrix v' i j = 0 := by
              have hout : ∀ s' t' : Fin d, s' < t' → 4 ≤ t'.1 → b s' t' = 0 := by
                intro s' t' hst ht4
                have hnp : ∀ q : Fin 2, ¬ (s'.1 = 2 * q.1 ∧ t'.1 = 2 * q.1 + 1) := by
                  intro q ⟨_, hq⟩; omega
                by_cases hs01 : s'.1 = 0 ∨ s'.1 = 1
                · exact hnonpair ⟨1, by omega⟩ s' t' hst (by simp; omega) (by simp; omega)
                    (by simp; omega) (by simp; omega) hnp
                · exact hnonpair ⟨0, by omega⟩ s' t' hst (by simp; omega) (by simp; omega)
                    (by simp; omega) (by simp; omega) hnp
              rcases lt_trichotomy i j with hij | rfl | hji
              · exact hout i j hij (by have : i.1 < j.1 := hij; omega)
              · exact polarForm_self v' _
              · rw [show polarMatrix v' i j = polarMatrix v' j i from polarForm_symm v' _ _]
                exact hout j i hji (by omega)
            rw [hbij, mul_zero]
        rw [hA0, hB0, add_zero]
      -- Since A_r + B_r is nondegenerate on 𝔽₂^{4r}, finrank Z ≤ 4r - finrank K!
      have h22 : 2 * (2 * r) = 4 * r := by ring
      let eCast : (Fin (4 * r) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * (2 * r)) → ZMod 2) :=
        LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr h22)
      have hZ_le_perp : (Z.map eCast.toLinearMap).map (sympFlip (2 * r)).toLinearMap ≤
          vecPerp (K.map eCast.toLinearMap) := by
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ _ ⟨w, hw, rfl⟩
        change dotProduct (eCast w) (sympFlip (2 * r) (eCast z)) = 0
        rw [dotProduct_comm, ← polarForm_sympQuad_eq_dotProduct_sympFlip]
        have hfn : quadHalfLeft r + quadHalfRight r = sympQuad (4 * r) (2 * r) (by omega) := funext hAB_sum
        have heq : polarForm (sympQuad (2 * (2 * r)) (2 * r) le_rfl) (eCast z) (eCast w) =
            polarForm (quadHalfLeft r + quadHalfRight r) z w := by
          rw [hfn, polarForm_sympQuad, polarForm_sympQuad]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [eCast, finCongr]
        rw [heq]; exact hZ_perp_K z hz w hw
      have hZ_le_codim : Module.finrank (ZMod 2) Z ≤ 4 * r - d := by
        have h1 : Module.finrank (ZMod 2) Z =
            Module.finrank (ZMod 2) ((Z.map eCast.toLinearMap).map (sympFlip (2 * r)).toLinearMap) := by
          rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]
        have h2 : Module.finrank (ZMod 2) (vecPerp (K.map eCast.toLinearMap)) +
            Module.finrank (ZMod 2) (K.map eCast.toLinearMap) = 2 * (2 * r) :=
          finrank_vecPerp_add _
        rw [LinearEquiv.finrank_map_eq] at h2
        have h3 := Submodule.finrank_mono hZ_le_perp
        omega
      omega
    · -- Case ρ = ρ' + 3 ≥ 3: polarMatrix v' = c0 • polarMatrix A (c0 = 0 or 1)!
      have hall_nonpair : ∀ s' t' : Fin d, s' < t' →
          (∀ q : Fin (ρ' + 3), ¬ (s'.1 = 2 * q.1 ∧ t'.1 = 2 * q.1 + 1)) → b s' t' = 0 := by
        intro s' t' hst hnp
        have hp_ex : ∃ p : Fin (ρ' + 3),
            s'.1 ≠ 2 * p.1 ∧ s'.1 ≠ 2 * p.1 + 1 ∧ t'.1 ≠ 2 * p.1 ∧ t'.1 ≠ 2 * p.1 + 1 := by
          by_cases h0 : s'.1 ≠ 0 ∧ s'.1 ≠ 1 ∧ t'.1 ≠ 0 ∧ t'.1 ≠ 1
          · exact ⟨⟨0, by omega⟩, by simpa using h0⟩
          · by_cases h1 : s'.1 ≠ 2 ∧ s'.1 ≠ 3 ∧ t'.1 ≠ 2 ∧ t'.1 ≠ 3
            · exact ⟨⟨1, by omega⟩, by simpa using h1⟩
            · exact ⟨⟨2, by omega⟩, by simp; omega⟩
        rcases hp_ex with ⟨p, h1, h2, h3, h4⟩
        exact hnonpair p s' t' hst h1 h2 h3 h4 hnp
      let c0 : ZMod 2 := b ⟨0, by omega⟩ ⟨1, by omega⟩
      have hall_pair : ∀ q : Fin (ρ' + 3),
          b ⟨2 * q.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩ = c0 := by
        intro q
        by_cases hq0 : q.1 = 0
        · have h1 : (⟨2 * q.1, by omega⟩ : Fin d) = ⟨0, by omega⟩ := Fin.ext (by simp [hq0])
          have h2 : (⟨2 * q.1 + 1, by omega⟩ : Fin d) = ⟨1, by omega⟩ := Fin.ext (by simp [hq0])
          rw [h1, h2]
        · exact (hpair ⟨0, by omega⟩ q (by change 0 < q.1; omega)).symm
      -- Show polarMatrix v' i j = c0 * polarMatrix A i j for ALL i, j!
      have hmat_eq : ∀ i j : Fin d, polarMatrix v' i j = c0 * polarMatrix A i j := by
        -- Compute polarMatrix A i j directly
        have hpmA : ∀ i j : Fin d, i < j →
            polarMatrix A i j = if (∃ q : Fin (ρ' + 3), i.1 = 2 * q.1 ∧ j.1 = 2 * q.1 + 1) then 1 else 0 := by
          intro i j hij
          unfold polarMatrix A
          rw [polarForm_sympQuad]
          by_cases hex : ∃ q : Fin (ρ' + 3), i.1 = 2 * q.1 ∧ j.1 = 2 * q.1 + 1
          · simp only [hex, ↓reduceIte]
            rcases hex with ⟨q, hi, hj⟩
            rw [Finset.sum_eq_single q]
            · have hi' : (⟨2 * q.1, by omega⟩ : Fin d) = i := Fin.ext hi.symm
              have hj' : (⟨2 * q.1 + 1, by omega⟩ : Fin d) = j := Fin.ext hj.symm
              rw [hi', hj']; simp [ne_of_lt hij]
            · intro q' _ hq'q
              have hne : q'.1 ≠ q.1 := fun h => hq'q (Fin.ext h)
              have h1 : (⟨2 * q'.1, by omega⟩ : Fin d) ≠ i := fun h => by have := congrArg Fin.val h; simp at this; omega
              have h2 : (⟨2 * q'.1 + 1, by omega⟩ : Fin d) ≠ i := fun h => by have := congrArg Fin.val h; simp at this; omega
              simp [Pi.single_apply, h1, h2]
            · intro h; exact absurd (Finset.mem_univ q) h
          · simp only [hex, ↓reduceIte]
            refine Finset.sum_eq_zero fun q _ => ?_
            by_cases h1 : (⟨2 * q.1, by omega⟩ : Fin d) = i
            · have h2 : (⟨2 * q.1 + 1, by omega⟩ : Fin d) ≠ j := fun h =>
                hex ⟨q, (congrArg Fin.val h1).symm, (congrArg Fin.val h).symm⟩
              have h3 : (⟨2 * q.1 + 1, by omega⟩ : Fin d) ≠ i := fun h => by
                have := congrArg Fin.val (h1.trans h.symm); simp at this
              simp [Pi.single_apply, h2, h3]
            · by_cases h3 : (⟨2 * q.1 + 1, by omega⟩ : Fin d) = i
              · have h4 : (⟨2 * q.1, by omega⟩ : Fin d) ≠ j := fun h => by
                  have hlt : i.1 < j.1 := hij
                  have := congrArg Fin.val h3; have := congrArg Fin.val h; simp at *; omega
                simp [Pi.single_apply, h1, h4]
              · simp [Pi.single_apply, h1, h3]
        have hlt_eq : ∀ i j : Fin d, i < j → polarMatrix v' i j = c0 * polarMatrix A i j := by
          intro i j hij
          rw [hpmA i j hij]
          by_cases hex : ∃ q : Fin (ρ' + 3), i.1 = 2 * q.1 ∧ j.1 = 2 * q.1 + 1
          · simp only [hex, ↓reduceIte, mul_one]
            rcases hex with ⟨q, hi, hj⟩
            have hi' : i = ⟨2 * q.1, by omega⟩ := Fin.ext hi
            have hj' : j = ⟨2 * q.1 + 1, by omega⟩ := Fin.ext hj
            calc polarMatrix v' i j
                = b ⟨2 * q.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩ := by
                    change b i j = b ⟨2 * q.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩
                    congr 1
              _ = c0 := hall_pair q
          · simp only [hex, ↓reduceIte, mul_zero]
            exact hall_nonpair i j hij (fun q hq => hex ⟨q, hq⟩)
        intro i j
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact hlt_eq i j hij
        · simp [polarMatrix, polarForm_self]
        · rw [show polarMatrix v' i j = polarMatrix v' j i from polarForm_symm v' _ _,
              show polarMatrix A i j = polarMatrix A j i from polarForm_symm A _ _]
          exact hlt_eq j i hji
      have hpf_vA : ∀ y₁ y₂ : Fin d → ZMod 2, polarForm v' y₁ y₂ = c0 * polarForm A y₁ y₂ := by
        intro y₁ y₂
        rw [polarForm_eq_sum_polarMatrix hv', polarForm_eq_sum_polarMatrix hA_deg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hmat_eq i j]; ring
      rcases zmod2_eq_zero_or_one c0 with hc0 | hc0
      · -- c0 = 0: K is totally isotropic for B_r → dim K ≤ 3r, contradiction!
        have hK_isoB : ∀ x ∈ K, ∀ y ∈ K, polarForm (quadHalfRight r) x y = 0 := by
          intro x hx y hy
          rw [← hψ_range] at hx hy
          rcases hx with ⟨y₁, rfl⟩; rcases hy with ⟨y₂, rfl⟩
          rw [hpfB_ψ y₁ y₂, hpf_vA y₁ y₂, hc0, zero_mul]
        have := hiso_B K hK_isoB
        omega
      · -- c0 = 1: K is totally isotropic for A_r + B_r → dim K ≤ 2r ≤ 3r, contradiction!
        have hK_isoAB : ∀ x ∈ K, ∀ y ∈ K, polarForm (quadHalfLeft r + quadHalfRight r) x y = 0 := by
          intro x hx y hy
          rw [← hψ_range] at hx hy
          rcases hx with ⟨y₁, rfl⟩; rcases hy with ⟨y₂, rfl⟩
          rw [polarForm_add_fn, hpfA_ψ y₁ y₂, hpfB_ψ y₁ y₂, hpf_vA y₁ y₂, hc0, one_mul, zmod2_add_self]
        have := hiso_AB K hK_isoAB
        omega

/-- **[SHARP DEGREE-4 GUITAR-HARMONIC WALL — Matching Upper Bound]:**
For EVERY `r ≥ 1`, there EXISTS a linear subspace `K ≤ 𝔽₂^{4r}` of exact codimension `r`
(setting `z_{2i} = 0` for `i < r`) on which `deg4WallFn r` vanishes identically! -/
theorem deg4_wall_killed_by_r_cuts (r : ℕ) :
    ∃ K : Submodule (ZMod 2) (Fin (4 * r) → ZMod 2),
      4 * r - Module.finrank (ZMod 2) K = r ∧
      ∀ x : K, deg4WallFn r x.1 = 0 := by
  let π : (Fin (4 * r) → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun z i => z ⟨2 * i.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective π := by
    intro v
    refine ⟨fun j => if h : j.1 < 2 * r ∧ j.1 % 2 = 0 then v ⟨j.1 / 2, by omega⟩ else 0, ?_⟩
    funext i
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk]
    have hcond : 2 * i.1 < 2 * r ∧ (2 * i.1) % 2 = 0 := ⟨by omega, by omega⟩
    simp only [hcond]
    exact congrArg v (Fin.ext (by dsimp only; omega))
  refine ⟨LinearMap.ker π, ?_, ?_⟩
  · have hrn := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    omega
  · intro x
    unfold deg4WallFn quadHalfLeft
    have h0 : ∑ i : Fin r, x.1 ⟨2 * i.1, by omega⟩ * x.1 ⟨2 * i.1 + 1, by omega⟩ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : x.1 ⟨2 * i.1, by omega⟩ = 0 := congrFun (LinearMap.mem_ker.mp x.2) i
      rw [hi, zero_mul]
    rw [h0, zero_mul]

/-- **[THREE-WAY OPERAND REALIZABILITY OF THE DEGREE-4 WALL]:**
ALL THREE nonlinear degree-4 AND-gate operand types — exact `(deg 2, deg 2)`,
exact `(deg 3, deg 2)`, and exact `(deg 3, deg 3)` — are realized on the SAME `4r`
variables with identical product `u * v = A_r * B_r = deg4WallFn r` (and explicit
exact-degree lower bounds `¬ IsDegLe 1` / `¬ IsDegLe 2`), resisting EVERY affine
subspace of codimension `< r`! -/
theorem deg4_wall_three_operand_types {r : ℕ} (hr1 : 1 ≤ r) :
    -- (1) Case (exact deg 2, exact deg 2) on 4r variables:
    (∃ u v : (Fin (4 * r) → ZMod 2) → ZMod 2,
      IsDegLe 2 u ∧ ¬ IsDegLe 1 u ∧
      IsDegLe 2 v ∧ ¬ IsDegLe 1 v ∧
      (∀ z, u z * v z = deg4WallFn r z) ∧
      IsDegLe 4 (fun z => u z * v z) ∧
      ∀ (K : Submodule (ZMod 2) (Fin (4 * r) → ZMod 2)) (s : Fin (4 * r) → ZMod 2),
        4 * r - Module.finrank (ZMod 2) K < r →
        ¬ IsDegLe 3 (fun x : K => u (x.1 + s) * v (x.1 + s))) ∧
    -- (2) Case (exact deg 3, exact deg 2) on 4r variables:
    (∃ u v : (Fin (4 * r) → ZMod 2) → ZMod 2,
      IsDegLe 3 u ∧ ¬ IsDegLe 2 u ∧
      IsDegLe 2 v ∧ ¬ IsDegLe 1 v ∧
      (∀ z, u z * v z = deg4WallFn r z) ∧
      IsDegLe 4 (fun z => u z * v z) ∧
      ∀ (K : Submodule (ZMod 2) (Fin (4 * r) → ZMod 2)) (s : Fin (4 * r) → ZMod 2),
        4 * r - Module.finrank (ZMod 2) K < r →
        ¬ IsDegLe 3 (fun x : K => u (x.1 + s) * v (x.1 + s))) ∧
    -- (3) Case (exact deg 3, exact deg 3) on 4r variables:
    (∃ u v : (Fin (4 * r) → ZMod 2) → ZMod 2,
      IsDegLe 3 u ∧ ¬ IsDegLe 2 u ∧
      IsDegLe 3 v ∧ ¬ IsDegLe 2 v ∧
      (∀ z, u z * v z = deg4WallFn r z) ∧
      IsDegLe 4 (fun z => u z * v z) ∧
      ∀ (K : Submodule (ZMod 2) (Fin (4 * r) → ZMod 2)) (s : Fin (4 * r) → ZMod 2),
        4 * r - Module.finrank (ZMod 2) K < r →
        ¬ IsDegLe 3 (fun x : K => u (x.1 + s) * v (x.1 + s))) := by
  let A := quadHalfLeft r
  let B := quadHalfRight r
  let x0 : (Fin (4 * r) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := coordLin ⟨0, by omega⟩
  have hA2 : IsDegLe 2 A := quadHalfLeft_isDegLe_two r
  have hB2 : IsDegLe 2 B := quadHalfRight_isDegLe_two r
  have hw4 : IsDegLe 4 (deg4WallFn r) := isDegLe_mul hA2 hB2
  -- Basis vectors e0, e1, e2r, e2r1 in Fin (4 * r) → ZMod 2
  let idx0 : Fin (4 * r) := ⟨0, by omega⟩
  let idx1 : Fin (4 * r) := ⟨1, by omega⟩
  let idx2r : Fin (4 * r) := ⟨2 * r, by omega⟩
  let idx2r1 : Fin (4 * r) := ⟨2 * r + 1, by omega⟩
  let e0 : Fin (4 * r) → ZMod 2 := Pi.single idx0 1
  let e1 : Fin (4 * r) → ZMod 2 := Pi.single idx1 1
  let e2r : Fin (4 * r) → ZMod 2 := Pi.single idx2r 1
  let e2r1 : Fin (4 * r) → ZMod 2 := Pi.single idx2r1 1
  -- Exact degree-2 lower bounds: ¬ IsDegLe 1 A and ¬ IsDegLe 1 B
  have hA_not1 : ¬ IsDegLe 1 A := by
    intro h1
    have h0 := congrFun (h1 ![e0, e1]) 0
    change f2Deriv e0 (f2Deriv e1 A) 0 = 0 at h0
    rw [f2Deriv_two_eq, zero_add, zero_add] at h0
    have hA_0 : A 0 = 0 := by
      unfold A quadHalfLeft; exact Finset.sum_eq_zero fun _ _ => by simp
    have hA_e0 : A e0 = 0 := by
      unfold A quadHalfLeft
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : (⟨2 * i.1 + 1, by omega⟩ : Fin (4 * r)) ≠ idx0 := fun h => by
        have := congrArg Fin.val h; dsimp only [idx0] at this; omega
      simp [e0, hne]
    have hA_e1 : A e1 = 0 := by
      unfold A quadHalfLeft
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : (⟨2 * i.1, by omega⟩ : Fin (4 * r)) ≠ idx1 := fun h => by
        have := congrArg Fin.val h; dsimp only [idx1] at this; omega
      simp [e1, hne]
    have hA_e01 : A (e0 + e1) = 1 := by
      unfold A quadHalfLeft
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin r)]
      · have h01 : idx0 ≠ idx1 := fun h => by
          have := congrArg Fin.val h; dsimp only [idx0, idx1] at this; omega
        change (e0 + e1) idx0 * (e0 + e1) idx1 = 1
        simp [e0, e1, h01, h01.symm]
      · intro i _ hi
        have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        have hne0 : (⟨2 * i.1, by omega⟩ : Fin (4 * r)) ≠ idx0 := fun h => by
          have := congrArg Fin.val h; dsimp only [idx0] at this; omega
        have hne1 : (⟨2 * i.1, by omega⟩ : Fin (4 * r)) ≠ idx1 := fun h => by
          have := congrArg Fin.val h; dsimp only [idx1] at this; omega
        simp [e0, e1, hne0, hne1]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hA_e01, hA_e0, hA_e1, hA_0] at h0
    exact absurd h0 (by decide)
  have hB_not1 : ¬ IsDegLe 1 B := by
    intro h1
    have h0 := congrFun (h1 ![e2r, e2r1]) 0
    change f2Deriv e2r (f2Deriv e2r1 B) 0 = 0 at h0
    rw [f2Deriv_two_eq, zero_add, zero_add] at h0
    have hB_0 : B 0 = 0 := by
      unfold B quadHalfRight; exact Finset.sum_eq_zero fun _ _ => by simp
    have hB_e2r : B e2r = 0 := by
      unfold B quadHalfRight
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : (⟨2 * r + 2 * i.1 + 1, by omega⟩ : Fin (4 * r)) ≠ idx2r := fun h => by
        have := congrArg Fin.val h; dsimp only [idx2r] at this; omega
      simp [e2r, hne]
    have hB_e2r1 : B e2r1 = 0 := by
      unfold B quadHalfRight
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : (⟨2 * r + 2 * i.1, by omega⟩ : Fin (4 * r)) ≠ idx2r1 := fun h => by
        have := congrArg Fin.val h; dsimp only [idx2r1] at this; omega
      simp [e2r1, hne]
    have hB_both : B (e2r + e2r1) = 1 := by
      unfold B quadHalfRight
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin r)]
      · have hne : idx2r ≠ idx2r1 := fun h => by
          have := congrArg Fin.val h; dsimp only [idx2r, idx2r1] at this; omega
        change (e2r + e2r1) idx2r * (e2r + e2r1) idx2r1 = 1
        simp [e2r, e2r1, hne, hne.symm]
      · intro i _ hi
        have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        have hne0 : (⟨2 * r + 2 * i.1, by omega⟩ : Fin (4 * r)) ≠ idx2r := fun h => by
          have := congrArg Fin.val h; dsimp only [idx2r] at this; omega
        have hne1 : (⟨2 * r + 2 * i.1, by omega⟩ : Fin (4 * r)) ≠ idx2r1 := fun h => by
          have := congrArg Fin.val h; dsimp only [idx2r1] at this; omega
        simp [e2r, e2r1, hne0, hne1]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hB_both, hB_e2r, hB_e2r1, hB_0] at h0
    exact absurd h0 (by decide)
  -- Helper: 3rd derivative of x0 * B along (e0, e2r, e2r1) at 0 is 1!
  have hxB_deriv3 : f2Deriv e0 (f2Deriv e2r (f2Deriv e2r1 (fun z => x0 z * B z))) 0 = 1 := by
    rw [f2Deriv_three_eq]
    have hx0_at : ∀ z : Fin (4 * r) → ZMod 2, x0 z = z idx0 := fun _ => rfl
    have h0_ne_2r : idx0 ≠ idx2r := fun h => by
      have := congrArg Fin.val h; dsimp only [idx0, idx2r] at this; omega
    have h0_ne_2r1 : idx0 ≠ idx2r1 := fun h => by
      have := congrArg Fin.val h; dsimp only [idx0, idx2r1] at this; omega
    have h2r_ne_2r1 : idx2r ≠ idx2r1 := fun h => by
      have := congrArg Fin.val h; dsimp only [idx2r, idx2r1] at this; omega
    have hx_0 : x0 0 = 0 := rfl
    have hx_e2r : x0 e2r = 0 := by simp [hx0_at, e2r, h0_ne_2r]
    have hx_e2r1 : x0 e2r1 = 0 := by simp [hx0_at, e2r1, h0_ne_2r1]
    have hx_e2r_2r1 : x0 (e2r + e2r1) = 0 := by
      simp [hx0_at, e2r, e2r1, h0_ne_2r, h0_ne_2r1]
    have hx_e0_all : x0 (e0 + e2r + e2r1) = 1 := by
      simp [hx0_at, e0, e2r, e2r1, h0_ne_2r, h0_ne_2r1]
    have hB_e0 : B e0 = 0 := by
      unfold B quadHalfRight
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : (⟨2 * r + 2 * i.1, by omega⟩ : Fin (4 * r)) ≠ idx0 := fun h => by
        have := congrArg Fin.val h; dsimp only [idx0] at this; omega
      simp [e0, hne]
    have hB_e0_2r : B (e0 + e2r) = 0 := by
      unfold B quadHalfRight
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne0 : (⟨2 * r + 2 * i.1 + 1, by omega⟩ : Fin (4 * r)) ≠ idx0 := fun h => by
        have := congrArg Fin.val h; dsimp only [idx0] at this; omega
      have hne2r : (⟨2 * r + 2 * i.1 + 1, by omega⟩ : Fin (4 * r)) ≠ idx2r := fun h => by
        have := congrArg Fin.val h; dsimp only [idx2r] at this; omega
      simp [e0, e2r, hne0, hne2r]
    have hB_e0_2r1 : B (e0 + e2r1) = 0 := by
      unfold B quadHalfRight
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne0 : (⟨2 * r + 2 * i.1, by omega⟩ : Fin (4 * r)) ≠ idx0 := fun h => by
        have := congrArg Fin.val h; dsimp only [idx0] at this; omega
      have hne2r1 : (⟨2 * r + 2 * i.1, by omega⟩ : Fin (4 * r)) ≠ idx2r1 := fun h => by
        have := congrArg Fin.val h; dsimp only [idx2r1] at this; omega
      simp [e0, e2r1, hne0, hne2r1]
    have hB_all : B (e0 + e2r + e2r1) = 1 := by
      unfold B quadHalfRight
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin r)]
      · change (e0 + e2r + e2r1) idx2r * (e0 + e2r + e2r1) idx2r1 = 1
        simp [e0, e2r, e2r1, h0_ne_2r.symm, h0_ne_2r1.symm, h2r_ne_2r1, h2r_ne_2r1.symm]
      · intro i _ hi
        have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        have hne0 : (⟨2 * r + 2 * i.1, by omega⟩ : Fin (4 * r)) ≠ idx0 := fun h => by
          have := congrArg Fin.val h; dsimp only [idx0] at this; omega
        have hne2r : (⟨2 * r + 2 * i.1, by omega⟩ : Fin (4 * r)) ≠ idx2r := fun h => by
          have := congrArg Fin.val h; dsimp only [idx2r] at this; omega
        have hne2r1 : (⟨2 * r + 2 * i.1, by omega⟩ : Fin (4 * r)) ≠ idx2r1 := fun h => by
          have := congrArg Fin.val h; dsimp only [idx2r1] at this; omega
        simp [e0, e2r, e2r1, hne0, hne2r, hne2r1]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [zero_add]
    rw [hx_e0_all, hB_all, hB_e0_2r1, hB_e0_2r, hB_e0,
      hx_e2r_2r1, hx_e2r1, hx_e2r, hx_0]
    norm_num
  -- Helper: x0 * A does not depend on coordinate 2r+1, so its derivative along e2r1 is 0 identically!
  have hxA_deriv2r1 : f2Deriv e2r1 (fun z => x0 z * A z) = 0 := by
    funext z
    unfold f2Deriv
    have hx_eq : x0 (z + e2r1) = x0 z := by
      have hne : idx0 ≠ idx2r1 := fun h => by
        have := congrArg Fin.val h; dsimp only [idx0, idx2r1] at this; omega
      change (z + e2r1) idx0 = z idx0
      simp [e2r1, hne]
    have hA_eq : A (z + e2r1) = A z := by
      unfold A quadHalfLeft
      refine Finset.sum_congr rfl fun i _ => ?_
      have hne0 : (⟨2 * i.1, by omega⟩ : Fin (4 * r)) ≠ idx2r1 := fun h => by
        have := congrArg Fin.val h; dsimp only [idx2r1] at this; omega
      have hne1 : (⟨2 * i.1 + 1, by omega⟩ : Fin (4 * r)) ≠ idx2r1 := fun h => by
        have := congrArg Fin.val h; dsimp only [idx2r1] at this; omega
      simp [e2r1, hne0, hne1]
    dsimp only
    rw [hx_eq, hA_eq, zmod2_add_self]; rfl
  -- Helper: any deg-≤2 function has vanishing 3rd derivative along (e0, e2r, e2r1)
  have deg2_deriv3 : ∀ {f : (Fin (4 * r) → ZMod 2) → ZMod 2}, IsDegLe 2 f →
      f2Deriv e0 (f2Deriv e2r (f2Deriv e2r1 f)) 0 = 0 := fun hf => by
    have h := congrFun (hf ![e0, e2r, e2r1]) 0
    exact h
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Case (exact deg 2, exact deg 2): u = A_r, v = B_r
    exact ⟨A, B, hA2, hA_not1, hB2, hB_not1, fun _ => rfl, hw4,
      fun K s hcod => deg4_wall_affine_subspace_resists_lt_r_cuts hr1 K hcod s⟩
  · -- (2) Case (exact deg 3, exact deg 2): u = A + x0 * (1 + B), v = B → u * v = A * B!
    let u : (Fin (4 * r) → ZMod 2) → ZMod 2 := fun z => A z + x0 z * (1 + B z)
    have hmul : ∀ z, u z * B z = deg4WallFn r z := fun z => by
      dsimp only [u, deg4WallFn, A, B]
      have hBB := zmod2_mul_self (quadHalfRight r z)
      calc (quadHalfLeft r z + x0 z * (1 + quadHalfRight r z)) * quadHalfRight r z
          = quadHalfLeft r z * quadHalfRight r z +
            x0 z * (quadHalfRight r z + quadHalfRight r z * quadHalfRight r z) := by ring
        _ = quadHalfLeft r z * quadHalfRight r z +
            x0 z * (quadHalfRight r z + quadHalfRight r z) := by rw [hBB]
        _ = quadHalfLeft r z * quadHalfRight r z := by rw [zmod2_add_self, mul_zero, add_zero]
    have hu3 : IsDegLe 3 u :=
      isDegLe_add (isDegLe_mono (by omega) hA2)
        (isDegLe_mul (isDegLe_linear 1 le_rfl x0) (isDegLe_add (isDegLe_const 2 1) hB2))
    have hu_not2 : ¬ IsDegLe 2 u := by
      intro h2
      have h0 := deg2_deriv3 h2
      have hu_split : u = (A + fun z => x0 z) + (fun z => x0 z * B z) := by
        funext z; dsimp only [u, Pi.add_apply]; ring
      have hAx : IsDegLe 2 (A + fun z => x0 z) := isDegLe_add hA2 (isDegLe_linear 2 (by omega) x0)
      rw [hu_split, f2Deriv_add, f2Deriv_add, f2Deriv_add, Pi.add_apply,
        deg2_deriv3 hAx, hxB_deriv3, zero_add] at h0
      exact absurd h0 (by decide)
    refine ⟨u, B, hu3, hu_not2, hB2, hB_not1, hmul,
      by rw [show (fun z => u z * B z) = deg4WallFn r from funext hmul]; exact hw4, ?_⟩
    intro K s hcod
    have heq : (fun x : K => u (x.1 + s) * B (x.1 + s)) = fun x : K => deg4WallFn r (x.1 + s) :=
      funext fun x => hmul (x.1 + s)
    rw [heq]
    exact deg4_wall_affine_subspace_resists_lt_r_cuts hr1 K hcod s
  · -- (3) Case (exact deg 3, exact deg 3): u = A + x0 * (A + B), v = B + x0 * (A + B) → u * v = A * B!
    let u : (Fin (4 * r) → ZMod 2) → ZMod 2 := fun z => A z + x0 z * (A z + B z)
    let v : (Fin (4 * r) → ZMod 2) → ZMod 2 := fun z => B z + x0 z * (A z + B z)
    have hmul : ∀ z, u z * v z = deg4WallFn r z := fun z => by
      dsimp only [u, v, deg4WallFn, A, B]
      set x := x0 z; set a := quadHalfLeft r z; set b := quadHalfRight r z
      have hx := zmod2_mul_self x
      have hab := zmod2_mul_self (a + b)
      calc (a + x * (a + b)) * (b + x * (a + b))
          = a * b + x * ((a + b) * (a + b)) + (x * x) * ((a + b) * (a + b)) := by ring
        _ = a * b + (x * (a + b) + x * (a + b)) := by rw [hx, hab]; ring
        _ = a * b := by rw [zmod2_add_self, add_zero]
    have hxAB3 : IsDegLe 3 (fun z => x0 z * (A z + B z)) :=
      isDegLe_mul (isDegLe_linear 1 le_rfl x0) (isDegLe_add hA2 hB2)
    have hu3 : IsDegLe 3 u := isDegLe_add (isDegLe_mono (by omega) hA2) hxAB3
    have hv3 : IsDegLe 3 v := isDegLe_add (isDegLe_mono (by omega) hB2) hxAB3
    have hxA_d3 : f2Deriv e0 (f2Deriv e2r (f2Deriv e2r1 (fun z => x0 z * A z))) 0 = 0 := by
      rw [hxA_deriv2r1, f2Deriv_zero, f2Deriv_zero]; rfl
    have hu_not2 : ¬ IsDegLe 2 u := by
      intro h2
      have h0 := deg2_deriv3 h2
      have hu_split : u = (A + fun z => x0 z * A z) + (fun z => x0 z * B z) := by
        funext z; dsimp only [u, Pi.add_apply]; ring
      rw [hu_split, f2Deriv_add, f2Deriv_add, f2Deriv_add, f2Deriv_add, f2Deriv_add, f2Deriv_add,
        Pi.add_apply, Pi.add_apply, deg2_deriv3 hA2, hxA_d3, hxB_deriv3] at h0
      exact absurd h0 (by decide)
    have hv_not2 : ¬ IsDegLe 2 v := by
      intro h2
      have h0 := deg2_deriv3 h2
      have hv_split : v = (B + fun z => x0 z * A z) + (fun z => x0 z * B z) := by
        funext z; dsimp only [v, Pi.add_apply]; ring
      rw [hv_split, f2Deriv_add, f2Deriv_add, f2Deriv_add, f2Deriv_add, f2Deriv_add, f2Deriv_add,
        Pi.add_apply, Pi.add_apply, deg2_deriv3 hB2, hxA_d3, hxB_deriv3] at h0
      exact absurd h0 (by decide)
    refine ⟨u, v, hu3, hu_not2, hv3, hv_not2, hmul,
      by rw [show (fun z => u z * v z) = deg4WallFn r from funext hmul]; exact hw4, ?_⟩
    intro K s hcod
    have heq : (fun x : K => u (x.1 + s) * v (x.1 + s)) = fun x : K => deg4WallFn r (x.1 + s) :=
      funext fun x => hmul (x.1 + s)
    rw [heq]
    exact deg4_wall_affine_subspace_resists_lt_r_cuts hr1 K hcod s

end RhoFloor.Frontier.Track8
