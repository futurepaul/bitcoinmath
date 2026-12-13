module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PolarizedMMSharp

open scoped BigOperators Matrix

/-- Formal bilinear tensor decomposition of rectangular `MM_{p, k, q}` over any field `K`. -/
structure MMRectBilinearDecomp (K : Type*) [Field K] (p k q R : ℕ) : Type _ where
  U : Fin R → Fin p → Fin k → K
  V : Fin R → Fin k → Fin q → K
  W : Fin R → Fin p → Fin q → K
  spec : ∀ (i : Fin p) (j : Fin q) (a : Fin p) (b : Fin k) (c : Fin k) (d : Fin q),
    ∑ t : Fin R, U t a b * V t c d * W t i j =
      if i = a ∧ b = c ∧ d = j then 1 else 0

/-- Schoolbook rank-`p * k * q` bilinear decomposition of `MM_{p, k, q}` over any field `K`. -/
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

/-- Exact bilinear tensor rank `R_K(MM_n)` of square `n × n` matrix multiplication over `K`. -/
noncomputable abbrev mmTensorRank (K : Type*) [Field K] (n : ℕ) : ℕ := mmRectTensorRank K n n n

/-- Exact bilinear tensor rank `R_{𝔽₂}(MM_n)` of square `n × n` matrix multiplication over `𝔽₂`. -/
noncomputable abbrev f2MMTensorRank (n : ℕ) : ℕ := mmTensorRank (ZMod 2) n

/-- Map a Boolean bit to the corresponding element of `𝔽₂ = ZMod 2`. -/
def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Map an element of `𝔽₂ = ZMod 2` back to `Bool`. -/
def z2ToBool (z : ZMod 2) : Bool := decide (z = 1)

/-- Affine Boolean form over `𝔽₂` (free wiring in the multiplicative-complexity model). -/
structure MCAffine (k : ℕ) : Type where
  const : Bool
  mask : Fin k → Bool

def MCAffine.evalZ2 {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : ZMod 2 :=
  boolToZ2 a.const + ∑ i : Fin k, boolToZ2 (a.mask i) * boolToZ2 (v i)

def MCAffine.eval {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : Bool :=
  z2ToBool (a.evalZ2 v)

/-- Single `AND` gate multiplying two affine forms in the available wires. -/
structure MCGate (n g : ℕ) : Type where
  lhs : MCAffine (n + g)
  rhs : MCAffine (n + g)

/-- Straight-line multiplicative-complexity program with `n` inputs and `g` `AND` gates. -/
inductive MCProgram (n : ℕ) : ℕ → Type where
  | empty : MCProgram n 0
  | gate {g : ℕ} (prev : MCProgram n g) (line : MCGate n g) : MCProgram n (g + 1)

/-- Multiplicative-complexity Boolean circuit with `n` inputs, `m` outputs, and `mcSize` `AND` gates. -/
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

/-- Rectangular binary matrix multiplication with row-major inputs and outputs. -/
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

/-- Square `n × n` binary matrix multiplication over `𝔽₂`. -/
abbrev f2MM (n : ℕ) : (Fin (n * n + n * n) → Bool) → Fin (n * n) → Bool := f2MMRect n n n

/-- Discrete directional derivative `D_a f(x) = f(x + a) + f(x)` over `𝔽₂`. -/
def f2Deriv {E : Type*} [AddCommGroup E] (a : E) (f : E → ZMod 2) : E → ZMod 2 :=
  fun x => f (x + a) + f x

/-- Iterated `k`-th discrete directional derivative over `𝔽₂`. -/
def f2DerivIter {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ}, (Fin k → E) → (E → ZMod 2) → (E → ZMod 2)
  | 0, _, f => f
  | _ + 1, dirs, f => f2Deriv (dirs 0) (f2DerivIter (fun i => dirs i.succ) f)

/-- Semantic algebraic degree `≤ d` over `𝔽₂`, characterized by vanishing `(d + 1)`-st discrete derivatives. -/
def IsDegLe {E : Type*} [AddCommGroup E] (d : ℕ) (f : E → ZMod 2) : Prop :=
  ∀ (dirs : Fin (d + 1) → E) (x : E), f2DerivIter dirs f x = 0

/-! ### Headline Theorems -/

/-- Exact pointwise-sharp single-stage rectangular matrix compression over every field `K`
(finite or infinite, any characteristic), removing Strassen's large-field restriction. -/
theorem rect_row_filtration_sharp {K : Type*} [Field K] {n d k p : ℕ}
    (hk_pos : 1 ≤ k) (hk_le : k ≤ d) (hp_le : p ≤ n)
    (W : Submodule K (Matrix (Fin n) (Fin d) K))
    (hcodim : n * d - Module.finrank K W < (n - p + 1) * (d - k + 1)) :
    ∃ (P : Matrix (Fin p) (Fin n) K)
      (T : Matrix (Fin d) (Fin k) K)
      (Φ : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin d) K),
      (∀ X, Φ X ∈ W) ∧
      (∀ X, P * Φ X * T = X) := by sorry

/-- Exact pointwise-sharp square polarized `MM_n` extraction `c = n - ⌊√h⌋` over every field `K`
with zero `ε`-loss, zero `n ≥ N₀` threshold, and zero Strassen cubing. -/
theorem polarized_sharp_square_extraction {K : Type*} [Field K] {n h : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hcodim : (n * n + n * n) - Module.finrank K V ≤ h) :
    let c := n - Nat.sqrt h
    ∃ (ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin c) (Fin n) K)
      (Q : Matrix (Fin n) (Fin c) K),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by sorry

/-- Exact matching `D × D` block obstruction over every field `K`, proving that the codimension-`D²`
subspace `V_D = {(A, B) | ∀ i < D, ∀ j < D, A i j = 0}` admits no polarized `MM_{c, c, c}` extraction
for any `c > n - D`, establishing `c*(n, h, K) = n - ⌊√h⌋` across all fields. -/
theorem polarized_sharp_square_obstruction (K : Type*) [Field K] {n D c : ℕ}
    (hD : D ≤ n) (hc : n - D < c) :
    ∃ V_D : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K),
      (n * n + n * n) - Module.finrank K V_D = D * D ∧
      ¬ ∃ (ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
          (ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
          (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
          (P : Matrix (Fin c) (Fin n) K)
          (Q : Matrix (Fin n) (Fin c) K),
        (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V_D) ∧
        (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by sorry

/-- Exact `h = n²` polarized annihilation and `MM_{1, 1, 1}` extraction threshold over every field `K`. -/
theorem polarized_annihilation_threshold_exact_any_field (K : Type*) [Field K] (n : ℕ) :
    (∀ (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K)),
      (n * n + n * n) - Module.finrank K V < n * n →
      (∃ p q : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K,
        p ∈ V ∧ q ∈ V ∧ p.1 * q.2 + q.1 * p.2 ≠ 0) ∧
      (∃ (ΦA : Matrix (Fin 1) (Fin 1) K →ₗ[K] Matrix (Fin n) (Fin n) K)
         (ΦB : Matrix (Fin 1) (Fin 1) K →ₗ[K] Matrix (Fin n) (Fin n) K)
         (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
         (P : Matrix (Fin 1) (Fin n) K)
         (Q : Matrix (Fin n) (Fin 1) K),
        (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
        (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y))) ∧
    (∃ (V₀ : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K)),
      (n * n + n * n) - Module.finrank K V₀ = n * n ∧
      (∀ p ∈ V₀, ∀ q ∈ V₀, p.1 * q.2 + q.1 * p.2 = 0) ∧
      ¬ ∃ (ΦA : Matrix (Fin 1) (Fin 1) K →ₗ[K] Matrix (Fin n) (Fin n) K)
          (ΦB : Matrix (Fin 1) (Fin 1) K →ₗ[K] Matrix (Fin n) (Fin n) K)
          (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
          (P : Matrix (Fin 1) (Fin n) K)
          (Q : Matrix (Fin n) (Fin 1) K),
        (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V₀) ∧
        (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y)) := by sorry

/-- Direct square arbitrary-field tensor-rank preservation (no cubing): any rank-`R` bilinear
decomposition of `p₁.1 * p₂.2 + p₂.1 * p₁.2` on `V × V` (`codim V ≤ h`) forces
`mmTensorRank K (n - Nat.sqrt h) ≤ R`. -/
theorem polarized_sharp_square_tensor_rank_lb_any_field {K : Type*} [Field K] {n h R : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hcodim : (n * n + n * n) - Module.finrank K V ≤ h)
    (u v : Fin R → (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) →ₗ[K] K)
    (W : Fin R → Matrix (Fin n) (Fin n) K)
    (hdecomp : ∀ p₁ ∈ V, ∀ p₂ ∈ V,
      p₁.1 * p₂.2 + p₂.1 * p₁.2 = ∑ t : Fin R, (u t p₁ * v t p₂) • W t) :
    mmTensorRank K (n - Nat.sqrt h) ≤ R := by sorry

/-- Direct square `𝔽₂` Boolean-circuit tensor-rank bound (no cubing, no `n ≥ N₀` threshold):
any `f2MM n` circuit whose wires drop to `IsDegLe 2` on `V ≤ 𝔽₂^{2n²}` of codimension `≤ h`
satisfies `f2MMTensorRank (n - Nat.sqrt h) ≤ 2 * C.mcSize`. -/
theorem track19_subspace_deg2_sharp_square_tensor_rank_le {n h : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (hcodim : (n * n + n * n) - Module.finrank (ZMod 2) V ≤ h)
    (hdeg2 : ∀ i : Fin (n * n + n * n + C.mcSize), IsDegLe 2 (fun x : V => C.program.wireZ2 i x.1)) :
    f2MMTensorRank (n - Nat.sqrt h) ≤ 2 * C.mcSize := by sorry

/-- Direct linear-scale square corollary for every fixed fractional gap `num < den` and all `n : ℕ`:
whenever `den * h ≤ num * n²`, unconditionally yields `((den - num) * n) / (2 * den) ≤ n - Nat.sqrt h`
and `f2MMTensorRank (n - Nat.sqrt h) ≤ 2 * C.mcSize`. -/
theorem track19_subspace_deg2_sharp_linear_scale {num den n h : ℕ}
    (hden : 0 < den) (hnd : num < den)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (hcodim : (n * n + n * n) - Module.finrank (ZMod 2) V ≤ h)
    (hfrac : den * h ≤ num * (n * n))
    (hdeg2 : ∀ i : Fin (n * n + n * n + C.mcSize), IsDegLe 2 (fun x : V => C.program.wireZ2 i x.1)) :
    ((den - num) * n) / (2 * den) ≤ n - Nat.sqrt h ∧
    f2MMTensorRank (n - Nat.sqrt h) ≤ 2 * C.mcSize := by sorry

end PolarizedMMSharp
