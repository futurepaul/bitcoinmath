module

public import Secp384k1Fortress.Model
public import Secp384k1Fortress.Secp256k1Base
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Tactic.Linarith

/-!
# Exact Two-Sided GLV-Equivariant Generic Group Model Vise for Bitcoin's `secp256k1`

Bitcoin's `secp256k1` curve (`y² = x³ + 7` over `𝔽_p`) carries the efficiently computable
Gallant–Lambert–Vanstone (GLV) endomorphism `φ(x, y) = (β·x, y)` satisfying `φ(P) = λ·P` on
`Secp256k1.Subgroup`, alongside free point negation `-P = (x, -y)`. Together, `{±1, ±λ, ±λ²}`
form an exact order-6 automorphism subgroup `G₆ ⊂ (ZMod n)ˣ` that partitions `(ZMod n) \ {0}`
into `(n - 1) / 6` disjoint orbits of size `6`, enabling the classical `√6 ≈ 2.449×` Pollard-rho
speedup over plain generic group algorithms.

This file formalizes the **complete two-sided GLV-equivariant Generic Group Model vise** on
Bitcoin's exact `secp256k1` curve with **zero placeholders** and **kernel-verified**:

1. **Part 1 — Exact Order-6 GLV Subgroup `G₆` and Global Curve Endomorphism (`phiPoint`,
   `glvEndo`, `secp256k1_glv_order_six`):**
   * Proves `λ² + λ + 1 = 0`, `λ³ = 1` in `ZMod n` and `β² + β + 1 = 0`, `β³ = 1` in `ZMod p`.
   * Proves `glvGroup : Fin 6 → ZMod n := ![1, -1, lam, -lam, lam^2, -lam^2]` is injective,
     nonzero, and forms a multiplicative subgroup `glvSubgroup ≤ (ZMod n)ˣ` of exact order `6`.
   * Proves `phiPoint : affCurve.Point →+ affCurve.Point` (`(x, y) ↦ (β·x, y)`) is a genuine
     additive group homomorphism on `secp256k1` coinciding with `glvEndo : P ↦ λ • P` on **every**
     point `P : Secp256k1.Subgroup` (not only on `G`), and verifies all 6 affine `G₆` actions.
   * Proves `G₆` acts freely on `(ZMod n) \ {0}`, partitioning the `n - 1` nonzero scalars into
     exactly `glvOrbitCount := (n - 1) / 6` disjoint orbits of size `6` (`6 ∣ n - 1`).

2. **Part 2 — Orbit-Equivariant Generic Group Model & Sharp Lower Bound (`≈ 1.389 × 10^38`):**
   * Formalizes adaptive `q`-query orbit-equivariant generic decision trees (`OrbitTree`,
     `OrbitGenericAdv`) parameterized by any multiplier family `mults : Fin m → ZMod N`,
     allowing arbitrary affine combinations `c₀ • G + ∑ j, coeffs j • handle_j` and full
     observation of `= 0` and all `m` scaled collisions against prior handles.
   * Proves the exact deterministic and randomized counting upper bound
     `orbitWinCount mults A ≤ m * (q + 2).choose 2 + q + 2`.
   * Instantiating at `m = 6` (`GLVGenericAdv`, `glvGroup`) yields the sharp GLV lower bound
     `glvHalfLowerThreshold = 138919694570470098040331481282401564368 > 2^126`.
   * Instantiating at `m = 1` (`PlainGenericAdv`, `![1]`) recovers the **exact** same-model
     non-GLV lower bound `genericHalfThreshold = 340282366920938463463374607431768211453`.
   * Bridges `orbitObs glvGroup` directly to geometric equality tests on `Secp256k1.Subgroup`.

3. **Part 3 — Matching Existential (Non-Uniform) GLV Birthday Upper Bound (`≈ 1.681 × 10^38`):**
   * Proves existence of a non-uniform `q`-query `GLVGenericAdv` via distinct `G₆`-orbit
     `X`-coefficients (`Classical.choose`) and sequential greedy double-counting over `ZMod N`,
     analyzed purely in `ℕ` using the exact quadratic product expansion of `∏ (N + 6k)`.
   * Proves `∃ A : GLVGenericAdv n glvHalfUpperThreshold, n ≤ 2 * glvWinCount (lam : ZMod n) A`
     at `glvHalfUpperThreshold = 168092923146955461698626567510112012325`.

4. **Part 4 — Headline Tight Vise (`≤ 1.22×`) & Strict Separation (`> 2×` faster than non-GLV):**
   * Seals the GLV-GGM vise within a `1.22×` factor (`100 * glvHalfUpperThreshold ≤ 122 *
     glvHalfLowerThreshold`, and hence `glvHalfUpperThreshold ≤ 2 * glvHalfLowerThreshold + 2`).
   * Proves `2 * glvHalfUpperThreshold < genericHalfThreshold`, demonstrating
     formally that GLV equivalence strictly pierces the non-GLV `√n` Generic Group Model floor
     by more than a factor of 2.
-/

@[expose] public section

namespace Secp384k1Fortress.GLVGenericVise

open Secp384k1Fortress.Secp256k1
def genericHalfThreshold : ℕ := 340282366920938463463374607431768211453

/-! ## Part 1: Exact Order-6 GLV Subgroup `G₆ = {±1, ±ω, ±ω²}` and Free Orbit Partition -/

section OrderSixGroup

/-- Group multiplication on `Fin 6` corresponding to `![1, -1, ω, -ω, ω², -ω²]`.
Index `i` encodes `(-1)^(i % 2) * ω^(i / 2)`. -/
def glvMul (i j : Fin 6) : Fin 6 :=
  ⟨2 * ((i.val / 2 + j.val / 2) % 3) + (i.val % 2 + j.val % 2) % 2, by omega⟩

/-- Group inversion on `Fin 6` corresponding to `![1, -1, ω, -ω, ω², -ω²]`. -/
def glvInv (i : Fin 6) : Fin 6 :=
  ⟨2 * ((3 - i.val / 2) % 3) + i.val % 2, by omega⟩

theorem glvElem_eq_pow {N : ℕ} (ω : ZMod N) (i : Fin 6) :
    glvElem ω i = (-1 : ZMod N) ^ (i.val % 2) * ω ^ (i.val / 2) := by
  fin_cases i <;> simp [glvElem]

theorem glv_cubed_of_cyclotomic {N : ℕ} {ω : ZMod N} (hω : ω ^ 2 + ω + 1 = 0) :
    ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

private theorem neg_one_pow_mod_two {N : ℕ} (k : ℕ) :
    (-1 : ZMod N) ^ (k % 2) = (-1 : ZMod N) ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k 2]
  rw [pow_add, pow_mul]
  have hsq : (-1 : ZMod N) ^ 2 = 1 := by ring
  rw [hsq, one_pow, one_mul]

private theorem pow_mod_three_of_cubed {N : ℕ} {ω : ZMod N} (hω3 : ω ^ 3 = 1) (k : ℕ) :
    ω ^ (k % 3) = ω ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k 3]
  rw [pow_add, pow_mul, hω3, one_pow, one_mul]

theorem glvElem_mul {N : ℕ} {ω : ZMod N} (hω : ω ^ 2 + ω + 1 = 0) (i j : Fin 6) :
    glvElem ω (glvMul i j) = glvElem ω i * glvElem ω j := by
  have hω3 : ω ^ 3 = 1 := glv_cubed_of_cyclotomic hω
  rw [glvElem_eq_pow, glvElem_eq_pow, glvElem_eq_pow]
  have hdiv : (glvMul i j).val / 2 = (i.val / 2 + j.val / 2) % 3 := by
    simp only [glvMul]; omega
  have hmod : (glvMul i j).val % 2 = (i.val % 2 + j.val % 2) % 2 := by
    simp only [glvMul]; omega
  rw [hdiv, hmod, neg_one_pow_mod_two, pow_mod_three_of_cubed hω3, pow_add, pow_add]
  ring

theorem glvElem_inv_mul {N : ℕ} {ω : ZMod N} (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 6) :
    glvElem ω (glvInv i) * glvElem ω i = 1 := by
  have hω3 : ω ^ 3 = 1 := glv_cubed_of_cyclotomic hω
  fin_cases i <;> simp [glvElem, glvInv] <;> linear_combination hω3

theorem glvElem_mul_inv {N : ℕ} {ω : ZMod N} (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 6) :
    glvElem ω i * glvElem ω (glvInv i) = 1 := by
  rw [mul_comm, glvElem_inv_mul hω i]

theorem glvElem_ne_zero {N : ℕ} [Fact N.Prime] {ω : ZMod N} (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 6) :
    glvElem ω i ≠ 0 := by
  intro h0
  have h1 := glvElem_inv_mul hω i
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

theorem glvElem_eq_one_iff {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0) (i : Fin 6) :
    glvElem ω i = 1 ↔ i = 0 := by
  constructor
  · intro h
    have hω3 : ω ^ 3 = 1 := glv_cubed_of_cyclotomic hω
    fin_cases i <;> simp only [glvElem, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    · rfl
    · exfalso; apply h2; linear_combination -h
    · exfalso; apply h3; rw [h] at hω; linear_combination hω
    · exfalso; apply (one_ne_zero : (1 : ZMod N) ≠ 0)
      have hωm : ω = -1 := by linear_combination -h
      rw [hωm] at hω; linear_combination hω
    · exfalso; apply h3
      have hω1 : ω = 1 := by linear_combination hω3 - ω * h
      rw [hω1] at hω; linear_combination hω
    · exfalso; apply (one_ne_zero : (1 : ZMod N) ≠ 0)
      have hωm1 : ω = -1 := by linear_combination -hω3 - ω * h
      rw [hωm1] at hω; linear_combination hω
  · rintro rfl; rfl

theorem glvMul_inv_eq_zero_iff (i j : Fin 6) : glvMul i (glvInv j) = 0 ↔ i = j := by
  constructor
  · intro h
    have hval := congrArg Fin.val h
    simp only [glvMul, glvInv, Fin.val_zero] at hval
    ext
    omega
  · rintro rfl
    ext
    simp only [glvMul, glvInv, Fin.val_zero]
    omega

/-- All 6 elements of `glvElem ω` are pairwise distinct whenever `ω² + ω + 1 = 0`, `2 ≠ 0`, `3 ≠ 0`. -/
theorem glvElem_injective {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0) :
    Function.Injective (glvElem ω) := by
  intro i j hij
  have h1 : glvElem ω (glvMul i (glvInv j)) = 1 := by
    rw [glvElem_mul hω, hij, glvElem_mul_inv hω]
  exact (glvMul_inv_eq_zero_iff i j).mp ((glvElem_eq_one_iff hω h2 h3 _).mp h1)

/-- Each element `glvElem ω i` lifted to the unit group `(ZMod N)ˣ`. -/
def glvUnit {N : ℕ} {ω : ZMod N} (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 6) : (ZMod N)ˣ where
  val := glvElem ω i
  inv := glvElem ω (glvInv i)
  val_inv := glvElem_mul_inv hω i
  inv_val := glvElem_inv_mul hω i

theorem glvUnit_injective {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0) :
    Function.Injective (glvUnit hω) := by
  intro i j hij
  exact glvElem_injective hω h2 h3 (congrArg Units.val hij)

/-- The order-6 multiplicative GLV automorphism subgroup `G₆ = {±1, ±ω, ±ω²} ≤ (ZMod N)ˣ`. -/
def glvSubgroup {N : ℕ} {ω : ZMod N} (hω : ω ^ 2 + ω + 1 = 0) : _root_.Subgroup (ZMod N)ˣ where
  carrier := {u | ∃ i : Fin 6, u = glvUnit hω i}
  one_mem' := ⟨0, by ext; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    refine ⟨glvMul i j, ?_⟩
    ext
    exact (glvElem_mul hω i j).symm
  inv_mem' := by
    rintro _ ⟨i, rfl⟩
    refine ⟨glvInv i, ?_⟩
    ext
    rfl

instance instDecidableMemGlvSubgroup {N : ℕ} {ω : ZMod N} (hω : ω ^ 2 + ω + 1 = 0) :
    DecidablePred (· ∈ glvSubgroup hω) :=
  fun u => inferInstanceAs (Decidable (∃ i : Fin 6, u = glvUnit hω i))

instance instFintypeGlvSubgroup {N : ℕ} [NeZero N] {ω : ZMod N} (hω : ω ^ 2 + ω + 1 = 0) :
    Fintype (glvSubgroup hω) :=
  Subtype.fintype (· ∈ glvSubgroup hω)

/-- Exact cardinality `|G₆| = 6`. -/
theorem card_glvSubgroup {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0) :
    Fintype.card (glvSubgroup hω) = 6 := by
  let f : Fin 6 → glvSubgroup hω := fun i => ⟨glvUnit hω i, ⟨i, rfl⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      exact glvUnit_injective hω h2 h3 (congrArg Subtype.val hij)
    · rintro ⟨u, i, rfl⟩
      exact ⟨i, rfl⟩
  rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]

/-- The `G₆`-orbit `{±x, ±ωx, ±ω²x}` of a scalar `x : ZMod N`. -/
def glvOrbit {N : ℕ} (ω : ZMod N) (x : ZMod N) : Finset (ZMod N) :=
  Finset.univ.image (fun g : Fin 6 => glvElem ω g * x)

theorem mem_glvOrbit_iff {N : ℕ} (ω : ZMod N) (x y : ZMod N) :
    y ∈ glvOrbit ω x ↔ ∃ g : Fin 6, glvElem ω g * x = y := by
  simp [glvOrbit]

theorem mem_glvOrbit_self {N : ℕ} (ω : ZMod N) (x : ZMod N) : x ∈ glvOrbit ω x :=
  (mem_glvOrbit_iff ω x x).mpr ⟨0, by simp [glvElem]⟩

/-- Free action of `G₆` on `(ZMod N) \ {0}`: every nonzero scalar has exact orbit size `6`. -/
theorem card_glvOrbit {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {x : ZMod N} (hx : x ≠ 0) :
    (glvOrbit ω x).card = 6 := by
  unfold glvOrbit
  rw [Finset.card_image_of_injective]
  · exact Fintype.card_fin 6
  · intro g₁ g₂ h
    exact glvElem_injective hω h2 h3 (mul_right_cancel₀ hx h)

theorem zero_notMem_glvOrbit {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) {x : ZMod N} (hx : x ≠ 0) :
    (0 : ZMod N) ∉ glvOrbit ω x := by
  rw [mem_glvOrbit_iff]
  rintro ⟨g, hg⟩
  exact mul_ne_zero (glvElem_ne_zero hω g) hx hg

theorem glvOrbit_eq_of_mem {N : ℕ} {ω : ZMod N} (hω : ω ^ 2 + ω + 1 = 0)
    {x y : ZMod N} (hy : y ∈ glvOrbit ω x) :
    glvOrbit ω y = glvOrbit ω x := by
  rcases (mem_glvOrbit_iff ω x y).mp hy with ⟨g₀, rfl⟩
  ext z
  simp only [mem_glvOrbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨glvMul g g₀, ?_⟩
    rw [glvElem_mul hω, mul_assoc]
  · rintro ⟨g, rfl⟩
    refine ⟨glvMul g (glvInv g₀), ?_⟩
    rw [glvElem_mul hω, mul_assoc, ← mul_assoc (glvElem ω (glvInv g₀)),
      glvElem_inv_mul hω, one_mul]

theorem glvOrbit_eq_or_disjoint {N : ℕ} {ω : ZMod N} (hω : ω ^ 2 + ω + 1 = 0) (x y : ZMod N) :
    glvOrbit ω x = glvOrbit ω y ∨ Disjoint (glvOrbit ω x) (glvOrbit ω y) := by
  by_cases h : Disjoint (glvOrbit ω x) (glvOrbit ω y)
  · exact Or.inr h
  · left
    rw [Finset.not_disjoint_iff] at h
    rcases h with ⟨z, hzx, hzy⟩
    exact (glvOrbit_eq_of_mem hω hzx).symm.trans (glvOrbit_eq_of_mem hω hzy)

/-- The set of all `G₆`-orbits of nonzero scalars in `(ZMod N) \ {0}`. -/
def glvOrbits {N : ℕ} [NeZero N] (ω : ZMod N) : Finset (Finset (ZMod N)) :=
  ((Finset.univ : Finset (ZMod N)).erase 0).image (glvOrbit ω)

/-- `glvOrbits ω` partitions `(ZMod N) \ {0}` into pairwise disjoint orbits of exact size `6`,
proving `6 * (glvOrbits ω).card = N - 1`. -/
theorem six_mul_card_glvOrbits {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0) :
    6 * (glvOrbits ω).card = N - 1 := by
  have hunion : (glvOrbits ω).biUnion id = (Finset.univ : Finset (ZMod N)).erase 0 := by
    ext z
    simp only [Finset.mem_biUnion, id_eq, glvOrbits, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨O, ⟨x, hx0, rfl⟩, hzO⟩
      intro hz0
      subst hz0
      exact zero_notMem_glvOrbit hω hx0 hzO
    · intro hz0
      exact ⟨glvOrbit ω z, ⟨z, hz0, rfl⟩, mem_glvOrbit_self ω z⟩
  have hdisj : Set.PairwiseDisjoint (glvOrbits ω : Set (Finset (ZMod N))) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    simp only [Finset.mem_coe, glvOrbits, Finset.mem_image] at hO₁ hO₂
    rcases hO₁ with ⟨x, _, rfl⟩
    rcases hO₂ with ⟨y, _, rfl⟩
    rcases glvOrbit_eq_or_disjoint hω x y with heq | hd
    · exact absurd heq hne
    · exact hd
  have hcard_each : ∀ O ∈ glvOrbits ω, O.card = 6 := by
    intro O hO
    simp only [glvOrbits, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hO
    rcases hO with ⟨x, hx0, rfl⟩
    exact card_glvOrbit hω h2 h3 hx0
  have hcard_erase : ((Finset.univ : Finset (ZMod N)).erase 0).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  calc 6 * (glvOrbits ω).card
      = ∑ _O ∈ glvOrbits ω, 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ O ∈ glvOrbits ω, O.card := Finset.sum_congr rfl fun O hO => (hcard_each O hO).symm
    _ = ((glvOrbits ω).biUnion id).card := (Finset.card_biUnion hdisj).symm
    _ = ((Finset.univ : Finset (ZMod N)).erase 0).card := by rw [hunion]
    _ = N - 1 := hcard_erase

theorem six_dvd_sub_one_of_glv {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0) :
    6 ∣ (N - 1) :=
  ⟨(glvOrbits ω).card, (six_mul_card_glvOrbits hω h2 h3).symm⟩

theorem card_glvOrbits_eq {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0) :
    (glvOrbits ω).card = (N - 1) / 6 := by
  have h := six_mul_card_glvOrbits hω h2 h3
  omega

end OrderSixGroup

/-! ### Instantiation of `G₆` and Global Curve Endomorphism `(x, y) ↦ (β·x, y)` on `secp256k1` -/

private theorem zmod_eq_of_mod_eq {m a b : ℕ} (h : a % m = b % m) :
    (a : ZMod m) = (b : ZMod m) := by
  rw [← ZMod.natCast_mod a m, ← ZMod.natCast_mod b m, h]

private theorem zmod_ne_zero_of_mod_ne_zero {m a : ℕ} (h : a % m ≠ 0) :
    (a : ZMod m) ≠ 0 := by
  intro h0
  exact h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a m).mp h0))

theorem beta_sq_add_beta_add_one :
    (beta : ZMod p) ^ 2 + (beta : ZMod p) + 1 = 0 := by
  have h : (beta ^ 2 + beta + 1) % p = 0 % p := by decide
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_zero] using zmod_eq_of_mod_eq h

theorem beta_cubed : (beta : ZMod p) ^ 3 = 1 :=
  glv_cubed_of_cyclotomic beta_sq_add_beta_add_one

theorem beta_ne_zero : (beta : ZMod p) ≠ 0 := by
  intro h0
  have h1 := beta_cubed
  rw [h0, zero_pow (by decide : 3 ≠ 0)] at h1
  exact zero_ne_one h1

theorem lam_sq_add_lam_add_one :
    (lam : ZMod n) ^ 2 + (lam : ZMod n) + 1 = 0 := by
  have h : (lam ^ 2 + lam + 1) % n = 0 % n := by decide
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_zero] using zmod_eq_of_mod_eq h

theorem lam_cubed : (lam : ZMod n) ^ 3 = 1 :=
  glv_cubed_of_cyclotomic lam_sq_add_lam_add_one

theorem two_ne_zero_zmod_n : (2 : ZMod n) ≠ 0 :=
  zmod_ne_zero_of_mod_ne_zero (by decide)

theorem three_ne_zero_zmod_n : (3 : ZMod n) ≠ 0 :=
  zmod_ne_zero_of_mod_ne_zero (by decide)

theorem two_ne_zero_zmod_p : (2 : ZMod p) ≠ 0 :=
  zmod_ne_zero_of_mod_ne_zero (by decide)

/-- The concrete order-6 GLV automorphism family `![1, -1, λ, -λ, λ², -λ²]` on `secp256k1`. -/
def glvGroup : Fin 6 → ZMod n := glvElem (lam : ZMod n)

/-- Exact number of disjoint size-6 `G₆`-orbits partitioning `(ZMod Secp256k1.n) \ {0}`. -/
def glvOrbitCount : ℕ := (n - 1) / 6

theorem six_dvd_n_sub_one : 6 ∣ (n - 1) :=
  six_dvd_sub_one_of_glv lam_sq_add_lam_add_one two_ne_zero_zmod_n three_ne_zero_zmod_n

theorem six_mul_glvOrbitCount : 6 * glvOrbitCount = n - 1 := by decide

theorem card_secp256k1_glvOrbits :
    (glvOrbits (lam : ZMod n)).card = glvOrbitCount :=
  card_glvOrbits_eq lam_sq_add_lam_add_one two_ne_zero_zmod_n three_ne_zero_zmod_n

theorem glvGroup_injective : Function.Injective glvGroup :=
  glvElem_injective lam_sq_add_lam_add_one two_ne_zero_zmod_n three_ne_zero_zmod_n

theorem glvGroup_ne_zero (g : Fin 6) : glvGroup g ≠ 0 :=
  glvElem_ne_zero lam_sq_add_lam_add_one g

theorem card_secp256k1_glvSubgroup :
    Fintype.card (glvSubgroup lam_sq_add_lam_add_one) = 6 :=
  card_glvSubgroup lam_sq_add_lam_add_one two_ne_zero_zmod_n three_ne_zero_zmod_n

private theorem affCurve_a₁ : affCurve.a₁ = 0 := rfl
private theorem affCurve_a₂ : affCurve.a₂ = 0 := rfl
private theorem affCurve_a₃ : affCurve.a₃ = 0 := rfl
private theorem affCurve_a₄ : affCurve.a₄ = 0 := rfl
private theorem affCurve_a₆ : affCurve.a₆ = 7 := rfl

private theorem affCurve_negY (x y : ZMod p) : affCurve.negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY, affCurve_a₁, affCurve_a₃]; ring

private theorem affCurve_addX (x₁ x₂ ℓ : ZMod p) : affCurve.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  rw [WeierstrassCurve.Affine.addX, affCurve_a₁, affCurve_a₂]; ring

private theorem affCurve_addY (x₁ x₂ y₁ ℓ : ZMod p) :
    affCurve.addY x₁ x₂ y₁ ℓ = -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, affCurve_negY, affCurve_addX]

/-- `(β·x, y)` satisfies `y² = (β·x)³ + 7` whenever `(x, y)` satisfies `y² = x³ + 7`. -/
theorem phi_equation {x y : ZMod p} (h : affCurve.Equation x y) :
    affCurve.Equation ((beta : ZMod p) * x) y := by
  rw [WeierstrassCurve.Affine.equation_iff, affCurve_a₁, affCurve_a₂, affCurve_a₃,
    affCurve_a₄, affCurve_a₆] at h ⊢
  simp only [zero_mul, add_zero] at h ⊢
  calc y ^ 2 = x ^ 3 + 7 := h
    _ = 1 * x ^ 3 + 7 := by ring
    _ = (beta : ZMod p) ^ 3 * x ^ 3 + 7 := by rw [beta_cubed]
    _ = ((beta : ZMod p) * x) ^ 3 + 7 := by ring

/-- `(β·x, y)` is nonsingular on `secp256k1` whenever `(x, y)` is nonsingular. -/
theorem phi_nonsingular {x y : ZMod p} (h : affCurve.Nonsingular x y) :
    affCurve.Nonsingular ((beta : ZMod p) * x) y :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero curve_Δ_ne_zero).mp
    (phi_equation h.1)

/-- The geometric affine GLV map `φ : 0 ↦ 0, (x, y) ↦ (β·x, y)` on `secp256k1`. -/
def phiPointFun : affCurve.Point → affCurve.Point
  | 0 => 0
  | .some x y h => .some ((beta : ZMod p) * x) y (phi_nonsingular h)

theorem phiPointFun_add (P Q : affCurve.Point) :
    phiPointFun (P + Q) = phiPointFun P + phiPointFun Q := by
  cases P with
  | zero =>
    change phiPointFun (0 + Q) = 0 + phiPointFun Q
    rw [zero_add, zero_add]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change phiPointFun (.some x₁ y₁ h₁ + 0) = phiPointFun (.some x₁ y₁ h₁) + 0
      rw [add_zero, add_zero]
    | some x₂ y₂ h₂ =>
      by_cases hx : x₁ = x₂
      · subst hx
        by_cases hy : y₁ = affCurve.negY x₁ y₂
        · have hy' : y₁ = affCurve.negY ((beta : ZMod p) * x₁) y₂ := by
            rw [affCurve_negY] at hy ⊢; exact hy
          rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy]
          simp only [phiPointFun]
          rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy']
        · have hy_eq : y₁ = y₂ := by
            rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with heq | hneg
            · exact heq
            · exact absurd hneg hy
          subst hy_eq
          have hy' : y₁ ≠ affCurve.negY ((beta : ZMod p) * x₁) y₁ := by
            rw [affCurve_negY] at hy ⊢; exact hy
          have hy_ne0 : y₁ ≠ 0 := by
            intro h0
            rw [affCurve_negY, h0, neg_zero] at hy
            exact hy rfl
          have hb4 : (beta : ZMod p) ^ 4 = (beta : ZMod p) := by
            calc (beta : ZMod p) ^ 4 = (beta : ZMod p) ^ 3 * (beta : ZMod p) := by ring
              _ = 1 * (beta : ZMod p) := by rw [beta_cubed]
              _ = (beta : ZMod p) := one_mul _
          have hb6 : (beta : ZMod p) ^ 6 = 1 := by
            calc (beta : ZMod p) ^ 6 = ((beta : ZMod p) ^ 3) ^ 2 := by ring
              _ = 1 ^ 2 := by rw [beta_cubed]
              _ = 1 := one_pow 2
          rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hy (h₁ := h₁) (h₂ := h₂)]
          simp only [phiPointFun]
          rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hy'
            (h₁ := phi_nonsingular h₁) (h₂ := phi_nonsingular h₂)]
          have hsl₁ : affCurve.slope x₁ x₁ y₁ y₁ = 3 * x₁ ^ 2 / (2 * y₁) := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, affCurve_negY,
              affCurve_a₁, affCurve_a₂, affCurve_a₄]
            congr 1 <;> ring
          have hsl₂ : affCurve.slope ((beta : ZMod p) * x₁) ((beta : ZMod p) * x₁) y₁ y₁ =
              (beta : ZMod p) ^ 2 * (3 * x₁ ^ 2 / (2 * y₁)) := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy', affCurve_negY,
              affCurve_a₁, affCurve_a₂, affCurve_a₄]
            rw [← mul_div_assoc]
            congr 1 <;> ring
          have hXeq : (beta : ZMod p) * affCurve.addX x₁ x₁ (affCurve.slope x₁ x₁ y₁ y₁) =
              affCurve.addX ((beta : ZMod p) * x₁) ((beta : ZMod p) * x₁)
                (affCurve.slope ((beta : ZMod p) * x₁) ((beta : ZMod p) * x₁) y₁ y₁) := by
            rw [affCurve_addX, affCurve_addX, hsl₁, hsl₂]
            field_simp [two_ne_zero_zmod_p, hy_ne0]
            ring_nf
            rw [hb4]
          have hYeq : affCurve.addY x₁ x₁ y₁ (affCurve.slope x₁ x₁ y₁ y₁) =
              affCurve.addY ((beta : ZMod p) * x₁) ((beta : ZMod p) * x₁) y₁
                (affCurve.slope ((beta : ZMod p) * x₁) ((beta : ZMod p) * x₁) y₁ y₁) := by
            rw [affCurve_addY, affCurve_addY, hsl₁, hsl₂]
            field_simp [two_ne_zero_zmod_p, hy_ne0]
            ring_nf
            rw [hb6, beta_cubed]
            ring
          congr 1
      · have hbx : (beta : ZMod p) * x₁ ≠ (beta : ZMod p) * x₂ := fun heq =>
          hx (mul_left_cancel₀ beta_ne_zero heq)
        have hxsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        rw [WeierstrassCurve.Affine.Point.add_some (fun hxy => hx hxy.1) (h₁ := h₁) (h₂ := h₂)]
        simp only [phiPointFun]
        rw [WeierstrassCurve.Affine.Point.add_some (fun hxy => hbx hxy.1)
          (h₁ := phi_nonsingular h₁) (h₂ := phi_nonsingular h₂)]
        have hsl₁ : affCurve.slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) :=
          WeierstrassCurve.Affine.slope_of_X_ne hx
        have hsl₂ : affCurve.slope ((beta : ZMod p) * x₁) ((beta : ZMod p) * x₂) y₁ y₂ =
            (y₁ - y₂) / ((beta : ZMod p) * (x₁ - x₂)) := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hbx]
          congr 1; ring
        have hXeq : (beta : ZMod p) * affCurve.addX x₁ x₂ (affCurve.slope x₁ x₂ y₁ y₂) =
            affCurve.addX ((beta : ZMod p) * x₁) ((beta : ZMod p) * x₂)
              (affCurve.slope ((beta : ZMod p) * x₁) ((beta : ZMod p) * x₂) y₁ y₂) := by
          rw [affCurve_addX, affCurve_addX, hsl₁, hsl₂]
          field_simp [hxsub, beta_ne_zero]
          linear_combination (y₁ - y₂) ^ 2 * beta_cubed
        have hYeq : affCurve.addY x₁ x₂ y₁ (affCurve.slope x₁ x₂ y₁ y₂) =
            affCurve.addY ((beta : ZMod p) * x₁) ((beta : ZMod p) * x₂) y₁
              (affCurve.slope ((beta : ZMod p) * x₁) ((beta : ZMod p) * x₂) y₁ y₂) := by
          rw [affCurve_addY, affCurve_addY, hsl₁, hsl₂]
          field_simp [hxsub, beta_ne_zero]
          linear_combination -((y₁ - y₂) ^ 3) * beta_cubed
        congr 1

/-- The geometric GLV endomorphism `(x, y) ↦ (β·x, y)` on `secp256k1` as an `AddMonoidHom`. -/
def phiPoint : affCurve.Point →+ affCurve.Point where
  toFun := phiPointFun
  map_zero' := rfl
  map_add' := phiPointFun_add

theorem phiPoint_G : phiPoint G = glvG := by
  change phiPointFun G = glvG
  simp [phiPointFun, G, glvG, Nat.cast_mul]

theorem phiPoint_iter_three (P : affCurve.Point) :
    phiPoint (phiPoint (phiPoint P)) = P := by
  cases P with
  | zero => rfl
  | some x y h =>
    change WeierstrassCurve.Affine.Point.some
      ((beta : ZMod p) * ((beta : ZMod p) * ((beta : ZMod p) * x))) y _ =
      WeierstrassCurve.Affine.Point.some x y h
    congr 1
    calc (beta : ZMod p) * ((beta : ZMod p) * ((beta : ZMod p) * x))
        = (beta : ZMod p) ^ 3 * x := by ring
      _ = 1 * x := by rw [beta_cubed]
      _ = x := one_mul x

/-- The scalar GLV endomorphism `P ↦ λ • P` on `Secp256k1.Subgroup`. -/
def glvEndo : Secp256k1.Subgroup →+ Secp256k1.Subgroup where
  toFun P := (lam : ZMod n) • P
  map_zero' := smul_zero _
  map_add' P Q := smul_add _ P Q

/-- **Global GLV Endomorphism Identity on ALL of `Secp256k1.Subgroup`:**
For *every* point `P ∈ ⟨G⟩`, scalar multiplication `λ • P` coincides with the geometric
affine map `φ(x, y) = (β·x, y)`. -/
theorem glvEndo_eq_phiPoint (P : Secp256k1.Subgroup) :
    (glvEndo P).1 = phiPoint P.1 := by
  obtain ⟨x, rfl⟩ := smul_gen_bijective.2 P
  have hlam_gen : (glvEndo gen).1 = phiPoint G := by
    change ((lam : ZMod n).val) • G = phiPoint G
    have hlam_lt : lam < n := by decide
    rw [ZMod.val_natCast_of_lt hlam_lt, glv_on_G, phiPoint_G]
  have h1 : glvEndo (x • gen) = x.val • glvEndo gen := by
    change (lam : ZMod n) • (x • gen) = x.val • ((lam : ZMod n) • gen)
    rw [smul_smul, mul_comm, ← smul_smul, zmod_smul_def]
  rw [h1]
  have hsub : (x.val • glvEndo gen).1 = x.val • (glvEndo gen).1 :=
    (AddSubgroup.subtype _).map_nsmul x.val (glvEndo gen)
  change (x.val • glvEndo gen).1 = phiPoint (x.val • G)
  rw [hsub, map_nsmul, hlam_gen]

/-- Explicit affine coordinate form of `glvEndo`: `(x, y) ↦ (β·x, y)` on every affine point of `⟨G⟩`. -/
theorem glvEndo_on_affine (P : Secp256k1.Subgroup) (x y : ZMod p) (h : affCurve.Nonsingular x y)
    (hP : P.1 = .some x y h) :
    (glvEndo P).1 = .some ((beta : ZMod p) * x) y (phi_nonsingular h) := by
  rw [glvEndo_eq_phiPoint, hP]; rfl

/-- Action of all 6 elements `g ∈ G₆` on `Secp256k1.Subgroup`. -/
def glvSubgroupAction (g : Fin 6) (P : Secp256k1.Subgroup) : Secp256k1.Subgroup :=
  glvGroup g • P

theorem glvSubgroupAction_val (g : Fin 6) (P : Secp256k1.Subgroup) :
    (glvSubgroupAction g P).1 =
      match g.val with
      | 0 => P.1
      | 1 => -P.1
      | 2 => phiPoint P.1
      | 3 => -(phiPoint P.1)
      | 4 => phiPoint (phiPoint P.1)
      | _ => -(phiPoint (phiPoint P.1)) := by
  have hneg : ∀ Q : Secp256k1.Subgroup, ((-1 : ZMod n) • Q).1 = -Q.1 := fun Q => by
    rw [neg_one_smul]; rfl
  have hlam2 : ∀ Q : Secp256k1.Subgroup, (((lam : ZMod n) ^ 2) • Q).1 = phiPoint (phiPoint Q.1) :=
    fun Q => by
      rw [sq, mul_smul]
      exact (glvEndo_eq_phiPoint _).trans (congrArg phiPoint (glvEndo_eq_phiPoint Q))
  fin_cases g
  · change ((1 : ZMod n) • P).1 = P.1; rw [one_smul]
  · change ((-1 : ZMod n) • P).1 = -P.1; exact hneg P
  · exact glvEndo_eq_phiPoint P
  · change ((-(lam : ZMod n)) • P).1 = -(phiPoint P.1)
    rw [neg_smul]; exact congrArg Neg.neg (glvEndo_eq_phiPoint P)
  · exact hlam2 P
  · change ((-((lam : ZMod n) ^ 2)) • P).1 = -(phiPoint (phiPoint P.1))
    rw [neg_smul]; exact congrArg Neg.neg (hlam2 P)

/-! ## Part 2: Orbit-Equivariant Generic Group Model & Sharp Lower Bound -/

/-- A 1-variable affine form `const + coeff * X` over `ZMod N`. -/
structure AffineForm1 (N : ℕ) where
  const : ZMod N
  coeff : ZMod N
  deriving DecidableEq

namespace AffineForm1

def eval {N : ℕ} (f : AffineForm1 N) (x : ZMod N) : ZMod N :=
  f.const + f.coeff * x

def zero {N : ℕ} : AffineForm1 N := ⟨0, 0⟩
def one {N : ℕ} : AffineForm1 N := ⟨1, 0⟩
def var {N : ℕ} : AffineForm1 N := ⟨0, 1⟩

def scale {N : ℕ} (c : ZMod N) (f : AffineForm1 N) : AffineForm1 N :=
  ⟨c * f.const, c * f.coeff⟩

def comb {N k : ℕ} (c₀ : ZMod N) (coeffs : Fin k → ZMod N)
    (forms : Fin k → AffineForm1 N) : AffineForm1 N where
  const := c₀ + ∑ j : Fin k, coeffs j * (forms j).const
  coeff := ∑ j : Fin k, coeffs j * (forms j).coeff

@[simp] theorem eval_zero {N : ℕ} (x : ZMod N) : (zero (N := N)).eval x = 0 := by
  simp [eval, zero]

@[simp] theorem eval_one {N : ℕ} (x : ZMod N) : (one (N := N)).eval x = 1 := by
  simp [eval, one]

@[simp] theorem eval_var {N : ℕ} (x : ZMod N) : (var (N := N)).eval x = x := by
  simp [eval, var]

@[simp] theorem eval_scale {N : ℕ} (c : ZMod N) (f : AffineForm1 N) (x : ZMod N) :
    (scale c f).eval x = c * f.eval x := by
  simp [eval, scale]; ring

theorem eval_comb {N k : ℕ} (c₀ : ZMod N) (coeffs : Fin k → ZMod N)
    (forms : Fin k → AffineForm1 N) (x : ZMod N) :
    (comb c₀ coeffs forms).eval x = c₀ + ∑ j : Fin k, coeffs j * (forms j).eval x := by
  unfold eval comb
  simp only [Finset.sum_mul, mul_add, Finset.sum_add_distrib, mul_assoc]
  ring

/-- A nonzero 1-variable affine form over the prime field `ZMod N` has at most `1` root. -/
theorem card_eval_eq_zero_le_one {N : ℕ} [Fact N.Prime] (f : AffineForm1 N) (hf : f ≠ zero) :
    (Finset.univ.filter fun x : ZMod N => f.eval x = 0).card ≤ 1 := by
  by_cases hc : f.coeff = 0
  · have hconst : f.const ≠ 0 := by
      intro h0
      exact hf (by cases f; simp only [zero] at *; simp_all)
    have hemp : (Finset.univ.filter fun x : ZMod N => f.eval x = 0) = ∅ := by
      ext x
      simp [eval, hc, hconst]
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le 1
  · have hsub : (Finset.univ.filter fun x : ZMod N => f.eval x = 0) ⊆
        ({-f.const / f.coeff} : Finset (ZMod N)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_singleton]
      have hmul : f.coeff * x = -f.const := by
        unfold eval at hx
        linear_combination hx.2
      rw [eq_div_iff hc, mul_comm, hmul]
    exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Two distinct affine forms `f ≠ c • g` agree on at most `1` secret `x : ZMod N`. -/
theorem card_eval_eq_scale_le_one {N : ℕ} [Fact N.Prime] (c : ZMod N) (f g : AffineForm1 N)
    (hne : f ≠ scale c g) :
    (Finset.univ.filter fun x : ZMod N => f.eval x = c * g.eval x).card ≤ 1 := by
  let h : AffineForm1 N := ⟨f.const - c * g.const, f.coeff - c * g.coeff⟩
  have hh_ne : h ≠ zero := by
    intro h0
    apply hne
    have h1 : f.const - c * g.const = 0 := congrArg AffineForm1.const h0
    have h2 : f.coeff - c * g.coeff = 0 := congrArg AffineForm1.coeff h0
    cases f; cases g
    simp only [scale, mk.injEq]
    exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  have hfilt : (Finset.univ.filter fun x : ZMod N => f.eval x = c * g.eval x) =
      (Finset.univ.filter fun x : ZMod N => h.eval x = 0) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, eval, h]
    constructor
    · intro heq; linear_combination heq
    · intro heq; linear_combination heq
  rw [hfilt]
  exact card_eval_eq_zero_le_one h hh_ne

end AffineForm1

/-- Symbolic (polynomial / generic) observation on affine forms `forms : Fin k → AffineForm1 N`. -/
def orbitPolyObs {N m k : ℕ} (mults : Fin m → ZMod N) (forms : Fin k → AffineForm1 N)
    (f : AffineForm1 N) : OrbitObs k m where
  isZero := decide (f = AffineForm1.zero)
  hits := fun j g => decide (f = AffineForm1.scale (mults g) (forms j))

/-- Faithful realization of `orbitObs glvGroup` on Bitcoin's `Secp256k1.Subgroup`:
the `G₆`-collision oracle is identical to checking curve-point equality `P = 0` and
`P = glvSubgroupAction g P_j` on affine curve points `(x, y) ↦ (β^r · x, ±y)`. -/
theorem glvObs_eq_subgroup {k : ℕ} (vals : Fin k → ZMod n) (v : ZMod n) :
    (orbitObs glvGroup vals v).isZero = decide (v • gen = 0) ∧
    ∀ (j : Fin k) (g : Fin 6),
      (orbitObs glvGroup vals v).hits j g =
        decide (v • gen = glvSubgroupAction g (vals j • gen)) := by
  constructor
  · simp only [orbitObs]
    apply decide_eq_decide.mpr
    constructor
    · rintro rfl; exact zero_smul _ _
    · intro h
      have h0 : v • gen = (0 : ZMod n) • gen := by simpa using h
      exact smul_gen_bijective.1 h0
  · intro j g
    simp only [orbitObs, glvSubgroupAction]
    apply decide_eq_decide.mpr
    constructor
    · rintro rfl; rw [mul_smul]
    · intro h
      rw [← mul_smul] at h
      exact smul_gen_bijective.1 h

/-- Output along the unique canonical polynomial (generic / no-accidental-collision) path. -/
def _root_.Secp384k1Fortress.OrbitTree.polyOut {N m : ℕ} (mults : Fin m → ZMod N) {Out : Type} :
    ∀ {k rem : ℕ}, (Fin k → AffineForm1 N) → OrbitTree N m Out k rem → Out
  | _, 0, _, .done out => out
  | _, _ + 1, forms, .step c₀ coeffs next =>
      let f := AffineForm1.comb c₀ coeffs forms
      (next (orbitPolyObs mults forms f)).polyOut mults (Fin.snoc forms f)

/-- Set of secrets `x : ZMod N` at which the runtime observation deviates from the polynomial
observation at some step along the canonical polynomial path. -/
def _root_.Secp384k1Fortress.OrbitTree.badSet {N m : ℕ} [NeZero N] (mults : Fin m → ZMod N) {Out : Type} :
    ∀ {k rem : ℕ}, (Fin k → AffineForm1 N) → OrbitTree N m Out k rem → Finset (ZMod N)
  | _, 0, _, .done _ => ∅
  | _, _ + 1, forms, .step c₀ coeffs next =>
      let f := AffineForm1.comb c₀ coeffs forms
      let obs := orbitPolyObs mults forms f
      let stepBad : Finset (ZMod N) :=
        Finset.univ.filter fun x : ZMod N =>
          orbitObs mults (fun j => (forms j).eval x) (f.eval x) ≠ obs
      stepBad ∪ (next obs).badSet mults (Fin.snoc forms f)

/-- Every secret outside `t.badSet` follows the exact polynomial path and produces `t.polyOut`. -/
theorem _root_.Secp384k1Fortress.OrbitTree.run_eq_polyOut_of_notMem_badSet {N m : ℕ} [NeZero N] (mults : Fin m → ZMod N)
    {Out : Type} :
    ∀ {k rem : ℕ} (forms : Fin k → AffineForm1 N) (t : OrbitTree N m Out k rem)
      (x : ZMod N),
      x ∉ t.badSet mults forms →
      t.run mults (fun j => (forms j).eval x) = t.polyOut mults forms
  | _, 0, _, .done _, _, _ => rfl
  | _, _ + 1, forms, .step c₀ coeffs next, x, hx => by
      simp only [OrbitTree.badSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or, not_not] at hx
      rcases hx with ⟨hobs, hrec⟩
      simp only [OrbitTree.run, OrbitTree.polyOut]
      let f : AffineForm1 N := AffineForm1.comb c₀ coeffs forms
      have hv : c₀ + ∑ j, coeffs j * (forms j).eval x = f.eval x :=
        (AffineForm1.eval_comb c₀ coeffs forms x).symm
      rw [hv, hobs]
      have hsnoc : Fin.snoc (fun j => (forms j).eval x) (f.eval x) =
          fun j => (Fin.snoc (α := fun _ => AffineForm1 N) forms f j).eval x := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.snoc_last]
        · intro i; simp [Fin.snoc_castSucc]
      rw [hsnoc]
      exact run_eq_polyOut_of_notMem_badSet mults
        (Fin.snoc (α := fun _ => AffineForm1 N) forms f)
        (next (orbitPolyObs mults forms f)) x hrec

/-- A single observation step `orbitObs ≠ orbitPolyObs` against `k` prior handles with `m`
multipliers can trigger on at most `m * k + 1` secrets `x : ZMod N`. -/
theorem card_stepBad_le {N m k : ℕ} [Fact N.Prime] (mults : Fin m → ZMod N)
    (forms : Fin k → AffineForm1 N) (f : AffineForm1 N) :
    (Finset.univ.filter fun x : ZMod N =>
      orbitObs mults (fun j => (forms j).eval x) (f.eval x) ≠ orbitPolyObs mults forms f).card ≤
      m * k + 1 := by
  let zeroSet : Finset (ZMod N) :=
    if f = AffineForm1.zero then ∅ else Finset.univ.filter fun x => f.eval x = 0
  let pairSet : Fin k × Fin m → Finset (ZMod N) := fun p =>
    if f = AffineForm1.scale (mults p.2) (forms p.1) then ∅
    else Finset.univ.filter fun x => f.eval x = mults p.2 * (forms p.1).eval x
  have hsub :
      (Finset.univ.filter fun x : ZMod N =>
        orbitObs mults (fun j => (forms j).eval x) (f.eval x) ≠ orbitPolyObs mults forms f) ⊆
      zeroSet ∪ (Finset.univ : Finset (Fin k × Fin m)).biUnion pairSet := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Finset.mem_union, Finset.mem_biUnion]
    by_cases hz : decide (f.eval x = 0) ≠ decide (f = AffineForm1.zero)
    · left
      have hfne : f ≠ AffineForm1.zero := by
        intro h0
        subst h0
        simp at hz
      have hev : f.eval x = 0 := by
        by_contra hne0
        simp [hfne, hne0] at hz
      simp [zeroSet, hfne, hev]
    · right
      push Not at hz
      have hhits_ne :
          (fun j g => decide (f.eval x = mults g * (forms j).eval x)) ≠
            (fun j g => decide (f = AffineForm1.scale (mults g) (forms j))) := by
        intro heq
        apply hx
        cases h1 : orbitObs mults (fun j => (forms j).eval x) (f.eval x)
        cases h2 : orbitPolyObs mults forms f
        simp only [orbitObs, orbitPolyObs, OrbitObs.mk.injEq] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩
        rcases h2 with ⟨rfl, rfl⟩
        exact congrArg₂ OrbitObs.mk hz heq
      have hex : ∃ j : Fin k, ∃ g : Fin m,
          decide (f.eval x = mults g * (forms j).eval x) ≠
            decide (f = AffineForm1.scale (mults g) (forms j)) := by
        by_contra hall
        push Not at hall
        apply hhits_ne
        funext j g
        exact hall j g
      rcases hex with ⟨j, g, hne⟩
      refine ⟨(j, g), Finset.mem_univ _, ?_⟩
      have hfne : f ≠ AffineForm1.scale (mults g) (forms j) := by
        intro hsc
        subst hsc
        simp at hne
      have hev : f.eval x = mults g * (forms j).eval x := by
        by_contra hne0
        simp [hfne, hne0] at hne
      simp [pairSet, hfne, hev]
  have hzero_le : zeroSet.card ≤ 1 := by
    dsimp only [zeroSet]
    split_ifs with h0
    · simp
    · exact AffineForm1.card_eval_eq_zero_le_one f h0
  have hpair_le : ∀ p : Fin k × Fin m, (pairSet p).card ≤ 1 := by
    intro p
    dsimp only [pairSet]
    split_ifs with h0
    · simp
    · exact AffineForm1.card_eval_eq_scale_le_one (mults p.2) f (forms p.1) h0
  calc (Finset.univ.filter fun x : ZMod N =>
          orbitObs mults (fun j => (forms j).eval x) (f.eval x) ≠ orbitPolyObs mults forms f).card
      ≤ (zeroSet ∪ (Finset.univ : Finset (Fin k × Fin m)).biUnion pairSet).card :=
          Finset.card_le_card hsub
    _ ≤ zeroSet.card + ((Finset.univ : Finset (Fin k × Fin m)).biUnion pairSet).card :=
          Finset.card_union_le _ _
    _ ≤ 1 + ∑ p : Fin k × Fin m, (pairSet p).card :=
          Nat.add_le_add hzero_le Finset.card_biUnion_le
    _ ≤ 1 + ∑ _p : Fin k × Fin m, 1 :=
          Nat.add_le_add_left (Finset.sum_le_sum fun p _ => hpair_le p) 1
    _ = 1 + k * m := by simp
    _ = m * k + 1 := by ring

theorem _root_.Secp384k1Fortress.OrbitTree.card_badSet_le {N m : ℕ} [Fact N.Prime] (mults : Fin m → ZMod N) {Out : Type} :
    ∀ {k rem : ℕ} (forms : Fin k → AffineForm1 N) (t : OrbitTree N m Out k rem),
      (t.badSet mults forms).card ≤ ∑ i ∈ Finset.range rem, (m * (k + i) + 1)
  | _, 0, _, .done _ => by simp [OrbitTree.badSet]
  | k, rem + 1, forms, .step c₀ coeffs next => by
      simp only [OrbitTree.badSet]
      let f := AffineForm1.comb c₀ coeffs forms
      let obs := orbitPolyObs mults forms f
      have h1 := card_stepBad_le mults forms f
      have h2 := card_badSet_le mults (Fin.snoc forms f) (next obs)
      have hsum : ∑ i ∈ Finset.range (rem + 1), (m * (k + i) + 1) =
          (m * k + 1) + ∑ i ∈ Finset.range rem, (m * (k + 1 + i) + 1) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero, add_comm (∑ i ∈ Finset.range rem, _)]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hsum]
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add h1 h2)

private theorem sum_orbit_step_bound (m q : ℕ) :
    (m * 1 + 1) + ∑ i ∈ Finset.range q, (m * (2 + i) + 1) =
      m * (q + 2).choose 2 + (q + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have hch : (q + 3).choose 2 = (q + 2).choose 2 + (q + 2) := by
      rw [show q + 3 = (q + 2) + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hch]
    ring

/-- **Exact Adaptive Orbit-Equivariant Generic Group Lower Bound:**
Every `q`-query adaptive adversary with `m` free multipliers solves at most
`m * (q + 2).choose 2 + q + 2` secrets out of `N`. -/
theorem orbit_ggm_winCount_le {N m q : ℕ} [Fact N.Prime] (mults : Fin m → ZMod N)
    (A : OrbitGenericAdv N m q) :
    orbitWinCount mults A ≤ m * (q + 2).choose 2 + q + 2 := by
  let forms₀ : Fin 1 → AffineForm1 N := ![AffineForm1.one]
  let forms₂ : Fin 2 → AffineForm1 N := ![AffineForm1.one, AffineForm1.var]
  let obs₀ : OrbitObs 1 m := orbitPolyObs mults forms₀ AffineForm1.var
  let initBad : Finset (ZMod N) :=
    Finset.univ.filter fun x : ZMod N =>
      orbitObs mults (fun j => (forms₀ j).eval x) (AffineForm1.var.eval x) ≠ obs₀
  let treeBad : Finset (ZMod N) := (A.tree obs₀).badSet mults forms₂
  let outStar : ZMod N := (A.tree obs₀).polyOut mults forms₂
  have hsub : (Finset.univ.filter fun x : ZMod N => A.run mults x = x) ⊆
      initBad ∪ treeBad ∪ {outStar} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton]
    by_cases h1 : x ∈ initBad
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : x ∈ treeBad
      · exact Or.inl (Or.inr h2)
      · right
        have hobs_eq : orbitObs mults ![1] x = obs₀ := by
          simp only [initBad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1
          have hf0 : (fun j : Fin 1 => (forms₀ j).eval x) = ![1] := by
            funext j; fin_cases j; simp [forms₀]
          simpa only [hf0, AffineForm1.eval_var] using h1
        have hf2 : (fun j : Fin 2 => (forms₂ j).eval x) = ![1, x] := by
          funext j; fin_cases j <;> simp [forms₂]
        have hrun : A.run mults x = outStar := by
          unfold OrbitGenericAdv.run
          rw [hobs_eq, ← hf2]
          exact OrbitTree.run_eq_polyOut_of_notMem_badSet mults forms₂ (A.tree obs₀) x h2
        exact hx.symm.trans hrun
  have hinit : initBad.card ≤ m * 1 + 1 := card_stepBad_le mults forms₀ AffineForm1.var
  have htree : treeBad.card ≤ ∑ i ∈ Finset.range q, (m * (2 + i) + 1) :=
    OrbitTree.card_badSet_le mults forms₂ (A.tree obs₀)
  calc orbitWinCount mults A
      ≤ (initBad ∪ treeBad ∪ {outStar}).card := Finset.card_le_card hsub
    _ ≤ (initBad ∪ treeBad).card + ({outStar} : Finset (ZMod N)).card := Finset.card_union_le _ _
    _ ≤ (initBad.card + treeBad.card) + 1 := by
        simpa using Nat.add_le_add_right (Finset.card_union_le initBad treeBad) 1
    _ ≤ ((m * 1 + 1) + ∑ i ∈ Finset.range q, (m * (2 + i) + 1)) + 1 :=
        Nat.add_le_add_right (Nat.add_le_add hinit htree) 1
    _ = m * (q + 2).choose 2 + q + 2 := by
        rw [sum_orbit_step_bound]; ring

/-- Randomized-adversary corollary: averaging over any finite coin-flip space `ι` preserves
the exact `m * (q + 2).choose 2 + q + 2` per-run bound. -/
theorem orbit_ggm_randomized_winCount_le {N m q : ℕ} [Fact N.Prime] {ι : Type*} [Fintype ι]
    (mults : Fin m → ZMod N) (A : ι → OrbitGenericAdv N m q) :
    ∑ r : ι, orbitWinCount mults (A r) ≤
      Fintype.card ι * (m * (q + 2).choose 2 + q + 2) := by
  calc ∑ r : ι, orbitWinCount mults (A r)
      ≤ ∑ _r : ι, (m * (q + 2).choose 2 + q + 2) :=
          Finset.sum_le_sum fun r _ => orbit_ggm_winCount_le mults (A r)
    _ = Fintype.card ι * (m * (q + 2).choose 2 + q + 2) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- GLV-equivariant `q`-query generic adversary (`m = 6`, free `G₆ = {±1, ±ω, ±ω²}` equivalence). -/
abbrev GLVObs (k : ℕ) := OrbitObs k 6
abbrev GLVTree (N : ℕ) (Out : Type) := OrbitTree N 6 Out
/-- Exact GLV-GGM win-count bound on Bitcoin's `secp256k1`. -/
theorem secp256k1_glv_winCount_le (q : ℕ) (A : GLVGenericAdv n q) :
    glvWinCount (lam : ZMod n) A ≤ 6 * (q + 2).choose 2 + q + 2 :=
  orbit_ggm_winCount_le glvGroup A

/-- Exact integer GLV-GGM half-probability lower threshold for `secp256k1`:
`138919694570470098040331481282401564368 ≈ √(n / 6) > 2 ^ 126`. -/
def glvHalfLowerThreshold : ℕ := 138919694570470098040331481282401564368

theorem glvHalfLowerThreshold_gt_2pow126 : 2 ^ 126 < glvHalfLowerThreshold := by decide

private theorem two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  have h := Nat.choose_two_right k
  have hmul : k * (k - 1) / 2 * 2 = k * (k - 1) :=
    Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
  calc 2 * k.choose 2 = k * (k - 1) / 2 * 2 := by rw [h, mul_comm]
    _ = k * (k - 1) := hmul

/-- **Sharp GLV-Equivariant Generic Group Model Lower Bound on `secp256k1`:**
Every adaptive `q`-query GLV-equivariant generic adversary solving `secp256k1` ECDLP with
success probability `≥ 1/2` (`2 * glvWinCount ≥ n`) MUST issue at least
`glvHalfLowerThreshold = 138919694570470098040331481282401564368 > 2^126` group queries. -/
theorem secp256k1_glv_ggm_lower_bound (q : ℕ) (A : GLVGenericAdv n q)
    (hprob : n ≤ 2 * glvWinCount (lam : ZMod n) A) :
    glvHalfLowerThreshold ≤ q := by
  have hwin := secp256k1_glv_winCount_le q A
  have hch := two_mul_choose_two (q + 2)
  have hquad : n ≤ 6 * (q + 2) * (q + 1) + 2 * (q + 2) := by
    have h1 : 2 * (6 * (q + 2).choose 2 + q + 2) = 6 * (q + 2) * (q + 1) + 2 * (q + 2) := by
      have : 2 * (q + 2).choose 2 = (q + 2) * (q + 1) := by simpa using hch
      linarith
    omega
  by_contra hlt
  push Not at hlt
  have hle : q ≤ glvHalfLowerThreshold - 1 := Nat.le_sub_one_of_lt hlt
  have hmono : 6 * (q + 2) * (q + 1) + 2 * (q + 2) ≤
      6 * (glvHalfLowerThreshold - 1 + 2) * (glvHalfLowerThreshold - 1 + 1) +
        2 * (glvHalfLowerThreshold - 1 + 2) := by
    have ha : q + 2 ≤ glvHalfLowerThreshold - 1 + 2 := by omega
    have hb : q + 1 ≤ glvHalfLowerThreshold - 1 + 1 := by omega
    have hmul : 6 * (q + 2) * (q + 1) ≤
        6 * (glvHalfLowerThreshold - 1 + 2) * (glvHalfLowerThreshold - 1 + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 6 ha) hb
    omega
  have htoo_small :
      6 * (glvHalfLowerThreshold - 1 + 2) * (glvHalfLowerThreshold - 1 + 1) +
        2 * (glvHalfLowerThreshold - 1 + 2) < n := by decide
  omega

/-- Corollary: solving `secp256k1` ECDLP with probability `≥ 1/2` in the GLV-GGM requires
strictly more than `2 ^ 126` group queries. -/
theorem secp256k1_glv_ggm_lower_bound_gt_2pow126 (q : ℕ) (A : GLVGenericAdv n q)
    (hprob : n ≤ 2 * glvWinCount (lam : ZMod n) A) :
    2 ^ 126 < q :=
  lt_of_lt_of_le glvHalfLowerThreshold_gt_2pow126 (secp256k1_glv_ggm_lower_bound q A hprob)

/-- **Exact Same-Model Non-GLV Lower Bound (`m = 1`) on `secp256k1`:**
In the identical affine-query model *without* GLV/negation equivalence (`PlainGenericAdv`),
achieving success probability `≥ 1/2` requires `q ≥ genericHalfThreshold`
(`340282366920938463463374607431768211453`), matching `GenericFloor` to the exact integer. -/
theorem secp256k1_plain_ggm_lower_bound (q : ℕ) (A : PlainGenericAdv n q)
    (hprob : n ≤ 2 * plainWinCount A) :
    genericHalfThreshold ≤ q := by
  have hwin : plainWinCount A ≤ 1 * (q + 2).choose 2 + q + 2 :=
    orbit_ggm_winCount_le ![1] A
  have hch := two_mul_choose_two (q + 2)
  have hquad : n ≤ (q + 2) * (q + 3) := by
    have h1 : 2 * (1 * (q + 2).choose 2 + q + 2) = (q + 2) * (q + 3) := by
      have : 2 * (q + 2).choose 2 = (q + 2) * (q + 1) := by simpa using hch
      linarith
    omega
  by_contra hlt
  push Not at hlt
  have hle : q ≤ genericHalfThreshold - 1 := Nat.le_sub_one_of_lt hlt
  have hmono : (q + 2) * (q + 3) ≤
      (genericHalfThreshold - 1 + 2) * (genericHalfThreshold - 1 + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have htoo_small :
      (genericHalfThreshold - 1 + 2) * (genericHalfThreshold - 1 + 3) <
        n := by decide
  omega

/-! ## Part 3: Matching Constructive GLV Birthday Upper Bound (Pure-`ℕ` Greedy Orbit Covering) -/

section ConstructiveUpperBound

/-- Existence of `q + 2` `X`-coefficients `v : Fin (q + 2) → ZMod N` with `v 0 = 0`, `v 1 = 1`,
and `v 1, ..., v (q + 1)` lying in pairwise distinct nonzero `G₆`-orbits (whenever
`q + 1 ≤ (N - 1) / 6`). -/
theorem exists_distinct_orbit_coeffs {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    (q : ℕ) (hq : q + 1 ≤ (N - 1) / 6) :
    ∃ v : Fin (q + 2) → ZMod N,
      v 0 = 0 ∧ v 1 = 1 ∧
      (∀ k : Fin (q + 2), 0 < k.val → v k ≠ 0) ∧
      (∀ j k : Fin (q + 2), j < k → ∀ g : Fin 6, v k ≠ glvElem ω g * v j) := by
  classical
  let O₁ : Finset (ZMod N) := glvOrbit ω 1
  have hO₁_mem : O₁ ∈ glvOrbits ω := by
    simp only [glvOrbits, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨1, one_ne_zero, rfl⟩
  let rest : Finset (Finset (ZMod N)) := (glvOrbits ω).erase O₁
  have hrest_card : q ≤ rest.card := by
    rw [Finset.card_erase_of_mem hO₁_mem, card_glvOrbits_eq hω h2 h3]
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hrest_card
  let e : Fin q ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  have horb_mem : ∀ i : Fin q, (e i).val ∈ glvOrbits ω := fun i =>
    Finset.mem_of_mem_erase (hS_sub (e i).property)
  have horb_ne_O₁ : ∀ i : Fin q, (e i).val ≠ O₁ := fun i =>
    (Finset.mem_erase.mp (hS_sub (e i).property)).1
  have horb_ex : ∀ i : Fin q, ∃ y : ZMod N, y ≠ 0 ∧ glvOrbit ω y = (e i).val := fun i => by
    have hmem := horb_mem i
    simp only [glvOrbits, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hmem
    exact hmem
  let rep : Fin q → ZMod N := fun i => Classical.choose (horb_ex i)
  have hrep_ne0 : ∀ i : Fin q, rep i ≠ 0 := fun i => (Classical.choose_spec (horb_ex i)).1
  have hrep_orb : ∀ i : Fin q, glvOrbit ω (rep i) = (e i).val := fun i =>
    (Classical.choose_spec (horb_ex i)).2
  let v : Fin (q + 2) → ZMod N := fun k =>
    if hk0 : k.val = 0 then 0
    else if hk1 : k.val = 1 then 1
    else rep ⟨k.val - 2, by omega⟩
  refine ⟨v, by simp [v], by simp [v], ?_, ?_⟩
  · intro k hk
    dsimp only [v]
    have hk0 : k.val ≠ 0 := by omega
    simp only [hk0, ↓reduceDIte]
    split_ifs with hk1
    · exact one_ne_zero
    · exact hrep_ne0 _
  · intro j k hjk g heq
    have hjk_val : j.val < k.val := hjk
    have hk0 : k.val ≠ 0 := by omega
    have hv_k_ne0 : v k ≠ 0 := by
      dsimp only [v]
      simp only [hk0, ↓reduceDIte]
      split_ifs
      · exact one_ne_zero
      · exact hrep_ne0 _
    by_cases hj0 : j.val = 0
    · have hvj : v j = 0 := by dsimp only [v]; simp only [hj0, ↓reduceDIte]
      rw [hvj, mul_zero] at heq
      exact hv_k_ne0 heq
    · have hk1 : k.val ≠ 1 := by omega
      have hvk : v k = rep ⟨k.val - 2, by omega⟩ := by
        dsimp only [v]; simp only [hk0, hk1, ↓reduceDIte]
      by_cases hj1 : j.val = 1
      · have hvj : v j = 1 := by
          simp [v, hj1]
          exact fun h => hj0 (congrArg Fin.val h)
        rw [hvk, hvj] at heq
        have hmem : rep ⟨k.val - 2, by omega⟩ ∈ O₁ :=
          (mem_glvOrbit_iff ω 1 _).mpr ⟨g, heq.symm⟩
        have horb_eq : glvOrbit ω (rep ⟨k.val - 2, by omega⟩) = O₁ :=
          glvOrbit_eq_of_mem hω hmem
        rw [hrep_orb] at horb_eq
        exact horb_ne_O₁ ⟨k.val - 2, by omega⟩ horb_eq
      · have hvj : v j = rep ⟨j.val - 2, by omega⟩ := by
          dsimp only [v]; simp only [hj0, hj1, ↓reduceDIte]
        rw [hvk, hvj] at heq
        have hmem : rep ⟨k.val - 2, by omega⟩ ∈ glvOrbit ω (rep ⟨j.val - 2, by omega⟩) :=
          (mem_glvOrbit_iff ω _ _).mpr ⟨g, heq.symm⟩
        have horb_eq : glvOrbit ω (rep ⟨k.val - 2, by omega⟩) =
            glvOrbit ω (rep ⟨j.val - 2, by omega⟩) :=
          glvOrbit_eq_of_mem hω hmem
        rw [hrep_orb, hrep_orb] at horb_eq
        have he_eq : e ⟨k.val - 2, by omega⟩ = e ⟨j.val - 2, by omega⟩ := Subtype.ext horb_eq
        have hidx := congrArg Fin.val (e.injective he_eq)
        dsimp only at hidx
        omega

/-- Set of secrets `x : ZMod N` that have neither a `0`-evaluation nor any pairwise `G₆`-orbit
collision among the `k` affine forms `forms`. -/
def uncovered {N : ℕ} [NeZero N] (ω : ZMod N) {k : ℕ} (forms : Fin k → AffineForm1 N) :
    Finset (ZMod N) :=
  Finset.univ.filter fun x : ZMod N =>
    (∀ j : Fin k, (forms j).eval x ≠ 0) ∧
    (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ∀ g : Fin 6,
      (forms j₁).eval x ≠ glvElem ω g * (forms j₂).eval x)

theorem mem_uncovered {N : ℕ} [NeZero N] (ω : ZMod N) {k : ℕ} (forms : Fin k → AffineForm1 N)
    (x : ZMod N) :
    x ∈ uncovered ω forms ↔
      (∀ j : Fin k, (forms j).eval x ≠ 0) ∧
      (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ∀ g : Fin 6,
        (forms j₁).eval x ≠ glvElem ω g * (forms j₂).eval x) := by
  simp [uncovered]

/-- **Single-Step Greedy Covering Lemma (Pure-`ℕ` Double Counting + Pigeonhole):**
Appending a new query `⟨u, v_new⟩` to `k` existing affine forms permits a shift `u : ZMod N`
shrinking the uncovered set `R` by at least a `(N - 6 * k) / N` factor:
`N * |R'| ≤ (N - 6 * k) * |R|`. -/
theorem exists_greedy_shift {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    {k : ℕ} (forms : Fin k → AffineForm1 N) (v_new : ZMod N) :
    ∃ u : ZMod N,
      N * (uncovered ω (Fin.snoc forms ⟨u, v_new⟩)).card ≤
        (N - 6 * k) * (uncovered ω forms).card := by
  let R := uncovered ω forms
  let R' : ZMod N → Finset (ZMod N) := fun u => uncovered ω (Fin.snoc forms ⟨u, v_new⟩)
  have hR'_sub : ∀ u : ZMod N, R' u ⊆ R := by
    intro u x hx
    rw [mem_uncovered] at hx ⊢
    refine ⟨fun j => ?_, fun j₁ j₂ hne g => ?_⟩
    · simpa [Fin.snoc_castSucc] using hx.1 j.castSucc
    · have hne' : j₁.castSucc ≠ j₂.castSucc := fun h => hne (Fin.castSucc_injective k h)
      simpa [Fin.snoc_castSucc] using hx.2 j₁.castSucc j₂.castSucc hne' g
  -- For every `x ∈ R`, at least `6 * k` shifts `u : ZMod N` cover `x` (`x ∉ R' u`).
  have hper_x : ∀ x ∈ R, (Finset.univ.filter fun u : ZMod N => x ∈ R' u).card ≤ N - 6 * k := by
    intro x hxR
    rw [mem_uncovered] at hxR
    let hitShift : Fin k × Fin 6 → ZMod N := fun p =>
      glvElem ω p.2 * (forms p.1).eval x - v_new * x
    have hhit_inj : Function.Injective hitShift := by
      rintro ⟨j₁, g₁⟩ ⟨j₂, g₂⟩ heq
      dsimp only [hitShift] at heq
      have hmul_eq : glvElem ω g₁ * (forms j₁).eval x = glvElem ω g₂ * (forms j₂).eval x :=
        sub_left_inj.mp heq
      have hrel : (forms j₁).eval x = glvElem ω (glvMul (glvInv g₁) g₂) * (forms j₂).eval x := by
        calc (forms j₁).eval x
            = 1 * (forms j₁).eval x := (one_mul _).symm
          _ = (glvElem ω (glvInv g₁) * glvElem ω g₁) * (forms j₁).eval x := by
              rw [glvElem_inv_mul hω]
          _ = glvElem ω (glvInv g₁) * (glvElem ω g₁ * (forms j₁).eval x) := mul_assoc _ _ _
          _ = glvElem ω (glvInv g₁) * (glvElem ω g₂ * (forms j₂).eval x) := by rw [hmul_eq]
          _ = (glvElem ω (glvInv g₁) * glvElem ω g₂) * (forms j₂).eval x := (mul_assoc _ _ _).symm
          _ = glvElem ω (glvMul (glvInv g₁) g₂) * (forms j₂).eval x := by
              rw [← glvElem_mul hω]
      have hj : j₁ = j₂ := by
        by_contra hne
        exact hxR.2 j₁ j₂ hne (glvMul (glvInv g₁) g₂) hrel
      subst hj
      have hg : g₁ = g₂ :=
        glvElem_injective hω h2 h3 (mul_right_cancel₀ (hxR.1 j₁) hmul_eq)
      subst hg; rfl
    let coveredU : Finset (ZMod N) := Finset.univ.image hitShift
    have hcov_card : coveredU.card = 6 * k := by
      rw [Finset.card_image_of_injective _ hhit_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, mul_comm]
    have hdisj : Disjoint (Finset.univ.filter fun u : ZMod N => x ∈ R' u) coveredU := by
      rw [Finset.disjoint_left]
      intro u hu_rem hu_cov
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R', mem_uncovered] at hu_rem
      simp only [coveredU, Finset.mem_image, Finset.mem_univ, true_and] at hu_cov
      rcases hu_cov with ⟨⟨j, g⟩, rfl⟩
      have hne_idx : Fin.last k ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
      let newF : AffineForm1 N := ⟨hitShift (j, g), v_new⟩
      have hcol : (Fin.snoc (α := fun _ => AffineForm1 N) forms newF (Fin.last k)).eval x =
          glvElem ω g * (Fin.snoc (α := fun _ => AffineForm1 N) forms newF j.castSucc).eval x := by
        simp only [Fin.snoc_last, Fin.snoc_castSucc, AffineForm1.eval, newF, hitShift]
        ring
      exact hu_rem.2 (Fin.last k) j.castSucc hne_idx g hcol
    have hsum_le : (Finset.univ.filter fun u : ZMod N => x ∈ R' u).card + coveredU.card ≤ N := by
      rw [← Finset.card_union_of_disjoint hdisj]
      calc ((Finset.univ.filter fun u : ZMod N => x ∈ R' u) ∪ coveredU).card
          ≤ (Finset.univ : Finset (ZMod N)).card := Finset.card_le_univ _
        _ = N := by rw [Finset.card_univ, ZMod.card]
    omega
  -- Double count `∑ u, (R' u).card ≤ (N - 6 * k) * R.card`.
  have hdouble : ∑ u : ZMod N, (R' u).card ≤ (N - 6 * k) * R.card := by
    have hlhs : ∑ u : ZMod N, (R' u).card =
        ∑ u : ZMod N, ∑ x ∈ R, if x ∈ R' u then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hR'_sub u h, h⟩, fun h => h.2⟩
    rw [hlhs, Finset.sum_comm]
    calc ∑ x ∈ R, ∑ u : ZMod N, (if x ∈ R' u then 1 else 0)
        = ∑ x ∈ R, (Finset.univ.filter fun u : ZMod N => x ∈ R' u).card := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.card_filter]
      _ ≤ ∑ _x ∈ R, (N - 6 * k) := Finset.sum_le_sum hper_x
      _ = R.card * (N - 6 * k) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (N - 6 * k) * R.card := mul_comm _ _
  -- Pigeonhole over `u : ZMod N` (nonempty since `N > 0`).
  by_contra hall
  push Not at hall
  have hne : (Finset.univ : Finset (ZMod N)).Nonempty := ⟨0, Finset.mem_univ _⟩
  have hlt : ∑ _u : ZMod N, (N - 6 * k) * R.card < ∑ u : ZMod N, N * (R' u).card :=
    Finset.sum_lt_sum_of_nonempty hne fun u _ => hall u
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, ← Finset.mul_sum] at hlt
  have hge := Nat.mul_le_mul_left N hdouble
  omega

/-- Construct the `m + 2` affine forms `L_0 = (1, 0), L_1 = (0, 1), L_k = (u_k, v_k)` from
coefficient tables `u, v : Fin (m + 2) → ZMod N`. -/
def mkForms {N m : ℕ} (u v : Fin (m + 2) → ZMod N) : Fin (m + 2) → AffineForm1 N :=
  fun k => ⟨u k, v k⟩

/-- Iterated greedy existence of shift coefficients `u : Fin (m + 2) → ZMod N` achieving
`N^m * |uncovered| ≤ N * ∏_{i < m} (N - 6 * (i + 2))`. -/
theorem exists_greedy_shifts {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0) :
    ∀ (m : ℕ) (v : Fin (m + 2) → ZMod N),
      ∃ u : Fin (m + 2) → ZMod N,
        u 0 = 1 ∧ u 1 = 0 ∧
        N ^ m * (uncovered ω (mkForms u v)).card ≤
          N * ∏ i ∈ Finset.range m, (N - 6 * (i + 2))
  | 0, _ => by
      refine ⟨![1, 0], by simp, by simp, ?_⟩
      simp only [pow_zero, one_mul, Finset.range_zero, Finset.prod_empty, mul_one]
      calc (uncovered ω (mkForms ![1, 0] _)).card
          ≤ (Finset.univ : Finset (ZMod N)).card := Finset.card_le_univ _
        _ = N := by rw [Finset.card_univ, ZMod.card]
  | m + 1, v => by
      let v_prev : Fin (m + 2) → ZMod N := fun j => v j.castSucc
      obtain ⟨u_prev, hu0, hu1, hprev⟩ := exists_greedy_shifts hω h2 h3 m v_prev
      obtain ⟨u_new, hstep⟩ :=
        exists_greedy_shift hω h2 h3 (mkForms u_prev v_prev) (v (Fin.last (m + 2)))
      let u : Fin (m + 3) → ZMod N := Fin.snoc u_prev u_new
      have hmk : mkForms u v = Fin.snoc (mkForms u_prev v_prev) ⟨u_new, v (Fin.last (m + 2))⟩ := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [mkForms, u, Fin.snoc_last]
        · intro i; simp [mkForms, u, v_prev, Fin.snoc_castSucc]
      refine ⟨u, ?_, ?_, ?_⟩
      · simpa [u, Fin.snoc_castSucc] using hu0
      · have h1 : (1 : Fin (m + 3)) = (1 : Fin (m + 2)).castSucc := by ext; simp
        change Fin.snoc (α := fun _ => ZMod N) u_prev u_new (1 : Fin (m + 3)) = 0
        rw [h1, Fin.snoc_castSucc]
        exact hu1
      · rw [hmk, Finset.prod_range_succ]
        calc N ^ (m + 1) * (uncovered ω (Fin.snoc (mkForms u_prev v_prev)
                ⟨u_new, v (Fin.last (m + 2))⟩)).card
            = N ^ m * (N * (uncovered ω (Fin.snoc (mkForms u_prev v_prev)
                ⟨u_new, v (Fin.last (m + 2))⟩)).card) := by rw [pow_succ]; ring
          _ ≤ N ^ m * ((N - 6 * (m + 2)) * (uncovered ω (mkForms u_prev v_prev)).card) :=
              Nat.mul_le_mul_left _ hstep
          _ = (N - 6 * (m + 2)) * (N ^ m * (uncovered ω (mkForms u_prev v_prev)).card) := by ring
          _ ≤ (N - 6 * (m + 2)) * (N * ∏ i ∈ Finset.range m, (N - 6 * (i + 2))) :=
              Nat.mul_le_mul_left _ hprev
          _ = N * ((∏ i ∈ Finset.range m, (N - 6 * (i + 2))) * (N - 6 * (m + 2))) := by ring

/-- First index in `Fin n` satisfying Boolean predicate `p`. -/
def findFin : ∀ {n : ℕ}, (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | m + 1, p =>
      match findFin (fun i : Fin m => p i.castSucc) with
      | some i => some i.castSucc
      | none => if p (Fin.last m) then some (Fin.last m) else none

theorem findFin_some : ∀ {n : ℕ} {p : Fin n → Bool} {i : Fin n},
    findFin p = some i → p i = true
  | 0, _, i, _ => Fin.elim0 i
  | m + 1, p, i, h => by
      dsimp only [findFin] at h
      cases hrec : findFin (fun j : Fin m => p j.castSucc) with
      | some j =>
        simp only [hrec] at h
        cases h
        exact findFin_some (n := m) (p := fun j => p j.castSucc) hrec
      | none =>
        simp only [hrec] at h
        split_ifs at h with hlast
        cases h
        exact hlast

theorem findFin_none : ∀ {n : ℕ} {p : Fin n → Bool},
    findFin p = none → ∀ i : Fin n, p i = false
  | 0, _, _, i => Fin.elim0 i
  | m + 1, p, h, i => by
      dsimp only [findFin] at h
      cases hrec : findFin (fun j : Fin m => p j.castSucc) with
      | some j => simp only [hrec] at h; cases h
      | none =>
        simp only [hrec] at h
        have hlast : p (Fin.last m) = false := by
          cases hp : p (Fin.last m)
          · rfl
          · simp [hp] at h
        refine Fin.lastCases hlast (fun j => findFin_none hrec j) i

/-- Find a colliding pair `(j, g)` in a `GLVObs k` observation, if any exists. -/
def findHit {k : ℕ} (obs : GLVObs k) : Option (Fin k × Fin 6) :=
  match findFin (fun j : Fin k => (findFin (fun g : Fin 6 => obs.hits j g)).isSome) with
  | none => none
  | some j =>
      match findFin (fun g : Fin 6 => obs.hits j g) with
      | none => none
      | some g => some (j, g)

theorem findHit_some {k : ℕ} {obs : GLVObs k} {j : Fin k} {g : Fin 6}
    (h : findHit obs = some (j, g)) : obs.hits j g = true := by
  dsimp only [findHit] at h
  cases hj : findFin (fun j' : Fin k => (findFin (fun g' : Fin 6 => obs.hits j' g')).isSome) with
  | none => simp only [hj] at h; cases h
  | some j₀ =>
    simp only [hj] at h
    cases hg : findFin (fun g' : Fin 6 => obs.hits j₀ g') with
    | none => simp only [hg] at h; cases h
    | some g₀ =>
      simp only [hg] at h
      cases h
      exact findFin_some hg

theorem findHit_none {k : ℕ} {obs : GLVObs k} (h : findHit obs = none) :
    ∀ (j : Fin k) (g : Fin 6), obs.hits j g = false := by
  dsimp only [findHit] at h
  cases hj : findFin (fun j' : Fin k => (findFin (fun g' : Fin 6 => obs.hits j' g')).isSome) with
  | none =>
    intro j g
    have hnone := findFin_none hj j
    cases hg : findFin (fun g' : Fin 6 => obs.hits j g') with
    | none => exact findFin_none hg g
    | some g₀ => simp [hg] at hnone
  | some j₀ =>
    have hsome := findFin_some hj
    simp only [hj] at h
    cases hg : findFin (fun g' : Fin 6 => obs.hits j₀ g') with
    | none => simp [hg] at hsome
    | some g₀ => simp only [hg] at h; cases h

/-- Constructive GLV birthday decision tree: submits queries `forms 2, ..., forms (q + 1)`
and recovers `x` algebraically upon the very first `0`-hit or `G₆`-orbit collision. -/
def buildGLVTree {N q : ℕ} [Fact N.Prime] (ω : ZMod N)
    (forms : Fin (q + 2) → AffineForm1 N) :
    ∀ (k rem : ℕ), k + rem = q + 2 → 2 ≤ k → Option (ZMod N) →
      GLVTree N (ZMod N) k rem
  | _, 0, _, _, found => .done (found.getD 0)
  | k, rem + 1, hkr, hk2, found =>
      let fk := forms ⟨k, by omega⟩
      let coeffs : Fin k → ZMod N := fun j => if j.val = 1 then fk.coeff else 0
      .step fk.const coeffs fun obs =>
        let found' : Option (ZMod N) :=
          match found with
          | some y => some y
          | none =>
            if obs.isZero then
              some (-fk.const / fk.coeff)
            else
              match findHit obs with
              | some (j, g) =>
                  let fj := forms ⟨j.val, by omega⟩
                  let ωg := glvElem ω g
                  some ((ωg * fj.const - fk.const) / (fk.coeff - ωg * fj.coeff))
              | none => none
        buildGLVTree ω forms (k + 1) rem (by omega) (by omega) found'

/-- Constructive `q`-query `GLVGenericAdv` built from `q + 2` affine forms `forms`. -/
def buildGLVAdv {N q : ℕ} [Fact N.Prime] (ω : ZMod N)
    (forms : Fin (q + 2) → AffineForm1 N) : GLVGenericAdv N q where
  tree obs₀ :=
    let initFound : Option (ZMod N) :=
      if obs₀.isZero then some 0
      else
        match findFin (fun g : Fin 6 => obs₀.hits 0 g) with
        | some g => some (glvElem ω g)
        | none => none
    buildGLVTree ω forms 2 q (by omega) (le_refl 2) initFound

private theorem run_buildGLVTree_eq {N q : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0)
    (forms : Fin (q + 2) → AffineForm1 N)
    (hform1 : forms 1 = AffineForm1.var)
    (hnonzero : ∀ a : Fin (q + 2), 0 < a.val → (forms a).coeff ≠ 0)
    (hdistinct : ∀ a b : Fin (q + 2), a < b → ∀ g : Fin 6,
      (forms b).coeff ≠ glvElem ω g * (forms a).coeff)
    (x : ZMod N) (hx_cov : x ∉ uncovered ω forms) :
    ∀ (rem k : ℕ) (hkr : k + rem = q + 2) (hk2 : 2 ≤ k) (found : Option (ZMod N)),
      (∀ y, found = some y → y = x) →
      (found = none →
        (∀ j : Fin k, (forms ⟨j.val, by omega⟩).eval x ≠ 0) ∧
        (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ∀ g : Fin 6,
          (forms ⟨j₁.val, by omega⟩).eval x ≠
            glvElem ω g * (forms ⟨j₂.val, by omega⟩).eval x)) →
      (buildGLVTree ω forms k rem hkr hk2 found).run (glvElem ω)
        (fun j : Fin k => (forms ⟨j.val, by omega⟩).eval x) = x
  | 0, k, hkr, _, found, hsound, hcomp => by
      cases found with
      | some y => exact hsound y rfl
      | none =>
        exfalso
        apply hx_cov
        rw [mem_uncovered]
        rcases hcomp rfl with ⟨h1, h2⟩
        have hk_eq : k = q + 2 := by omega
        subst hk_eq
        exact ⟨fun j => h1 j, fun j₁ j₂ hne g => h2 j₁ j₂ hne g⟩
  | rem + 1, k, hkr, hk2, found, hsound, hcomp => by
      unfold buildGLVTree
      simp only [OrbitTree.run]
      let fk := forms ⟨k, by omega⟩
      let vals : Fin k → ZMod N := fun j => (forms ⟨j.val, by omega⟩).eval x
      have hv_eq : fk.const + ∑ j : Fin k, (if j.val = 1 then fk.coeff else 0) * vals j =
          fk.eval x := by
        have hsum : ∑ j : Fin k, (if j.val = 1 then fk.coeff else 0) * vals j =
            fk.coeff * vals ⟨1, by omega⟩ := by
          rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin k)]
          · simp
          · intro b _ hb
            have hne : b.val ≠ 1 := fun h => hb (Fin.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum]
        have hval1 : vals ⟨1, by omega⟩ = x := by
          change (forms ⟨1, by omega⟩).eval x = x
          have h1 : (⟨1, by omega⟩ : Fin (q + 2)) = 1 := by ext; simp
          rw [h1, hform1, AffineForm1.eval_var]
        rw [hval1]; rfl
      rw [hv_eq]
      have hsnoc : Fin.snoc vals (fk.eval x) =
          fun j : Fin (k + 1) => (forms ⟨j.val, by omega⟩).eval x := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.snoc_last, fk]
        · intro i; simp [Fin.snoc_castSucc, vals]
      rw [hsnoc]
      set obs := orbitObs (glvElem ω) vals (fk.eval x)
      apply run_buildGLVTree_eq hω forms hform1 hnonzero hdistinct x hx_cov rem (k + 1)
        (by omega) (by omega) _
      · -- Soundness of next `found`
        intro y hy
        cases hfd : found with
        | some z =>
          simp only [hfd] at hy; cases hy
          exact hsound y hfd
        | none =>
          simp only [hfd] at hy
          by_cases hz : obs.isZero = true
          · simp only [hz, ↓reduceIte] at hy
            cases hy
            have hev0 : fk.eval x = 0 := of_decide_eq_true hz
            have hcoeff : fk.coeff ≠ 0 := hnonzero ⟨k, by omega⟩ (by dsimp; omega)
            have hmul : fk.coeff * x = -fk.const := by
              unfold AffineForm1.eval at hev0
              linear_combination hev0
            rw [div_eq_iff hcoeff]
            linear_combination -hmul
          · simp only [hz] at hy
            cases hhit : findHit obs with
            | none => simp only [hhit] at hy; cases hy
            | some p =>
              rcases p with ⟨j, g⟩
              simp only [hhit] at hy
              cases hy
              have hhit_true : obs.hits j g = true := findHit_some hhit
              have hcol : fk.eval x = glvElem ω g * (forms ⟨j.val, by omega⟩).eval x :=
                of_decide_eq_true hhit_true
              have hlt : (⟨j.val, by omega⟩ : Fin (q + 2)) < ⟨k, by omega⟩ := j.isLt
              have hden : fk.coeff - glvElem ω g * (forms ⟨j.val, by omega⟩).coeff ≠ 0 :=
                sub_ne_zero.mpr (hdistinct ⟨j.val, by omega⟩ ⟨k, by omega⟩ hlt g)
              have hmul : (fk.coeff - glvElem ω g * (forms ⟨j.val, by omega⟩).coeff) * x =
                  glvElem ω g * (forms ⟨j.val, by omega⟩).const - fk.const := by
                unfold AffineForm1.eval at hcol
                linear_combination hcol
              rw [div_eq_iff hden]
              linear_combination -hmul
      · -- Completeness of next `found`
        intro hnone
        cases hfd : found with
        | some z => simp only [hfd] at hnone; cases hnone
        | none =>
          simp only [hfd] at hnone
          have hz_false : obs.isZero = false := by
            cases hz : obs.isZero
            · rfl
            · simp only [hz, ↓reduceIte] at hnone; cases hnone
          simp only [hz_false, Bool.false_eq_true, ↓reduceIte] at hnone
          have hhit_none : findHit obs = none := by
            cases hhit : findHit obs
            · rfl
            · simp only [hhit] at hnone; cases hnone
          have hfk_ne0 : fk.eval x ≠ 0 := of_decide_eq_false hz_false
          have hno_hit : ∀ (j : Fin k) (g : Fin 6), fk.eval x ≠ glvElem ω g * vals j :=
            fun j g => of_decide_eq_false (findHit_none hhit_none j g)
          rcases hcomp hfd with ⟨h1, h2⟩
          constructor
          · intro j
            refine Fin.lastCases hfk_ne0 (fun i => h1 i) j
          · intro j₁ j₂
            refine Fin.lastCases ?_ ?_ j₁
            · refine Fin.lastCases (fun h _ => absurd rfl h) (fun i _ g => hno_hit i g) j₂
            · intro i₁
              refine Fin.lastCases ?_ ?_ j₂
              · intro _ g heq
                change vals i₁ = glvElem ω g * fk.eval x at heq
                have hinv : fk.eval x = glvElem ω (glvInv g) * vals i₁ := by
                  calc fk.eval x = 1 * fk.eval x := (one_mul _).symm
                    _ = (glvElem ω (glvInv g) * glvElem ω g) * fk.eval x := by
                        rw [glvElem_inv_mul hω]
                    _ = glvElem ω (glvInv g) * (glvElem ω g * fk.eval x) := mul_assoc _ _ _
                    _ = glvElem ω (glvInv g) * vals i₁ := by rw [← heq]
                exact hno_hit i₁ (glvInv g) hinv
              · intro i₂ hne' g
                exact h2 i₁ i₂ (fun h => hne' (congrArg Fin.castSucc h)) g

/-- Every secret `x ∉ uncovered ω forms` is solved exactly by `buildGLVAdv ω forms`. -/
theorem buildGLVAdv_solves_covered {N q : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0)
    (forms : Fin (q + 2) → AffineForm1 N)
    (hform0 : forms 0 = AffineForm1.one)
    (hform1 : forms 1 = AffineForm1.var)
    (hnonzero : ∀ a : Fin (q + 2), 0 < a.val → (forms a).coeff ≠ 0)
    (hdistinct : ∀ a b : Fin (q + 2), a < b → ∀ g : Fin 6,
      (forms b).coeff ≠ glvElem ω g * (forms a).coeff)
    (x : ZMod N) (hx_cov : x ∉ uncovered ω forms) :
    (buildGLVAdv ω forms).run (glvElem ω) x = x := by
  unfold OrbitGenericAdv.run buildGLVAdv
  dsimp only
  have hvals : (![1, x] : Fin 2 → ZMod N) = fun j : Fin 2 => (forms ⟨j.val, by omega⟩).eval x := by
    funext j
    fin_cases j
    · change (1 : ZMod N) = (forms 0).eval x; rw [hform0, AffineForm1.eval_one]
    · change x = (forms 1).eval x; rw [hform1, AffineForm1.eval_var]
  rw [hvals]
  set obs₀ := orbitObs (glvElem ω) ![1] x
  let initFound : Option (ZMod N) :=
    if obs₀.isZero then some 0
    else
      match findFin (fun g : Fin 6 => obs₀.hits 0 g) with
      | some g => some (glvElem ω g)
      | none => none
  apply run_buildGLVTree_eq hω forms hform1 hnonzero hdistinct x hx_cov q 2 (by omega)
    (le_refl 2) initFound
  · intro y hy
    dsimp only [initFound] at hy
    by_cases hz : obs₀.isZero = true
    · simp only [hz, ↓reduceIte] at hy
      cases hy
      exact (of_decide_eq_true hz).symm
    · simp only [hz] at hy
      cases hg : findFin (fun g : Fin 6 => obs₀.hits 0 g) with
      | none => simp only [hg] at hy; cases hy
      | some g =>
        simp only [hg] at hy
        cases hy
        have hhit : obs₀.hits 0 g = true := findFin_some hg
        have heq : x = glvElem ω g * 1 := of_decide_eq_true hhit
        simpa using heq.symm
  · intro hnone
    dsimp only [initFound] at hnone
    have hz_false : obs₀.isZero = false := by
      cases hz : obs₀.isZero
      · rfl
      · simp only [hz, ↓reduceIte] at hnone; cases hnone
    simp only [hz_false, Bool.false_eq_true, ↓reduceIte] at hnone
    have hg_none : findFin (fun g : Fin 6 => obs₀.hits 0 g) = none := by
      cases hg : findFin (fun g : Fin 6 => obs₀.hits 0 g)
      · rfl
      · simp only [hg] at hnone; cases hnone
    have hx_ne0 : x ≠ 0 := of_decide_eq_false hz_false
    have hx_ne_glv : ∀ g : Fin 6, x ≠ glvElem ω g * 1 :=
      fun g => of_decide_eq_false (findFin_none hg_none g)
    constructor
    · intro j
      fin_cases j
      · change (forms 0).eval x ≠ 0; rw [hform0, AffineForm1.eval_one]; exact one_ne_zero
      · change (forms 1).eval x ≠ 0; rw [hform1, AffineForm1.eval_var]; exact hx_ne0
    · intro j₁ j₂ hne g
      fin_cases j₁ <;> fin_cases j₂
      · exact absurd rfl hne
      · change (forms 0).eval x ≠ glvElem ω g * (forms 1).eval x
        rw [hform0, hform1, AffineForm1.eval_one, AffineForm1.eval_var]
        intro heq
        have hinv : x = glvElem ω (glvInv g) * 1 := by
          calc x = 1 * x := (one_mul _).symm
            _ = (glvElem ω (glvInv g) * glvElem ω g) * x := by rw [glvElem_inv_mul hω]
            _ = glvElem ω (glvInv g) * (glvElem ω g * x) := mul_assoc _ _ _
            _ = glvElem ω (glvInv g) * 1 := by rw [← heq]
        exact hx_ne_glv (glvInv g) hinv
      · change (forms 1).eval x ≠ glvElem ω g * (forms 0).eval x
        rw [hform0, hform1, AffineForm1.eval_one, AffineForm1.eval_var]
        exact hx_ne_glv g
      · exact absurd rfl hne

/-! ### Pure-`ℕ` Quadratic Product Expansion for the Birthday Coverage Threshold -/

/-- First elementary symmetric sum `∑_{i < m} d i`. -/
def symSum1 (d : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, d i

/-- Second elementary symmetric sum `∑_{i < m} d i * (∑_{j < i} d j)`. -/
def symSum2 (d : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, d i * symSum1 d i

/-- Exact pure-`ℕ` quadratic lower bound on `∏_{i < m} (N + d i)`:
`N^(m+2) + S1 * N^(m+1) + S2 * N^m ≤ N^2 * ∏_{i < m} (N + d i)`. -/
theorem prod_add_quadratic_lower (N : ℕ) (d : ℕ → ℕ) (m : ℕ) :
    N ^ (m + 2) + symSum1 d m * N ^ (m + 1) + symSum2 d m * N ^ m ≤
      N ^ 2 * ∏ i ∈ Finset.range m, (N + d i) := by
  induction m with
  | zero => simp [symSum1, symSum2]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc]
    have hS1 : symSum1 d (m + 1) = symSum1 d m + d m := Finset.sum_range_succ d m
    have hS2 : symSum2 d (m + 1) = symSum2 d m + d m * symSum1 d m :=
      Finset.sum_range_succ (fun i => d i * symSum1 d i) m
    rw [hS1, hS2]
    have hmul := Nat.mul_le_mul_right (N + d m) ih
    have hexpand :
        (N ^ (m + 2) + symSum1 d m * N ^ (m + 1) + symSum2 d m * N ^ m) * (N + d m) =
        (N ^ (m + 3) + (symSum1 d m + d m) * N ^ (m + 2) +
          (symSum2 d m + d m * symSum1 d m) * N ^ (m + 1)) +
        d m * symSum2 d m * N ^ m := by
      rw [pow_succ N (m + 2), pow_succ N (m + 1), pow_succ N m]
      ring
    exact le_trans (Nat.le_add_right _ _) (hexpand ▸ hmul)

/-- Exact pure-`ℕ` Newton identity: `2 * S2 + ∑ d_i^2 = S1^2`. -/
theorem two_mul_symSum2_add_sum_sq (d : ℕ → ℕ) (m : ℕ) :
    2 * symSum2 d m + ∑ i ∈ Finset.range m, (d i) ^ 2 = (symSum1 d m) ^ 2 := by
  induction m with
  | zero => simp [symSum1, symSum2]
  | succ m ih =>
    have hS1 : symSum1 d (m + 1) = symSum1 d m + d m := Finset.sum_range_succ d m
    have hS2 : symSum2 d (m + 1) = symSum2 d m + d m * symSum1 d m :=
      Finset.sum_range_succ (fun i => d i * symSum1 d i) m
    rw [hS1, hS2, Finset.sum_range_succ]
    linarith [ih]

/-- Pure-`ℕ` product pairing: `(∏ (N - d_i)) * (∏ (N + d_i)) ≤ N^(2m)` whenever `d_i ≤ N`. -/
theorem prod_sub_mul_prod_add_le (N : ℕ) (d : ℕ → ℕ) (m : ℕ)
    (hd : ∀ i < m, d i ≤ N) :
    (∏ i ∈ Finset.range m, (N - d i)) * (∏ i ∈ Finset.range m, (N + d i)) ≤ N ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hprev := ih (fun i hi => hd i (Nat.lt_succ_of_lt hi))
    have hdm : d m ≤ N := hd m (Nat.lt_succ_self m)
    have hpair : (N - d m) * (N + d m) ≤ N ^ 2 := by
      have hsq : (N - d m) * (N + d m) + (d m) ^ 2 = N ^ 2 := by
        zify [hdm]
        ring
      omega
    calc ((∏ i ∈ Finset.range m, (N - d i)) * (N - d m)) *
            ((∏ i ∈ Finset.range m, (N + d i)) * (N + d m))
        = ((∏ i ∈ Finset.range m, (N - d i)) * (∏ i ∈ Finset.range m, (N + d i))) *
            ((N - d m) * (N + d m)) := by ring
      _ ≤ N ^ (2 * m) * N ^ 2 := Nat.mul_le_mul hprev hpair
      _ = N ^ (2 * (m + 1)) := by rw [← pow_add, Nat.mul_succ]

/-- Closed form `∑_{i < q} 6 * (i + 2) = 3 * q * (q + 3)`. -/
theorem symSum1_glv_eq (q : ℕ) :
    symSum1 (fun i => 6 * (i + 2)) q = 3 * q * (q + 3) := by
  induction q with
  | zero => simp [symSum1]
  | succ q ih =>
    unfold symSum1 at ih ⊢
    rw [Finset.sum_range_succ, ih]
    ring

/-- Closed form `∑_{i < q} (6 * (i + 2)) ^ 2 = 6 * q * (2 * q^2 + 9 * q + 13)`. -/
theorem sum_sq_glv_eq (q : ℕ) :
    ∑ i ∈ Finset.range q, (6 * (i + 2)) ^ 2 = 6 * q * (2 * q ^ 2 + 9 * q + 13) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- **General Constructive GLV Birthday Upper Bound:**
For any prime `N` with order-6 GLV multiplier `ω`, whenever `q + 1 ≤ (N - 1) / 6` and the
pure-`ℕ` quadratic birthday condition holds, there exists an explicit `q`-query
`GLVGenericAdv N q` solving at least half of all `N` discrete-log instances (`N ≤ 2 * glvWinCount`). -/
theorem exists_glv_birthday_adv {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : ZMod N) ≠ 0) (h3 : (3 : ZMod N) ≠ 0)
    (q : ℕ) (hq : q + 1 ≤ (N - 1) / 6)
    (hquad : 2 * N ^ 2 + 6 * q * (2 * q ^ 2 + 9 * q + 13) ≤
      2 * (3 * q * (q + 3)) * N + (3 * q * (q + 3)) ^ 2) :
    ∃ A : GLVGenericAdv N q, N ≤ 2 * glvWinCount ω A := by
  obtain ⟨v, hv0, hv1, hv_ne0, hv_dist⟩ := exists_distinct_orbit_coeffs hω h2 h3 q hq
  obtain ⟨u, hu0, hu1, hunc⟩ := exists_greedy_shifts hω h2 h3 q v
  let forms := mkForms u v
  have hform0 : forms 0 = AffineForm1.one := by
    simp only [forms, mkForms, AffineForm1.one, hu0, hv0]
  have hform1 : forms 1 = AffineForm1.var := by
    simp only [forms, mkForms, AffineForm1.var, hu1, hv1]
  let A : GLVGenericAdv N q := buildGLVAdv ω forms
  refine ⟨A, ?_⟩
  -- Step 1: Every covered secret is won by `A`, so `N ≤ glvWinCount ω A + |uncovered|`.
  have hwin_add : N ≤ glvWinCount ω A + (uncovered ω forms).card := by
    have hunion : (Finset.univ : Finset (ZMod N)) ⊆
        (Finset.univ.filter fun x : ZMod N => A.run (glvElem ω) x = x) ∪ uncovered ω forms := by
      intro x _
      rw [Finset.mem_union, Finset.mem_filter]
      by_cases hcov : x ∈ uncovered ω forms
      · exact Or.inr hcov
      · exact Or.inl ⟨Finset.mem_univ x,
          buildGLVAdv_solves_covered hω forms hform0 hform1 hv_ne0 hv_dist x hcov⟩
    calc N = (Finset.univ : Finset (ZMod N)).card := by rw [Finset.card_univ, ZMod.card]
      _ ≤ ((Finset.univ.filter fun x : ZMod N => A.run (glvElem ω) x = x) ∪
            uncovered ω forms).card := Finset.card_le_card hunion
      _ ≤ glvWinCount ω A + (uncovered ω forms).card := Finset.card_union_le _ _
  -- Step 2: Prove `2 * N^q ≤ ∏_{i < q} (N + 6 * (i + 2))` via the quadratic expansion.
  let d : ℕ → ℕ := fun i => 6 * (i + 2)
  have hN_pos : 0 < N := (Fact.out : N.Prime).pos
  have hS1 : symSum1 d q = 3 * q * (q + 3) := symSum1_glv_eq q
  have hQ2 : ∑ i ∈ Finset.range q, (d i) ^ 2 = 6 * q * (2 * q ^ 2 + 9 * q + 13) :=
    sum_sq_glv_eq q
  have hNewton := two_mul_symSum2_add_sum_sq d q
  rw [hS1, hQ2] at hNewton
  have hS_ineq : 2 * N ^ 2 ≤ 2 * symSum1 d q * N + 2 * symSum2 d q := by
    rw [hS1]; omega
  have hprod_ge : 2 * N ^ q ≤ ∏ i ∈ Finset.range q, (N + d i) := by
    have h4 : (2 * N ^ 2) * (2 * N ^ q) ≤ (2 * N ^ 2) * ∏ i ∈ Finset.range q, (N + d i) := by
      have hquad_prod := prod_add_quadratic_lower N d q
      have hmul_Nq := Nat.mul_le_mul_right (N ^ q) hS_ineq
      calc (2 * N ^ 2) * (2 * N ^ q)
          = 2 * N ^ (q + 2) + (2 * N ^ 2) * N ^ q := by
              rw [pow_add]; ring
        _ ≤ 2 * N ^ (q + 2) + (2 * symSum1 d q * N + 2 * symSum2 d q) * N ^ q :=
              Nat.add_le_add_left hmul_Nq _
        _ = 2 * (N ^ (q + 2) + symSum1 d q * N ^ (q + 1) + symSum2 d q * N ^ q) := by
              rw [pow_succ N q]; ring
        _ ≤ 2 * (N ^ 2 * ∏ i ∈ Finset.range q, (N + d i)) :=
              Nat.mul_le_mul_left 2 hquad_prod
        _ = (2 * N ^ 2) * ∏ i ∈ Finset.range q, (N + d i) := by ring
    exact Nat.le_of_mul_le_mul_left h4 (by positivity)
  -- Step 3: Pair `∏ (N - d_i)` with `∏ (N + d_i)` to prove `2 * |uncovered| ≤ N`.
  have hd_le : ∀ i < q, d i ≤ N := by
    intro i hi
    dsimp only [d]
    have h6 : 6 * ((N - 1) / 6) ≤ N - 1 := Nat.mul_div_le (N - 1) 6
    omega
  have hpair := prod_sub_mul_prod_add_le N d q hd_le
  have h2R_le : 2 * (uncovered ω forms).card ≤ N := by
    have hscaled : N ^ (2 * q) * (2 * (uncovered ω forms).card) ≤ N ^ (2 * q) * N := by
      calc N ^ (2 * q) * (2 * (uncovered ω forms).card)
          = (2 * N ^ q) * (N ^ q * (uncovered ω forms).card) := by
              rw [two_mul, pow_add]; ring
        _ ≤ (2 * N ^ q) * (N * ∏ i ∈ Finset.range q, (N - d i)) :=
              Nat.mul_le_mul_left _ hunc
        _ = N * ((∏ i ∈ Finset.range q, (N - d i)) * (2 * N ^ q)) := by ring
        _ ≤ N * ((∏ i ∈ Finset.range q, (N - d i)) * (∏ i ∈ Finset.range q, (N + d i))) :=
              Nat.mul_le_mul_left N (Nat.mul_le_mul_left _ hprod_ge)
        _ ≤ N * N ^ (2 * q) := Nat.mul_le_mul_left N hpair
        _ = N ^ (2 * q) * N := mul_comm _ _
    exact Nat.le_of_mul_le_mul_left hscaled (pow_pos hN_pos (2 * q))
  omega

end ConstructiveUpperBound

/-- Concrete constructive GLV-GGM half-probability upper threshold for Bitcoin's `secp256k1`:
`168092923146955461698626567510112012325 ≈ 1.210 × glvHalfLowerThreshold`. -/
def glvHalfUpperThreshold : ℕ := 168092923146955461698626567510112012325

/-- **Constructive GLV-Equivariant Generic Group Upper Bound on Bitcoin's `secp256k1`:**
There exists an explicit `glvHalfUpperThreshold`-query GLV-equivariant generic adversary
solving at least half of all `secp256k1` ECDLP instances (`2 * glvWinCount ≥ n`). -/
theorem secp256k1_glv_ggm_upper_bound :
    ∃ A : GLVGenericAdv n glvHalfUpperThreshold,
      n ≤ 2 * glvWinCount (lam : ZMod n) A := by
  apply exists_glv_birthday_adv lam_sq_add_lam_add_one two_ne_zero_zmod_n three_ne_zero_zmod_n
  · decide
  · decide

/-! ## Part 4: Headline Vise, Tightness, and Strict Separation from Non-GLV Floor -/

/-- **Headline Theorem 1 — Exact Order-6 GLV Automorphism Structure on `secp256k1`:**
Bundles the cyclotomic identities, order-6 unit subgroup, free orbit action partitioning
`(ZMod n) \ {0}` into `glvOrbitCount = (n - 1) / 6` orbits of size `6`, and global agreement
between scalar multiplication `λ • P` and the affine curve map `φ(x, y) = (β·x, y)` on all
points of `Secp256k1.Subgroup`. -/
theorem secp256k1_glv_order_six :
    (lam : ZMod n) ^ 2 + (lam : ZMod n) + 1 = 0 ∧
    (lam : ZMod n) ^ 3 = 1 ∧
    Fintype.card (glvSubgroup lam_sq_add_lam_add_one) = 6 ∧
    (∀ x : ZMod n, x ≠ 0 → (glvOrbit (lam : ZMod n) x).card = 6) ∧
    (glvOrbits (lam : ZMod n)).card = glvOrbitCount ∧
    6 * glvOrbitCount = n - 1 ∧
    (∀ P : Secp256k1.Subgroup, (glvEndo P).1 = phiPoint P.1) :=
  ⟨lam_sq_add_lam_add_one,
   lam_cubed,
   card_secp256k1_glvSubgroup,
   fun _ hx => card_glvOrbit lam_sq_add_lam_add_one two_ne_zero_zmod_n three_ne_zero_zmod_n hx,
   card_secp256k1_glvOrbits,
   six_mul_glvOrbitCount,
   glvEndo_eq_phiPoint⟩

/-- **Headline Theorem 2 — Tight Two-Sided GLV Vise (`≤ 2×`, and in fact `≤ 1.22×`):**
The constructive upper bound `glvHalfUpperThreshold` sits within a factor of `1.22` (and well
within a factor of `2`) of the exact lower bound `glvHalfLowerThreshold`. -/
theorem secp256k1_glv_vise_tight_factor_two :
    glvHalfUpperThreshold ≤ 2 * glvHalfLowerThreshold + 2 := by decide

theorem secp256k1_glv_vise_tight_122 :
    glvHalfLowerThreshold < glvHalfUpperThreshold ∧
    100 * glvHalfUpperThreshold ≤ 122 * glvHalfLowerThreshold := by decide

/-- **Headline Theorem 3 — GLV Strictly Beats the Non-GLV Generic Group Floor (by `> 2×`):**
The constructive GLV-equivariant upper bound `glvHalfUpperThreshold ≈ 1.681 × 10^38` strictly
pierces `genericHalfThreshold ≈ 3.403 × 10^38` — by more than a factor of 2! -/
theorem secp256k1_glv_strictly_beats_non_glv_floor :
    glvHalfUpperThreshold < genericHalfThreshold := by decide

theorem secp256k1_glv_beats_non_glv_by_factor_two :
    2 * glvHalfUpperThreshold < genericHalfThreshold := by decide

/-- **Complete Two-Sided GLV-Equivariant Generic Group Model Vise & Separation Theorem:**
Simultaneously establishes on Bitcoin's `secp256k1`:
1. Every adaptive GLV-equivariant generic adversary with `Pr ≥ 1/2` needs
   `q ≥ glvHalfLowerThreshold ≈ 1.389 × 10^38 > 2^126`.
2. There exists an explicit GLV-equivariant generic adversary with `Pr ≥ 1/2` using only
   `q = glvHalfUpperThreshold ≈ 1.681 × 10^38` queries (`≤ 1.22×` the lower bound).
3. In the identical query model without GLV equivalence, every adversary with `Pr ≥ 1/2`
   requires `q ≥ genericHalfThreshold ≈ 3.403 × 10^38 > 2 * glvHalfUpperThreshold`. -/
theorem secp256k1_glv_two_sided_vise :
    (∀ q (A : GLVGenericAdv n q), n ≤ 2 * glvWinCount (lam : ZMod n) A →
      glvHalfLowerThreshold ≤ q) ∧
    (∃ A : GLVGenericAdv n glvHalfUpperThreshold, n ≤ 2 * glvWinCount (lam : ZMod n) A) ∧
    (∀ q (A : PlainGenericAdv n q), n ≤ 2 * plainWinCount A →
      genericHalfThreshold ≤ q) ∧
    (2 ^ 126 < glvHalfLowerThreshold ∧
      glvHalfLowerThreshold < glvHalfUpperThreshold ∧
      100 * glvHalfUpperThreshold ≤ 122 * glvHalfLowerThreshold ∧
      2 * glvHalfUpperThreshold < genericHalfThreshold) :=
  ⟨secp256k1_glv_ggm_lower_bound,
   secp256k1_glv_ggm_upper_bound,
   secp256k1_plain_ggm_lower_bound,
   ⟨glvHalfLowerThreshold_gt_2pow126,
    secp256k1_glv_vise_tight_122.1,
    secp256k1_glv_vise_tight_122.2,
    secp256k1_glv_beats_non_glv_by_factor_two⟩⟩

end Secp384k1Fortress.GLVGenericVise
