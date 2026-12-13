module

public import RhoFloor.Secp256k1
public import RhoFloor.GLVGenericVise
public import RhoFloor.SubmodularEntropyFloor
public import RhoFloor.RandomSelfRedCircuit
public import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# The Equivariant Cut Law and GLV 3-Output Circuit Coupling on Bitcoin's `secp256k1`

This module formalizes the surviving revised **Sketch 02** (`sketches/02-equivariant-cut-law.md`
and Section 2 of `sketches/eraser-results.md`) as a 100% pure-symbolic Lean 4 development over
Bitcoin's prime-order elliptic curve `secp256k1`, `SubmodularEntropyFloor`, and `Cslib` De Morgan
fan-in-2 Boolean circuits (`BoolCircuit`):

1. **Section 1 — Subgroup-Free Homomorphic Cut Obstruction (Prime-Order vs. Smooth-Order):**
   * Formalizes exact additive and multiplicative homomorphic wire cuts (`IsAddHomCut`,
     `IsMulHomCut`) and constructs the explicit additive isomorphism
     `secpScalarAddEquiv : ZMod Secp256k1.n ≃+ Secp256k1.Subgroup`.
   * Proves the **Prime-Order Simplicity Dichotomy**
     (`prime_order_homomorphic_cut_trivial_or_injective` and its multiplicative-codomain twin):
     for any prime `n`, every group homomorphism `φ : ZMod n →+ H` is either identically zero or
     injective (`n ≤ Fintype.card H`). Hence no non-trivial homomorphic cut of width `r` bits
     (`2 ^ r < n`) can exist, and its additive mutual information `I(φ(a+b); φ(a), φ(b))` vanishes.
   * Proves the **Smooth-Order Contrast (Pohlig–Hellman Witness)**
     (`smooth_order_admits_small_homomorphic_cut`): whenever `q ∣ m` with `1 < q < m`, the
     canonical quotient `ZMod m →+ ZMod q` is a surjective non-constant homomorphic cut of image
     size `q < m`, exact fiber size `m / q`, zero additive prediction defect, and exact Shannon
     mutual information `I(φ(a + b); φ(a), φ(b)) = log₂ q` bits (`1` bit for `q = 2`,
     `log₂ 3 ≈ 1.58496` bits for `q = 3`).
   * Instantiates directly on Bitcoin's `secp256k1`
     (`secp256k1_no_nontrivial_homomorphic_cut_lt_256_bits`): since `Secp256k1.n` is prime and
     `2 ^ 255 < Secp256k1.n`, no non-trivial exact homomorphic cut of width `≤ 255` bits exists
     on `Secp256k1.Subgroup`.

2. **Section 2 — Quantitative Approximate-Homomorphism / Equivariance-Defect Lower Bounds:**
   * Defines the **equivariance defect** `equivDefect h g := card {(a, b) | h (a + b) ≠ g (h a) (h b)}`
     for an arbitrary map `h : G → Y` and arbitrary binary combiner `g : Y → Y → Y` (with no
     a priori group structure on `Y` or `g`).
   * Proves the **Zero-Defect Collapse Theorem** (`zero_defect_cut_forces_subgroup_or_constant`):
     if `equivDefect h g = 0`, then `{d | h d = h 0}` is a genuine `AddSubgroup` whose cosets are
     the exact fibers of `h`; consequently, on prime `ZMod n`, every zero-defect cut is either
     constant (`|Y| = 1` when surjective) or injective (bijective with `|Y| = n` when surjective).
   * Proves the **Quantitative Stability / Almost-Homomorphism Floor**
     (`approx_homomorphic_cut_defect_floor`) via Cauchy–Davenport (`ZMod.cauchy_davenport`) and
     fiber-overlap counting: for every prime `n ≥ 3`, every non-constant `h : ZMod n → Y`, and
     every combiner `g : Y → Y → Y`, `n ≤ Fintype.card Y * (equivDefect h g + 1)` (forcing
     `1 ≤ equivDefect h g` whenever `Fintype.card Y < n`, and `2^(255 - r) - 1` violations for
     `r`-bit cuts on `secp256k1`).
   * Proves the **Sharp Boolean Equivariance-Defect Floor** (`bool_equivDefect_floor`): for every
     prime `n ≥ 3` and every non-constant Boolean observable `h : ZMod n → Bool` with fiber sizes
     `a` and `n - a`, `n + min a (n - a) - 2 ≤ equivDefect h g` (hence `n - 1 ≤ equivDefect h g`,
     attained tightly by `fun x => decide (x = 0)`, and `(3n - 5) / 2` for balanced bits).
   * Proves the **Odd-Function Triple-Sum Cancellation Identity**
     (`odd_function_triple_sum_zero` over `ℝ` and `ℤ`, plus `lsb_sign_triple_sum_cancellation`):
     every odd function `f (-x) = -f x` has `∑ x, ∑ y, f x * f y * f (x + y) = 0`, explaining
     algebraically why odd bits such as `LSB(D(P))` hit `0.00000` leading-order additive mutual
     information in `sketches/eraser-results.md`.

3. **Section 3 — Exact `secp256k1` GLV Endomorphism Algebra & 3-Output `Cslib` Circuit Coupling:**
   * Packages the verified `secp256k1` GLV primitive cube roots `β ∈ 𝔽_p` and `λ ∈ 𝔽_n`
     (`β³ = 1, β ≠ 1, β² + β + 1 = 0` and `λ³ = 1, λ ≠ 1, λ² + λ + 1 = 0`).
   * Proves `secp256k1_subgroup_x_ne_zero` (every non-identity point of `Secp256k1.Subgroup` has
     `x ≠ 0`), the **GLV Fixed-`y` Triple Orbit Partition** (`glv_orbit_fixed_y_partition` and
     `secp256k1_glv_triple_orbit_partition`), and the **GLV Scalar Sum & Parity Identity**
     (`secp256k1_glv_scalar_sum_in_n_or_2n`, `secp256k1_glv_triple_lsb_exact_balance`): for every
     nonzero `k : ZMod n`, `k.val + (λk).val + (λ²k).val ∈ {n, 2n}` and negation flips `n ↔ 2n`,
     forcing exact zero parity bias `(n - 1) / 2` vs. `(n - 1) / 2`.
   * Proves the constructive **GLV 3-Output `Cslib` Circuit Coupling Theorem**
     (`secp256k1_glv_triple_circuit_from_single_bit`): multiplying `x` by `β` (or `β²`) mod `p`
     while wiring the infinity flag and `y`-coordinate untouched at 0 gates compiles any
     `C : BoolCircuit 513 1` computing a single-bit predicate `f(P)` into a `BoolCircuit 513 3`
     computing `P ↦ ![f(P), f(φ(P)), f(φ²(P))]` of size `≤ 3 * C.size + glvTripleOverhead`, with
     explicit `glvTripleOverhead = 8,537,088 < 2 ^ 24`.

4. **Section 4 — Honest Scope & Non-Naturality Note:**
   * Respecting the Eraser-Test revision in `sketches/eraser-results.md`, Sections 1–2 yield an
     unconditional width floor against **equivariant / homomorphic-cut** computation
     (`equivariant_cut_circuit_width_floor`: any zero-defect cut factoring a non-constant function
     on `secp256k1` requires `≥ 256` bits, cleanly separating prime-order curves from smooth
     Pohlig–Hellman curves).
   * General non-equivariant Boolean circuits are *not* forced to keep internal wires equivariant:
     `nonequivariant_zero_gate_witness` formally exhibits that the 0-gate identity wiring circuit
     `BoolCircuit 256 256` computes the exact homomorphism `id : ZMod Secp256k1.n → ZMod Secp256k1.n`
     while its individual 1-bit wires suffer `≥ Secp256k1.n - 1 > 2 ^ 255` equivariance defects.
   * Section 3's constructive GLV 3-output circuit reduction stands independently as an exact
     amplifier ready to lift future multi-output circuit lower bounds back to single-bit ECDLP
     predicates.
-/

@[expose] public section

namespace RhoFloor.EquivariantCutFloor

open Finset
open scoped BigOperators Pointwise
open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.GLVGenericVise
open RhoFloor.SubmodularEntropyFloor
open RhoFloor.RandomSelfRedCircuit

/-! ## Section 1 — Subgroup-Free Homomorphic Cut Obstruction (Prime-Order vs. Smooth-Order) -/

/-- Exact additive homomorphic wire cut: `h (a + b) = h a + h b` for all `a, b`. -/
def IsAddHomCut {G H : Type*} [Add G] [Add H] (h : G → H) : Prop :=
  ∀ a b : G, h (a + b) = h a + h b

/-- Exact additive-to-multiplicative homomorphic wire cut: `h (a + b) = h a * h b` for all `a, b`. -/
def IsMulHomCut {G H : Type*} [Add G] [Mul H] (h : G → H) : Prop :=
  ∀ a b : G, h (a + b) = h a * h b

/-- Explicit additive homomorphism `ZMod Secp256k1.n →+ Secp256k1.Subgroup` (`x ↦ x • gen`). -/
noncomputable def secpScalarAddHom : ZMod Secp256k1.n →+ Secp256k1.Subgroup where
  toFun x := x • Secp256k1.gen
  map_zero' := zero_smul _ _
  map_add' a b := add_smul a b Secp256k1.gen

/-- Explicit additive group isomorphism `ZMod Secp256k1.n ≃+ Secp256k1.Subgroup` (`x ↦ x • gen`). -/
noncomputable def secpScalarAddEquiv : ZMod Secp256k1.n ≃+ Secp256k1.Subgroup :=
  AddEquiv.ofBijective secpScalarAddHom Secp256k1.smul_gen_bijective

theorem secpScalarAddEquiv_apply (x : ZMod Secp256k1.n) :
    secpScalarAddEquiv x = x • Secp256k1.gen := rfl

/-- Helper: every `AddGroup` homomorphism out of `ZMod n` preserves `ZMod`-scalar `nsmul` on `1`. -/
private theorem zmod_nsmul_one {n : ℕ} [NeZero n] (x : ZMod n) :
    x.val • (1 : ZMod n) = x := by
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- Helper: for any `c, d : ZMod n`, `c.val • d = c * d`. -/
private theorem zmod_nsmul_eq_mul {n : ℕ} [NeZero n] (c d : ZMod n) :
    c.val • d = c * d := by
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- **Prime-Order Simplicity Dichotomy (`prime_order_homomorphic_cut_trivial_or_injective`):**
For any prime `n` and any additive group homomorphism `φ : ZMod n →+ H`, either `φ` is
completely constant (`∀ x, φ x = 0`) or `φ` is injective. -/
theorem prime_order_homomorphic_cut_trivial_or_injective
    {n : ℕ} (hn : Nat.Prime n) {H : Type*} [AddGroup H] (φ : ZMod n →+ H) :
    (∀ x : ZMod n, φ x = 0) ∨ Function.Injective φ := by
  have : Fact n.Prime := ⟨hn⟩
  by_cases h1 : φ 1 = 0
  · left
    intro x
    rw [← zmod_nsmul_one x, map_nsmul, h1, smul_zero]
  · right
    intro a b hab
    have hsub : φ (a - b) = 0 := by
      rw [map_sub, hab, sub_self]
    by_contra hne
    have hd : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hmul : (a - b)⁻¹.val • (a - b) = (1 : ZMod n) := by
      rw [zmod_nsmul_eq_mul, inv_mul_cancel₀ hd]
    have hzero : φ 1 = 0 := by
      rw [← hmul, map_nsmul, hsub, smul_zero]
    exact h1 hzero

/-- Finite-codomain cardinality dichotomy for additive homomorphic cuts on prime `ZMod n`. -/
theorem prime_order_homomorphic_cut_trivial_or_card_ge
    {n : ℕ} (hn : Nat.Prime n) {H : Type*} [AddGroup H] [Fintype H] (φ : ZMod n →+ H) :
    (∀ x : ZMod n, φ x = 0) ∨ n ≤ Fintype.card H := by
  have : Fact n.Prime := ⟨hn⟩
  rcases prime_order_homomorphic_cut_trivial_or_injective hn φ with htriv | hinj
  · exact Or.inl htriv
  · right
    simpa only [ZMod.card] using Fintype.card_le_of_injective φ hinj

/-- Width-obstruction form: on prime `ZMod n`, any homomorphic cut into a group of size `< n`
(in particular any `r`-bit cut with `2 ^ r < n`) is identically zero. -/
theorem prime_order_no_nontrivial_homomorphic_cut_of_card_lt
    {n : ℕ} (hn : Nat.Prime n) {H : Type*} [AddGroup H] [Fintype H]
    (hcard : Fintype.card H < n) (φ : ZMod n →+ H) :
    ∀ x : ZMod n, φ x = 0 := by
  rcases prime_order_homomorphic_cut_trivial_or_card_ge hn φ with htriv | hge
  · exact htriv
  · exact absurd hge (not_le.mpr hcard)

/-- Raw-function version for `IsAddHomCut h` (`h (a + b) = h a + h b`). -/
theorem prime_order_addHomCut_trivial_or_injective
    {n : ℕ} (hn : Nat.Prime n) {H : Type*} [AddGroup H] {h : ZMod n → H}
    (hh : IsAddHomCut h) :
    (∀ x : ZMod n, h x = 0) ∨ Function.Injective h := by
  have h0 : h 0 = 0 := by
    have h00 : h 0 = h 0 + h 0 := by simpa only [add_zero] using hh 0 0
    exact add_left_cancel (h00.symm.trans (add_zero (h 0)).symm)
  let φ : ZMod n →+ H := ⟨⟨h, h0⟩, hh⟩
  exact prime_order_homomorphic_cut_trivial_or_injective hn φ

/-- Multiplicative-codomain dichotomy: for any prime `n` and any group homomorphism
`φ : Multiplicative (ZMod n) →* H`, either `φ` is identically `1` or `φ` is injective. -/
theorem prime_order_mul_homomorphic_cut_trivial_or_injective
    {n : ℕ} (hn : Nat.Prime n) {H : Type*} [Group H]
    (φ : Multiplicative (ZMod n) →* H) :
    (∀ x : Multiplicative (ZMod n), φ x = 1) ∨ Function.Injective φ := by
  let ψ : ZMod n →+ Additive H :=
    { toFun := fun x => Additive.ofMul (φ (Multiplicative.ofAdd x))
      map_zero' := by
        change Additive.ofMul (φ 1) = Additive.ofMul 1
        rw [map_one]
      map_add' := fun a b => by
        change Additive.ofMul (φ (Multiplicative.ofAdd a * Multiplicative.ofAdd b)) =
          Additive.ofMul (φ (Multiplicative.ofAdd a) * φ (Multiplicative.ofAdd b))
        rw [map_mul] }
  rcases prime_order_homomorphic_cut_trivial_or_injective hn ψ with htriv | hinj
  · left
    intro x
    exact htriv (Multiplicative.toAdd x)
  · right
    intro a b hab
    have hψ : ψ (Multiplicative.toAdd a) = ψ (Multiplicative.toAdd b) := by
      change Additive.ofMul (φ a) = Additive.ofMul (φ b)
      rw [hab]
    exact hinj hψ

/-- Raw-function version for `IsMulHomCut h` (`h (a + b) = h a * h b`). -/
theorem prime_order_mulHomCut_trivial_or_injective
    {n : ℕ} (hn : Nat.Prime n) {H : Type*} [Group H] {h : ZMod n → H}
    (hh : IsMulHomCut h) :
    (∀ x : ZMod n, h x = 1) ∨ Function.Injective h := by
  have h0 : h 0 = 1 := by
    have h00 : h 0 = h 0 * h 0 := by simpa only [add_zero] using hh 0 0
    exact mul_left_cancel (h00.symm.trans (mul_one (h 0)).symm)
  let φ : Multiplicative (ZMod n) →* H :=
    { toFun := fun x => h (Multiplicative.toAdd x)
      map_one' := h0
      map_mul' := fun a b => hh (Multiplicative.toAdd a) (Multiplicative.toAdd b) }
  rcases prime_order_mul_homomorphic_cut_trivial_or_injective hn φ with htriv | hinj
  · exact Or.inl fun x => htriv (Multiplicative.ofAdd x)
  · right
    intro a b hab
    have h' : Multiplicative.ofAdd a = Multiplicative.ofAdd b := hinj hab
    exact h'

/-! ### Entropy and Mutual-Information Helpers for Additive Cuts -/

/-- Helper: Shannon entropy of a constant random variable is `0`. -/
theorem H_const_eq_zero {Ω α : Type*} [Fintype Ω] [Fintype α]
    (μ : FinDist Ω) (c : α) :
    H μ (fun _ : Ω => c) = 0 := by
  classical
  unfold H shannonEntropy
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hxc : x = c
  · subst hxc
    have hp : (μ.map (fun _ : Ω => x)).p x = 1 := by
      simp [FinDist.map, μ.sum_eq_one]
    simp [hp, entTerm]
  · have hp : (μ.map (fun _ : Ω => c)).p x = 0 := by
      simp [FinDist.map, Ne.symm hxc]
    simp [hp, entTerm]

/-- Helper: mutual information with a constant target variable is `0`. -/
theorem mutualInfo_const_left_eq_zero {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : FinDist Ω) (c : α) (Y : Ω → β) :
    mutualInfo μ (fun _ : Ω => c) Y = 0 := by
  have hge : 0 ≤ mutualInfo μ (fun _ : Ω => c) Y := mutualInfo_nonneg μ _ Y
  have hle : mutualInfo μ (fun _ : Ω => c) Y ≤ 0 := by
    unfold mutualInfo
    rw [H_const_eq_zero]
    linarith [condEntropy_nonneg μ (fun _ : Ω => c) Y]
  exact le_antisymm hle hge

/-- Helper: deterministic functional dependence `X = f ∘ Y` gives zero conditional entropy
`H(X | Y) = 0` and exact mutual information `I(X; Y) = H(X)`. -/
theorem condEntropy_comp_self_eq_zero {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : FinDist Ω) (Y : Ω → β) (f : β → α) :
    condEntropy μ (f ∘ Y) Y = 0 := by
  have h1 : H μ (fun w => ((f ∘ Y) w, Y w)) ≤ H μ Y := by
    simpa [Function.comp_def] using entropy_processing μ Y (fun y => (f y, y))
  have h2 : H μ Y ≤ H μ (fun w => ((f ∘ Y) w, Y w)) := by
    simpa [Function.comp_def] using
      entropy_processing μ (fun w => ((f ∘ Y) w, Y w)) Prod.snd
  unfold condEntropy
  rw [le_antisymm h1 h2, sub_self]

/-- Helper: deterministic functional dependence `X = f ∘ Y` gives `I(X; Y) = H(X)`. -/
theorem mutualInfo_comp_self_eq_H {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : FinDist Ω) (Y : Ω → β) (f : β → α) :
    mutualInfo μ (f ∘ Y) Y = H μ (f ∘ Y) := by
  unfold mutualInfo
  rw [condEntropy_comp_self_eq_zero, sub_zero]

/-- Helper: two `FinDist`s with pointwise equal mass functions have equal Shannon entropy. -/
private theorem shannonEntropy_congr {α : Type*} [Fintype α] {μ ν : FinDist α}
    (h : ∀ x, μ.p x = ν.p x) : shannonEntropy μ = shannonEntropy ν := by
  unfold shannonEntropy
  exact Finset.sum_congr rfl fun x _ => by rw [h x]

/-- On a prime-order group `ZMod n`, every homomorphic cut into a group of size `< n` carries
exactly `0` bits of additive mutual information `I(φ(a + b); φ(a), φ(b))`. -/
theorem prime_order_small_homomorphic_cut_mutualInfo_zero
    {n : ℕ} (hn : Nat.Prime n) {H : Type*} [AddGroup H] [Fintype H]
    (hcard : Fintype.card H < n) (φ : ZMod n →+ H) :
    haveI : NeZero n := ⟨hn.ne_zero⟩
    mutualInfo (uniform (ZMod n × ZMod n))
      (fun ab => φ (ab.1 + ab.2)) (fun ab => (φ ab.1, φ ab.2)) = 0 := by
  have : NeZero n := ⟨hn.ne_zero⟩
  have htriv := prime_order_no_nontrivial_homomorphic_cut_of_card_lt hn hcard φ
  have hfun : (fun ab : ZMod n × ZMod n => φ (ab.1 + ab.2)) = fun _ => (0 : H) := by
    funext ab
    exact htriv (ab.1 + ab.2)
  rw [hfun]
  exact mutualInfo_const_left_eq_zero _ 0 _

/-! ### Smooth-Order Contrast (Pohlig–Hellman Witness) -/

/-- Exact fiber cardinality of the canonical quotient homomorphism `ZMod.castHom hqm : ZMod m →+ ZMod q`. -/
theorem smooth_quotient_fiber_card {m q : ℕ} (hqm : q ∣ m) (hq0 : 0 < q) (hm0 : 0 < m)
    (y : ZMod q) :
    haveI : NeZero m := ⟨hm0.ne'⟩
    haveI : NeZero q := ⟨hq0.ne'⟩
    (Finset.univ.filter fun x : ZMod m => ZMod.castHom hqm (ZMod q) x = y).card = m / q := by
  have : NeZero m := ⟨hm0.ne'⟩
  have : NeZero q := ⟨hq0.ne'⟩
  have hmul_eq : m / q * q = m := Nat.div_mul_cancel hqm
  symm
  rw [← Finset.card_range (m / q)]
  refine Finset.card_bij (fun t _ => ((y.val + t * q : ℕ) : ZMod m)) ?_ ?_ ?_
  · intro t _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self,
      mul_zero, add_zero]
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_range] at ht₁ ht₂
    have hy : y.val < q := ZMod.val_lt y
    have hlt₁ : y.val + t₁ * q < m := by
      have h1 : (t₁ + 1) * q ≤ m / q * q := Nat.mul_le_mul_right q ht₁
      rw [Nat.add_mul, one_mul, hmul_eq] at h1
      omega
    have hlt₂ : y.val + t₂ * q < m := by
      have h2 : (t₂ + 1) * q ≤ m / q * q := Nat.mul_le_mul_right q ht₂
      rw [Nat.add_mul, one_mul, hmul_eq] at h2
      omega
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    have hmul : t₁ * q = t₂ * q := by omega
    exact Nat.eq_of_mul_eq_mul_right hq0 hmul
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hmod : x.val % q = y.val := by
      have hcast : ((x.val : ℕ) : ZMod q) = y := by
        have h1 : ZMod.castHom hqm (ZMod q) (x.val : ZMod m) = y := by
          rw [ZMod.natCast_zmod_val]; exact hx
        rwa [map_natCast] at h1
      rw [← hcast, ZMod.val_natCast]
    refine ⟨x.val / q, Finset.mem_range.mpr ?_, ?_⟩
    · have hxlt : x.val < m := ZMod.val_lt x
      exact (Nat.div_lt_iff_lt_mul hq0).mpr (by rw [hmul_eq]; exact hxlt)
    · have hdiv : y.val + x.val / q * q = x.val := by
        rw [← hmod, Nat.mul_comm]
        exact Nat.mod_add_div x.val q
      rw [hdiv, ZMod.natCast_zmod_val]

/-- **Smooth-Order Contrast (Pohlig–Hellman Witness, `smooth_order_admits_small_homomorphic_cut`):**
Whenever `q ∣ m` with `1 < q < m`, there exists an explicit surjective, non-constant homomorphic
cut `φ : ZMod m →+ ZMod q` of image size `q < m`, exact fiber size `m / q`, exact zero-error
additive predictability `φ (a + b) = φ a + φ b`, and exact Shannon mutual information
`I(φ(a + b); φ(a), φ(b)) = log₂ q` bits (`> 0`). -/
theorem smooth_order_admits_small_homomorphic_cut {m q : ℕ}
    (hqm : q ∣ m) (hq1 : 1 < q) (hqlt : q < m) :
    haveI : NeZero m := ⟨by omega⟩
    haveI : NeZero q := ⟨by omega⟩
    ∃ φ : ZMod m →+ ZMod q,
      Function.Surjective φ ∧
      (∃ x : ZMod m, φ x ≠ 0) ∧
      Fintype.card (ZMod q) = q ∧
      (∀ a b : ZMod m, φ (a + b) = φ a + φ b) ∧
      (∀ y : ZMod q, (Finset.univ.filter fun x : ZMod m => φ x = y).card = m / q) ∧
      mutualInfo (uniform (ZMod m × ZMod m))
        (fun ab => φ (ab.1 + ab.2)) (fun ab => (φ ab.1, φ ab.2)) = Real.logb 2 q ∧
      0 < Real.logb 2 q := by
  have hq0 : 0 < q := by omega
  have hm0 : 0 < m := by omega
  have : NeZero m := ⟨hm0.ne'⟩
  have : NeZero q := ⟨hq0.ne'⟩
  let φ : ZMod m →+ ZMod q := (ZMod.castHom hqm (ZMod q)).toAddMonoidHom
  refine ⟨φ, ?_, ?_, ZMod.card q, fun a b => φ.map_add a b, ?_, ?_, ?_⟩
  · intro y
    refine ⟨(y.val : ZMod m), ?_⟩
    change ZMod.castHom hqm (ZMod q) (y.val : ZMod m) = y
    rw [map_natCast, ZMod.natCast_zmod_val]
  · refine ⟨1, ?_⟩
    change ZMod.castHom hqm (ZMod q) 1 ≠ 0
    rw [map_one]
    intro h10
    have hdvd : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp (by simpa using h10)
    have hle : q ≤ 1 := Nat.le_of_dvd (by decide) hdvd
    omega
  · intro y
    exact smooth_quotient_fiber_card hqm hq0 hm0 y
  · let μ := uniform (ZMod m × ZMod m)
    let X : ZMod m × ZMod m → ZMod q := fun ab => φ (ab.1 + ab.2)
    let Y : ZMod m × ZMod m → ZMod q × ZMod q := fun ab => (φ ab.1, φ ab.2)
    have hXcomp : X = (fun uv : ZMod q × ZMod q => uv.1 + uv.2) ∘ Y := by
      funext ab
      exact φ.map_add ab.1 ab.2
    have hmi : mutualInfo μ X Y = H μ X := by
      rw [hXcomp]
      exact mutualInfo_comp_self_eq_H μ Y (fun uv => uv.1 + uv.2)
    rw [hmi]
    have hmap_p : ∀ y : ZMod q, (μ.map X).p y = (uniform (ZMod q)).p y := by
      intro y
      classical
      simp only [FinDist.map, μ, uniform, Finset.sum_const, nsmul_eq_mul,
        Fintype.card_prod, ZMod.card]
      have hcard_filt :
          (Finset.univ.filter fun w : ZMod m × ZMod m => X w = y).card = m * (m / q) := by
        have hfib := smooth_quotient_fiber_card hqm hq0 hm0 y
        have hcard_prod :
            ((Finset.univ : Finset (ZMod m)) ×ˢ
              (Finset.univ.filter fun x : ZMod m => ZMod.castHom hqm (ZMod q) x = y)).card =
            m * (m / q) := by
          rw [Finset.card_product, Finset.card_univ, ZMod.card, hfib]
        rw [← hcard_prod]
        refine Finset.card_bij (fun ab _ => (ab.1, ab.1 + ab.2)) ?_ ?_ ?_
        · intro ab hab
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, X] at hab
          simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
          exact hab
        · intro ab₁ _ ab₂ _ heq
          rcases Prod.mk.inj heq with ⟨h1', h2'⟩
          ext
          · exact h1'
          · rw [h1'] at h2'; exact add_left_cancel h2'
        · intro az haz
          simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at haz
          refine ⟨(az.1, az.2 - az.1), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, X, add_sub_cancel]
            exact haz
          · ext
            · rfl
            · simp
      rw [Finset.filter_congr_decidable] at hcard_filt ⊢
      rw [hcard_filt]
      have hmq_cast : ((m / q : ℕ) : ℝ) * (q : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hqm
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
      push_cast
      field_simp [hm_ne, hq_ne]
      linarith
    unfold H
    rw [shannonEntropy_congr hmap_p, shannonEntropy_uniform_eq_log2, ZMod.card]
  · exact Real.logb_pos (by norm_num) (by exact_mod_cast hq1)

/-! ### Instantiation on Bitcoin's `secp256k1` -/

theorem secp256k1_two_pow_255_lt_n : 2 ^ 255 < Secp256k1.n := by decide

/-- **Bitcoin `secp256k1` Prime-Order Homomorphic Cut Obstruction
(`secp256k1_no_nontrivial_homomorphic_cut_lt_256_bits`):**
Because `Secp256k1.n` is prime and `2 ^ 255 < Secp256k1.n`, **no** non-trivial exact homomorphic
wire cut of width `r ≤ 255` bits (into any finite additive group `H` with `|H| ≤ 2 ^ r`) can
exist on `Secp256k1.Subgroup` (or on `ZMod Secp256k1.n`), and its additive mutual information is
identically `0`. -/
theorem secp256k1_no_nontrivial_homomorphic_cut_lt_256_bits
    {r : ℕ} (hr : r ≤ 255) {H : Type*} [AddGroup H] [Fintype H]
    (hcard : Fintype.card H ≤ 2 ^ r) (φ : Secp256k1.Subgroup →+ H) :
    (∀ P : Secp256k1.Subgroup, φ P = 0) ∧
      mutualInfo (uniform (Secp256k1.Subgroup × Secp256k1.Subgroup))
        (fun PQ => φ (PQ.1 + PQ.2)) (fun PQ => (φ PQ.1, φ PQ.2)) = 0 := by
  have hlt : Fintype.card H < Secp256k1.n :=
    lt_of_le_of_lt (hcard.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hr))
      secp256k1_two_pow_255_lt_n
  let ψ : ZMod Secp256k1.n →+ H := φ.comp secpScalarAddEquiv.toAddMonoidHom
  have hψ : ∀ x : ZMod Secp256k1.n, ψ x = 0 :=
    prime_order_no_nontrivial_homomorphic_cut_of_card_lt Secp256k1.n_prime hlt ψ
  have hφ : ∀ P : Secp256k1.Subgroup, φ P = 0 := by
    intro P
    obtain ⟨x, rfl⟩ := secpScalarAddEquiv.surjective P
    exact hψ x
  refine ⟨hφ, ?_⟩
  have hfun : (fun PQ : Secp256k1.Subgroup × Secp256k1.Subgroup => φ (PQ.1 + PQ.2)) =
      fun _ => (0 : H) := funext fun PQ => hφ (PQ.1 + PQ.2)
  rw [hfun]
  exact mutualInfo_const_left_eq_zero _ 0 _

/-! ## Section 2 — Quantitative Approximate-Homomorphism / Equivariance-Defect Lower Bounds -/

/-- **Equivariance Defect** of an arbitrary map `h : G → Y` with respect to an arbitrary binary
combiner `g : Y → Y → Y`: the number of additive pairs `(a, b) ∈ G × G` on which `g (h a) (h b)`
fails to predict `h (a + b)`. -/
def equivDefect {G Y : Type*} [Fintype G] [Add G] [DecidableEq Y]
    (h : G → Y) (g : Y → Y → Y) : ℕ :=
  (Finset.univ.filter fun p : G × G => h (p.1 + p.2) ≠ g (h p.1) (h p.2)).card

theorem equivDefect_eq_zero_iff {G Y : Type*} [Fintype G] [Add G] [DecidableEq Y]
    (h : G → Y) (g : Y → Y → Y) :
    equivDefect h g = 0 ↔ ∀ a b : G, h (a + b) = g (h a) (h b) := by
  unfold equivDefect
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h0 a b
    by_contra hne
    exact h0 (Finset.mem_univ (a, b)) hne
  · intro h0 p _
    exact not_not.mpr (h0 p.1 p.2)

/-- Zero-defect kernel subgroup: when `h (a + b) = g (h a) (h b)` everywhere on an `AddGroup G`,
the fiber `{d : G | h d = h 0}` is automatically a genuine `AddSubgroup G` — without assuming `g`
is a group operation a priori! -/
def zeroDefectKernel {G Y : Type*} [AddGroup G] {h : G → Y} {g : Y → Y → Y}
    (hpred : ∀ a b : G, h (a + b) = g (h a) (h b)) : AddSubgroup G where
  carrier := {d : G | h d = h 0}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    change h (x + y) = h 0
    rw [hpred x y, hx, hy, ← hpred 0 0, zero_add]
  neg_mem' := by
    intro x hx
    change h (-x) = h 0
    calc h (-x) = h (0 + -x) := by rw [zero_add]
      _ = g (h 0) (h (-x)) := hpred 0 (-x)
      _ = g (h x) (h (-x)) := by rw [hx]
      _ = h (x + -x) := (hpred x (-x)).symm
      _ = h 0 := by rw [add_neg_cancel]

/-- Exact coset-fiber characterization for any zero-defect cut `h : G → Y`:
`h a = h b ↔ a - b ∈ zeroDefectKernel hpred`. -/
theorem zeroDefect_fiber_iff_sub_mem {G Y : Type*} [AddGroup G] {h : G → Y} {g : Y → Y → Y}
    (hpred : ∀ a b : G, h (a + b) = g (h a) (h b)) (a b : G) :
    h a = h b ↔ a - b ∈ zeroDefectKernel hpred := by
  change h a = h b ↔ h (a - b) = h 0
  constructor
  · intro hab
    calc h (a - b) = h (a + -b) := by rw [sub_eq_add_neg]
      _ = g (h a) (h (-b)) := hpred a (-b)
      _ = g (h b) (h (-b)) := by rw [hab]
      _ = h (b + -b) := (hpred b (-b)).symm
      _ = h 0 := by rw [add_neg_cancel]
  · intro hsub
    calc h a = h ((a - b) + b) := by rw [sub_add_cancel]
      _ = g (h (a - b)) (h b) := hpred (a - b) b
      _ = g (h 0) (h b) := by rw [hsub]
      _ = h (0 + b) := (hpred 0 b).symm
      _ = h b := by rw [zero_add]

/-- Every additive subgroup of prime-order `ZMod n` is either `⊥` or `⊤`. -/
theorem addSubgroup_prime_zmod_eq_bot_or_top {n : ℕ} (hn : Nat.Prime n)
    (K : AddSubgroup (ZMod n)) :
    K = ⊥ ∨ K = ⊤ := by
  have : Fact n.Prime := ⟨hn⟩
  by_cases hex : ∃ d ∈ K, d ≠ 0
  · right
    rcases hex with ⟨d, hdK, hd0⟩
    rw [eq_top_iff]
    intro x _
    have hsmul : (x * d⁻¹).val • d = x := by
      rw [zmod_nsmul_eq_mul, mul_assoc, inv_mul_cancel₀ hd0, mul_one]
    rw [← hsmul]
    exact K.nsmul_mem hdK (x * d⁻¹).val
  · left
    rw [eq_bot_iff]
    intro d hdK
    by_contra hd0
    exact hex ⟨d, hdK, hd0⟩

/-- **Zero-Defect Collapse Theorem (`zero_defect_cut_forces_subgroup_or_constant`):**
1. For any `n > 0` and any `h : ZMod n → Y` with `equivDefect h g = 0`, there is an additive
   subgroup `K : AddSubgroup (ZMod n)` whose exact cosets are the fibers of `h`
   (`∀ a b, h a = h b ↔ a - b ∈ K`).
2. When `n` is **prime**, every zero-defect cut `h : ZMod n → Y` is either **constant**
   (`∀ x, h x = h 0`, forcing `Fintype.card Y = 1` if `h` is surjective) or **injective**
   (forcing `Function.Bijective h` and `Fintype.card Y = n` if `h` is surjective). -/
theorem zero_defect_cut_forces_subgroup_or_constant
    {n : ℕ} (hn : Nat.Prime n) {Y : Type*} [DecidableEq Y]
    (h : ZMod n → Y) (g : Y → Y → Y)
    (hdef : haveI : NeZero n := ⟨hn.ne_zero⟩; equivDefect h g = 0) :
    (∃ K : AddSubgroup (ZMod n), ∀ a b : ZMod n, h a = h b ↔ a - b ∈ K) ∧
      ((∀ x : ZMod n, h x = h 0) ∨ Function.Injective h) ∧
      (Function.Surjective h →
        ((∀ y₁ y₂ : Y, y₁ = y₂) ∨ Function.Bijective h)) := by
  have : NeZero n := ⟨hn.ne_zero⟩
  have hpred : ∀ a b : ZMod n, h (a + b) = g (h a) (h b) :=
    (equivDefect_eq_zero_iff h g).mp hdef
  let K := zeroDefectKernel hpred
  have hcoset : ∀ a b : ZMod n, h a = h b ↔ a - b ∈ K :=
    zeroDefect_fiber_iff_sub_mem hpred
  have hdich : (∀ x : ZMod n, h x = h 0) ∨ Function.Injective h := by
    rcases addSubgroup_prime_zmod_eq_bot_or_top hn K with hbot | htop
    · right
      intro a b hab
      have hmem : a - b ∈ (⊥ : AddSubgroup (ZMod n)) := hbot ▸ (hcoset a b).mp hab
      exact sub_eq_zero.mp (AddSubgroup.mem_bot.mp hmem)
    · left
      intro x
      exact (hcoset x 0).mpr (htop ▸ trivial)
  refine ⟨⟨K, hcoset⟩, hdich, fun hsurj => ?_⟩
  rcases hdich with hconst | hinj
  · left
    intro y₁ y₂
    obtain ⟨x₁, rfl⟩ := hsurj y₁
    obtain ⟨x₂, rfl⟩ := hsurj y₂
    rw [hconst x₁, hconst x₂]
  · exact Or.inr ⟨hinj, hsurj⟩

/-- Surjective finite-codomain corollary: on prime `ZMod n`, a surjective zero-defect cut
`h : ZMod n → Y` must satisfy `Fintype.card Y = 1 ∨ Fintype.card Y = n`. -/
theorem zero_defect_surjective_card_one_or_n
    {n : ℕ} (hn : Nat.Prime n) {Y : Type*} [Fintype Y] [DecidableEq Y]
    (h : ZMod n → Y) (g : Y → Y → Y) (hsurj : Function.Surjective h)
    (hdef : haveI : NeZero n := ⟨hn.ne_zero⟩; equivDefect h g = 0) :
    Fintype.card Y = 1 ∨ Fintype.card Y = n := by
  have : NeZero n := ⟨hn.ne_zero⟩
  rcases (zero_defect_cut_forces_subgroup_or_constant hn h g hdef).2.2 hsurj with hsub | hbij
  · left
    have huniv : (Finset.univ : Finset Y) = {h 0} := by
      ext y; simp [hsub y (h 0)]
    rw [← Finset.card_univ, huniv, Finset.card_singleton]
  · right
    rw [← Fintype.card_of_bijective hbij, ZMod.card]

/-! ### Quantitative Stability / Almost-Homomorphism Floor on Prime `ZMod n` -/

/-- Helper: Cauchy–Davenport lower bound on a single fiber `F = h⁻¹(y₀)` against `F₁ = h⁻¹(g y₀ y₀)`. -/
private theorem equivDefect_ge_cauchy_davenport_fiber
    {n : ℕ} (hn : Nat.Prime n) {Y : Type*} [DecidableEq Y]
    (h : ZMod n → Y) (g : Y → Y → Y) (y₀ : Y)
    (hFne : haveI : NeZero n := ⟨hn.ne_zero⟩
      (Finset.univ.filter fun x : ZMod n => h x = y₀).Nonempty) :
    haveI : NeZero n := ⟨hn.ne_zero⟩
    min n (2 * (Finset.univ.filter fun x : ZMod n => h x = y₀).card - 1) -
      (Finset.univ.filter fun x : ZMod n => h x = g y₀ y₀).card ≤ equivDefect h g := by
  have : NeZero n := ⟨hn.ne_zero⟩
  classical
  let F : Finset (ZMod n) := Finset.univ.filter fun x => h x = y₀
  let F₁ : Finset (ZMod n) := Finset.univ.filter fun x => h x = g y₀ y₀
  have hCD : min n (F.card + F.card - 1) ≤ (F + F).card :=
    ZMod.cauchy_davenport hn hFne hFne
  have hsdiff : (F + F).card - F₁.card ≤ ((F + F) \ F₁).card :=
    Finset.le_card_sdiff F₁ (F + F)
  have hpick : ∀ z ∈ (F + F) \ F₁, ∃ x ∈ F, ∃ y ∈ F, x + y = z := by
    intro z hz
    exact Finset.mem_add.mp (Finset.mem_sdiff.mp hz).1
  let rep : ZMod n → ZMod n × ZMod n := fun z =>
    if hz : z ∈ (F + F) \ F₁ then
      let x := Classical.choose (hpick z hz)
      let y := Classical.choose (Classical.choose_spec (hpick z hz)).2
      (x, y)
    else (0, 0)
  have hrep_spec : ∀ z (hz : z ∈ (F + F) \ F₁),
      (rep z).1 ∈ F ∧ (rep z).2 ∈ F ∧ (rep z).1 + (rep z).2 = z := by
    intro z hz
    simp only [rep, hz, ↓reduceDIte]
    have hx := Classical.choose_spec (hpick z hz)
    have hy := Classical.choose_spec hx.2
    exact ⟨hx.1, hy.1, hy.2⟩
  have hinj_card : ((F + F) \ F₁).card ≤ equivDefect h g := by
    unfold equivDefect
    refine Finset.card_le_card_of_injOn rep ?_ ?_
    · intro z hz
      rw [Finset.mem_coe] at hz ⊢
      have ⟨hxF, hyF, hsum⟩ := hrep_spec z hz
      have hznot : z ∉ F₁ := (Finset.mem_sdiff.mp hz).2
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hxF hyF
      simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hznot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsum, hxF, hyF]
      exact hznot
    · intro z₁ hz₁ z₂ hz₂ heq
      rw [Finset.mem_coe] at hz₁ hz₂
      have h1 := (hrep_spec z₁ hz₁).2.2
      have h2 := (hrep_spec z₂ hz₂).2.2
      rw [← h1, ← h2, heq]
  have h2F : 2 * F.card = F.card + F.card := two_mul F.card
  rw [h2F]
  exact le_trans (Nat.sub_le_sub_right hCD F₁.card) (le_trans hsdiff hinj_card)

/-- Helper: fiber-overlap lower bound when `2 * |F| > n`: every `z ∉ F₁` has at least `2|F| - n`
representations `(x, y) ∈ F × F` with `x + y = z`, giving `(n - |F₁|) * (2|F| - n) ≤ equivDefect h g`. -/
private theorem equivDefect_ge_overlap_fiber
    {n : ℕ} (hn : Nat.Prime n) {Y : Type*} [DecidableEq Y]
    (h : ZMod n → Y) (g : Y → Y → Y) (y₀ : Y) :
    haveI : NeZero n := ⟨hn.ne_zero⟩
    (n - (Finset.univ.filter fun x : ZMod n => h x = g y₀ y₀).card) *
      (2 * (Finset.univ.filter fun x : ZMod n => h x = y₀).card - n) ≤ equivDefect h g := by
  have : NeZero n := ⟨hn.ne_zero⟩
  let F : Finset (ZMod n) := Finset.univ.filter fun x => h x = y₀
  let F₁ : Finset (ZMod n) := Finset.univ.filter fun x => h x = g y₀ y₀
  let S : Finset (ZMod n) := Finset.univ.filter fun z => z ∉ F₁
  let R : ZMod n → Finset (ZMod n) := fun z => F.filter fun x => z - x ∈ F
  have hScard : S.card = n - F₁.card := by
    have hdisj : Disjoint S F₁ := by
      rw [Finset.disjoint_left]
      intro z hz
      exact (Finset.mem_filter.mp hz).2
    have hunion : S ∪ F₁ = Finset.univ := by
      ext z
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hsum : S.card + F₁.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
    omega
  have hRcard : ∀ z : ZMod n, 2 * F.card - n ≤ (R z).card := by
    intro z
    let Fz : Finset (ZMod n) := F.image fun y => z - y
    have hFz_card : Fz.card = F.card := by
      refine Finset.card_image_of_injective F ?_
      intro a b hab
      exact sub_right_injective hab
    have hR_eq : R z = F ∩ Fz := by
      ext x
      simp only [R, Fz, Finset.mem_filter, Finset.mem_inter, Finset.mem_image]
      constructor
      · intro ⟨hxF, hzxF⟩
        exact ⟨hxF, ⟨z - x, hzxF, sub_sub_cancel z x⟩⟩
      · rintro ⟨hxF, y, hyF, rfl⟩
        exact ⟨hxF, by simpa only [sub_sub_cancel] using hyF⟩
    have hu_le : (F ∪ Fz).card ≤ n := by
      calc (F ∪ Fz).card ≤ (Finset.univ : Finset (ZMod n)).card := Finset.card_le_univ _
        _ = n := by rw [Finset.card_univ, ZMod.card]
    have hinc := Finset.card_union_add_card_inter F Fz
    rw [hFz_card, ← hR_eq] at hinc
    omega
  have hsig_le : (S.sigma R).card ≤ equivDefect h g := by
    unfold equivDefect
    refine Finset.card_le_card_of_injOn (fun p : Σ _ : ZMod n, ZMod n => (p.2, p.1 - p.2)) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_sigma] at hp
      rcases hp with ⟨hpS, hpR⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hpS
      simp only [R, Finset.mem_filter] at hpR
      have hx : h p.2 = y₀ := (Finset.mem_filter.mp hpR.1).2
      have hy : h (p.1 - p.2) = y₀ := (Finset.mem_filter.mp hpR.2).2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [add_sub_cancel, hx, hy]
      intro heq
      exact hpS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
    · intro p₁ _ p₂ _ heq
      have hx : p₁.2 = p₂.2 := congrArg Prod.fst heq
      have hy : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd heq
      have hz : p₁.1 = p₂.1 := by
        calc p₁.1 = (p₁.1 - p₁.2) + p₁.2 := (sub_add_cancel _ _).symm
          _ = (p₂.1 - p₂.2) + p₂.2 := by rw [hy, hx]
          _ = p₂.1 := sub_add_cancel _ _
      cases p₁; cases p₂
      simp only at hx hz
      subst hz; subst hx; rfl
  calc (n - F₁.card) * (2 * F.card - n)
      = S.card * (2 * F.card - n) := by rw [hScard]
    _ = ∑ _z ∈ S, (2 * F.card - n) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ z ∈ S, (R z).card := Finset.sum_le_sum fun z _ => hRcard z
    _ = (S.sigma R).card := (Finset.card_sigma S R).symm
    _ ≤ equivDefect h g := hsig_le

/-- **Quantitative Stability / Almost-Homomorphism Floor (`approx_homomorphic_cut_defect_floor`):**
For every prime `n ≥ 3`, every finite codomain `Y`, every **non-constant** map `h : ZMod n → Y`,
and **every** binary combiner `g : Y → Y → Y`:
1. `n ≤ Fintype.card Y * (equivDefect h g + 1)` (so any `r`-bit non-constant cut with `2 ^ r < n`
   suffers at least `⌈n / 2^r⌉ - 1` equivariance violations!).
2. In particular, whenever `Fintype.card Y < n`, `1 ≤ equivDefect h g`. -/
theorem approx_homomorphic_cut_defect_floor
    {n : ℕ} (hn : Nat.Prime n) (hn3 : 3 ≤ n)
    {Y : Type*} [Fintype Y] [DecidableEq Y]
    (h : ZMod n → Y) (hnc : ∃ a b : ZMod n, h a ≠ h b)
    (g : Y → Y → Y) :
    haveI : NeZero n := ⟨hn.ne_zero⟩
    n ≤ Fintype.card Y * (equivDefect h g + 1) ∧
      (Fintype.card Y < n → 1 ≤ equivDefect h g) := by
  have : NeZero n := ⟨hn.ne_zero⟩
  have hY2 : 2 ≤ Fintype.card Y := by
    rcases hnc with ⟨a, b, hab⟩
    have hcard : ({h a, h b} : Finset Y).card = 2 := Finset.card_pair hab
    calc 2 = ({h a, h b} : Finset Y).card := hcard.symm
      _ ≤ (Finset.univ : Finset Y).card := Finset.card_le_univ _
      _ = Fintype.card Y := Finset.card_univ
  let fib : Y → Finset (ZMod n) := fun y => Finset.univ.filter fun x => h x = y
  have hYne : (Finset.univ : Finset Y).Nonempty := ⟨h 0, Finset.mem_univ _⟩
  obtain ⟨y₀, _, hy₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset Y) (fun y => (fib y).card) hYne
  set M := (fib y₀).card with hM_def
  have hsum_fib : ∑ y : Y, (fib y).card = n := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := h) (s := (Finset.univ : Finset (ZMod n))) (t := (Finset.univ : Finset Y))
      (fun _ _ => Finset.mem_univ _)
    simpa only [fib, Finset.card_univ, ZMod.card] using hpart.symm
  have hpigeon : n ≤ Fintype.card Y * M := by
    calc n = ∑ y : Y, (fib y).card := hsum_fib.symm
      _ ≤ ∑ _y : Y, M := Finset.sum_le_sum fun y _ => hy₀_max y (Finset.mem_univ y)
      _ = Fintype.card Y * M := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hMpos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0, mul_zero] at hpigeon
    omega
  have hFne : (fib y₀).Nonempty := Finset.card_pos.mp hMpos
  have hMlt : M < n := by
    rcases hnc with ⟨a, b, hab⟩
    have hex : ∃ x : ZMod n, h x ≠ y₀ := by
      by_cases ha : h a = y₀
      · exact ⟨b, by rw [← ha]; exact hab.symm⟩
      · exact ⟨a, ha⟩
    rcases hex with ⟨x, hx⟩
    have hss : fib y₀ ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => hx ?_⟩
      have hmem : x ∈ fib y₀ := heq.symm ▸ Finset.mem_univ x
      exact (Finset.mem_filter.mp hmem).2
    simpa only [Finset.card_univ, ZMod.card] using Finset.card_lt_card hss
  have hF1le : (fib (g y₀ y₀)).card ≤ M := hy₀_max (g y₀ y₀) (Finset.mem_univ _)
  have hmain : n ≤ Fintype.card Y * (equivDefect h g + 1) := by
    by_cases h2M : 2 * M ≤ n
    · have hCD := equivDefect_ge_cauchy_davenport_fiber hn h g y₀ hFne
      have hmin : min n (2 * M - 1) = 2 * M - 1 := min_eq_right (by omega)
      change min n (2 * M - 1) - (fib (g y₀ y₀)).card ≤ equivDefect h g at hCD
      rw [hmin] at hCD
      have hMle : M ≤ equivDefect h g + 1 := by omega
      exact le_trans hpigeon (Nat.mul_le_mul_left (Fintype.card Y) hMle)
    · have hov := equivDefect_ge_overlap_fiber hn h g y₀
      change (n - (fib (g y₀ y₀)).card) * (2 * M - n) ≤ equivDefect h g at hov
      have hk_le : n - M ≤ n - (fib (g y₀ y₀)).card := Nat.sub_le_sub_left hF1le n
      have hprod : (n - M) * (2 * M - n) ≤ equivDefect h g :=
        le_trans (Nat.mul_le_mul_right (2 * M - n) hk_le) hov
      -- Exact identity: 2 * k * (n - 2k) - (n - 1) = (2k - 1) * (n - 2k - 1) ≥ 0
      set k := n - M
      have hk1 : 1 ≤ k := by omega
      have h2kn : 2 * k + 1 ≤ n := by omega
      have h2M_eq : 2 * M - n = n - 2 * k := by omega
      rw [h2M_eq] at hprod
      have hquad : n - 1 ≤ 2 * (k * (n - 2 * k)) := by
        have h1 : (0 : ℤ) ≤ 2 * (k : ℤ) - 1 := by omega
        have h2 : (0 : ℤ) ≤ (n : ℤ) - 2 * k - 1 := by omega
        have hid : 2 * (k : ℤ) * ((n : ℤ) - 2 * k) - ((n : ℤ) - 1) =
            (2 * (k : ℤ) - 1) * ((n : ℤ) - 2 * k - 1) := by ring
        have hge : (0 : ℤ) ≤ 2 * (k : ℤ) * ((n : ℤ) - 2 * k) - ((n : ℤ) - 1) := by
          rw [hid]; exact mul_nonneg h1 h2
        have hcast : ((n - 1 : ℕ) : ℤ) ≤ ((2 * (k * (n - 2 * k)) : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub (by omega : 2 * k ≤ n), Nat.cast_sub (by omega : 1 ≤ n)]
          linarith
        exact_mod_cast hcast
      have h2def : n - 1 ≤ 2 * equivDefect h g :=
        le_trans hquad (Nat.mul_le_mul_left 2 hprod)
      calc n ≤ 2 * equivDefect h g + 2 := by omega
        _ = 2 * (equivDefect h g + 1) := by ring
        _ ≤ Fintype.card Y * (equivDefect h g + 1) := Nat.mul_le_mul_right _ hY2
  refine ⟨hmain, fun hlt => ?_⟩
  by_contra h0
  have hdef0 : equivDefect h g = 0 := by omega
  rw [hdef0, zero_add, mul_one] at hmain
  omega

/-! ### Sharp Boolean Equivariance-Defect Floor (`n + min(a, n - a) - 2`) -/

private theorem bool_ne_iff_eq_not (a b : Bool) : a ≠ b ↔ a = !b := by
  cases a <;> cases b <;> decide

/-- Exact quadrant counts for a Boolean observable `h : ZMod n → Bool`. -/
private def boolQuadCount {n : ℕ} [NeZero n] (h : ZMod n → Bool) (u v w : Bool) : ℕ :=
  (Finset.univ.filter fun p : ZMod n × ZMod n =>
    h p.1 = u ∧ h p.2 = v ∧ h (p.1 + p.2) = w).card

/-- Helper: sharp defect lower bound `n + a - 2 ≤ equivDefect h g` when `a = |h⁻¹(true)| < |h⁻¹(false)|`. -/
private theorem bool_equivDefect_ge_of_lt
    {n : ℕ} (hn : Nat.Prime n) (h : ZMod n → Bool) (g : Bool → Bool → Bool)
    (ha1 : haveI : NeZero n := ⟨hn.ne_zero⟩
      1 ≤ (Finset.univ.filter fun x : ZMod n => h x = true).card)
    (hab : haveI : NeZero n := ⟨hn.ne_zero⟩
      (Finset.univ.filter fun x : ZMod n => h x = true).card <
      (Finset.univ.filter fun x : ZMod n => h x = false).card) :
    haveI : NeZero n := ⟨hn.ne_zero⟩
    n + (Finset.univ.filter fun x : ZMod n => h x = true).card - 2 ≤ equivDefect h g := by
  have : NeZero n := ⟨hn.ne_zero⟩
  let A : Finset (ZMod n) := Finset.univ.filter fun x => h x = true
  let B : Finset (ZMod n) := Finset.univ.filter fun x => h x = false
  set a := A.card
  set b := B.card
  have hab_sum : a + b = n := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      simp_all
    have hunion : A ∪ B = Finset.univ := by
      ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases h x <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
  have hpart_quad : ∀ u v : Bool,
      boolQuadCount h u v true + boolQuadCount h u v false =
        (Finset.univ.filter fun x : ZMod n => h x = u).card *
        (Finset.univ.filter fun y : ZMod n => h y = v).card := by
    intro u v
    unfold boolQuadCount
    have hdisj : Disjoint
        (Finset.univ.filter fun p : ZMod n × ZMod n => h p.1 = u ∧ h p.2 = v ∧ h (p.1 + p.2) = true)
        (Finset.univ.filter fun p : ZMod n × ZMod n => h p.1 = u ∧ h p.2 = v ∧ h (p.1 + p.2) = false) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2.2.2
      have := (Finset.mem_filter.mp h2).2.2.2
      simp_all
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_product]
    congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    cases h (p.1 + p.2) <;> tauto
  have hAA : boolQuadCount h true true true + boolQuadCount h true true false = a * a :=
    hpart_quad true true
  have hAB : boolQuadCount h true false true + boolQuadCount h true false false = a * b :=
    hpart_quad true false
  have hBA : boolQuadCount h false true true + boolQuadCount h false true false = b * a :=
    hpart_quad false true
  have hBB : boolQuadCount h false false true + boolQuadCount h false false false = b * b :=
    hpart_quad false false
  -- Exact identity 1: Q(T,T,T) + Q(T,F,T) = a * a
  have hRowA : boolQuadCount h true true true + boolQuadCount h true false true = a * a := by
    unfold boolQuadCount
    have hdisj : Disjoint
        (Finset.univ.filter fun p : ZMod n × ZMod n => h p.1 = true ∧ h p.2 = true ∧ h (p.1 + p.2) = true)
        (Finset.univ.filter fun p : ZMod n × ZMod n => h p.1 = true ∧ h p.2 = false ∧ h (p.1 + p.2) = true) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2.2.1
      have := (Finset.mem_filter.mp h2).2.2.1
      simp_all
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_product]
    refine Finset.card_bij (fun p _ => (p.1, p.1 + p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_product, A, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hp with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> exact ⟨h1, h3⟩
    · intro p₁ _ p₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      ext
      · exact h1
      · rw [h1] at h2; exact add_left_cancel h2
    · intro xz hxz
      simp only [Finset.mem_product, A, Finset.mem_filter, Finset.mem_univ, true_and] at hxz
      refine ⟨(xz.1, xz.2 - xz.1), ?_, by ext <;> simp⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel]
      cases h (xz.2 - xz.1)
      · exact Or.inr ⟨hxz.1, rfl, hxz.2⟩
      · exact Or.inl ⟨hxz.1, rfl, hxz.2⟩
  -- Exact identity 2: symmetry Q(F,T,T) = Q(T,F,T)
  have hSym : boolQuadCount h false true true = boolQuadCount h true false true := by
    unfold boolQuadCount
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.2.1, hp.1, by rw [add_comm]; exact hp.2.2⟩
    · intro p₁ _ p₂ _ heq
      ext
      · exact congrArg Prod.snd heq
      · exact congrArg Prod.fst heq
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp.2.1, hp.1, by rw [add_comm]; exact hp.2.2⟩
  -- Exact identity 3: sum over all 4 quadrants with output true equals a * n
  have hAllA : boolQuadCount h true true true + boolQuadCount h true false true +
      boolQuadCount h false true true + boolQuadCount h false false true = a * n := by
    let S : Bool → Bool → Finset (ZMod n × ZMod n) := fun u v =>
      Finset.univ.filter fun p => h p.1 = u ∧ h p.2 = v ∧ h (p.1 + p.2) = true
    have htot : (Finset.univ.filter fun p : ZMod n × ZMod n => h (p.1 + p.2) = true).card = a * n := by
      have hcard_prod : (A ×ˢ (Finset.univ : Finset (ZMod n))).card = a * n := by
        rw [Finset.card_product, Finset.card_univ, ZMod.card]
      rw [← hcard_prod]
      refine Finset.card_bij (fun p _ => (p.1 + p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hp, trivial⟩
      · intro p₁ _ p₂ _ heq
        rcases Prod.mk.inj heq with ⟨h2, h1⟩
        ext
        · exact h1
        · rw [h1] at h2; exact add_left_cancel h2
      · intro zx hzx
        simp only [Finset.mem_product, A, Finset.mem_filter, Finset.mem_univ, true_and] at hzx
        refine ⟨(zx.2, zx.1 - zx.2), ?_, by ext <;> simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel]
        exact hzx.1
    rw [← htot]
    have hd1 : Disjoint (S true true) (S true false) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [S, Finset.mem_filter] at h1 h2; simp_all
    have hd2 : Disjoint (S true true ∪ S true false) (S false true) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [S, Finset.mem_union, Finset.mem_filter] at h1 h2; rcases h1 with h1 | h1 <;> simp_all
    have hd3 : Disjoint ((S true true ∪ S true false) ∪ S false true) (S false false) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [S, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with (h1 | h1) | h1 <;> simp_all
    change (S true true).card + (S true false).card + (S false true).card + (S false false).card = _
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2,
      ← Finset.card_union_of_disjoint hd3]
    congr 1
    ext p
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h p.1 <;> cases h p.2 <;> simp
  -- Decompose equivDefect across the 4 quadrants
  have hdef_eq : equivDefect h g =
      boolQuadCount h true true (!(g true true)) +
      boolQuadCount h true false (!(g true false)) +
      boolQuadCount h false true (!(g false true)) +
      boolQuadCount h false false (!(g false false)) := by
    let Q : Bool → Bool → Finset (ZMod n × ZMod n) := fun u v =>
      Finset.univ.filter fun p => h p.1 = u ∧ h p.2 = v ∧ h (p.1 + p.2) = !(g u v)
    have hd1 : Disjoint (Q true true) (Q true false) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Q, Finset.mem_filter] at h1 h2; simp_all
    have hd2 : Disjoint (Q true true ∪ Q true false) (Q false true) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Q, Finset.mem_union, Finset.mem_filter] at h1 h2; rcases h1 with h1 | h1 <;> simp_all
    have hd3 : Disjoint ((Q true true ∪ Q true false) ∪ Q false true) (Q false false) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Q, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with (h1 | h1) | h1 <;> simp_all
    change equivDefect h g =
      (Q true true).card + (Q true false).card + (Q false true).card + (Q false false).card
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2,
      ← Finset.card_union_of_disjoint hd3]
    unfold equivDefect
    congr 1
    ext p
    simp only [Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h p.1 <;> cases h p.2 <;> simp [bool_ne_iff_eq_not]
  -- Cauchy-Davenport gives a - 1 ≤ t := boolQuadCount h true true false
  set t := boolQuadCount h true true false
  have ht_ge : a - 1 ≤ t := by
    classical
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hCD : min n (a + a - 1) ≤ (A + A).card := ZMod.cauchy_davenport hn hAne hAne
    have hmin : min n (a + a - 1) = a + a - 1 := min_eq_right (by omega)
    rw [hmin] at hCD
    have hsdiff : a - 1 ≤ ((A + A) \ A).card := by
      have := Finset.le_card_sdiff A (A + A)
      omega
    have hpick : ∀ z ∈ (A + A) \ A, ∃ x ∈ A, ∃ y ∈ A, x + y = z := fun z hz =>
      Finset.mem_add.mp (Finset.mem_sdiff.mp hz).1
    let rep : ZMod n → ZMod n × ZMod n := fun z =>
      if hz : z ∈ (A + A) \ A then
        let x := Classical.choose (hpick z hz)
        let y := Classical.choose (Classical.choose_spec (hpick z hz)).2
        (x, y)
      else (0, 0)
    have hrep_spec : ∀ z (hz : z ∈ (A + A) \ A),
        (rep z).1 ∈ A ∧ (rep z).2 ∈ A ∧ (rep z).1 + (rep z).2 = z := by
      intro z hz
      simp only [rep, hz, ↓reduceDIte]
      have hx := Classical.choose_spec (hpick z hz)
      have hy := Classical.choose_spec hx.2
      exact ⟨hx.1, hy.1, hy.2⟩
    have hinj_le : ((A + A) \ A).card ≤ t := by
      change ((A + A) \ A).card ≤ boolQuadCount h true true false
      unfold boolQuadCount
      refine Finset.card_le_card_of_injOn rep ?_ ?_
      · intro z hz
        rw [Finset.mem_coe] at hz ⊢
        have ⟨hxA, hyA, hsum⟩ := hrep_spec z hz
        have hznot : z ∉ A := (Finset.mem_sdiff.mp hz).2
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hyA hznot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsum, hxA, hyA]
        exact Bool.eq_false_iff.mpr hznot
      · intro z₁ hz₁ z₂ hz₂ heq
        rw [Finset.mem_coe] at hz₁ hz₂
        have h1 := (hrep_spec z₁ hz₁).2.2
        have h2 := (hrep_spec z₂ hz₂).2.2
        rw [← h1, ← h2, heq]
    exact le_trans hsdiff hinj_le
  -- Combine exact quadrant identities with nonlinear integer arithmetic
  have hQ_AB_T : boolQuadCount h true false true = t := by omega
  have hQ_BA_T : boolQuadCount h false true true = t := by omega
  have hQ_AB_F : boolQuadCount h true false false + t = a * b := by omega
  have hQ_BA_F : boolQuadCount h false true false + t = a * b := by
    have : b * a = a * b := mul_comm b a
    omega
  have hQ_BB_T : boolQuadCount h false false true + t = a * b := by
    have : a * n = a * a + a * b := by rw [← hab_sum, mul_add]
    omega
  have hQ_BB_F : boolQuadCount h false false false + a * b = b * b + t := by omega
  have ht_le : t ≤ a * a := by omega
  have hba_pos : 1 ≤ b - a := by omega
  have hdef_min :
      min (boolQuadCount h true false true) (boolQuadCount h true false false) +
      min (boolQuadCount h false true true) (boolQuadCount h false true false) +
      min (boolQuadCount h false false true) (boolQuadCount h false false false) ≤
      equivDefect h g := by
    rw [hdef_eq]
    have h1 : min (boolQuadCount h true false true) (boolQuadCount h true false false) ≤
        boolQuadCount h true false (!(g true false)) := by
      cases g true false
      · exact min_le_left _ _
      · exact min_le_right _ _
    have h2 : min (boolQuadCount h false true true) (boolQuadCount h false true false) ≤
        boolQuadCount h false true (!(g false true)) := by
      cases g false true
      · exact min_le_left _ _
      · exact min_le_right _ _
    have h3 : min (boolQuadCount h false false true) (boolQuadCount h false false false) ≤
        boolQuadCount h false false (!(g false false)) := by
      cases g false false
      · exact min_le_left _ _
      · exact min_le_right _ _
    omega
  -- Pure integer case split on the three min terms (no heavy nonlinear search)
  suffices hgoal : a + b + a - 2 ≤
      min t (a * b - t) + min t (a * b - t) + min (a * b - t) (b * b + t - a * b) by
    have hq1 : boolQuadCount h true false false = a * b - t := by omega
    have hq2 : boolQuadCount h false true false = a * b - t := by omega
    have hq3 : boolQuadCount h false false true = a * b - t := by omega
    have hq4 : boolQuadCount h false false false = b * b + t - a * b := by omega
    rw [hQ_AB_T, hQ_BA_T, hq1, hq2, hq3, hq4] at hdef_min
    omega
  have haa_le_ab : a * a ≤ a * b := Nat.mul_le_mul_left a (le_of_lt hab)
  have ht_le_ab : t ≤ a * b := le_trans ht_le haa_le_ab
  have hba_mul : a * b + b ≤ b * b := by
    have h1 : (a + 1) * b ≤ b * b := Nat.mul_le_mul_right b hab
    rw [Nat.add_mul, one_mul] at h1
    exact h1
  by_cases hmid : t ≤ a * b - t
  · rw [min_eq_left hmid]
    by_cases hlast : a * b - t ≤ b * b + t - a * b
    · rw [min_eq_left hlast]
      have hab_prod : a + b ≤ a * b + 1 := by
        have h1 : (a - 1) * (b - 1) + (a + b) = a * b + 1 := by
          zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
          ring
        omega
      omega
    · rw [min_eq_right (le_of_not_ge hlast)]
      omega
  · rw [min_eq_right (le_of_not_ge hmid)]
    have hlast : a * b - t ≤ b * b + t - a * b := by omega
    rw [min_eq_left hlast]
    have h2ab : a * b < 2 * (a * a) := by omega
    have hb_lt_2a : b < 2 * a := by
      have h2aa : 2 * (a * a) = a * (2 * a) := by ring
      rw [h2aa] at h2ab
      exact Nat.lt_of_mul_lt_mul_left h2ab
    have hsub_mul : a * (b - a) = a * b - a * a := Nat.mul_sub_left_distrib a b a
    by_cases hb1 : b = a + 1
    · have h1 : a * (b - a) = a := by rw [hb1]; simp
      omega
    · have hb2 : 2 ≤ b - a := by omega
      have h2 : 2 * a ≤ a * (b - a) := by
        calc 2 * a = a * 2 := mul_comm 2 a
          _ ≤ a * (b - a) := Nat.mul_le_mul_left a hb2
      omega

/-- **Sharp Boolean Equivariance-Defect Floor (`bool_equivDefect_floor`):**
For every prime `n ≥ 3`, every non-constant Boolean observable `h : ZMod n → Bool` with fiber sizes
`a = |h⁻¹(true)|` and `n - a = |h⁻¹(false)|` (`0 < a < n`), and **every** binary combiner
`g : Bool → Bool → Bool`:
1. `n + min a (n - a) - 2 ≤ equivDefect h g`,
2. Hence `n - 1 ≤ equivDefect h g` (tight: achieved by `fun x => decide (x = 0)`), and
   `max a (n - a) ≤ equivDefect h g`. -/
theorem bool_equivDefect_floor
    {n : ℕ} (hn : Nat.Prime n) (hn3 : 3 ≤ n)
    (h : ZMod n → Bool) (hnc : ∃ x y : ZMod n, h x ≠ h y)
    (g : Bool → Bool → Bool) :
    haveI : NeZero n := ⟨hn.ne_zero⟩
    let a := (Finset.univ.filter fun x : ZMod n => h x = true).card
    n + min a (n - a) - 2 ≤ equivDefect h g ∧
      n - 1 ≤ equivDefect h g ∧
      max a (n - a) ≤ equivDefect h g := by
  have : NeZero n := ⟨hn.ne_zero⟩
  let A : Finset (ZMod n) := Finset.univ.filter fun x => h x = true
  let B : Finset (ZMod n) := Finset.univ.filter fun x => h x = false
  have hab_sum : A.card + B.card = n := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      simp_all
    have hunion : A ∪ B = Finset.univ := by
      ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases h x <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
  have hB_eq : B.card = n - A.card := by omega
  have hApos : 1 ≤ A.card := by
    rcases hnc with ⟨x, y, hxy⟩
    have hex : ∃ z, h z = true := by
      cases hx : h x
      · cases hy : h y
        · exact absurd (hx.trans hy.symm) hxy
        · exact ⟨y, hy⟩
      · exact ⟨x, hx⟩
    rcases hex with ⟨z, hz⟩
    exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  have hBpos : 1 ≤ B.card := by
    rcases hnc with ⟨x, y, hxy⟩
    have hex : ∃ z, h z = false := by
      cases hx : h x
      · exact ⟨x, hx⟩
      · cases hy : h y
        · exact ⟨y, hy⟩
        · exact absurd (hx.trans hy.symm) hxy
    rcases hex with ⟨z, hz⟩
    exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  have hodd : n % 2 = 1 := by
    rcases hn.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hne : A.card ≠ B.card := by omega
  have hmain : n + min A.card (n - A.card) - 2 ≤ equivDefect h g := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [← hB_eq, min_eq_left (le_of_lt hlt)]
      exact bool_equivDefect_ge_of_lt hn h g hApos hlt
    · let h' : ZMod n → Bool := fun x => !(h x)
      let g' : Bool → Bool → Bool := fun u v => !(g (!u) (!v))
      have hdef_eq : equivDefect h' g' = equivDefect h g := by
        unfold equivDefect
        congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases hx : h (p.1 + p.2) <;> cases hg : g (h p.1) (h p.2) <;> simp [h', g', hx, hg]
      have hA'_eq : (Finset.univ.filter fun x : ZMod n => h' x = true) = B := by
        ext x; simp [h', B]
      have hB'_eq : (Finset.univ.filter fun x : ZMod n => h' x = false) = A := by
        ext x; simp [h', A]
      have hbd := bool_equivDefect_ge_of_lt hn h' g'
        (by rw [hA'_eq]; exact hBpos) (by rw [hA'_eq, hB'_eq]; exact hgt)
      rw [hA'_eq, hdef_eq] at hbd
      rw [← hB_eq, min_eq_right (le_of_lt hgt)]
      exact hbd
  refine ⟨hmain, ?_, ?_⟩
  · have hmin1 : 1 ≤ min A.card (n - A.card) := le_min hApos (by omega)
    omega
  · have hmin1 : 1 ≤ min A.card (n - A.card) := le_min hApos (by omega)
    have hmax : max A.card (n - A.card) ≤ n + min A.card (n - A.card) - 2 := by omega
    exact le_trans hmax hmain

/-- Tightness witness for `bool_equivDefect_floor`: the point indicator `h x := decide (x = 0)` on
`ZMod n` (`n ≥ 2`) achieves `equivDefect h (fun u v => u && v) = n - 1` exactly! -/
theorem indicator_zero_equivDefect_eq {n : ℕ} (hn : 2 ≤ n) :
    haveI : NeZero n := ⟨by omega⟩
    equivDefect (fun x : ZMod n => decide (x = 0)) (fun u v => u && v) = n - 1 := by
  have : NeZero n := ⟨by omega⟩
  unfold equivDefect
  have hfilt : (Finset.univ.filter fun p : ZMod n × ZMod n =>
      decide (p.1 + p.2 = 0) ≠ (decide (p.1 = 0) && decide (p.2 = 0))) =
      ((Finset.univ : Finset (ZMod n)).erase 0).image (fun x => (x, -x)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase,
      Prod.mk.injEq, and_true]
    constructor
    · intro hne
      by_cases ha : a = 0
      · subst ha; simp at hne
      · by_cases hb : b = 0
        · subst hb; simp at hne
        · have hab : a + b = 0 := by
            by_contra h0
            simp [ha, hb, h0] at hne
          refine ⟨a, ha, rfl, (eq_neg_of_add_eq_zero_right hab).symm⟩
    · rintro ⟨x, hx0, rfl, rfl⟩
      have hneg : -x ≠ 0 := neg_ne_zero.mpr hx0
      simp [hx0, hneg]
  rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-! ### Odd-Function Triple-Sum Cancellation Identity (`eraser-results.md` Section 2) -/

/-- **Odd-Function Triple-Sum Cancellation Identity over `ℝ` (`odd_function_triple_sum_zero`):**
For any finite additive commutative group `G` and any odd function `f : G → ℝ` (`∀ x, f (-x) = -f x`),
the additive triple sum `∑ x, ∑ y, f x * f y * f (x + y)` vanishes identically! -/
theorem odd_function_triple_sum_zero {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) (hodd : ∀ x : G, f (-x) = -f x) :
    ∑ x : G, ∑ y : G, f x * f y * f (x + y) = 0 := by
  have hneg :
      ∑ x : G, ∑ y : G, f x * f y * f (x + y) =
      -(∑ x : G, ∑ y : G, f x * f y * f (x + y)) := by
    calc ∑ x : G, ∑ y : G, f x * f y * f (x + y)
        = ∑ x : G, ∑ y : G, f (-x) * f (-y) * f (-x + -y) := by
          rw [← Equiv.sum_comp (Equiv.neg G) (fun x : G => ∑ y : G, f x * f y * f (x + y))]
          refine Finset.sum_congr rfl fun x _ => ?_
          exact (Equiv.sum_comp (Equiv.neg G) (fun y : G => f (-x) * f y * f (-x + y))).symm
      _ = ∑ x : G, ∑ y : G, -(f x * f y * f (x + y)) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← neg_add, hodd x, hodd y, hodd (x + y)]
          ring
      _ = -(∑ x : G, ∑ y : G, f x * f y * f (x + y)) := by
          simp only [Finset.sum_neg_distrib]
  linarith

/-- Integer form of the Odd-Function Triple-Sum Cancellation Identity (`odd_function_triple_sum_zero_int`). -/
theorem odd_function_triple_sum_zero_int {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℤ) (hodd : ∀ x : G, f (-x) = -f x) :
    ∑ x : G, ∑ y : G, f x * f y * f (x + y) = 0 := by
  have hneg :
      ∑ x : G, ∑ y : G, f x * f y * f (x + y) =
      -(∑ x : G, ∑ y : G, f x * f y * f (x + y)) := by
    calc ∑ x : G, ∑ y : G, f x * f y * f (x + y)
        = ∑ x : G, ∑ y : G, f (-x) * f (-y) * f (-x + -y) := by
          rw [← Equiv.sum_comp (Equiv.neg G) (fun x : G => ∑ y : G, f x * f y * f (x + y))]
          refine Finset.sum_congr rfl fun x _ => ?_
          exact (Equiv.sum_comp (Equiv.neg G) (fun y : G => f (-x) * f y * f (-x + y))).symm
      _ = ∑ x : G, ∑ y : G, -(f x * f y * f (x + y)) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← neg_add, hodd x, hodd y, hodd (x + y)]
          ring
      _ = -(∑ x : G, ∑ y : G, f x * f y * f (x + y)) := by
          simp only [Finset.sum_neg_distrib]
  omega

/-- Least-significant bit of a canonical residue `x : ZMod n`. -/
def zmodLsb {n : ℕ} (x : ZMod n) : Bool :=
  x.val % 2 == 1

/-- Zero-pinned `±1` sign encoding of a Boolean observable on `ZMod n` (`0 ↦ 0`, nonzero `x ↦ (-1)^(h x)`). -/
def zeroPinnedSign {n : ℕ} (h : ZMod n → Bool) (x : ZMod n) : ℝ :=
  if x = 0 then 0 else if h x then -1 else 1

/-- Helper: for any `x ≠ 0` in `ZMod n` (`n > 0`), `(-x).val + x.val = n`. -/
theorem zmod_val_neg_add_val {n : ℕ} [NeZero n] {x : ZMod n} (hx : x ≠ 0) :
    (-x).val + x.val = n := by
  have hx0 : 0 < x.val := Nat.pos_of_ne_zero fun h => hx ((ZMod.val_eq_zero x).mp h)
  have hneg0 : 0 < (-x).val :=
    Nat.pos_of_ne_zero fun h => neg_ne_zero.mpr hx ((ZMod.val_eq_zero (-x)).mp h)
  have hxlt : x.val < n := ZMod.val_lt x
  have hneglt : (-x).val < n := ZMod.val_lt (-x)
  have hcast : (((-x).val + x.val : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_cancel]
  have hdvd : n ∣ (-x).val + x.val := (ZMod.natCast_eq_zero_iff _ n).mp hcast
  rcases hdvd with ⟨q, hq⟩
  have hq1 : q = 1 := by nlinarith only [hx0, hneg0, hxlt, hneglt, hq]
  rw [hq, hq1, mul_one]

/-- On odd modulus `n`, `zmodLsb (-x) = !(zmodLsb x)` for every nonzero `x : ZMod n`. -/
theorem zmodLsb_neg_of_odd {n : ℕ} [NeZero n] (hodd : n % 2 = 1) {x : ZMod n} (hx : x ≠ 0) :
    zmodLsb (-x) = !(zmodLsb x) := by
  have hsum := zmod_val_neg_add_val hx
  unfold zmodLsb
  have hmod : ((-x).val + x.val) % 2 = 1 := by rw [hsum, hodd]
  rcases Nat.mod_two_eq_zero_or_one (-x).val with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one x.val with h2 | h2 <;>
    simp [h1, h2] <;> omega

/-- **LSB Odd-Sign Triple-Sum Cancellation (`lsb_sign_triple_sum_cancellation`):**
For any odd `n > 0` (including Bitcoin's `Secp256k1.n`), the zero-pinned `±1` sign of `LSB(x)` is
strictly odd (`f (-x) = -f x`), so its additive triple sum vanishes identically (`= 0`)! -/
theorem lsb_sign_triple_sum_cancellation {n : ℕ} [NeZero n] (hodd : n % 2 = 1) :
    (∀ x : ZMod n, zeroPinnedSign zmodLsb (-x) = -zeroPinnedSign zmodLsb x) ∧
      ∑ x : ZMod n, ∑ y : ZMod n,
        zeroPinnedSign zmodLsb x * zeroPinnedSign zmodLsb y * zeroPinnedSign zmodLsb (x + y) = 0 := by
  have hodd_f : ∀ x : ZMod n, zeroPinnedSign zmodLsb (-x) = -zeroPinnedSign zmodLsb x := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [zeroPinnedSign]
    · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
      simp only [zeroPinnedSign, hx, hnx, ↓reduceIte, zmodLsb_neg_of_odd hodd hx]
      cases zmodLsb x <;> norm_num
  exact ⟨hodd_f, odd_function_triple_sum_zero (zeroPinnedSign zmodLsb) hodd_f⟩

/-! ## Section 3 — Exact `secp256k1` GLV Endomorphism Algebra & 3-Output Circuit Coupling -/

theorem three_ne_zero_zmod_p : (3 : ZMod Secp256k1.p) ≠ 0 := by
  intro h0
  have hdvd : Secp256k1.p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 Secp256k1.p).mp h0
  have hle : Secp256k1.p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  have hgt : 3 < Secp256k1.p := by decide
  omega

/-- Exact primitive cube-root-of-unity algebra for Bitcoin's `secp256k1` coordinate constant
`β ∈ ZMod p`: `β³ = 1`, `β ≠ 1`, `β² + β + 1 = 0`. -/
theorem secp256k1_beta_primitive_cube_root :
    (Secp256k1.beta : ZMod Secp256k1.p) ^ 3 = 1 ∧
      (Secp256k1.beta : ZMod Secp256k1.p) ≠ 1 ∧
      (Secp256k1.beta : ZMod Secp256k1.p) ^ 2 + (Secp256k1.beta : ZMod Secp256k1.p) + 1 = 0 := by
  refine ⟨GLVGenericVise.beta_cubed, ?_, GLVGenericVise.beta_sq_add_beta_add_one⟩
  intro h1
  have hcyc := GLVGenericVise.beta_sq_add_beta_add_one
  rw [h1] at hcyc
  apply three_ne_zero_zmod_p
  linear_combination hcyc

/-- Exact primitive cube-root-of-unity algebra for Bitcoin's `secp256k1` scalar eigenvalue
`λ ∈ ZMod n`: `λ³ = 1`, `λ ≠ 1`, `λ² + λ + 1 = 0`. -/
theorem secp256k1_lam_primitive_cube_root :
    (Secp256k1.lam : ZMod Secp256k1.n) ^ 3 = 1 ∧
      (Secp256k1.lam : ZMod Secp256k1.n) ≠ 1 ∧
      (Secp256k1.lam : ZMod Secp256k1.n) ^ 2 + (Secp256k1.lam : ZMod Secp256k1.n) + 1 = 0 := by
  refine ⟨GLVGenericVise.lam_cubed, ?_, GLVGenericVise.lam_sq_add_lam_add_one⟩
  intro h1
  have hcyc := GLVGenericVise.lam_sq_add_lam_add_one
  rw [h1] at hcyc
  apply GLVGenericVise.three_ne_zero_zmod_n
  linear_combination hcyc

theorem beta_sq_ne_one : (Secp256k1.beta : ZMod Secp256k1.p) ^ 2 ≠ 1 := by
  intro h
  have h3 := secp256k1_beta_primitive_cube_root.1
  have h1 : (Secp256k1.beta : ZMod Secp256k1.p) = 1 := by
    calc (Secp256k1.beta : ZMod Secp256k1.p)
        = (Secp256k1.beta : ZMod Secp256k1.p) * 1 := (mul_one _).symm
      _ = (Secp256k1.beta : ZMod Secp256k1.p) * (Secp256k1.beta : ZMod Secp256k1.p) ^ 2 := by rw [h]
      _ = (Secp256k1.beta : ZMod Secp256k1.p) ^ 3 := by ring
      _ = 1 := h3
  exact secp256k1_beta_primitive_cube_root.2.1 h1

theorem beta_ne_beta_sq :
    (Secp256k1.beta : ZMod Secp256k1.p) ≠ (Secp256k1.beta : ZMod Secp256k1.p) ^ 2 := by
  intro h
  have h1 : (Secp256k1.beta : ZMod Secp256k1.p) * (1 - (Secp256k1.beta : ZMod Secp256k1.p)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h1 with hb0 | hb1
  · exact GLVGenericVise.beta_ne_zero hb0
  · exact secp256k1_beta_primitive_cube_root.2.1 (sub_eq_zero.mp hb1).symm

theorem lam_ne_zero : (Secp256k1.lam : ZMod Secp256k1.n) ≠ 0 := by
  intro h0
  have h3 := secp256k1_lam_primitive_cube_root.1
  rw [h0, zero_pow (by decide : 3 ≠ 0)] at h3
  exact zero_ne_one h3

theorem lam_sq_ne_one : (Secp256k1.lam : ZMod Secp256k1.n) ^ 2 ≠ 1 := by
  intro h
  have h3 := secp256k1_lam_primitive_cube_root.1
  have h1 : (Secp256k1.lam : ZMod Secp256k1.n) = 1 := by
    calc (Secp256k1.lam : ZMod Secp256k1.n)
        = (Secp256k1.lam : ZMod Secp256k1.n) * 1 := (mul_one _).symm
      _ = (Secp256k1.lam : ZMod Secp256k1.n) * (Secp256k1.lam : ZMod Secp256k1.n) ^ 2 := by rw [h]
      _ = (Secp256k1.lam : ZMod Secp256k1.n) ^ 3 := by ring
      _ = 1 := h3
  exact secp256k1_lam_primitive_cube_root.2.1 h1

theorem lam_ne_lam_sq :
    (Secp256k1.lam : ZMod Secp256k1.n) ≠ (Secp256k1.lam : ZMod Secp256k1.n) ^ 2 := by
  intro h
  have h1 : (Secp256k1.lam : ZMod Secp256k1.n) * (1 - (Secp256k1.lam : ZMod Secp256k1.n)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h1 with hl0 | hl1
  · exact lam_ne_zero hl0
  · exact secp256k1_lam_primitive_cube_root.2.1 (sub_eq_zero.mp hl1).symm

private theorem affine_point_some_eq {x₁ x₂ y : ZMod Secp256k1.p}
    {h₁ : Secp256k1.affCurve.Nonsingular x₁ y} {h₂ : Secp256k1.affCurve.Nonsingular x₂ y}
    (hx : x₁ = x₂) :
    WeierstrassCurve.Affine.Point.some x₁ y h₁ = WeierstrassCurve.Affine.Point.some x₂ y h₂ := by
  subst hx; rfl

/-- Every affine point in `Secp256k1.Subgroup` has nonzero `x`-coordinate (`x ≠ 0`), because any
point `(0, y)` would be fixed by `φ`, forcing `(λ - 1) • P = 0` and hence `P = 0`. -/
theorem secp256k1_subgroup_x_ne_zero (P : Secp256k1.Subgroup)
    (x y : ZMod Secp256k1.p) (h : Secp256k1.affCurve.Nonsingular x y)
    (hP : P.1 = .some x y h) :
    x ≠ 0 := by
  intro hx0
  subst hx0
  have hfix : (glvEndo P).1 = P.1 := by
    rw [glvEndo_on_affine P 0 y h hP, hP]
    exact affine_point_some_eq (mul_zero _)
  have hfixP : glvEndo P = P := Subtype.ext hfix
  obtain ⟨k, rfl⟩ := Secp256k1.smul_gen_bijective.2 P
  have hlamk : ((Secp256k1.lam : ZMod Secp256k1.n) * k) • Secp256k1.gen = k • Secp256k1.gen := by
    simpa [glvEndo, mul_smul] using hfixP
  have hk_eq : (Secp256k1.lam : ZMod Secp256k1.n) * k = k :=
    Secp256k1.smul_gen_bijective.1 hlamk
  have hmul0 : ((Secp256k1.lam : ZMod Secp256k1.n) - 1) * k = 0 := by linear_combination hk_eq
  rcases mul_eq_zero.mp hmul0 with hl1 | hk0
  · exact secp256k1_lam_primitive_cube_root.2.1 (sub_eq_zero.mp hl1)
  · subst hk0
    have hzero : ((0 : ZMod Secp256k1.n) • Secp256k1.gen).1 = 0 := by
      rw [zero_smul]; rfl
    rw [hP] at hzero
    exact WeierstrassCurve.Affine.Point.some_ne_zero h hzero

/-- **GLV Fixed-`y` Triple Orbit Theorem (`glv_orbit_fixed_y_partition`):**
1. For every valid affine point `(x, y)` on `secp256k1` with `x ≠ 0`, the three points
   `P₀ = (x, y)`, `P₁ = (β·x, y) = φ(P₀)`, and `P₂ = (β²·x, y) = φ²(P₀)` are **pairwise distinct**
   valid points on `secp256k1` sharing the exact same `y`-coordinate.
2. For every nonzero scalar `k : ZMod n` and `P = k • gen ∈ Secp256k1.Subgroup`, `P`, `φ(P)`, and
   `φ²(P)` are pairwise distinct affine points sharing the exact same `y`-coordinate with exact
   discrete-log coupling `φ(k•G) = (λk)•G`, `φ²(k•G) = (λ²k)•G`, `k + λk + λ²k = 0 (mod n)`, and
   `P + φ(P) + φ²(P) = 0`. -/
theorem glv_orbit_fixed_y_partition :
    (∀ (x y : ZMod Secp256k1.p) (h : Secp256k1.affCurve.Nonsingular x y), x ≠ 0 →
      let P₀ : Secp256k1.affCurve.Point := .some x y h
      let P₁ : Secp256k1.affCurve.Point := phiPoint P₀
      let P₂ : Secp256k1.affCurve.Point := phiPoint (phiPoint P₀)
      P₁ = .some ((Secp256k1.beta : ZMod Secp256k1.p) * x) y (phi_nonsingular h) ∧
      (∃ h₂, P₂ = .some ((Secp256k1.beta : ZMod Secp256k1.p) ^ 2 * x) y h₂) ∧
      P₀ ≠ P₁ ∧ P₁ ≠ P₂ ∧ P₂ ≠ P₀) ∧
    (∀ (k : ZMod Secp256k1.n), k ≠ 0 →
      let P := k • Secp256k1.gen
      (∃ x y h, x ≠ 0 ∧ P.1 = .some x y h ∧
        (glvEndo P).1 = .some ((Secp256k1.beta : ZMod Secp256k1.p) * x) y (phi_nonsingular h) ∧
        (∃ h₂, (glvEndo (glvEndo P)).1 =
          .some ((Secp256k1.beta : ZMod Secp256k1.p) ^ 2 * x) y h₂)) ∧
      P ≠ glvEndo P ∧ glvEndo P ≠ glvEndo (glvEndo P) ∧ glvEndo (glvEndo P) ≠ P ∧
      glvEndo P = ((Secp256k1.lam : ZMod Secp256k1.n) * k) • Secp256k1.gen ∧
      glvEndo (glvEndo P) = ((Secp256k1.lam : ZMod Secp256k1.n) ^ 2 * k) • Secp256k1.gen ∧
      k + (Secp256k1.lam : ZMod Secp256k1.n) * k + (Secp256k1.lam : ZMod Secp256k1.n) ^ 2 * k = 0 ∧
      P + glvEndo P + glvEndo (glvEndo P) = 0) := by
  constructor
  · intro x y h hx
    have hP2 : phiPoint (phiPoint (.some x y h)) =
        .some ((Secp256k1.beta : ZMod Secp256k1.p) ^ 2 * x) y
          (by
            have hsq : (Secp256k1.beta : ZMod Secp256k1.p) ^ 2 * x =
                (Secp256k1.beta : ZMod Secp256k1.p) * ((Secp256k1.beta : ZMod Secp256k1.p) * x) := by
              ring
            rw [hsq]
            exact phi_nonsingular (phi_nonsingular h)) := by
      change WeierstrassCurve.Affine.Point.some
        ((Secp256k1.beta : ZMod Secp256k1.p) * ((Secp256k1.beta : ZMod Secp256k1.p) * x)) y _ = _
      congr 1
      ring
    refine ⟨rfl, ⟨_, hP2⟩, ?_, ?_, ?_⟩
    · intro heq
      change WeierstrassCurve.Affine.Point.some x y h =
        WeierstrassCurve.Affine.Point.some ((Secp256k1.beta : ZMod Secp256k1.p) * x) y _ at heq
      have hx' : x = (Secp256k1.beta : ZMod Secp256k1.p) * x := by
        injection heq
      have h1 : (1 : ZMod Secp256k1.p) * x = (Secp256k1.beta : ZMod Secp256k1.p) * x := by
        simpa using hx'
      exact secp256k1_beta_primitive_cube_root.2.1 (mul_right_cancel₀ hx h1).symm
    · intro heq
      rw [hP2] at heq
      change WeierstrassCurve.Affine.Point.some ((Secp256k1.beta : ZMod Secp256k1.p) * x) y _ =
        WeierstrassCurve.Affine.Point.some ((Secp256k1.beta : ZMod Secp256k1.p) ^ 2 * x) y _ at heq
      have hx' : (Secp256k1.beta : ZMod Secp256k1.p) * x =
          (Secp256k1.beta : ZMod Secp256k1.p) ^ 2 * x := by
        injection heq
      exact beta_ne_beta_sq (mul_right_cancel₀ hx hx')
    · intro heq
      rw [hP2] at heq
      have hx' : (Secp256k1.beta : ZMod Secp256k1.p) ^ 2 * x = x := by
        injection heq
      have h1 : (Secp256k1.beta : ZMod Secp256k1.p) ^ 2 * x = 1 * x := by
        simpa using hx'
      exact beta_sq_ne_one (mul_right_cancel₀ hx h1)
  · intro k hk
    set P := k • Secp256k1.gen
    have hPne0 : P ≠ 0 := by
      intro h0
      exact hk (Secp256k1.smul_gen_bijective.1 (by simpa [P] using h0))
    have hP1 : glvEndo P = ((Secp256k1.lam : ZMod Secp256k1.n) * k) • Secp256k1.gen := by
      simp [P, glvEndo, mul_smul]
    have hP2 : glvEndo (glvEndo P) = ((Secp256k1.lam : ZMod Secp256k1.n) ^ 2 * k) • Secp256k1.gen := by
      rw [hP1]
      change (Secp256k1.lam : ZMod Secp256k1.n) •
        (((Secp256k1.lam : ZMod Secp256k1.n) * k) • Secp256k1.gen) = _
      rw [smul_smul]
      congr 1
      ring
    have hsumk : k + (Secp256k1.lam : ZMod Secp256k1.n) * k +
        (Secp256k1.lam : ZMod Secp256k1.n) ^ 2 * k = 0 := by
      have hcyc := secp256k1_lam_primitive_cube_root.2.2
      linear_combination k * hcyc
    have hsumP : P + glvEndo P + glvEndo (glvEndo P) = 0 := by
      rw [hP2, hP1]
      change k • Secp256k1.gen + ((Secp256k1.lam : ZMod Secp256k1.n) * k) • Secp256k1.gen +
        ((Secp256k1.lam : ZMod Secp256k1.n) ^ 2 * k) • Secp256k1.gen = 0
      rw [← add_smul, ← add_smul, hsumk, zero_smul]
    have hcoords : ∃ x y h, x ≠ 0 ∧ P.1 = .some x y h ∧
        (glvEndo P).1 = .some ((Secp256k1.beta : ZMod Secp256k1.p) * x) y (phi_nonsingular h) ∧
        (∃ h₂, (glvEndo (glvEndo P)).1 =
          .some ((Secp256k1.beta : ZMod Secp256k1.p) ^ 2 * x) y h₂) := by
      cases hval : P.1 with
      | zero =>
        exact absurd (Subtype.ext hval) hPne0
      | some x y h =>
        have hx0 : x ≠ 0 := secp256k1_subgroup_x_ne_zero P x y h hval
        have he1 : (glvEndo P).1 =
            .some ((Secp256k1.beta : ZMod Secp256k1.p) * x) y (phi_nonsingular h) :=
          glvEndo_on_affine P x y h hval
        have hns2 : Secp256k1.affCurve.Nonsingular
            ((Secp256k1.beta : ZMod Secp256k1.p) ^ 2 * x) y := by
          have hsq : (Secp256k1.beta : ZMod Secp256k1.p) ^ 2 * x =
              (Secp256k1.beta : ZMod Secp256k1.p) *
                ((Secp256k1.beta : ZMod Secp256k1.p) * x) := by ring
          rw [hsq]; exact phi_nonsingular (phi_nonsingular h)
        have he2 : (glvEndo (glvEndo P)).1 =
            .some ((Secp256k1.beta : ZMod Secp256k1.p) ^ 2 * x) y hns2 := by
          rw [glvEndo_on_affine (glvEndo P) _ _ _ he1]
          exact affine_point_some_eq (by ring)
        exact ⟨x, y, h, hx0, rfl, he1, ⟨hns2, he2⟩⟩
    refine ⟨hcoords, ?_, ?_, ?_, hP1, hP2, hsumk, hsumP⟩
    · intro heq
      rw [hP1] at heq
      have hkeq : k = (Secp256k1.lam : ZMod Secp256k1.n) * k :=
        Secp256k1.smul_gen_bijective.1 heq
      have h1 : (1 : ZMod Secp256k1.n) * k = (Secp256k1.lam : ZMod Secp256k1.n) * k := by
        simpa using hkeq
      exact secp256k1_lam_primitive_cube_root.2.1 (mul_right_cancel₀ hk h1).symm
    · intro heq
      rw [hP2, hP1] at heq
      have hkeq : (Secp256k1.lam : ZMod Secp256k1.n) * k =
          (Secp256k1.lam : ZMod Secp256k1.n) ^ 2 * k :=
        Secp256k1.smul_gen_bijective.1 heq
      exact lam_ne_lam_sq (mul_right_cancel₀ hk hkeq)
    · intro heq
      rw [hP2] at heq
      have hkeq : (Secp256k1.lam : ZMod Secp256k1.n) ^ 2 * k = k :=
        Secp256k1.smul_gen_bijective.1 heq
      have h1 : (Secp256k1.lam : ZMod Secp256k1.n) ^ 2 * k = 1 * k := by
        simpa using hkeq
      exact lam_sq_ne_one (mul_right_cancel₀ hk h1)

/-- Polymorphic 3-element GLV scalar triple `{k, ωk, ω²k}` in `ZMod N`. -/
def glvTripleOrbitOf {N : ℕ} (ω k : ZMod N) : Finset (ZMod N) :=
  {k, ω * k, ω ^ 2 * k}

/-- Polymorphic set of all disjoint GLV scalar triples partitioning `(ZMod N) \ {0}`. -/
noncomputable def glvTripleOrbitsOf {N : ℕ} [Fact N.Prime] (ω : ZMod N) : Finset (Finset (ZMod N)) :=
  open Classical in
  ((Finset.univ : Finset (ZMod N)).erase 0).image (glvTripleOrbitOf ω)

/-- Polymorphic partition of `(ZMod N) \ {0}` into `(N - 1) / 3` disjoint GLV triples of exact
cardinality `3` (abstract `N` keeps kernel checking instantaneous!). -/
theorem glv_triple_orbit_partition_of {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : ZMod N) ≠ 0) :
    (∀ k : ZMod N, k ≠ 0 → (glvTripleOrbitOf ω k).card = 3) ∧
      (glvTripleOrbitsOf ω).biUnion id = (Finset.univ : Finset (ZMod N)).erase 0 ∧
      Set.PairwiseDisjoint (glvTripleOrbitsOf ω : Set (Finset (ZMod N))) id ∧
      3 * (glvTripleOrbitsOf ω).card = N - 1 ∧
      (glvTripleOrbitsOf ω).card = (N - 1) / 3 := by
  classical
  have hω3 : ω ^ 3 = 1 := glv_cubed_of_cyclotomic hω
  have hω0 : ω ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide : 3 ≠ 0)] at hω3; exact zero_ne_one hω3
  have hω1 : ω ≠ 1 := by
    intro h1; rw [h1] at hω; apply h3; linear_combination hω
  have hω21 : ω ^ 2 ≠ 1 := by
    intro h1
    apply hω1
    calc ω = ω * 1 := (mul_one _).symm
      _ = ω * ω ^ 2 := by rw [h1]
      _ = ω ^ 3 := by ring
      _ = 1 := hω3
  have hω12 : ω ≠ ω ^ 2 := by
    intro h
    have hm : ω * (1 - ω) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hm with h0 | h1
    · exact hω0 h0
    · exact hω1 (sub_eq_zero.mp h1).symm
  have hcard3 : ∀ k : ZMod N, k ≠ 0 → (glvTripleOrbitOf ω k).card = 3 := by
    intro k hk
    have h12 : k ≠ ω * k := fun h => hω1 (mul_right_cancel₀ hk (by simpa using h)).symm
    have h13 : k ≠ ω ^ 2 * k := fun h => hω21 (mul_right_cancel₀ hk (by simpa using h)).symm
    have h23 : ω * k ≠ ω ^ 2 * k := fun h => hω12 (mul_right_cancel₀ hk h)
    unfold glvTripleOrbitOf
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hmem_eq : ∀ {x y : ZMod N}, y ∈ glvTripleOrbitOf ω x →
      glvTripleOrbitOf ω y = glvTripleOrbitOf ω x := by
    intro x y hy
    have hω4 : ω ^ 4 = ω := by
      calc ω ^ 4 = ω ^ 3 * ω := by ring
        _ = ω := by rw [hω3, one_mul]
    simp only [glvTripleOrbitOf, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rfl
    · ext z
      simp only [glvTripleOrbitOf, Finset.mem_insert, Finset.mem_singleton]
      have ha : ω * (ω * x) = ω ^ 2 * x := by ring
      have hb : ω ^ 2 * (ω * x) = x := by
        calc ω ^ 2 * (ω * x) = ω ^ 3 * x := by ring
          _ = x := by rw [hω3, one_mul]
      rw [ha, hb]; tauto
    · ext z
      simp only [glvTripleOrbitOf, Finset.mem_insert, Finset.mem_singleton]
      have ha : ω * (ω ^ 2 * x) = x := by
        calc ω * (ω ^ 2 * x) = ω ^ 3 * x := by ring
          _ = x := by rw [hω3, one_mul]
      have hb : ω ^ 2 * (ω ^ 2 * x) = ω * x := by
        calc ω ^ 2 * (ω ^ 2 * x) = ω ^ 4 * x := by ring
          _ = ω * x := by rw [hω4]
      rw [ha, hb]; tauto
  have hunion : (glvTripleOrbitsOf ω).biUnion id = (Finset.univ : Finset (ZMod N)).erase 0 := by
    ext z
    simp only [Finset.mem_biUnion, id_eq, glvTripleOrbitsOf, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨O, ⟨x, hx0, rfl⟩, hzO⟩
      simp only [glvTripleOrbitOf, Finset.mem_insert, Finset.mem_singleton] at hzO
      rcases hzO with rfl | rfl | rfl
      · exact hx0
      · exact mul_ne_zero hω0 hx0
      · exact mul_ne_zero (pow_ne_zero 2 hω0) hx0
    · intro hz0
      refine ⟨glvTripleOrbitOf ω z, ⟨z, hz0, rfl⟩, ?_⟩
      simp [glvTripleOrbitOf]
  have hdisj : Set.PairwiseDisjoint (glvTripleOrbitsOf ω : Set (Finset (ZMod N))) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    simp only [Finset.mem_coe, glvTripleOrbitsOf, Finset.mem_image] at hO₁ hO₂
    rcases hO₁ with ⟨x, _, rfl⟩
    rcases hO₂ with ⟨y, _, rfl⟩
    by_contra hnd
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨z, hzx, hzy⟩
    exact hne ((hmem_eq hzx).symm.trans (hmem_eq hzy))
  have hcount : 3 * (glvTripleOrbitsOf ω).card = N - 1 := by
    have hcard_each : ∀ O ∈ glvTripleOrbitsOf ω, O.card = 3 := by
      intro O hO
      simp only [glvTripleOrbitsOf, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
        and_true] at hO
      rcases hO with ⟨x, hx0, rfl⟩
      exact hcard3 x hx0
    calc 3 * (glvTripleOrbitsOf ω).card
        = ∑ _O ∈ glvTripleOrbitsOf ω, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ O ∈ glvTripleOrbitsOf ω, O.card :=
            Finset.sum_congr rfl fun O hO => (hcard_each O hO).symm
      _ = ((glvTripleOrbitsOf ω).biUnion id).card := (Finset.card_biUnion hdisj).symm
      _ = ((Finset.univ : Finset (ZMod N)).erase 0).card := by rw [hunion]
      _ = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  exact ⟨hcard3, hunion, hdisj, hcount, by omega⟩

/-- The 3-element fixed-`y` GLV scalar triple `{k, λk, λ²k}` in `ZMod Secp256k1.n`. -/
abbrev glvTripleOrbit (k : ZMod Secp256k1.n) : Finset (ZMod Secp256k1.n) :=
  glvTripleOrbitOf (Secp256k1.lam : ZMod Secp256k1.n) k

/-- Exact set of all disjoint fixed-`y` GLV scalar triples partitioning `(ZMod n) \ {0}`. -/
noncomputable def glvTripleOrbits : Finset (Finset (ZMod Secp256k1.n)) :=
  glvTripleOrbitsOf (Secp256k1.lam : ZMod Secp256k1.n)

/-- Exact partition of `(ZMod Secp256k1.n) \ {0}` into `(n - 1) / 3` disjoint GLV triples of
exact cardinality `3`. -/
theorem secp256k1_glv_triple_orbit_partition :
    (∀ k : ZMod Secp256k1.n, k ≠ 0 →
      (glvTripleOrbitOf (Secp256k1.lam : ZMod Secp256k1.n) k).card = 3) ∧
      (glvTripleOrbitsOf (Secp256k1.lam : ZMod Secp256k1.n)).biUnion id =
        (Finset.univ : Finset (ZMod Secp256k1.n)).erase 0 ∧
      Set.PairwiseDisjoint
        (glvTripleOrbitsOf (Secp256k1.lam : ZMod Secp256k1.n) : Set (Finset (ZMod Secp256k1.n))) id ∧
      (glvTripleOrbitsOf (Secp256k1.lam : ZMod Secp256k1.n)).card = (Secp256k1.n - 1) / 3 ∧
      3 * (glvTripleOrbitsOf (Secp256k1.lam : ZMod Secp256k1.n)).card = Secp256k1.n - 1 := by
  have h := glv_triple_orbit_partition_of GLVGenericVise.lam_sq_add_lam_add_one
    GLVGenericVise.three_ne_zero_zmod_n
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2, (congrArg (3 * ·) h.2.2.2.2).trans (by decide)⟩

/-! ### GLV Scalar Sum Identity (`∈ {n, 2n}`) & Exact Triple-LSB Parity Balance -/

/-- Polymorphic integer sum `k + (ωk mod N) + (ω²k mod N)` of a GLV scalar triple. -/
def glvScalarSumOf {N : ℕ} (ω k : ZMod N) : ℕ :=
  k.val + (ω * k).val + (ω ^ 2 * k).val

/-- Polymorphic triple LSB parity XOR `LSB(k) ⊕ LSB(ωk) ⊕ LSB(ω²k)` on `ZMod N`. -/
def glvTripleLsbXorOf {N : ℕ} (ω k : ZMod N) : Bool :=
  zmodLsb k ^^ zmodLsb (ω * k) ^^ zmodLsb (ω ^ 2 * k)

/-- Polymorphic GLV scalar sum identity: for every nonzero `k : ZMod N`,
`k.val + (ωk).val + (ω²k).val ∈ {N, 2N}`. -/
theorem glv_scalar_sum_in_n_or_2n_of {N : ℕ} [Fact N.Prime] {ω : ZMod N}
    (hω : ω ^ 2 + ω + 1 = 0) {k : ZMod N} (hk : k ≠ 0) :
    glvScalarSumOf ω k = N ∨ glvScalarSumOf ω k = 2 * N := by
  have hω3 : ω ^ 3 = 1 := glv_cubed_of_cyclotomic hω
  have hω0 : ω ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide : 3 ≠ 0)] at hω3; exact zero_ne_one hω3
  have h1pos : 0 < k.val := Nat.pos_of_ne_zero fun h => hk ((ZMod.val_eq_zero k).mp h)
  have h1lt : k.val < N := ZMod.val_lt k
  have h2lt : (ω * k).val < N := ZMod.val_lt _
  have h3lt : (ω ^ 2 * k).val < N := ZMod.val_lt _
  have hcast : ((glvScalarSumOf ω k : ℕ) : ZMod N) = 0 := by
    unfold glvScalarSumOf
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    linear_combination k * hω
  have hdvd : N ∣ glvScalarSumOf ω k := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  rcases hdvd with ⟨q, hq⟩
  have hpos : 0 < glvScalarSumOf ω k := by unfold glvScalarSumOf; omega
  have hlt3 : glvScalarSumOf ω k < 3 * N := by unfold glvScalarSumOf; omega
  have hq0 : 0 < q := by
    rcases q with _ | q'
    · simp at hq; omega
    · omega
  have hq3 : q < 3 := by
    by_contra hge
    have h3 : 3 ≤ q := by omega
    have hmul : 3 * N ≤ N * q := by
      calc 3 * N = N * 3 := mul_comm _ _
        _ ≤ N * q := Nat.mul_le_mul_left _ h3
    omega
  have hq_cases : q = 1 ∨ q = 2 := by omega
  rcases hq_cases with rfl | rfl
  · left; omega
  · right; omega

/-- Polymorphic GLV negation parity-flip & zero parity-bias theorem over any odd prime `N`. -/
theorem glv_triple_lsb_exact_balance_of {N : ℕ} [Fact N.Prime] (hodd : N % 2 = 1)
    {ω : ZMod N} (hω : ω ^ 2 + ω + 1 = 0) :
    (∀ k : ZMod N, k ≠ 0 → glvScalarSumOf ω (-k) + glvScalarSumOf ω k = 3 * N) ∧
    (∀ k : ZMod N, k ≠ 0 →
      (glvTripleLsbXorOf ω k = true ↔ glvScalarSumOf ω k = N) ∧
      glvTripleLsbXorOf ω (-k) = !(glvTripleLsbXorOf ω k)) ∧
    ((Finset.univ.erase (0 : ZMod N)).filter fun k => glvTripleLsbXorOf ω k = true).card =
      (N - 1) / 2 ∧
    ((Finset.univ.erase (0 : ZMod N)).filter fun k => glvTripleLsbXorOf ω k = false).card =
      (N - 1) / 2 := by
  have hNpos : 0 < N := (Fact.out : N.Prime).pos
  have hω3 : ω ^ 3 = 1 := glv_cubed_of_cyclotomic hω
  have hω0 : ω ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide : 3 ≠ 0)] at hω3; exact zero_ne_one hω3
  have hneg_sum : ∀ k : ZMod N, k ≠ 0 →
      glvScalarSumOf ω (-k) + glvScalarSumOf ω k = 3 * N := by
    intro k hk
    have h1 := zmod_val_neg_add_val hk
    have h2 := zmod_val_neg_add_val (mul_ne_zero hω0 hk)
    have h3 := zmod_val_neg_add_val (mul_ne_zero (pow_ne_zero 2 hω0) hk)
    have hm2 : ω * (-k) = -(ω * k) := by ring
    have hm3 : ω ^ 2 * (-k) = -(ω ^ 2 * k) := by ring
    unfold glvScalarSumOf
    rw [hm2, hm3]
    omega
  have hxor_mod : ∀ a b c : ℕ,
      ((a % 2 == 1) ^^ (b % 2 == 1) ^^ (c % 2 == 1)) = ((a + b + c) % 2 == 1) := by
    intro a b c
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
      have hsum : (a + b + c) % 2 = (a % 2 + b % 2 + c % 2) % 2 := by omega
    all_goals simp [hsum, ha, hb, hc]
  have hparity : ∀ k : ZMod N, k ≠ 0 →
      (glvTripleLsbXorOf ω k = true ↔ glvScalarSumOf ω k = N) ∧
      glvTripleLsbXorOf ω (-k) = !(glvTripleLsbXorOf ω k) := by
    intro k hk
    have hx_eq : glvTripleLsbXorOf ω k = (glvScalarSumOf ω k % 2 == 1) := by
      unfold glvTripleLsbXorOf zmodLsb glvScalarSumOf
      exact hxor_mod _ _ _
    have hcases := glv_scalar_sum_in_n_or_2n_of hω hk
    have hiff : glvTripleLsbXorOf ω k = true ↔ glvScalarSumOf ω k = N := by
      rw [hx_eq]
      rcases hcases with h1 | h2
      · rw [h1, hodd]; simp
      · rw [h2]
        have heven : (2 * N) % 2 = 0 := by omega
        have hne : 2 * N ≠ N := by omega
        simp [heven, hne]
    have hflip : glvTripleLsbXorOf ω (-k) = !(glvTripleLsbXorOf ω k) := by
      have hx_neg : glvTripleLsbXorOf ω (-k) = (glvScalarSumOf ω (-k) % 2 == 1) := by
        unfold glvTripleLsbXorOf zmodLsb glvScalarSumOf
        exact hxor_mod _ _ _
      have hs := hneg_sum k hk
      rw [hx_eq, hx_neg]
      rcases hcases with h1 | h2
      · have hneg2 : glvScalarSumOf ω (-k) = 2 * N := by omega
        rw [h1, hneg2, hodd]
        have heven : (2 * N) % 2 = 0 := by omega
        simp [heven]
      · have hneg1 : glvScalarSumOf ω (-k) = N := by omega
        rw [h2, hneg1, hodd]
        have heven : (2 * N) % 2 = 0 := by omega
        simp [heven]
    exact ⟨hiff, hflip⟩
  let S := (Finset.univ : Finset (ZMod N)).erase 0
  let St := S.filter fun k => glvTripleLsbXorOf ω k = true
  let Sf := S.filter fun k => glvTripleLsbXorOf ω k = false
  have hcard_eq : St.card = Sf.card := by
    refine Finset.card_bij (fun k _ => -k) ?_ ?_ ?_
    · intro k hk
      simp only [St, Sf, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
      refine ⟨neg_ne_zero.mpr hk.1, ?_⟩
      rw [(hparity k hk.1).2, hk.2]; rfl
    · intro k₁ _ k₂ _ heq
      exact neg_inj.mp heq
    · intro k hk
      simp only [Sf, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hk
      refine ⟨-k, ?_, neg_neg k⟩
      simp only [St, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨neg_ne_zero.mpr hk.1, ?_⟩
      rw [(hparity k hk.1).2, hk.2]; rfl
  have hsum_card : St.card + Sf.card = N - 1 := by
    have hdisj : Disjoint St Sf := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      simp_all
    have hunion : St ∪ Sf = S := by
      ext k
      simp only [St, Sf, Finset.mem_union, Finset.mem_filter]
      cases glvTripleLsbXorOf ω k <;> tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  have hSt : St.card = (N - 1) / 2 := by omega
  have hSf : Sf.card = (N - 1) / 2 := by omega
  exact ⟨hneg_sum, hparity, hSt, hSf⟩

/-- The integer sum `k + (λk mod n) + (λ²k mod n)` of a `secp256k1` GLV scalar triple. -/
abbrev glvScalarSum (k : ZMod Secp256k1.n) : ℕ :=
  glvScalarSumOf (Secp256k1.lam : ZMod Secp256k1.n) k

/-- Triple LSB parity XOR `LSB(k) ⊕ LSB(λk) ⊕ LSB(λ²k)` on `ZMod Secp256k1.n`. -/
abbrev glvTripleLsbXor (k : ZMod Secp256k1.n) : Bool :=
  glvTripleLsbXorOf (Secp256k1.lam : ZMod Secp256k1.n) k

/-- **GLV Scalar Sum Identity (`secp256k1_glv_scalar_sum_in_n_or_2n`):**
For every nonzero scalar `k : ZMod Secp256k1.n` (equivalently every `k ∈ {1, ..., n - 1}`), the
integer sum `k + (λk mod n) + (λ²k mod n)` lies strictly in `{n, 2n}` (never `0` or `3n`!). -/
theorem secp256k1_glv_scalar_sum_in_n_or_2n {k : ZMod Secp256k1.n} (hk : k ≠ 0) :
    glvScalarSum k = Secp256k1.n ∨ glvScalarSum k = 2 * Secp256k1.n :=
  glv_scalar_sum_in_n_or_2n_of GLVGenericVise.lam_sq_add_lam_add_one hk

/-- Pure-`ℕ` form of `secp256k1_glv_scalar_sum_in_n_or_2n` for `1 ≤ k < Secp256k1.n`. -/
theorem secp256k1_glv_scalar_sum_nat_in_n_or_2n {k : ℕ} (hk0 : 0 < k) (hklt : k < Secp256k1.n) :
    k + (Secp256k1.lam * k) % Secp256k1.n + (Secp256k1.lam ^ 2 * k) % Secp256k1.n = Secp256k1.n ∨
    k + (Secp256k1.lam * k) % Secp256k1.n + (Secp256k1.lam ^ 2 * k) % Secp256k1.n = 2 * Secp256k1.n := by
  have hk_ne : (k : ZMod Secp256k1.n) ≠ 0 := by
    intro h0
    have hdvd : Secp256k1.n ∣ k := (ZMod.natCast_eq_zero_iff k Secp256k1.n).mp h0
    have hle := Nat.le_of_dvd hk0 hdvd
    omega
  have h := secp256k1_glv_scalar_sum_in_n_or_2n hk_ne
  unfold glvScalarSum glvScalarSumOf at h
  have h1 : ((k : ZMod Secp256k1.n)).val = k := ZMod.val_natCast_of_lt hklt
  have h2 : ((Secp256k1.lam : ZMod Secp256k1.n) * (k : ZMod Secp256k1.n)).val =
      (Secp256k1.lam * k) % Secp256k1.n := by
    rw [← Nat.cast_mul, ZMod.val_natCast]
  have h3 : ((Secp256k1.lam : ZMod Secp256k1.n) ^ 2 * (k : ZMod Secp256k1.n)).val =
      (Secp256k1.lam ^ 2 * k) % Secp256k1.n := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_natCast]
  rwa [h1, h2, h3] at h

theorem secp256k1_n_mod_two : Secp256k1.n % 2 = 1 := by decide

/-- **Exact GLV Negation Parity-Flip & Zero Parity Bias (`secp256k1_glv_triple_lsb_exact_balance`):**
For every nonzero scalar `k : ZMod Secp256k1.n`:
1. `glvScalarSum (-k) + glvScalarSum k = 3 * n`, so negation swaps `{n}` and `{2n}`.
2. `glvTripleLsbXor k = true ↔ glvScalarSum k = n`, and `glvTripleLsbXor (-k) = !(glvTripleLsbXor k)`.
3. Consequently, the sets of nonzero scalars with odd vs. even triple-LSB parity have **exact
   equal cardinality** `(n - 1) / 2` (explaining `Parity Bias = 0.00000` in `eraser-results.md`!). -/
theorem secp256k1_glv_triple_lsb_exact_balance :
    (∀ k : ZMod Secp256k1.n, k ≠ 0 → glvScalarSum (-k) + glvScalarSum k = 3 * Secp256k1.n) ∧
    (∀ k : ZMod Secp256k1.n, k ≠ 0 →
      (glvTripleLsbXor k = true ↔ glvScalarSum k = Secp256k1.n) ∧
      glvTripleLsbXor (-k) = !(glvTripleLsbXor k)) ∧
    ((Finset.univ.erase (0 : ZMod Secp256k1.n)).filter fun k => glvTripleLsbXor k = true).card =
      (Secp256k1.n - 1) / 2 ∧
    ((Finset.univ.erase (0 : ZMod Secp256k1.n)).filter fun k => glvTripleLsbXor k = false).card =
      (Secp256k1.n - 1) / 2 :=
  glv_triple_lsb_exact_balance_of secp256k1_n_mod_two GLVGenericVise.lam_sq_add_lam_add_one

/-! ### Constructive GLV 3-Output `Cslib` Circuit Coupling (`513 → 3`) -/

/-- Coordinate-level specification of `(b, (x, y)) ↦ (b, (c * x, y))` on `PointTri`. -/
def glvTriSpec (c : Fp) (t : PointTri) : PointTri :=
  (t.1, (c * t.2.1, t.2.2))

theorem glvTriSpec_beta_correct (P : Secp256k1.Subgroup) :
    glvTriSpec (Secp256k1.beta : Fp) (pointTriple P) = pointTriple (glvEndo P) := by
  unfold glvTriSpec pointTriple
  rw [glvEndo_eq_phiPoint]
  cases hP : P.1 with
  | zero =>
    change (false, (Secp256k1.beta : Fp) * 0, 0) = (false, 0, 0)
    rw [mul_zero]
  | some x y h => rfl

theorem glvTriSpec_betaSq_correct (P : Secp256k1.Subgroup) :
    glvTriSpec ((Secp256k1.beta : Fp) ^ 2) (pointTriple P) = pointTriple (glvEndo (glvEndo P)) := by
  unfold glvTriSpec pointTriple
  rw [glvEndo_eq_phiPoint, glvEndo_eq_phiPoint]
  cases hP : P.1 with
  | zero =>
    change (false, (Secp256k1.beta : Fp) ^ 2 * 0, 0) = (false, 0, 0)
    rw [mul_zero]
  | some x y h =>
    change (true, (Secp256k1.beta : Fp) ^ 2 * x, y) =
      (true, (Secp256k1.beta : Fp) * ((Secp256k1.beta : Fp) * x), y)
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    ring

/-- Explicit concrete gate budget for a single GLV endomorphism circuit (`x ↦ c * x mod p`,
passing infinity bit and `y`-coordinate untouched at 0 gates). -/
def glvPhiBudget : ℕ := 256 + mulModPBudget

/-- Total explicit additive gate overhead for the GLV 3-output circuit coupling
(`P ↦ ![f(P), f(φ(P)), f(φ²(P))]`). -/
def glvTripleOverhead : ℕ := 2 * glvPhiBudget

theorem glvPhiBudget_eq : glvPhiBudget = 4268544 := by
  unfold glvPhiBudget
  rw [mulModPBudget_eq]

theorem glvTripleOverhead_eq : glvTripleOverhead = 8537088 := by
  unfold glvTripleOverhead
  rw [glvPhiBudget_eq]

theorem glvTripleOverhead_lt : glvTripleOverhead < 2 ^ 24 := by
  rw [glvTripleOverhead_eq]
  decide

/-- Verified `Checked` circuit for `(b, (x, y)) ↦ (b, (c * x, y))` using one `mulModP` and `0` gates
on `b` and `y`. -/
def glvTriChecked (c : Fp) :
    Checked pointTriEnc pointTriEnc (glvTriSpec c) glvPhiBudget :=
  let getB : Checked pointTriEnc word (fun t : PointTri => t.1) 0 := Checked.fst
  let getX : Checked pointTriEnc fpBits (fun t : PointTri => t.2.1) 0 := Checked.snd.seq Checked.fst
  let getY : Checked pointTriEnc fpBits (fun t : PointTri => t.2.2) 0 := Checked.snd.seq Checked.snd
  let cMulX : Checked pointTriEnc fpBits (fun t : PointTri => c * t.2.1) glvPhiBudget :=
    (((Checked.const fpBits c).pair getX).seq (mul fpBound)).cost
      (by simp only [glvPhiBudget, mulModPBudget]; omega)
  (getB.pair (cMulX.pair getY)).cost (by omega)

/-- Verified `Checked` circuit for `φ : P ↦ glvEndo P` on `encodeSecpPoint`. -/
def glvPhiChecked :
    Checked encodeSecpPoint encodeSecpPoint glvEndo glvPhiBudget :=
  ⟨(glvTriChecked (Secp256k1.beta : Fp)).circuit, fun P => by
    rw [encodeSecpPoint_eq_prodEnc, (glvTriChecked (Secp256k1.beta : Fp)).eval_eq,
      glvTriSpec_beta_correct, ← encodeSecpPoint_eq_prodEnc],
    (glvTriChecked (Secp256k1.beta : Fp)).size_le⟩

/-- Verified `Checked` circuit for `φ² : P ↦ glvEndo (glvEndo P)` on `encodeSecpPoint`
(directly multiplying `x` by `β² mod p` in a single `mulModP`). -/
def glvPhiSqChecked :
    Checked encodeSecpPoint encodeSecpPoint (fun P => glvEndo (glvEndo P)) glvPhiBudget :=
  ⟨(glvTriChecked ((Secp256k1.beta : Fp) ^ 2)).circuit, fun P => by
    rw [encodeSecpPoint_eq_prodEnc, (glvTriChecked ((Secp256k1.beta : Fp) ^ 2)).eval_eq,
      glvTriSpec_betaSq_correct, ← encodeSecpPoint_eq_prodEnc],
    (glvTriChecked ((Secp256k1.beta : Fp) ^ 2)).size_le⟩

/-- Concrete `Cslib` Boolean circuit (`513 → 513`) computing the `secp256k1` GLV endomorphism `φ`. -/
def glvPhiCircuit : BoolCircuit 513 513 := glvPhiChecked.circuit

/-- Concrete `Cslib` Boolean circuit (`513 → 513`) computing `φ²` on `secp256k1`. -/
def glvPhiSqCircuit : BoolCircuit 513 513 := glvPhiSqChecked.circuit

theorem glvPhiCircuit_eval (P : Secp256k1.Subgroup) :
    evalBool glvPhiCircuit (encodeSecpPoint P) = encodeSecpPoint (glvEndo P) :=
  glvPhiChecked.eval_eq P

theorem glvPhiSqCircuit_eval (P : Secp256k1.Subgroup) :
    evalBool glvPhiSqCircuit (encodeSecpPoint P) = encodeSecpPoint (glvEndo (glvEndo P)) :=
  glvPhiSqChecked.eval_eq P

theorem glvPhiCircuit_size_le : glvPhiCircuit.size ≤ glvPhiBudget := glvPhiChecked.size_le

theorem glvPhiSqCircuit_size_le : glvPhiSqCircuit.size ≤ glvPhiBudget := glvPhiSqChecked.size_le

/-- Constructive 3-output `Cslib` GLV-coupled circuit `BoolCircuit 513 3` built from any
single-bit `BoolCircuit 513 1`: outputs `(C(P), C(φ(P)), C(φ²(P)))`. -/
def glvTripleCircuit (C : BoolCircuit 513 1) : BoolCircuit 513 3 :=
  (C.append (C.comp glvPhiCircuit)).append (C.comp glvPhiSqCircuit)

theorem glvTripleCircuit_size_le (C : BoolCircuit 513 1) :
    (glvTripleCircuit C).size ≤ 3 * C.size + glvTripleOverhead := by
  unfold glvTripleCircuit glvTripleOverhead
  simp only [Circuit.size_append, Circuit.size_comp]
  have h1 := glvPhiCircuit_size_le
  have h2 := glvPhiSqCircuit_size_le
  omega

theorem glvTripleCircuit_eval (C : BoolCircuit 513 1) (P : Secp256k1.Subgroup) :
    evalBool (glvTripleCircuit C) (encodeSecpPoint P) =
      ![evalBool C (encodeSecpPoint P) 0,
        evalBool C (encodeSecpPoint (glvEndo P)) 0,
        evalBool C (encodeSecpPoint (glvEndo (glvEndo P))) 0] := by
  have hev : evalBool (glvTripleCircuit C) (encodeSecpPoint P) =
      Fin.append
        (Fin.append (evalBool C (encodeSecpPoint P))
          (evalBool C (encodeSecpPoint (glvEndo P))))
        (evalBool C (encodeSecpPoint (glvEndo (glvEndo P)))) := by
    unfold glvTripleCircuit evalBool
    simp only [Circuit.eval_append, Circuit.eval_comp]
    change Fin.append
        (Fin.append (evalBool C (encodeSecpPoint P))
          (evalBool C (evalBool glvPhiCircuit (encodeSecpPoint P))))
        (evalBool C (evalBool glvPhiSqCircuit (encodeSecpPoint P))) = _
    rw [glvPhiCircuit_eval, glvPhiSqCircuit_eval]
    rfl
  rw [hev]
  funext i
  fin_cases i
  · change Fin.append _ _ (Fin.castAdd 1 (Fin.castAdd 1 (0 : Fin 1))) = _
    rw [Fin.append_left, Fin.append_left]
    rfl
  · change Fin.append _ _ (Fin.castAdd 1 (Fin.natAdd 1 (0 : Fin 1))) = _
    rw [Fin.append_left, Fin.append_right]
    rfl
  · change Fin.append _ _ (Fin.natAdd 2 (0 : Fin 1)) = _
    rw [Fin.append_right]
    rfl

/-- **GLV 3-Output `Cslib` Circuit Coupling Theorem (`secp256k1_glv_triple_circuit_from_single_bit`):**
Any `Cslib` `BoolCircuit 513 1` computing a single-bit predicate `f : Secp256k1.Subgroup → Bool`
(such as `LSB(D(P))`) compiles constructively into a `BoolCircuit 513 3` computing the fixed-`y`
GLV triple `P ↦ ![f P, f (φ P), f (φ² P)]` with explicit gate count
`≤ 3 * C.size + glvTripleOverhead` (`glvTripleOverhead = 8,537,088 < 2 ^ 24`). -/
theorem secp256k1_glv_triple_circuit_from_single_bit
    (f : Secp256k1.Subgroup → Bool) (C : BoolCircuit 513 1)
    (hC : ∀ P : Secp256k1.Subgroup, evalBool C (encodeSecpPoint P) 0 = f P) :
    ∃ C₃ : BoolCircuit 513 3,
      C₃.size ≤ 3 * C.size + glvTripleOverhead ∧
      ∀ P : Secp256k1.Subgroup,
        evalBool C₃ (encodeSecpPoint P) =
          ![f P, f (glvEndo P), f (glvEndo (glvEndo P))] := by
  refine ⟨glvTripleCircuit C, glvTripleCircuit_size_le C, fun P => ?_⟩
  rw [glvTripleCircuit_eval, hC P, hC (glvEndo P), hC (glvEndo (glvEndo P))]

/-- Canonical `LSB(D(P))` predicate on `Secp256k1.Subgroup`. -/
noncomputable def secpLsb (P : Secp256k1.Subgroup) : Bool :=
  zmodLsb (Secp256k1.scalarEquiv.symm P)

theorem secpLsb_smul_gen (k : ZMod Secp256k1.n) :
    secpLsb (k • Secp256k1.gen) = zmodLsb k := by
  unfold secpLsb
  have h : Secp256k1.scalarEquiv.symm (k • Secp256k1.gen) = k :=
    Secp256k1.scalarEquiv.symm_apply_apply k
  rw [h]

/-- Instantiation on Bitcoin's `LSB(D(P))` predicate: any `C : BoolCircuit 513 1` computing
`LSB(D(P))` compiles into a 3-output circuit computing
`k • G ↦ ![LSB(k), LSB(λk), LSB(λ²k)]` of size `≤ 3 * C.size + glvTripleOverhead`. -/
theorem secp256k1_glv_triple_lsb_circuit (C : BoolCircuit 513 1)
    (hC : ∀ k : ZMod Secp256k1.n, evalBool C (encodeSecpPoint (k • Secp256k1.gen)) 0 = zmodLsb k) :
    ∃ C₃ : BoolCircuit 513 3,
      C₃.size ≤ 3 * C.size + glvTripleOverhead ∧
      ∀ k : ZMod Secp256k1.n,
        evalBool C₃ (encodeSecpPoint (k • Secp256k1.gen)) =
          ![zmodLsb k, zmodLsb ((Secp256k1.lam : ZMod Secp256k1.n) * k),
            zmodLsb ((Secp256k1.lam : ZMod Secp256k1.n) ^ 2 * k)] := by
  have hC' : ∀ P : Secp256k1.Subgroup, evalBool C (encodeSecpPoint P) 0 = secpLsb P := by
    intro P
    obtain ⟨k, rfl⟩ := Secp256k1.smul_gen_bijective.2 P
    rw [hC k, secpLsb_smul_gen]
  obtain ⟨C₃, hsz, hev⟩ := secp256k1_glv_triple_circuit_from_single_bit secpLsb C hC'
  refine ⟨C₃, hsz, fun k => ?_⟩
  rw [hev (k • Secp256k1.gen)]
  have h1 : glvEndo (k • Secp256k1.gen) =
      ((Secp256k1.lam : ZMod Secp256k1.n) * k) • Secp256k1.gen := by
    simp [glvEndo, mul_smul]
  have h2 : glvEndo (glvEndo (k • Secp256k1.gen)) =
      ((Secp256k1.lam : ZMod Secp256k1.n) ^ 2 * k) • Secp256k1.gen := by
    rw [h1]
    change (Secp256k1.lam : ZMod Secp256k1.n) •
      (((Secp256k1.lam : ZMod Secp256k1.n) * k) • Secp256k1.gen) = _
    rw [smul_smul]
    congr 1
    ring
  rw [h2, h1, secpLsb_smul_gen, secpLsb_smul_gen, secpLsb_smul_gen]

/-- Contrapositive GLV multi-output floor transfer: any `3 * S + glvTripleOverhead` gate floor on
the 3-output GLV triple map immediately implies a gate floor `S` on the single-bit predicate `f`. -/
theorem secp256k1_glv_triple_floor_to_single_bit
    (f : Secp256k1.Subgroup → Bool) (S : ℕ)
    (hFloor : ∀ C₃ : BoolCircuit 513 3,
      (∀ P : Secp256k1.Subgroup,
        evalBool C₃ (encodeSecpPoint P) = ![f P, f (glvEndo P), f (glvEndo (glvEndo P))]) →
      3 * S + glvTripleOverhead ≤ C₃.size)
    (C : BoolCircuit 513 1)
    (hC : ∀ P : Secp256k1.Subgroup, evalBool C (encodeSecpPoint P) 0 = f P) :
    S ≤ C.size := by
  obtain ⟨C₃, hsz, hev⟩ := secp256k1_glv_triple_circuit_from_single_bit f C hC
  have hge := hFloor C₃ hev
  omega

/-! ## Section 4 — Honest Scope & Non-Naturality Note (Respecting Eraser-Test Revision) -/

/-- **Equivariant-Cut Width Floor (`equivariant_cut_circuit_width_floor`):**
Suppose ANY non-constant function `F : ZMod n → Z` (for instance `secp256k1` discrete log or even
a single non-constant bit such as `LSB(D(P))`) factors through an `r`-bit intermediate wire cut
`h : ZMod n → (Fin r → Bool)` (`F = post ∘ h`) that maintains zero equivariance defect
(`equivDefect h g = 0` for some binary combiner `g`). On any prime-order group `ZMod n`, this
forces `n ≤ 2 ^ r` — and on Bitcoin's `secp256k1`, **`256 ≤ r`**! -/
theorem equivariant_cut_circuit_width_floor
    {n r : ℕ} (hn : Nat.Prime n) {Z : Type*}
    (F : ZMod n → Z) (hF : ∃ a b : ZMod n, F a ≠ F b)
    (h : ZMod n → (Fin r → Bool)) (post : (Fin r → Bool) → Z)
    (hfactor : ∀ x : ZMod n, F x = post (h x))
    (g : (Fin r → Bool) → (Fin r → Bool) → (Fin r → Bool))
    (hdef : haveI : NeZero n := ⟨hn.ne_zero⟩; equivDefect h g = 0) :
    n ≤ 2 ^ r := by
  have : NeZero n := ⟨hn.ne_zero⟩
  rcases (zero_defect_cut_forces_subgroup_or_constant hn h g hdef).2.1 with hconst | hinj
  · rcases hF with ⟨a, b, hab⟩
    exfalso
    apply hab
    rw [hfactor a, hfactor b, hconst a, hconst b]
  · have hle := Fintype.card_le_of_injective h hinj
    simpa only [ZMod.card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hle

/-- Specialization to Bitcoin's `secp256k1`: every zero-defect `r`-bit equivariant wire cut
factoring any non-constant function of the discrete log must have width `256 ≤ r`. -/
theorem secp256k1_equivariant_cut_width_ge_256
    {r : ℕ} {Z : Type*}
    (F : ZMod Secp256k1.n → Z) (hF : ∃ a b : ZMod Secp256k1.n, F a ≠ F b)
    (h : ZMod Secp256k1.n → (Fin r → Bool)) (post : (Fin r → Bool) → Z)
    (hfactor : ∀ x : ZMod Secp256k1.n, F x = post (h x))
    (g : (Fin r → Bool) → (Fin r → Bool) → (Fin r → Bool))
    (hdef : equivDefect h g = 0) :
    256 ≤ r := by
  have hle : Secp256k1.n ≤ 2 ^ r :=
    equivariant_cut_circuit_width_floor Secp256k1.n_prime F hF h post hfactor g hdef
  by_contra hlt
  have hr : r ≤ 255 := by omega
  have hpow : 2 ^ r ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hgt : 2 ^ 255 < Secp256k1.n := secp256k1_two_pow_255_lt_n
  omega

/-- **Honest Scope Witness (`nonequivariant_zero_gate_witness`):**
General Boolean circuits are *not* forced to keep internal wires equivariant. Even the **0-gate**
identity wiring circuit `Circuit.wiring Boolean.signature id : BoolCircuit 256 256` computes the
exact group homomorphism `id : ZMod Secp256k1.n → ZMod Secp256k1.n` on canonical 256-bit scalar
encodings, yet its bit-0 wire (`LSB(x)`) has equivariance defect **`≥ Secp256k1.n - 1 > 2 ^ 255`**
against **every** binary combiner `g : Bool → Bool → Bool`! Thus Sections 1–2 establish an
unconditional obstruction against *equivariant / homomorphic-cut* computation models (cleanly
explaining prime-order simplicity vs. Pohlig–Hellman), not an automatic lower bound on arbitrary
non-equivariant Boolean circuits. -/
theorem nonequivariant_zero_gate_witness :
    let C : BoolCircuit 256 256 := Circuit.wiring Boolean.signature id
    C.size = 0 ∧
      (∀ x : ZMod Secp256k1.n,
        (decodeNat (evalBool C (encodeNat 256 x.val)) : ZMod Secp256k1.n) = x) ∧
      (∀ g : Bool → Bool → Bool,
        2 ^ 255 < equivDefect (fun x : ZMod Secp256k1.n =>
          evalBool C (encodeNat 256 x.val) ⟨0, by decide⟩) g) := by
  let C : BoolCircuit 256 256 := Circuit.wiring Boolean.signature id
  refine ⟨rfl, ?_, ?_⟩
  · intro x
    change (decodeNat (encodeNat 256 x.val) : ZMod Secp256k1.n) = x
    rw [decodeNat_encodeNat 256 x.val ((ZMod.val_lt x).trans Secp256k1.n_bit_bounds.2),
      ZMod.natCast_zmod_val]
  · intro g
    let wire0 : ZMod Secp256k1.n → Bool :=
      fun x => evalBool C (encodeNat 256 x.val) ⟨0, by decide⟩
    have hnc : ∃ a b : ZMod Secp256k1.n, wire0 a ≠ wire0 b := by
      refine ⟨0, 1, ?_⟩
      change (0 : ZMod Secp256k1.n).val.testBit 0 ≠ (1 : ZMod Secp256k1.n).val.testBit 0
      rw [ZMod.val_zero, ZMod.val_one]
      decide
    have hbd := (bool_equivDefect_floor Secp256k1.n_prime (by decide : 3 ≤ Secp256k1.n)
      wire0 hnc g).2.1
    have hgt : 2 ^ 255 < Secp256k1.n - 1 := by decide
    exact lt_of_lt_of_le hgt hbd

/-- **Unified `secp256k1` Equivariant-Cut & GLV Headline Summary
(`secp256k1_equivariant_cut_and_glv_summary`):**
Packages the four main verified results of Sketch 02 on Bitcoin's `secp256k1`:
1. Zero non-trivial exact homomorphic cuts of width `≤ 255` bits (`I = 0`).
2. Quantitative stability floor `Secp256k1.n ≤ 2 ^ r * (equivDefect h g + 1)` for every
   non-constant `r`-bit cut `h : ZMod Secp256k1.n → (Fin r → Bool)` and every combiner `g`.
3. Exact GLV scalar triple sum in `{n, 2n}` with zero LSB-triple parity bias and constructive
   `Cslib` 3-output circuit reduction with additive overhead `glvTripleOverhead = 8,537,088 < 2^24`.
4. Exact scope boundary: zero-defect equivariant cuts require `≥ 256` bits, whereas a 0-gate
   non-equivariant circuit computes `id` via 1-bit wires of defect `> 2 ^ 255`. -/
theorem secp256k1_equivariant_cut_and_glv_summary :
    (∀ (r : ℕ), r ≤ 255 → ∀ (H : Type) [AddGroup H] [Fintype H],
      Fintype.card H ≤ 2 ^ r → ∀ φ : Secp256k1.Subgroup →+ H,
        (∀ P, φ P = 0)) ∧
    (∀ (r : ℕ) (h : ZMod Secp256k1.n → (Fin r → Bool)),
      (∃ a b, h a ≠ h b) → ∀ g,
        Secp256k1.n ≤ 2 ^ r * (equivDefect h g + 1)) ∧
    (∀ (k : ZMod Secp256k1.n), k ≠ 0 →
      glvScalarSum k = Secp256k1.n ∨ glvScalarSum k = 2 * Secp256k1.n) ∧
    (glvTripleOverhead = 8537088 ∧ glvTripleOverhead < 2 ^ 24) ∧
    (∀ (f : Secp256k1.Subgroup → Bool) (C : BoolCircuit 513 1),
      (∀ P, evalBool C (encodeSecpPoint P) 0 = f P) →
      ∃ C₃ : BoolCircuit 513 3,
        C₃.size ≤ 3 * C.size + glvTripleOverhead ∧
        ∀ P, evalBool C₃ (encodeSecpPoint P) =
          ![f P, f (glvEndo P), f (glvEndo (glvEndo P))]) := by
  refine ⟨?_, ?_, ?_, ⟨glvTripleOverhead_eq, glvTripleOverhead_lt⟩, ?_⟩
  · intro r hr H _ _ hcard φ
    exact (secp256k1_no_nontrivial_homomorphic_cut_lt_256_bits hr hcard φ).1
  · intro r h hnc g
    have hbd := (approx_homomorphic_cut_defect_floor Secp256k1.n_prime
      (by decide : 3 ≤ Secp256k1.n) h hnc g).1
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hbd
  · intro k hk
    exact secp256k1_glv_scalar_sum_in_n_or_2n hk
  · intro f C hC
    exact secp256k1_glv_triple_circuit_from_single_bit f C hC

end RhoFloor.EquivariantCutFloor
