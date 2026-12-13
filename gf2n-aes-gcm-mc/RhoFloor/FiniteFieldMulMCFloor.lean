module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic
public import RhoFloor.MulMCSuperLogStarFloor
public import RhoFloor.MulMCBoundedDepthLinearFloor

/-!
# Wave 44B (Sketch 74): Finite-Field Multiplication `GF(2^n)` (`AES` `𝔽_{2^8}`, `GCM` `𝔽_{2^{128}}`, Binary Curves `B-233` / `B-283`) — Unrestricted `MC(GF2nMul_n) ≥ 2n - 1` (and `≥ 2n` for `3 ≤ n ≤ 9`, Exact `MC(GF(2^2)) = 3`, `MC(GF(2^3)) = 6`, `AES ≥ 16`), Arbitrary-Depth `deg ≤ 2` Griesmer (`3n - O(log n)`), Elias–Bassalygo (`≥ 3.28 n`), Zero-Spectral MRRW1 (`≥ 3.522 n` Matching Bshouty–Kaminski!), Kernel-Certified Delsarte Crypto Floors (`AES ≥ 20`, `GCM ≥ 425`, `B-233 ≥ 790`, `B-283 ≥ 964`), & `d_nl = 2` Exact `n ± ε n` Layer Bottleneck

Self-contained Lean 4 formalization importing ONLY Mathlib, `RhoFloor.MulMCSuperLogStarFloor`, and
`RhoFloor.MulMCBoundedDepthLinearFloor` (`0 sorry`, `0 native_decide`, `0 bv_decide`, axioms strictly
`⊆ [propext, Classical.choice, Quot.sound]`).

## Headline Results
1. **Core Algebra (`fieldMulQuad_quadRank_eq_two_n`, `gf2nMul_eq_fieldMulBool`):**
   Basis-independent (`fieldMulBool`) and polynomial-modulus (`gf2nMul P n`) finite-field multiplication
   over ANY degree-`n` field extension `K / 𝔽₂` (covering polynomial, normal, dual, and Canright tower
   bases simultaneously), with EXACT full alternating polar rank `quadRank(q_λ) = 2 * n` for every
   nonzero linear functional `λ : K →ₗ 𝔽₂` and exact ambient dimension `r₁ = n`.
2. **Track 1 — Unrestricted Non-Bilinear `MC` & `C_{B_2}^{nl}` Floors:**
   - Universal Min-Rank Theorem (`mc_ge_r1_add_d0_sub_1`): ANY quadratic map with `r₁` independent outputs
     mod `Aff` and minimum nonzero polar rank `≥ 2 * d₀` has `MC(F) ≥ r₁ + d₀ - 1` and `C_{B_2}^{nl}(F) ≥ r₁ + d₀ - 1`.
   - All-`n` Unrestricted Finite-Field Floor (`mc_gf2nMul_ge_two_n_sub_1`, `b2_nl_gf2nMul_ge_two_n_sub_1`):
     **`MC(GF2nMul_n) ≥ 2n - 1`** and **`C_{B_2}^{nl}(GF2nMul_n) ≥ 2n - 1`** for ALL `n ≥ 1` and ALL irreducible `P`.
   - Slack-1 Deg-3 Impossibility (`slack1_isQuad_of_rk2Span_eq_aff`) + Even-Parity Kernel-Inversion Obstruction:
     **BREAKTHROUGH** unrestricted **`MC(GF2nMul_n) ≥ 2n`** for ALL **`3 ≤ n ≤ 9`** (zero SAT, pure algebra!),
     including **`AES GF(2^8) ≥ 16`** (`+1` over `2n - 1 = 15`), **`GF(2^4) ≥ 8`**, and
     **EXACT UNRESTRICTED `MC(GF(2^2)) = 3`** and **`MC(GF(2^3)) = 6`** (`mc_gf2_2_eq_3`, `mc_gf2_3_eq_6`),
     plus kernel-verified `GF(2^4) ≤ 9` and `24`-`AND` `𝔽₄`-CRT `AES GF(2^8) ≤ 24` circuits!
3. **Track 2 — Arbitrary-Depth Non-Bilinear `deg ≤ 2` Coding Floors:**
   - Zero-short-codeword `[m, n, ≥ n]` code extraction (`fieldMulBool_deg2_to_linear_code`).
   - Plotkin (`2n - 1`, `2n` for `n ≥ 3`).
   - Elementary Griesmer bound (`griesmer_bound`) + exact Legendre-popcount identity
     `g(n, n) = 3n - 2 - popcount(n - 1)` yielding **`3n - ⌈log₂ n⌉ - 2 ≤ MC_{deg ≤ 2}(GF2nMul_n)`** for ALL `n ≥ 1`.
   - Elias–Bassalygo (`fieldMulBool_deg2_elias_bassalygo_linear`): **`82 * n ≤ 25 * m + O(log m)`** (`≥ 3.280 n`).
   - Zero-Spectral MRRW1 (`fieldMulBool_deg2_mrrw1_floor`): **`1761 * n ≤ 500 * m`** (`≥ 3.522 n` for large `n`,
     matching & beating Bshouty–Kaminski's `3.52 n` bilinear record for arbitrary-depth non-bilinear `deg ≤ 2` circuits!).
   - Pure-`ℕ` Radial Inner-Product Delsarte Engine + parity-check extension certifying in the Lean kernel:
     **`GF(2^7) ≥ 18`**, **`AES GF(2^8) ≥ 20`** (exact linear-code optimum!), **`GF(2^{16}) ≥ 45`**,
     **`GCM GF(2^{128}) ≥ 425`**, **`NIST B-233 ≥ 790`**, **`NIST B-283 ≥ 964`**!
4. **Track 3 — Multiplicative-Depth-2 (`d_nl ≤ 2`) Exact `n ± ε n` Layer Bottleneck & `2.5 n` Phase Transition:**
   - Layer-1 Griesmer `2.5 n` Jump (`fieldMulBool_depth2_layer2_ge_n_sub_1`): whenever `2 * m + 4 < 5 * n`,
     **`m₂ ≥ n - 1`** with ZERO `ε`-slack!
   - Layer-2 Killing + Griesmer Bottleneck (`fieldMulBool_depth2_layer_bottleneck`):
     every near-`2n` depth-2 circuit (`m = 2n - 1 + Δ < ⌈5n/2⌉ - 2`) is squeezed into the razor-thin window
     `n - Δ - ⌈log₂ n⌉ - 1 ≤ m₁ ≤ n + Δ` and `n - 1 ≤ m₂ ≤ n + 2Δ + ⌈log₂ n⌉ + 1`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.FiniteFieldMulMCFloor

open scoped BigOperators Matrix
open Polynomial
open RhoFloor.MulMCSuperLogStarFloor
open RhoFloor.MulMCBoundedDepthLinearFloor

/-! ## Section 1: Finite-Field Multiplication (`fieldMulBool`, `gf2nMul`), Full Polar Rank Law, & `B2Circuit` Bridge -/

/-! ### 1.1 Basis-Independent Finite-Field Multiplication `fieldMulBool` & Polynomial-Modulus `gf2nMul` -/

/-- General basis-independent `GF(2^n)` multiplication over ANY field `K` of degree `n` over `𝔽₂`
and ANY `𝔽₂`-basis `b : Module.Basis (Fin n) (ZMod 2) K` (covers polynomial, normal, dual, and
Canright tower-field bases simultaneously!). -/
noncomputable def fieldMulBool {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (b : Module.Basis (Fin n) (ZMod 2) K) (x : Fin (n + n) → Bool) : Fin n → Bool :=
  let a : K := b.equivFun.symm fun i : Fin n =>
    boolToZ2 (x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n n)⟩)
  let c : K := b.equivFun.symm fun j : Fin n =>
    boolToZ2 (x ⟨n + j.1, Nat.add_lt_add_left j.isLt n⟩)
  fun k => z2ToBool (b.repr (a * c) k)

/-- Concrete polynomial-modulus `GF(2^n)` multiplication `a(X) · b(X) mod P(X)` on bit-vectors
`Fin (n + n) → Bool → Fin n → Bool` for ANY polynomial `P : Polynomial (ZMod 2)`. -/
noncomputable def gf2nMul (P : Polynomial (ZMod 2)) (n : ℕ)
    (x : Fin (n + n) → Bool) : Fin n → Bool :=
  let a : Polynomial (ZMod 2) :=
    ∑ i : Fin n, Polynomial.C (boolToZ2 (x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n n)⟩)) *
      Polynomial.X ^ i.1
  let b : Polynomial (ZMod 2) :=
    ∑ j : Fin n, Polynomial.C (boolToZ2 (x ⟨n + j.1, Nat.add_lt_add_left j.isLt n⟩)) *
      Polynomial.X ^ j.1
  fun k => z2ToBool (((a * b) % P).coeff k.1)

/-- Canonical `GaloisField 2 n` multiplication (exists unconditionally for EVERY `n ≥ 1` with zero
irreducibility proof obligation, giving immediate concrete definitions for `AES (n=8)`,
`GCM (n=128)`, `NIST B-233`, `NIST B-283`). -/
noncomputable def galoisFieldBasis (n : ℕ) (hn : 1 ≤ n) :
    Module.Basis (Fin n) (ZMod 2) (GaloisField 2 n) :=
  Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 n) (GaloisField.finrank 2 (by omega : n ≠ 0))

noncomputable def gf2nGaloisMul (n : ℕ) (hn : 1 ≤ n) : (Fin (n + n) → Bool) → Fin n → Bool :=
  fieldMulBool (galoisFieldBasis n hn)

lemma poly_sum_coeff {α : Type*} (s : Finset α) (f : α → Polynomial (ZMod 2)) (k : ℕ) :
    (∑ a ∈ s, f a).coeff k = ∑ a ∈ s, (f a).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha iht => rw [Finset.sum_insert ha, Polynomial.coeff_add, iht, Finset.sum_insert ha]

lemma poly_mod_eq_of_dvd_sub {A B P : Polynomial (ZMod 2)} (hP : P ≠ 0)
    (hdvd : P ∣ (A - B)) : A % P = B % P := by
  have h1 : P ∣ (A % P - B % P) := by
    have hA := EuclideanDomain.div_add_mod A P
    have hB := EuclideanDomain.div_add_mod B P
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q - (A / P - B / P), ?_⟩
    linear_combination hq + hA - hB
  rcases h1 with ⟨r, hr⟩
  by_cases hr0 : r = 0
  · rw [hr0, mul_zero] at hr; exact sub_eq_zero.mp hr
  · exfalso
    have hne : A % P - B % P ≠ 0 := by rw [hr]; exact mul_ne_zero hP hr0
    have hlt : (A % P - B % P).degree < P.degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
        (max_lt (Polynomial.degree_mod_lt A hP) (Polynomial.degree_mod_lt B hP))
    rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hP] at hlt
    have hnat : (A % P - B % P).natDegree < P.natDegree := by exact_mod_cast hlt
    rw [hr, Polynomial.natDegree_mul hP hr0] at hnat
    omega

/-- Exact equivalence between polynomial-modulus multiplication `gf2nMul P n` (for ANY irreducible
`P : Polynomial (ZMod 2)` of degree `n`) and `fieldMulBool` on the power basis of the field `AdjoinRoot P`! -/
theorem gf2nMul_eq_fieldMulBool {P : Polynomial (ZMod 2)} {n : ℕ}
    (hP : Irreducible P) (hdeg : P.natDegree = n) :
    let _ : Fact (Irreducible P) := ⟨hP⟩
    let _ : Field (AdjoinRoot P) := AdjoinRoot.instField
    ∃ (b : Module.Basis (Fin n) (ZMod 2) (AdjoinRoot P)),
      gf2nMul P n = fieldMulBool b := by
  have : Fact (Irreducible P) := ⟨hP⟩
  let _ : Field (AdjoinRoot P) := AdjoinRoot.instField
  have hPne : P ≠ 0 := hP.ne_zero
  let pb := (AdjoinRoot.powerBasisAux hPne).reindex (finCongr hdeg)
  refine ⟨pb, ?_⟩
  funext x k
  unfold gf2nMul fieldMulBool
  congr 1
  -- Show `pb.equivFun.symm (fun i => v i) = AdjoinRoot.mk P (∑ i, C (v i) * X ^ i.1)`:
  have hmk_sum : ∀ (v : Fin n → ZMod 2),
      pb.equivFun.symm v =
        AdjoinRoot.mk P (∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ i.1) := by
    intro v
    rw [Module.Basis.equivFun_symm_apply]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    dsimp only [pb]
    rw [Module.Basis.reindex_apply, Algebra.smul_def]
    have hpb : AdjoinRoot.powerBasisAux hPne ((finCongr hdeg).symm i) = AdjoinRoot.root P ^ i.1 :=
      (AdjoinRoot.powerBasis hPne).basis_eq_pow ((finCongr hdeg).symm i)
    rw [hpb]; rfl
  set a : Polynomial (ZMod 2) :=
    ∑ i : Fin n, Polynomial.C (boolToZ2 (x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n n)⟩)) *
      Polynomial.X ^ i.1
  set c : Polynomial (ZMod 2) :=
    ∑ j : Fin n, Polynomial.C (boolToZ2 (x ⟨n + j.1, Nat.add_lt_add_left j.isLt n⟩)) *
      Polynomial.X ^ j.1
  rw [hmk_sum, hmk_sum, ← map_mul]
  -- Reduce `a * c` modulo `P` inside `AdjoinRoot P`:
  have hmod_eq : AdjoinRoot.mk P (a * c) = AdjoinRoot.mk P ((a * c) % P) := by
    have hdiv := EuclideanDomain.div_add_mod (a * c) P
    conv_lhs => rw [← hdiv, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add]
  rw [hmod_eq]
  -- Expand `(a * c) % P` in powers of `X` (`degree < P.degree` so `natDegree < n` or `= 0`):
  set r := (a * c) % P
  have hr_sum : r = ∑ j : Fin n, Polynomial.C (r.coeff j.1) * Polynomial.X ^ j.1 := by
    ext d
    rw [poly_sum_coeff]
    by_cases hd : d < n
    · rw [Finset.sum_eq_single ⟨d, hd⟩]
      · simp
      · intro j _ hj
        have hne : d ≠ j.1 := fun h => hj (Fin.ext h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hzero : r.coeff d = 0 := by
        by_cases hr0 : r = 0
        · simp [hr0]
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hlt := Polynomial.degree_mod_lt (a * c) hPne
          have hnat : r.natDegree < P.natDegree :=
            (Polynomial.natDegree_lt_natDegree_iff hr0).mpr hlt
          omega
      rw [hzero]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : d ≠ j.1 := by omega
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  have hr_mk : AdjoinRoot.mk P r = pb.equivFun.symm (fun j : Fin n => r.coeff j.1) := by
    rw [hmk_sum, ← hr_sum]
  rw [hr_mk]
  change r.coeff k.1 = pb.equivFun (pb.equivFun.symm (fun j : Fin n => r.coeff j.1)) k
  rw [LinearEquiv.apply_symm_apply]

/-! ### 1.2 Linear Equivalence `K × K ≃ₗ (Fin (n + n) → ZMod 2)`, `fieldMulQuad`, & Full Polar Rank Law -/

/-- Linear equivalence `(K × K) ≃ₗ (Fin (n + n) → ZMod 2)` induced by a basis `b` of `K`. -/
noncomputable def fieldInputEquiv {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (b : Module.Basis (Fin n) (ZMod 2) K) :
    (K × K) ≃ₗ[ZMod 2] (Fin (n + n) → ZMod 2) :=
  (LinearEquiv.prodCongr b.equivFun b.equivFun).trans (splitPairEquiv n n).symm

/-- For any `𝔽₂`-linear functional `λ : K →ₗ ZMod 2`, the quadratic form `q_λ(a, b) = λ(a * b)` on `K × K`. -/
def fieldMulQuad {K : Type} [Field K] [Algebra (ZMod 2) K]
    (lam : K →ₗ[ZMod 2] ZMod 2) : F2Fun (K × K) :=
  fun ab => lam (ab.1 * ab.2)

/-- Linearity of `λ ↦ fieldMulQuad λ`. -/
def fieldMulQuadLin (K : Type) [Field K] [Algebra (ZMod 2) K] :
    (K →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] F2Fun (K × K) where
  toFun lam := fieldMulQuad lam
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma fieldMulQuad_polarVal {K : Type} [Field K] [Algebra (ZMod 2) K]
    (lam : K →ₗ[ZMod 2] ZMod 2) (x y : K × K) :
    polarVal (fieldMulQuad lam) x y = lam (x.1 * y.2) + lam (y.1 * x.2) := by
  unfold polarVal fieldMulQuad
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, mul_zero, map_zero, add_zero]
  have hmul : (x.1 + y.1) * (x.2 + y.2) = x.1 * x.2 + x.1 * y.2 + y.1 * x.2 + y.1 * y.2 := by ring
  rw [hmul, map_add, map_add, map_add]
  ring_nf
  simp [z2_two_eq_zero]

lemma fieldMulQuad_isQuad {K : Type} [Field K] [Algebra (ZMod 2) K]
    (lam : K →ₗ[ZMod 2] ZMod 2) : IsQuad (fieldMulQuad lam) := by
  rw [isQuad_iff_deriv2_const]
  intro a b x
  rw [fieldMulQuad_polarVal]
  unfold f2Deriv fieldMulQuad
  simp only [Prod.fst_add, Prod.snd_add]
  have h1 : ((x.1 + a.1) + b.1) * ((x.2 + a.2) + b.2) =
      x.1 * x.2 + x.1 * a.2 + x.1 * b.2 + a.1 * x.2 + a.1 * a.2 + a.1 * b.2 +
      b.1 * x.2 + b.1 * a.2 + b.1 * b.2 := by ring
  have h2 : (x.1 + a.1) * (x.2 + a.2) = x.1 * x.2 + x.1 * a.2 + a.1 * x.2 + a.1 * a.2 := by ring
  have h3 : (x.1 + b.1) * (x.2 + b.2) = x.1 * x.2 + x.1 * b.2 + b.1 * x.2 + b.1 * b.2 := by ring
  rw [h1, h2, h3]
  simp only [map_add]
  ring_nf
  simp [z2_two_eq_zero, z2_four_eq_zero]

/-- **Core Algebraic Property — Full Polar Rank Lemma (`fieldMulQuad_quadRank_eq_two_n`):**
For EVERY finite-dimensional field extension `K / 𝔽₂` of degree `n` and EVERY nonzero
`𝔽₂`-linear functional `λ : K →ₗ ZMod 2`, the polar form of `q_λ(a, b) = λ(a * b)` is
INVERTIBLE (`ker = ⊥`) and has **EXACT FULL ALTERNATING POLAR RANK `2 * n`**! -/
theorem fieldMulQuad_ker_eq_bot {K : Type} [Field K] [Algebra (ZMod 2) K]
    {lam : K →ₗ[ZMod 2] ZMod 2} (hlam : lam ≠ 0) :
    LinearMap.ker (polarForm (fieldMulQuad_isQuad lam)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro ⟨a, b⟩ hab
  rw [LinearMap.mem_ker] at hab
  have hpair : ∀ x y : K, lam (a * y) + lam (x * b) = 0 := fun x y => by
    have h0 := LinearMap.congr_fun hab (x, y)
    change polarVal (fieldMulQuad lam) (a, b) (x, y) = 0 at h0
    rwa [fieldMulQuad_polarVal] at h0
  have ha0 : a = 0 := by
    by_contra hne
    apply hlam
    ext z
    have h1 := hpair 0 (a⁻¹ * z)
    simp only [zero_mul, map_zero, add_zero, ← mul_assoc, mul_inv_cancel₀ hne, one_mul] at h1
    exact h1
  have hb0 : b = 0 := by
    by_contra hne
    apply hlam
    ext z
    have h1 := hpair (z * b⁻¹) 0
    simp only [mul_zero, map_zero, zero_add, mul_assoc, inv_mul_cancel₀ hne, mul_one] at h1
    exact h1
  exact Prod.ext ha0 hb0

theorem fieldMulQuad_quadRank_eq_two_n {K : Type} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] {n : ℕ} (hn : Module.finrank (ZMod 2) K = n)
    {lam : K →ₗ[ZMod 2] ZMod 2} (hlam : lam ≠ 0) :
    quadRank (fieldMulQuad_isQuad lam) = 2 * n := by
  unfold quadRank altRank
  have hrk := LinearMap.finrank_range_add_finrank_ker (polarForm (fieldMulQuad_isQuad lam))
  rw [fieldMulQuad_ker_eq_bot hlam, finrank_bot, add_zero, Module.finrank_prod, hn] at hrk
  omega

lemma fieldMulQuad_not_mem_affine {K : Type} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] {n : ℕ} (hn1 : 1 ≤ n) (hn : Module.finrank (ZMod 2) K = n)
    {lam : K →ₗ[ZMod 2] ZMod 2} (hlam : lam ≠ 0) :
    fieldMulQuad lam ∉ affineSubspace (K × K) := by
  intro haff
  have hpol0 : polarForm (fieldMulQuad_isQuad lam) = 0 := by
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
    exact polarVal_zero_of_mem_affine haff a b
  have hrk0 : quadRank (fieldMulQuad_isQuad lam) = 0 := (altRank_eq_zero_iff _).mpr hpol0
  rw [fieldMulQuad_quadRank_eq_two_n hn hlam] at hrk0
  omega

/-- Ambient subspace of `fieldMulBool` on structured inputs `K × K`. -/
def fieldMulAmbient (K : Type) [Field K] [Algebra (ZMod 2) K] :
    Submodule (ZMod 2) (F2Fun (K × K)) :=
  (affineSubspace (K × K)) ⊔ LinearMap.range (fieldMulQuadLin K)

lemma pullAff_fieldMulBool_eq_fieldMulQuad {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (b : Module.Basis (Fin n) (ZMod 2) K) (k : Fin n) :
    pullAff 0 (fieldInputEquiv b).toLinearMap
      (fun x : Fin (n + n) → ZMod 2 => boolToZ2 (fieldMulBool b (fun r => z2ToBool (x r)) k)) =
    fieldMulQuad (b.coord k) := by
  funext ⟨a, c⟩
  simp only [pullAff, LinearMap.coe_mk, AddHom.coe_mk, zero_add, LinearEquiv.coe_coe,
    fieldMulBool, fieldMulQuad, boolToZ2_z2ToBool]
  have h1 : (fun i : Fin n =>
      fieldInputEquiv b (a, c) ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n n)⟩) =
      b.equivFun a := by
    ext i
    simp [fieldInputEquiv, splitPairEquiv, i.isLt]
  have h2 : (fun j : Fin n =>
      fieldInputEquiv b (a, c) ⟨n + j.1, Nat.add_lt_add_left j.isLt n⟩) =
      b.equivFun c := by
    ext j
    have hnot : ¬ (n + j.1 < n) := by omega
    simp only [fieldInputEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      splitPairEquiv, LinearEquiv.coe_symm_mk, hnot, ↓reduceDIte]
    have hsub : n + j.1 - n = j.1 := by omega
    exact congrArg (b.equivFun c) (Fin.ext hsub)
  simp only [h1, h2, LinearEquiv.symm_apply_apply]
  rfl

lemma ambientSubspace_fieldMulBool_map_eq {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (b : Module.Basis (Fin n) (ZMod 2) K) :
    (ambientSubspace (fieldMulBool b)).map (pullAff 0 (fieldInputEquiv b).toLinearMap) =
      fieldMulAmbient K := by
  let e := fieldInputEquiv b
  apply le_antisymm
  · rw [ambientSubspace, Submodule.map_sup]
    apply sup_le
    · rintro _ ⟨f, hf, rfl⟩; exact Submodule.mem_sup_left (pullAff_mem_affine 0 e.toLinearMap hf)
    · rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      apply Submodule.mem_sup_right
      rw [pullAff_fieldMulBool_eq_fieldMulQuad b k]
      exact ⟨b.coord k, rfl⟩
  · apply sup_le
    · rintro f ⟨ℓ, c, hf⟩
      refine ⟨fun y => ℓ (e.symm y) + c,
        Submodule.mem_sup_left ⟨ℓ.comp e.symm.toLinearMap, c, fun _ => rfl⟩, ?_⟩
      funext ab
      simp only [pullAff, LinearMap.coe_mk, AddHom.coe_mk, zero_add, LinearEquiv.coe_coe]
      change ℓ (e.symm (e ab)) + c = f ab
      rw [LinearEquiv.symm_apply_apply]
      exact (hf ab).symm
    · rintro _ ⟨lam, rfl⟩
      have hlam_eq : lam = ∑ k : Fin n, lam (b k) • b.coord k := by
        apply b.ext; intro j
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply]
        rw [Finset.sum_eq_single j]
        · simp [b.repr_self]
        · intro k _ hkj
          rw [b.repr_self, Finsupp.single_eq_of_ne hkj, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hq_eq : fieldMulQuad lam = ∑ k : Fin n, lam (b k) • fieldMulQuad (b.coord k) := by
        conv_lhs => rw [hlam_eq]
        change fieldMulQuadLin K (∑ k : Fin n, lam (b k) • b.coord k) = _
        simp only [map_sum, map_smul]; rfl
      change fieldMulQuad lam ∈ _
      rw [hq_eq]
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      rw [← pullAff_fieldMulBool_eq_fieldMulQuad b k]
      exact ⟨_, Submodule.mem_sup_right (Submodule.subset_span ⟨k, rfl⟩), rfl⟩

/-- Exact ambient output dimension `r₁ = n` for `fieldMulBool b` (`n ≥ 1`). -/
theorem ambientSubspace_fieldMulBool_finrank {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (hn1 : 1 ≤ n) (b : Module.Basis (Fin n) (ZMod 2) K) :
    Module.finrank (ZMod 2) (affineSubspace (Fin (n + n) → ZMod 2)) + n =
      Module.finrank (ZMod 2) (ambientSubspace (fieldMulBool b)) := by
  have : FiniteDimensional (ZMod 2) K := Module.Finite.of_basis b
  have : Finite K := Module.finite_of_finite (ZMod 2)
  have : Fintype K := Fintype.ofFinite K
  have hKdim : Module.finrank (ZMod 2) K = n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let e := fieldInputEquiv b
  have hpinj : Function.Injective (pullAff 0 e.toLinearMap) := by
    intro f g h; funext x
    have hx := congrFun h (e.symm x)
    simpa [pullAff] using hx
  have hdim_amb : Module.finrank (ZMod 2) (ambientSubspace (fieldMulBool b)) =
      Module.finrank (ZMod 2) (fieldMulAmbient K) := by
    rw [← ambientSubspace_fieldMulBool_map_eq b]
    exact (finrank_map_eq_of_inj (pullAff 0 e.toLinearMap) hpinj _).symm
  have haff_map : (affineSubspace (Fin (n + n) → ZMod 2)).map (pullAff 0 e.toLinearMap) =
      affineSubspace (K × K) := by
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩; exact pullAff_mem_affine 0 e.toLinearMap hf
    · rintro f ⟨ℓ, c, hf⟩
      refine ⟨fun y => ℓ (e.symm y) + c, ⟨ℓ.comp e.symm.toLinearMap, c, fun _ => rfl⟩, ?_⟩
      funext ab
      simp only [pullAff, LinearMap.coe_mk, AddHom.coe_mk, zero_add, LinearEquiv.coe_coe]
      change ℓ (e.symm (e ab)) + c = f ab
      rw [LinearEquiv.symm_apply_apply]; exact (hf ab).symm
  have hdim_aff : Module.finrank (ZMod 2) (affineSubspace (Fin (n + n) → ZMod 2)) =
      Module.finrank (ZMod 2) (affineSubspace (K × K)) := by
    rw [← haff_map]
    exact (finrank_map_eq_of_inj (pullAff 0 e.toLinearMap) hpinj _).symm
  rw [hdim_amb, hdim_aff]
  have hinf : affineSubspace (K × K) ⊓ LinearMap.range (fieldMulQuadLin K) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨haff, ⟨lam, rfl⟩⟩
    by_cases hlam : lam = 0
    · rw [hlam]; change fieldMulQuad (0 : K →ₗ[ZMod 2] ZMod 2) = 0; funext _; simp [fieldMulQuad]
    · exact absurd haff (fieldMulQuad_not_mem_affine hn1 hKdim hlam)
  have hlin_inj : Function.Injective (fieldMulQuadLin K) := by
    rw [injective_iff_map_eq_zero]
    intro lam hlam
    by_contra hne
    have haff : fieldMulQuad lam ∈ affineSubspace (K × K) := by
      change fieldMulQuadLin K lam ∈ _; rw [hlam]; exact Submodule.zero_mem _
    exact fieldMulQuad_not_mem_affine hn1 hKdim hne haff
  have hrg : Module.finrank (ZMod 2) (LinearMap.range (fieldMulQuadLin K)) = n := by
    rw [(LinearEquiv.ofInjective (fieldMulQuadLin K) hlin_inj).symm.finrank_eq,
      Subspace.dual_finrank_eq, hKdim]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (affineSubspace (K × K)) (LinearMap.range (fieldMulQuadLin K))
  rw [hinf, finrank_bot, add_zero, hrg] at hsup
  exact hsup.symm

/-! ### 1.3 Full-16-Gate `B2Circuit` & Exact `b2Circuit_to_mcCircuit` Bridge -/

abbrev B2Op : Type := Bool → Bool → Bool

def isEssentialB2Op (op : B2Op) : Bool :=
  (!(op false false == op false true && op true false == op true true)) &&
  (!(op false false == op true false && op false true == op true true))

def isLinearB2Op (op : B2Op) : Bool :=
  (op false false == op true true) &&
  (op false true == op true false) &&
  (op false false != op false true)

def isAndTypeB2Op (op : B2Op) : Bool :=
  isEssentialB2Op op && !isLinearB2Op op

inductive B2Wire (n g : ℕ) : Type where
  | input (i : Fin n) : B2Wire n g
  | gate (u : Fin g) : B2Wire n g
deriving DecidableEq

def B2Wire.castSucc {n g : ℕ} : B2Wire n g → B2Wire n (g + 1)
  | .input i => .input i
  | .gate u => .gate u.castSucc

structure B2Gate (n g : ℕ) : Type where
  op : B2Op
  left : B2Wire n g
  right : B2Wire n g

def B2Gate.mapWires {n g n' g' : ℕ} (f : B2Wire n g → B2Wire n' g') (line : B2Gate n g) :
    B2Gate n' g' :=
  ⟨line.op, f line.left, f line.right⟩

inductive B2Program (n : ℕ) : ℕ → Type where
  | empty : B2Program n 0
  | gate {g : ℕ} (prev : B2Program n g) (line : B2Gate n g) : B2Program n (g + 1)

structure B2Circuit (n m : ℕ) : Type where
  size : ℕ
  program : B2Program n size
  outputs : Fin m → B2Wire n size

def B2Program.eval {n : ℕ} : ∀ {g : ℕ}, B2Program n g → (Fin n → Bool) → Fin g → Bool
  | 0, .empty, _ => Fin.elim0
  | _ + 1, .gate prev line, x =>
      let prevEval := prev.eval x
      let tracePrev : B2Wire n _ → Bool := fun w =>
        match w with | .input i => x i | .gate u => prevEval u
      Fin.lastCases (line.op (tracePrev line.left) (tracePrev line.right)) prevEval

def B2Program.trace {n g : ℕ} (P : B2Program n g) (x : Fin n → Bool) : B2Wire n g → Bool
  | .input i => x i
  | .gate u => P.eval x u

def B2Circuit.eval {n m : ℕ} (C : B2Circuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => C.program.trace x (C.outputs j)

def B2Circuit.computes {n m : ℕ} (C : B2Circuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

def B2Program.lines {n : ℕ} : ∀ {g : ℕ}, B2Program n g → Fin g → B2Gate n g
  | 0, .empty => Fin.elim0
  | _ + 1, .gate prev line =>
      Fin.lastCases (line.mapWires B2Wire.castSucc) (fun u => (prev.lines u).mapWires B2Wire.castSucc)

def B2Program.nonlinearGateCount {n g : ℕ} (P : B2Program n g) : ℕ :=
  (Finset.univ.filter fun u : Fin g => isAndTypeB2Op (P.lines u).op = true).card

def B2Circuit.nonlinearGateCount {n m : ℕ} (C : B2Circuit n m) : ℕ :=
  C.program.nonlinearGateCount

def mcAffConst {k : ℕ} (c : Bool) : MCAffine k := ⟨c, fun _ => false⟩
def mcAffVar {k : ℕ} (i : Fin k) : MCAffine k := ⟨false, fun j => j == i⟩
def mcAffNot {k : ℕ} (L : MCAffine k) : MCAffine k := ⟨!L.const, L.mask⟩
def mcAffAdd {k : ℕ} (L₁ L₂ : MCAffine k) : MCAffine k :=
  ⟨xor L₁.const L₂.const, fun i => xor (L₁.mask i) (L₂.mask i)⟩
def mcAffCastSucc {k : ℕ} (L : MCAffine k) : MCAffine (k + 1) :=
  ⟨L.const, Fin.snoc (α := fun _ => Bool) L.mask false⟩

private lemma mcAffConst_eval {k : ℕ} (c : Bool) (v : Fin k → Bool) :
    (mcAffConst c).eval v = c := by
  apply boolToZ2_injective
  unfold MCAffine.eval mcAffConst
  rw [foldl_xor_boolToZ2]
  simp [boolToZ2]

private lemma mcAffVar_eval {k : ℕ} (i : Fin k) (v : Fin k → Bool) :
    (mcAffVar i).eval v = v i := by
  apply boolToZ2_injective
  unfold MCAffine.eval mcAffVar
  rw [foldl_xor_boolToZ2]
  simp only [boolToZ2, zero_add]
  rw [← Fin.sum_univ_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : (j == i) = false := beq_false_of_ne hji
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma boolToZ2_not (b : Bool) : boolToZ2 (!b) = 1 + boolToZ2 b := by
  cases b <;> decide

private lemma mcAffNot_eval' {k : ℕ} (L : MCAffine k) (v : Fin k → Bool) :
    (mcAffNot L).eval v = !(L.eval v) := by
  apply boolToZ2_injective
  rw [boolToZ2_not]
  unfold MCAffine.eval mcAffNot
  rw [foldl_xor_boolToZ2, foldl_xor_boolToZ2, boolToZ2_not]
  ring

private lemma mcAffAdd_eval {k : ℕ} (L₁ L₂ : MCAffine k) (v : Fin k → Bool) :
    (mcAffAdd L₁ L₂).eval v = xor (L₁.eval v) (L₂.eval v) := by
  apply boolToZ2_injective
  rw [boolToZ2_xor]
  unfold MCAffine.eval mcAffAdd
  rw [foldl_xor_boolToZ2, foldl_xor_boolToZ2, foldl_xor_boolToZ2, boolToZ2_xor,
      ← Fin.sum_univ_def, ← Fin.sum_univ_def, ← Fin.sum_univ_def]
  have hsum : ∑ i : Fin k, boolToZ2 (xor (L₁.mask i) (L₂.mask i) && v i) =
      (∑ i : Fin k, boolToZ2 (L₁.mask i && v i)) + (∑ i : Fin k, boolToZ2 (L₂.mask i && v i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [boolToZ2_and, boolToZ2_xor]; ring
  rw [hsum]; ring

private lemma mcAffCastSucc_eval {k : ℕ} (L : MCAffine k) (v : Fin k → Bool) (b : Bool) :
    (mcAffCastSucc L).eval (Fin.snoc (α := fun _ => Bool) v b) = L.eval v := by
  apply boolToZ2_injective
  unfold MCAffine.eval mcAffCastSucc
  rw [foldl_xor_boolToZ2, foldl_xor_boolToZ2, ← Fin.sum_univ_def, ← Fin.sum_univ_def,
      Fin.sum_univ_castSucc]
  simp [boolToZ2]

def andTypeConst (op : B2Op) : Bool :=
  if op false false == op false true then op false false else op true false
def andTypeFlipL (op : B2Op) : Bool := !(op false false == op false true)
def andTypeFlipR (op : B2Op) : Bool := !(op false false == op true false)

private lemma nonAndType_b2Op_affine (op : B2Op) (h : isAndTypeB2Op op = false) (a b : Bool) :
    op a b = xor (op false false)
      (xor ((op true false != op false false) && a) ((op false true != op false false) && b)) := by
  unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at h
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    cases a <;> cases b <;> simp_all

private lemma andType_b2Op_explicit (op : B2Op) (h : isAndTypeB2Op op = true) (a b : Bool) :
    op a b = xor (andTypeConst op) ((xor (andTypeFlipL op) a) && (xor (andTypeFlipR op) b)) := by
  unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at h
  unfold andTypeConst andTypeFlipL andTypeFlipR
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    cases a <;> cases b <;> simp_all

structure B2ToMCAcc (n g : ℕ) : Type where
  mcSize : ℕ
  prog : MCProgram n mcSize
  env : B2Wire n g → MCAffine (n + mcSize)

def b2WireLastCases {n g : ℕ} {α : Type*} (lastVal : α) (prev : B2Wire n g → α) :
    B2Wire n (g + 1) → α
  | .input i => prev (.input i)
  | .gate u => Fin.lastCases lastVal (fun u' => prev (.gate u')) u

def b2ProgramToMCAcc {n : ℕ} : ∀ {g : ℕ}, B2Program n g → B2ToMCAcc n g
  | 0, .empty =>
      { mcSize := 0
        prog := .nil
        env := fun w => match w with
          | .input i => mcAffVar (Fin.cast (Nat.add_zero n).symm i)
          | .gate u => Fin.elim0 u }
  | _ + 1, .gate prev line =>
      let acc := b2ProgramToMCAcc prev
      let aL := acc.env line.left
      let aR := acc.env line.right
      if isAndTypeB2Op line.op then
        let gL := if andTypeFlipL line.op then mcAffNot aL else aL
        let gR := if andTypeFlipR line.op then mcAffNot aR else aR
        let outAff0 : MCAffine (n + (acc.mcSize + 1)) := mcAffVar (Fin.last (n + acc.mcSize))
        let outAff := if andTypeConst line.op then mcAffNot outAff0 else outAff0
        { mcSize := acc.mcSize + 1
          prog := .snoc acc.prog ⟨gL, gR⟩
          env := b2WireLastCases outAff (fun w => mcAffCastSucc (acc.env w)) }
      else
        let c0 : MCAffine (n + acc.mcSize) := mcAffConst (line.op false false)
        let termL := if line.op true false != line.op false false then aL else mcAffConst false
        let termR := if line.op false true != line.op false false then aR else mcAffConst false
        let outAff := mcAffAdd c0 (mcAffAdd termL termR)
        { mcSize := acc.mcSize
          prog := acc.prog
          env := b2WireLastCases outAff acc.env }

private lemma b2ProgramToMCAcc_spec {n : ℕ} : ∀ {g : ℕ} (P : B2Program n g),
    (b2ProgramToMCAcc P).mcSize = P.nonlinearGateCount ∧
    ∀ (x : Fin n → Bool) (w : B2Wire n g),
      ((b2ProgramToMCAcc P).env w).eval ((b2ProgramToMCAcc P).prog.evalWires x) = P.trace x w
  | 0, .empty => by
      refine ⟨by simp [b2ProgramToMCAcc, B2Program.nonlinearGateCount], fun x w => ?_⟩
      cases w with
      | input i =>
          simp only [b2ProgramToMCAcc, mcAffVar_eval, MCProgram.evalWires, B2Program.trace]
          rfl
      | gate u => exact Fin.elim0 u
  | g + 1, .gate prev line => by
      rcases b2ProgramToMCAcc_spec prev with ⟨hcnt, hev⟩
      have hnl : (prev.gate line).nonlinearGateCount =
          prev.nonlinearGateCount + if isAndTypeB2Op line.op then 1 else 0 := by
        unfold B2Program.nonlinearGateCount
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        simp [B2Program.lines, B2Gate.mapWires]
      by_cases hAnd : isAndTypeB2Op line.op
      · let acc := b2ProgramToMCAcc prev
        let gL := if andTypeFlipL line.op then mcAffNot (acc.env line.left) else acc.env line.left
        let gR := if andTypeFlipR line.op then mcAffNot (acc.env line.right) else acc.env line.right
        let outAff0 : MCAffine (n + (acc.mcSize + 1)) := mcAffVar (Fin.last (n + acc.mcSize))
        let outAff := if andTypeConst line.op then mcAffNot outAff0 else outAff0
        have hdef : b2ProgramToMCAcc (.gate prev line) =
            { mcSize := acc.mcSize + 1
              prog := .snoc acc.prog ⟨gL, gR⟩
              env := b2WireLastCases outAff (fun w => mcAffCastSucc (acc.env w)) } := by
          simp only [b2ProgramToMCAcc, hAnd, ↓reduceIte, acc, gL, gR, outAff0, outAff]
        rw [hdef]
        refine ⟨by simp only [hnl, hAnd, ↓reduceIte, acc, hcnt], fun x w => ?_⟩
        cases w with
        | input i =>
            simp only [b2WireLastCases, MCProgram.evalWires]
            rw [mcAffCastSucc_eval, hev x (.input i)]; rfl
        | gate u =>
            refine Fin.lastCases ?_ ?_ u
            · simp only [b2WireLastCases, Fin.lastCases_last, MCProgram.evalWires, B2Program.trace, B2Program.eval]
              have hL : gL.eval (acc.prog.evalWires x) =
                  xor (andTypeFlipL line.op) (prev.trace x line.left) := by
                dsimp only [gL]
                cases hfl : andTypeFlipL line.op
                · simp [acc, hev x line.left]
                · simp [mcAffNot_eval', acc, hev x line.left]
              have hR : gR.eval (acc.prog.evalWires x) =
                  xor (andTypeFlipR line.op) (prev.trace x line.right) := by
                dsimp only [gR]
                cases hfr : andTypeFlipR line.op
                · simp [acc, hev x line.right]
                · simp [mcAffNot_eval', acc, hev x line.right]
              have htop : outAff.eval
                    (Fin.snoc (α := fun _ => Bool) (acc.prog.evalWires x)
                      (gL.eval (acc.prog.evalWires x) && gR.eval (acc.prog.evalWires x))) =
                  line.op (prev.trace x line.left) (prev.trace x line.right) := by
                dsimp only [outAff, outAff0]
                rw [hL, hR, andType_b2Op_explicit line.op hAnd]
                cases hc : andTypeConst line.op
                · simp [mcAffVar_eval]
                · simp [mcAffNot_eval', mcAffVar_eval]
              rw [htop]
              cases line.left <;> cases line.right <;> rfl
            · intro u'
              simp only [b2WireLastCases, Fin.lastCases_castSucc, MCProgram.evalWires, B2Program.trace, B2Program.eval]
              rw [mcAffCastSucc_eval, hev x (.gate u')]; rfl
      · have hAndF : isAndTypeB2Op line.op = false := Bool.eq_false_iff.mpr hAnd
        let acc := b2ProgramToMCAcc prev
        let c0 : MCAffine (n + acc.mcSize) := mcAffConst (line.op false false)
        let termL := if line.op true false != line.op false false then acc.env line.left else mcAffConst false
        let termR := if line.op false true != line.op false false then acc.env line.right else mcAffConst false
        let outAff := mcAffAdd c0 (mcAffAdd termL termR)
        have hdef : b2ProgramToMCAcc (.gate prev line) =
            { mcSize := acc.mcSize
              prog := acc.prog
              env := b2WireLastCases outAff acc.env } := by
          simp only [b2ProgramToMCAcc, hAndF, Bool.false_eq_true, ↓reduceIte, acc, c0, termL, termR, outAff]
        rw [hdef]
        refine ⟨by simp [hnl, hAndF, acc, hcnt], fun x w => ?_⟩
        cases w with
        | input i => exact hev x (.input i)
        | gate u =>
            refine Fin.lastCases ?_ ?_ u
            · simp only [b2WireLastCases, Fin.lastCases_last, B2Program.trace, B2Program.eval, outAff, c0, termL, termR]
              rw [mcAffAdd_eval, mcAffAdd_eval, mcAffConst_eval]
              have hL : (if (line.op true false != line.op false false) = true then acc.env line.left
                  else mcAffConst false).eval (acc.prog.evalWires x) =
                  ((line.op true false != line.op false false) && prev.trace x line.left) := by
                cases hc : (line.op true false != line.op false false) <;>
                  simp [mcAffConst_eval, acc, hev x line.left]
              have hR : (if (line.op false true != line.op false false) = true then acc.env line.right
                  else mcAffConst false).eval (acc.prog.evalWires x) =
                  ((line.op false true != line.op false false) && prev.trace x line.right) := by
                cases hc : (line.op false true != line.op false false) <;>
                  simp [mcAffConst_eval, acc, hev x line.right]
              rw [hL, hR, ← nonAndType_b2Op_affine line.op hAndF]
              cases line.left <;> cases line.right <;> rfl
            · intro u'
              simp only [b2WireLastCases, Fin.lastCases_castSucc, B2Program.trace, B2Program.eval]
              exact hev x (.gate u')

/-- Exact `B2Circuit → MCCircuit` compiler preserving semantics and matching `mcSize = nonlinearGateCount`. -/
def b2Circuit_to_mcCircuit {n m : ℕ} (C : B2Circuit n m) : MCCircuit n m :=
  let acc := b2ProgramToMCAcc C.program
  { mcSize := acc.mcSize
    prog := acc.prog
    outputs := fun j => acc.env (C.outputs j) }

theorem b2Circuit_to_mcCircuit_mcSize {n m : ℕ} (C : B2Circuit n m) :
    (b2Circuit_to_mcCircuit C).mcSize = C.nonlinearGateCount :=
  (b2ProgramToMCAcc_spec C.program).1

theorem b2Circuit_to_mcCircuit_computes {n m : ℕ} {F : (Fin n → Bool) → Fin m → Bool}
    (C : B2Circuit n m) (hC : C.computes F) :
    (b2Circuit_to_mcCircuit C).computes F := by
  intro x; funext j
  change ((b2ProgramToMCAcc C.program).env (C.outputs j)).eval
      ((b2ProgramToMCAcc C.program).prog.evalWires x) = F x j
  rw [(b2ProgramToMCAcc_spec C.program).2 x (C.outputs j)]
  exact congrFun (hC x) j

/-! ## Section 2: Track 1 — Universal Min-Rank Theorem, Unrestricted `MC(GF2nMul_n) ≥ 2n - 1`, Unrestricted `≥ 2n` for `3 ≤ n ≤ 9` (Incl. `AES ≥ 16`), & Exact Small-`n` / 24-AND `AES` Circuits -/

/-! ### 2.1 Universal Min-Rank Compression Theorem (`MC(F) ≥ r₁ + d₀ - 1`) & All-`n` `GF(2^n)` Floor -/

/-- **Universal Min-Rank `SlackClosed` Engine (`universal_minRank_slackClosed`):**
Let `E` be ANY finite-dimensional `𝔽₂`-vector space and `Q ≤ quadSubspace E` ANY subspace of
quadratic forms such that `Q ≠ ⊥` and every nonzero `q ∈ Q` has `quadRank q ≥ 2 * d₀`.
Then on EVERY subspace `K ≤ E` of codimension `t` (`finrank K + t = finrank E`), whenever
`s + t + 2 ≤ d₀`, **`SlackClosed s (affineSubspace ↥K ⊔ Q.map (pullAff 0 K.subtype))`** holds! -/
theorem universal_minRank_slackClosed {E : Type} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (Q : Submodule (ZMod 2) (F2Fun E))
    (hQ_quad : Q ≤ quadSubspace E)
    (hQ_ne : Q ≠ ⊥)
    (d₀ : ℕ)
    (hQ_rk : ∀ q ∈ Q, q ≠ 0 → ∀ (hq : IsQuad q), 2 * d₀ ≤ quadRank hq) :
    ∀ (s t : ℕ) (K : Submodule (ZMod 2) E),
      Module.finrank (ZMod 2) K + t = Module.finrank (ZMod 2) E →
      s + t + 2 ≤ d₀ →
      SlackClosed s ((affineSubspace ↥K) ⊔ Q.map (pullAff 0 K.subtype)) := by
  intro s
  induction s with
  | zero =>
      intro t K ht hbud
      let _ : Fintype ↥K := Fintype.ofFinite ↥K
      let A : Submodule (ZMod 2) (F2Fun ↥K) := (affineSubspace ↥K) ⊔ Q.map (pullAff 0 K.subtype)
      have hA_quad : A ≤ quadSubspace ↥K := by
        apply sup_le (affineSubspace_le_quadSubspace ↥K)
        rintro _ ⟨q, hqQ, rfl⟩
        exact pullAff_isQuad 0 K.subtype (hQ_quad hqQ)
      have hrk_ge_4 : ∀ (q : F2Fun E) (hqQ : q ∈ Q), q ≠ 0 →
          4 ≤ quadRank (pullAff_isQuad 0 K.subtype (hQ_quad hqQ)) := by
        intro q hqQ hq0
        have h1 := hQ_rk q hqQ hq0 (hQ_quad hqQ)
        have hinter := altRank_interlacing_subspace (polarForm (hQ_quad hqQ)) K t ht
        have hpol : polarForm (pullAff_isQuad 0 K.subtype (hQ_quad hqQ)) =
            pullBilin K.subtype (polarForm (hQ_quad hqQ)) := by
          ext a b; exact pullAff_polarVal 0 K.subtype (hQ_quad hqQ) a b
        rw [quadRank, hpol]
        unfold quadRank at h1
        omega
      have hrk2_eq : rk2Span A = affineSubspace ↥K := by
        apply le_antisymm _ (affineSubspace_le_rk2Span A)
        unfold rk2Span
        apply sup_le le_rfl
        rw [Submodule.span_le]
        rintro f ⟨hfA, hfQ, hfRk⟩
        rcases Submodule.mem_sup.mp hfA with ⟨a, ha, _, ⟨q, hqQ, rfl⟩, rfl⟩
        by_cases hq0 : q = 0
        · rw [hq0, map_zero, add_zero]; exact ha
        · have hpol_eq : polarForm hfQ = polarForm (pullAff_isQuad 0 K.subtype (hQ_quad hqQ)) := by
            ext x y
            change polarVal (a + pullAff 0 K.subtype q) x y = polarVal (pullAff 0 K.subtype q) x y
            rw [polarVal_add, polarVal_zero_of_mem_affine ha x y, zero_add]
          have hrk_eq : quadRank hfQ = quadRank (pullAff_isQuad 0 K.subtype (hQ_quad hqQ)) := by
            unfold quadRank; rw [hpol_eq]
          have hge4 := hrk_ge_4 q hqQ hq0
          omega
      have hProper : ¬ A ≤ rk2Span A := by
        rw [hrk2_eq]
        intro hle
        rcases Submodule.exists_mem_ne_zero_of_ne_bot hQ_ne with ⟨q, hqQ, hq0⟩
        have haff : pullAff 0 K.subtype q ∈ affineSubspace ↥K :=
          hle (Submodule.mem_sup_right (Submodule.mem_map_of_mem hqQ))
        have hpol0 : polarForm (pullAff_isQuad 0 K.subtype (hQ_quad hqQ)) = 0 := by
          ext x y; exact polarVal_zero_of_mem_affine haff x y
        have hrk0 : quadRank (pullAff_isQuad 0 K.subtype (hQ_quad hqQ)) = 0 :=
          (altRank_eq_zero_iff _).mpr hpol0
        have hge4 := hrk_ge_4 q hqQ hq0
        omega
      exact slackClosed_zero_of_not_le_rk2Span le_sup_left hA_quad hProper
  | succ s' ih =>
      intro t K ht hbud
      let _ : Fintype ↥K := Fintype.ofFinite ↥K
      let A : Submodule (ZMod 2) (F2Fun ↥K) := (affineSubspace ↥K) ⊔ Q.map (pullAff 0 K.subtype)
      have hA_quad : A ≤ quadSubspace ↥K := by
        apply sup_le (affineSubspace_le_quadSubspace ↥K)
        rintro _ ⟨q, hqQ, rfl⟩
        exact pullAff_isQuad 0 K.subtype (hQ_quad hqQ)
      have hrk_ge_4 : ∀ (q : F2Fun E) (hqQ : q ∈ Q), q ≠ 0 →
          4 ≤ quadRank (pullAff_isQuad 0 K.subtype (hQ_quad hqQ)) := by
        intro q hqQ hq0
        have h1 := hQ_rk q hqQ hq0 (hQ_quad hqQ)
        have hinter := altRank_interlacing_subspace (polarForm (hQ_quad hqQ)) K t ht
        have hpol : polarForm (pullAff_isQuad 0 K.subtype (hQ_quad hqQ)) =
            pullBilin K.subtype (polarForm (hQ_quad hqQ)) := by
          ext a b; exact pullAff_polarVal 0 K.subtype (hQ_quad hqQ) a b
        rw [quadRank, hpol]
        unfold quadRank at h1
        omega
      have hrk2_eq : rk2Span A = affineSubspace ↥K := by
        apply le_antisymm _ (affineSubspace_le_rk2Span A)
        unfold rk2Span
        apply sup_le le_rfl
        rw [Submodule.span_le]
        rintro f ⟨hfA, hfQ, hfRk⟩
        rcases Submodule.mem_sup.mp hfA with ⟨a, ha, _, ⟨q, hqQ, rfl⟩, rfl⟩
        by_cases hq0 : q = 0
        · rw [hq0, map_zero, add_zero]; exact ha
        · have hpol_eq : polarForm hfQ = polarForm (pullAff_isQuad 0 K.subtype (hQ_quad hqQ)) := by
            ext x y
            change polarVal (a + pullAff 0 K.subtype q) x y = polarVal (pullAff 0 K.subtype q) x y
            rw [polarVal_add, polarVal_zero_of_mem_affine ha x y, zero_add]
          have hrk_eq : quadRank hfQ = quadRank (pullAff_isQuad 0 K.subtype (hQ_quad hqQ)) := by
            unfold quadRank; rw [hpol_eq]
          have hge4 := hrk_ge_4 q hqQ hq0
          omega
      have hProper : ¬ A ≤ rk2Span A := by
        rw [hrk2_eq]
        intro hle
        rcases Submodule.exists_mem_ne_zero_of_ne_bot hQ_ne with ⟨q, hqQ, hq0⟩
        have haff : pullAff 0 K.subtype q ∈ affineSubspace ↥K :=
          hle (Submodule.mem_sup_right (Submodule.mem_map_of_mem hqQ))
        have hpol0 : polarForm (pullAff_isQuad 0 K.subtype (hQ_quad hqQ)) = 0 := by
          ext x y; exact polarVal_zero_of_mem_affine haff x y
        have hrk0 : quadRank (pullAff_isQuad 0 K.subtype (hQ_quad hqQ)) = 0 :=
          (altRank_eq_zero_iff _).mpr hpol0
        have hge4 := hrk_ge_4 q hqQ hq0
        omega
      refine slackClosed_succ_of_restrict (affineSubspace_le_rk2Span A) hProper
        (rk2Span_isMulClosedIn le_sup_left hA_quad) s' ?_
      intro u hu v hv _
      rw [hrk2_eq] at hu hv
      rcases hu with ⟨ℓ, c₀, huEq⟩
      rcases hv with ⟨ℓ₂, c₂, hvEq⟩
      let K' : Submodule (ZMod 2) E := (LinearMap.ker ℓ).map K.subtype
      have hK'_le : K' ≤ K := by rintro _ ⟨z, _, rfl⟩; exact z.2
      let ι : ↥K' →ₗ[ZMod 2] ↥K := Submodule.inclusion hK'_le
      have hK'_dim : Module.finrank (ZMod 2) K ≤ Module.finrank (ZMod 2) K' + 1 := by
        have hmap : Module.finrank (ZMod 2) K' = Module.finrank (ZMod 2) (LinearMap.ker ℓ) :=
          finrank_map_eq_of_inj K.subtype K.injective_subtype (LinearMap.ker ℓ)
        have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
        have hrg : Module.finrank (ZMod 2) (LinearMap.range ℓ) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range ℓ)
          simpa [Module.finrank_self] using this
        omega
      have hK'_le_E : Module.finrank (ZMod 2) K' ≤ Module.finrank (ZMod 2) E := Submodule.finrank_le _
      let t' := Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) K'
      have ht'_le : t' ≤ t + 1 := by omega
      have hSlack' : SlackClosed s' ((affineSubspace ↥K') ⊔ Q.map (pullAff 0 K'.subtype)) :=
        ih t' K' (by omega) (by omega)
      have hpull_eq : (affineSubspace ↥K') ⊔ A.map (pullAff 0 ι) =
          (affineSubspace ↥K') ⊔ Q.map (pullAff 0 K'.subtype) := by
        apply le_antisymm
        · apply sup_le le_sup_left
          rw [Submodule.map_sup]
          apply sup_le
          · rintro _ ⟨f, hf, rfl⟩; exact Submodule.mem_sup_left (pullAff_mem_affine 0 ι hf)
          · rintro _ ⟨_, ⟨q, hqQ, rfl⟩, rfl⟩
            apply Submodule.mem_sup_right
            exact ⟨q, hqQ, by funext z; simp [pullAff, ι]⟩
        · apply sup_le le_sup_left
          rintro _ ⟨q, hqQ, rfl⟩
          apply Submodule.mem_sup_right
          exact ⟨pullAff 0 K.subtype q, Submodule.mem_sup_right ⟨q, hqQ, rfl⟩,
            by funext z; simp [pullAff, ι]⟩
      refine ⟨↥K', inferInstance, inferInstance, Fintype.ofFinite ↥K', 0, ι, ?_, ?_⟩
      · apply Submodule.mem_sup_left
        refine ⟨c₀ • (ℓ₂.comp ι), c₀ * c₂, fun z => ?_⟩
        have hℓz : ℓ (ι z) = 0 := by
          rcases z.2 with ⟨w, hwKer, hwEq⟩
          have hιw : ι z = w := Subtype.ext hwEq.symm
          rw [hιw]; exact LinearMap.mem_ker.mp hwKer
        simp only [pullAff, LinearMap.coe_mk, AddHom.coe_mk, zero_add, Pi.mul_apply,
          huEq (ι z), hvEq (ι z), hℓz, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
        ring
      · rwa [hpull_eq]

/-- **Universal Unrestricted Min-Rank Theorem (`mc_ge_r1_add_d0_sub_1`):**
For ANY Boolean map `F : (Fin d → Bool) → Fin m → Bool` whose ambient subspace under a linear
equivalence `e : E ≃ₗ (Fin d → ZMod 2)` equals `affineSubspace E ⊔ Q` with `Q ≤ quadSubspace E`,
`finrank(Aff) + r₁ ≤ finrank(ambientSubspace F)`, `Q ≠ ⊥`, and every nonzero `q ∈ Q` having
`quadRank q ≥ 2 * d₀` (`d₀ ≥ 1`):
EVERY unrestricted non-bilinear `AND/XOR/1` circuit `C` computing `F` satisfies
**`r₁ + d₀ - 1 ≤ C.mcSize`**! -/
theorem mc_ge_r1_add_d0_sub_1 {d m r₁ d₀ : ℕ} {E : Type}
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    {F : (Fin d → Bool) → Fin m → Bool}
    (e : E ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (Q : Submodule (ZMod 2) (F2Fun E))
    (hMap : (ambientSubspace F).map (pullAff 0 e.toLinearMap) = (affineSubspace E) ⊔ Q)
    (hQ_quad : Q ≤ quadSubspace E)
    (hQ_ne : Q ≠ ⊥)
    (hd₀ : 1 ≤ d₀)
    (hQ_rk : ∀ q ∈ Q, q ≠ 0 → ∀ (hq : IsQuad q), 2 * d₀ ≤ quadRank hq)
    (hr₁ : Module.finrank (ZMod 2) (affineSubspace (Fin d → ZMod 2)) + r₁ ≤
      Module.finrank (ZMod 2) (ambientSubspace F))
    (C : MCCircuit d m) (hC : C.computes F) :
    r₁ + d₀ - 1 ≤ C.mcSize := by
  by_cases hd1 : d₀ = 1
  · subst hd1
    rcases mcProgram_exists_gateChain C.prog with ⟨W, hChain, hWires⟩
    have hAffW := gateChain_affine_le hChain
    have hAW : ambientSubspace F ≤ W := by
      apply sup_le hAffW
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      dsimp only
      have hEq : (fun x : Fin d → ZMod 2 => boolToZ2 (F (fun i => z2ToBool (x i)) j)) =
          (fun x => boolToZ2 ((C.outputs j).eval (C.prog.evalWires (fun i => z2ToBool (x i))))) := by
        funext x; exact congrArg boolToZ2 (congrFun (hC (fun i => z2ToBool (x i))) j).symm
      rw [hEq]
      exact mcAffine_eval_mem hAffW C.prog.evalWires hWires (C.outputs j)
    have hdimW := gateChain_finrank_le hChain
    have hle := Submodule.finrank_mono hAW
    omega
  · have hd2 : 2 ≤ d₀ := by omega
    let s := d₀ - 2
    have hSlack_top : SlackClosed s ((affineSubspace ↥(⊤ : Submodule (ZMod 2) E)) ⊔
        Q.map (pullAff 0 (⊤ : Submodule (ZMod 2) E).subtype)) :=
      universal_minRank_slackClosed Q hQ_quad hQ_ne d₀ hQ_rk s 0 ⊤
        (by rw [finrank_top, add_zero]) (by omega)
    let _ : Fintype ↥(⊤ : Submodule (ZMod 2) E) := Fintype.ofFinite _
    let eTop : (⊤ : Submodule (ZMod 2) E) ≃ₗ[ZMod 2] E := Submodule.topEquiv
    have hSlack_E : SlackClosed s ((affineSubspace E) ⊔ Q) := by
      refine slackClosed_of_linearEquiv eTop ?_
      have hsub : eTop.toLinearMap = (⊤ : Submodule (ZMod 2) E).subtype := rfl
      rw [hsub, Submodule.map_sup]
      have hAff_eq : (affineSubspace E).map (pullAff 0 (⊤ : Submodule (ZMod 2) E).subtype) =
          affineSubspace ↥(⊤ : Submodule (ZMod 2) E) := by
        apply le_antisymm
        · rintro _ ⟨f, hf, rfl⟩; exact pullAff_mem_affine 0 _ hf
        · rintro f ⟨ℓ, c, hf⟩
          refine ⟨fun x => ℓ ⟨x, trivial⟩ + c, ⟨ℓ.comp eTop.symm.toLinearMap, c, fun _ => rfl⟩, ?_⟩
          funext z; simpa [pullAff, eTop] using (hf z).symm
      rw [hAff_eq]
      exact hSlack_top
    have hSlack_amb : SlackClosed s (ambientSubspace F) := by
      refine slackClosed_of_linearEquiv e ?_
      rwa [hMap]
    have hmc := mc_ge_of_slackClosed hSlack_amb hr₁ C hC
    omega

/-- **Track 1 Headline (`mc_fieldMulBool_ge_two_n_sub_1`):**
For EVERY `n ≥ 1`, EVERY degree-`n` field extension `K / 𝔽₂`, EVERY `𝔽₂`-basis `b` of `K`,
and EVERY unrestricted non-bilinear `AND/XOR/1` circuit `C` computing `fieldMulBool b`:
**`2 * n - 1 ≤ C.mcSize`**! -/
theorem mc_fieldMulBool_ge_two_n_sub_1 {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (hn : 1 ≤ n) (b : Module.Basis (Fin n) (ZMod 2) K)
    (C : MCCircuit (n + n) n) (hC : C.computes (fieldMulBool b)) :
    2 * n - 1 ≤ C.mcSize := by
  have : FiniteDimensional (ZMod 2) K := Module.Finite.of_basis b
  have : Finite K := Module.finite_of_finite (ZMod 2)
  have : Fintype K := Fintype.ofFinite K
  have hKdim : Module.finrank (ZMod 2) K = n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hQ_ne : LinearMap.range (fieldMulQuadLin K) ≠ ⊥ := by
    intro hbot
    have hmem : fieldMulQuad (b.coord ⟨0, by omega⟩) ∈ (⊥ : Submodule (ZMod 2) (F2Fun (K × K))) :=
      hbot ▸ ⟨b.coord ⟨0, by omega⟩, rfl⟩
    have h0 : fieldMulQuad (b.coord ⟨0, by omega⟩) = 0 := by simpa using hmem
    have hne : b.coord ⟨0, by omega⟩ ≠ 0 := by
      intro hc
      have := LinearMap.congr_fun hc (b ⟨0, by omega⟩)
      simp [b.coord_apply, b.repr_self] at this
    exact fieldMulQuad_not_mem_affine hn hKdim hne (by rw [h0]; exact Submodule.zero_mem _)
  have hmc := mc_ge_r1_add_d0_sub_1 (r₁ := n) (d₀ := n) (fieldInputEquiv b)
    (LinearMap.range (fieldMulQuadLin K))
    (ambientSubspace_fieldMulBool_map_eq b)
    (by rintro _ ⟨lam, rfl⟩; exact fieldMulQuad_isQuad lam)
    hQ_ne hn
    (by
      rintro _ ⟨lam, rfl⟩ hq0 hq
      have hlam0 : lam ≠ 0 := by
        intro h0; apply hq0; subst h0; funext _; simp [fieldMulQuadLin]
      have heq := fieldMulQuad_quadRank_eq_two_n hKdim hlam0
      have hcongr : quadRank hq = quadRank (fieldMulQuad_isQuad lam) := quadRank_congr hq _ rfl
      omega)
    (le_of_eq (ambientSubspace_fieldMulBool_finrank hn b)) C hC
  omega

/-- **Track 1 Headline — Polynomial-Modulus Form (`mc_gf2nMul_ge_two_n_sub_1`):**
For EVERY `n ≥ 1`, EVERY irreducible polynomial `P ∈ 𝔽₂[X]` of degree `n`, and EVERY unrestricted
non-bilinear `AND/XOR/1` circuit `C` computing `a · b mod P(X)`:
**`2 * n - 1 ≤ C.mcSize`**! -/
theorem mc_gf2nMul_ge_two_n_sub_1 {P : Polynomial (ZMod 2)} {n : ℕ}
    (hn : 1 ≤ n) (hP : Irreducible P) (hdeg : P.natDegree = n)
    (C : MCCircuit (n + n) n) (hC : C.computes (gf2nMul P n)) :
    2 * n - 1 ≤ C.mcSize := by
  have : Fact (Irreducible P) := ⟨hP⟩
  let : Field (AdjoinRoot P) := AdjoinRoot.instField
  rcases gf2nMul_eq_fieldMulBool hP hdeg with ⟨b, hb⟩
  rw [hb] at hC
  exact mc_fieldMulBool_ge_two_n_sub_1 hn b C hC

/-- **Track 1 Headline — Full-16-Gate `B_2` Nonlinear Gate Floor (`b2_nl_gf2nMul_ge_two_n_sub_1`):**
Every unrestricted full-`B_2` circuit computing `GF(2^n)` multiplication uses **`≥ 2 * n - 1`**
nonlinear (`AND`-type) gates! -/
theorem b2_nl_fieldMulBool_ge_two_n_sub_1 {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (hn : 1 ≤ n) (b : Module.Basis (Fin n) (ZMod 2) K)
    (C : B2Circuit (n + n) n) (hC : C.computes (fieldMulBool b)) :
    2 * n - 1 ≤ C.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize C]
  exact mc_fieldMulBool_ge_two_n_sub_1 hn b (b2Circuit_to_mcCircuit C) (b2Circuit_to_mcCircuit_computes C hC)

theorem b2_nl_gf2nMul_ge_two_n_sub_1 {P : Polynomial (ZMod 2)} {n : ℕ}
    (hn : 1 ≤ n) (hP : Irreducible P) (hdeg : P.natDegree = n)
    (C : B2Circuit (n + n) n) (hC : C.computes (gf2nMul P n)) :
    2 * n - 1 ≤ C.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize C]
  exact mc_gf2nMul_ge_two_n_sub_1 hn hP hdeg (b2Circuit_to_mcCircuit C) (b2Circuit_to_mcCircuit_computes C hC)

/-! ### 2.2 BREAKTHROUGH — Slack-1 `deg ≥ 3` Impossibility & Unrestricted `MC(GF(2^n)) ≥ 2n` for ALL `3 ≤ n ≤ 9` (Incl. Exact `MC(GF(2^3)) = 6` & `AES GF(2^8) ≥ 16`!) -/

/-- **5-Line Slack-1 `deg ≥ 3` Impossibility Lemma (`slack1_isQuad_of_rk2Span_eq_aff`):**
If `A ≤ quadSubspace E` contains `affineSubspace E` and has `rk2Span A = affineSubspace E`,
with `¬ A ≤ affineSubspace E`, then ANY `GateChain m W` with `A ≤ W` and `finrank W ≤ finrank A + 1`
(slack `≤ 1`) MUST satisfy **`W ≤ quadSubspace E`** (no degree-`≥ 3` wire can EVER appear!). -/
theorem slack1_isQuad_of_rk2Span_eq_aff {E : Type} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    {A W : Submodule (ZMod 2) (F2Fun E)} {m : ℕ}
    (_hAffA : affineSubspace E ≤ A)
    (hAQuad : A ≤ quadSubspace E)
    (hRk2 : rk2Span A = affineSubspace E)
    (hProper : ¬ A ≤ affineSubspace E)
    (hChain : GateChain m W) (hAW : A ≤ W)
    (hSlack1 : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) A + 1) :
    W ≤ quadSubspace E := by
  by_contra hNotQuad
  have hQlt : W ⊓ quadSubspace E < W := by
    refine lt_of_le_of_ne inf_le_left fun hEq => hNotQuad ?_
    rw [← hEq]; exact inf_le_right
  have hAleQ : A ≤ W ⊓ quadSubspace E := le_inf hAW hAQuad
  have hQdim_lt : Module.finrank (ZMod 2) (W ⊓ quadSubspace E : Submodule (ZMod 2) (F2Fun E)) <
      Module.finrank (ZMod 2) W := Submodule.finrank_lt_finrank_of_lt hQlt
  have hAeqQ : A = W ⊓ quadSubspace E :=
    Submodule.eq_of_le_of_finrank_le hAleQ (by omega)
  -- Walk `hChain`: by induction, every prefix `W' ≤ W` in `GateChain` satisfies `W' ≤ affineSubspace E`!
  have hwalk : ∀ {k : ℕ} {U : Submodule (ZMod 2) (F2Fun E)},
      GateChain k U → U ≤ W → U ≤ affineSubspace E := by
    intro k U hC
    induction hC with
    | nil => intro _; exact le_rfl
    | @step k' U' hU' u v hu hv ih =>
        intro hle
        have hU'W : U' ≤ W := le_trans le_sup_left hle
        have hU'Aff : U' ≤ affineSubspace E := ih hU'W
        have huAff : u ∈ affineSubspace E := hU'Aff hu
        have hvAff : v ∈ affineSubspace E := hU'Aff hv
        have huvQuad : IsQuad (u * v) := isQuad_mul_affine huAff hvAff
        have huvW : u * v ∈ W := hle (Submodule.mem_sup_right (Submodule.subset_span rfl))
        have huvA : u * v ∈ A := by rw [hAeqQ]; exact ⟨huvW, huvQuad⟩
        have huvRk2 : quadRank huvQuad ≤ 2 := altRank_mul_affine_le_two huAff hvAff
        have huvInRk2 : u * v ∈ rk2Span A :=
          Submodule.mem_sup_right (Submodule.subset_span ⟨huvA, huvQuad, huvRk2⟩)
        rw [hRk2] at huvInRk2
        apply sup_le hU'Aff
        rw [Submodule.span_le, Set.singleton_subset_iff]
        exact huvInRk2
  exact hProper (le_trans hAW (hwalk hChain le_rfl))

/-- Any `GateChain m W` with `W ≤ quadSubspace E` is spanned over `affineSubspace E` by at most `m`
rank-`≤ 2` quadratic forms (direct induction via `sharp_quad_prod_rigidity`). -/
lemma gateChain_isQuad_span_rk2 {E : Type} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] :
    ∀ {m : ℕ} {W : Submodule (ZMod 2) (F2Fun E)},
      GateChain m W → W ≤ quadSubspace E →
      ∃ (g : Fin m → F2Fun E) (hg : ∀ i, IsQuad (g i)),
        (∀ i, quadRank (hg i) ≤ 2) ∧
        W ≤ (affineSubspace E) ⊔ Submodule.span (ZMod 2) (Set.range g) := by
  intro m W hChain
  induction hChain with
  | nil =>
      intro _
      exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, le_sup_left⟩
  | @step k U hU u v hu hv ih =>
      intro hle
      have hUQuad : U ≤ quadSubspace E := le_trans le_sup_left hle
      rcases ih hUQuad with ⟨g, hg, hrk, hUspan⟩
      have huQ : IsQuad u := hUQuad hu
      have hvQ : IsQuad v := hUQuad hv
      have huvQ : IsQuad (u * v) := hle (Submodule.mem_sup_right (Submodule.subset_span rfl))
      have h1mem : (fun _ : E => (1 : ZMod 2)) ∈ affineSubspace E := ⟨0, 1, fun _ => by simp⟩
      have h0rk : quadRank (isQuad_zero (E := E)) ≤ 2 := by
        have h0 : polarForm (isQuad_zero (E := E)) = 0 := by
          apply LinearMap.ext; intro a; apply LinearMap.ext; intro b; simp [polarForm, polarVal]
        rw [quadRank, (altRank_eq_zero_iff _).mpr h0]; exact Nat.zero_le 2
      have hpad_step : ∀ (f : F2Fun E) (hf : IsQuad f) (hfrk : quadRank hf ≤ 2)
          (hmem : u * v ∈ (affineSubspace E) ⊔ Submodule.span (ZMod 2) (Set.range (Fin.snoc g f))),
          ∃ (g' : Fin (k + 1) → F2Fun E) (hg' : ∀ i, IsQuad (g' i)),
            (∀ i, quadRank (hg' i) ≤ 2) ∧
            U ⊔ Submodule.span (ZMod 2) {u * v} ≤ (affineSubspace E) ⊔ Submodule.span (ZMod 2) (Set.range g') := by
        intro f hf hfrk hmem
        let g' : Fin (k + 1) → F2Fun E := Fin.snoc g f
        have hg' : ∀ i, IsQuad (g' i) := fun i =>
          Fin.lastCases (by simpa [g'] using hf) (fun j => by simpa [g'] using hg j) i
        have hrk' : ∀ i, quadRank (hg' i) ≤ 2 := fun i => by
          refine Fin.lastCases ?_ ?_ i
          · exact (quadRank_congr (hg' (Fin.last k)) hf (by simp [g'])).trans_le hfrk
          · intro j
            exact (quadRank_congr (hg' j.castSucc) (hg j) (by simp [g'])).trans_le (hrk j)
        have hmono : Submodule.span (ZMod 2) (Set.range g) ≤ Submodule.span (ZMod 2) (Set.range g') := by
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
          exact Submodule.subset_span ⟨i.castSucc, by simp [g']⟩
        refine ⟨g', hg', hrk', sup_le (le_trans hUspan (sup_le_sup_left hmono _)) ?_⟩
        rw [Submodule.span_le, Set.singleton_subset_iff]
        exact hmem
      have hU_in : ∀ (f : F2Fun E), U ≤ (affineSubspace E) ⊔ Submodule.span (ZMod 2) (Set.range (Fin.snoc g f)) := by
        intro f
        have hmono : Submodule.span (ZMod 2) (Set.range g) ≤ Submodule.span (ZMod 2) (Set.range (Fin.snoc g f)) := by
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
          exact Submodule.subset_span ⟨i.castSucc, by simp⟩
        exact le_trans hUspan (sup_le_sup_left hmono _)
      rcases sharp_quad_prod_rigidity huQ hvQ huvQ with h0 | h1 | h2 | h3 | hrk2
      · exact hpad_step 0 isQuad_zero h0rk (by rw [h0]; exact Submodule.zero_mem _)
      · exact hpad_step 0 isQuad_zero h0rk (by rw [h1]; exact hU_in 0 hu)
      · exact hpad_step 0 isQuad_zero h0rk (by rw [h2]; exact hU_in 0 hv)
      · exact hpad_step 0 isQuad_zero h0rk (by
          rw [h3]
          exact Submodule.add_mem _ (Submodule.add_mem _ (hU_in 0 hu) (hU_in 0 hv)) (Submodule.mem_sup_left h1mem))
      · exact hpad_step (u * v) huvQ hrk2
          (Submodule.mem_sup_right (Submodule.subset_span ⟨Fin.last k, by simp⟩))

/-- Helper: Peel `r` gates off a `GateChain (m + r) W` containing `affineSubspace ↥K ⊔ Q.map (pullAff 0 K.subtype)`
when `rk2Span = Aff` holds at each step, landing on a subspace `K' ≤ K` of codimension `≤ t + r`
with a `GateChain m W'`! -/
lemma gateChain_peel_steps {E : Type} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (Q : Submodule (ZMod 2) (F2Fun E))
    (_hQ_quad : Q ≤ quadSubspace E)
    (d₀ : ℕ)
    (_hQ_rk : ∀ q ∈ Q, q ≠ 0 → ∀ (hq : IsQuad q), 2 * d₀ ≤ quadRank hq) :
    ∀ (r m t : ℕ) (K : Submodule (ZMod 2) E) (W : Submodule (ZMod 2) (F2Fun ↥K)),
      Module.finrank (ZMod 2) K + t = Module.finrank (ZMod 2) E →
      t + r + 1 ≤ d₀ →
      GateChain (m + r) W →
      (affineSubspace ↥K) ⊔ Q.map (pullAff 0 K.subtype) ≤ W →
      ∃ (K' : Submodule (ZMod 2) E) (t' : ℕ) (W' : Submodule (ZMod 2) (F2Fun ↥K')),
        Module.finrank (ZMod 2) K' + t' = Module.finrank (ZMod 2) E ∧
        t' ≤ t + r ∧
        GateChain m W' ∧
        (affineSubspace ↥K') ⊔ Q.map (pullAff 0 K'.subtype) ≤ W' := by
  intro r
  induction r with
  | zero =>
      intro m t K W ht _ hChain hAW
      exact ⟨K, t, W, ht, by omega, by simpa using hChain, hAW⟩
  | succ r' ih =>
      intro m t K W ht hbud hChain hAW
      -- Walk `hChain` from the bottom to find the FIRST step whose product leaves `affineSubspace ↥K`!
      -- Either `W ≤ affineSubspace ↥K` (then `W` ALREADY has `GateChain 0`!), OR some step `u * v ∉ Aff`
      -- with `u, v ∈ Aff`!
      have hfirst : (W ≤ affineSubspace ↥K) ∨
          ∃ (ℓ : ↥K →ₗ[ZMod 2] ZMod 2),
            let K₁ : Submodule (ZMod 2) E := (LinearMap.ker ℓ).map K.subtype
            have hle : K₁ ≤ K := by rintro _ ⟨z, _, rfl⟩; exact z.2
            let ι : ↥K₁ →ₗ[ZMod 2] ↥K := Submodule.inclusion hle
            ∃ W₁ : Submodule (ZMod 2) (F2Fun ↥K₁),
              GateChain (m + r') W₁ ∧
              (affineSubspace ↥K₁) ⊔ W.map (pullAff 0 ι) ≤ W₁ := by
        -- Induct on `hChain : GateChain (k + 1) W`!
        have hgen : ∀ {k : ℕ} {U : Submodule (ZMod 2) (F2Fun ↥K)},
            GateChain (k + 1) U →
            (U ≤ affineSubspace ↥K) ∨
            ∃ (ℓ : ↥K →ₗ[ZMod 2] ZMod 2),
              let K₁ : Submodule (ZMod 2) E := (LinearMap.ker ℓ).map K.subtype
              have hle : K₁ ≤ K := by rintro _ ⟨z, _, rfl⟩; exact z.2
              let ι : ↥K₁ →ₗ[ZMod 2] ↥K := Submodule.inclusion hle
              ∃ W₁ : Submodule (ZMod 2) (F2Fun ↥K₁),
                GateChain k W₁ ∧ (affineSubspace ↥K₁) ⊔ U.map (pullAff 0 ι) ≤ W₁ := by
          intro k
          induction k with
          | zero =>
              intro U hU
              cases hU with
              | @step _ U0 hU0 u v hu hv =>
                  cases hU0
                  by_cases huv : u * v ∈ affineSubspace ↥K
                  · left
                    apply sup_le le_rfl
                    rw [Submodule.span_le, Set.singleton_subset_iff]; exact huv
                  · right
                    rcases hu with ⟨ℓ, c₀, huEq⟩
                    rcases hv with ⟨ℓ₂, c₂, hvEq⟩
                    let K₁ : Submodule (ZMod 2) E := (LinearMap.ker ℓ).map K.subtype
                    have hle : K₁ ≤ K := by rintro _ ⟨z, _, rfl⟩; exact z.2
                    let ι : ↥K₁ →ₗ[ZMod 2] ↥K := Submodule.inclusion hle
                    refine ⟨ℓ, affineSubspace ↥K₁, GateChain.nil, ?_⟩
                    apply sup_le le_rfl
                    rw [Submodule.map_sup]
                    apply sup_le
                    · rintro _ ⟨f, hf, rfl⟩; exact pullAff_mem_affine 0 ι hf
                    · rw [Submodule.map_span, Submodule.span_le]
                      rintro _ ⟨_, rfl, rfl⟩
                      refine ⟨c₀ • (ℓ₂.comp ι), c₀ * c₂, fun z => ?_⟩
                      have hℓz : ℓ (ι z) = 0 := by
                        rcases z.2 with ⟨w, hwKer, hwEq⟩
                        have hιw : ι z = w := Subtype.ext hwEq.symm
                        rw [hιw]; exact LinearMap.mem_ker.mp hwKer
                      change u (0 + ι z) * v (0 + ι z) = c₀ * ℓ₂ (ι z) + c₀ * c₂
                      rw [zero_add, huEq (ι z), hvEq (ι z), hℓz, zero_add]
                      ring
          | succ k' ihk =>
              intro U hU
              cases hU with
              | @step _ U0 hU0 u v hu hv =>
                  rcases ihk hU0 with hU0Aff | ⟨ℓ, W₁, hW₁Chain, hW₁le⟩
                  · by_cases huv : u * v ∈ affineSubspace ↥K
                    · left
                      apply sup_le hU0Aff
                      rw [Submodule.span_le, Set.singleton_subset_iff]; exact huv
                    · right
                      rcases hU0Aff hu with ⟨ℓ, c₀, huEq⟩
                      rcases hU0Aff hv with ⟨ℓ₂, c₂, hvEq⟩
                      let K₁ : Submodule (ZMod 2) E := (LinearMap.ker ℓ).map K.subtype
                      have hle : K₁ ≤ K := by rintro _ ⟨z, _, rfl⟩; exact z.2
                      let ι : ↥K₁ →ₗ[ZMod 2] ↥K := Submodule.inclusion hle
                      -- Since `U0 ≤ Aff` and `pullAff 0 ι (u * v) ∈ Aff`, `pullAff 0 ι (U0 ⊔ span {u*v}) ≤ Aff`!
                      -- Pad `GateChain.nil` with `k' + 1` dummy steps `0 * 0`:
                      have hpad : ∀ d : ℕ, GateChain d (affineSubspace ↥K₁) := by
                        intro d; induction d with
                        | zero => exact GateChain.nil
                        | succ d ihd =>
                            have h0 : (0 : F2Fun ↥K₁) ∈ affineSubspace ↥K₁ := Submodule.zero_mem _
                            have hstep := GateChain.step ihd h0 h0
                            have heq : affineSubspace ↥K₁ ⊔ Submodule.span (ZMod 2) {(0 : F2Fun ↥K₁) * 0} =
                                affineSubspace ↥K₁ := by
                              rw [mul_zero, Submodule.span_singleton_eq_bot.mpr rfl, sup_bot_eq]
                            rwa [heq] at hstep
                      refine ⟨ℓ, affineSubspace ↥K₁, hpad (k' + 1), ?_⟩
                      apply sup_le le_rfl
                      rw [Submodule.map_sup]
                      apply sup_le
                      · rintro _ ⟨f, hf, rfl⟩; exact pullAff_mem_affine 0 ι (hU0Aff hf)
                      · rw [Submodule.map_span, Submodule.span_le]
                        rintro _ ⟨_, rfl, rfl⟩
                        refine ⟨c₀ • (ℓ₂.comp ι), c₀ * c₂, fun z => ?_⟩
                        have hℓz : ℓ (ι z) = 0 := by
                          rcases z.2 with ⟨w, hwKer, hwEq⟩
                          have hιw : ι z = w := Subtype.ext hwEq.symm
                          rw [hιw]; exact LinearMap.mem_ker.mp hwKer
                        change u (0 + ι z) * v (0 + ι z) = c₀ * ℓ₂ (ι z) + c₀ * c₂
                        rw [zero_add, huEq (ι z), hvEq (ι z), hℓz, zero_add]
                        ring
                  · right
                    let K₁ : Submodule (ZMod 2) E := (LinearMap.ker ℓ).map K.subtype
                    have hle : K₁ ≤ K := by rintro _ ⟨z, _, rfl⟩; exact z.2
                    let ι : ↥K₁ →ₗ[ZMod 2] ↥K := Submodule.inclusion hle
                    have huW₁ : pullAff 0 ι u ∈ W₁ :=
                      hW₁le (Submodule.mem_sup_right (Submodule.mem_map_of_mem hu))
                    have hvW₁ : pullAff 0 ι v ∈ W₁ :=
                      hW₁le (Submodule.mem_sup_right (Submodule.mem_map_of_mem hv))
                    refine ⟨ℓ, W₁ ⊔ Submodule.span (ZMod 2) {pullAff 0 ι u * pullAff 0 ι v},
                      GateChain.step hW₁Chain huW₁ hvW₁, ?_⟩
                    apply sup_le (le_trans le_sup_left (le_trans hW₁le le_sup_left))
                    rw [Submodule.map_sup]
                    apply sup_le (le_trans (le_trans le_sup_right hW₁le) le_sup_left)
                    rw [Submodule.map_span, Submodule.span_le]
                    rintro _ ⟨_, rfl, rfl⟩
                    have hmul : pullAff 0 ι (u * v) = pullAff 0 ι u * pullAff 0 ι v := by
                      funext z; simp [pullAff]
                    rw [hmul]
                    exact Submodule.mem_sup_right (Submodule.subset_span rfl)
        exact hgen (by simpa [Nat.add_assoc] using hChain)
      rcases hfirst with hWAff | ⟨ℓ, W₁, hW₁Chain, hW₁le⟩
      · -- `W ≤ Aff`, so just pad `GateChain.nil` to `m` steps on `K` itself!
        have hpad : ∀ d : ℕ, GateChain d (affineSubspace ↥K) := by
          intro d; induction d with
          | zero => exact GateChain.nil
          | succ d ihd =>
              have h0 : (0 : F2Fun ↥K) ∈ affineSubspace ↥K := Submodule.zero_mem _
              have hstep := GateChain.step ihd h0 h0
              have heq : affineSubspace ↥K ⊔ Submodule.span (ZMod 2) {(0 : F2Fun ↥K) * 0} =
                  affineSubspace ↥K := by
                rw [mul_zero, Submodule.span_singleton_eq_bot.mpr rfl, sup_bot_eq]
              rwa [heq] at hstep
        exact ⟨K, t, affineSubspace ↥K, ht, by omega, hpad m, le_trans hAW hWAff⟩
      · let K₁ : Submodule (ZMod 2) E := (LinearMap.ker ℓ).map K.subtype
        have hK₁_le : K₁ ≤ K := by rintro _ ⟨z, _, rfl⟩; exact z.2
        let ι : ↥K₁ →ₗ[ZMod 2] ↥K := Submodule.inclusion hK₁_le
        have hK₁_dim : Module.finrank (ZMod 2) K ≤ Module.finrank (ZMod 2) K₁ + 1 := by
          have hmap : Module.finrank (ZMod 2) K₁ = Module.finrank (ZMod 2) (LinearMap.ker ℓ) :=
            finrank_map_eq_of_inj K.subtype K.injective_subtype (LinearMap.ker ℓ)
          have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
          have hrg : Module.finrank (ZMod 2) (LinearMap.range ℓ) ≤ 1 := by
            have := Submodule.finrank_le (LinearMap.range ℓ)
            simpa [Module.finrank_self] using this
          omega
        have hK₁_le_E : Module.finrank (ZMod 2) K₁ ≤ Module.finrank (ZMod 2) E := Submodule.finrank_le _
        let t₁ := Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) K₁
        have hAW₁ : (affineSubspace ↥K₁) ⊔ Q.map (pullAff 0 K₁.subtype) ≤ W₁ := by
          apply sup_le (le_trans le_sup_left hW₁le)
          rintro _ ⟨q, hqQ, rfl⟩
          have hmemW : pullAff 0 K.subtype q ∈ W := hAW (Submodule.mem_sup_right ⟨q, hqQ, rfl⟩)
          have hEq : pullAff 0 K₁.subtype q = pullAff 0 ι (pullAff 0 K.subtype q) := by
            funext z; simp [pullAff, ι]
          rw [hEq]
          exact hW₁le (Submodule.mem_sup_right (Submodule.mem_map_of_mem hmemW))
        rcases ih m t₁ K₁ W₁ (by omega) (by omega) hW₁Chain hAW₁ with ⟨K', t', W', ht', ht'le, hW'Chain, hAW'⟩
        exact ⟨K', t', W', ht', by omega, hW'Chain, hAW'⟩

/-- Elementary helper: on a finite-dimensional `ZMod 2`-space `V`, if `B = G₁ + G₂` with
`altRank B = 4`, `altRank G₁ ≤ 2`, `altRank G₂ ≤ 2`, then `LinearMap.ker B ≤ LinearMap.ker G₁`
and `altRank G₁ = 2`! -/
lemma ker_le_ker_of_altRank_four_eq_add {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V]
    {B G₁ G₂ : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2}
    (hB : B = G₁ + G₂) (hrB : altRank B = 4)
    (hr1 : altRank G₁ ≤ 2) (hr2 : altRank G₂ ≤ 2) :
    LinearMap.ker B ≤ LinearMap.ker G₁ ∧ altRank G₁ = 2 := by
  have hle : LinearMap.range B ≤ LinearMap.range G₁ ⊔ LinearMap.range G₂ := by
    rintro _ ⟨x, rfl⟩
    rw [hB, LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range G₁) (LinearMap.range G₂)
  have hmono := Submodule.finrank_mono hle
  unfold altRank at hrB hr1 hr2
  have hinf0 : Module.finrank (ZMod 2) (LinearMap.range G₁ ⊓ LinearMap.range G₂ :
      Submodule (ZMod 2) (V →ₗ[ZMod 2] ZMod 2)) = 0 := by omega
  have hinf_bot : LinearMap.range G₁ ⊓ LinearMap.range G₂ = ⊥ :=
    (Submodule.finrank_eq_zero).mp hinf0
  refine ⟨?_, by unfold altRank; omega⟩
  intro x hx
  rw [LinearMap.mem_ker, hB, LinearMap.add_apply] at hx
  have heq : G₁ x = G₂ x := by
    ext y
    have hy := LinearMap.congr_fun hx y
    exact (z2_eq_iff_add_eq_zero _ _).mpr hy
  have hmem : G₁ x ∈ LinearMap.range G₁ ⊓ LinearMap.range G₂ :=
    ⟨⟨x, rfl⟩, heq ▸ ⟨x, rfl⟩⟩
  rw [hinf_bot, Submodule.mem_bot] at hmem
  exact hmem

/-- Elementary helper: on a `ZMod 2`-space `V`, if a subspace `U ≤ V` satisfies `finrank U + 2 = finrank V`,
and `G₁, G₂` are TWO nonzero alternating bilinear forms on `V` both vanishing on `U` (`U ≤ ker G_i`),
then `G₁ = G₂`! (Uniqueness of the nonzero alternating form on the 2-dimensional quotient `V / U`.) -/
lemma alt_eq_of_codim_two_le_ker {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V]
    {U : Submodule (ZMod 2) V}
    (hU : Module.finrank (ZMod 2) U + 2 = Module.finrank (ZMod 2) V)
    {G₁ G₂ : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2}
    (hAlt1 : ∀ x, G₁ x x = 0) (hAlt2 : ∀ x, G₂ x x = 0)
    (hSym1 : ∀ x y, G₁ x y = G₁ y x) (hSym2 : ∀ x y, G₂ x y = G₂ y x)
    (hK1 : U ≤ LinearMap.ker G₁) (hK2 : U ≤ LinearMap.ker G₂)
    (hne1 : G₁ ≠ 0) (hne2 : G₂ ≠ 0) :
    G₁ = G₂ := by
  rcases Submodule.exists_isCompl U with ⟨W, hW⟩
  have hWdim : Module.finrank (ZMod 2) W = 2 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsup
    omega
  let bW : Module.Basis (Fin 2) (ZMod 2) ↥W := Module.finBasisOfFinrankEq (ZMod 2) ↥W hWdim
  let e0 : V := (bW 0).1
  let e1 : V := (bW 1).1
  -- Every `x : V` decomposes as `u + a • e0 + b • e1` with `u ∈ U`:
  have hdecomp : ∀ x : V, ∃ (u : V) (a b : ZMod 2), u ∈ U ∧ x = u + a • e0 + b • e1 := by
    intro x
    have htop : x ∈ U ⊔ W := by rw [hW.sup_eq_top]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp htop with ⟨u, hu, w, hw, rfl⟩
    have hw_eq : (⟨w, hw⟩ : ↥W) = (bW.repr ⟨w, hw⟩ 0) • bW 0 + (bW.repr ⟨w, hw⟩ 1) • bW 1 := by
      have hs := (bW.sum_repr ⟨w, hw⟩).symm
      rw [Fin.sum_univ_two] at hs; exact hs
    refine ⟨u, bW.repr ⟨w, hw⟩ 0, bW.repr ⟨w, hw⟩ 1, hu, ?_⟩
    have hw_val : w = (bW.repr ⟨w, hw⟩ 0) • e0 + (bW.repr ⟨w, hw⟩ 1) • e1 :=
      congrArg Subtype.val hw_eq
    conv_lhs => rw [hw_val]
    rw [add_assoc]
  -- Evaluate any alternating form `G` vanishing on `U`:
  have heval : ∀ (G : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
      (∀ x, G x x = 0) → (∀ x y, G x y = G y x) → (U ≤ LinearMap.ker G) →
      ∀ (u₁ u₂ : V) (a₁ b₁ a₂ b₂ : ZMod 2), u₁ ∈ U → u₂ ∈ U →
        G (u₁ + a₁ • e0 + b₁ • e1) (u₂ + a₂ • e0 + b₂ • e1) =
          (a₁ * b₂ + b₁ * a₂) * G e0 e1 := by
    intro G hAlt hSym hK u₁ u₂ a₁ b₁ a₂ b₂ hu₁ hu₂
    have hGu₁ : ∀ y, G u₁ y = 0 := fun y => LinearMap.congr_fun (LinearMap.mem_ker.mp (hK hu₁)) y
    have hGu₂ : ∀ x, G x u₂ = 0 := fun x => by
      rw [hSym]; exact LinearMap.congr_fun (LinearMap.mem_ker.mp (hK hu₂)) x
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hGu₁, hGu₂, hAlt e0, hAlt e1, hSym e1 e0, mul_zero, add_zero, zero_add]
    ring
  have hval1 : G₁ e0 e1 = 1 := by
    rcases z2_eq_zero_or_one (G₁ e0 e1) with h0 | h1
    · exfalso; apply hne1; ext x y
      rcases hdecomp x with ⟨u₁, a₁, b₁, hu₁, rfl⟩
      rcases hdecomp y with ⟨u₂, a₂, b₂, hu₂, rfl⟩
      rw [heval G₁ hAlt1 hSym1 hK1 u₁ u₂ a₁ b₁ a₂ b₂ hu₁ hu₂, h0, mul_zero]; rfl
    · exact h1
  have hval2 : G₂ e0 e1 = 1 := by
    rcases z2_eq_zero_or_one (G₂ e0 e1) with h0 | h1
    · exfalso; apply hne2; ext x y
      rcases hdecomp x with ⟨u₁, a₁, b₁, hu₁, rfl⟩
      rcases hdecomp y with ⟨u₂, a₂, b₂, hu₂, rfl⟩
      rw [heval G₂ hAlt2 hSym2 hK2 u₁ u₂ a₁ b₁ a₂ b₂ hu₁ hu₂, h0, mul_zero]; rfl
    · exact h1
  ext x y
  rcases hdecomp x with ⟨u₁, a₁, b₁, hu₁, rfl⟩
  rcases hdecomp y with ⟨u₂, a₂, b₂, hu₂, rfl⟩
  rw [heval G₁ hAlt1 hSym1 hK1 u₁ u₂ a₁ b₁ a₂ b₂ hu₁ hu₂,
      heval G₂ hAlt2 hSym2 hK2 u₁ u₂ a₁ b₁ a₂ b₂ hu₁ hu₂, hval1, hval2]

/-- Elementary 3-line Non-Degeneracy Lemma in ANY finite field `K / 𝔽₂` of degree `n`:
If two `𝔽₂`-subspaces `U, A ≤ K` satisfy `dim U + dim A > n`, then
`Submodule.span (ZMod 2) {u * a | u ∈ U, a ∈ A} = ⊤`! -/
lemma field_subspace_mul_eq_top_of_finrank_gt {K : Type} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] {n : ℕ} (hn : Module.finrank (ZMod 2) K = n)
    (U A : Submodule (ZMod 2) K)
    (hsum : n < Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) A) :
    Submodule.span (ZMod 2) { z : K | ∃ u ∈ U, ∃ a ∈ A, z = u * a } = ⊤ := by
  let S := Submodule.span (ZMod 2) { z : K | ∃ u ∈ U, ∃ a ∈ A, z = u * a }
  by_contra hne
  -- There exists a nonzero linear functional `ψ : K →ₗ ZMod 2` vanishing on `S`:
  rcases Submodule.exists_isCompl S with ⟨C, hC⟩
  have hCne : C ≠ ⊥ := by
    intro hbot; apply hne
    have := hC.sup_eq_top; rwa [hbot, sup_bot_eq] at this
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hCne with ⟨c₀, hc₀C, hc₀ne⟩
  let spanC0 := Submodule.span (ZMod 2) ({⟨c₀, hc₀C⟩} : Set ↥C)
  rcases Submodule.exists_isCompl spanC0 with ⟨C', hC'⟩
  have huniq : ∀ x : ↥spanC0, ∃! r : ZMod 2, r • (⟨c₀, hc₀C⟩ : ↥C) = x.1 := by
    intro x
    rcases Submodule.mem_span_singleton.mp x.2 with ⟨r, hr⟩
    refine ⟨r, hr, fun r' hr' => ?_⟩
    rcases z2_eq_zero_or_one r with rfl | rfl <;> rcases z2_eq_zero_or_one r' with rfl | rfl
    · rfl
    · rw [zero_smul] at hr; rw [one_smul] at hr'
      exact absurd (congrArg Subtype.val (hr'.trans hr.symm)) hc₀ne
    · rw [one_smul] at hr; rw [zero_smul] at hr'
      exact absurd (congrArg Subtype.val (hr.trans hr'.symm)) hc₀ne
    · rfl
  let coord : ↥spanC0 →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => (huniq x).choose
      map_add' := fun x₁ x₂ => by
        have h1 := (huniq x₁).choose_spec.1
        have h2 := (huniq x₂).choose_spec.1
        have hsum' : ((huniq x₁).choose + (huniq x₂).choose) • (⟨c₀, hc₀C⟩ : ↥C) = (x₁ + x₂).1 := by
          rw [add_smul, h1, h2]; rfl
        exact ((huniq (x₁ + x₂)).choose_spec.2 _ hsum').symm
      map_smul' := fun r x => by
        have h1 := (huniq x).choose_spec.1
        have hsm' : (r * (huniq x).choose) • (⟨c₀, hc₀C⟩ : ↥C) = (r • x).1 := by
          rw [mul_smul, h1]; rfl
        exact ((huniq (r • x)).choose_spec.2 _ hsm').symm }
  let ψ : K →ₗ[ZMod 2] ZMod 2 :=
    coord.comp ((spanC0.projectionOnto C' hC').comp (C.projectionOnto S hC.symm))
  have hψc0 : ψ c₀ = 1 := by
    change coord (spanC0.projectionOnto C' hC' (C.projectionOnto S hC.symm c₀)) = 1
    rw [Submodule.projectionOnto_apply_left hC.symm ⟨c₀, hc₀C⟩]
    have hmem : (⟨c₀, hc₀C⟩ : ↥C) ∈ spanC0 := Submodule.subset_span (Set.mem_singleton _)
    rw [Submodule.projectionOnto_apply_left hC' ⟨⟨c₀, hc₀C⟩, hmem⟩]
    exact ((huniq ⟨⟨c₀, hc₀C⟩, hmem⟩).choose_spec.2 1 (one_smul _ _)).symm
  have hψne : ψ ≠ 0 := fun h0 => by
    have h1 := LinearMap.congr_fun h0 c₀
    simp [hψc0] at h1
  have hψS : ∀ z ∈ S, ψ z = 0 := by
    intro z hz
    change coord (spanC0.projectionOnto C' hC' (C.projectionOnto S hC.symm z)) = 0
    have hz0 : C.projectionOnto S hC.symm z = 0 := Submodule.projectionOnto_apply_right hC.symm ⟨z, hz⟩
    rw [hz0, map_zero, map_zero]
  -- Non-degenerate pairing `Φ : K →ₗ (A →ₗ ZMod 2)`, `u ↦ (a ↦ ψ (u * a))`:
  let Φ : K →ₗ[ZMod 2] (↥A →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun u =>
        { toFun := fun a => ψ (u * a.1)
          map_add' := fun a₁ a₂ => by simp [mul_add]
          map_smul' := fun r a => by
            change ψ (u * (r • a.1)) = r * ψ (u * a.1)
            rw [mul_smul_comm, map_smul]; rfl }
      map_add' := fun u₁ u₂ => by ext a; simp [add_mul]
      map_smul' := fun r u => by
        ext a; change ψ ((r • u) * a.1) = r * ψ (u * a.1)
        rw [smul_mul_assoc, map_smul]; rfl }
  -- Surjectivity of `Φ`: every functional on `A` extends to `K`, and `u ↦ (x ↦ ψ(u * x))` is bijective on `K`!
  let Ψfull : K →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun u =>
        { toFun := fun x => ψ (u * x)
          map_add' := fun x₁ x₂ => by simp [mul_add]
          map_smul' := fun r x => by
            change ψ (u * (r • x)) = r * ψ (u * x)
            rw [mul_smul_comm, map_smul]; rfl }
      map_add' := fun u₁ u₂ => by ext x; simp [add_mul]
      map_smul' := fun r u => by
        ext x; change ψ ((r • u) * x) = r * ψ (u * x)
        rw [smul_mul_assoc, map_smul]; rfl }
  have hΨinj : Function.Injective Ψfull := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hu0
    apply hψne; ext z
    have := LinearMap.congr_fun hu (u⁻¹ * z)
    change ψ (u * (u⁻¹ * z)) = 0 at this
    rwa [← mul_assoc, mul_inv_cancel₀ hu0, one_mul] at this
  have hΨsurj : Function.Surjective Ψfull :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Subspace.dual_finrank_eq])).mp hΨinj
  have hΦsurj : Function.Surjective Φ := by
    intro φ
    rcases Submodule.exists_isCompl A with ⟨CA, hCA⟩
    let φExt : K →ₗ[ZMod 2] ZMod 2 := φ.comp (A.projectionOnto CA hCA)
    rcases hΨsurj φExt with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    ext ⟨a, ha⟩
    change ψ (u * a) = φ ⟨a, ha⟩
    have := LinearMap.congr_fun hu a
    change ψ (u * a) = φ (A.projectionOnto CA hCA a) at this
    rw [Submodule.projectionOnto_apply_left hCA ⟨a, ha⟩] at this
    exact this
  have hUleKer : U ≤ LinearMap.ker Φ := by
    intro u hu
    ext ⟨a, ha⟩
    exact hψS (u * a) (Submodule.subset_span ⟨u, hu, a, ha, rfl⟩)
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hΦsurj, finrank_top, Subspace.dual_finrank_eq, hn] at hrn
  have hUle := Submodule.finrank_mono hUleKer
  omega

/-- **Unique `[n + 1, n, 2]` Even-Parity Code Extraction:**
If an injective linear map `ψ : K* →ₗ (Fin (n + 1) → ZMod 2)` (with `dim K* = n`) has
`2 ≤ hammingWeight (ψ lam)` for every `lam ≠ 0`, then its range is the unique even-parity code
`{v | ∑ i, v i = 0}`, hence there exist linearly independent `lam_1, ..., lam_n` with
`ψ(lam_i) = e_0 + e_i` (for `i : Fin n`, `e_0 = single 0 1`, `e_i = single i.succ 1`)! -/
lemma even_parity_code_basis {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {n : ℕ} (hV : Module.finrank (ZMod 2) V = n)
    (ψ : V →ₗ[ZMod 2] (Fin (n + 1) → ZMod 2))
    (hdist : ∀ v : V, v ≠ 0 → 2 ≤ hammingWeight (ψ v)) :
    ∃ (lam : Fin n → V),
      LinearIndependent (ZMod 2) lam ∧
      (∀ i : Fin n, ψ (lam i) = Pi.single 0 1 + Pi.single i.succ 1) := by
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have h2 := hdist v hv0
    rw [hv] at h2
    have h0 : hammingWeight (0 : Fin (n + 1) → ZMod 2) = 0 := by unfold hammingWeight; simp
    omega
  have hrg_dim : Module.finrank (ZMod 2) (LinearMap.range ψ) = n := by
    rw [(LinearEquiv.ofInjective ψ hinj).symm.finrank_eq, hV]
  -- Define even-parity subspace `E := {w | ∑ i, w i = 0}`:
  let parity : (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => ∑ i : Fin (n + 1), w i
      map_add' := fun _ _ => by simp [Finset.sum_add_distrib]
      map_smul' := fun c _ => by simp [Finset.mul_sum] }
  -- Prove `LinearMap.range ψ = LinearMap.ker parity`!
  -- First pick a nonzero functional `φ : (Fin (n+1) → ZMod 2) →ₗ ZMod 2` vanishing on `range ψ`:
  rcases Submodule.exists_isCompl (LinearMap.range ψ) with ⟨C, hC⟩
  have hCdim : Module.finrank (ZMod 2) C = 1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range ψ) C
    rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero, hrg_dim,
        Module.finrank_fin_fun] at hsup
    omega
  have hCne : C ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hCdim; omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hCne with ⟨c₀, hc₀C, hc₀ne⟩
  have huniq : ∀ x : ↥C, ∃! r : ZMod 2, r • (⟨c₀, hc₀C⟩ : ↥C) = x := by
    have hsp : Submodule.span (ZMod 2) ({⟨c₀, hc₀C⟩} : Set ↥C) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton (fun h => hc₀ne (congrArg Subtype.val h)), hCdim]
    intro x
    have hx : x ∈ Submodule.span (ZMod 2) ({⟨c₀, hc₀C⟩} : Set ↥C) := hsp ▸ Submodule.mem_top
    rcases Submodule.mem_span_singleton.mp hx with ⟨r, hr⟩
    refine ⟨r, hr, fun r' hr' => ?_⟩
    rcases z2_eq_zero_or_one r with rfl | rfl <;> rcases z2_eq_zero_or_one r' with rfl | rfl
    · rfl
    · rw [zero_smul] at hr; rw [one_smul] at hr'
      exact absurd (congrArg Subtype.val (hr'.trans hr.symm)) hc₀ne
    · rw [one_smul] at hr; rw [zero_smul] at hr'
      exact absurd (congrArg Subtype.val (hr.trans hr'.symm)) hc₀ne
    · rfl
  let coord : ↥C →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => (huniq x).choose
      map_add' := fun x₁ x₂ => by
        have h1 := (huniq x₁).choose_spec.1
        have h2 := (huniq x₂).choose_spec.1
        have hsum' : ((huniq x₁).choose + (huniq x₂).choose) • (⟨c₀, hc₀C⟩ : ↥C) = x₁ + x₂ := by
          rw [add_smul, h1, h2]
        exact ((huniq (x₁ + x₂)).choose_spec.2 _ hsum').symm
      map_smul' := fun r x => by
        have h1 := (huniq x).choose_spec.1
        have hsm' : (r * (huniq x).choose) • (⟨c₀, hc₀C⟩ : ↥C) = r • x := by
          rw [mul_smul, h1]
        exact ((huniq (r • x)).choose_spec.2 _ hsm').symm }
  let φ : (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    coord.comp (C.projectionOnto (LinearMap.range ψ) hC.symm)
  have hker_eq : LinearMap.ker φ = LinearMap.range ψ := by
    ext w
    simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply]
    constructor
    · intro h0
      have hproj0 : C.projectionOnto (LinearMap.range ψ) hC.symm w = 0 := by
        have hspec := (huniq (C.projectionOnto (LinearMap.range ψ) hC.symm w)).choose_spec.1
        change (huniq _).choose = 0 at h0
        rw [h0, zero_smul] at hspec; exact hspec.symm
      -- `w = proj_C w + proj_{range ψ} w`, so `proj_C w = 0 → w ∈ range ψ`:
      have htop : w ∈ C ⊔ LinearMap.range ψ := by rw [hC.symm.sup_eq_top]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp htop with ⟨c, hc, u, hu, rfl⟩
      have hp : C.projectionOnto (LinearMap.range ψ) hC.symm (c + u) = ⟨c, hc⟩ := by
        rw [map_add, Submodule.projectionOnto_apply_left hC.symm ⟨c, hc⟩,
            Submodule.projectionOnto_apply_right hC.symm ⟨u, hu⟩, add_zero]
      rw [hp] at hproj0
      have hc0' : c = 0 := congrArg Subtype.val hproj0
      rw [hc0', zero_add]; exact hu
    · intro hw
      rw [Submodule.projectionOnto_apply_right hC.symm ⟨w, hw⟩, map_zero]
  -- Every basis vector `Pi.single i 1` has `φ (Pi.single i 1) = 1` (else `Pi.single i 1 ∈ ker φ = range ψ`, weight 1!):
  have hφ_single : ∀ i : Fin (n + 1), φ (Pi.single i 1) = 1 := by
    intro i
    rcases z2_eq_zero_or_one (φ (Pi.single i 1)) with h0 | h1
    · exfalso
      have hmem : Pi.single i (1 : ZMod 2) ∈ LinearMap.range ψ := by rw [← hker_eq]; exact h0
      rcases hmem with ⟨v, hv⟩
      have hv0 : v ≠ 0 := by
        intro h; rw [h, map_zero] at hv
        have := congrFun hv i; simp at this
      have h2 := hdist v hv0
      rw [hv] at h2
      have hw1 : hammingWeight (Pi.single i (1 : ZMod 2) : Fin (n + 1) → ZMod 2) = 1 := by
        unfold hammingWeight
        have hEq : (Finset.univ.filter fun j : Fin (n + 1) => (Pi.single i (1 : ZMod 2) : Fin (n + 1) → ZMod 2) j ≠ 0) = {i} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        rw [hEq, Finset.card_singleton]
      omega
    · exact h1
  -- Therefore `Pi.single 0 1 + Pi.single i.succ 1 ∈ ker φ = range ψ` for every `i : Fin n`!
  have hex : ∀ i : Fin n, ∃ v : V, ψ v = Pi.single 0 1 + Pi.single i.succ 1 := by
    intro i
    have hmem : Pi.single 0 (1 : ZMod 2) + Pi.single i.succ (1 : ZMod 2) ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, map_add, hφ_single 0, hφ_single i.succ]; decide
    rw [hker_eq] at hmem
    exact hmem
  choose lam hlam using hex
  refine ⟨lam, ?_, hlam⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hψ0 : ψ (∑ j : Fin n, g j • lam j) = 0 := by rw [hg, map_zero]
  rw [map_sum] at hψ0
  have hval := congrFun hψ0 i.succ
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hlam, Pi.add_apply,
    Pi.zero_apply] at hval
  have hzero0 : (Pi.single (0 : Fin (n + 1)) (1 : ZMod 2) : Fin (n + 1) → ZMod 2) i.succ = 0 :=
    Pi.single_eq_of_ne (Fin.succ_ne_zero i) _
  simp only [hzero0, zero_add] at hval
  rw [Finset.sum_eq_single i] at hval
  · simpa using hval
  · intro j _ hji
    have hne : i.succ ≠ j.succ := fun h => hji (Fin.succ_injective _ h).symm
    rw [Pi.single_eq_of_ne hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

set_option maxHeartbeats 600000 in
/-- **Track 1 BREAKTHROUGH (`mc_fieldMulBool_ge_two_n_of_le_nine`):**
For EVERY `n` with **`3 ≤ n ≤ 9`**, EVERY degree-`n` field extension `K / 𝔽₂`, EVERY `𝔽₂`-basis `b`,
and EVERY **UNRESTRICTED** (arbitrary-depth, arbitrary-degree!) `AND/XOR/1` circuit `C` computing
`fieldMulBool b`:
**`2 * n ≤ C.mcSize`** (strictly beating `2n - 1`, including **`GF(2^3) ≥ 6`**, **`GF(2^4) ≥ 8`**,
and **`AES GF(2^8) ≥ 16`** — ZERO SAT, ZERO BRUTE FORCE, PURE ALGEBRA!!)! -/
theorem mc_fieldMulBool_ge_two_n_of_le_nine {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (hn3 : 3 ≤ n) (hn9 : n ≤ 9) (b : Module.Basis (Fin n) (ZMod 2) K)
    (C : MCCircuit (n + n) n) (hC : C.computes (fieldMulBool b)) :
    2 * n ≤ C.mcSize := by
  classical
  have : FiniteDimensional (ZMod 2) K := Module.Finite.of_basis b
  have : Finite K := Module.finite_of_finite (ZMod 2)
  let _ : Fintype K := Fintype.ofFinite K
  have hKdim : Module.finrank (ZMod 2) K = n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hE_dim : Module.finrank (ZMod 2) (K × K) = 2 * n := by rw [Module.finrank_prod, hKdim]; omega
  -- Suppose for contradiction `C.mcSize ≤ 2 * n - 1`:
  by_contra hlt; push Not at hlt
  have hge := mc_fieldMulBool_ge_two_n_sub_1 (by omega) b C hC
  have hm_eq : C.mcSize = 2 * n - 1 := by omega
  -- Obtain `GateChain (2*n - 1) W0` on `K × K` containing `fieldMulAmbient K`:
  rcases mcProgram_exists_gateChain C.prog with ⟨Wraw, hChainRaw, hWiresRaw⟩
  have hAffRaw := gateChain_affine_le hChainRaw
  have hAWraw : ambientSubspace (fieldMulBool b) ≤ Wraw := by
    apply sup_le hAffRaw
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    dsimp only
    have hEq : (fun x : Fin (n + n) → ZMod 2 => boolToZ2 (fieldMulBool b (fun i => z2ToBool (x i)) j)) =
        (fun x => boolToZ2 ((C.outputs j).eval (C.prog.evalWires (fun i => z2ToBool (x i))))) := by
      funext x; exact congrArg boolToZ2 (congrFun (hC (fun i => z2ToBool (x i))) j).symm
    rw [hEq]
    exact mcAffine_eval_mem hAffRaw C.prog.evalWires hWiresRaw (C.outputs j)
  let e := fieldInputEquiv b
  let W0 : Submodule (ZMod 2) (F2Fun (K × K)) := (affineSubspace (K × K)) ⊔ Wraw.map (pullAff 0 e.toLinearMap)
  have hChain0 : GateChain (2 * n - 1) W0 := hm_eq ▸ gateChain_pullAff 0 e.toLinearMap hChainRaw
  have hAW0 : fieldMulAmbient K ≤ W0 := by
    rw [← ambientSubspace_fieldMulBool_map_eq b]
    exact le_trans (Submodule.map_mono hAWraw) le_sup_right
  -- Lift `W0` onto `⊤ : Submodule (ZMod 2) (K × K)` and peel `n - 2` gates!
  let _ : Fintype ↥(⊤ : Submodule (ZMod 2) (K × K)) := Fintype.ofFinite _
  let Wtop : Submodule (ZMod 2) (F2Fun ↥(⊤ : Submodule (ZMod 2) (K × K))) :=
    (affineSubspace _) ⊔ W0.map (pullAff 0 (⊤ : Submodule (ZMod 2) (K × K)).subtype)
  have hChainTop : GateChain ((n + 1) + (n - 2)) Wtop := by
    have heq : (n + 1) + (n - 2) = 2 * n - 1 := by omega
    rw [heq]; exact gateChain_pullAff 0 _ hChain0
  have hAWtop : (affineSubspace _) ⊔ (LinearMap.range (fieldMulQuadLin K)).map
      (pullAff 0 (⊤ : Submodule (ZMod 2) (K × K)).subtype) ≤ Wtop := by
    apply sup_le le_sup_left
    exact le_trans (Submodule.map_mono (le_trans le_sup_right hAW0)) le_sup_right
  have hQ_quad : LinearMap.range (fieldMulQuadLin K) ≤ quadSubspace (K × K) := by
    rintro _ ⟨lam, rfl⟩; exact fieldMulQuad_isQuad lam
  have hQ_rk : ∀ q ∈ LinearMap.range (fieldMulQuadLin K), q ≠ 0 → ∀ (hq : IsQuad q), 2 * n ≤ quadRank hq := by
    rintro _ ⟨lam, rfl⟩ hq0 hq
    have hlam0 : lam ≠ 0 := by
      intro h0; apply hq0; subst h0; funext _; simp [fieldMulQuadLin]
    have heq := fieldMulQuad_quadRank_eq_two_n hKdim hlam0
    have hcongr := quadRank_congr hq (fieldMulQuad_isQuad lam) rfl
    omega
  rcases gateChain_peel_steps (LinearMap.range (fieldMulQuadLin K)) hQ_quad n hQ_rk
      (n - 2) (n + 1) 0 ⊤ Wtop (by rw [finrank_top, add_zero]) (by omega) hChainTop hAWtop with
    ⟨Ksub, t, Wsub, ht_eq, ht_le, hChainSub, hAWsub⟩
  -- Shrink `Ksub` to exact codimension `n - 2` (`dim = n + 2`) if `t < n - 2`!
  have hex_exact : ∃ (Ks : Submodule (ZMod 2) (K × K)) (Ws : Submodule (ZMod 2) (F2Fun ↥Ks)),
      Module.finrank (ZMod 2) Ks = n + 2 ∧
      GateChain (n + 1) Ws ∧
      (affineSubspace ↥Ks) ⊔ (LinearMap.range (fieldMulQuadLin K)).map (pullAff 0 Ks.subtype) ≤ Ws := by
    have hsub_ex : ∃ Ks : Submodule (ZMod 2) (K × K), Ks ≤ Ksub ∧ Module.finrank (ZMod 2) Ks = n + 2 := by
      have hsub_gen : ∀ (d : ℕ) (S : Submodule (ZMod 2) (K × K)),
          n + 2 ≤ Module.finrank (ZMod 2) S → Module.finrank (ZMod 2) S - (n + 2) = d →
          ∃ Ks : Submodule (ZMod 2) (K × K), Ks ≤ S ∧ Module.finrank (ZMod 2) Ks = n + 2 := by
        intro d
        induction d with
        | zero => intro S hge hd; exact ⟨S, le_rfl, by omega⟩
        | succ d' ihd =>
            intro S hge hd
            have hne : S ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hge; omega
            rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨v, hvS, hv0⟩
            let sp := Submodule.span (ZMod 2) ({⟨v, hvS⟩} : Set ↥S)
            rcases Submodule.exists_isCompl sp with ⟨C, hC⟩
            let K1 := C.map S.subtype
            have hK1le : K1 ≤ S := by rintro _ ⟨u, _, rfl⟩; exact u.2
            have hsp1 : Module.finrank (ZMod 2) sp = 1 :=
              finrank_span_singleton (fun h => hv0 (congrArg Subtype.val h))
            have hCdim : Module.finrank (ZMod 2) C + 1 = Module.finrank (ZMod 2) S := by
              have hsup := Submodule.finrank_sup_add_finrank_inf_eq sp C
              rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero, hsp1] at hsup
              omega
            have hK1dim : Module.finrank (ZMod 2) K1 = Module.finrank (ZMod 2) C :=
              finrank_map_eq_of_inj S.subtype S.injective_subtype C
            rcases ihd K1 (by omega) (by omega) with ⟨Ks, hKsle, hKsdim⟩
            exact ⟨Ks, le_trans hKsle hK1le, hKsdim⟩
      exact hsub_gen (Module.finrank (ZMod 2) Ksub - (n + 2)) Ksub (by omega) rfl
    rcases hsub_ex with ⟨Ks, hKsle, hKsdim⟩
    let ι : ↥Ks →ₗ[ZMod 2] ↥Ksub := Submodule.inclusion hKsle
    let Ws : Submodule (ZMod 2) (F2Fun ↥Ks) := (affineSubspace ↥Ks) ⊔ Wsub.map (pullAff 0 ι)
    refine ⟨Ks, Ws, hKsdim, gateChain_pullAff 0 ι hChainSub, ?_⟩
    apply sup_le le_sup_left
    rintro _ ⟨q, hqQ, rfl⟩
    have hEq : pullAff 0 Ks.subtype q = pullAff 0 ι (pullAff 0 Ksub.subtype q) := by
      funext z; simp [pullAff, ι]
    rw [hEq]
    exact Submodule.mem_sup_right (Submodule.mem_map_of_mem (hAWsub (Submodule.mem_sup_right ⟨q, hqQ, rfl⟩)))
  rcases hex_exact with ⟨Ks, Ws, hKsdim, hChainS, hAWS⟩
  let _ : Fintype ↥Ks := Fintype.ofFinite ↥Ks
  let As : Submodule (ZMod 2) (F2Fun ↥Ks) :=
    (affineSubspace ↥Ks) ⊔ (LinearMap.range (fieldMulQuadLin K)).map (pullAff 0 Ks.subtype)
  -- Step 1: On `Ks` (`dim = n + 2`, `codim = n - 2`), every nonzero `q_λ|_Ks` has `quadRank ≥ 4`!
  have hrk_ge_4 : ∀ lam : K →ₗ[ZMod 2] ZMod 2, lam ≠ 0 →
      4 ≤ quadRank (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad lam)) := by
    intro lam hlam
    have h1 := fieldMulQuad_quadRank_eq_two_n hKdim hlam
    have hinter := altRank_interlacing_subspace (polarForm (fieldMulQuad_isQuad lam)) Ks (n - 2) (by omega)
    have hpol : polarForm (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad lam)) =
        pullBilin Ks.subtype (polarForm (fieldMulQuad_isQuad lam)) := by
      ext a b; exact pullAff_polarVal 0 Ks.subtype (fieldMulQuad_isQuad lam) a b
    rw [quadRank, hpol]; unfold quadRank at h1; omega
  have hAs_quad : As ≤ quadSubspace ↥Ks := by
    apply sup_le (affineSubspace_le_quadSubspace ↥Ks)
    rintro _ ⟨_, ⟨lam, rfl⟩, rfl⟩
    exact pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad lam)
  have hRk2_eq : rk2Span As = affineSubspace ↥Ks := by
    apply le_antisymm _ (affineSubspace_le_rk2Span As)
    unfold rk2Span; apply sup_le le_rfl; rw [Submodule.span_le]
    rintro f ⟨hfA, hfQ, hfRk⟩
    rcases Submodule.mem_sup.mp hfA with ⟨a, ha, _, ⟨_, ⟨lam, rfl⟩, rfl⟩, rfl⟩
    by_cases hlam : lam = 0
    · have h0 : fieldMulQuadLin K lam = 0 := by rw [hlam, map_zero]
      rw [h0, map_zero, add_zero]; exact ha
    · have hpol_eq : polarForm hfQ = polarForm (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad lam)) := by
        ext x y
        change polarVal (a + pullAff 0 Ks.subtype (fieldMulQuad lam)) x y =
          polarVal (pullAff 0 Ks.subtype (fieldMulQuad lam)) x y
        rw [polarVal_add, polarVal_zero_of_mem_affine ha x y, zero_add]
      have hrk_eq : quadRank hfQ = quadRank (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad lam)) := by
        unfold quadRank; rw [hpol_eq]
      have h4 := hrk_ge_4 lam hlam; omega
  have hAs_dim : Module.finrank (ZMod 2) As = Module.finrank (ZMod 2) (affineSubspace ↥Ks) + n := by
    let Qmap : (K →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] F2Fun ↥Ks :=
      (pullAff 0 Ks.subtype).comp (fieldMulQuadLin K)
    have hAs_eq : As = affineSubspace ↥Ks ⊔ LinearMap.range Qmap := by
      unfold As; rw [LinearMap.range_comp]
    have hinf : affineSubspace ↥Ks ⊓ LinearMap.range Qmap = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨haff, ⟨lam, rfl⟩⟩
      by_cases hlam : lam = 0
      · rw [hlam, map_zero]; exact Submodule.zero_mem _
      · exfalso
        have hpol0 : polarForm (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad lam)) = 0 := by
          ext x y; exact polarVal_zero_of_mem_affine haff x y
        have hrk0 : quadRank (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad lam)) = 0 :=
          (altRank_eq_zero_iff _).mpr hpol0
        have h4 := hrk_ge_4 lam hlam; omega
    have hinj : Function.Injective Qmap := by
      rw [injective_iff_map_eq_zero]; intro lam h0; by_contra hne
      have hmem : Qmap lam ∈ affineSubspace ↥Ks ⊓ LinearMap.range Qmap :=
        ⟨by rw [h0]; exact Submodule.zero_mem _, ⟨lam, rfl⟩⟩
      have haff : pullAff 0 Ks.subtype (fieldMulQuad lam) ∈ affineSubspace ↥Ks := hmem.1
      have hpol0 : polarForm (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad lam)) = 0 := by
        ext x y; exact polarVal_zero_of_mem_affine haff x y
      have hrk0 : quadRank (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad lam)) = 0 :=
        (altRank_eq_zero_iff _).mpr hpol0
      have h4 := hrk_ge_4 lam hne; omega
    have hrg : Module.finrank (ZMod 2) (LinearMap.range Qmap) = n := by
      rw [(LinearEquiv.ofInjective Qmap hinj).symm.finrank_eq, Subspace.dual_finrank_eq, hKdim]
    rw [hAs_eq]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (affineSubspace ↥Ks) (LinearMap.range Qmap)
    rw [hinf, finrank_bot, add_zero, hrg] at hsup; exact hsup
  have hProper : ¬ As ≤ affineSubspace ↥Ks := by
    intro hle; have := Submodule.finrank_mono hle; omega
  have hWs_dim := gateChain_finrank_le hChainS
  -- Step 2: By Slack-1 Deg-3 Impossibility, `Ws ≤ quadSubspace ↥Ks`!
  have hWs_quad : Ws ≤ quadSubspace ↥Ks :=
    slack1_isQuad_of_rk2Span_eq_aff le_sup_left hAs_quad hRk2_eq hProper hChainS hAWS
      (by rw [hAs_dim]; omega)
  -- Step 3: Extract `n + 1` rank-≤2 quadratics `g : Fin (n+1) → F2Fun ↥Ks` spanning `As`!
  rcases gateChain_isQuad_span_rk2 hChainS hWs_quad with ⟨g, hg, hgrk, hWspan⟩
  let G : Fin (n + 1) → (↥Ks →ₗ[ZMod 2] ↥Ks →ₗ[ZMod 2] ZMod 2) := fun i => polarForm (hg i)
  -- Linear section `ψ : K* →ₗ (Fin (n+1) → ZMod 2)` representing `B_λ|_Ks = ∑ i, ψ(λ)_i • G_i`:
  have hex_rep : ∀ lam : K →ₗ[ZMod 2] ZMod 2,
      ∃ c : Fin (n + 1) → ZMod 2,
        polarForm (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad lam)) =
          ∑ i : Fin (n + 1), c i • G i := by
    intro lam
    have hmem : pullAff 0 Ks.subtype (fieldMulQuad lam) ∈
        (affineSubspace ↥Ks) ⊔ Submodule.span (ZMod 2) (Set.range g) :=
      hWspan (hAWS (Submodule.mem_sup_right ⟨fieldMulQuad lam, ⟨lam, rfl⟩, rfl⟩))
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, q, hqSpan, hEq⟩
    have hq_rep : ∃ c : Fin (n + 1) → ZMod 2, q = ∑ i : Fin (n + 1), c i • g i := by
      let ev : (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] F2Fun ↥Ks :=
        { toFun := fun c => ∑ i : Fin (n + 1), c i • g i
          map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun r c => by simp [Finset.smul_sum, smul_smul] }
      have hrg : Submodule.span (ZMod 2) (Set.range g) ≤ LinearMap.range ev := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        refine ⟨Pi.single i 1, ?_⟩
        change ∑ j : Fin (n + 1), (Pi.single i (1 : ZMod 2) : Fin (n + 1) → ZMod 2) j • g j = g i
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      rcases hrg hqSpan with ⟨c, hc⟩
      exact ⟨c, hc.symm⟩
    rcases hq_rep with ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    ext x y
    change polarVal (pullAff 0 Ks.subtype (fieldMulQuad lam)) x y =
      (∑ i : Fin (n + 1), c i • G i) x y
    rw [← hEq, polarVal_add, polarVal_zero_of_mem_affine ha x y, zero_add]
    have hpol_sum : ∀ (S : Finset (Fin (n + 1))),
        polarVal (∑ i ∈ S, c i • g i) x y = ∑ i ∈ S, c i * polarVal (g i) x y := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [polarVal]
      | @insert k s hk ihs =>
          rw [Finset.sum_insert hk, polarVal_add, ihs, Finset.sum_insert hk]
          congr 1
          rcases z2_eq_zero_or_one (c k) with h0 | h1
          · simp [h0, polarVal]
          · simp [h1]
    rw [hpol_sum Finset.univ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, G,
      polarForm, LinearMap.coe_mk, AddHom.coe_mk]
  -- Pick a linear `ψ : (K →ₗ ZMod 2) →ₗ (Fin (n+1) → ZMod 2)` via basis `b.dualBasis`:
  let bDual : Module.Basis (Fin n) (ZMod 2) (K →ₗ[ZMod 2] ZMod 2) := b.dualBasis
  let ψ : (K →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (Fin (n + 1) → ZMod 2) :=
    bDual.constr (ZMod 2) (fun j => (hex_rep (bDual j)).choose)
  have hψ_rep : ∀ lam : K →ₗ[ZMod 2] ZMod 2,
      polarForm (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad lam)) =
        ∑ i : Fin (n + 1), (ψ lam i) • G i := by
    intro lam
    have hlam_eq : lam = ∑ j : Fin n, (bDual.repr lam j) • bDual j := (bDual.sum_repr lam).symm
    have hB_lin : ∀ l₁ l₂ : K →ₗ[ZMod 2] ZMod 2,
        polarForm (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad (l₁ + l₂))) =
        polarForm (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad l₁)) +
        polarForm (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad l₂)) := by
      intro l₁ l₂; ext x y
      change polarVal (pullAff 0 Ks.subtype (fieldMulQuad (l₁ + l₂))) x y =
        polarVal (pullAff 0 Ks.subtype (fieldMulQuad l₁)) x y +
        polarVal (pullAff 0 Ks.subtype (fieldMulQuad l₂)) x y
      have : pullAff 0 Ks.subtype (fieldMulQuad (l₁ + l₂)) =
          pullAff 0 Ks.subtype (fieldMulQuad l₁) + pullAff 0 Ks.subtype (fieldMulQuad l₂) := by
        funext z; simp [pullAff, fieldMulQuad]
      rw [this, polarVal_add]
    have hB_smul : ∀ (r : ZMod 2) (l : K →ₗ[ZMod 2] ZMod 2),
        polarForm (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad (r • l))) =
        r • polarForm (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad l)) := by
      intro r l; rcases z2_eq_zero_or_one r with rfl | rfl
      · ext x y; simp [polarForm, polarVal, pullAff, fieldMulQuad]
      · simp
    have hB_sum : ∀ (S : Finset (Fin n)) (f : Fin n → ZMod 2),
        polarForm (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad (∑ j ∈ S, f j • bDual j))) =
        ∑ j ∈ S, f j • polarForm (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad (bDual j))) := by
      intro S f
      induction S using Finset.induction_on with
      | empty => ext x y; simp [polarForm, polarVal, pullAff, fieldMulQuad]
      | @insert k s hk ihs =>
          rw [Finset.sum_insert hk, hB_lin, hB_smul, ihs, Finset.sum_insert hk]
    conv_lhs => rw [hlam_eq]
    rw [hB_sum Finset.univ (fun j => bDual.repr lam j)]
    have hstep : ∀ j : Fin n,
        polarForm (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad (bDual j))) =
          ∑ i : Fin (n + 1), (ψ (bDual j) i) • G i := fun j => by
      have hcon : ψ (bDual j) = (hex_rep (bDual j)).choose := bDual.constr_basis _ _ j
      rw [hcon]; exact (hex_rep (bDual j)).choose_spec
    simp_rw [hstep, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    conv_rhs => rw [hlam_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
  -- Every nonzero `lam` has `hammingWeight (ψ lam) ≥ 2` (since `quadRank ≥ 4` and each `G_i` has `rank ≤ 2`)!
  have hψ_dist : ∀ lam : K →ₗ[ZMod 2] ZMod 2, lam ≠ 0 → 2 ≤ hammingWeight (ψ lam) := by
    intro lam hlam
    have h4 := hrk_ge_4 lam hlam
    rw [quadRank, hψ_rep lam] at h4
    have hle_wt : ∀ (S : Finset (Fin (n + 1))),
        altRank (∑ i ∈ S, (ψ lam i) • G i) ≤ 2 * (S.filter fun i => ψ lam i ≠ 0).card := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
          have : altRank (0 : ↥Ks →ₗ[ZMod 2] ↥Ks →ₗ[ZMod 2] ZMod 2) = 0 :=
            (altRank_eq_zero_iff _).mpr rfl
          simpa using this
      | @insert k s hk ihs =>
          rw [Finset.sum_insert hk, Finset.filter_insert]
          have hadd := altRank_add_le ((ψ lam k) • G k) (∑ i ∈ s, (ψ lam i) • G i)
          rcases z2_eq_zero_or_one (ψ lam k) with h0 | h1
          · simp only [h0, zero_smul, zero_add, ne_eq, not_true_eq_false, ↓reduceIte]
            exact ihs
          · have hne : ψ lam k ≠ 0 := by rw [h1]; decide
            split_ifs
            rw [Finset.card_insert_of_notMem (fun h => hk (Finset.mem_filter.mp h).1)]
            rw [h1, one_smul] at hadd ⊢
            have hk2 : altRank (G k) ≤ 2 := hgrk k
            omega
    have hle := hle_wt Finset.univ
    change altRank (∑ i : Fin (n + 1), (ψ lam i) • G i) ≤ 2 * hammingWeight (ψ lam) at hle
    omega
  -- Step 4: Apply `even_parity_code_basis` to get linearly independent `lam_1, ..., lam_n` with `ψ(lam_i) = e_0 + e_i`!
  rcases even_parity_code_basis (by rw [Subspace.dual_finrank_eq, hKdim]) ψ hψ_dist with
    ⟨lamB, hlamB_indep, hlamB_eq⟩
  -- Express every `λ ∈ K*` as `x ↦ τ (c * x)` using a fixed nonzero functional `τ := b.coord 0`:
  let τ : K →ₗ[ZMod 2] ZMod 2 := b.coord ⟨0, by omega⟩
  have hτ_ne : τ ≠ 0 := by
    intro h0
    have := LinearMap.congr_fun h0 (b ⟨0, by omega⟩)
    simp [τ, b.coord_apply, b.repr_self] at this
  let toDualLin : K →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun c =>
        { toFun := fun x => τ (c * x)
          map_add' := fun x y => by simp [mul_add]
          map_smul' := fun r x => by
            change τ (c * (r • x)) = r * τ (c * x)
            rw [mul_smul_comm, map_smul]; rfl }
      map_add' := fun c₁ c₂ => by
        ext x; change τ ((c₁ + c₂) * x) = τ (c₁ * x) + τ (c₂ * x)
        rw [add_mul, map_add]
      map_smul' := fun r c => by
        ext x; change τ ((r • c) * x) = r * τ (c * x)
        rw [smul_mul_assoc, map_smul]; rfl }
  let toDual : K ≃ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) :=
    LinearEquiv.ofBijective toDualLin
      (by
        have hinj : Function.Injective toDualLin := by
          intro c₁ c₂ h
          by_contra hne
          have hsub : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
          apply hτ_ne; ext z
          have h1 := LinearMap.congr_fun h ((c₁ - c₂)⁻¹ * z)
          change τ (c₁ * ((c₁ - c₂)⁻¹ * z)) = τ (c₂ * ((c₁ - c₂)⁻¹ * z)) at h1
          have h2 : τ ((c₁ - c₂) * ((c₁ - c₂)⁻¹ * z)) = 0 := by
            rw [sub_mul, map_sub, h1, sub_self]
          rwa [← mul_assoc, mul_inv_cancel₀ hsub, one_mul] at h2
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [Subspace.dual_finrank_eq])).mp hinj⟩)
  -- Define `W_K := { (q, p) ∈ K × K | ∀ (a, b) ∈ Ks, τ (p * a + q * b) = 0 }` (`dim W_K = n - 2`!):
  let W_K : Submodule (ZMod 2) (K × K) :=
    { carrier := { qp | ∀ ab ∈ Ks, τ (qp.2 * ab.1 + qp.1 * ab.2) = 0 }
      add_mem' := by
        rintro ⟨q₁, p₁⟩ ⟨q₂, p₂⟩ h1 h2 ⟨a, b⟩ hab
        have h1' := h1 (a, b) hab; have h2' := h2 (a, b) hab
        dsimp only at h1' h2' ⊢
        calc τ ((p₁ + p₂) * a + (q₁ + q₂) * b)
            = τ ((p₁ * a + q₁ * b) + (p₂ * a + q₂ * b)) := by ring_nf
          _ = τ (p₁ * a + q₁ * b) + τ (p₂ * a + q₂ * b) := map_add τ _ _
          _ = 0 := by rw [h1', h2', add_zero]
      zero_mem' := fun _ _ => by simp
      smul_mem' := by
        rintro r ⟨q, p⟩ h ⟨a, b⟩ hab
        have h' := h (a, b) hab; dsimp only at h' ⊢
        calc τ ((r • p) * a + (r • q) * b) = τ (r • (p * a + q * b)) := by
              rw [smul_add, smul_mul_assoc, smul_mul_assoc]
          _ = r • τ (p * a + q * b) := map_smul τ _ _
          _ = 0 := by rw [h', smul_zero] }
  have hWK_dim : Module.finrank (ZMod 2) W_K = n - 2 := by
    let Φ : (K × K) →ₗ[ZMod 2] (↥Ks →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun qp =>
          { toFun := fun ab => τ (qp.2 * ab.1.1 + qp.1 * ab.1.2)
            map_add' := fun x y => by
              change τ (qp.2 * (x.1.1 + y.1.1) + qp.1 * (x.1.2 + y.1.2)) =
                τ (qp.2 * x.1.1 + qp.1 * x.1.2) + τ (qp.2 * y.1.1 + qp.1 * y.1.2)
              rw [mul_add, mul_add, add_add_add_comm, map_add]
            map_smul' := fun r x => by
              change τ (qp.2 * (r • x.1.1) + qp.1 * (r • x.1.2)) = r * τ (qp.2 * x.1.1 + qp.1 * x.1.2)
              rw [mul_smul_comm, mul_smul_comm, ← smul_add, map_smul]; rfl }
        map_add' := fun x y => by
          ext ab
          change τ ((x.2 + y.2) * ab.1.1 + (x.1 + y.1) * ab.1.2) =
            τ (x.2 * ab.1.1 + x.1 * ab.1.2) + τ (y.2 * ab.1.1 + y.1 * ab.1.2)
          rw [add_mul, add_mul, add_add_add_comm, map_add]
        map_smul' := fun r x => by
          ext ab
          change τ ((r • x.2) * ab.1.1 + (r • x.1) * ab.1.2) = r * τ (x.2 * ab.1.1 + x.1 * ab.1.2)
          rw [smul_mul_assoc, smul_mul_assoc, ← smul_add, map_smul]; rfl }
    have hkerΦ : LinearMap.ker Φ = W_K := by
      ext qp; constructor
      · intro h ab hab; exact LinearMap.congr_fun h ⟨ab, hab⟩
      · intro h; ext ⟨ab, hab⟩; exact h ab hab
    have hΦsurj : Function.Surjective Φ := by
      intro φ
      rcases Submodule.exists_isCompl Ks with ⟨Cs, hCs⟩
      let φExt : (K × K) →ₗ[ZMod 2] ZMod 2 := φ.comp (Ks.projectionOnto Cs hCs)
      let φ1 : K →ₗ[ZMod 2] ZMod 2 := φExt.comp (LinearMap.inl (ZMod 2) K K)
      let φ2 : K →ₗ[ZMod 2] ZMod 2 := φExt.comp (LinearMap.inr (ZMod 2) K K)
      let p := toDual.symm φ1
      let q := toDual.symm φ2
      refine ⟨(q, p), ?_⟩
      ext ⟨⟨a, b⟩, hab⟩
      change τ (p * a + q * b) = φ ⟨(a, b), hab⟩
      rw [map_add]
      have hp : τ (p * a) = φ1 a := by
        change (toDual p) a = φ1 a
        exact LinearMap.congr_fun (toDual.apply_symm_apply φ1) a
      have hq : τ (q * b) = φ2 b := by
        change (toDual q) b = φ2 b
        exact LinearMap.congr_fun (toDual.apply_symm_apply φ2) b
      rw [hp, hq]
      change φExt (a, 0) + φExt (0, b) = φ ⟨(a, b), hab⟩
      rw [← map_add]
      have hsum : (a, (0 : K)) + ((0 : K), b) = (a, b) := by simp
      rw [hsum]
      change φ (Ks.projectionOnto Cs hCs (a, b)) = φ ⟨(a, b), hab⟩
      rw [Submodule.projectionOnto_apply_left hCs ⟨(a, b), hab⟩]
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.mpr hΦsurj, finrank_top, Subspace.dual_finrank_eq,
        hKsdim, hkerΦ, hE_dim] at hrn
    omega
  -- Key Kernel Inclusion Lemma: for any `c ≠ 0` and `i ≠ j` with `B_{toDual c}|_Ks = G i + G j`,
  -- EVERY `w ∈ W_K` satisfies `c⁻¹ • w ∈ Ks` AND `⟨c⁻¹ • w, _⟩ ∈ ker (G i) ⊓ ker (G j)`!
  -- Here `c • (q, p)` means `(c * q, c * p)` (`K`-scalar multiplication on `K × K`).
  have hker_incl : ∀ (c : K) (hc : c ≠ 0) (i j : Fin (n + 1)),
      polarForm (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad (toDual c))) = G i + G j →
      ∀ (w : K × K), w ∈ W_K →
        ∃ (hwK : (c⁻¹ * w.1, c⁻¹ * w.2) ∈ Ks),
          (⟨(c⁻¹ * w.1, c⁻¹ * w.2), hwK⟩ : ↥Ks) ∈ LinearMap.ker (G i) ∧
          (⟨(c⁻¹ * w.1, c⁻¹ * w.2), hwK⟩ : ↥Ks) ∈ LinearMap.ker (G j) ∧
          altRank (G i) = 2 ∧ altRank (G j) = 2 := by
    intro c hc i j hBij
    let Bc := polarForm (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad (toDual c)))
    have hlam_ne : toDual c ≠ 0 := fun h0 => hc (toDual.injective (by simpa using h0))
    have h4le : 4 ≤ altRank Bc := hrk_ge_4 (toDual c) hlam_ne
    have hle4 : altRank Bc ≤ 4 := by
      have hadd := altRank_add_le (G i) (G j)
      have hi2 : altRank (G i) ≤ 2 := hgrk i
      have hj2 : altRank (G j) ≤ 2 := hgrk j
      have hBcEq : Bc = G i + G j := hBij
      rw [← hBcEq] at hadd; omega
    have hr4 : altRank Bc = 4 := by omega
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker Bc) = n - 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Bc
      change altRank Bc + Module.finrank (ZMod 2) (LinearMap.ker Bc) = Module.finrank (ZMod 2) ↥Ks at hrn
      rw [hr4, hKsdim] at hrn; omega
    -- Show every `v ∈ ker Bc` lies in `c⁻¹ • W_K` (injective linear map `K × K → K × K`!), hence by dimension `c⁻¹ • W_K = (ker Bc).map Ks.subtype`!
    let mulInvC : (K × K) →ₗ[ZMod 2] (K × K) :=
      { toFun := fun w => (c⁻¹ * w.1, c⁻¹ * w.2)
        map_add' := fun x y => by apply Prod.ext <;> simp [mul_add]
        map_smul' := fun r x => by
          apply Prod.ext
          · change c⁻¹ * (r • x.1) = r • (c⁻¹ * x.1); rw [mul_smul_comm]
          · change c⁻¹ * (r • x.2) = r • (c⁻¹ * x.2); rw [mul_smul_comm] }
    let cWK : Submodule (ZMod 2) (K × K) := W_K.map mulInvC
    have hker_le_cWK : (LinearMap.ker Bc).map Ks.subtype ≤ cWK := by
      rintro _ ⟨⟨⟨a, b⟩, hab⟩, hker, rfl⟩
      refine ⟨(c * a, c * b), ?_, ?_⟩
      · intro ⟨x, y⟩ hxy
        have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hker) ⟨(x, y), hxy⟩
        simp only [LinearMap.zero_apply] at h0
        dsimp only [Bc] at h0
        change polarVal (pullAff 0 Ks.subtype (fieldMulQuad (toDual c))) ⟨(a, b), hab⟩ ⟨(x, y), hxy⟩ = 0 at h0
        rw [pullAff_polarVal 0 Ks.subtype (fieldMulQuad_isQuad (toDual c)) ⟨(a, b), hab⟩ ⟨(x, y), hxy⟩] at h0
        change polarVal (fieldMulQuad (toDual c)) (a, b) (x, y) = 0 at h0
        rw [fieldMulQuad_polarVal] at h0
        change τ (c * (a * y)) + τ (c * (x * b)) = 0 at h0
        rw [← map_add] at h0
        have hring : c * b * x + c * a * y = c * (a * y) + c * (x * b) := by ring
        change τ (c * b * x + c * a * y) = 0
        rw [hring]; exact h0
      · apply Prod.ext
        · change c⁻¹ * (c * a) = a; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        · change c⁻¹ * (c * b) = b; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    have hcWK_dim : Module.finrank (ZMod 2) cWK = n - 2 := by
      have hinj : Function.Injective mulInvC := by
        intro x y h
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        exact Prod.ext (mul_left_cancel₀ (inv_ne_zero hc) h1) (mul_left_cancel₀ (inv_ne_zero hc) h2)
      rw [finrank_map_eq_of_inj mulInvC hinj W_K, hWK_dim]
    have hmap_dim : Module.finrank (ZMod 2) ((LinearMap.ker Bc).map Ks.subtype) = n - 2 := by
      rw [finrank_map_eq_of_inj Ks.subtype Ks.injective_subtype, hker_dim]
    have hEq_sub : (LinearMap.ker Bc).map Ks.subtype = cWK :=
      Submodule.eq_of_le_of_finrank_le hker_le_cWK (by omega)
    have hKi := ker_le_ker_of_altRank_four_eq_add hBij hr4 (hgrk i) (hgrk j)
    have hKj := ker_le_ker_of_altRank_four_eq_add (hBij.trans (add_comm _ _)) hr4 (hgrk j) (hgrk i)
    intro w hwW
    have hmem : (c⁻¹ * w.1, c⁻¹ * w.2) ∈ (LinearMap.ker Bc).map Ks.subtype := by
      rw [hEq_sub]; exact ⟨w, hwW, rfl⟩
    rcases hmem with ⟨⟨z, hzK⟩, hzKer, hzEq⟩
    subst hzEq
    exact ⟨hzK, hKi.1 hzKer, hKj.1 hzKer, hKi.2, hKj.2⟩
  -- Extract basis `cs : Fin n → K` corresponding to `lamB`:
  let cs : Fin n → K := fun i => toDual.symm (lamB i)
  have hcs_indep : LinearIndependent (ZMod 2) cs := hlamB_indep.map' toDual.symm.toLinearMap toDual.symm.ker
  have hcs_ne : ∀ i : Fin n, cs i ≠ 0 := fun i => hcs_indep.ne_zero i
  have hcs_add_ne : ∀ i j : Fin n, i ≠ j → cs i + cs j ≠ 0 := by
    intro i j hij h0
    have heq : cs i = cs j := by
      calc cs i = cs i + (cs j + cs j) := by rw [mod_z2_add_self, add_zero]
        _ = (cs i + cs j) + cs j := by rw [add_assoc]
        _ = cs j := by rw [h0, zero_add]
    exact hij (hcs_indep.injective heq)
  -- Express `B_{toDual (cs i)}|_Ks = G 0 + G i.succ` and `B_{toDual (cs i + cs j)}|_Ks = G i.succ + G j.succ`:
  let eBasis : Fin (n + 1) → (Fin (n + 1) → ZMod 2) := fun idx => Pi.single idx (1 : ZMod 2)
  have hB_single : ∀ i : Fin n,
      polarForm (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad (toDual (cs i)))) =
        G 0 + G i.succ := by
    intro i
    have h1 : toDual (cs i) = lamB i := toDual.apply_symm_apply (lamB i)
    rw [h1, hψ_rep (lamB i), hlamB_eq i]
    have hsum : ∑ k : Fin (n + 1), ((eBasis 0 + eBasis i.succ) k) • G k = G 0 + G i.succ := by
      have hsplit : ∀ k : Fin (n + 1),
          ((eBasis 0 + eBasis i.succ) k) • G k = (eBasis 0 k) • G k + (eBasis i.succ k) • G k :=
        fun k => by simp [add_smul]
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single 0]
        · simp [eBasis]
        · intro k _ hk; simp [eBasis, Pi.single_eq_of_ne hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single i.succ]
        · simp [eBasis]
        · intro k _ hk; simp [eBasis, Pi.single_eq_of_ne hk]
        · intro h; exact absurd (Finset.mem_univ _) h
    exact hsum
  have hB_pair : ∀ i j : Fin n, i ≠ j →
      polarForm (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad (toDual (cs i + cs j)))) =
        G i.succ + G j.succ := by
    intro i j hij
    have h1 : toDual (cs i + cs j) = lamB i + lamB j := by
      rw [map_add, toDual.apply_symm_apply, toDual.apply_symm_apply]
    rw [h1, hψ_rep (lamB i + lamB j), map_add, hlamB_eq i, hlamB_eq j]
    have hvec : (eBasis 0 + eBasis i.succ) + (eBasis 0 + eBasis j.succ) =
        eBasis i.succ + eBasis j.succ := by
      ext k; simp only [Pi.add_apply]; ring_nf; simp [z2_two_eq_zero]
    change ∑ k : Fin (n + 1), (((eBasis 0 + eBasis i.succ) + (eBasis 0 + eBasis j.succ)) k) • G k = _
    rw [hvec]
    have hsplit : ∀ k : Fin (n + 1),
        ((eBasis i.succ + eBasis j.succ) k) • G k = (eBasis i.succ k) • G k + (eBasis j.succ k) • G k :=
      fun k => by simp [add_smul]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i.succ]
      · simp [eBasis]
      · intro k _ hk; simp [eBasis, Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single j.succ]
      · simp [eBasis]
      · intro k _ hk; simp [eBasis, Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ _) h
  -- Now split into Case A (`W_K` lies inside a 1D `K`-line `K · w₀`) vs Case B (two `K`-independent vectors `w₁, w₂ ∈ W_K`)!
  have hWK_ne : W_K ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hWK_dim; omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hWK_ne with ⟨w₀, hw₀W, hw₀ne⟩
  let line0Map : K →ₗ[ZMod 2] (K × K) :=
    { toFun := fun u : K => (u * w₀.1, u * w₀.2)
      map_add' := fun x y => by apply Prod.ext <;> simp [add_mul]
      map_smul' := fun r x => by
        apply Prod.ext
        · change (r • x) * w₀.1 = r • (x * w₀.1); rw [smul_mul_assoc]
        · change (r • x) * w₀.2 = r • (x * w₀.2); rw [smul_mul_assoc] }
  let line0 : Submodule (ZMod 2) (K × K) := LinearMap.range line0Map
  have hline0_inj : Function.Injective (fun u : K => (u * w₀.1, u * w₀.2)) := by
    intro u₁ u₂ h
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    by_cases hfst : w₀.1 ≠ 0
    · exact mul_right_cancel₀ hfst h1
    · push Not at hfst
      have hsnd : w₀.2 ≠ 0 := fun h0 => hw₀ne (Prod.ext hfst h0)
      exact mul_right_cancel₀ hsnd h2
  have hline0_dim : Module.finrank (ZMod 2) line0 = n := by
    rw [LinearMap.finrank_range_of_inj hline0_inj, hKdim]
  by_cases hCaseA : W_K ≤ line0
  · -- CASE A: `W_K ≤ K · w₀`!
    -- Extract the `(n - 2)`-dimensional subspace `A ≤ K` with `W_K = A · w₀`:
    let A : Submodule (ZMod 2) K :=
      { carrier := { a : K | (a * w₀.1, a * w₀.2) ∈ W_K }
        add_mem' := fun {a₁ a₂} h1 h2 => by
          have hEq : ((a₁ + a₂) * w₀.1, (a₁ + a₂) * w₀.2) = (a₁ * w₀.1, a₁ * w₀.2) + (a₂ * w₀.1, a₂ * w₀.2) :=
            Prod.ext (add_mul a₁ a₂ w₀.1) (add_mul a₁ a₂ w₀.2)
          change ((a₁ + a₂) * w₀.1, (a₁ + a₂) * w₀.2) ∈ W_K
          rw [hEq]; exact W_K.add_mem h1 h2
        zero_mem' := by
          change ((0 : K) * w₀.1, (0 : K) * w₀.2) ∈ W_K
          rw [zero_mul, zero_mul]; exact W_K.zero_mem
        smul_mem' := fun r {a} ha => by
          have hEq : ((r • a) * w₀.1, (r • a) * w₀.2) = r • (a * w₀.1, a * w₀.2) :=
            Prod.ext (smul_mul_assoc r a w₀.1) (smul_mul_assoc r a w₀.2)
          change ((r • a) * w₀.1, (r • a) * w₀.2) ∈ W_K
          rw [hEq]; exact W_K.smul_mem r ha }
    have hAdim : Module.finrank (ZMod 2) A = n - 2 := by
      let fA : ↥A →ₗ[ZMod 2] ↥W_K :=
        { toFun := fun a => ⟨(a.1 * w₀.1, a.1 * w₀.2), a.2⟩
          map_add' := fun x y => by apply Subtype.ext; apply Prod.ext <;> simp [add_mul]
          map_smul' := fun r x => by
            apply Subtype.ext; apply Prod.ext
            · change (r • x.1) * w₀.1 = r • (x.1 * w₀.1); rw [smul_mul_assoc]
            · change (r • x.1) * w₀.2 = r • (x.1 * w₀.2); rw [smul_mul_assoc] }
      have hfA_bij : Function.Bijective fA := by
        refine ⟨fun x y h => Subtype.ext (hline0_inj (congrArg Subtype.val h)), ?_⟩
        rintro ⟨w, hwW⟩
        rcases hCaseA hwW with ⟨a, rfl⟩
        exact ⟨⟨a, hwW⟩, rfl⟩
      rw [(LinearEquiv.ofBijective fA hfA_bij).finrank_eq, hWK_dim]
    -- Helper: if `line0 ≤ (ker (G a)).map Ks.subtype` AND `line0 ≤ (ker (G b)).map Ks.subtype` for `a ≠ b`
    -- with `altRank (G a) = 2`, `altRank (G b) = 2`, and `B = G a + G b` has rank 4, CONTRADICTION!
    have hcontra_pair : ∀ (a b_idx : Fin (n + 1)), a ≠ b_idx →
        line0 ≤ (LinearMap.ker (G a)).map Ks.subtype →
        line0 ≤ (LinearMap.ker (G b_idx)).map Ks.subtype →
        altRank (G a) = 2 → altRank (G b_idx) = 2 →
        (∃ c : K, c ≠ 0 ∧ polarForm (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad (toDual c))) = G a + G b_idx) →
        False := by
      intro a b_idx _ hLa hLb hra hrb ⟨c, hc, hBab⟩
      let U : Submodule (ZMod 2) ↥Ks := line0.comap Ks.subtype
      have hline_le_Ks : line0 ≤ Ks := le_trans hLa (by rintro _ ⟨z, _, rfl⟩; exact z.2)
      have hUmap : U.map Ks.subtype = line0 := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hline_le_Ks]
      have hUdim : Module.finrank (ZMod 2) U = n := by
        have h1 := finrank_map_eq_of_inj Ks.subtype Ks.injective_subtype U
        rw [hUmap, hline0_dim] at h1; exact h1.symm
      have hUka : U ≤ LinearMap.ker (G a) := by
        intro z hz
        rcases hLa hz with ⟨z', hz'ker, hz'eq⟩
        have : z = z' := Subtype.ext hz'eq.symm
        rwa [this]
      have hUkb : U ≤ LinearMap.ker (G b_idx) := by
        intro z hz
        rcases hLb hz with ⟨z', hz'ker, hz'eq⟩
        have : z = z' := Subtype.ext hz'eq.symm
        rwa [this]
      have hGa_ne : G a ≠ 0 := fun h0 => by
        have := (altRank_eq_zero_iff (G a)).mpr h0; omega
      have hGb_ne : G b_idx ≠ 0 := fun h0 => by
        have := (altRank_eq_zero_iff (G b_idx)).mpr h0; omega
      have hEqG : G a = G b_idx :=
        alt_eq_of_codim_two_le_ker (by omega)
          (fun x => polarVal_self _ x) (fun x => polarVal_self _ x)
          (fun x y => polarVal_symm _ x y) (fun x y => polarVal_symm _ x y)
          hUka hUkb hGa_ne hGb_ne
      have hsum0 : G a + G b_idx = 0 := by rw [hEqG]; exact mod_z2_add_self (G b_idx)
      rw [hsum0] at hBab
      have hrk0 : quadRank (pullAff_isQuad 0 Ks.subtype (fieldMulQuad_isQuad (toDual c))) = 0 :=
        (altRank_eq_zero_iff _).mpr hBab
      have h4 := hrk_ge_4 (toDual c) (fun h0 => hc (toDual.injective (by simpa using h0)))
      omega
    -- Now split Case A into `n ≥ 4` (3-line Non-Degeneracy!) vs `n = 3` (Frobenius Distinctness of `P0..P3`!):
    by_cases hn4 : 4 ≤ n
    · -- `n ≥ 4`: both `U_0 = span {cs_i⁻¹}` and `U_1 = span {cs_0⁻¹, (cs_0 + cs_j)⁻¹}` have `≥ 4 > 3 = 2^2 - 1`
      -- distinct nonzero elements, hence `dim U_0 ≥ 3` and `dim U_1 ≥ 3`, so `dim U + dim A ≥ n + 1 > n`!
      let U0 : Submodule (ZMod 2) K := Submodule.span (ZMod 2) (Set.range fun i : Fin n => (cs i)⁻¹)
      have hU0_dim : 3 ≤ Module.finrank (ZMod 2) U0 := by
        by_contra hlt3; push Not at hlt3
        have hcardU : Fintype.card ↥U0 ≤ 4 := by
          have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥U0)
          rw [ZMod.card 2] at hc; rw [hc]
          have : 2 ^ Module.finrank (ZMod 2) U0 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        -- `Fin n` embeds into `U0 \ {0}`, giving `n + 1 ≤ card U0 ≤ 4`, contradicting `4 ≤ n`!
        let f : Option (Fin n) → ↥U0
          | none => 0
          | some i => ⟨(cs i)⁻¹, Submodule.subset_span ⟨i, rfl⟩⟩
        have hf_inj : Function.Injective f := by
          intro x y hxy
          cases x <;> cases y
          · rfl
          · exfalso; rename_i j
            exact inv_ne_zero (hcs_ne j) (congrArg Subtype.val hxy).symm
          · exfalso; rename_i i
            exact inv_ne_zero (hcs_ne i) (congrArg Subtype.val hxy)
          · rename_i i j
            have hinv : (cs i)⁻¹ = (cs j)⁻¹ := congrArg Subtype.val hxy
            exact congrArg some (hcs_indep.injective (inv_injective hinv))
        have hcard_le := Fintype.card_le_of_injective f hf_inj
        simp only [Fintype.card_option, Fintype.card_fin] at hcard_le
        omega
      let idx0 : Fin n := ⟨0, by omega⟩
      let S1 : Fin n → K := fun j => if j = idx0 then (cs idx0)⁻¹ else (cs idx0 + cs j)⁻¹
      let U1 : Submodule (ZMod 2) K := Submodule.span (ZMod 2) (Set.range S1)
      have hS1_ne : ∀ j : Fin n, S1 j ≠ 0 := fun j => by
        dsimp only [S1]; split_ifs with h
        · exact inv_ne_zero (hcs_ne idx0)
        · exact inv_ne_zero (hcs_add_ne idx0 j (Ne.symm h))
      have hS1_inj : Function.Injective S1 := by
        intro j₁ j₂ h
        dsimp only [S1] at h
        split_ifs at h with h1 h2
        · exact h1.trans h2.symm
        · exfalso
          have heq : cs idx0 = cs idx0 + cs j₂ := inv_injective h
          have : cs j₂ = 0 := by
            have := congrArg (fun z => cs idx0 + z) heq
            simpa [← add_assoc, mod_z2_add_self] using this.symm
          exact hcs_ne j₂ this
        · exfalso
          have heq : cs idx0 + cs j₁ = cs idx0 := inv_injective h
          have : cs j₁ = 0 := by
            have := congrArg (fun z => cs idx0 + z) heq
            simpa [← add_assoc, mod_z2_add_self] using this
          exact hcs_ne j₁ this
        · have heq : cs idx0 + cs j₁ = cs idx0 + cs j₂ := inv_injective h
          have h2 : cs j₁ = cs j₂ := by
            have := congrArg (fun z => cs idx0 + z) heq
            simpa [← add_assoc, mod_z2_add_self] using this
          exact hcs_indep.injective h2
      have hU1_dim : 3 ≤ Module.finrank (ZMod 2) U1 := by
        by_contra hlt3; push Not at hlt3
        have hcardU : Fintype.card ↥U1 ≤ 4 := by
          have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥U1)
          rw [ZMod.card 2] at hc; rw [hc]
          have : 2 ^ Module.finrank (ZMod 2) U1 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        let f : Option (Fin n) → ↥U1
          | none => 0
          | some j => ⟨S1 j, Submodule.subset_span ⟨j, rfl⟩⟩
        have hf_inj : Function.Injective f := by
          intro x y hxy
          cases x <;> cases y
          · rfl
          · exfalso; rename_i j; exact hS1_ne j (congrArg Subtype.val hxy).symm
          · exfalso; rename_i i; exact hS1_ne i (congrArg Subtype.val hxy)
          · rename_i i j; exact congrArg some (hS1_inj (congrArg Subtype.val hxy))
        have hcard_le := Fintype.card_le_of_injective f hf_inj
        simp only [Fintype.card_option, Fintype.card_fin] at hcard_le
        omega
      -- Show `line0 ≤ (ker (G 0)).map Ks.subtype` and `line0 ≤ (ker (G idx0.succ)).map Ks.subtype`!
      have hL0 : line0 ≤ (LinearMap.ker (G 0)).map Ks.subtype := by
        have htop := field_subspace_mul_eq_top_of_finrank_gt hKdim U0 A (by omega)
        rintro _ ⟨z, rfl⟩
        have hz : z ∈ Submodule.span (ZMod 2) { x : K | ∃ u ∈ U0, ∃ a ∈ A, x = u * a } := by
          rw [htop]; exact Submodule.mem_top
        have hsub : ∀ x ∈ Submodule.span (ZMod 2) { x : K | ∃ u ∈ U0, ∃ a ∈ A, x = u * a },
            (x * w₀.1, x * w₀.2) ∈ (LinearMap.ker (G 0)).map Ks.subtype := by
          intro x hx
          induction hx using Submodule.span_induction with
          | mem x hx =>
              rcases hx with ⟨u, hu, a, ha, rfl⟩
              have hu_ind : ∀ u' ∈ U0, ((u' * a) * w₀.1, (u' * a) * w₀.2) ∈ (LinearMap.ker (G 0)).map Ks.subtype := by
                intro u' hu'
                induction hu' using Submodule.span_induction with
                | mem u' hu' =>
                    rcases hu' with ⟨i, rfl⟩
                    rcases hker_incl (cs i) (hcs_ne i) 0 i.succ (hB_single i) (a * w₀.1, a * w₀.2) ha with
                      ⟨hwK, hker0, _, _, _⟩
                    refine ⟨⟨((cs i)⁻¹ * (a * w₀.1), (cs i)⁻¹ * (a * w₀.2)), hwK⟩, hker0, ?_⟩
                    apply Prod.ext <;> simp [mul_assoc]
                | zero =>
                    have hEq : ((0 : K) * a * w₀.1, (0 : K) * a * w₀.2) = (0 : K × K) := by
                      apply Prod.ext <;> simp
                    rw [hEq]; exact Submodule.zero_mem _
                | add u₁ u₂ _ _ ih1 ih2 =>
                    have hEq : (((u₁ + u₂) * a) * w₀.1, ((u₁ + u₂) * a) * w₀.2) =
                        ((u₁ * a) * w₀.1, (u₁ * a) * w₀.2) + ((u₂ * a) * w₀.1, (u₂ * a) * w₀.2) := by
                      apply Prod.ext <;> simp [add_mul]
                    rw [hEq]; exact Submodule.add_mem _ ih1 ih2
                | smul r u₁ _ ih1 =>
                    have hEq : (((r • u₁) * a) * w₀.1, ((r • u₁) * a) * w₀.2) =
                        r • ((u₁ * a) * w₀.1, (u₁ * a) * w₀.2) := by
                      apply Prod.ext
                      · change ((r • u₁) * a) * w₀.1 = r • ((u₁ * a) * w₀.1); rw [smul_mul_assoc, smul_mul_assoc]
                      · change ((r • u₁) * a) * w₀.2 = r • ((u₁ * a) * w₀.2); rw [smul_mul_assoc, smul_mul_assoc]
                    rw [hEq]; exact Submodule.smul_mem _ r ih1
              exact hu_ind u hu
          | zero =>
              have hEq : ((0 : K) * w₀.1, (0 : K) * w₀.2) = (0 : K × K) := by apply Prod.ext <;> simp
              rw [hEq]; exact Submodule.zero_mem _
          | add x₁ x₂ _ _ ih1 ih2 =>
              have hEq : ((x₁ + x₂) * w₀.1, (x₁ + x₂) * w₀.2) = (x₁ * w₀.1, x₁ * w₀.2) + (x₂ * w₀.1, x₂ * w₀.2) := by
                apply Prod.ext <;> simp [add_mul]
              rw [hEq]; exact Submodule.add_mem _ ih1 ih2
          | smul r x₁ _ ih1 =>
              have hEq : ((r • x₁) * w₀.1, (r • x₁) * w₀.2) = r • (x₁ * w₀.1, x₁ * w₀.2) := by
                apply Prod.ext
                · change (r • x₁) * w₀.1 = r • (x₁ * w₀.1); rw [smul_mul_assoc]
                · change (r • x₁) * w₀.2 = r • (x₁ * w₀.2); rw [smul_mul_assoc]
              rw [hEq]; exact Submodule.smul_mem _ r ih1
        exact hsub z hz
      have hL1 : line0 ≤ (LinearMap.ker (G idx0.succ)).map Ks.subtype := by
        have htop := field_subspace_mul_eq_top_of_finrank_gt hKdim U1 A (by omega)
        rintro _ ⟨z, rfl⟩
        have hz : z ∈ Submodule.span (ZMod 2) { x : K | ∃ u ∈ U1, ∃ a ∈ A, x = u * a } := by
          rw [htop]; exact Submodule.mem_top
        have hsub : ∀ x ∈ Submodule.span (ZMod 2) { x : K | ∃ u ∈ U1, ∃ a ∈ A, x = u * a },
            (x * w₀.1, x * w₀.2) ∈ (LinearMap.ker (G idx0.succ)).map Ks.subtype := by
          intro x hx
          induction hx using Submodule.span_induction with
          | mem x hx =>
              rcases hx with ⟨u, hu, a, ha, rfl⟩
              have hu_ind : ∀ u' ∈ U1, ((u' * a) * w₀.1, (u' * a) * w₀.2) ∈
                  (LinearMap.ker (G idx0.succ)).map Ks.subtype := by
                intro u' hu'
                induction hu' using Submodule.span_induction with
                | mem u' hu' =>
                    rcases hu' with ⟨j, rfl⟩
                    dsimp only [S1]
                    by_cases hj : j = idx0
                    · simp only [hj, ↓reduceIte]
                      rcases hker_incl (cs idx0) (hcs_ne idx0) 0 idx0.succ (hB_single idx0) (a * w₀.1, a * w₀.2) ha with
                        ⟨hwK, _, hker1, _, _⟩
                      refine ⟨⟨((cs idx0)⁻¹ * (a * w₀.1), (cs idx0)⁻¹ * (a * w₀.2)), hwK⟩, hker1, ?_⟩
                      apply Prod.ext <;> simp [mul_assoc]
                    · simp only [hj, ↓reduceIte]
                      rcases hker_incl (cs idx0 + cs j) (hcs_add_ne idx0 j (Ne.symm hj))
                          idx0.succ j.succ (hB_pair idx0 j (Ne.symm hj)) (a * w₀.1, a * w₀.2) ha with
                        ⟨hwK, hker1, _, _, _⟩
                      refine ⟨⟨((cs idx0 + cs j)⁻¹ * (a * w₀.1), (cs idx0 + cs j)⁻¹ * (a * w₀.2)), hwK⟩, hker1, ?_⟩
                      apply Prod.ext <;> simp [mul_assoc]
                | zero =>
                    have hEq : ((0 : K) * a * w₀.1, (0 : K) * a * w₀.2) = (0 : K × K) := by
                      apply Prod.ext <;> simp
                    rw [hEq]; exact Submodule.zero_mem _
                | add u₁ u₂ _ _ ih1 ih2 =>
                    have hEq : (((u₁ + u₂) * a) * w₀.1, ((u₁ + u₂) * a) * w₀.2) =
                        ((u₁ * a) * w₀.1, (u₁ * a) * w₀.2) + ((u₂ * a) * w₀.1, (u₂ * a) * w₀.2) := by
                      apply Prod.ext <;> simp [add_mul]
                    rw [hEq]; exact Submodule.add_mem _ ih1 ih2
                | smul r u₁ _ ih1 =>
                    have hEq : (((r • u₁) * a) * w₀.1, ((r • u₁) * a) * w₀.2) =
                        r • ((u₁ * a) * w₀.1, (u₁ * a) * w₀.2) := by
                      apply Prod.ext
                      · change ((r • u₁) * a) * w₀.1 = r • ((u₁ * a) * w₀.1); rw [smul_mul_assoc, smul_mul_assoc]
                      · change ((r • u₁) * a) * w₀.2 = r • ((u₁ * a) * w₀.2); rw [smul_mul_assoc, smul_mul_assoc]
                    rw [hEq]; exact Submodule.smul_mem _ r ih1
              exact hu_ind u hu
          | zero =>
              have hEq : ((0 : K) * w₀.1, (0 : K) * w₀.2) = (0 : K × K) := by apply Prod.ext <;> simp
              rw [hEq]; exact Submodule.zero_mem _
          | add x₁ x₂ _ _ ih1 ih2 =>
              have hEq : ((x₁ + x₂) * w₀.1, (x₁ + x₂) * w₀.2) = (x₁ * w₀.1, x₁ * w₀.2) + (x₂ * w₀.1, x₂ * w₀.2) := by
                apply Prod.ext <;> simp [add_mul]
              rw [hEq]; exact Submodule.add_mem _ ih1 ih2
          | smul r x₁ _ ih1 =>
              have hEq : ((r • x₁) * w₀.1, (r • x₁) * w₀.2) = r • (x₁ * w₀.1, x₁ * w₀.2) := by
                apply Prod.ext
                · change (r • x₁) * w₀.1 = r • (x₁ * w₀.1); rw [smul_mul_assoc]
                · change (r • x₁) * w₀.2 = r • (x₁ * w₀.2); rw [smul_mul_assoc]
              rw [hEq]; exact Submodule.smul_mem _ r ih1
        exact hsub z hz
      rcases hker_incl (cs idx0) (hcs_ne idx0) 0 idx0.succ (hB_single idx0) w₀ hw₀W with
        ⟨_, _, _, hr0, hr1⟩
      exact hcontra_pair 0 idx0.succ (Fin.succ_ne_zero idx0).symm hL0 hL1 hr0 hr1
        ⟨cs idx0, hcs_ne idx0, hB_single idx0⟩
    · -- `n = 3`: Frobenius Distinctness of `P₀, P₁, P₂, P₃`!
      have hn3_eq : n = 3 := by omega
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      let i2 : Fin n := ⟨2, by omega⟩
      have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      have hi02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
      have hi12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
      let c1 := cs i0; let c2 := cs i1; let c3 := cs i2
      have hchar2 : ∀ x : K, x + x = 0 := fun x => mod_z2_add_self x
      -- Helper: if 3 distinct nonzero elements `x, y, z ∈ K` satisfy `x*y + x*z + y*z ≠ 0`,
      -- then `span {x⁻¹, y⁻¹, z⁻¹} = ⊤` (since `dim K = 3` and `{x⁻¹, y⁻¹, z⁻¹}` is linearly independent)!
      have hspan3 : ∀ x y z : K, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y ≠ z →
          x * y + x * z + y * z ≠ 0 →
          Submodule.span (ZMod 2) ({x⁻¹, y⁻¹, z⁻¹} : Set K) = ⊤ := by
        intro x y z hx hy hz hxy hxz hyz hPne
        apply Submodule.eq_top_of_finrank_eq
        let v : Fin 3 → K := ![x⁻¹, y⁻¹, z⁻¹]
        have hv_indep : LinearIndependent (ZMod 2) v := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          rw [Fin.sum_univ_three] at hg
          change g 0 • x⁻¹ + g 1 • y⁻¹ + g 2 • z⁻¹ = 0 at hg
          rcases z2_eq_zero_or_one (g 0) with h0 | h0 <;>
          rcases z2_eq_zero_or_one (g 1) with h1 | h1 <;>
          rcases z2_eq_zero_or_one (g 2) with h2 | h2
          · intro j; fin_cases j <;> assumption
          · simp [h0, h1, h2] at hg; exact absurd hg hz
          · simp [h0, h1, h2] at hg; exact absurd hg hy
          · simp [h0, h1, h2] at hg
            have heq : y⁻¹ = z⁻¹ := by
              calc y⁻¹ = y⁻¹ + (z⁻¹ + z⁻¹) := by rw [hchar2, add_zero]
                _ = (y⁻¹ + z⁻¹) + z⁻¹ := by rw [add_assoc]
                _ = z⁻¹ := by rw [hg, zero_add]
            exact absurd (inv_injective heq) hyz
          · simp [h0, h1, h2] at hg; exact absurd hg hx
          · simp [h0, h1, h2] at hg
            have heq : x⁻¹ = z⁻¹ := by
              calc x⁻¹ = x⁻¹ + (z⁻¹ + z⁻¹) := by rw [hchar2, add_zero]
                _ = (x⁻¹ + z⁻¹) + z⁻¹ := by rw [add_assoc]
                _ = z⁻¹ := by rw [hg, zero_add]
            exact absurd (inv_injective heq) hxz
          · simp [h0, h1, h2] at hg
            have heq : x⁻¹ = y⁻¹ := by
              calc x⁻¹ = x⁻¹ + (y⁻¹ + y⁻¹) := by rw [hchar2, add_zero]
                _ = (x⁻¹ + y⁻¹) + y⁻¹ := by rw [add_assoc]
                _ = y⁻¹ := by rw [hg, zero_add]
            exact absurd (inv_injective heq) hxy
          · simp [h0, h1, h2] at hg
            exfalso; apply hPne
            have hmul : (x * y * z) * (x⁻¹ + y⁻¹ + z⁻¹) = 0 := by rw [hg, mul_zero]
            have hexp : (x * y * z) * (x⁻¹ + y⁻¹ + z⁻¹) = x * y + x * z + y * z := by
              have h1' : (x * y * z) * x⁻¹ = y * z := by
                calc (x * y * z) * x⁻¹ = (x * x⁻¹) * (y * z) := by ring
                  _ = y * z := by rw [mul_inv_cancel₀ hx, one_mul]
              have h2' : (x * y * z) * y⁻¹ = x * z := by
                calc (x * y * z) * y⁻¹ = (y * y⁻¹) * (x * z) := by ring
                  _ = x * z := by rw [mul_inv_cancel₀ hy, one_mul]
              have h3' : (x * y * z) * z⁻¹ = x * y := by
                calc (x * y * z) * z⁻¹ = (z * z⁻¹) * (x * y) := by ring
                  _ = x * y := by rw [mul_inv_cancel₀ hz, one_mul]
              rw [mul_add, mul_add, h1', h2', h3']; ring
            rwa [hexp] at hmul
        have hrange : Set.range v = ({x⁻¹, y⁻¹, z⁻¹} : Set K) := by
          ext u; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, v]
          constructor
          · rintro ⟨j, rfl⟩; fin_cases j <;> simp
          · rintro (rfl | rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
        rw [← hrange, finrank_span_eq_card hv_indep, Fintype.card_fin, hKdim, hn3_eq]
      -- Helper: if `x⁻¹, y⁻¹, z⁻¹` all map `w₀` into `(ker (G gIdx)).map Ks.subtype` and span `K`, then `line0 ≤ (ker (G gIdx)).map Ks.subtype`!
      have hline_of_triple : ∀ (gIdx : Fin (n + 1)) (x y z : K),
          Submodule.span (ZMod 2) ({x⁻¹, y⁻¹, z⁻¹} : Set K) = ⊤ →
          (x⁻¹ * w₀.1, x⁻¹ * w₀.2) ∈ (LinearMap.ker (G gIdx)).map Ks.subtype →
          (y⁻¹ * w₀.1, y⁻¹ * w₀.2) ∈ (LinearMap.ker (G gIdx)).map Ks.subtype →
          (z⁻¹ * w₀.1, z⁻¹ * w₀.2) ∈ (LinearMap.ker (G gIdx)).map Ks.subtype →
          line0 ≤ (LinearMap.ker (G gIdx)).map Ks.subtype := by
        intro gIdx x y z htop hx hy hz
        rintro _ ⟨u, rfl⟩
        have hu : u ∈ Submodule.span (ZMod 2) ({x⁻¹, y⁻¹, z⁻¹} : Set K) := by rw [htop]; exact Submodule.mem_top
        induction hu using Submodule.span_induction with
        | mem u hu =>
            rcases hu with rfl | rfl | rfl
            · exact hx
            · exact hy
            · exact hz
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add u₁ u₂ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
        | smul r u₁ _ ih1 => rw [map_smul]; exact Submodule.smul_mem _ r ih1
      -- Define the pairwise-distinct values `P₀, P₁, P₂` (`P_1 = P_0 + c1*(c1+c2+c3)`, `P_2 = P_0 + c2*(c1+c2+c3)`!):
      let P0 := c1 * c2 + c1 * c3 + c2 * c3
      let P1 := c1 * (c1 + c2) + c1 * (c1 + c3) + (c1 + c2) * (c1 + c3)
      let P2 := c2 * (c1 + c2) + c2 * (c2 + c3) + (c1 + c2) * (c2 + c3)
      have hS_ne : c1 + c2 + c3 ≠ 0 := by
        intro h0
        have hsum : ∑ j : Fin n, (1 : ZMod 2) • cs j = 0 := by
          have hfin : (Finset.univ : Finset (Fin n)) = {i0, i1, i2} := by
            ext j
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            have hj := j.isLt
            have hcases : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by omega
            rcases hcases with h | h | h
            · left; exact Fin.ext h
            · right; left; exact Fin.ext h
            · right; right; exact Fin.ext h
          rw [hfin, Finset.sum_insert (by simp [hi01, hi02]), Finset.sum_insert (by simp [hi12]),
              Finset.sum_singleton, one_smul, one_smul, one_smul, ← add_assoc]
          exact h0
        have h10 := Fintype.linearIndependent_iff.mp hcs_indep (fun _ => 1) hsum i0
        exact absurd h10 (by decide)
      have hP1 : P1 = P0 + c1 * (c1 + c2 + c3) := by
        dsimp only [P1, P0]
        calc c1 * (c1 + c2) + c1 * (c1 + c3) + (c1 + c2) * (c1 + c3)
            = (c1 * c2 + c1 * c3 + c2 * c3 + c1 * (c1 + c2 + c3)) + (c1 ^ 2 + c1 ^ 2) := by ring
          _ = c1 * c2 + c1 * c3 + c2 * c3 + c1 * (c1 + c2 + c3) := by rw [hchar2, add_zero]
      have hP2 : P2 = P0 + c2 * (c1 + c2 + c3) := by
        dsimp only [P2, P0]
        calc c2 * (c1 + c2) + c2 * (c2 + c3) + (c1 + c2) * (c2 + c3)
            = (c1 * c2 + c1 * c3 + c2 * c3 + c2 * (c1 + c2 + c3)) + (c2 ^ 2 + c2 ^ 2) := by ring
          _ = c1 * c2 + c1 * c3 + c2 * c3 + c2 * (c1 + c2 + c3) := by rw [hchar2, add_zero]
      -- Pairwise distinctness of `P0, P1, P2`: at most ONE can be `0`, so AT LEAST TWO are nonzero!
      have hP01 : P0 ≠ P1 := by
        intro h; rw [hP1] at h
        have hmul0 : c1 * (c1 + c2 + c3) = 0 := by
          have := congrArg (fun z => P0 + z) h
          simpa [← add_assoc, hchar2] using this.symm
        exact mul_ne_zero (hcs_ne i0) hS_ne hmul0
      have hP02 : P0 ≠ P2 := by
        intro h; rw [hP2] at h
        have hmul0 : c2 * (c1 + c2 + c3) = 0 := by
          have := congrArg (fun z => P0 + z) h
          simpa [← add_assoc, hchar2] using this.symm
        exact mul_ne_zero (hcs_ne i1) hS_ne hmul0
      have hP12 : P1 ≠ P2 := by
        intro h; rw [hP1, hP2] at h
        have hmul0 : (c1 + c2) * (c1 + c2 + c3) = 0 := by
          have h1 : c1 * (c1 + c2 + c3) = c2 * (c1 + c2 + c3) := by
            have := congrArg (fun z => P0 + z) h
            simpa [← add_assoc, hchar2] using this
          rw [add_mul, h1, hchar2]
        exact mul_ne_zero (hcs_add_ne i0 i1 hi01) hS_ne hmul0
      -- Helper kernel memberships for `0, i0.succ, i1.succ`:
      rcases hker_incl c1 (hcs_ne i0) 0 i0.succ (hB_single i0) w₀ hw₀W with ⟨hk1, h0_1, h1_1, hr0, hr1⟩
      rcases hker_incl c2 (hcs_ne i1) 0 i1.succ (hB_single i1) w₀ hw₀W with ⟨hk2, h0_2, h2_2, _, hr2⟩
      rcases hker_incl c3 (hcs_ne i2) 0 i2.succ (hB_single i2) w₀ hw₀W with ⟨hk3, h0_3, _, _, _⟩
      rcases hker_incl (c1 + c2) (hcs_add_ne i0 i1 hi01) i0.succ i1.succ (hB_pair i0 i1 hi01) w₀ hw₀W with ⟨hk12, h1_12, h2_12, _, _⟩
      rcases hker_incl (c1 + c3) (hcs_add_ne i0 i2 hi02) i0.succ i2.succ (hB_pair i0 i2 hi02) w₀ hw₀W with ⟨hk13, h1_13, _, _, _⟩
      rcases hker_incl (c2 + c3) (hcs_add_ne i1 i2 hi12) i1.succ i2.succ (hB_pair i1 i2 hi12) w₀ hw₀W with ⟨hk23, h2_23, _, _, _⟩
      have hL0_of_P0 : P0 ≠ 0 → line0 ≤ (LinearMap.ker (G 0)).map Ks.subtype := fun hne =>
        hline_of_triple 0 c1 c2 c3
          (hspan3 c1 c2 c3 (hcs_ne i0) (hcs_ne i1) (hcs_ne i2)
            (fun h => hi01 (hcs_indep.injective h))
            (fun h => hi02 (hcs_indep.injective h))
            (fun h => hi12 (hcs_indep.injective h)) hne)
          ⟨_, h0_1, rfl⟩ ⟨_, h0_2, rfl⟩ ⟨_, h0_3, rfl⟩
      have hL1_of_P1 : P1 ≠ 0 → line0 ≤ (LinearMap.ker (G i0.succ)).map Ks.subtype := fun hne =>
        hline_of_triple i0.succ c1 (c1 + c2) (c1 + c3)
          (hspan3 c1 (c1 + c2) (c1 + c3) (hcs_ne i0) (hcs_add_ne i0 i1 hi01) (hcs_add_ne i0 i2 hi02)
            (fun h => hcs_ne i1 (by have := congrArg (fun z => c1 + z) h; simpa [← add_assoc, hchar2] using this.symm))
            (fun h => hcs_ne i2 (by have := congrArg (fun z => c1 + z) h; simpa [← add_assoc, hchar2] using this.symm))
            (fun h => hi12 (hcs_indep.injective (by have := congrArg (fun z => c1 + z) h; simpa [← add_assoc, hchar2] using this))) hne)
          ⟨_, h1_1, rfl⟩ ⟨_, h1_12, rfl⟩ ⟨_, h1_13, rfl⟩
      have hL2_of_P2 : P2 ≠ 0 → line0 ≤ (LinearMap.ker (G i1.succ)).map Ks.subtype := fun hne =>
        hline_of_triple i1.succ c2 (c1 + c2) (c2 + c3)
          (hspan3 c2 (c1 + c2) (c2 + c3) (hcs_ne i1) (hcs_add_ne i0 i1 hi01) (hcs_add_ne i1 i2 hi12)
            (fun h => hcs_ne i0 (by have := congrArg (fun z => z + c2) h; simpa [add_assoc, hchar2] using this.symm))
            (fun h => hcs_ne i2 (by have := congrArg (fun z => c2 + z) h; simpa [← add_assoc, hchar2] using this.symm))
            (fun h => hi02 (hcs_indep.injective (by
              have := congrArg (fun z => z + c2) h
              have h1 : (c1 + c2) + c2 = c1 := by rw [add_assoc, hchar2, add_zero]
              have h2 : (c2 + c3) + c2 = c3 := by rw [add_comm c2 c3, add_assoc, hchar2, add_zero]
              rwa [h1, h2] at this))) hne)
          ⟨_, h2_2, rfl⟩ ⟨_, h2_12, rfl⟩ ⟨_, h2_23, rfl⟩
      by_cases h0z : P0 = 0
      · have h1nz : P1 ≠ 0 := fun h => hP01 (h0z.trans h.symm)
        have h2nz : P2 ≠ 0 := fun h => hP02 (h0z.trans h.symm)
        exact hcontra_pair i0.succ i1.succ (fun h => hi01 (Fin.succ_injective _ h))
          (hL1_of_P1 h1nz) (hL2_of_P2 h2nz) hr1 hr2
          ⟨c1 + c2, hcs_add_ne i0 i1 hi01, hB_pair i0 i1 hi01⟩
      · by_cases h1z : P1 = 0
        · have h2nz : P2 ≠ 0 := fun h => hP12 (h1z.trans h.symm)
          exact hcontra_pair 0 i1.succ (Fin.succ_ne_zero i1).symm
            (hL0_of_P0 h0z) (hL2_of_P2 h2nz) hr0 hr2
            ⟨c2, hcs_ne i1, hB_single i1⟩
        · exact hcontra_pair 0 i0.succ (Fin.succ_ne_zero i0).symm
            (hL0_of_P0 h0z) (hL1_of_P1 h1z) hr0 hr1
            ⟨c1, hcs_ne i0, hB_single i0⟩
  · -- CASE B: `¬ W_K ≤ line0`! Pick `w₁ ∈ W_K \ line0` (so `w₀, w₁` are `K`-linearly independent!).
    -- Then `U_all · w₀ ⊕ U_all · w₁ ≤ Ks` (`dim = n + 2`), forcing `2 * dim U_all ≤ n + 2`,
    -- while `U_all \ {0}` contains `n * (n + 1) / 2` distinct elements `{cs_i⁻¹} ∪ {(cs_i + cs_j)⁻¹}`!
    have hex_w1 : ∃ w₁ ∈ W_K, w₁ ∉ line0 := by
      by_contra hall; push Not at hall; exact hCaseA hall
    rcases hex_w1 with ⟨w₁, hw₁W, hw₁not⟩
    -- Define `S_all : Fin n ⊕ { p : Fin n × Fin n // p.1 < p.2 } → K`:
    let S_all_elem : (Fin n ⊕ { p : Fin n × Fin n // p.1.1 < p.2.1 }) → K
      | .inl i => (cs i)⁻¹
      | .inr ⟨⟨i, j⟩, _⟩ => (cs i + cs j)⁻¹
    let U_all : Submodule (ZMod 2) K := Submodule.span (ZMod 2) (Set.range S_all_elem)
    -- Every `u ∈ U_all` satisfies `(u * w₀.1, u * w₀.2) ∈ Ks` and `(u * w₁.1, u * w₁.2) ∈ Ks`!
    have hU_mul_Ks : ∀ (w : K × K), w ∈ W_K → ∀ u ∈ U_all, (u * w.1, u * w.2) ∈ Ks := by
      intro w hwW u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
          rcases hu with ⟨idx, rfl⟩
          cases idx with
          | inl i =>
              exact (hker_incl (cs i) (hcs_ne i) 0 i.succ (hB_single i) w hwW).1
          | inr p =>
              have hij : p.1.1 ≠ p.1.2 := fun h => by have := p.2; rw [h] at this; omega
              exact (hker_incl (cs p.1.1 + cs p.1.2) (hcs_add_ne p.1.1 p.1.2 hij)
                p.1.1.succ p.1.2.succ (hB_pair p.1.1 p.1.2 hij) w hwW).1
      | zero =>
          have hEq : ((0 : K) * w.1, (0 : K) * w.2) = (0 : K × K) := by apply Prod.ext <;> simp
          rw [hEq]; exact Ks.zero_mem
      | add u₁ u₂ _ _ ih1 ih2 =>
          have hEq : ((u₁ + u₂) * w.1, (u₁ + u₂) * w.2) = (u₁ * w.1, u₁ * w.2) + (u₂ * w.1, u₂ * w.2) := by
            apply Prod.ext <;> simp [add_mul]
          rw [hEq]; exact Ks.add_mem ih1 ih2
      | smul r u₁ _ ih1 =>
          have hEq : ((r • u₁) * w.1, (r • u₁) * w.2) = r • (u₁ * w.1, u₁ * w.2) := by
            apply Prod.ext
            · change (r • u₁) * w.1 = r • (u₁ * w.1); rw [smul_mul_assoc]
            · change (r • u₁) * w.2 = r • (u₁ * w.2); rw [smul_mul_assoc]
          rw [hEq]; exact Ks.smul_mem r ih1
    -- Injectivity of `(u₀, u₁) ↦ u₀ • w₀ + u₁ • w₁` from `U_all × U_all → Ks`:
    let embed : (↥U_all × ↥U_all) →ₗ[ZMod 2] ↥Ks :=
      { toFun := fun p =>
          ⟨(p.1.1 * w₀.1 + p.2.1 * w₁.1, p.1.1 * w₀.2 + p.2.1 * w₁.2), by
            have h0 := hU_mul_Ks w₀ hw₀W p.1.1 p.1.2
            have h1 := hU_mul_Ks w₁ hw₁W p.2.1 p.2.2
            exact Ks.add_mem h0 h1⟩
        map_add' := fun x y => by
          apply Subtype.ext; apply Prod.ext
          · change (x.1.1 + y.1.1) * w₀.1 + (x.2.1 + y.2.1) * w₁.1 =
              (x.1.1 * w₀.1 + x.2.1 * w₁.1) + (y.1.1 * w₀.1 + y.2.1 * w₁.1); ring
          · change (x.1.1 + y.1.1) * w₀.2 + (x.2.1 + y.2.1) * w₁.2 =
              (x.1.1 * w₀.2 + x.2.1 * w₁.2) + (y.1.1 * w₀.2 + y.2.1 * w₁.2); ring
        map_smul' := fun r x => by
          apply Subtype.ext; apply Prod.ext
          · change (r • x.1.1) * w₀.1 + (r • x.2.1) * w₁.1 = r • (x.1.1 * w₀.1 + x.2.1 * w₁.1)
            rw [smul_add, smul_mul_assoc, smul_mul_assoc]
          · change (r • x.1.1) * w₀.2 + (r • x.2.1) * w₁.2 = r • (x.1.1 * w₀.2 + x.2.1 * w₁.2)
            rw [smul_add, smul_mul_assoc, smul_mul_assoc] }
    have hembed_inj : Function.Injective embed := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩⟩ h0
      have hfst : u₀ * w₀.1 + u₁ * w₁.1 = 0 := congrArg (fun z : ↥Ks => z.1.1) h0
      have hsnd : u₀ * w₀.2 + u₁ * w₁.2 = 0 := congrArg (fun z : ↥Ks => z.1.2) h0
      have hu1_0 : u₁ = 0 := by
        by_contra hne
        apply hw₁not
        refine ⟨u₁⁻¹ * u₀, ?_⟩
        apply Prod.ext
        · have h1 : u₁ * w₁.1 = u₀ * w₀.1 := by
            calc u₁ * w₁.1 = (u₀ * w₀.1 + u₁ * w₁.1) + u₀ * w₀.1 := by
                  rw [add_comm (u₀ * w₀.1), add_assoc, mod_z2_add_self, add_zero]
              _ = u₀ * w₀.1 := by rw [hfst, zero_add]
          calc u₁⁻¹ * u₀ * w₀.1 = u₁⁻¹ * (u₀ * w₀.1) := by ring
            _ = u₁⁻¹ * (u₁ * w₁.1) := by rw [h1]
            _ = w₁.1 := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        · have h2 : u₁ * w₁.2 = u₀ * w₀.2 := by
            calc u₁ * w₁.2 = (u₀ * w₀.2 + u₁ * w₁.2) + u₀ * w₀.2 := by
                  rw [add_comm (u₀ * w₀.2), add_assoc, mod_z2_add_self, add_zero]
              _ = u₀ * w₀.2 := by rw [hsnd, zero_add]
          calc u₁⁻¹ * u₀ * w₀.2 = u₁⁻¹ * (u₀ * w₀.2) := by ring
            _ = u₁⁻¹ * (u₁ * w₁.2) := by rw [h2]
            _ = w₁.2 := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      have hu0_0 : u₀ = 0 := by
        rw [hu1_0, zero_mul, add_zero] at hfst hsnd
        exact hline0_inj (Prod.ext (by simpa using hfst) (by simpa using hsnd))
      exact Prod.ext (Subtype.ext hu0_0) (Subtype.ext hu1_0)
    have hdim_Uall : 2 * Module.finrank (ZMod 2) U_all ≤ n + 2 := by
      have h1 := LinearMap.finrank_le_finrank_of_injective hembed_inj
      rw [Module.finrank_prod, hKsdim] at h1; omega
    -- Injectivity of `Option (Fin n ⊕ {p // p.1 < p.2}) → U_all` (`none ↦ 0`, `some idx ↦ S_all_elem idx`)!
    have hS_ne : ∀ idx, S_all_elem idx ≠ 0 := by
      rintro (i | ⟨⟨i, j⟩, hij⟩)
      · exact inv_ne_zero (hcs_ne i)
      · exact inv_ne_zero (hcs_add_ne i j (fun h => by dsimp only at hij; rw [h] at hij; omega))
    have hS_inj : Function.Injective S_all_elem := by
      intro x y hxy
      cases x with
      | inl i =>
          cases y with
          | inl j => exact congrArg Sum.inl (hcs_indep.injective (inv_injective hxy))
          | inr p =>
              rcases p with ⟨⟨p1, p2⟩, hp⟩
              dsimp only at hp
              have hinv : cs i = cs p1 + cs p2 := inv_injective hxy
              exfalso
              have hne : p1 ≠ p2 := fun h => by rw [h] at hp; omega
              have hcomb := Fintype.linearIndependent_iff.mp hcs_indep
                (fun k => (if k = i then (1 : ZMod 2) else 0) +
                          (if k = p1 then 1 else 0) + (if k = p2 then 1 else 0))
                (by
                  simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
                    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                  rw [hinv, add_assoc, mod_z2_add_self])
              by_cases hi1 : i = p1
              · have := hcomb p2; simp [hi1, hne.symm] at this
              · have := hcomb p1; simp [Ne.symm hi1, hne] at this
      | inr p =>
          cases y with
          | inl j =>
              rcases p with ⟨⟨p1, p2⟩, hp⟩
              dsimp only at hp
              have hinv : cs p1 + cs p2 = cs j := inv_injective hxy
              exfalso
              have hne : p1 ≠ p2 := fun h => by rw [h] at hp; omega
              have hcomb := Fintype.linearIndependent_iff.mp hcs_indep
                (fun k => (if k = j then (1 : ZMod 2) else 0) +
                          (if k = p1 then 1 else 0) + (if k = p2 then 1 else 0))
                (by
                  simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
                    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                  rw [← hinv, add_assoc, mod_z2_add_self])
              by_cases hj1 : j = p1
              · have := hcomb p2; simp [hj1, hne.symm] at this
              · have := hcomb p1; simp [Ne.symm hj1, hne] at this
          | inr q =>
              rcases p with ⟨⟨p1, p2⟩, hp⟩
              rcases q with ⟨⟨q1, q2⟩, hq⟩
              dsimp only at hp hq
              have hinv : cs p1 + cs p2 = cs q1 + cs q2 := inv_injective hxy
              have hpne : p1 ≠ p2 := fun h => by rw [h] at hp; omega
              have hcomb := Fintype.linearIndependent_iff.mp hcs_indep
                (fun k => (if k = p1 then (1 : ZMod 2) else 0) +
                          (if k = p2 then 1 else 0) +
                          (if k = q1 then 1 else 0) + (if k = q2 then 1 else 0))
                (by
                  simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
                    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                  rw [add_assoc (cs p1 + cs p2), hinv, mod_z2_add_self])
              have hmem1 : p1 = q1 ∨ p1 = q2 := by
                by_contra hnot; push Not at hnot
                have := hcomb p1; simp [hpne, hnot.1, hnot.2] at this
              have hmem2 : p2 = q1 ∨ p2 = q2 := by
                by_contra hnot; push Not at hnot
                have := hcomb p2; simp [hpne.symm, hnot.1, hnot.2] at this
              have hpq : (p1, p2) = (q1, q2) := by
                rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
                · exact absurd (h1.trans h2.symm) hpne
                · exact Prod.ext h1 h2
                · exfalso; rw [h1, h2] at hp; omega
                · exact absurd (h1.trans h2.symm) hpne
              exact congrArg Sum.inr (Subtype.ext hpq)
    let fAll : Option (Fin n ⊕ { p : Fin n × Fin n // p.1.1 < p.2.1 }) → ↥U_all
      | none => 0
      | some idx => ⟨S_all_elem idx, Submodule.subset_span ⟨idx, rfl⟩⟩
    have hfAll_inj : Function.Injective fAll := by
      intro x y hxy
      cases x <;> cases y
      · rfl
      · exfalso; rename_i idx; exact hS_ne idx (congrArg Subtype.val hxy).symm
      · exfalso; rename_i idx; exact hS_ne idx (congrArg Subtype.val hxy)
      · rename_i i j; exact congrArg some (hS_inj (congrArg Subtype.val hxy))
    have hcard_le := Fintype.card_le_of_injective fAll hfAll_inj
    -- Count `{ p : Fin n × Fin n // p.1.1 < p.2.1 }`: its cardinality is `n * (n - 1) / 2`!
    have hcard_pairs : 2 * Fintype.card { p : Fin n × Fin n // p.1.1 < p.2.1 } = n * (n - 1) := by
      have h1 : Fintype.card { p : Fin n × Fin n // p.1.1 < p.2.1 } =
          (Finset.univ.filter fun p : Fin n × Fin n => p.1.1 < p.2.1).card := Fintype.card_subtype _
      have h2 : (Finset.univ.filter fun p : Fin n × Fin n => p.2.1 < p.1.1).card =
          (Finset.univ.filter fun p : Fin n × Fin n => p.1.1 < p.2.1).card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1))
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      have h3 : (Finset.univ.filter fun p : Fin n × Fin n => p.1.1 = p.2.1).card = n := by
        have hbij : (Finset.univ.filter fun p : Fin n × Fin n => p.1.1 = p.2.1).card =
            (Finset.univ : Finset (Fin n)).card := by
          refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
            (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h (Fin.ext (by
              have e1 := (Finset.mem_filter.mp hp₁).2; have e2 := (Finset.mem_filter.mp hp₂).2
              have := congrArg Fin.val h; omega)))
            (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      have htot : (Finset.univ.filter fun p : Fin n × Fin n => p.1.1 < p.2.1).card +
          (Finset.univ.filter fun p : Fin n × Fin n => p.2.1 < p.1.1).card +
          (Finset.univ.filter fun p : Fin n × Fin n => p.1.1 = p.2.1).card = n * n := by
        have hpart1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n × Fin n)))
          (p := fun p : Fin n × Fin n => p.1.1 = p.2.1)
        have hne_split : (Finset.univ.filter fun p : Fin n × Fin n => ¬ p.1.1 = p.2.1).card =
            (Finset.univ.filter fun p : Fin n × Fin n => p.1.1 < p.2.1).card +
            (Finset.univ.filter fun p : Fin n × Fin n => p.2.1 < p.1.1).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
          · rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hpart1
        omega
      have hnn : n * (n - 1) + n = n * n := by
        calc n * (n - 1) + n = n * ((n - 1) + 1) := by ring
          _ = n * n := by rw [Nat.sub_add_cancel (by omega)]
      omega
    have hcard_U : Fintype.card ↥U_all = 2 ^ Module.finrank (ZMod 2) U_all := by
      have := Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥U_all); rwa [ZMod.card 2] at this
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, hcard_U] at hcard_le
    have hpow_le : 2 ^ Module.finrank (ZMod 2) U_all ≤ 2 ^ ((n + 2) / 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2ineq : 2 + 2 * n + n * (n - 1) ≤ 2 * 2 ^ ((n + 2) / 2) := by omega
    -- Check `3 ≤ n ≤ 9`: `2 + n*(n+1) > 2 * 2^((n+2)/2)` for EVERY `n ∈ {3,4,5,6,7,8,9}`!
    have hcontra : ∀ m : ℕ, 3 ≤ m → m ≤ 9 → ¬ (2 + 2 * m + m * (m - 1) ≤ 2 * 2 ^ ((m + 2) / 2)) := by
      intro m hm3 hm9 h; interval_cases m <;> norm_num at h
    exact hcontra n hn3 hn9 h2ineq

theorem mc_gf2nMul_ge_two_n_of_le_nine {P : Polynomial (ZMod 2)} {n : ℕ}
    (hn3 : 3 ≤ n) (hn9 : n ≤ 9) (hP : Irreducible P) (hdeg : P.natDegree = n)
    (C : MCCircuit (n + n) n) (hC : C.computes (gf2nMul P n)) :
    2 * n ≤ C.mcSize := by
  have : Fact (Irreducible P) := ⟨hP⟩
  let _ : Field (AdjoinRoot P) := AdjoinRoot.instField
  rcases gf2nMul_eq_fieldMulBool hP hdeg with ⟨b, hb⟩
  rw [hb] at hC
  exact mc_fieldMulBool_ge_two_n_of_le_nine hn3 hn9 b C hC

theorem b2_nl_gf2nMul_ge_two_n_of_le_nine {P : Polynomial (ZMod 2)} {n : ℕ}
    (hn3 : 3 ≤ n) (hn9 : n ≤ 9) (hP : Irreducible P) (hdeg : P.natDegree = n)
    (C : B2Circuit (n + n) n) (hC : C.computes (gf2nMul P n)) :
    2 * n ≤ C.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize C]
  exact mc_gf2nMul_ge_two_n_of_le_nine hn3 hn9 hP hdeg (b2Circuit_to_mcCircuit C)
    (b2Circuit_to_mcCircuit_computes C hC)

/-! ### 2.3 Concrete Standard Irreducible Polynomials (`GF(2^2)`, `GF(2^3)`, `GF(2^4)`, `AES GF(2^8)`) & Explicit Circuits (`3`, `6`, `9`, `24` ANDs!) -/

/-- Standard `GF(2^2)` polynomial `X² + X + 1`. -/
noncomputable def polyGF4 : Polynomial (ZMod 2) := X ^ 2 + X + 1
/-- Standard `GF(2^3)` polynomial `X³ + X + 1`. -/
noncomputable def polyGF8 : Polynomial (ZMod 2) := X ^ 3 + X + 1
/-- Standard `GF(2^4)` polynomial `X⁴ + X + 1`. -/
noncomputable def polyGF16 : Polynomial (ZMod 2) := X ^ 4 + X + 1
/-- Standard `AES` (`Rijndael`) `GF(2^8)` polynomial `X⁸ + X⁴ + X³ + X + 1`. -/
noncomputable def polyAES : Polynomial (ZMod 2) := X ^ 8 + X ^ 4 + X ^ 3 + X + 1

/-- Pure-`Nat` bitmask polynomial multiplication & irreducibility checker over `𝔽₂`
(soundness proved via `Polynomial (ZMod 2)` — zero `native_decide`, pure kernel `decide`!). -/
noncomputable def bitToPoly (m : ℕ) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range (Nat.log 2 m + 1),
    if m.testBit i then (Polynomial.X : Polynomial (ZMod 2)) ^ i else 0

lemma lt_two_pow_log_succ (m : ℕ) : m < 2 ^ (Nat.log 2 m + 1) :=
  Nat.lt_pow_succ_log_self (by omega : 1 < 2) m

lemma testBit_add_two_pow_of_lt {s d : ℕ} (hs : s < 2 ^ d) (k : ℕ) :
    (s + 2 ^ d).testBit k = (decide (k = d) || s.testBit k) := by
  by_cases hkd : k = d
  · subst hkd
    have hdiv : (s + 2 ^ k) / 2 ^ k = 1 := by
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
      rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hs]
    simp [Nat.testBit_eq_decide_div_mod_eq, hdiv]
  · by_cases hklt : k < d
    · have hsub : 1 ≤ d - k := by omega
      have hpow : 2 ^ d = 2 ^ k * (2 * 2 ^ (d - k - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
      have hdiv : (s + 2 ^ d) / 2 ^ k = s / 2 ^ k + 2 * 2 ^ (d - k - 1) := by
        rw [hpow, Nat.add_mul_div_left _ _ hpos]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv,
          Nat.add_mul_mod_self_left]
      simp [hkd]
    · have hkgt : d + 1 ≤ k := by omega
      have hlt : s + 2 ^ d < 2 ^ k := by
        calc s + 2 ^ d < 2 ^ d + 2 ^ d := by omega
          _ = 2 ^ (d + 1) := by rw [pow_succ]; omega
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hkgt
      have h1 : (s + 2 ^ d).testBit k = false := Nat.testBit_lt_two_pow hlt
      have h2 : s.testBit k = false := Nat.testBit_lt_two_pow (by omega)
      simp [hkd, h1, h2]

lemma lt_two_pow_of_testBit_false {a d : ℕ} (h : ∀ k ≥ d, a.testBit k = false) : a < 2 ^ d := by
  have hmod : a % 2 ^ d = a := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_mod_two_pow]
    by_cases hk : k < d
    · simp [hk]
    · simp [hk, h k (by omega)]
  rw [← hmod]
  exact Nat.mod_lt a (Nat.pow_pos (by omega : 0 < 2))

lemma bitToPoly_coeff (m k : ℕ) :
    (bitToPoly m).coeff k = if m.testBit k then 1 else 0 := by
  unfold bitToPoly
  rw [poly_sum_coeff]
  by_cases hk : k < Nat.log 2 m + 1
  · rw [Finset.sum_eq_single k]
    · by_cases hb : m.testBit k <;> simp [hb]
    · intro i _ hik; by_cases hb : m.testBit i <;> simp [hb, Polynomial.coeff_X_pow, Ne.symm hik]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · have hfalse : m.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_two_pow_log_succ m) (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt := Finset.mem_range.mp hi
    have hik : k ≠ i := by omega
    by_cases hb : m.testBit i <;> simp [hb, Polynomial.coeff_X_pow, hik]

def f2PolyMulNat (a b : ℕ) : ℕ :=
  (List.range (Nat.log 2 a + 1)).foldl (fun acc i => if a.testBit i then acc ^^^ (b <<< i) else acc) 0

def f2PolyIrredCheck (p n : ℕ) : Bool :=
  (p >>> n == 1) && (p &&& 1 == 1) &&
  (List.range (1 <<< (n / 2 + 1))).all fun d =>
    if d < 2 then true
    else
      let dd := Nat.log 2 d
      let q_bound := 1 <<< (n - dd + 1)
      (List.range q_bound).all fun q => f2PolyMulNat d q != p

lemma f2PolyMulNat_bit (a b k : ℕ) :
    (f2PolyMulNat a b).testBit k =
      z2ToBool ((bitToPoly a * bitToPoly b).coeff k) := by
  have hbool_fold : ∀ (l : List ℕ) (p : ℕ → Bool) (init : Bool),
      l.foldl (fun t i => xor t (p i)) init = xor init (l.foldl (fun t i => xor t (p i)) false) := by
    intro l p
    induction l with
    | nil => intro init; simp
    | cons h tl ih =>
        intro init; dsimp only [List.foldl]
        rw [ih (xor init (p h)), ih (xor false (p h)), Bool.false_xor, Bool.xor_assoc]
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      (l.foldl (fun acc i => if a.testBit i then acc ^^^ (b <<< i) else acc) acc).testBit k =
        xor (acc.testBit k)
          (l.foldl (fun t i => xor t (if a.testBit i then (b <<< i).testBit k else false)) false) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons h tl ih =>
        intro acc
        dsimp only [List.foldl]
        rw [ih]
        by_cases ha : a.testBit h
        · simp only [ha, ↓reduceIte, Nat.testBit_xor, Bool.false_xor]
          rw [hbool_fold tl (fun i => if a.testBit i then (b <<< i).testBit k else false) ((b <<< h).testBit k),
              Bool.xor_assoc]
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
  unfold f2PolyMulNat
  rw [hfold, Nat.zero_testBit, Bool.false_xor]
  apply boolToZ2_injective
  rw [boolToZ2_z2ToBool]
  have hlist : ∀ (r : ℕ) (init : Bool),
      boolToZ2 ((List.range r).foldl (fun t i => xor t (if a.testBit i then (b <<< i).testBit k else false)) init) =
        boolToZ2 init + ∑ i ∈ Finset.range r, if a.testBit i ∧ i ≤ k ∧ b.testBit (k - i) then (1 : ZMod 2) else 0 := by
    intro r
    induction r with
    | zero => intro init; simp
    | succ r ih =>
        intro init
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            boolToZ2_xor, ih, Finset.sum_range_succ, add_assoc]
        congr 1
        by_cases ha : a.testBit r
        · by_cases hrk : r ≤ k
          · have hsh : (b <<< r).testBit k = b.testBit (k - r) := by
              rw [Nat.testBit_shiftLeft]; simp [hrk]
            simp only [ha, ↓reduceIte, hsh]
            by_cases hb : b.testBit (k - r) <;> simp [hrk, hb, boolToZ2]
          · have hsh : (b <<< r).testBit k = false := by
              rw [Nat.testBit_shiftLeft]; simp [hrk]
            simp only [ha, ↓reduceIte, hsh]; simp [hrk, boolToZ2]
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, false_and, boolToZ2]
  rw [hlist, show boolToZ2 false = 0 from rfl, zero_add, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (bitToPoly a).coeff i * (bitToPoly b).coeff j) k]
  have hL : ∑ i ∈ Finset.range (Nat.log 2 a + 1), (if a.testBit i ∧ i ≤ k ∧ b.testBit (k - i) then (1 : ZMod 2) else 0) =
      ∑ i ∈ Finset.range (k + 1), (if a.testBit i ∧ i ≤ k ∧ b.testBit (k - i) then (1 : ZMod 2) else 0) := by
    have h1 : ∑ i ∈ Finset.range (Nat.log 2 a + 1), (if a.testBit i ∧ i ≤ k ∧ b.testBit (k - i) then (1 : ZMod 2) else 0) =
        ∑ i ∈ Finset.range (Nat.log 2 a + 1) ∪ Finset.range (k + 1),
          (if a.testBit i ∧ i ≤ k ∧ b.testBit (k - i) then (1 : ZMod 2) else 0) := by
      refine Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_
      simp only [Finset.mem_range] at hi
      have haF : a.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_two_pow_log_succ a) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [haF]
    have h2 : ∑ i ∈ Finset.range (k + 1), (if a.testBit i ∧ i ≤ k ∧ b.testBit (k - i) then (1 : ZMod 2) else 0) =
        ∑ i ∈ Finset.range (Nat.log 2 a + 1) ∪ Finset.range (k + 1),
          (if a.testBit i ∧ i ≤ k ∧ b.testBit (k - i) then (1 : ZMod 2) else 0) := by
      refine Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_
      simp only [Finset.mem_range] at hi
      have : ¬ i ≤ k := by omega
      simp [this]
    exact h1.trans h2.symm
  rw [hL]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [bitToPoly_coeff, bitToPoly_coeff]
  by_cases ha : a.testBit i <;> by_cases hb : b.testBit (k - i) <;> simp [ha, hb, hik]

lemma poly_to_bit (f : Polynomial (ZMod 2)) :
    ∃ m : ℕ, m < 2 ^ (f.natDegree + 1) ∧ bitToPoly m = f := by
  have hgeom : ∀ r : ℕ, ∑ i ∈ Finset.range r, 2 ^ i + 1 = 2 ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr => rw [Finset.sum_range_succ, pow_succ]; omega
  let m : ℕ := ∑ i ∈ Finset.range (f.natDegree + 1), if f.coeff i = 1 then 2 ^ i else 0
  have hm_lt : m < 2 ^ (f.natDegree + 1) := by
    have hle : m ≤ ∑ i ∈ Finset.range (f.natDegree + 1), 2 ^ i :=
      Finset.sum_le_sum fun i _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
    have hg := hgeom (f.natDegree + 1)
    omega
  have hm_bit : ∀ k : ℕ, m.testBit k = (f.coeff k == 1) := by
    have hgen : ∀ (d : ℕ) (g : ℕ → Bool) (k : ℕ),
        (∑ i ∈ Finset.range d, if g i then 2 ^ i else 0).testBit k = if k < d then g k else false := by
      intro d g
      induction d with
      | zero => intro k; simp
      | succ d ih =>
          intro k
          rw [Finset.sum_range_succ]
          set s := ∑ i ∈ Finset.range d, if g i then 2 ^ i else 0
          have hs_lt : s < 2 ^ d := by
            have h1 : s ≤ ∑ i ∈ Finset.range d, 2 ^ i :=
              Finset.sum_le_sum fun i _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
            have h2 := hgeom d
            omega
          by_cases hgd : g d
          · simp only [hgd, ↓reduceIte]
            rw [testBit_add_two_pow_of_lt hs_lt]
            by_cases hkd : k = d
            · subst hkd; simp [hgd]
            · by_cases hklt : k < d
              · have : k < d + 1 := by omega
                simp [hkd, hklt, this, ih k]
              · have : ¬ k < d + 1 := by omega
                simp [hkd, hklt, this, ih k]
          · simp only [hgd, Bool.false_eq_true, ↓reduceIte, add_zero, ih k]
            by_cases hkd : k = d
            · subst hkd; simp [hgd]
            · by_cases hklt : k < d
              · have : k < d + 1 := by omega
                simp [hklt, this]
              · have : ¬ k < d + 1 := by omega
                simp [hklt, this]
    intro k
    have hg1 := hgen (f.natDegree + 1) (fun i => f.coeff i == 1) k
    have heq : (∑ i ∈ Finset.range (f.natDegree + 1), if (f.coeff i == 1) = true then 2 ^ i else 0) = m := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases z2_eq_zero_or_one (f.coeff i) with hz | hz <;> simp [hz]
    rw [heq] at hg1
    rw [hg1]
    by_cases hk : k < f.natDegree + 1
    · simp [hk]
    · have hc0 : f.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hk, hc0]
  refine ⟨m, hm_lt, ?_⟩
  ext k
  rw [bitToPoly_coeff, hm_bit k]
  rcases z2_eq_zero_or_one (f.coeff k) with hz | hz <;> simp [hz]

lemma bitToPoly_mul (a b : ℕ) : bitToPoly (f2PolyMulNat a b) = bitToPoly a * bitToPoly b := by
  ext k
  rw [bitToPoly_coeff, f2PolyMulNat_bit]
  rcases z2_eq_zero_or_one ((bitToPoly a * bitToPoly b).coeff k) with hz | hz <;> simp [hz, z2ToBool]

lemma bitToPoly_inj {a b : ℕ} (h : bitToPoly a = bitToPoly b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hc := congrArg (fun f : Polynomial (ZMod 2) => f.coeff k) h
  rw [bitToPoly_coeff, bitToPoly_coeff] at hc
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp_all

lemma bitToPoly_natDegree {p n : ℕ} (hp : p >>> n = 1) : (bitToPoly p).natDegree = n := by
  have hp_div : p / 2 ^ n = 1 := by rwa [Nat.shiftRight_eq_div_pow] at hp
  have hdiv := Nat.div_add_mod p (2 ^ n)
  rw [hp_div, mul_one] at hdiv
  have hmod : p % 2 ^ n < 2 ^ n := Nat.mod_lt p (Nat.pow_pos (by omega : 0 < 2))
  have hp_lt : p < 2 ^ (n + 1) := by rw [pow_succ]; omega
  have hbit_n : p.testBit n = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, hp_div]; decide
  have hbit_gt : ∀ k > n, p.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hp_lt (Nat.pow_le_pow_right (by omega) hk))
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk; rw [bitToPoly_coeff, hbit_gt k hk]; simp
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [bitToPoly_coeff, hbit_n]; decide

/-- Soundness of pure-`Nat` irreducibility checker `f2PolyIrredCheck p n = true → Irreducible (bitToPoly p)`! -/
theorem irreducible_bitToPoly_of_check {p n : ℕ} (hn : 1 ≤ n) (hchk : f2PolyIrredCheck p n = true) :
    Irreducible (bitToPoly p) ∧ (bitToPoly p).natDegree = n := by
  unfold f2PolyIrredCheck at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨hshift, _⟩, hall⟩
  have hdeg : (bitToPoly p).natDegree = n := bitToPoly_natDegree hshift
  refine ⟨?_, hdeg⟩
  have hp_ne : bitToPoly p ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hunit
    have h0 : (bitToPoly p).degree = 0 := Polynomial.isUnit_iff_degree_eq_zero.mp hunit
    rw [Polynomial.degree_eq_natDegree hp_ne, hdeg] at h0
    have : n = 0 := by exact_mod_cast h0
    omega
  · intro f g hfg
    have hf0 : f ≠ 0 := fun h0 => by rw [h0, zero_mul] at hfg; exact hp_ne hfg
    have hg0 : g ≠ 0 := fun h0 => by rw [h0, mul_zero] at hfg; exact hp_ne hfg
    have hdeg_sum : f.natDegree + g.natDegree = n := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdeg]
    by_cases hf_deg0 : f.natDegree = 0
    · left
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hf0, hf_deg0]; rfl
    · by_cases hg_deg0 : g.natDegree = 0
      · right
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hg0, hg_deg0]; rfl
      · exfalso
        have hf_pos : 1 ≤ f.natDegree := by omega
        have hg_pos : 1 ≤ g.natDegree := by omega
        have hkill : ∀ u v : Polynomial (ZMod 2),
            u * v = bitToPoly p → 1 ≤ u.natDegree → u.natDegree ≤ n / 2 → False := by
          intro u v huv hu1 hule
          have hu0 : u ≠ 0 := fun h0 => by rw [h0, zero_mul] at huv; exact hp_ne huv.symm
          have hv0 : v ≠ 0 := fun h0 => by rw [h0, mul_zero] at huv; exact hp_ne huv.symm
          have hvdeg : u.natDegree + v.natDegree = n := by
            rw [← Polynomial.natDegree_mul hu0 hv0, huv, hdeg]
          rcases poly_to_bit u with ⟨du, hdu_lt, hdu_eq⟩
          rcases poly_to_bit v with ⟨qv, hqv_lt, hqv_eq⟩
          have hpow_ge : 2 ^ u.natDegree ≤ du := by
            have hbit : du.testBit u.natDegree = true := by
              have hc := congrArg (fun q : Polynomial (ZMod 2) => q.coeff u.natDegree) hdu_eq
              rw [bitToPoly_coeff] at hc
              have hlc : u.coeff u.natDegree = 1 := by
                rcases z2_eq_zero_or_one (u.coeff u.natDegree) with h0 | h1
                · exact absurd h0 (Polynomial.leadingCoeff_ne_zero.mpr hu0)
                · exact h1
              rw [hlc] at hc
              cases hb : du.testBit u.natDegree <;> simp_all
            by_contra hlt; push Not at hlt
            rw [Nat.testBit_lt_two_pow hlt] at hbit
            exact absurd hbit (by decide)
          have hdu_ge2 : 2 ≤ du := by
            have h2le : 2 ≤ 2 ^ u.natDegree := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ u.natDegree := Nat.pow_le_pow_right (by omega) hu1
            omega
          have hdu_log : Nat.log 2 du = u.natDegree := by
            apply le_antisymm
            · have hlt : Nat.log 2 du < u.natDegree + 1 :=
                (Nat.log_lt_iff_lt_pow (by omega : 1 < 2) (by omega : du ≠ 0)).mpr hdu_lt
              omega
            · exact (Nat.le_log_iff_pow_le (by omega : 1 < 2) (by omega : du ≠ 0)).mpr hpow_ge
          have hdu_bound : du < 1 <<< (n / 2 + 1) := by
            rw [Nat.shiftLeft_eq, one_mul]
            exact lt_of_lt_of_le hdu_lt (Nat.pow_le_pow_right (by omega) (by omega))
          have hspec := hall du hdu_bound
          have hnotlt2 : ¬ du < 2 := by omega
          simp only [hnotlt2, ↓reduceIte, hdu_log, List.all_eq_true, List.mem_range, bne_iff_ne] at hspec
          have hqv_bound : qv < 1 <<< (n - u.natDegree + 1) := by
            rw [Nat.shiftLeft_eq, one_mul]
            have : v.natDegree = n - u.natDegree := by omega
            rwa [← this]
          have hne := hspec qv hqv_bound
          apply hne
          apply bitToPoly_inj
          rw [bitToPoly_mul, hdu_eq, hqv_eq, huv]
        by_cases hfle : f.natDegree ≤ n / 2
        · exact hkill f g hfg.symm hf_pos hfle
        · exact hkill g f (by rw [mul_comm, ← hfg]) hg_pos (by omega)

lemma bitToPoly_7_eq : bitToPoly 7 = polyGF4 := by
  ext k; rw [bitToPoly_coeff]; unfold polyGF4
  match k with
  | 0 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  | 1 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; decide
  | 2 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; decide
  | k + 3 =>
      have h1 : (7 : ℕ).testBit (k + 3) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h1]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

lemma bitToPoly_11_eq : bitToPoly 11 = polyGF8 := by
  ext k; rw [bitToPoly_coeff]; unfold polyGF8
  match k with
  | 0 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  | 1 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; decide
  | 2 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; decide
  | 3 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; decide
  | k + 4 =>
      have h1 : (11 : ℕ).testBit (k + 4) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 11 < 2 ^ 4) (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h1]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

lemma bitToPoly_19_eq : bitToPoly 19 = polyGF16 := by
  ext k; rw [bitToPoly_coeff]; unfold polyGF16
  match k with
  | 0 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  | 1 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; decide
  | 2 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; decide
  | 3 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; decide
  | 4 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; decide
  | k + 5 =>
      have h1 : (19 : ℕ).testBit (k + 5) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 19 < 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h1]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

lemma bitToPoly_283_eq : bitToPoly 283 = polyAES := by
  ext k; rw [bitToPoly_coeff]; unfold polyAES
  match k with
  | 0 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  | 1 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; decide
  | 2 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; decide
  | 3 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; decide
  | 4 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; decide
  | 5 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; decide
  | 6 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; decide
  | 7 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; decide
  | 8 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; decide
  | k + 9 =>
      have h1 : (283 : ℕ).testBit (k + 9) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 283 < 2 ^ 9) (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h1]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

theorem polyGF4_irreducible : Irreducible polyGF4 ∧ polyGF4.natDegree = 2 := by
  rw [← bitToPoly_7_eq]
  exact irreducible_bitToPoly_of_check (by omega) (by decide)

theorem polyGF8_irreducible : Irreducible polyGF8 ∧ polyGF8.natDegree = 3 := by
  rw [← bitToPoly_11_eq]
  exact irreducible_bitToPoly_of_check (by omega) (by decide)

theorem polyGF16_irreducible : Irreducible polyGF16 ∧ polyGF16.natDegree = 4 := by
  rw [← bitToPoly_19_eq]
  exact irreducible_bitToPoly_of_check (by omega) (by decide)

theorem polyAES_irreducible : Irreducible polyAES ∧ polyAES.natDegree = 8 := by
  rw [← bitToPoly_283_eq]
  exact irreducible_bitToPoly_of_check (by omega) (by decide)

/-! #### Explicit Depth-1 Bilinear Circuit Builder & Exact Small-`n` / `AES` Upper Bounds (`3`, `6`, `9`, `24` ANDs!) -/

/-- Build a depth-1 bilinear `MCCircuit (n + n) n` from a list of `m` `(left_a_mask, right_b_mask)` pairs
and `n` output gate masks `out_masks`! -/
def mkBilinearCircuit (n m : ℕ) (gates : Fin m → ℕ × ℕ) (outMasks : Fin n → ℕ) :
    MCCircuit (n + n) n :=
  let rec buildProg : ∀ k : ℕ, (Fin k → ℕ × ℕ) → MCProgram (n + n) k
    | 0, _ => .nil
    | k + 1, gs =>
        let prev := buildProg k (fun i => gs i.castSucc)
        let (la, rb) := gs (Fin.last k)
        let gL : MCAffine ((n + n) + k) :=
          ⟨false, fun w => if w.1 < n then la.testBit w.1 else false⟩
        let gR : MCAffine ((n + n) + k) :=
          ⟨false, fun w => if n ≤ w.1 ∧ w.1 < n + n then rb.testBit (w.1 - n) else false⟩
        .snoc prev ⟨gL, gR⟩
  { mcSize := m
    prog := buildProg m gates
    outputs := fun j =>
      ⟨false, fun w => if n + n ≤ w.1 then (outMasks j).testBit (w.1 - (n + n)) else false⟩ }

/-- Pure-`Nat` mod-reduction matching `((X^i * X^j) % bitToPoly p)` for basis product checking. -/
def f2PolyModNat (a p n : ℕ) : ℕ :=
  (List.range n).foldl (fun acc step =>
    let deg := 2 * n - 1 - step
    if acc.testBit deg then acc ^^^ (p <<< (deg - n)) else acc) a

lemma f2PolyModNat_spec {p n : ℕ} (hp : p >>> n = 1) (a : ℕ) (ha : a < 2 ^ (2 * n)) :
    bitToPoly (f2PolyModNat a p n) = bitToPoly a % bitToPoly p := by
  have hp_div : p / 2 ^ n = 1 := by rwa [Nat.shiftRight_eq_div_pow] at hp
  have hp_bit_n : p.testBit n = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, hp_div]; decide
  have hPdeg : (bitToPoly p).natDegree = n := bitToPoly_natDegree hp
  have hPne : bitToPoly p ≠ 0 := fun h0 => by
    have hc := congrArg (fun f : Polynomial (ZMod 2) => f.coeff n) h0
    rw [bitToPoly_coeff, hp_bit_n] at hc; simp at hc
  -- Step invariant: after `s` steps (`s ≤ n`), `bitToPoly acc ≡ bitToPoly a [mod P]` and `acc < 2^(2n - s)`!
  let stepFn := fun (acc : ℕ) (step : ℕ) =>
    let deg := 2 * n - 1 - step
    if acc.testBit deg then acc ^^^ (p <<< (deg - n)) else acc
  have hinv : ∀ s ≤ n,
      let acc := (List.range s).foldl stepFn a
      acc < 2 ^ (2 * n - s) ∧ bitToPoly acc % bitToPoly p = bitToPoly a % bitToPoly p := by
    intro s
    induction s with
    | zero => intro _; exact ⟨ha, rfl⟩
    | succ s ih =>
        intro hs
        rcases ih (by omega) with ⟨hacc_lt, hacc_mod⟩
        set acc := (List.range s).foldl stepFn a
        have hfold : (List.range (s + 1)).foldl stepFn a = stepFn acc s := by
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hfold]
        dsimp only [stepFn]
        set deg := 2 * n - 1 - s
        have hdeg_ge : n ≤ deg := by omega
        have hdeg_eq : 2 * n - s = deg + 1 := by omega
        have hsub_eq : 2 * n - (s + 1) = deg := by omega
        rw [hsub_eq]
        by_cases hbit : acc.testBit deg
        · simp only [hbit, ↓reduceIte]
          have hp_lt : p < 2 ^ (n + 1) := by
            have hdiv := Nat.div_add_mod p (2 ^ n)
            rw [hp_div, mul_one] at hdiv
            have hmod := Nat.mod_lt p (Nat.pow_pos (a := 2) (n := n) (by omega))
            rw [pow_succ]; omega
          have hsh_lt : p <<< (deg - n) < 2 ^ (deg + 1) := by
            rw [Nat.shiftLeft_eq]
            calc p * 2 ^ (deg - n) < 2 ^ (n + 1) * 2 ^ (deg - n) :=
                  Nat.mul_lt_mul_of_pos_right hp_lt (Nat.pow_pos (by omega))
              _ = 2 ^ (deg + 1) := by rw [← pow_add]; congr 1; omega
          have hxor_lt : acc ^^^ (p <<< (deg - n)) < 2 ^ deg := by
            apply lt_two_pow_of_testBit_false
            intro k hk
            rw [Nat.testBit_xor]
            by_cases hkd : k = deg
            · subst hkd
              have hsh_bit : (p <<< (deg - n)).testBit deg = true := by
                rw [Nat.testBit_shiftLeft]
                have h1 : deg - n ≤ deg := by omega
                have h2 : deg - (deg - n) = n := by omega
                simp [h1, h2, hp_bit_n]
              rw [hbit, hsh_bit]; rfl
            · have hkgt : deg + 1 ≤ k := by omega
              have h1 : acc.testBit k = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le (hdeg_eq ▸ hacc_lt) (Nat.pow_le_pow_right (by omega) hkgt))
              have h2 : (p <<< (deg - n)).testBit k = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hsh_lt (Nat.pow_le_pow_right (by omega) hkgt))
              rw [h1, h2]; rfl
          have hpoly_xor : bitToPoly (acc ^^^ (p <<< (deg - n))) =
              bitToPoly acc + bitToPoly p * Polynomial.X ^ (deg - n) := by
            ext k
            rw [bitToPoly_coeff, Nat.testBit_xor, Polynomial.coeff_add, bitToPoly_coeff,
                Polynomial.coeff_mul_X_pow']
            by_cases hk : deg - n ≤ k
            · simp only [hk, ↓reduceIte, bitToPoly_coeff, Nat.testBit_shiftLeft, decide_true, Bool.true_and]
              cases acc.testBit k <;> cases p.testBit (k - (deg - n)) <;> decide
            · simp only [hk, ↓reduceIte, add_zero, Nat.testBit_shiftLeft, decide_false, Bool.false_and, Bool.xor_false]
          refine ⟨hxor_lt, ?_⟩
          rw [hpoly_xor]
          have hmod_same : (bitToPoly acc + bitToPoly p * Polynomial.X ^ (deg - n)) % bitToPoly p =
              bitToPoly acc % bitToPoly p :=
            poly_mod_eq_of_dvd_sub hPne ⟨Polynomial.X ^ (deg - n), by ring⟩
          rw [hmod_same, hacc_mod]
        · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
          have hlt : acc < 2 ^ deg := by
            apply lt_two_pow_of_testBit_false
            intro k hk
            by_cases hkd : k = deg
            · subst hkd; exact Bool.eq_false_iff.mpr hbit
            · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hdeg_eq ▸ hacc_lt)
                (Nat.pow_le_pow_right (by omega) (by omega)))
          exact ⟨hlt, hacc_mod⟩
  rcases hinv n le_rfl with ⟨hlt, hmod⟩
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at hlt
  set res := (List.range n).foldl stepFn a
  have hres_lt : (bitToPoly res).degree < (bitToPoly p).degree := by
    by_cases hr0 : bitToPoly res = 0
    · rw [hr0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hPne]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hPne, hPdeg]
      have hnd : (bitToPoly res).natDegree < n := by
        rw [Polynomial.natDegree_lt_iff_degree_lt hr0]
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro k hk
        rw [bitToPoly_coeff]
        have hf : res.testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hk))
        simp [hf]
      exact_mod_cast hnd
  have hres_eq : f2PolyModNat a p n = res := rfl
  rw [hres_eq, ← hmod, (Polynomial.mod_eq_self_iff hPne).mpr hres_lt]

/-- Fast pure-`Bool` basis-pair checker for `mkBilinearCircuit`: checks all `n × n` basis pairs `(e_i, e_j)`! -/
def checkBilinearCircuitMod (n m p : ℕ) (gates : Fin m → ℕ × ℕ) (outMasks : Fin n → ℕ) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      let target := f2PolyModNat (1 <<< (i.1 + j.1)) p n
      (List.finRange n).all fun k =>
        let got := (List.finRange m).foldl (fun acc g =>
          let (la, rb) := gates g
          xor acc ((outMasks k).testBit g.1 && la.testBit i.1 && rb.testBit j.1)) false
        got == target.testBit k.1

/-- Soundness of `mkBilinearCircuit` + `checkBilinearCircuitMod`: checking the `n²` basis pairs
proves `(mkBilinearCircuit n m gates outMasks).computes (gf2nMul (bitToPoly p) n)` for ALL `2^(2n)` inputs! -/
theorem mkBilinearCircuit_computes_of_check {n m p : ℕ} (hp : p >>> n = 1)
    (gates : Fin m → ℕ × ℕ) (outMasks : Fin n → ℕ)
    (hchk : checkBilinearCircuitMod n m p gates outMasks = true) :
    (mkBilinearCircuit n m gates outMasks).computes (gf2nMul (bitToPoly p) n) := by
  -- Helper: evaluate `buildProg` wires cleanly!
  have hprog_eval : ∀ (k : ℕ) (gs : Fin k → ℕ × ℕ) (x : Fin (n + n) → Bool),
      (∀ r : Fin (n + n), (mkBilinearCircuit.buildProg n k gs).evalWires x
          ⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩ = x r) ∧
      (∀ g : Fin k, boolToZ2 ((mkBilinearCircuit.buildProg n k gs).evalWires x ⟨(n + n) + g.1, by omega⟩) =
        (∑ i : Fin n, (if (gs g).1.testBit i.1 then boolToZ2 (x ⟨i.1, by omega⟩) else 0)) *
        (∑ j : Fin n, (if (gs g).2.testBit j.1 then boolToZ2 (x ⟨n + j.1, by omega⟩) else 0))) := by
    intro k
    induction k with
    | zero =>
        intro gs x
        refine ⟨fun r => rfl, fun g => g.elim0⟩
    | succ k ih =>
        intro gs x
        rcases ih (fun i => gs i.castSucc) x with ⟨hprim, hgate⟩
        refine ⟨fun r => ?_, fun g => ?_⟩
        · have hc : (⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right (n + n) (k + 1))⟩ : Fin ((n + n) + (k + 1))) =
              (⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right (n + n) k)⟩ : Fin ((n + n) + k)).castSucc := rfl
          rw [hc, mkBilinearCircuit.buildProg]
          simp only [MCProgram.evalWires, Fin.snoc_castSucc]
          exact hprim r
        · by_cases hgk : g.1 < k
          · have hc : (⟨(n + n) + g.1, by omega⟩ : Fin ((n + n) + (k + 1))) =
                (⟨(n + n) + g.1, by omega⟩ : Fin ((n + n) + k)).castSucc := rfl
            rw [hc, mkBilinearCircuit.buildProg]
            simp only [MCProgram.evalWires, Fin.snoc_castSucc]
            exact hgate ⟨g.1, hgk⟩
          · have hlast : (⟨(n + n) + g.1, by omega⟩ : Fin ((n + n) + (k + 1))) = Fin.last ((n + n) + k) := by
              apply Fin.ext; dsimp [Fin.last]; omega
            have hg_eq : g = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
            rw [hlast, hg_eq, mkBilinearCircuit.buildProg]
            simp only [MCProgram.evalWires, Fin.snoc, Fin.val_last, Nat.add_eq, lt_irrefl,
              ↓reduceDIte, cast_eq, boolToZ2_and]
            congr 1
            · unfold MCAffine.eval
              rw [foldl_xor_boolToZ2, show boolToZ2 false = 0 from rfl, zero_add, ← Fin.sum_univ_def]
              have hsplit : ∑ w : Fin ((n + n) + k),
                  boolToZ2 ((if w.1 < n then (gs (Fin.last k)).1.testBit w.1 else false) &&
                    (mkBilinearCircuit.buildProg n k (fun i => gs i.castSucc)).evalWires x w) =
                  ∑ i : Fin n, if (gs (Fin.last k)).1.testBit i.1 then boolToZ2 (x ⟨i.1, by omega⟩) else 0 := by
                rw [← Finset.sum_subset (s₁ := (Finset.univ : Finset (Fin n)).image
                    (fun i : Fin n => (⟨i.1, by omega⟩ : Fin ((n + n) + k)))) (Finset.subset_univ _)]
                · rw [Finset.sum_image (g := fun i : Fin n => (⟨i.1, by omega⟩ : Fin ((n + n) + k)))
                      (fun a _ b _ h => Fin.ext (by have h' : a.1 = b.1 := congrArg (Fin.val : Fin ((n + n) + k) → ℕ) h; exact h'))]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp only [i.isLt, ↓reduceIte, hprim ⟨i.1, by omega⟩]
                  cases (gs (Fin.last k)).1.testBit i.1 <;> simp [boolToZ2]
                · intro w _ hw
                  have hge : n ≤ w.1 := by
                    by_contra hlt; push Not at hlt
                    exact hw (Finset.mem_image.mpr ⟨⟨w.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                  simp [show ¬ w.1 < n by omega, boolToZ2]
              exact hsplit
            · unfold MCAffine.eval
              rw [foldl_xor_boolToZ2, show boolToZ2 false = 0 from rfl, zero_add, ← Fin.sum_univ_def]
              have hsplit : ∑ w : Fin ((n + n) + k),
                  boolToZ2 ((if n ≤ w.1 ∧ w.1 < n + n then (gs (Fin.last k)).2.testBit (w.1 - n) else false) &&
                    (mkBilinearCircuit.buildProg n k (fun i => gs i.castSucc)).evalWires x w) =
                  ∑ j : Fin n, if (gs (Fin.last k)).2.testBit j.1 then boolToZ2 (x ⟨n + j.1, by omega⟩) else 0 := by
                rw [← Finset.sum_subset (s₁ := (Finset.univ : Finset (Fin n)).image
                    (fun j : Fin n => (⟨n + j.1, by omega⟩ : Fin ((n + n) + k)))) (Finset.subset_univ _)]
                · rw [Finset.sum_image (g := fun j : Fin n => (⟨n + j.1, by omega⟩ : Fin ((n + n) + k)))
                      (fun a _ b _ h => Fin.ext (by have h' : n + a.1 = n + b.1 := congrArg Fin.val h; omega))]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  have hcond : n ≤ n + j.1 ∧ n + j.1 < n + n := ⟨by omega, by omega⟩
                  have hsub : n + j.1 - n = j.1 := by omega
                  simp only [hcond, and_self, ↓reduceIte, hsub, hprim ⟨n + j.1, by omega⟩]
                  cases (gs (Fin.last k)).2.testBit j.1 <;> simp [boolToZ2]
                · intro w _ hw
                  have hnot : ¬ (n ≤ w.1 ∧ w.1 < n + n) := by
                    intro hc
                    exact hw (Finset.mem_image.mpr ⟨⟨w.1 - n, by omega⟩, Finset.mem_univ _,
                      Fin.ext (by dsimp only; omega)⟩)
                  simp [hnot, boolToZ2]
              exact hsplit
  -- Extract basis-pair identity from `hchk`:
  unfold checkBilinearCircuitMod at hchk
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hchk
  intro x; funext k
  apply boolToZ2_injective
  -- Evaluate LHS (`(mkBilinearCircuit ...).eval x k`) as bilinear sum over `(i, j)`:
  have hLHS : boolToZ2 ((mkBilinearCircuit n m gates outMasks).eval x k) =
      ∑ i : Fin n, ∑ j : Fin n,
        (∑ g : Fin m, if (outMasks k).testBit g.1 ∧ (gates g).1.testBit i.1 ∧ (gates g).2.testBit j.1
            then (1 : ZMod 2) else 0) *
          (boolToZ2 (x ⟨i.1, by omega⟩) * boolToZ2 (x ⟨n + j.1, by omega⟩)) := by
    unfold MCCircuit.eval mkBilinearCircuit MCAffine.eval
    dsimp only
    rw [foldl_xor_boolToZ2, show boolToZ2 false = 0 from rfl, zero_add, ← Fin.sum_univ_def]
    have hsplit : ∑ w : Fin ((n + n) + m),
        boolToZ2 ((if n + n ≤ w.1 then (outMasks k).testBit (w.1 - (n + n)) else false) &&
          (mkBilinearCircuit.buildProg n m gates).evalWires x w) =
        ∑ g : Fin m, (if (outMasks k).testBit g.1 then (1 : ZMod 2) else 0) *
          boolToZ2 ((mkBilinearCircuit.buildProg n m gates).evalWires x ⟨(n + n) + g.1, by omega⟩) := by
      rw [← Finset.sum_subset (s₁ := (Finset.univ : Finset (Fin m)).image
          (fun g : Fin m => (⟨(n + n) + g.1, by omega⟩ : Fin ((n + n) + m)))) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))]
        refine Finset.sum_congr rfl fun g _ => ?_
        have hge : n + n ≤ (n + n) + g.1 := by omega
        have hsub : (n + n) + g.1 - (n + n) = g.1 := by omega
        simp only [hge, ↓reduceIte, hsub, boolToZ2_and]
        cases (outMasks k).testBit g.1 <;> simp [boolToZ2]
      · intro w _ hw
        have hnot : ¬ (n + n ≤ w.1) := by
          intro hge
          exact hw (Finset.mem_image.mpr ⟨⟨w.1 - (n + n), by omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp only; omega)⟩)
        simp [hnot, boolToZ2]
    rw [hsplit]
    have hgw := (hprog_eval m gates x).2
    simp_rw [hgw]
    have hexp : ∀ g : Fin m,
        (if (outMasks k).testBit g.1 then (1 : ZMod 2) else 0) *
          ((∑ i : Fin n, if (gates g).1.testBit i.1 then boolToZ2 (x ⟨i.1, by omega⟩) else 0) *
           (∑ j : Fin n, if (gates g).2.testBit j.1 then boolToZ2 (x ⟨n + j.1, by omega⟩) else 0)) =
        ∑ i : Fin n, ∑ j : Fin n,
          (if (outMasks k).testBit g.1 ∧ (gates g).1.testBit i.1 ∧ (gates g).2.testBit j.1
            then (1 : ZMod 2) else 0) *
            (boolToZ2 (x ⟨i.1, by omega⟩) * boolToZ2 (x ⟨n + j.1, by omega⟩)) := by
      intro g
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : (outMasks k).testBit g.1 <;>
      by_cases h2 : (gates g).1.testBit i.1 <;>
      by_cases h3 : (gates g).2.testBit j.1 <;> simp [h1, h2, h3]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  -- Evaluate RHS (`gf2nMul (bitToPoly p) n x k`) as bilinear sum over `(i, j)`:
  have hRHS : boolToZ2 (gf2nMul (bitToPoly p) n x k) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((Polynomial.X ^ (i.1 + j.1) % bitToPoly p).coeff k.1) *
          (boolToZ2 (x ⟨i.1, by omega⟩) * boolToZ2 (x ⟨n + j.1, by omega⟩)) := by
    unfold gf2nMul
    rw [boolToZ2_z2ToBool]
    have hmul_sum :
        (∑ i : Fin n, Polynomial.C (boolToZ2 (x ⟨i.1, by omega⟩)) * Polynomial.X ^ i.1) *
        (∑ j : Fin n, Polynomial.C (boolToZ2 (x ⟨n + j.1, by omega⟩)) * Polynomial.X ^ j.1) =
        ∑ i : Fin n, ∑ j : Fin n,
          Polynomial.C (boolToZ2 (x ⟨i.1, by omega⟩) * boolToZ2 (x ⟨n + j.1, by omega⟩)) *
            Polynomial.X ^ (i.1 + j.1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, pow_add]; ring
    rw [hmul_sum]
    have hmod_sum : ∀ {α : Type} [DecidableEq α] (S : Finset α) (f : α → Polynomial (ZMod 2)),
        (∑ a ∈ S, f a) % bitToPoly p = ∑ a ∈ S, (f a % bitToPoly p) := by
      intro α _ S f
      have hp_div : p / 2 ^ n = 1 := by rwa [Nat.shiftRight_eq_div_pow] at hp
      have hp_bit_n : p.testBit n = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hp_div]; decide
      have hPne : bitToPoly p ≠ 0 := fun h0 => by
        have hc := congrArg (fun q : Polynomial (ZMod 2) => q.coeff n) h0
        rw [bitToPoly_coeff, hp_bit_n] at hc; simp at hc
      have hadd_mod : ∀ (A B : Polynomial (ZMod 2)),
          (A + B) % bitToPoly p = (A % bitToPoly p + B % bitToPoly p) % bitToPoly p := by
        intro A B
        apply poly_mod_eq_of_dvd_sub hPne
        refine ⟨A / bitToPoly p + B / bitToPoly p, ?_⟩
        have hA := EuclideanDomain.div_add_mod A (bitToPoly p)
        have hB := EuclideanDomain.div_add_mod B (bitToPoly p)
        linear_combination -hA - hB
      have hdeg_sum_lt : ∀ (A B : Polynomial (ZMod 2)),
          A.degree < (bitToPoly p).degree → B.degree < (bitToPoly p).degree →
          (A + B) % bitToPoly p = A + B := fun A B hA hB =>
        (Polynomial.mod_eq_self_iff hPne).mpr (lt_of_le_of_lt (Polynomial.degree_add_le A B) (max_lt hA hB))
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ihs =>
          rw [Finset.sum_insert ha, hadd_mod, ihs, Finset.sum_insert ha]
          have h1 := Polynomial.degree_mod_lt (f a) hPne
          have h2 : (∑ b ∈ s, f b % bitToPoly p).degree < (bitToPoly p).degree := by
            rw [← ihs]; exact Polynomial.degree_mod_lt _ hPne
          exact hdeg_sum_lt _ _ h1 h2
    rw [hmod_sum (Finset.univ : Finset (Fin n))]
    simp_rw [hmod_sum (Finset.univ : Finset (Fin n))]
    rw [poly_sum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [poly_sum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases z2_eq_zero_or_one (boolToZ2 (x ⟨i.1, by omega⟩) * boolToZ2 (x ⟨n + j.1, by omega⟩)) with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hcij := hchk i j k
  -- Convert `hcij` (Bool foldl) to `ZMod 2` equality!
  have hgot_eq : boolToZ2 ((List.finRange m).foldl (fun acc g =>
      xor acc ((outMasks k).testBit g.1 && (gates g).1.testBit i.1 && (gates g).2.testBit j.1)) false) =
      ∑ g : Fin m, if (outMasks k).testBit g.1 ∧ (gates g).1.testBit i.1 ∧ (gates g).2.testBit j.1
        then (1 : ZMod 2) else 0 := by
    rw [foldl_xor_boolToZ2, show boolToZ2 false = 0 from rfl, zero_add, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun g _ => ?_
    cases (outMasks k).testBit g.1 <;> cases (gates g).1.testBit i.1 <;> cases (gates g).2.testBit j.1 <;> decide
  have htarg_eq : boolToZ2 ((f2PolyModNat (1 <<< (i.1 + j.1)) p n).testBit k.1) =
      (Polynomial.X ^ (i.1 + j.1) % bitToPoly p).coeff k.1 := by
    have hpow_bit : bitToPoly (1 <<< (i.1 + j.1)) = (Polynomial.X : Polynomial (ZMod 2)) ^ (i.1 + j.1) := by
      ext d; rw [bitToPoly_coeff, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, Polynomial.coeff_X_pow]
      by_cases h : i.1 + j.1 = d
      · subst h; simp
      · simp [h, Ne.symm h]
    have hlt2n : 1 <<< (i.1 + j.1) < 2 ^ (2 * n) := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    have hmod := f2PolyModNat_spec hp (1 <<< (i.1 + j.1)) hlt2n
    rw [hpow_bit] at hmod
    have hc := congrArg (fun f : Polynomial (ZMod 2) => f.coeff k.1) hmod
    rw [bitToPoly_coeff] at hc
    rw [← hc]
    cases (f2PolyModNat (1 <<< (i.1 + j.1)) p n).testBit k.1 <;> decide
  rw [← hgot_eq, hcij, htarg_eq]

/-- **EXACT `MC(GF(2^2)) = 3` (`mc_gf2_2_le_3` & `mc_gf2_2_eq_3`)!** -/
theorem mc_gf2_2_le_3 :
    ∃ C : MCCircuit (2 + 2) 2, C.mcSize = 3 ∧ C.computes (gf2nMul polyGF4 2) := by
  let gates : Fin 3 → ℕ × ℕ := ![(1, 1), (2, 2), (3, 3)]
  let outMasks : Fin 2 → ℕ := ![3, 5]
  refine ⟨mkBilinearCircuit 2 3 gates outMasks, rfl, ?_⟩
  rw [← bitToPoly_7_eq]
  exact mkBilinearCircuit_computes_of_check (by decide) gates outMasks (by decide)

theorem mc_gf2_2_eq_3 :
    (∀ C : MCCircuit (2 + 2) 2, C.computes (gf2nMul polyGF4 2) → 3 ≤ C.mcSize) ∧
    (∃ C : MCCircuit (2 + 2) 2, C.mcSize = 3 ∧ C.computes (gf2nMul polyGF4 2)) :=
  ⟨fun C hC => mc_gf2nMul_ge_two_n_sub_1 (by omega) polyGF4_irreducible.1 polyGF4_irreducible.2 C hC,
   mc_gf2_2_le_3⟩

/-- **EXACT UNRESTRICTED `MC(GF(2^3)) = 6` (`mc_gf2_3_le_6` & `mc_gf2_3_eq_6`, BEATING `2n - 1 = 5`!)** -/
theorem mc_gf2_3_le_6 :
    ∃ C : MCCircuit (3 + 3) 3, C.mcSize = 6 ∧ C.computes (gf2nMul polyGF8 3) := by
  let gates : Fin 6 → ℕ × ℕ := ![(1, 1), (2, 2), (4, 4), (3, 3), (5, 5), (6, 6)]
  let outMasks : Fin 3 → ℕ := ![39, 41, 19]
  refine ⟨mkBilinearCircuit 3 6 gates outMasks, rfl, ?_⟩
  rw [← bitToPoly_11_eq]
  exact mkBilinearCircuit_computes_of_check (by decide) gates outMasks (by decide)

theorem mc_gf2_3_eq_6 :
    (∀ C : MCCircuit (3 + 3) 3, C.computes (gf2nMul polyGF8 3) → 6 ≤ C.mcSize) ∧
    (∃ C : MCCircuit (3 + 3) 3, C.mcSize = 6 ∧ C.computes (gf2nMul polyGF8 3)) :=
  ⟨fun C hC => mc_gf2nMul_ge_two_n_of_le_nine (by omega) (by omega)
      polyGF8_irreducible.1 polyGF8_irreducible.2 C hC,
   mc_gf2_3_le_6⟩

/-- **UNRESTRICTED `8 ≤ MC(GF(2^4)) ≤ 9` (`mc_gf2_4_ge_8` & `mc_gf2_4_le_9`, BEATING `2n - 1 = 7`!)** -/
theorem mc_gf2_4_ge_8 (C : MCCircuit (4 + 4) 4) (hC : C.computes (gf2nMul polyGF16 4)) :
    8 ≤ C.mcSize :=
  mc_gf2nMul_ge_two_n_of_le_nine (by omega) (by omega)
    polyGF16_irreducible.1 polyGF16_irreducible.2 C hC

theorem mc_gf2_4_le_9 :
    ∃ C : MCCircuit (4 + 4) 4, C.mcSize = 9 ∧ C.computes (gf2nMul polyGF16 4) := by
  let gates : Fin 9 → ℕ × ℕ :=
    ![(1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (12, 12), (5, 5), (10, 10), (15, 15)]
  let outMasks : Fin 4 → ℕ := ![155, 165, 99, 495]
  refine ⟨mkBilinearCircuit 4 9 gates outMasks, rfl, ?_⟩
  rw [← bitToPoly_19_eq]
  exact mkBilinearCircuit_computes_of_check (by decide) gates outMasks (by decide)

/-- **UNRESTRICTED `16 ≤ MC(AES GF(2^8)) ≤ 24` (`mc_aes_gf2_8_ge_16` & `mc_aes_gf2_8_le_24`, BEATING `2n - 1 = 15`!)** -/
theorem mc_aes_gf2_8_ge_16 (C : MCCircuit (8 + 8) 8) (hC : C.computes (gf2nMul polyAES 8)) :
    16 ≤ C.mcSize :=
  mc_gf2nMul_ge_two_n_of_le_nine (by omega) (by omega)
    polyAES_irreducible.1 polyAES_irreducible.2 C hC

theorem mc_aes_gf2_8_le_24 :
    ∃ C : MCCircuit (8 + 8) 8, C.mcSize = 24 ∧ C.computes (gf2nMul polyAES 8) := by
  let gates : Fin 24 → ℕ × ℕ :=
    ![(49, 49), (240, 240), (193, 193), (239, 239), (80, 80), (191, 191),
      (13, 13), (230, 230), (235, 235), (43, 43), (166, 166), (141, 141),
      (248, 248), (224, 224), (24, 24), (65, 65), (252, 252), (189, 189),
      (62, 62), (184, 184), (134, 134), (127, 127), (68, 68), (59, 59)]
  let outMasks : Fin 8 → ℕ :=
    ![22406, 1007664, 14254134, 10677061, 995565, 12806656, 1739779, 10670427]
  refine ⟨mkBilinearCircuit 8 24 gates outMasks, rfl, ?_⟩
  rw [← bitToPoly_283_eq]
  exact mkBilinearCircuit_computes_of_check (by decide) gates outMasks (by decide)

/-- Concrete unrestricted crypto floors for `GCM GF(2^{128})`, `NIST B-233`, and `NIST B-283`! -/
theorem mc_gcm_gf2_128_ge_255
    (C : MCCircuit (128 + 128) 128) (hC : C.computes (gf2nGaloisMul 128 (by omega))) :
    255 ≤ C.mcSize :=
  mc_fieldMulBool_ge_two_n_sub_1 (by omega) (galoisFieldBasis 128 (by omega)) C hC

theorem mc_nist_b233_ge_465
    (C : MCCircuit (233 + 233) 233) (hC : C.computes (gf2nGaloisMul 233 (by omega))) :
    465 ≤ C.mcSize :=
  mc_fieldMulBool_ge_two_n_sub_1 (by omega) (galoisFieldBasis 233 (by omega)) C hC

theorem mc_nist_b283_ge_565
    (C : MCCircuit (283 + 283) 283) (hC : C.computes (gf2nGaloisMul 283 (by omega))) :
    565 ≤ C.mcSize :=
  mc_fieldMulBool_ge_two_n_sub_1 (by omega) (galoisFieldBasis 283 (by omega)) C hC

/-! ## Section 3 — Track 2: Arbitrary-Depth Non-Bilinear `deg ≤ 2` Coding Floors (Plotkin, Griesmer, EB `3.280 n`, MRRW1 `3.522 n`, & Pure-`ℕ` Radial Delsarte Engine) -/

/-! ### 3.1 Zero-Short-Codeword Exact `[m, n, d_min ≥ n]` Binary Linear Code Extraction -/

/-- Helper: `altRank` of a `ZMod 2`-linear combination of `m` rank-`≤ 2` bilinear forms is bounded by `2 * hammingWeight c`. -/
lemma altRank_linear_comb_le_two_weight {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {m : ℕ}
    (G : Fin m → (E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2))
    (hG : ∀ i : Fin m, altRank (G i) ≤ 2) (c : Fin m → ZMod 2) :
    altRank (∑ i : Fin m, c i • G i) ≤ 2 * hammingWeight c := by
  classical
  have hS : ∀ (S : Finset (Fin m)),
      altRank (∑ i ∈ S, c i • G i) ≤ 2 * (S.filter fun i => c i ≠ 0).card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        have h0 : altRank (0 : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) = 0 := (altRank_eq_zero_iff _).mpr rfl
        simpa using h0
    | @insert k s hk ihs =>
        rw [Finset.sum_insert hk, Finset.filter_insert]
        have hadd := altRank_add_le (c k • G k) (∑ i ∈ s, c i • G i)
        rcases z2_eq_zero_or_one (c k) with h0 | h1
        · simp only [h0, zero_smul, zero_add, ne_eq, not_true_eq_false, ↓reduceIte]
          exact ihs
        · have hne : c k ≠ 0 := by rw [h1]; decide
          split_ifs
          rw [Finset.card_insert_of_notMem (fun h => hk (Finset.mem_filter.mp h).1)]
          rw [h1, one_smul] at hadd ⊢
          have hk2 := hG k
          omega
  exact hS Finset.univ

/-- Helper: Polar value of a finite sum of `ZMod 2`-scaled functions splits linearly. -/
lemma polarVal_finset_sum_smul {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    {α : Type*} [DecidableEq α] (S : Finset α) (c : α → ZMod 2) (g : α → F2Fun E) (x y : E) :
    polarVal (∑ i ∈ S, c i • g i) x y = ∑ i ∈ S, c i * polarVal (g i) x y := by
  induction S using Finset.induction_on with
  | empty => simp [polarVal]
  | @insert k s hk ihs =>
      rw [Finset.sum_insert hk, polarVal_add, ihs, Finset.sum_insert hk]
      congr 1
      rcases z2_eq_zero_or_one (c k) with h0 | h1
      · simp [h0, polarVal]
      · simp [h1]

/-- **Track 2 Exact Linear Code Extraction (`fieldMulBool_deg2_to_linear_code`):**
For EVERY `n ≥ 1`, EVERY degree-`n` field extension `K / 𝔽₂` with basis `b`, and EVERY
arbitrary-depth non-bilinear `deg ≤ 2` circuit `C` computing `fieldMulBool b`, there exists a
binary linear code `C_code ≤ (Fin C.mcSize → ZMod 2)` with:
- **`Module.finrank (ZMod 2) C_code = n`**, and
- **`∀ v ∈ C_code, v ≠ 0 → n ≤ hammingWeight v`** (EXACT `[m, n, d_min ≥ n]` code with ZERO short codewords!)! -/
theorem fieldMulBool_deg2_to_linear_code {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (hn : 1 ≤ n) (b : Module.Basis (Fin n) (ZMod 2) K)
    (C : MCCircuit (n + n) n) (hC : C.computes (fieldMulBool b)) (hdeg2 : IsDeg2Program C.prog) :
    ∃ C_code : Submodule (ZMod 2) (Fin C.mcSize → ZMod 2),
      Module.finrank (ZMod 2) C_code = n ∧
      (∀ v ∈ C_code, v ≠ 0 → n ≤ hammingWeight v) := by
  classical
  have : FiniteDimensional (ZMod 2) K := Module.Finite.of_basis b
  have : Finite K := Module.finite_of_finite (ZMod 2)
  let _ : Fintype K := Fintype.ofFinite K
  have hKdim : Module.finrank (ZMod 2) K = n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hdeg3 : C.prog.deg3GateCount = 0 := MCProgram.deg3GateCount_eq_zero_of_isDeg2 hdeg2
  rcases mcProgram_rk2_deg3_decomposition C.prog with ⟨qRaw, hqRaw, hrkRaw, hDeg3, hwires⟩
  have hcast_eq : C.mcSize - C.prog.deg3GateCount = C.mcSize := by omega
  let q : Fin C.mcSize → F2Fun (Fin (n + n) → ZMod 2) := fun g => qRaw (Fin.cast hcast_eq.symm g)
  have hq : ∀ g : Fin C.mcSize, IsQuad (q g) := fun g => hqRaw (Fin.cast hcast_eq.symm g)
  have hrk : ∀ g : Fin C.mcSize, quadRank (hq g) ≤ 2 := fun g => hrkRaw (Fin.cast hcast_eq.symm g)
  have hspan_deg3_bot : Submodule.span (ZMod 2) (Set.range hDeg3) = ⊥ := by
    rw [eq_bot_iff, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hi := i.isLt
    omega
  have hrange_eq : Set.range qRaw = Set.range q := by
    ext f; constructor
    · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hcast_eq i, by simp [q]⟩
    · rintro ⟨g, rfl⟩; exact ⟨Fin.cast hcast_eq.symm g, rfl⟩
  let W_raw : Submodule (ZMod 2) (F2Fun (Fin (n + n) → ZMod 2)) :=
    (affineSubspace (Fin (n + n) → ZMod 2)) ⊔ Submodule.span (ZMod 2) (Set.range q)
  have hwires' : ∀ i : Fin ((n + n) + C.mcSize),
      (fun x : Fin (n + n) → ZMod 2 => boolToZ2 (C.prog.evalWires (fun j => z2ToBool (x j)) i)) ∈ W_raw := by
    intro i
    have hi := hwires i
    rw [hspan_deg3_bot, sup_bot_eq, hrange_eq] at hi
    exact hi
  let e := fieldInputEquiv b
  let gK : Fin C.mcSize → F2Fun (K × K) := fun i => pullAff 0 e.toLinearMap (q i)
  have hgK : ∀ i : Fin C.mcSize, IsQuad (gK i) := fun i => pullAff_isQuad 0 e.toLinearMap (hq i)
  let G : Fin C.mcSize → (K × K →ₗ[ZMod 2] K × K →ₗ[ZMod 2] ZMod 2) := fun i => polarForm (hgK i)
  have hGrk : ∀ i : Fin C.mcSize, altRank (G i) ≤ 2 := fun i => by
    have h1 : altRank (G i) ≤ quadRank (hq i) := by
      have hpol : G i = pullBilin e.toLinearMap (polarForm (hq i)) := by
        apply LinearMap.ext; intro u; apply LinearMap.ext; intro v
        exact pullAff_polarVal 0 e.toLinearMap (hq i) u v
      rw [hpol]
      exact altRank_pullBilin_le e.toLinearMap (polarForm (hq i))
    exact le_trans h1 (hrk i)
  -- Every `fieldMulQuad lam` lies in `affineSubspace (K × K) ⊔ span (range gK)`:
  have hQ_mem : ∀ lam : K →ₗ[ZMod 2] ZMod 2,
      fieldMulQuad lam ∈ (affineSubspace (K × K)) ⊔ Submodule.span (ZMod 2) (Set.range gK) := by
    have hAW : ambientSubspace (fieldMulBool b) ≤ W_raw := by
      apply sup_le le_sup_left
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      dsimp only
      have hEq : (fun x : Fin (n + n) → ZMod 2 => boolToZ2 (fieldMulBool b (fun i => z2ToBool (x i)) j)) =
          (fun x => boolToZ2 ((C.outputs j).eval (C.prog.evalWires (fun i => z2ToBool (x i))))) := by
        funext x; exact congrArg boolToZ2 (congrFun (hC (fun i => z2ToBool (x i))) j).symm
      rw [hEq]
      exact mcAffine_eval_mem le_sup_left C.prog.evalWires hwires' (C.outputs j)
    intro lam
    have hmem0 : fieldMulQuad lam ∈ (ambientSubspace (fieldMulBool b)).map (pullAff 0 e.toLinearMap) := by
      rw [ambientSubspace_fieldMulBool_map_eq b]
      exact Submodule.mem_sup_right ⟨lam, rfl⟩
    have hmem1 := Submodule.map_mono hAW hmem0
    rw [Submodule.map_sup, Submodule.map_span] at hmem1
    have hle : (affineSubspace (Fin (n + n) → ZMod 2)).map (pullAff 0 e.toLinearMap) ⊔
        Submodule.span (ZMod 2) (pullAff 0 e.toLinearMap '' Set.range q) ≤
        affineSubspace (K × K) ⊔ Submodule.span (ZMod 2) (Set.range gK) := by
      apply sup_le
      · rintro _ ⟨f, hf, rfl⟩; exact Submodule.mem_sup_left (pullAff_mem_affine 0 e.toLinearMap hf)
      · rw [Submodule.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
    exact hle hmem1
  -- Extract coefficient vector `c : Fin C.mcSize → ZMod 2` for each `lam`:
  have hex_rep : ∀ lam : K →ₗ[ZMod 2] ZMod 2,
      ∃ c : Fin C.mcSize → ZMod 2,
        polarForm (fieldMulQuad_isQuad lam) = ∑ i : Fin C.mcSize, c i • G i := by
    intro lam
    rcases Submodule.mem_sup.mp (hQ_mem lam) with ⟨a, ha, qf, hqSpan, hEq⟩
    let ev : (Fin C.mcSize → ZMod 2) →ₗ[ZMod 2] F2Fun (K × K) :=
      { toFun := fun c => ∑ i : Fin C.mcSize, c i • gK i
        map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c => by simp [Finset.smul_sum, smul_smul] }
    have hrg : Submodule.span (ZMod 2) (Set.range gK) ≤ LinearMap.range ev := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      change ∑ j : Fin C.mcSize, (Pi.single i (1 : ZMod 2) : Fin C.mcSize → ZMod 2) j • gK j = gK i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rcases hrg hqSpan with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    change polarVal (fieldMulQuad lam) x y = (∑ i : Fin C.mcSize, c i • G i) x y
    rw [← hEq, ← hc, polarVal_add, polarVal_zero_of_mem_affine ha x y, zero_add]
    change polarVal (∑ i : Fin C.mcSize, c i • gK i) x y = _
    rw [polarVal_finset_sum_smul]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, G, polarForm,
      LinearMap.coe_mk, AddHom.coe_mk]
  let bDual : Module.Basis (Fin n) (ZMod 2) (K →ₗ[ZMod 2] ZMod 2) := b.dualBasis
  let ψ : (K →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (Fin C.mcSize → ZMod 2) :=
    bDual.constr (ZMod 2) (fun j => (hex_rep (bDual j)).choose)
  have hψ_rep : ∀ lam : K →ₗ[ZMod 2] ZMod 2,
      polarForm (fieldMulQuad_isQuad lam) = ∑ i : Fin C.mcSize, (ψ lam i) • G i := by
    intro lam
    have hlam_eq : lam = ∑ j : Fin n, (bDual.repr lam j) • bDual j := (bDual.sum_repr lam).symm
    have hB_lin : ∀ l₁ l₂ : K →ₗ[ZMod 2] ZMod 2,
        polarForm (fieldMulQuad_isQuad (l₁ + l₂)) =
        polarForm (fieldMulQuad_isQuad l₁) + polarForm (fieldMulQuad_isQuad l₂) := by
      intro l₁ l₂; apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
      change polarVal (fieldMulQuad (l₁ + l₂)) x y =
        polarVal (fieldMulQuad l₁) x y + polarVal (fieldMulQuad l₂) x y
      have : fieldMulQuad (l₁ + l₂) = fieldMulQuad l₁ + fieldMulQuad l₂ := by
        funext z; simp [fieldMulQuad]
      rw [this, polarVal_add]
    have hB_smul : ∀ (r : ZMod 2) (l : K →ₗ[ZMod 2] ZMod 2),
        polarForm (fieldMulQuad_isQuad (r • l)) = r • polarForm (fieldMulQuad_isQuad l) := by
      intro r l; rcases z2_eq_zero_or_one r with rfl | rfl
      · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
        simp [polarForm, polarVal, fieldMulQuad]
      · simp
    have hB_sum : ∀ (S : Finset (Fin n)) (f : Fin n → ZMod 2),
        polarForm (fieldMulQuad_isQuad (∑ j ∈ S, f j • bDual j)) =
        ∑ j ∈ S, f j • polarForm (fieldMulQuad_isQuad (bDual j)) := by
      intro S f
      induction S using Finset.induction_on with
      | empty =>
          apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
          simp [polarForm, polarVal, fieldMulQuad]
      | @insert k s hk ihs => rw [Finset.sum_insert hk, hB_lin, hB_smul, ihs, Finset.sum_insert hk]
    conv_lhs => rw [hlam_eq]
    rw [hB_sum Finset.univ (fun j => bDual.repr lam j)]
    have hstep : ∀ j : Fin n,
        polarForm (fieldMulQuad_isQuad (bDual j)) = ∑ i : Fin C.mcSize, (ψ (bDual j) i) • G i := fun j => by
      have hcon : ψ (bDual j) = (hex_rep (bDual j)).choose := bDual.constr_basis _ _ j
      rw [hcon]; exact (hex_rep (bDual j)).choose_spec
    simp_rw [hstep, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    conv_rhs => rw [hlam_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
  have hdist : ∀ lam : K →ₗ[ZMod 2] ZMod 2, lam ≠ 0 → n ≤ hammingWeight (ψ lam) := by
    intro lam hlam
    have h2n := fieldMulQuad_quadRank_eq_two_n hKdim hlam
    unfold quadRank at h2n
    rw [hψ_rep lam] at h2n
    have hle := altRank_linear_comb_le_two_weight G hGrk (ψ lam)
    omega
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro lam h0
    by_contra hne
    have hge := hdist lam hne
    rw [h0] at hge
    have hw0 : hammingWeight (0 : Fin C.mcSize → ZMod 2) = 0 := by unfold hammingWeight; simp
    omega
  refine ⟨LinearMap.range ψ, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj, Subspace.dual_finrank_eq, hKdim]
  · rintro _ ⟨lam, rfl⟩ hvne
    have hlam : lam ≠ 0 := fun h0 => hvne (by rw [h0, map_zero])
    exact hdist lam hlam

theorem gf2nMul_deg2_to_linear_code {P : Polynomial (ZMod 2)} {n : ℕ}
    (hn : 1 ≤ n) (hP : Irreducible P) (hdeg : P.natDegree = n)
    (C : MCCircuit (n + n) n) (hC : C.computes (gf2nMul P n)) (hdeg2 : IsDeg2Program C.prog) :
    ∃ C_code : Submodule (ZMod 2) (Fin C.mcSize → ZMod 2),
      Module.finrank (ZMod 2) C_code = n ∧
      (∀ v ∈ C_code, v ≠ 0 → n ≤ hammingWeight v) := by
  have : Fact (Irreducible P) := ⟨hP⟩
  let _ : Field (AdjoinRoot P) := AdjoinRoot.instField
  rcases gf2nMul_eq_fieldMulBool hP hdeg with ⟨b, hb⟩
  rw [hb] at hC
  exact fieldMulBool_deg2_to_linear_code hn b C hC hdeg2

/-! ### 3.2 Elementary Plotkin & Griesmer Bounds + Exact Legendre-Popcount Formula (`3n - ⌈log₂ n⌉ - 2`) -/

/-- **Elementary Plotkin Bound (`plotkin_bound_linear_code`):**
For ANY binary linear code `C ≤ (Fin m → ZMod 2)` of dimension `k` and minimum distance `d`:
**`(2 ^ k - 1) * d ≤ 2 ^ (k - 1) * m`** (for `k ≥ 1`: summing Hamming weights over all `2^k` codewords,
every non-identically-zero coordinate is `1` on exactly `2^(k - 1)` codewords)! -/
theorem plotkin_bound_linear_code {m k d : ℕ} (hk : 1 ≤ k)
    (C : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hdim : Module.finrank (ZMod 2) C = k)
    (hd : ∀ v ∈ C, v ≠ 0 → d ≤ hammingWeight v) :
    (2 ^ k - 1) * d ≤ 2 ^ (k - 1) * m := by
  classical
  let Cset : Finset (Fin m → ZMod 2) := Finset.univ.filter fun v => v ∈ C
  have hCcard : Cset.card = 2 ^ k := by
    have h1 := card_filter_subspace_eq_pow_finrank C
    rwa [hdim] at h1
  -- Lower bound on total Hamming weight `∑ v ∈ Cset, hammingWeight v`:
  have hLB : (2 ^ k - 1) * d ≤ ∑ v ∈ Cset, hammingWeight v := by
    have h0mem : (0 : Fin m → ZMod 2) ∈ Cset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.zero_mem⟩
    have hwt0 : hammingWeight (0 : Fin m → ZMod 2) = 0 := by unfold hammingWeight; simp
    rw [← Finset.add_sum_erase _ _ h0mem, hwt0, zero_add]
    have hcard_er : (Cset.erase 0).card = 2 ^ k - 1 := by
      rw [Finset.card_erase_of_mem h0mem, hCcard]
    calc (2 ^ k - 1) * d = ∑ _v ∈ Cset.erase 0, d := by rw [Finset.sum_const, smul_eq_mul, hcard_er]
      _ ≤ ∑ v ∈ Cset.erase 0, hammingWeight v := by
          refine Finset.sum_le_sum fun v hv => hd v (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
            (Finset.mem_erase.mp hv).1
  -- Upper bound: swap sums and bound each coordinate count `|{v ∈ C | v i ≠ 0}| ≤ 2^(k - 1)`!
  have hUB : ∑ v ∈ Cset, hammingWeight v ≤ 2 ^ (k - 1) * m := by
    have hswap : ∑ v ∈ Cset, hammingWeight v =
        ∑ i : Fin m, (Cset.filter fun v => v i ≠ 0).card := by
      have h1 : ∀ v : Fin m → ZMod 2, hammingWeight v = ∑ i : Fin m, if v i ≠ 0 then 1 else 0 := fun v => by
        unfold hammingWeight; rw [Finset.card_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_filter]
    rw [hswap]
    calc ∑ i : Fin m, (Cset.filter fun v => v i ≠ 0).card
        ≤ ∑ _i : Fin m, 2 ^ (k - 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hall0 : ∀ v ∈ C, v i = 0
          · have hempty : (Cset.filter fun v => v i ≠ 0) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro v hv
              exact not_not.mpr (hall0 v (Finset.mem_filter.mp hv).2)
            rw [hempty, Finset.card_empty]; exact Nat.zero_le _
          · push Not at hall0
            rcases hall0 with ⟨v₀, hv₀C, hv₀i⟩
            -- Bijection `v ↦ v + v₀` between `{v ∈ C | v i = 0}` and `{v ∈ C | v i ≠ 0}`!
            have hbij : (Cset.filter fun v => v i ≠ 0).card = (Cset.filter fun v => v i = 0).card := by
              refine Finset.card_bij (fun v _ => v + v₀) ?_ ?_ ?_
              · intro v hv
                have hvC := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
                have hvi := (Finset.mem_filter.mp hv).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.add_mem hvC hv₀C⟩, ?_⟩
                rcases z2_eq_zero_or_one (v i) with h0 | h1
                · exact absurd h0 hvi
                · rcases z2_eq_zero_or_one (v₀ i) with h0' | h1'
                  · exact absurd h0' hv₀i
                  · simp [h1, h1']
              · intro v₁ _ v₂ _ h
                have := congrArg (fun u => u + v₀) h
                simpa [add_assoc, mod_z2_add_self] using this
              · intro w hw
                have hwC := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
                have hwi := (Finset.mem_filter.mp hw).2
                refine ⟨w + v₀, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.add_mem hwC hv₀C⟩, ?_⟩, ?_⟩
                · simp [hwi, hv₀i]
                · rw [add_assoc, mod_z2_add_self, add_zero]
            have hpart := Finset.card_filter_add_card_filter_not (s := Cset) (p := fun v : Fin m → ZMod 2 => v i = 0)
            have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
            rw [← hbij, hCcard, h2k] at hpart
            change (Cset.filter fun v => v i ≠ 0).card + (Cset.filter fun v => v i ≠ 0).card = 2 * 2 ^ (k - 1) at hpart
            omega
      _ = 2 ^ (k - 1) * m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  exact le_trans hLB hUB

/-- **Griesmer Sum `g(k, d) = ∑_{i=0}^{k-1} ⌈d / 2^i⌉` (`griesmerSum`).** -/
def griesmerSum (k d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (d + 2 ^ i - 1) / 2 ^ i

lemma ceil_div_two_pow_succ (d i : ℕ) :
    ((d + 1) / 2 + 2 ^ i - 1) / 2 ^ i = (d + 2 ^ (i + 1) - 1) / 2 ^ (i + 1) := by
  cases d with
  | zero =>
      have hpos1 : 0 < 2 ^ i := Nat.pow_pos (by omega)
      have hpos2 : 0 < 2 ^ (i + 1) := Nat.pow_pos (by omega)
      have h1 : (2 ^ i - 1) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : (2 ^ (i + 1) - 1) / 2 ^ (i + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simpa using h1.trans h2.symm
  | succ d' =>
      have hpos1 : 0 < 2 ^ i := Nat.pow_pos (by omega)
      have hpos2 : 0 < 2 ^ (i + 1) := Nat.pow_pos (by omega)
      have hL : (d' + 1 + 1) / 2 + 2 ^ i - 1 = d' / 2 + 2 ^ i := by omega
      have hR : d' + 1 + 2 ^ (i + 1) - 1 = d' + 2 ^ (i + 1) := by omega
      rw [hL, hR, Nat.add_div_right _ hpos1, Nat.add_div_right _ hpos2, pow_succ',
          Nat.div_div_eq_div_mul]

lemma griesmerSum_succ (k d : ℕ) :
    griesmerSum (k + 1) d = d + griesmerSum k ((d + 1) / 2) := by
  unfold griesmerSum
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.add_sub_cancel, Nat.div_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => (ceil_div_two_pow_succ d i).symm

/-- **Elementary Griesmer Bound (`griesmer_bound`):**
Every binary linear `[m, k, d]` code (`k ≥ 0`, `d ≥ 1` or `k = 0`) satisfies **`griesmerSum k d ≤ m`**!
Proved cleanly by residual-code induction on `k` using a minimum-weight nonzero codeword `c₀ ∈ C`! -/
theorem griesmer_bound : ∀ (k : ℕ) {m d : ℕ} (C : Submodule (ZMod 2) (Fin m → ZMod 2)),
    Module.finrank (ZMod 2) C = k →
    (∀ v ∈ C, v ≠ 0 → d ≤ hammingWeight v) →
    griesmerSum k d ≤ m := by
  intro k
  induction k with
  | zero => intro m d C _ _; unfold griesmerSum; simp
  | succ k ih =>
      intro m d C hdim hd
      classical
      rw [griesmerSum_succ]
      by_cases hd0 : d = 0
      · subst hd0
        have hz : griesmerSum k 0 = 0 := by
          unfold griesmerSum
          refine Finset.sum_eq_zero fun i _ => Nat.div_eq_of_lt (by have := Nat.pow_pos (a := 2) (n := i) (by omega); omega)
        simp [hz]
      -- Pick a minimum-weight nonzero codeword `c₀ ∈ C`:
      let Cnz : Finset (Fin m → ZMod 2) := Finset.univ.filter fun v => v ∈ C ∧ v ≠ 0
      have hCne : C ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hdim; omega
      have hCnz_ne : Cnz.Nonempty := by
        rcases Submodule.exists_mem_ne_zero_of_ne_bot hCne with ⟨v, hvC, hv0⟩
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvC, hv0⟩⟩
      rcases Finset.exists_min_image Cnz hammingWeight hCnz_ne with ⟨c₀, hc₀_mem, hc₀_min⟩
      have hc₀C : c₀ ∈ C := (Finset.mem_filter.mp hc₀_mem).2.1
      have hc₀ne : c₀ ≠ 0 := (Finset.mem_filter.mp hc₀_mem).2.2
      set w := hammingWeight c₀
      have hdw : d ≤ w := hd c₀ hc₀C hc₀ne
      have hwm : w ≤ m := by
        unfold w hammingWeight
        calc (Finset.univ.filter fun i : Fin m => c₀ i ≠ 0).card ≤ (Finset.univ : Finset (Fin m)).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = m := by simp
      -- Define residual coordinate set `S := {i : Fin m | c₀ i = 0}` (`|S| = m - w`):
      let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m => c₀ i = 0
      have hScard : S.card = m - w := by
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
          (p := fun i : Fin m => c₀ i = 0)
        simp only [Finset.card_univ, Fintype.card_fin] at hpart
        change S.card + w = m at hpart
        omega
      let eS : ↥S ≃ Fin (m - w) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])
      let π : ↥C →ₗ[ZMod 2] (Fin (m - w) → ZMod 2) :=
        { toFun := fun v j => v.1 (eS.symm j).1
          map_add' := fun _ _ => by ext j; rfl
          map_smul' := fun _ _ => by ext j; rfl }
      -- Show `ker π = span {⟨c₀, hc₀C⟩}` (dim 1!), because any `v ∈ ker π \ {0, c₀}` yields `v + c₀` of weight `< w`!
      have hker_eq : LinearMap.ker π = Submodule.span (ZMod 2) ({⟨c₀, hc₀C⟩} : Set ↥C) := by
        apply le_antisymm
        · intro v hvKer
          by_cases hv0 : v.1 = 0
          · have : v = 0 := Subtype.ext hv0; rw [this]; exact Submodule.zero_mem _
          · by_cases hvc : v.1 = c₀
            · have : v = ⟨c₀, hc₀C⟩ := Subtype.ext hvc
              rw [this]; exact Submodule.subset_span (Set.mem_singleton _)
            · exfalso
              have hadd_ne : v.1 + c₀ ≠ 0 := by
                intro h0; apply hvc
                calc v.1 = (v.1 + c₀) + c₀ := by rw [add_assoc, mod_z2_add_self, add_zero]
                  _ = c₀ := by rw [h0, zero_add]
              have hv_supp : ∀ i : Fin m, c₀ i = 0 → v.1 i = 0 := by
                intro i hi
                have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
                have h0 := congrFun (LinearMap.mem_ker.mp hvKer) (eS ⟨i, hiS⟩)
                simpa [π] using h0
              have hlt_w : hammingWeight (v.1 + c₀) < w := by
                have hsub : (Finset.univ.filter fun i : Fin m => (v.1 + c₀) i ≠ 0) ⊂
                    (Finset.univ.filter fun i : Fin m => c₀ i ≠ 0) := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨fun i hi => ?_, fun hEq => ?_⟩
                  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                    intro hc0; apply hi; simp [hv_supp i hc0, hc0]
                  · -- If equal supports, then `v.1 i = 0` for all `i`, contradicting `hv0`!
                    apply hv0; funext i
                    by_cases hci : c₀ i = 0
                    · exact hv_supp i hci
                    · have hmem : i ∈ Finset.univ.filter (fun j : Fin m => (v.1 + c₀) j ≠ 0) := by
                        rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
                      have hne := (Finset.mem_filter.mp hmem).2
                      rcases z2_eq_zero_or_one (v.1 i) with h0 | h1
                      · exact h0
                      · rcases z2_eq_zero_or_one (c₀ i) with h0' | h1'
                        · exact absurd h0' hci
                        · exfalso; apply hne; simp [h1, h1']
                exact Finset.card_lt_card hsub
              have hge_w := hc₀_min (v.1 + c₀)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.add_mem v.2 hc₀C, hadd_ne⟩)
              omega
        · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
          ext j
          have hjS := (eS.symm j).2
          exact (Finset.mem_filter.mp hjS).2
      have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker π) = 1 := by
        rw [hker_eq, finrank_span_singleton (fun h => hc₀ne (congrArg Subtype.val h))]
      have hrg_dim : Module.finrank (ZMod 2) (LinearMap.range π) = k := by
        have hrk := LinearMap.finrank_range_add_finrank_ker π
        rw [hker_dim, hdim] at hrk; omega
      -- Minimum distance of `range π` is `≥ (d + 1) / 2`!
      have hrg_dist : ∀ u ∈ LinearMap.range π, u ≠ 0 → (d + 1) / 2 ≤ hammingWeight u := by
        rintro _ ⟨v, rfl⟩ hne
        have hv0 : v.1 ≠ 0 := fun h0 => hne (by have : v = 0 := Subtype.ext h0; rw [this, map_zero])
        have hvc : v.1 + c₀ ≠ 0 := by
          intro h0; apply hne
          have hv_eq : v.1 = c₀ := by
            calc v.1 = (v.1 + c₀) + c₀ := by rw [add_assoc, mod_z2_add_self, add_zero]
              _ = c₀ := by rw [h0, zero_add]
          have hv_mem : v ∈ LinearMap.ker π := by
            rw [hker_eq]
            have : v = ⟨c₀, hc₀C⟩ := Subtype.ext hv_eq
            rw [this]; exact Submodule.subset_span (Set.mem_singleton _)
          exact LinearMap.mem_ker.mp hv_mem
        have hw1 : w ≤ hammingWeight v.1 := hc₀_min v.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, hv0⟩)
        have hw2 : w ≤ hammingWeight (v.1 + c₀) := hc₀_min (v.1 + c₀)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.add_mem v.2 hc₀C, hvc⟩)
        -- Exact coordinatewise identity: `wt(v) + wt(v + c₀) = w + 2 * wt(π v)`!
        have hcoord : hammingWeight v.1 + hammingWeight (v.1 + c₀) = w + 2 * hammingWeight (π v) := by
          have hwt_π : hammingWeight (π v) = (S.filter fun i => v.1 i ≠ 0).card := by
            unfold hammingWeight
            refine Finset.card_bij (fun j _ => (eS.symm j).1) ?_ ?_ ?_
            · intro j hj
              exact Finset.mem_filter.mpr ⟨(eS.symm j).2, (Finset.mem_filter.mp hj).2⟩
            · intro j₁ _ j₂ _ h
              exact eS.symm.injective (Subtype.ext h)
            · intro i hi
              refine ⟨eS ⟨i, (Finset.mem_filter.mp hi).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · simpa [π] using (Finset.mem_filter.mp hi).2
              · simp
          rw [hwt_π]
          have hsum_all : ∀ f : Fin m → ℕ, ∑ i : Fin m, f i =
              ∑ i ∈ S, f i + ∑ i ∈ Finset.univ.filter (fun i : Fin m => c₀ i ≠ 0), f i := by
            intro f
            rw [← Finset.sum_union]
            · congr 1; ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, S]
              exact em (c₀ i = 0)
            · rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
          have hLHS : hammingWeight v.1 + hammingWeight (v.1 + c₀) =
              ∑ i : Fin m, ((if v.1 i ≠ 0 then 1 else 0) + (if (v.1 + c₀) i ≠ 0 then 1 else 0)) := by
            unfold hammingWeight
            rw [Finset.card_filter, Finset.card_filter, Finset.sum_add_distrib]
          rw [hLHS, hsum_all]
          have hSsum : ∑ i ∈ S, ((if v.1 i ≠ 0 then 1 else 0) + (if (v.1 + c₀) i ≠ 0 then 1 else 0)) =
              2 * (S.filter fun i => v.1 i ≠ 0).card := by
            have hterm : ∀ i ∈ S,
                (if v.1 i ≠ 0 then 1 else 0) + (if (v.1 + c₀) i ≠ 0 then 1 else 0) =
                2 * (if v.1 i ≠ 0 then 1 else 0) := by
              intro i hi
              have hci : c₀ i = 0 := (Finset.mem_filter.mp hi).2
              by_cases hv : v.1 i = 0 <;> simp [hci, hv]
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.card_filter]
          have hCsum : ∑ i ∈ Finset.univ.filter (fun i : Fin m => c₀ i ≠ 0),
                ((if v.1 i ≠ 0 then 1 else 0) + (if (v.1 + c₀) i ≠ 0 then 1 else 0)) = w := by
            have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin m => c₀ i ≠ 0),
                (if v.1 i ≠ 0 then 1 else 0) + (if (v.1 + c₀) i ≠ 0 then 1 else 0) = 1 := by
              intro i hi
              have hci : c₀ i ≠ 0 := (Finset.mem_filter.mp hi).2
              rcases z2_eq_zero_or_one (c₀ i) with h0 | h1
              · exact absurd h0 hci
              · rcases z2_eq_zero_or_one (v.1 i) with hv0' | hv1'
                · simp [h1, hv0']
                · simp [h1, hv1']
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]; rfl
          rw [hSsum, hCsum, add_comm]
        omega
      have hIH := ih (LinearMap.range π) hrg_dim hrg_dist
      omega

/-- Binary popcount (`s_2(x)` = number of 1-bits of `x`). -/
def natPopcount (x : ℕ) : ℕ :=
  if h : x = 0 then 0 else x % 2 + natPopcount (x / 2)
termination_by x
decreasing_by omega

lemma natPopcount_zero : natPopcount 0 = 0 := by rw [natPopcount]; simp

lemma natPopcount_pos {x : ℕ} (hx : x ≠ 0) : natPopcount x = x % 2 + natPopcount (x / 2) := by
  conv_lhs => rw [natPopcount]
  simp [hx]

/-- **Exact Legendre-Popcount Identity (`legendre_floor_sum_eq`):**
For every `k, x : ℕ` with `x < 2 ^ k`:
**`∑_{i < k} ⌊x / 2^i⌋ + natPopcount x = 2 * x`**! -/
lemma legendre_floor_sum_eq : ∀ (k x : ℕ), x < 2 ^ k →
    (∑ i ∈ Finset.range k, x / 2 ^ i) + natPopcount x = 2 * x := by
  intro k
  induction k with
  | zero =>
      intro x hx
      have hx0 : x = 0 := by simp at hx; omega
      subst hx0; simp [natPopcount_zero]
  | succ k ih =>
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; simp [natPopcount_zero]
      · rw [Finset.sum_range_succ', pow_zero, Nat.div_one, natPopcount_pos hx0]
        have hhalf_lt : x / 2 < 2 ^ k := by rw [pow_succ'] at hx; omega
        have hih := ih (x / 2) hhalf_lt
        have hshift : ∑ i ∈ Finset.range k, x / 2 ^ (i + 1) = ∑ i ∈ Finset.range k, (x / 2) / 2 ^ i := by
          refine Finset.sum_congr rfl fun i _ => by rw [pow_succ', Nat.div_div_eq_div_mul]
        rw [hshift]; omega

/-- **Exact Griesmer-Popcount Identity (`griesmer_sum_eq`):**
For EVERY `k ≥ 1` and `1 ≤ d` with `d - 1 < 2 ^ k` (in particular for ALL `1 ≤ d ≤ k`):
**`griesmerSum k d + natPopcount (d - 1) = k + 2 * (d - 1)`**! -/
theorem griesmer_sum_eq {k d : ℕ} (hd : 1 ≤ d) (hlt : d - 1 < 2 ^ k) :
    griesmerSum k d + natPopcount (d - 1) = k + 2 * (d - 1) := by
  have h1 : griesmerSum k d = k + ∑ i ∈ Finset.range k, (d - 1) / 2 ^ i := by
    unfold griesmerSum
    have hterm : ∀ i ∈ Finset.range k, (d + 2 ^ i - 1) / 2 ^ i = 1 + (d - 1) / 2 ^ i := fun i _ => by
      have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
      have hEq : d + 2 ^ i - 1 = (d - 1) + 2 ^ i := by omega
      rw [hEq, Nat.add_div_right _ hpos, add_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rw [h1]
  have hleg := legendre_floor_sum_eq k (d - 1) hlt
  omega

lemma natPopcount_le_clog : ∀ (x : ℕ), natPopcount x ≤ Nat.clog 2 (x + 1) := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
      by_cases hx0 : x = 0
      · subst hx0; simp [natPopcount_zero]
      · rw [natPopcount_pos hx0]
        have hlt : x / 2 < x := by omega
        have hih := ih (x / 2) hlt
        have hclog : Nat.clog 2 (x / 2 + 1) + 1 ≤ Nat.clog 2 (x + 1) := by
          have h1 : 1 < x + 1 := by omega
          rw [Nat.clog_of_one_lt (by omega : 1 < 2) h1]
          have hmono : x / 2 + 1 ≤ (x + 1 + 2 - 1) / 2 := by omega
          have := Nat.clog_mono_right 2 hmono
          omega
        omega

/-- **Track 2 Griesmer Floor (`fieldMulBool_deg2_griesmer_floor` & `fieldMulBool_deg2_griesmer_linear`):**
For EVERY `n ≥ 1`, EVERY degree-`n` field extension `K / 𝔽₂`, and EVERY arbitrary-depth non-bilinear
`deg ≤ 2` circuit `C` computing `fieldMulBool b`:
- **`griesmerSum n n ≤ C.mcSize`**, and
- **`3 * n ≤ C.mcSize + Nat.clog 2 n + 2`** (`MC_{deg ≤ 2}(GF2nMul_n) ≥ 3 n - ⌈log₂ n⌉ - 2`!)! -/
theorem fieldMulBool_deg2_griesmer_floor {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (hn : 1 ≤ n) (b : Module.Basis (Fin n) (ZMod 2) K)
    (C : MCCircuit (n + n) n) (hC : C.computes (fieldMulBool b)) (hdeg2 : IsDeg2Program C.prog) :
    griesmerSum n n ≤ C.mcSize := by
  rcases fieldMulBool_deg2_to_linear_code hn b C hC hdeg2 with ⟨C_code, hdim, hd⟩
  exact griesmer_bound n C_code hdim hd

theorem fieldMulBool_deg2_griesmer_linear {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (hn : 1 ≤ n) (b : Module.Basis (Fin n) (ZMod 2) K)
    (C : MCCircuit (n + n) n) (hC : C.computes (fieldMulBool b)) (hdeg2 : IsDeg2Program C.prog) :
    3 * n ≤ C.mcSize + Nat.clog 2 n + 2 := by
  have hg := fieldMulBool_deg2_griesmer_floor hn b C hC hdeg2
  have hlt : n - 1 < 2 ^ n := lt_of_lt_of_le (by omega) (Nat.le_of_lt (Nat.lt_two_pow_self))
  have hsum := griesmer_sum_eq (k := n) (d := n) hn hlt
  have hpop := natPopcount_le_clog (n - 1)
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub] at hpop
  omega

theorem gf2nMul_deg2_griesmer_linear {P : Polynomial (ZMod 2)} {n : ℕ}
    (hn : 1 ≤ n) (hP : Irreducible P) (hdeg : P.natDegree = n)
    (C : MCCircuit (n + n) n) (hC : C.computes (gf2nMul P n)) (hdeg2 : IsDeg2Program C.prog) :
    3 * n ≤ C.mcSize + Nat.clog 2 n + 2 := by
  have : Fact (Irreducible P) := ⟨hP⟩
  let _ : Field (AdjoinRoot P) := AdjoinRoot.instField
  rcases gf2nMul_eq_fieldMulBool hP hdeg with ⟨b, hb⟩
  rw [hb] at hC
  exact fieldMulBool_deg2_griesmer_linear hn b C hC hdeg2

/-! ### 3.3 Elias–Bassalygo `3.280 n` All-`n` Floor (`82 * n ≤ 25 * m + O(log m)`) -/

/-- Binomial mode inequality for `(3 + 13)^m = 16^m`: `C(m, i) * 3^i * 13^(m - i)` is maximized at `w = (3 * m + 3) / 16`! -/
lemma choose_mul_3_13_le_mode (m i : ℕ) (hi : i ≤ m) :
    m.choose i * 3 ^ i * 13 ^ (m - i) ≤
      m.choose ((3 * m + 3) / 16) * 3 ^ ((3 * m + 3) / 16) * 13 ^ (m - (3 * m + 3) / 16) := by
  let w := (3 * m + 3) / 16
  let f : ℕ → ℕ := fun j => m.choose j * 3 ^ j * 13 ^ (m - j)
  have hstep_up : ∀ j : ℕ, j < w → f j ≤ f (j + 1) := by
    intro j hj
    have hjm : j < m := by omega
    have hcho := Nat.choose_succ_right_eq m j
    have h1 : 13 * (j + 1) ≤ 3 * (m - j) := by omega
    have hsub : m - j = (m - (j + 1)) + 1 := by omega
    have hmul : (j + 1) * f j ≤ (j + 1) * f (j + 1) := by
      dsimp only [f]
      calc (j + 1) * (m.choose j * 3 ^ j * 13 ^ (m - j))
          = (13 * (j + 1)) * (m.choose j * 3 ^ j * 13 ^ (m - (j + 1))) := by
              rw [hsub, pow_succ]; ring
        _ ≤ (3 * (m - j)) * (m.choose j * 3 ^ j * 13 ^ (m - (j + 1))) := Nat.mul_le_mul_right _ h1
        _ = (m.choose j * (m - j)) * (3 ^ (j + 1) * 13 ^ (m - (j + 1))) := by rw [pow_succ]; ring
        _ = (m.choose (j + 1) * (j + 1)) * (3 ^ (j + 1) * 13 ^ (m - (j + 1))) := by rw [← hcho]
        _ = (j + 1) * (m.choose (j + 1) * 3 ^ (j + 1) * 13 ^ (m - (j + 1))) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos j)
  have hstep_dn : ∀ j : ℕ, w ≤ j → j < m → f (j + 1) ≤ f j := by
    intro j hj hjm
    have hcho := Nat.choose_succ_right_eq m j
    have h1 : 3 * (m - j) ≤ 13 * (j + 1) := by omega
    have hsub : m - j = (m - (j + 1)) + 1 := by omega
    have hmul : (j + 1) * f (j + 1) ≤ (j + 1) * f j := by
      dsimp only [f]
      calc (j + 1) * (m.choose (j + 1) * 3 ^ (j + 1) * 13 ^ (m - (j + 1)))
          = (m.choose (j + 1) * (j + 1)) * (3 ^ (j + 1) * 13 ^ (m - (j + 1))) := by ring
        _ = (m.choose j * (m - j)) * (3 ^ (j + 1) * 13 ^ (m - (j + 1))) := by rw [hcho]
        _ = (3 * (m - j)) * (m.choose j * 3 ^ j * 13 ^ (m - (j + 1))) := by rw [pow_succ]; ring
        _ ≤ (13 * (j + 1)) * (m.choose j * 3 ^ j * 13 ^ (m - (j + 1))) := Nat.mul_le_mul_right _ h1
        _ = (j + 1) * (m.choose j * 3 ^ j * 13 ^ (m - j)) := by rw [hsub, pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos j)
  by_cases hiw : i ≤ w
  · have hchain : ∀ d : ℕ, i + d ≤ w → f i ≤ f (i + d) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ihd =>
          intro hd'
          exact le_trans (ihd (by omega)) (hstep_up (i + d) (by omega))
    have := hchain (w - i) (by omega)
    rwa [Nat.add_sub_cancel' hiw] at this
  · have hchain : ∀ d : ℕ, w + d ≤ m → f (w + d) ≤ f w := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ihd =>
          intro hd'
          exact le_trans (hstep_dn (w + d) (by omega) (by omega)) (ihd (by omega))
    have hwi : w ≤ i := by omega
    have := hchain (i - w) (by omega)
    rwa [Nat.add_sub_cancel' hwi] at this

lemma pow_16_le_mode (m : ℕ) :
    16 ^ m ≤ (m + 1) * m.choose ((3 * m + 3) / 16) * 3 ^ ((3 * m + 3) / 16) * 13 ^ (m - (3 * m + 3) / 16) := by
  have hbin : 16 ^ m = ∑ i ∈ Finset.range (m + 1), m.choose i * 3 ^ i * 13 ^ (m - i) := by
    have h1 := add_pow (3 : ℕ) 13 m
    have h16 : (3 : ℕ) + 13 = 16 := by norm_num
    rw [h16] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => by simp only [Nat.cast_id]; ring
  rw [hbin]
  calc ∑ i ∈ Finset.range (m + 1), m.choose i * 3 ^ i * 13 ^ (m - i)
      ≤ ∑ _i ∈ Finset.range (m + 1),
          m.choose ((3 * m + 3) / 16) * 3 ^ ((3 * m + 3) / 16) * 13 ^ (m - (3 * m + 3) / 16) :=
        Finset.sum_le_sum fun i hi => choose_mul_3_13_le_mode m i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ = (m + 1) * m.choose ((3 * m + 3) / 16) * 3 ^ ((3 * m + 3) / 16) * 13 ^ (m - (3 * m + 3) / 16) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-- **Track 2 All-`n` Elias–Bassalygo `3.280 n` Floor (`fieldMulBool_deg2_elias_bassalygo_linear`):**
For EVERY `n ≥ 1`, EVERY degree-`n` field extension `K / 𝔽₂` with basis `b`, and EVERY arbitrary-depth
non-bilinear `deg ≤ 2` circuit `C` computing `fieldMulBool b`:
**`82 * n ≤ 25 * C.mcSize + 246 * Nat.clog 2 (C.mcSize + 1) + 257`** (`≥ 3.2800 n - O(log n)`)! -/
theorem fieldMulBool_deg2_elias_bassalygo_linear {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (hn : 1 ≤ n) (b : Module.Basis (Fin n) (ZMod 2) K)
    (C : MCCircuit (n + n) n) (hC : C.computes (fieldMulBool b)) (hdeg2 : IsDeg2Program C.prog) :
    82 * n ≤ 25 * C.mcSize + 246 * Nat.clog 2 (C.mcSize + 1) + 257 := by
  let m := C.mcSize
  let L := Nat.clog 2 (m + 1)
  by_cases htriv : 82 * n ≤ 25 * m + 246 * L + 257
  · exact htriv
  push Not at htriv
  rcases fieldMulBool_deg2_to_linear_code hn b C hC hdeg2 with ⟨C_code, hdim, hd⟩
  have hnm : n ≤ m := by
    have := Submodule.finrank_le C_code
    simp only [Module.finrank_fin_fun] at this
    omega
  have hm5 : 5 ≤ m := by omega
  let w := (3 * m + 3) / 16
  have hw_le : w ≤ m := by omega
  have hjohnson : 2 * w * (m - w) < m * n := by
    have hq : 256 * w * (m - w) ≤ 39 * m * m + 30 * m := by
      let k := (3 * m + 3) - 16 * w
      have hk1 : 3 * m + 3 = 16 * w + k := by omega
      have hk2 : 16 * (m - w) = (13 * m - 3) + k := by omega
      have hle : 16 * w ≤ 13 * m - 3 := by omega
      have h1 : (16 * w) * (16 * (m - w)) ≤ (3 * m + 3) * (13 * m - 3) := by nlinarith
      have h2 : (16 * w) * (16 * (m - w)) = 256 * w * (m - w) := by ring
      have hsub : (13 * m - 3) + 3 = 13 * m := by omega
      have h3 : (3 * m + 3) * (13 * m - 3) ≤ 39 * m * m + 30 * m := by nlinarith
      omega
    nlinarith
  have hEB := elias_bassalygo_johnson_floor C_code hd hw_le hjohnson
  rw [hdim] at hEB
  have hmode := pow_16_le_mode m
  -- Combine `16^m * 2^n ≤ (m + 1) * m * n * 2^m * 3^w * 13^(m - w)`!
  have hbase : 8 ^ m * 2 ^ n ≤ (m + 1) * m * n * 3 ^ w * 13 ^ (m - w) := by
    have hmul : 16 ^ m * 2 ^ n ≤ (m + 1) * m * n * 2 ^ m * 3 ^ w * 13 ^ (m - w) := by
      calc 16 ^ m * 2 ^ n
          ≤ ((m + 1) * m.choose w * 3 ^ w * 13 ^ (m - w)) * 2 ^ n := Nat.mul_le_mul_right _ hmode
        _ = (m + 1) * (2 ^ n * m.choose w) * 3 ^ w * 13 ^ (m - w) := by ring
        _ ≤ (m + 1) * (m * n * 2 ^ m) * 3 ^ w * 13 ^ (m - w) := by gcongr
        _ = (m + 1) * m * n * 2 ^ m * 3 ^ w * 13 ^ (m - w) := by ring
    have h16 : 16 ^ m = 2 ^ m * 8 ^ m := by rw [← mul_pow]; norm_num
    rw [h16, mul_assoc] at hmul
    have hmul' : 2 ^ m * (8 ^ m * 2 ^ n) ≤ 2 ^ m * ((m + 1) * m * n * 3 ^ w * 13 ^ (m - w)) := by
      calc 2 ^ m * (8 ^ m * 2 ^ n) ≤ (m + 1) * m * n * 2 ^ m * 3 ^ w * 13 ^ (m - w) := hmul
        _ = 2 ^ m * ((m + 1) * m * n * 3 ^ w * 13 ^ (m - w)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul' (Nat.pow_pos (by omega : 0 < 2))
  -- Raise to 16th power and bound polynomial `(m+1)*m*n ≤ 2^(3*L)` and `3^(16w)*13^(16(m-w)) ≤ 2^50 * (3^3 * 13^13)^m`!
  have hL : m + 1 ≤ 2 ^ L := Nat.le_pow_clog (by omega) (m + 1)
  have hpoly : (m + 1) * m * n ≤ 2 ^ (3 * L) := by
    have h1 : m ≤ 2 ^ L := le_trans (Nat.le_succ m) hL
    have h2 : n ≤ 2 ^ L := le_trans hnm h1
    calc (m + 1) * m * n ≤ 2 ^ L * 2 ^ L * 2 ^ L := by gcongr
      _ = 2 ^ (3 * L) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have h16_pow : 2 ^ (48 * m + 16 * n) ≤ 2 ^ (48 * L + 50) * (3 ^ 3 * 13 ^ 13) ^ m := by
    have hp16 := Nat.pow_le_pow_left hbase 16
    have hL1 : (8 ^ m * 2 ^ n) ^ 16 = 2 ^ (48 * m + 16 * n) := by
      have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [h8, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    have hw_ub : 16 * w ≤ 3 * m + 3 := by omega
    have hmw_ub : 16 * (m - w) ≤ 13 * m + 12 := by omega
    have h3_13_const : 3 ^ 3 * 13 ^ 12 ≤ 2 ^ 50 := by norm_num
    have h313 : (3 ^ w * 13 ^ (m - w)) ^ 16 ≤ 2 ^ 50 * (3 ^ 3 * 13 ^ 13) ^ m := by
      calc (3 ^ w * 13 ^ (m - w)) ^ 16
          = 3 ^ (16 * w) * 13 ^ (16 * (m - w)) := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm w 16, mul_comm (m - w) 16]
        _ ≤ 3 ^ (3 * m + 3) * 13 ^ (13 * m + 12) := by gcongr
        _ = (3 ^ 3 * 13 ^ 12) * (3 ^ (3 * m) * 13 ^ (13 * m)) := by rw [pow_add, pow_add]; ring
        _ = (3 ^ 3 * 13 ^ 12) * (3 ^ 3 * 13 ^ 13) ^ m := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ 2 ^ 50 * (3 ^ 3 * 13 ^ 13) ^ m := Nat.mul_le_mul_right _ h3_13_const
    have hpoly16 : ((m + 1) * m * n) ^ 16 ≤ 2 ^ (48 * L) := by
      calc ((m + 1) * m * n) ^ 16 ≤ (2 ^ (3 * L)) ^ 16 := Nat.pow_le_pow_left hpoly 16
        _ = 2 ^ (48 * L) := by rw [← pow_mul]; congr 1; ring
    calc 2 ^ (48 * m + 16 * n) = (8 ^ m * 2 ^ n) ^ 16 := hL1.symm
      _ ≤ ((m + 1) * m * n * 3 ^ w * 13 ^ (m - w)) ^ 16 := hp16
      _ = ((m + 1) * m * n) ^ 16 * (3 ^ w * 13 ^ (m - w)) ^ 16 := by rw [mul_assoc ((m + 1) * m * n), mul_pow]
      _ ≤ 2 ^ (48 * L) * (2 ^ 50 * (3 ^ 3 * 13 ^ 13) ^ m) := by gcongr
      _ = 2 ^ (48 * L + 50) * (3 ^ 3 * 13 ^ 13) ^ m := by rw [← mul_assoc, ← pow_add]
  -- Raise to 41st power using exact integer certificate `(3^3 * 13^13)^41 ≤ 2^(48*41 + 200)`!
  have hcert : (3 ^ 3 * 13 ^ 13) ^ 41 ≤ 2 ^ (48 * 41 + 200) := by
    rw [show 48 * 41 + 200 = 1084 + 1084 from rfl, pow_add]; norm_num
  have h41 := Nat.pow_le_pow_left h16_pow 41
  have hfinal_pow : 2 ^ (41 * (48 * m + 16 * n)) ≤ 2 ^ (41 * (48 * L + 50) + (48 * 41 + 200) * m) := by
    calc 2 ^ (41 * (48 * m + 16 * n))
        = (2 ^ (48 * m + 16 * n)) ^ 41 := by rw [← pow_mul, mul_comm]
      _ ≤ (2 ^ (48 * L + 50) * (3 ^ 3 * 13 ^ 13) ^ m) ^ 41 := h41
      _ = 2 ^ (41 * (48 * L + 50)) * ((3 ^ 3 * 13 ^ 13) ^ 41) ^ m := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (48 * L + 50) 41, mul_comm m 41]
      _ ≤ 2 ^ (41 * (48 * L + 50)) * (2 ^ (48 * 41 + 200)) ^ m := by gcongr
      _ = 2 ^ (41 * (48 * L + 50) + (48 * 41 + 200) * m) := by rw [← pow_mul, ← pow_add]
  have hexp := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hfinal_pow
  omega

theorem gf2nMul_deg2_elias_bassalygo_linear {P : Polynomial (ZMod 2)} {n : ℕ}
    (hn : 1 ≤ n) (hP : Irreducible P) (hdeg : P.natDegree = n)
    (C : MCCircuit (n + n) n) (hC : C.computes (gf2nMul P n)) (hdeg2 : IsDeg2Program C.prog) :
    82 * n ≤ 25 * C.mcSize + 246 * Nat.clog 2 (C.mcSize + 1) + 257 := by
  have : Fact (Irreducible P) := ⟨hP⟩
  let _ : Field (AdjoinRoot P) := AdjoinRoot.instField
  rcases gf2nMul_eq_fieldMulBool hP hdeg with ⟨b, hb⟩
  rw [hb] at hC
  exact fieldMulBool_deg2_elias_bassalygo_linear hn b C hC hdeg2

/-! ### 3.4 Zero-Spectral MRRW1 `3.522 n` Arbitrary-Depth Non-Bilinear `deg ≤ 2` Floor (Matching Bshouty–Kaminski!) -/

/-- Exact integer MRRW1 entropy certificate (`p = 3, q = 58, 427 = 7 * 61`): `61^427 ≤ 2^121 * 3^21 * 58^406`! -/
lemma pow_61_427_le : 61 ^ 427 ≤ 2 ^ 121 * 3 ^ 21 * 58 ^ 406 := by norm_num

lemma ten6_mul_succ_le_two_pow : ∀ k : ℕ, 30 ≤ k → 10 ^ 6 * (k + 1) ≤ 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hk' : 30 ≤ k
      · have := ih hk'
        rw [pow_succ]; omega
      · have hk30' : k = 29 := by omega
        subst hk30'; norm_num

/-- **Track 2 Headline — Zero-Spectral MRRW1 `3.522 n` Floor (`fieldMulBool_deg2_mrrw1_floor`):**
Completely elementary, zero-spectral-theory proof that every arbitrary-depth non-bilinear `deg ≤ 2`
circuit computing ANY degree-`n` finite-field multiplication `fieldMulBool b` satisfies
**`1761 * n ≤ 500 * C.mcSize`** (i.e. **`MC_{deg ≤ 2}(GF2nMul_n) ≥ 3.522 n`**, matching and beating
Bshouty–Kaminski's bilinear `3.52 n` for arbitrary-depth non-bilinear `deg ≤ 2` circuits!) for all
sufficiently large `n`! -/
theorem fieldMulBool_deg2_mrrw1_floor :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ {K : Type} [Field K] [Algebra (ZMod 2) K]
      (b : Module.Basis (Fin n) (ZMod 2) K)
      (C : MCCircuit (n + n) n), C.computes (fieldMulBool b) → IsDeg2Program C.prog →
      1761 * n ≤ 500 * C.mcSize := by
  classical
  refine ⟨10 ^ 10, fun n hn K _ _ b C hC hdeg2 => ?_⟩
  let m := C.mcSize
  by_cases hbig : 1761 * n ≤ 500 * m
  · exact hbig
  push Not at hbig
  rcases fieldMulBool_deg2_to_linear_code (by omega : 1 ≤ n) b C hC hdeg2 with ⟨C_code, hdim, hd⟩
  have hm_ge : n ≤ m := by
    have := Submodule.finrank_le C_code
    simp only [Module.finrank_fin_fun] at this
    omega
  -- Parameters: `t = 3 * m / 61`, `L = 20000`, `α = 73 / 321`, `μ = (1411 / 6527) * m`:
  let t := 3 * m / 61
  let L := 20000
  have htL : L < t := by omega
  have htm : 2 * t ≤ m := by omega
  let α : ℚ := 73 / 321
  let μ : ℚ := (1411 / 6527 : ℚ) * (m : ℚ)
  let lam : ℚ := ((2 : ℚ) - 2 / (L : ℚ)) * μ
  have hμ1 : μ * α ≤ ((t - L : ℕ) : ℚ) := by
    have ht_ge : 3 * (m : ℚ) - 60 ≤ 61 * (t : ℚ) := by
      have hN : 3 * m ≤ 61 * t + 60 := by omega
      have hQ : 3 * (m : ℚ) ≤ 61 * (t : ℚ) + 60 := by exact_mod_cast hN
      linarith
    have hsub : ((t - L : ℕ) : ℚ) = (t : ℚ) - (L : ℚ) := Nat.cast_sub (by omega)
    rw [hsub]
    have hm_big : (10 ^ 10 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : 10 ^ 10 ≤ m)
    dsimp only [μ, α, L]
    linarith
  have hμ2 : μ ≤ ((m - t : ℕ) : ℚ) * α := by
    have hmt : ((m - t : ℕ) : ℚ) = (m : ℚ) - (t : ℚ) := Nat.cast_sub (by omega)
    have ht_le : 61 * (t : ℚ) ≤ 3 * (m : ℚ) := by exact_mod_cast (by omega : 61 * t ≤ 3 * m)
    rw [hmt]; dsimp only [μ, α]; linarith
  have hlam_gap : (1 : ℚ) ≤ lam - ((m : ℚ) - 2 * (n : ℚ)) := by
    have hn_ge : 500 * (m : ℚ) ≤ 1761 * (n : ℚ) := by exact_mod_cast (by omega : 500 * m ≤ 1761 * n)
    have hm_big : (10 ^ 10 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : 10 ^ 10 ≤ m)
    dsimp only [lam, μ, L]
    linarith
  have hf_ne : ∃ x : Fin m → ZMod 2, quadShellFn m t L α x ≠ 0 := by
    let x₀ : Fin m → ZMod 2 := fun i => if i.1 < t then 1 else 0
    have hwt_x₀ : hammingWeight x₀ = t := by
      unfold hammingWeight
      have hEq : (Finset.univ.filter fun i : Fin m => x₀ i ≠ 0) =
          Finset.univ.filter fun i : Fin m => i.1 < t := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, x₀]
        split_ifs with hi <;> simp [hi]
      rw [hEq]
      have hbij : (Finset.univ.filter fun i : Fin m => i.1 < t).card = (Finset.range t).card := by
        refine Finset.card_bij (fun i _ => i.1)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    refine ⟨x₀, ?_⟩
    unfold quadShellFn; rw [hwt_x₀]
    have hcond : t - L < t ∧ t ≤ t := ⟨by omega, le_rfl⟩
    simp only [hcond, and_self, ↓reduceIte]
    have hj : t - (t - L) = L := by omega
    rw [hj]
    have hpos1 : (0 : ℚ) < α ^ t := pow_pos (by norm_num [α]) t
    have hpos2 : (0 : ℚ) < ((L * (L + 1 - L) : ℕ) : ℚ) := by norm_num [L]
    exact ne_of_gt (mul_pos hpos1 hpos2)
  have hMRRW := mrrw1_subeigenfunction_bound C_code hd (quadShellFn m t L α)
    (fun x => by
      unfold quadShellFn; dsimp only; split_ifs
      · exact mul_nonneg (pow_nonneg (by norm_num [α]) _) (Nat.cast_nonneg _)
      · exact le_rfl)
    (fun x hx => by
      unfold quadShellFn; dsimp only
      have hnot : ¬ (t - L < hammingWeight x ∧ hammingWeight x ≤ t) := fun h => not_lt.mpr h.2 hx
      simp only [hnot, ↓reduceIte])
    hf_ne lam
    (quadShellFn_subeigenfunction (by omega) htL (by omega) (by norm_num [α]) μ hμ1 hμ2 (by positivity))
    (by linarith)
  rw [hdim] at hMRRW
  have hcard_Q : (2 ^ n : ℚ) ≤
      (2 * (n : ℚ)) * ((Finset.univ.filter fun x : Fin m → ZMod 2 => hammingWeight x ≤ t).card : ℚ) := by
    have h1 : (2 ^ n : ℚ) * 1 ≤ (2 ^ n : ℚ) * (lam - ((m : ℚ) - 2 * (n : ℚ))) :=
      mul_le_mul_of_nonneg_left hlam_gap (by positivity)
    linarith
  have hcard_N : 2 ^ n ≤
      2 * n * (Finset.univ.filter fun x : Fin m → ZMod 2 => hammingWeight x ≤ t).card := by
    exact_mod_cast hcard_Q
  -- Combine with `|B(0, t)| * 3^t * 58^(m - t) ≤ (t + 1) * 61^m`!
  have hball := card_hammingBall_mul_pow_le (m := m) (t := t) (p := 3) (q := 58) htm
  have hineq : 2 ^ n * 3 ^ t * 58 ^ (m - t) ≤ 2 * n * (t + 1) * 61 ^ m := by
    calc 2 ^ n * 3 ^ t * 58 ^ (m - t)
        ≤ (2 * n * (Finset.univ.filter fun x : Fin m → ZMod 2 => hammingWeight x ≤ t).card) *
            3 ^ t * 58 ^ (m - t) := by gcongr
      _ = 2 * n * ((Finset.univ.filter fun x : Fin m → ZMod 2 => hammingWeight x ≤ t).card *
            3 ^ t * 58 ^ (m - t)) := by ring
      _ ≤ 2 * n * ((t + 1) * (3 + 58) ^ m) := Nat.mul_le_mul_left _ hball
      _ = 2 * n * (t + 1) * 61 ^ m := by norm_num; ring
  -- Raise to 427th power (`427 = 7 * 61`): `3^(21*m) * 58^(406*m) ≤ 3^(427*t) * 58^(427*(m - t))` (exact, zero loss!)!
  have h427 := Nat.pow_le_pow_left hineq 427
  have h358_le : 3 ^ (21 * m) * 58 ^ (406 * m) ≤ 3 ^ (427 * t) * 58 ^ (427 * (m - t)) := by
    let s := 21 * m - 427 * t
    have h1 : 21 * m = 427 * t + s := by omega
    have h2 : 427 * (m - t) = 406 * m + s := by omega
    rw [h1, h2, pow_add, pow_add]
    calc 3 ^ (427 * t) * 3 ^ s * 58 ^ (406 * m)
        ≤ 3 ^ (427 * t) * 58 ^ s * 58 ^ (406 * m) := by gcongr; omega
      _ = 3 ^ (427 * t) * (58 ^ (406 * m) * 58 ^ s) := by ring
  have hcancel : 2 ^ (427 * n) * (3 ^ (21 * m) * 58 ^ (406 * m)) ≤
      (2 * n * (t + 1)) ^ 427 * 2 ^ (121 * m) * (3 ^ (21 * m) * 58 ^ (406 * m)) := by
    calc 2 ^ (427 * n) * (3 ^ (21 * m) * 58 ^ (406 * m))
        ≤ 2 ^ (427 * n) * (3 ^ (427 * t) * 58 ^ (427 * (m - t))) := Nat.mul_le_mul_left _ h358_le
      _ = (2 ^ n * 3 ^ t * 58 ^ (m - t)) ^ 427 := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm n 427, mul_comm t 427, mul_comm (m - t) 427]
            ring
      _ ≤ (2 * n * (t + 1) * 61 ^ m) ^ 427 := h427
      _ = (2 * n * (t + 1)) ^ 427 * (61 ^ 427) ^ m := by
            rw [mul_pow, ← pow_mul 61 m 427, ← pow_mul 61 427 m, mul_comm m 427]
      _ ≤ (2 * n * (t + 1)) ^ 427 * (2 ^ 121 * 3 ^ 21 * 58 ^ 406) ^ m := by gcongr; exact pow_61_427_le
      _ = (2 * n * (t + 1)) ^ 427 * 2 ^ (121 * m) * (3 ^ (21 * m) * 58 ^ (406 * m)) := by
            rw [mul_pow (2 ^ 121 * 3 ^ 21), mul_pow (2 ^ 121), ← pow_mul, ← pow_mul, ← pow_mul,
              mul_assoc (2 ^ (121 * m)), ← mul_assoc]
  have hpow2 : 2 ^ (427 * n) ≤ (2 * n * (t + 1)) ^ 427 * 2 ^ (121 * m) :=
    Nat.le_of_mul_le_mul_right hcancel (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
  set Lc := Nat.clog 2 (m + 1)
  have hpoly_pow : 2 * n * (t + 1) ≤ 2 ^ (2 * Lc + 1) := by
    have hL : m + 1 ≤ 2 ^ Lc := Nat.le_pow_clog (by omega) (m + 1)
    have h1 : 2 * n ≤ 2 * 2 ^ Lc := Nat.mul_le_mul_left 2 (le_trans (by omega : n ≤ m + 1) hL)
    have h2 : t + 1 ≤ 2 ^ Lc := le_trans (by omega : t + 1 ≤ m + 1) hL
    calc 2 * n * (t + 1) ≤ (2 * 2 ^ Lc) * 2 ^ Lc := Nat.mul_le_mul h1 h2
      _ = 2 ^ (2 * Lc + 1) := by rw [mul_assoc, ← pow_add, ← pow_succ']; exact congrArg (2 ^ ·) (by omega)
  have hpow2' : 2 ^ (427 * n) ≤ 2 ^ (854 * Lc + 427 + 121 * m) := by
    calc 2 ^ (427 * n) ≤ (2 * n * (t + 1)) ^ 427 * 2 ^ (121 * m) := hpow2
      _ ≤ (2 ^ (2 * Lc + 1)) ^ 427 * 2 ^ (121 * m) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpoly_pow 427)
      _ = 2 ^ (854 * Lc + 427 + 121 * m) := by rw [← pow_mul, ← pow_add]; exact congrArg (2 ^ ·) (by ring)
  have hexp : 427 * n ≤ 854 * Lc + 427 + 121 * m :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow2'
  -- Prove `Lc ≤ m / 10 ^ 6` for `m ≥ 10 ^ 10` (just `m + 1 ≤ 2 ^ (m / 10 ^ 6)` via `2 ^ k ≥ k * 10^6 + 1` for `k ≥ 30`!)!
  have hclog_small : Lc ≤ m / 10 ^ 6 := by
    rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
    have hk30 : 30 ≤ m / 10 ^ 6 := by omega
    have := ten6_mul_succ_le_two_pow (m / 10 ^ 6) hk30
    omega
  -- Now `1761 * (427 * n) ≤ 1761 * (854 * (m / 10^6) + 427 + 121 * m)` vs `427 * (500 * m + 1) ≤ 427 * (1761 * n)`!
  omega

theorem gf2nMul_deg2_mrrw1_floor :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ {P : Polynomial (ZMod 2)},
      Irreducible P → P.natDegree = n →
      ∀ (C : MCCircuit (n + n) n), C.computes (gf2nMul P n) → IsDeg2Program C.prog →
      1761 * n ≤ 500 * C.mcSize := by
  rcases fieldMulBool_deg2_mrrw1_floor with ⟨N0, hN0⟩
  refine ⟨N0, fun n hn P hP hdeg C hC hdeg2 => ?_⟩
  have : Fact (Irreducible P) := ⟨hP⟩
  let _ : Field (AdjoinRoot P) := AdjoinRoot.instField
  rcases gf2nMul_eq_fieldMulBool hP hdeg with ⟨b, hb⟩
  rw [hb] at hC
  exact hN0 n hn b C hC hdeg2

/-! ### 3.5 Pure-`ℕ` Radial Inner-Product Delsarte Engine & Certified Crypto Floors (`AES ≥ 20`, `GF(2^16) ≥ 45`, `GCM ≥ 425`, `B-233 ≥ 790`, `B-283 ≥ 964`) -/

/-- Exact Hamming-shell cardinality: `|{x : Fin m → ZMod 2 | hammingWeight x = k}| = m.choose k`. -/
lemma card_hammingShell_eq_choose (m k : ℕ) :
    (Finset.univ.filter fun x : Fin m → ZMod 2 => hammingWeight x = k).card = m.choose k := by
  have hpow : (Finset.powersetCard k (Finset.univ : Finset (Fin m))).card = m.choose k := by simp
  rw [← hpow]
  refine Finset.card_bij (fun x _ => Finset.univ.filter fun i : Fin m => x i ≠ 0) ?_ ?_ ?_
  · intro x hx; simp_all [hammingWeight]
  · intro x₁ _ x₂ _ h
    funext i
    have hmem : (x₁ i ≠ 0) ↔ (x₂ i ≠ 0) := by
      have := Finset.ext_iff.mp h i
      simpa using this
    rcases z2_eq_zero_or_one (x₁ i) with h1 | h1 <;> rcases z2_eq_zero_or_one (x₂ i) with h2 | h2
    · rw [h1, h2]
    · exfalso; exact (hmem.mpr (by rw [h2]; decide)) h1
    · exfalso; exact (hmem.mp (by rw [h1]; decide)) h2
    · rw [h1, h2]
  · intro s hs
    have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
    refine ⟨fun i => if i ∈ s then 1 else 0, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold hammingWeight
      have hEq : (Finset.univ.filter fun i : Fin m => (if i ∈ s then (1 : ZMod 2) else 0) ≠ 0) = s := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases his : i ∈ s <;> simp [his]
      rw [hEq, hcard]
    · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases his : i ∈ s <;> simp [his]

/-- **Pure-`ℕ` Radial Inner-Product Delsarte Inequality (`radial_delsarte_inner_prod_bound`):**
For ANY binary linear `[m, kDim, d]` code `C` (`2 * d ≤ m`), ANY radius `t ≤ m`, and ANY nonnegative
radial profile `r : ℕ → ℕ` supported on `0..t` (`∀ k > t, r k = 0`) satisfying the shell-wise
Delsarte condition `(m - 2 * d) * r k ≤ k * r (k - 1) + (m - k) * r (k + 1)` for all `k ≤ t`:
**`2 ^ kDim * (∑ k ≤ t, C(m, k) * g k * r k) ≤ 2 * d * (∑ k ≤ t, C(m, k) * r k) ^ 2`**
where `g k = k * r (k - 1) + (m - k) * r (k + 1) - (m - 2 * d) * r k`! -/
theorem radial_delsarte_inner_prod_bound {m d t : ℕ}
    (h2d : 2 * d ≤ m) (_ht : t ≤ m)
    (C : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hd : ∀ v ∈ C, v ≠ 0 → d ≤ hammingWeight v)
    (r : ℕ → ℕ) (hsupp : ∀ k, t < k → r k = 0)
    (hsub : ∀ k ≤ t, (m - 2 * d) * r k ≤ k * r (k - 1) + (m - k) * r (k + 1)) :
    2 ^ Module.finrank (ZMod 2) C *
      (∑ k ∈ Finset.range (t + 1),
        m.choose k * (k * r (k - 1) + (m - k) * r (k + 1) - (m - 2 * d) * r k) * r k) ≤
    2 * d * (∑ k ∈ Finset.range (t + 1), m.choose k * r k) ^ 2 := by
  classical
  let Cset := Finset.univ.filter fun c : Fin m → ZMod 2 => c ∈ C
  let f : (Fin m → ZMod 2) → ℚ := fun x => (r (hammingWeight x) : ℚ)
  let g : (Fin m → ZMod 2) → ℚ := fun x => adjOp f x - ((m : ℚ) - 2 * (d : ℚ)) * f x
  -- Compute `(adjOp f) x` explicitly on every Hamming shell:
  have hadj_eval : ∀ x : Fin m → ZMod 2,
      adjOp f x = (hammingWeight x : ℚ) * (r (hammingWeight x - 1) : ℚ) +
        ((m - hammingWeight x : ℕ) : ℚ) * (r (hammingWeight x + 1) : ℚ) := by
    intro x
    unfold adjOp
    have hpart : ∑ i : Fin m, f (x + Pi.single i 1) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => x i ≠ 0), f (x + Pi.single i 1) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => x i = 0), f (x + Pi.single i 1) := by
      rw [← Finset.sum_union]
      · congr 1; ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        exact (em (x i = 0)).symm
      · rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h1 h2
    rw [hpart]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => x i ≠ 0), f (x + Pi.single i 1) =
        (hammingWeight x : ℚ) * (r (hammingWeight x - 1) : ℚ) := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin m => x i ≠ 0),
          f (x + Pi.single i 1) = (r (hammingWeight x - 1) : ℚ) := fun i hi => by
        have hxi := (Finset.mem_filter.mp hi).2
        have hw := hammingWeight_add_single x i
        simp only [hxi, ↓reduceIte] at hw
        simp [f, hw]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; rfl
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => x i = 0), f (x + Pi.single i 1) =
        ((m - hammingWeight x : ℕ) : ℚ) * (r (hammingWeight x + 1) : ℚ) := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin m => x i = 0),
          f (x + Pi.single i 1) = (r (hammingWeight x + 1) : ℚ) := fun i hi => by
        have hxi := (Finset.mem_filter.mp hi).2
        have hw := hammingWeight_add_single x i
        simp only [hxi, ↓reduceIte] at hw
        simp [f, hw]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_zero_eq_sub_weight, nsmul_eq_mul]
    rw [h1, h2]
  -- Nonnegativity of `f` and `g` everywhere:
  have hf_nonneg : ∀ x, 0 ≤ f x := fun _ => Nat.cast_nonneg _
  have hg_eval_le : ∀ x : Fin m → ZMod 2, hammingWeight x ≤ t →
      g x = ((hammingWeight x * r (hammingWeight x - 1) +
              (m - hammingWeight x) * r (hammingWeight x + 1) -
              (m - 2 * d) * r (hammingWeight x) : ℕ) : ℚ) := by
    intro x hxt
    have hle := hsub (hammingWeight x) hxt
    have hm2d : ((m - 2 * d : ℕ) : ℚ) = (m : ℚ) - 2 * (d : ℚ) := by exact_mod_cast Nat.cast_sub (R := ℚ) h2d
    dsimp only [g, f]
    rw [hadj_eval x, Nat.cast_sub hle]
    push_cast
    rw [hm2d]
  have hg_nonneg : ∀ x : Fin m → ZMod 2, 0 ≤ g x := by
    intro x
    by_cases hxt : hammingWeight x ≤ t
    · rw [hg_eval_le x hxt]; exact Nat.cast_nonneg _
    · have hfx : f x = 0 := by dsimp only [f]; rw [hsupp _ (by omega)]; rfl
      dsimp only [g]; rw [hfx, mul_zero, sub_zero, hadj_eval x]; positivity
  -- Fourier upper bound `I ≤ 2 * d * (∑ x, f x) ^ 2`:
  have hFourier : ∀ c : Fin m → ZMod 2,
      (∑ x : Fin m → ZMod 2, g x * (f2CharZ c x : ℚ)) *
        (∑ y : Fin m → ZMod 2, f y * (f2CharZ c y : ℚ)) =
      2 * ((d : ℚ) - (hammingWeight c : ℚ)) * (∑ x : Fin m → ZMod 2, f x * (f2CharZ c x : ℚ)) ^ 2 := by
    intro c
    have hg_sum : ∑ x : Fin m → ZMod 2, g x * (f2CharZ c x : ℚ) =
        2 * ((d : ℚ) - (hammingWeight c : ℚ)) * ∑ x : Fin m → ZMod 2, f x * (f2CharZ c x : ℚ) := by
      have hsub' : ∀ x, g x * (f2CharZ c x : ℚ) =
          adjOp f x * (f2CharZ c x : ℚ) - ((m : ℚ) - 2 * (d : ℚ)) * (f x * (f2CharZ c x : ℚ)) := fun x => by
        dsimp only [g]; ring
      rw [Finset.sum_congr rfl fun x _ => hsub' x, Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_adjOp_mul_char]
      ring
    rw [hg_sum]; ring
  have hUB : ∑ c ∈ Cset, (∑ x : Fin m → ZMod 2, g x * (f2CharZ c x : ℚ)) *
        (∑ y : Fin m → ZMod 2, f y * (f2CharZ c y : ℚ)) ≤
      2 * (d : ℚ) * (∑ x : Fin m → ZMod 2, f x) ^ 2 := by
    rw [Finset.sum_congr rfl fun c _ => hFourier c]
    have h0_mem : (0 : Fin m → ZMod 2) ∈ Cset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.zero_mem⟩
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have hrest_le : ∑ c ∈ Cset.erase 0, 2 * ((d : ℚ) - (hammingWeight c : ℚ)) *
        (∑ x : Fin m → ZMod 2, f x * (f2CharZ c x : ℚ)) ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun c hc => ?_
      have hcne := (Finset.mem_erase.mp hc).1
      have hcC := (Finset.mem_filter.mp (Finset.mem_erase.mp hc).2).2
      have hdc : (d : ℚ) ≤ (hammingWeight c : ℚ) := by exact_mod_cast hd c hcC hcne
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have hwt0 : hammingWeight (0 : Fin m → ZMod 2) = 0 := by unfold hammingWeight; simp
    have hf0 : ∑ x : Fin m → ZMod 2, f x * (f2CharZ 0 x : ℚ) = ∑ x : Fin m → ZMod 2, f x :=
      Finset.sum_congr rfl fun x _ => by rw [f2CharZ_zero_left]; simp
    rw [hwt0, hf0]; simp only [Nat.cast_zero, sub_zero]; linarith
  -- Physical lower bound `(2 ^ dim C) * ∑ x, g x * f x ≤ I`:
  have hLB : (2 ^ Module.finrank (ZMod 2) C : ℚ) * (∑ x : Fin m → ZMod 2, g x * f x) ≤
      ∑ c ∈ Cset, (∑ x : Fin m → ZMod 2, g x * (f2CharZ c x : ℚ)) *
        (∑ y : Fin m → ZMod 2, f y * (f2CharZ c y : ℚ)) := by
    have hexp : ∑ c ∈ Cset, (∑ x : Fin m → ZMod 2, g x * (f2CharZ c x : ℚ)) *
          (∑ y : Fin m → ZMod 2, f y * (f2CharZ c y : ℚ)) =
        ∑ x : Fin m → ZMod 2, ∑ y : Fin m → ZMod 2,
          (g x * f y) * (∑ c ∈ Cset, (f2CharZ c (x + y) : ℚ)) := by
      have h1 : ∀ c : Fin m → ZMod 2,
          (∑ x : Fin m → ZMod 2, g x * (f2CharZ c x : ℚ)) *
            (∑ y : Fin m → ZMod 2, f y * (f2CharZ c y : ℚ)) =
          ∑ x : Fin m → ZMod 2, ∑ y : Fin m → ZMod 2, (g x * f y) * (f2CharZ c (x + y) : ℚ) := by
        intro c
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hch : (f2CharZ c x : ℚ) * (f2CharZ c y : ℚ) = (f2CharZ c (x + y) : ℚ) := by
          exact_mod_cast (f2CharZ_add_right c x y).symm
        calc (g x * (f2CharZ c x : ℚ)) * (f y * (f2CharZ c y : ℚ))
            = (g x * f y) * ((f2CharZ c x : ℚ) * (f2CharZ c y : ℚ)) := by ring
          _ = (g x * f y) * (f2CharZ c (x + y) : ℚ) := by rw [hch]
      rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    rw [hexp, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin m → ZMod 2)) _ (Finset.mem_univ x)]
    have hdiag : (g x * f x) * (∑ c ∈ Cset, (f2CharZ c (x + x) : ℚ)) =
        (2 ^ Module.finrank (ZMod 2) C : ℚ) * (g x * f x) := by
      have hxx : x + x = 0 := mod_z2_add_self x
      rw [hxx]
      have hsum1 : ∑ c ∈ Cset, (f2CharZ c 0 : ℚ) = (2 ^ Module.finrank (ZMod 2) C : ℚ) := by
        have h1 : ∀ c ∈ Cset, (f2CharZ c 0 : ℚ) = 1 := fun c _ => by rw [f2CharZ_zero_right]; rfl
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_filter_subspace_eq_pow_finrank C
      rw [hsum1]; ring
    have hoff_nonneg : 0 ≤ ∑ y ∈ Finset.univ.erase x, (g x * f y) * (∑ c ∈ Cset, (f2CharZ c (x + y) : ℚ)) := by
      refine Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hg_nonneg x) (hf_nonneg y)) ?_
      have hch_nn : (0 : ℤ) ≤ ∑ c ∈ Cset, f2CharZ c (x + y) := sum_f2CharZ_subspace_nonneg C (x + y)
      exact_mod_cast hch_nn
    linarith
  have hQ_ineq : (2 ^ Module.finrank (ZMod 2) C : ℚ) * (∑ x : Fin m → ZMod 2, g x * f x) ≤
      2 * (d : ℚ) * (∑ x : Fin m → ZMod 2, f x) ^ 2 := le_trans hLB hUB
  -- Group both sums over `Fin m → ZMod 2` into Hamming shells `k = 0 .. t`:
  have hsum_f : ∑ x : Fin m → ZMod 2, f x =
      ((∑ k ∈ Finset.range (t + 1), m.choose k * r k : ℕ) : ℚ) := by
    have hsplit : ∑ x : Fin m → ZMod 2, f x =
        ∑ k ∈ Finset.range (t + 1),
          ∑ x ∈ Finset.univ.filter (fun x : Fin m → ZMod 2 => hammingWeight x = k), f x := by
      rw [← Finset.sum_biUnion]
      · symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        have hgt : t < hammingWeight x := by
          by_contra hle; push Not at hle
          exact hx (Finset.mem_biUnion.mpr ⟨hammingWeight x, Finset.mem_range.mpr (by omega),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
        dsimp only [f]; rw [hsupp _ hgt]; rfl
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]; intro x _ ha hb; exact hab (ha.symm.trans hb)
    rw [hsplit]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    have hterm : ∀ x ∈ Finset.univ.filter (fun x : Fin m → ZMod 2 => hammingWeight x = k),
        f x = (r k : ℚ) := fun x hx => by dsimp only [f]; rw [(Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_hammingShell_eq_choose, nsmul_eq_mul]
  have hsum_gf : ∑ x : Fin m → ZMod 2, g x * f x =
      ((∑ k ∈ Finset.range (t + 1),
        m.choose k * (k * r (k - 1) + (m - k) * r (k + 1) - (m - 2 * d) * r k) * r k : ℕ) : ℚ) := by
    have hsplit : ∑ x : Fin m → ZMod 2, g x * f x =
        ∑ k ∈ Finset.range (t + 1),
          ∑ x ∈ Finset.univ.filter (fun x : Fin m → ZMod 2 => hammingWeight x = k), g x * f x := by
      rw [← Finset.sum_biUnion]
      · symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        have hgt : t < hammingWeight x := by
          by_contra hle; push Not at hle
          exact hx (Finset.mem_biUnion.mpr ⟨hammingWeight x, Finset.mem_range.mpr (by omega),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
        have hfx : f x = 0 := by dsimp only [f]; rw [hsupp _ hgt]; rfl
        rw [hfx, mul_zero]
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]; intro x _ ha hb; exact hab (ha.symm.trans hb)
    rw [hsplit]
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hterm : ∀ x ∈ Finset.univ.filter (fun x : Fin m → ZMod 2 => hammingWeight x = k),
        g x * f x = ((k * r (k - 1) + (m - k) * r (k + 1) - (m - 2 * d) * r k : ℕ) : ℚ) * (r k : ℚ) :=
      fun x hx => by
        have hwx := (Finset.mem_filter.mp hx).2
        rw [hg_eval_le x (hwx ▸ hkt), hwx]; dsimp only [f]; rw [hwx]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_hammingShell_eq_choose, nsmul_eq_mul, mul_assoc]
  rw [hsum_f, hsum_gf] at hQ_ineq
  exact_mod_cast hQ_ineq

/-- Zero-padding a binary linear code `[m, k, d]` to `[M, k, d]` (`m ≤ M`). -/
lemma code_zero_pad {m M k d : ℕ} (hle : m ≤ M)
    (C : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hdim : Module.finrank (ZMod 2) C = k)
    (hd : ∀ v ∈ C, v ≠ 0 → d ≤ hammingWeight v) :
    ∃ C' : Submodule (ZMod 2) (Fin M → ZMod 2),
      Module.finrank (ZMod 2) C' = k ∧ (∀ v ∈ C', v ≠ 0 → d ≤ hammingWeight v) := by
  let pad : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2) :=
    { toFun := fun v j => if h : j.1 < m then v ⟨j.1, h⟩ else 0
      map_add' := fun u v => by ext j; by_cases h : j.1 < m <;> simp [h]
      map_smul' := fun r v => by ext j; by_cases h : j.1 < m <;> simp [h] }
  have hinj : Function.Injective pad := by
    intro u v h; funext i
    have hi := congrFun h ⟨i.1, lt_of_lt_of_le i.isLt hle⟩
    simpa [pad, i.isLt] using hi
  have hwt : ∀ v : Fin m → ZMod 2, hammingWeight (pad v) = hammingWeight v := by
    intro v; unfold hammingWeight
    refine Finset.card_bij (fun j hj => ⟨j.1, by
      by_contra hge; push Not at hge
      have hne := (Finset.mem_filter.mp hj).2
      have hnot : ¬ j.1 < m := by omega
      simp [pad, hnot] at hne⟩) ?_ ?_ ?_
    · intro j hj
      have hne := (Finset.mem_filter.mp hj).2
      have hlt : j.1 < m := by
        by_contra hge; push Not at hge; simp [pad, show ¬ j.1 < m by omega] at hne
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [pad, hlt] using hne⟩
    · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
    · intro i hi
      refine ⟨⟨i.1, lt_of_lt_of_le i.isLt hle⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simpa [pad, i.isLt] using (Finset.mem_filter.mp hi).2
  refine ⟨C.map pad, ?_, ?_⟩
  · rw [finrank_map_eq_of_inj pad hinj C, hdim]
  · rintro _ ⟨v, hvC, rfl⟩ hne
    rw [hwt v]
    exact hd v hvC (fun h0 => hne (by rw [h0, map_zero]))

/-- Overall parity-check extension: any `[m, k, d]` binary linear code with ODD `d` extends to `[m + 1, k, d + 1]`! -/
lemma code_parity_extend {m k d : ℕ} (hodd : d % 2 = 1)
    (C : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hdim : Module.finrank (ZMod 2) C = k)
    (hd : ∀ v ∈ C, v ≠ 0 → d ≤ hammingWeight v) :
    ∃ C' : Submodule (ZMod 2) (Fin (m + 1) → ZMod 2),
      Module.finrank (ZMod 2) C' = k ∧ (∀ v ∈ C', v ≠ 0 → d + 1 ≤ hammingWeight v) := by
  let extMap : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (m + 1) → ZMod 2) :=
    { toFun := fun v => Fin.snoc v (∑ i : Fin m, v i)
      map_add' := fun u v => by
        ext j; refine Fin.lastCases ?_ ?_ j
        · simp [Finset.sum_add_distrib]
        · intro i; simp
      map_smul' := fun r v => by
        ext j; refine Fin.lastCases ?_ ?_ j
        · simp [Finset.mul_sum]
        · intro i; simp }
  have hinj : Function.Injective extMap := by
    intro u v h; funext i
    have hi := congrFun h i.castSucc
    simpa [extMap] using hi
  have hsum_eq_wt : ∀ v : Fin m → ZMod 2, ∑ i : Fin m, v i = (hammingWeight v : ZMod 2) := by
    intro v; unfold hammingWeight
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases z2_eq_zero_or_one (v i) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hwt_ext : ∀ v : Fin m → ZMod 2,
      hammingWeight (extMap v) = hammingWeight v + if ∑ i : Fin m, v i ≠ 0 then 1 else 0 := by
    intro v; unfold hammingWeight
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp [extMap]
  refine ⟨C.map extMap, ?_, ?_⟩
  · rw [finrank_map_eq_of_inj extMap hinj C, hdim]
  · rintro _ ⟨v, hvC, rfl⟩ hne
    have hv0 : v ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    have hge := hd v hvC hv0
    rw [hwt_ext v]
    by_cases hgt : d + 1 ≤ hammingWeight v
    · omega
    · have heq : hammingWeight v = d := by omega
      have hpar_ne : ∑ i : Fin m, v i ≠ 0 := by
        rw [hsum_eq_wt v, heq]
        intro h0
        have hdiv : 2 ∣ d := (ZMod.natCast_eq_zero_iff d 2).mp h0
        omega
      simp [hpar_ne, heq]

/-- Iterative binomial step: `C(m, k) * (m - k) / (k + 1) = C(m, k + 1)` (O(1) kernel step!). -/
lemma choose_succ_iter (m k : ℕ) : m.choose k * (m - k) / (k + 1) = m.choose (k + 1) := by
  rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

/-- Fast O(t) pure-`ℕ` radial witness accumulator (ZERO `Nat.choose` recursion, ZERO `native_decide`!). -/
def radialLoop (m d : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | _, _, _, [], accLHS, accRHS => some (accLHS, accRHS)
  | k, binom, rPrev, rk :: rest, accLHS, accRHS =>
      let rNext := rest.headD 0
      let adj := k * rPrev + (m - k) * rNext
      let sub := (m - 2 * d) * rk
      if sub ≤ adj then
        let gk := adj - sub
        let binomNext := binom * (m - k) / (k + 1)
        radialLoop m d (k + 1) binomNext rk rest (accLHS + binom * gk * rk) (accRHS + binom * rk)
      else
        none

/-- Pure-`Bool` Delsarte radial witness checker: certifies that NO binary linear `[m, kDim, d]` code exists! -/
def checkRadialWitness (m kDim d : ℕ) (rs : List ℕ) : Bool :=
  (2 * d ≤ m) && (1 ≤ rs.length) && (rs.length ≤ m + 1) &&
  match radialLoop m d 0 1 0 rs 0 0 with
  | none => false
  | some (lhs, rhs) => 2 * d * rhs * rhs < lhs <<< kDim

/-- Soundness of `checkRadialWitness`: if `checkRadialWitness m kDim d rs = true`, then NO binary linear
code `C ≤ (Fin m → ZMod 2)` with `finrank C = kDim` and minimum distance `≥ d` exists! -/
theorem not_exists_code_of_checkRadialWitness {m kDim d : ℕ} {rs : List ℕ}
    (hchk : checkRadialWitness m kDim d rs = true)
    (C : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hdim : Module.finrank (ZMod 2) C = kDim)
    (hd : ∀ v ∈ C, v ≠ 0 → d ≤ hammingWeight v) : False := by
  unfold checkRadialWitness at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨h2d, hlen1⟩, hlenm⟩, hmatch⟩
  cases hloop : radialLoop m d 0 1 0 rs 0 0 with
  | none => rw [hloop] at hmatch; simp at hmatch
  | some p =>
      rcases p with ⟨lhs, rhs⟩
      rw [hloop] at hmatch
      have hstrict : 2 * d * rhs * rhs < lhs <<< kDim := by simpa using hmatch
      let r : ℕ → ℕ := fun k => rs.getD k 0
      -- Prove the general loop invariant by induction on `rem`:
      have hinv : ∀ (rem : List ℕ) (k binom rPrev accLHS accRHS : ℕ),
          binom = m.choose k →
          (k = 0 ∨ rPrev = r (k - 1)) →
          (∀ j : ℕ, rem.getD j 0 = r (k + j)) →
          radialLoop m d k binom rPrev rem accLHS accRHS = some (lhs, rhs) →
          (∀ j < rem.length, (m - 2 * d) * r (k + j) ≤
              (k + j) * r (k + j - 1) + (m - (k + j)) * r (k + j + 1)) ∧
          lhs = accLHS + ∑ j ∈ Finset.range rem.length,
              m.choose (k + j) * ((k + j) * r (k + j - 1) + (m - (k + j)) * r (k + j + 1) -
                (m - 2 * d) * r (k + j)) * r (k + j) ∧
          rhs = accRHS + ∑ j ∈ Finset.range rem.length, m.choose (k + j) * r (k + j) := by
        intro rem
        induction rem with
        | nil =>
            intro k binom rPrev accLHS accRHS _ _ _ heq
            simp only [radialLoop, Option.some.injEq, Prod.mk.injEq] at heq
            refine ⟨fun j hj => absurd hj (Nat.not_lt_zero _), ?_, ?_⟩ <;> simp [heq.1, heq.2]
        | cons rk rest ih =>
            intro k binom rPrev accLHS accRHS hbin hprev hget hrun
            simp only [radialLoop] at hrun
            split_ifs at hrun with hcond
            have hrk_eq : rk = r k := by simpa using hget 0
            have hrNext_eq : rest.headD 0 = r (k + 1) := by
              have h1 := hget 1
              cases rest with
              | nil => simpa using h1
              | cons a as => simpa using h1
            have hk_prev : k * rPrev = k * r (k - 1) := by
              rcases hprev with rfl | hpr
              · simp
              · rw [hpr]
            have hget_rest : ∀ j : ℕ, rest.getD j 0 = r (k + 1 + j) := fun j => by
              have := hget (j + 1)
              simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
            have hbin_next : binom * (m - k) / (k + 1) = m.choose (k + 1) := by
              rw [hbin]; exact choose_succ_iter m k
            rcases ih (k + 1) (binom * (m - k) / (k + 1)) rk
                (accLHS + binom * (k * rPrev + (m - k) * rest.headD 0 - (m - 2 * d) * rk) * rk)
                (accRHS + binom * rk)
                hbin_next (Or.inr (by simpa using hrk_eq)) hget_rest hrun with ⟨hsub_rest, hlhs_rest, hrhs_rest⟩
            refine ⟨fun j hj => ?_, ?_, ?_⟩
            · cases j with
              | zero =>
                  simp only [add_zero]
                  rw [← hrk_eq, ← hrNext_eq, ← hk_prev]
                  exact hcond
              | succ j' =>
                  have hj' : j' < rest.length := by simpa using hj
                  simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hsub_rest j' hj'
            · rw [hlhs_rest, List.length_cons, Finset.sum_range_succ', hbin, hrk_eq, hrNext_eq, hk_prev]
              have hshift : ∑ x ∈ Finset.range rest.length,
                    m.choose (k + (x + 1)) * ((k + (x + 1)) * r (k + (x + 1) - 1) +
                      (m - (k + (x + 1))) * r (k + (x + 1) + 1) -
                      (m - 2 * d) * r (k + (x + 1))) * r (k + (x + 1)) =
                  ∑ x ∈ Finset.range rest.length,
                    m.choose (k + 1 + x) * ((k + 1 + x) * r (k + 1 + x - 1) +
                      (m - (k + 1 + x)) * r (k + 1 + x + 1) -
                      (m - 2 * d) * r (k + 1 + x)) * r (k + 1 + x) := by
                refine Finset.sum_congr rfl fun x _ => by
                  have hax : k + (x + 1) = k + 1 + x := by omega
                  rw [hax]
              rw [hshift]; simp only [add_zero]; omega
            · rw [hrhs_rest, List.length_cons, Finset.sum_range_succ', hbin, hrk_eq]
              have hshift : ∑ x ∈ Finset.range rest.length, m.choose (k + (x + 1)) * r (k + (x + 1)) =
                  ∑ x ∈ Finset.range rest.length, m.choose (k + 1 + x) * r (k + 1 + x) := by
                refine Finset.sum_congr rfl fun x _ => by
                  have hax : k + (x + 1) = k + 1 + x := by omega
                  rw [hax]
              rw [hshift]; simp only [add_zero]; omega
      rcases hinv rs 0 1 0 0 0 (by simp) (Or.inl rfl) (fun j => by simp [r]) hloop with ⟨hsub_all, hlhs, hrhs⟩
      let t := rs.length - 1
      have ht_eq : t + 1 = rs.length := by omega
      have hsupp : ∀ k, t < k → r k = 0 := fun k hk => by
        simp [r, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : rs.length ≤ k)]
      have hbound := radial_delsarte_inner_prod_bound h2d (by omega : t ≤ m) C hd r hsupp
        (fun k hk => by simpa using hsub_all k (by omega))
      rw [hdim, ht_eq] at hbound
      simp only [zero_add] at hlhs hrhs
      rw [← hlhs, ← hrhs, sq] at hbound
      rw [Nat.shiftLeft_eq] at hstrict
      have hmul_comm : lhs * 2 ^ kDim = 2 ^ kDim * lhs := mul_comm _ _
      have hrhs_assoc : 2 * d * (rhs * rhs) = 2 * d * rhs * rhs := by ring
      omega

/-- Master Wrapper: certify `MC_{deg ≤ 2}(fieldMulBool b) ≥ M + 1` (even `n`, direct radial witness at length `M`)! -/
theorem fieldMulBool_deg2_ge_of_radial_direct {K : Type} [Field K] [Algebra (ZMod 2) K] {n M : ℕ}
    (hn : 1 ≤ n) (b : Module.Basis (Fin n) (ZMod 2) K)
    (rs : List ℕ) (hchk : checkRadialWitness M n n rs = true)
    (C : MCCircuit (n + n) n) (hC : C.computes (fieldMulBool b)) (hdeg2 : IsDeg2Program C.prog) :
    M + 1 ≤ C.mcSize := by
  by_contra hlt; push Not at hlt
  rcases fieldMulBool_deg2_to_linear_code hn b C hC hdeg2 with ⟨C_code, hdim, hd⟩
  rcases code_zero_pad (by omega : C.mcSize ≤ M) C_code hdim hd with ⟨C', hdim', hd'⟩
  exact not_exists_code_of_checkRadialWitness hchk C' hdim' hd'

/-- Master Wrapper: certify `MC_{deg ≤ 2}(fieldMulBool b) ≥ M` (odd `n`, parity-extended radial witness at `[M, n, n + 1]`)! -/
theorem fieldMulBool_deg2_ge_of_radial_parity {K : Type} [Field K] [Algebra (ZMod 2) K] {n M : ℕ}
    (hn : 1 ≤ n) (hodd : n % 2 = 1) (hM : 1 ≤ M) (b : Module.Basis (Fin n) (ZMod 2) K)
    (rs : List ℕ) (hchk : checkRadialWitness M n (n + 1) rs = true)
    (C : MCCircuit (n + n) n) (hC : C.computes (fieldMulBool b)) (hdeg2 : IsDeg2Program C.prog) :
    M ≤ C.mcSize := by
  by_contra hlt; push Not at hlt
  rcases fieldMulBool_deg2_to_linear_code hn b C hC hdeg2 with ⟨C_code, hdim, hd⟩
  rcases code_zero_pad (by omega : C.mcSize ≤ M - 1) C_code hdim hd with ⟨C1, hdim1, hd1⟩
  rcases code_parity_extend hodd C1 hdim1 hd1 with ⟨C2, hdim2, hd2⟩
  have hM_eq : M - 1 + 1 = M := by omega
  let C3 : Submodule (ZMod 2) (Fin M → ZMod 2) :=
    C2.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hM_eq.symm)).toLinearMap
  have hdim3 : Module.finrank (ZMod 2) C3 = n := by
    rw [finrank_map_eq_of_inj _ (LinearEquiv.injective _) C2, hdim2]
  have hd3 : ∀ v ∈ C3, v ≠ 0 → n + 1 ≤ hammingWeight v := by
    rintro _ ⟨v, hvC2, rfl⟩ hne
    have hv0 : v ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    have hwt : hammingWeight (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hM_eq.symm) v) =
        hammingWeight v := by
      unfold hammingWeight
      refine Finset.card_bij (fun i _ => finCongr hM_eq.symm i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => (finCongr hM_eq.symm).injective h)
        (fun j hj => ⟨finCongr hM_eq j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)
    simp only [LinearEquiv.coe_toLinearMap, hwt]
    exact hd2 v hvC2 hv0
  exact not_exists_code_of_checkRadialWitness hchk C3 hdim3 hd3

/-! #### Certified Cryptographic `deg ≤ 2` Multiplicative Complexity Floors (Pure Kernel `decide`, ZERO `native_decide`!) -/

/-- **Certified `GF(2^7)` `deg ≤ 2` Floor (`≥ 18` ANDs via `[18, 7, 8]` parity-extended witness `r = [4, 1]`):** -/
theorem gf2_7_deg2_mc_ge_18 {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin 7) (ZMod 2) K)
    (C : MCCircuit (7 + 7) 7) (hC : C.computes (fieldMulBool b)) (hdeg2 : IsDeg2Program C.prog) :
    18 ≤ C.mcSize :=
  fieldMulBool_deg2_ge_of_radial_parity (by omega) (by decide) (by omega) b [4, 1] (by decide) C hC hdeg2

/-- **Certified `AES GF(2^8)` `deg ≤ 2` Floor (`≥ 20` ANDs — EXACT linear-code optimum, matched by shortened extended Golay `[20, 8, 8]`!):** -/
theorem aes_gf2_8_deg2_mc_ge_20 {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin 8) (ZMod 2) K)
    (C : MCCircuit (8 + 8) 8) (hC : C.computes (fieldMulBool b)) (hdeg2 : IsDeg2Program C.prog) :
    20 ≤ C.mcSize :=
  fieldMulBool_deg2_ge_of_radial_direct (by omega) b [4, 1] (by decide) C hC hdeg2

theorem aes_poly_deg2_mc_ge_20
    (C : MCCircuit (8 + 8) 8) (hC : C.computes (gf2nMul polyAES 8)) (hdeg2 : IsDeg2Program C.prog) :
    20 ≤ C.mcSize := by
  have : Fact (Irreducible polyAES) := ⟨polyAES_irreducible.1⟩
  let _ : Field (AdjoinRoot polyAES) := AdjoinRoot.instField
  rcases gf2nMul_eq_fieldMulBool polyAES_irreducible.1 polyAES_irreducible.2 with ⟨b, hb⟩
  rw [hb] at hC
  exact aes_gf2_8_deg2_mc_ge_20 b C hC hdeg2

/-- **Certified `GF(2^{16})` `deg ≤ 2` Floor (`≥ 45` ANDs via `[44, 16, 16]` witness `t = 3`):** -/
theorem gf2_16_deg2_mc_ge_45 {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin 16) (ZMod 2) K)
    (C : MCCircuit (16 + 16) 16) (hC : C.computes (fieldMulBool b)) (hdeg2 : IsDeg2Program C.prog) :
    45 ≤ C.mcSize :=
  fieldMulBool_deg2_ge_of_radial_direct (by omega) b [4089, 1311, 335, 50] (by decide) C hC hdeg2

/-- Exact 24-entry radial Delsarte witness certifying no `[424, 128, 128]` binary linear code exists! -/
def radialWitnessGCM128 : List ℕ :=
  [68791321563231, 27462862080229, 10827011803503, 4212687551664, 1616620692348,
   611412803837, 227709466649, 83434754960, 30045491229, 10620910825,
   3680443126, 1248252750, 413573603, 133558858, 41924446, 12748035,
   3738345, 1051025, 280969, 70544, 16303, 3338, 553, 50]

/-- **Certified `AES-GCM GF(2^{128})` `deg ≤ 2` Floor (`≥ 425` ANDs, `3.320 n`!):** -/
theorem gcm_gf2_128_deg2_mc_ge_425 {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin 128) (ZMod 2) K)
    (C : MCCircuit (128 + 128) 128) (hC : C.computes (fieldMulBool b)) (hdeg2 : IsDeg2Program C.prog) :
    425 ≤ C.mcSize :=
  fieldMulBool_deg2_ge_of_radial_direct (by omega) b radialWitnessGCM128 (by decide) C hC hdeg2

/-- Exact 42-entry parity-extended radial Delsarte witness certifying no `[790, 233, 234]` binary linear code exists! -/
def radialWitnessB233 : List ℕ :=
  [14616598044016690331648, 5963502857724790571008, 2417639235420442066944,
   973753093455943565312, 389585184684493701120, 154802326244346757120,
   61079466697028378624, 23926137100987228160, 9302971684194715648,
   3589629117830076928, 1374224196203984384, 521844251416441984,
   196511454127086592, 73363375952241504, 27144865206841112,
   9951216812610638, 3613246498156366, 1298951730177180,
   462157926088953, 162668244113098, 56614293043445,
   19473172048356, 6615890620521, 2218749160653,
   733994072312, 239331914504, 76850609756,
   24276926125, 7535886815, 2295518299,
   685075114, 199928029, 56920588, 15763502,
   4230454, 1094689, 271219, 63673, 13928, 2752, 458, 50]

/-- **Certified `NIST B-233 GF(2^{233})` `deg ≤ 2` Floor (`≥ 790` ANDs, `3.391 n`!):** -/
theorem nist_b233_deg2_mc_ge_790 {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin 233) (ZMod 2) K)
    (C : MCCircuit (233 + 233) 233) (hC : C.computes (fieldMulBool b)) (hdeg2 : IsDeg2Program C.prog) :
    790 ≤ C.mcSize :=
  fieldMulBool_deg2_ge_of_radial_parity (by omega) (by decide) (by omega) b radialWitnessB233 (by decide) C hC hdeg2

/-- Exact 51-entry parity-extended radial Delsarte witness certifying no `[964, 283, 284]` binary linear code exists! -/
def radialWitnessB283 : List ℕ :=
  [261112389062805530544701440, 107401984495976641072201728, 43951822620882089189310464,
   17892768067458068153106432, 7245506828332690250399744, 2918120717121465792593920,
   1168776924940559626272768, 465481470585595370668032, 184315463924874364321792,
   72552689780762762805248, 28386951852859571830784, 11038137716544758611968,
   4265008693371968421888, 1637280455379015696384, 624358039752635973632,
   236470188295120289792, 88934762713234571264, 33207411751476957184,
   12307723157558552576, 4526943564182333440, 1652024917685065984,
   598005474752116736, 214662609511116512, 76391999211999344,
   26943134759272916, 9414898095866786, 3258348463957944,
   1116421487888256, 378553619403549, 126969189174806,
   42104163420507, 13796512641780, 4464440905530,
   1425685099919, 448960143661, 139297910014,
   42540786539, 12773084301, 3765627343, 1088291820,
   307747882, 84951957, 22824741, 5946222, 1494370,
   359684, 82018, 17403, 3321, 526, 50]

/-- **Certified `NIST B-283 GF(2^{283})` `deg ≤ 2` Floor (`≥ 964` ANDs, `3.406 n`!):** -/
theorem nist_b283_deg2_mc_ge_964 {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin 283) (ZMod 2) K)
    (C : MCCircuit (283 + 283) 283) (hC : C.computes (fieldMulBool b)) (hdeg2 : IsDeg2Program C.prog) :
    964 ≤ C.mcSize :=
  fieldMulBool_deg2_ge_of_radial_parity (by omega) (by decide) (by omega) b radialWitnessB283 (by decide) C hC hdeg2

/-! ## Section 4 — Track 3: Multiplicative-Depth-2 `d_nl ≤ 2` Exact `n ± ε n` Layer Bottleneck & `2.5 n` Phase Transition -/

/-- Helper: For any `MCProgram d m` of multiplicative depth `≤ 2`, every gate lies in Layer 1 or Layer 2,
so `progLayerCount P 1 + progLayerCount P 2 = m`! -/
lemma depth2_layer1_add_layer2_eq {d m : ℕ} (P : MCProgram d m) (hd2 : progMultDepth P ≤ 2) :
    progLayerCount P 1 + progLayerCount P 2 = m := by
  classical
  unfold progLayerCount
  rw [← Finset.card_union_of_disjoint]
  · have hEq : (Finset.univ.filter fun g : Fin m => progWireDepth P ⟨d + g.1, by omega⟩ = 1) ∪
        (Finset.univ.filter fun g : Fin m => progWireDepth P ⟨d + g.1, by omega⟩ = 2) = Finset.univ := by
      ext g; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hpos := progWireDepth_gate_pos P g
      have hle := progWireDepth_le_multDepth P ⟨d + g.1, by omega⟩
      omega
    rw [hEq, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_filter]; intro g _ h1 h2; omega

/-- Primary input wires evaluate directly to the corresponding input bit. -/
lemma mcProgram_evalWires_castAdd {d : ℕ} :
    ∀ {m : ℕ} (P : MCProgram d m) (x : Fin d → Bool) (i : Fin d),
      P.evalWires x (Fin.castAdd m i) = x i
  | 0, .nil, _, _ => rfl
  | m + 1, .snoc prev _, x, i => by
      have hcast : Fin.castAdd (m + 1) i = (Fin.castAdd m i).castSucc := Fin.ext rfl
      rw [hcast]
      simp only [MCProgram.evalWires, Fin.snoc_castSucc]
      exact mcProgram_evalWires_castAdd prev x i

/-- Helper: Any `MCAffine (d + m)` evaluated on `P.evalWires` (with `progMultDepth P ≤ 2`) decomposes as
an affine function of the primary inputs PLUS a linear combination of Layer-1 gates PLUS Layer-2 gates! -/
lemma depth2_mcAffine_decomp {d m : ℕ} (P : MCProgram d m) (hd2 : progMultDepth P ≤ 2)
    (L : MCAffine (d + m)) :
    ∃ a ∈ affineSubspace (Fin d → ZMod 2),
      (fun x : Fin d → ZMod 2 => boolToZ2 (L.eval (P.evalWires (fun i => z2ToBool (x i))))) =
      a +
      (∑ g ∈ Finset.univ.filter (fun g : Fin m => progWireDepth P ⟨d + g.1, by omega⟩ = 1),
        boolToZ2 (L.mask ⟨d + g.1, by omega⟩) • progWireFun P ⟨d + g.1, by omega⟩) +
      (∑ g ∈ Finset.univ.filter (fun g : Fin m => progWireDepth P ⟨d + g.1, by omega⟩ = 2),
        boolToZ2 (L.mask ⟨d + g.1, by omega⟩) • progWireFun P ⟨d + g.1, by omega⟩) := by
  classical
  let a : F2Fun (Fin d → ZMod 2) := fun x =>
    boolToZ2 L.const + ∑ i : Fin d, boolToZ2 (L.mask ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d m)⟩) * x i
  have ha : a ∈ affineSubspace (Fin d → ZMod 2) := by
    refine ⟨{ toFun := fun x => ∑ i : Fin d, boolToZ2 (L.mask ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d m)⟩) * x i
              map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
              map_smul' := fun r x => by simp [Finset.mul_sum, mul_left_comm] },
            boolToZ2 L.const, fun x => by dsimp only [a, LinearMap.coe_mk, AddHom.coe_mk]; rw [add_comm]⟩
  refine ⟨a, ha, ?_⟩
  funext x
  unfold MCAffine.eval
  rw [foldl_xor_boolToZ2, ← Fin.sum_univ_def, Fin.sum_univ_add]
  have hprim : ∑ i : Fin d, boolToZ2 (L.mask (Fin.castAdd m i) &&
      P.evalWires (fun j => z2ToBool (x j)) (Fin.castAdd m i)) =
      ∑ i : Fin d, boolToZ2 (L.mask ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d m)⟩) * x i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [boolToZ2_and]
    have hev : P.evalWires (fun j => z2ToBool (x j)) (Fin.castAdd m i) = z2ToBool (x i) :=
      mcProgram_evalWires_castAdd P (fun j => z2ToBool (x j)) i
    rw [hev, boolToZ2_z2ToBool]; rfl
  have hgate : ∑ g : Fin m, boolToZ2 (L.mask (Fin.natAdd d g) &&
      P.evalWires (fun j => z2ToBool (x j)) (Fin.natAdd d g)) =
      (∑ g ∈ Finset.univ.filter (fun g : Fin m => progWireDepth P ⟨d + g.1, by omega⟩ = 1),
        boolToZ2 (L.mask ⟨d + g.1, by omega⟩) * progWireFun P ⟨d + g.1, by omega⟩ x) +
      (∑ g ∈ Finset.univ.filter (fun g : Fin m => progWireDepth P ⟨d + g.1, by omega⟩ = 2),
        boolToZ2 (L.mask ⟨d + g.1, by omega⟩) * progWireFun P ⟨d + g.1, by omega⟩ x) := by
    rw [← Finset.sum_union (by rw [Finset.disjoint_filter]; intro g _ h1 h2; omega)]
    have huniv : (Finset.univ.filter fun g : Fin m => progWireDepth P ⟨d + g.1, by omega⟩ = 1) ∪
        (Finset.univ.filter fun g : Fin m => progWireDepth P ⟨d + g.1, by omega⟩ = 2) = Finset.univ := by
      ext g; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hpos := progWireDepth_gate_pos P g
      have hle := progWireDepth_le_multDepth P ⟨d + g.1, by omega⟩
      omega
    rw [huniv]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [boolToZ2_and]; rfl
  rw [hprim, hgate]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, a]
  ring

/-- Helper: On `⊤`, every primary input (depth `0`) wire is affine. -/
lemma progWireFun_depth0_affine_top {d m : ℕ} (P : MCProgram d m) :
    ∀ i : Fin (d + m), progWireDepth P i ≤ 0 →
      pullAff 0 (⊤ : Submodule (ZMod 2) (Fin d → ZMod 2)).subtype (progWireFun P i) ∈
        affineSubspace ↥(⊤ : Submodule (ZMod 2) (Fin d → ZMod 2)) := by
  intro i hi
  have hilt : i.1 < d := by
    by_contra hge; push Not at hge
    let g : Fin m := ⟨i.1 - d, by omega⟩
    have hg_eq : (⟨d + g.1, by omega⟩ : Fin (d + m)) = i := Fin.ext (by dsimp [g]; omega)
    have hpos := progWireDepth_gate_pos P g
    rw [hg_eq] at hpos; omega
  refine ⟨LinearMap.proj ⟨i.1, hilt⟩ |>.comp (⊤ : Submodule (ZMod 2) (Fin d → ZMod 2)).subtype, 0, fun x => ?_⟩
  change boolToZ2 (P.evalWires (fun j => z2ToBool ((0 + x.1) j)) i) = x.1 ⟨i.1, hilt⟩ + 0
  have hcast : P.evalWires (fun j => z2ToBool (x.1 j)) i =
      P.evalWires (fun j => z2ToBool (x.1 j)) (Fin.castAdd m ⟨i.1, hilt⟩) :=
    congrArg _ (Fin.ext rfl)
  rw [zero_add, add_zero, hcast, mcProgram_evalWires_castAdd, boolToZ2_z2ToBool]

/-- Helper: For any `n ≥ 1` and `k₁ ≥ 2`, `griesmerSum k₁ n ≥ n + (n + 1) / 2 + (k₁ - 2)`! -/
lemma griesmerSum_ge_two_add {k₁ n : ℕ} (hk : 2 ≤ k₁) (hn : 1 ≤ n) :
    n + (n + 1) / 2 + (k₁ - 2) ≤ griesmerSum k₁ n := by
  have hk_eq : k₁ = 2 + (k₁ - 2) := by omega
  conv_rhs => rw [hk_eq]
  unfold griesmerSum
  rw [Finset.sum_range_add]
  have hfirst2 : ∑ i ∈ Finset.range 2, (n + 2 ^ i - 1) / 2 ^ i = n + (n + 1) / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [hfirst2]
  have hrest : k₁ - 2 ≤ ∑ x ∈ Finset.range (k₁ - 2), (n + 2 ^ (2 + x) - 1) / 2 ^ (2 + x) := by
    calc k₁ - 2 = ∑ _x ∈ Finset.range (k₁ - 2), 1 := by simp
      _ ≤ ∑ x ∈ Finset.range (k₁ - 2), (n + 2 ^ (2 + x) - 1) / 2 ^ (2 + x) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hpos : 0 < 2 ^ (2 + x) := Nat.pow_pos (by omega)
          have hge : 2 ^ (2 + x) ≤ n + 2 ^ (2 + x) - 1 := by omega
          exact (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hge)
  omega

/-- **Track 3 Theorem A — Exact `2.5 n` Phase Transition (`fieldMulBool_depth2_layer2_ge_n_sub_1`):**
For EVERY `n ≥ 1`, EVERY degree-`n` field extension `K / 𝔽₂` with basis `b`, and EVERY multiplicative-depth-`≤ 2`
circuit `C` computing `fieldMulBool b`:
Whenever `2 * C.mcSize + 4 < 5 * n` (i.e., `C.mcSize < ⌈5n / 2⌉ - 2`), Layer 2 MUST contain
**`n - 1 ≤ progLayerCount C.prog 2`** gates (ZERO `ε`-loss!!)! -/
theorem fieldMulBool_depth2_layer2_ge_n_sub_1 {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (hn : 1 ≤ n) (b : Module.Basis (Fin n) (ZMod 2) K)
    (C : MCCircuit (n + n) n) (hC : C.computes (fieldMulBool b))
    (hd2 : mcCircuit_multDepth C ≤ 2) (hsmall : 2 * C.mcSize + 4 < 5 * n) :
    n - 1 ≤ progLayerCount C.prog 2 := by
  classical
  have : FiniteDimensional (ZMod 2) K := Module.Finite.of_basis b
  have : Finite K := Module.finite_of_finite (ZMod 2)
  let _ : Fintype K := Fintype.ofFinite K
  have hKdim : Module.finrank (ZMod 2) K = n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hm_sum := depth2_layer1_add_layer2_eq C.prog hd2
  by_contra hlt; push Not at hlt
  let m₁ := progLayerCount C.prog 1
  let m₂ := progLayerCount C.prog 2
  have hm2_le : m₂ ≤ n - 2 := by omega
  let L1 : Finset (Fin C.mcSize) := Finset.univ.filter fun g => progWireDepth C.prog ⟨(n + n) + g.1, by omega⟩ = 1
  let L2 : Finset (Fin C.mcSize) := Finset.univ.filter fun g => progWireDepth C.prog ⟨(n + n) + g.1, by omega⟩ = 2
  -- Extract linear maps `Φ₁ : K* →ₗ (↥L1 → ZMod 2)` and `Φ₂ : K* →ₗ (↥L2 → ZMod 2)` from `C.outputs`:
  let Φ₁ : (K →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (↥L1 → ZMod 2) :=
    { toFun := fun lam g => ∑ j : Fin n, lam (b j) * boolToZ2 ((C.outputs j).mask ⟨(n + n) + g.1.1, by omega⟩)
      map_add' := fun l₁ l₂ => by ext g; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r l => by ext g; simp [Finset.mul_sum, mul_assoc] }
  let Φ₂ : (K →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (↥L2 → ZMod 2) :=
    { toFun := fun lam g => ∑ j : Fin n, lam (b j) * boolToZ2 ((C.outputs j).mask ⟨(n + n) + g.1.1, by omega⟩)
      map_add' := fun l₁ l₂ => by ext g; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r l => by ext g; simp [Finset.mul_sum, mul_assoc] }
  let K₁ : Submodule (ZMod 2) (K →ₗ[ZMod 2] ZMod 2) := LinearMap.ker Φ₂
  have hK1_dim : n - m₂ ≤ Module.finrank (ZMod 2) K₁ := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ₂
    rw [Subspace.dual_finrank_eq, hKdim] at hrk
    have hrg : Module.finrank (ZMod 2) (LinearMap.range Φ₂) ≤ m₂ := by
      have h1 := Submodule.finrank_le (LinearMap.range Φ₂)
      rw [Module.finrank_pi, Fintype.card_coe] at h1
      exact h1
    change n - m₂ ≤ Module.finrank (ZMod 2) (LinearMap.ker Φ₂)
    omega
  -- Every Layer-1 gate is a rank-≤2 quadratic on `K × K`!
  let e := fieldInputEquiv b
  have hL1_quad : ∀ g : ↥L1,
      let f : F2Fun (K × K) := pullAff 0 e.toLinearMap (progWireFun C.prog ⟨(n + n) + g.1.1, by omega⟩)
      ∃ hq : IsQuad f, quadRank hq ≤ 2 := by
    intro g
    have hfact := mcProgram_layer_gate_mul_affine C.prog ⊤ 0 (progWireFun_depth0_affine_top C.prog)
      g.1 (Finset.mem_filter.mp g.2).2
    rcases hfact with ⟨u, v, hu, hv, huv⟩
    let toTop : (K × K) →ₗ[ZMod 2] ↥(⊤ : Submodule (ZMod 2) (Fin (n + n) → ZMod 2)) :=
      { toFun := fun z => ⟨e z, Submodule.mem_top⟩
        map_add' := fun _ _ => Subtype.ext (map_add e _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul e _ _) }
    have hfeq : pullAff 0 e.toLinearMap (progWireFun C.prog ⟨(n + n) + g.1.1, by omega⟩) =
        pullAff 0 toTop u * pullAff 0 toTop v := by
      funext z
      have hz := congrFun huv ⟨e z, Submodule.mem_top⟩
      change progWireFun C.prog ⟨(n + n) + g.1.1, by omega⟩ (0 + e z) = u (0 + ⟨e z, Submodule.mem_top⟩) * v (0 + ⟨e z, Submodule.mem_top⟩)
      simpa [pullAff] using hz
    have hu' := pullAff_mem_affine 0 toTop hu
    have hv' := pullAff_mem_affine 0 toTop hv
    refine ⟨hfeq ▸ isQuad_mul_affine hu' hv', ?_⟩
    have hcongr := quadRank_congr (hfeq ▸ isQuad_mul_affine hu' hv') (isQuad_mul_affine hu' hv') hfeq
    rw [hcongr]
    exact altRank_mul_affine_le_two hu' hv'
  -- For every `lam ∈ K₁`, `fieldMulQuad lam = aff + ∑ g ∈ L1, (Φ₁ lam g) • pullAff 0 e (wire g)`!
  have hK1_dist : ∀ lam ∈ K₁, lam ≠ 0 →
      n ≤ (Finset.univ.filter fun g : ↥L1 => Φ₁ lam g ≠ 0).card := by
    intro lam hlamK hlam0
    have hdecomp_j := fun j : Fin n => depth2_mcAffine_decomp C.prog hd2 (C.outputs j)
    choose aj haj hEqj using hdecomp_j
    -- Combine across `j : Fin n` with weights `lam (b j)`:
    have hlam_eq : fieldMulQuad lam =
        (∑ j : Fin n, lam (b j) • pullAff 0 e.toLinearMap (aj j)) +
        (∑ g : ↥L1, (Φ₁ lam g) • pullAff 0 e.toLinearMap (progWireFun C.prog ⟨(n + n) + g.1.1, by omega⟩)) := by
      have hlam_basis : lam = ∑ j : Fin n, lam (b j) • b.coord j := by
        apply b.ext; intro k
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply]
        rw [Finset.sum_eq_single k]
        · simp [b.repr_self]
        · intro j _ hjk; rw [b.repr_self, Finsupp.single_eq_of_ne hjk, mul_zero]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hq_basis : fieldMulQuad lam = ∑ j : Fin n, lam (b j) • pullAff 0 e.toLinearMap
          (fun x : Fin (n + n) → ZMod 2 => boolToZ2 ((C.outputs j).eval (C.prog.evalWires (fun i => z2ToBool (x i))))) := by
        conv_lhs => rw [hlam_basis]
        have h1 : fieldMulQuad (∑ j : Fin n, lam (b j) • b.coord j) =
            ∑ j : Fin n, lam (b j) • fieldMulQuad (b.coord j) := by
          change fieldMulQuadLin K (∑ j : Fin n, lam (b j) • b.coord j) = _
          simp only [map_sum, map_smul]; rfl
        rw [h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        rw [← pullAff_fieldMulBool_eq_fieldMulQuad b j]
        congr 1
        funext x; exact congrArg boolToZ2 (congrFun (hC (fun i => z2ToBool (x i))) j).symm
      rw [hq_basis]
      simp_rw [hEqj, map_add, map_sum, map_smul, smul_add, Finset.sum_add_distrib]
      have hL2_zero : ∑ j : Fin n, lam (b j) • ∑ g ∈ L2,
          boolToZ2 ((C.outputs j).mask ⟨(n + n) + g.1, by omega⟩) •
            pullAff 0 e.toLinearMap (progWireFun C.prog ⟨(n + n) + g.1, by omega⟩) = 0 := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun g hg => ?_
        rw [← Finset.sum_smul]
        have h0 : Φ₂ lam ⟨g, hg⟩ = 0 := congrFun (LinearMap.mem_ker.mp hlamK) ⟨g, hg⟩
        change (Φ₂ lam ⟨g, hg⟩) • _ = 0
        rw [h0, zero_smul]
      rw [hL2_zero, add_zero]
      congr 1
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, ← Finset.sum_coe_sort L1]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_smul]; rfl
    have haff_sum : ∑ j : Fin n, lam (b j) • pullAff 0 e.toLinearMap (aj j) ∈ affineSubspace (K × K) :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (pullAff_mem_affine 0 e.toLinearMap (haj j))
    let eL1 : ↥L1 ≃ Fin m₁ := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; rfl)
    let G : Fin m₁ → (K × K →ₗ[ZMod 2] K × K →ₗ[ZMod 2] ZMod 2) :=
      fun idx => polarForm (hL1_quad (eL1.symm idx)).choose
    have hGrk : ∀ idx : Fin m₁, altRank (G idx) ≤ 2 := fun idx => (hL1_quad (eL1.symm idx)).choose_spec
    have hpol_eq : polarForm (fieldMulQuad_isQuad lam) =
        ∑ idx : Fin m₁, (Φ₁ lam (eL1.symm idx)) • G idx := by
      apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
      change polarVal (fieldMulQuad lam) x y = _
      rw [hlam_eq, polarVal_add, polarVal_zero_of_mem_affine haff_sum x y, zero_add,
          polarVal_finset_sum_smul]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, G, polarForm,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact (Equiv.sum_comp eL1.symm fun g : ↥L1 =>
        Φ₁ lam g * polarVal (pullAff 0 e.toLinearMap (progWireFun C.prog ⟨(n + n) + g.1.1, by omega⟩)) x y).symm
    have h2n := fieldMulQuad_quadRank_eq_two_n hKdim hlam0
    unfold quadRank at h2n
    rw [hpol_eq] at h2n
    have hle := altRank_linear_comb_le_two_weight G hGrk (fun idx => Φ₁ lam (eL1.symm idx))
    have hwt_eq : hammingWeight (fun idx : Fin m₁ => Φ₁ lam (eL1.symm idx)) =
        (Finset.univ.filter fun g : ↥L1 => Φ₁ lam g ≠ 0).card := by
      unfold hammingWeight
      refine Finset.card_bij (fun idx _ => eL1.symm idx)
        (fun idx hidx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hidx).2⟩)
        (fun _ _ _ _ h => eL1.symm.injective h)
        (fun g hg => ⟨eL1 g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hg).2⟩, by simp⟩)
    omega
  -- Map `K₁` into `Fin m₁ → ZMod 2` via `eL1` and apply `griesmer_bound`!
  let eL1 : ↥L1 ≃ Fin m₁ := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; rfl)
  let ψ₁ : ↥K₁ →ₗ[ZMod 2] (Fin m₁ → ZMod 2) :=
    { toFun := fun v idx => Φ₁ v.1 (eL1.symm idx)
      map_add' := fun u v => by ext idx; simp
      map_smul' := fun r v => by ext idx; simp }
  have hwt_ψ₁ : ∀ v : ↥K₁, hammingWeight (ψ₁ v) = (Finset.univ.filter fun g : ↥L1 => Φ₁ v.1 g ≠ 0).card := by
    intro v; unfold hammingWeight
    refine Finset.card_bij (fun idx _ => eL1.symm idx)
      (fun idx hidx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hidx).2⟩)
      (fun _ _ _ _ h => eL1.symm.injective h)
      (fun g hg => ⟨eL1 g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ψ₁] using (Finset.mem_filter.mp hg).2⟩, by simp⟩)
  have hinj : Function.Injective ψ₁ := by
    rw [injective_iff_map_eq_zero]
    intro v hv; by_contra hv0
    have hv1 : v.1 ≠ 0 := fun h0 => hv0 (Subtype.ext h0)
    have hge := hK1_dist v.1 v.2 hv1
    rw [← hwt_ψ₁ v, hv] at hge
    have hw0 : hammingWeight (0 : Fin m₁ → ZMod 2) = 0 := by unfold hammingWeight; simp
    omega
  have hC1_dim : Module.finrank (ZMod 2) (LinearMap.range ψ₁) = Module.finrank (ZMod 2) K₁ :=
    LinearMap.finrank_range_of_inj hinj
  have hC1_dist : ∀ u ∈ LinearMap.range ψ₁, u ≠ 0 → n ≤ hammingWeight u := by
    rintro _ ⟨v, rfl⟩ hne
    rw [hwt_ψ₁ v]
    exact hK1_dist v.1 v.2 (fun h0 => hne (by have : v = 0 := Subtype.ext h0; rw [this, map_zero]))
  have hgries := griesmer_bound (Module.finrank (ZMod 2) K₁) (LinearMap.range ψ₁) hC1_dim hC1_dist
  have h2le : 2 ≤ Module.finrank (ZMod 2) K₁ := by omega
  have hglow := griesmerSum_ge_two_add h2le hn
  omega

/-- **Track 3 Theorem B — Layer-1 Killing + Griesmer Floor (`fieldMulBool_depth2_layer1_ge`):**
For EVERY `n ≥ 1`, EVERY degree-`n` field extension `K / 𝔽₂` with basis `b`, and EVERY multiplicative-depth-`≤ 2`
circuit `C` computing `fieldMulBool b`:
**`3 * n ≤ C.mcSize + progLayerCount C.prog 1 + Nat.clog 2 n + 2`**
(i.e. at `C.mcSize = (2 + ε) n`, **`m₁ ≥ (1 - ε) n - ⌈log₂ n⌉ - 2`**!)! -/
theorem fieldMulBool_depth2_layer1_ge {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (hn : 1 ≤ n) (b : Module.Basis (Fin n) (ZMod 2) K)
    (C : MCCircuit (n + n) n) (hC : C.computes (fieldMulBool b))
    (hd2 : mcCircuit_multDepth C ≤ 2) :
    3 * n ≤ C.mcSize + progLayerCount C.prog 1 + Nat.clog 2 n + 2 := by
  classical
  have : FiniteDimensional (ZMod 2) K := Module.Finite.of_basis b
  have : Finite K := Module.finite_of_finite (ZMod 2)
  let _ : Fintype K := Fintype.ofFinite K
  have hKdim : Module.finrank (ZMod 2) K = n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let m₁ := progLayerCount C.prog 1
  let m₂ := progLayerCount C.prog 2
  have hm_sum : m₁ + m₂ = C.mcSize := depth2_layer1_add_layer2_eq C.prog hd2
  by_cases hm1_big : n ≤ m₁
  · have h2n := mc_fieldMulBool_ge_two_n_sub_1 hn b C hC
    omega
  push Not at hm1_big
  -- Kill Layer 1 via `greedy_affine_layer1_kill`: get `V₁ ≤ (Fin (n + n) → ZMod 2)` of codim `≤ m₁`
  -- on which ALL wires of depth `≤ 1` are affine!
  rcases greedy_affine_layer1_kill C.prog ⊤ 0 (progWireFun_depth0_affine_top C.prog) with
    ⟨V₁, _, hV1_dim, hV1_aff⟩
  rw [finrank_top, Module.finrank_fin_fun] at hV1_dim
  simp only [zero_add] at hV1_dim
  let t := (n + n) - Module.finrank (ZMod 2) V₁
  have ht_le : t ≤ m₁ := by omega
  have ht_eq : Module.finrank (ZMod 2) V₁ + t = n + n := by
    have hle := Submodule.finrank_le V₁
    rw [Module.finrank_fin_fun] at hle; omega
  -- Every Layer-2 gate restricted to `V₁` is a rank-`≤ 2` quadratic!
  let L1 : Finset (Fin C.mcSize) := Finset.univ.filter fun g => progWireDepth C.prog ⟨(n + n) + g.1, by omega⟩ = 1
  let L2 : Finset (Fin C.mcSize) := Finset.univ.filter fun g => progWireDepth C.prog ⟨(n + n) + g.1, by omega⟩ = 2
  have hL2_quad : ∀ g : ↥L2,
      let f : F2Fun ↥V₁ := pullAff 0 V₁.subtype (progWireFun C.prog ⟨(n + n) + g.1.1, by omega⟩)
      ∃ hq : IsQuad f, quadRank hq ≤ 2 := by
    intro g
    rcases mcProgram_layer_gate_mul_affine C.prog V₁ 1 hV1_aff g.1 (Finset.mem_filter.mp g.2).2 with
      ⟨u, v, hu, hv, huv⟩
    refine ⟨huv ▸ isQuad_mul_affine hu hv, ?_⟩
    have hcongr := quadRank_congr (huv ▸ isQuad_mul_affine hu hv) (isQuad_mul_affine hu hv) huv
    rw [hcongr]
    exact altRank_mul_affine_le_two hu hv
  -- Pull `fieldMulQuad lam` to `V₁` via `e := fieldInputEquiv b` (`e.symm : (Fin (n+n) → ZMod 2) ≃ₗ K × K`):
  let e := fieldInputEquiv b
  let ιK : ↥V₁ →ₗ[ZMod 2] (K × K) := e.symm.toLinearMap.comp V₁.subtype
  have hquad_V1_rk : ∀ lam : K →ₗ[ZMod 2] ZMod 2, lam ≠ 0 →
      2 * (n - m₁) ≤ quadRank (pullAff_isQuad 0 ιK (fieldMulQuad_isQuad lam)) := by
    intro lam hlam0
    -- Image `V₁K := V₁.map e.symm.toLinearMap ≤ K × K` has codimension `t ≤ m₁`!
    let V₁K : Submodule (ZMod 2) (K × K) := V₁.map e.symm.toLinearMap
    have hV1K_dim : Module.finrank (ZMod 2) V₁K + t = Module.finrank (ZMod 2) (K × K) := by
      have h1 : Module.finrank (ZMod 2) V₁K = Module.finrank (ZMod 2) V₁ :=
        finrank_map_eq_of_inj e.symm.toLinearMap e.symm.injective V₁
      have h2 : Module.finrank (ZMod 2) (K × K) = n + n := by rw [Module.finrank_prod, hKdim]
      omega
    have hinter := altRank_interlacing_subspace (polarForm (fieldMulQuad_isQuad lam)) V₁K t hV1K_dim
    have h2n := fieldMulQuad_quadRank_eq_two_n hKdim hlam0
    -- Show `altRank (pullBilin V₁K.subtype B) = altRank (pullBilin ιK B)` via equiv `V₁ ≃ₗ V₁K`!
    let eV : ↥V₁ ≃ₗ[ZMod 2] ↥V₁K :=
      LinearEquiv.ofBijective
        ({ toFun := fun z => ⟨e.symm z.1, ⟨z.1, z.2, rfl⟩⟩
           map_add' := fun x y => Subtype.ext (map_add e.symm x.1 y.1)
           map_smul' := fun r x => Subtype.ext (map_smul e.symm r x.1) } : ↥V₁ →ₗ[ZMod 2] ↥V₁K)
        ⟨fun x y h => Subtype.ext (e.symm.injective (congrArg Subtype.val h)),
         by rintro ⟨_, ⟨z, hz, rfl⟩⟩; exact ⟨⟨z, hz⟩, rfl⟩⟩
    have hpol_eq : pullBilin V₁K.subtype (polarForm (fieldMulQuad_isQuad lam)) =
        pullBilin eV.symm.toLinearMap (polarForm (pullAff_isQuad 0 ιK (fieldMulQuad_isQuad lam))) := by
      ext u v
      change polarVal (fieldMulQuad lam) u.1 v.1 =
        polarVal (pullAff 0 ιK (fieldMulQuad lam)) (eV.symm u) (eV.symm v)
      rw [pullAff_polarVal 0 ιK (fieldMulQuad_isQuad lam)]
      have hu : ιK (eV.symm u) = u.1 := congrArg Subtype.val (eV.apply_symm_apply u)
      have hv : ιK (eV.symm v) = v.1 := congrArg Subtype.val (eV.apply_symm_apply v)
      rw [hu, hv]
    have hrk_le : altRank (pullBilin V₁K.subtype (polarForm (fieldMulQuad_isQuad lam))) ≤
        quadRank (pullAff_isQuad 0 ιK (fieldMulQuad_isQuad lam)) := by
      rw [hpol_eq, quadRank]
      exact altRank_pullBilin_le eV.symm.toLinearMap _
    unfold quadRank at h2n
    omega
  -- Extract linear code `C₂ ≤ (Fin m₂ → ZMod 2)` from Layer-2 gate coefficients `Φ₂`:
  let Φ₂ : (K →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (↥L2 → ZMod 2) :=
    { toFun := fun lam g => ∑ j : Fin n, lam (b j) * boolToZ2 ((C.outputs j).mask ⟨(n + n) + g.1.1, by omega⟩)
      map_add' := fun l₁ l₂ => by ext g; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r l => by ext g; simp [Finset.mul_sum, mul_assoc] }
  let eL2 : ↥L2 ≃ Fin m₂ := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; rfl)
  let ψ₂ : (K →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (Fin m₂ → ZMod 2) :=
    { toFun := fun lam idx => Φ₂ lam (eL2.symm idx)
      map_add' := fun l₁ l₂ => by ext idx; simp
      map_smul' := fun r l => by ext idx; simp }
  have hψ₂_dist : ∀ lam : K →ₗ[ZMod 2] ZMod 2, lam ≠ 0 → n - m₁ ≤ hammingWeight (ψ₂ lam) := by
    intro lam hlam0
    have hdecomp_j := fun j : Fin n => depth2_mcAffine_decomp C.prog hd2 (C.outputs j)
    choose aj haj hEqj using hdecomp_j
    -- Express `pullAff 0 ιK (fieldMulQuad lam)` as `aff_on_V1 + ∑ g ∈ L2, Φ₂ lam g • pullAff 0 V₁.subtype (wire g)`!
    have hlam_eq : pullAff 0 ιK (fieldMulQuad lam) =
        (∑ j : Fin n, lam (b j) • (pullAff 0 V₁.subtype (aj j) +
          ∑ g ∈ L1, boolToZ2 ((C.outputs j).mask ⟨(n + n) + g.1, by omega⟩) •
            pullAff 0 V₁.subtype (progWireFun C.prog ⟨(n + n) + g.1, by omega⟩))) +
        (∑ g : ↥L2, (Φ₂ lam g) • pullAff 0 V₁.subtype (progWireFun C.prog ⟨(n + n) + g.1.1, by omega⟩)) := by
      have hlam_basis : lam = ∑ j : Fin n, lam (b j) • b.coord j := by
        apply b.ext; intro k
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply]
        rw [Finset.sum_eq_single k]
        · simp [b.repr_self]
        · intro j _ hjk; rw [b.repr_self, Finsupp.single_eq_of_ne hjk, mul_zero]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hq_basis : pullAff 0 ιK (fieldMulQuad lam) = ∑ j : Fin n, lam (b j) • pullAff 0 V₁.subtype
          (fun x : Fin (n + n) → ZMod 2 => boolToZ2 ((C.outputs j).eval (C.prog.evalWires (fun i => z2ToBool (x i))))) := by
        conv_lhs => rw [hlam_basis]
        have h1 : fieldMulQuad (∑ j : Fin n, lam (b j) • b.coord j) =
            ∑ j : Fin n, lam (b j) • fieldMulQuad (b.coord j) := by
          change fieldMulQuadLin K (∑ j : Fin n, lam (b j) • b.coord j) = _
          simp only [map_sum, map_smul]; rfl
        rw [h1, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]; congr 1
        funext z
        change fieldMulQuad (b.coord j) (0 + e.symm z.1) =
          boolToZ2 ((C.outputs j).eval (C.prog.evalWires (fun i => z2ToBool ((0 + z.1) i))))
        rw [zero_add, zero_add]
        have hfb := congrFun (pullAff_fieldMulBool_eq_fieldMulQuad b j) (e.symm z.1)
        simp only [pullAff, zero_add, LinearEquiv.coe_toLinearMap] at hfb
        change boolToZ2 (fieldMulBool b (fun i => z2ToBool (e (e.symm z.1) i)) j) = fieldMulQuad (b.coord j) (e.symm z.1) at hfb
        rw [e.apply_symm_apply] at hfb
        rw [← hfb]
        exact congrArg boolToZ2 (congrFun (hC (fun i => z2ToBool (z.1 i))) j).symm
      rw [hq_basis]
      simp_rw [hEqj, map_add, map_sum, map_smul, smul_add, Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, ← Finset.sum_coe_sort L2]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_smul]; rfl
    have haff_V1 : (∑ j : Fin n, lam (b j) • (pullAff 0 V₁.subtype (aj j) +
        ∑ g ∈ L1, boolToZ2 ((C.outputs j).mask ⟨(n + n) + g.1, by omega⟩) •
          pullAff 0 V₁.subtype (progWireFun C.prog ⟨(n + n) + g.1, by omega⟩))) ∈ affineSubspace ↥V₁ := by
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.add_mem _ (pullAff_mem_affine 0 V₁.subtype (haj j)) ?_)
      refine Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ ?_
      have hg1 := (Finset.mem_filter.mp hg).2
      exact hV1_aff ⟨(n + n) + g.1, by omega⟩ (by omega)
    let G : Fin m₂ → (↥V₁ →ₗ[ZMod 2] ↥V₁ →ₗ[ZMod 2] ZMod 2) :=
      fun idx => polarForm (hL2_quad (eL2.symm idx)).choose
    have hGrk : ∀ idx : Fin m₂, altRank (G idx) ≤ 2 := fun idx => (hL2_quad (eL2.symm idx)).choose_spec
    have hpol_eq : polarForm (pullAff_isQuad 0 ιK (fieldMulQuad_isQuad lam)) =
        ∑ idx : Fin m₂, (ψ₂ lam idx) • G idx := by
      ext x y
      change polarVal (pullAff 0 ιK (fieldMulQuad lam)) x y = _
      rw [hlam_eq, polarVal_add, polarVal_zero_of_mem_affine haff_V1 x y, zero_add,
          polarVal_finset_sum_smul]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, G, polarForm,
        LinearMap.coe_mk, AddHom.coe_mk, ψ₂]
      exact (Equiv.sum_comp eL2.symm fun g : ↥L2 =>
        Φ₂ lam g * polarVal (pullAff 0 V₁.subtype (progWireFun C.prog ⟨(n + n) + g.1.1, by omega⟩)) x y).symm
    have hge := hquad_V1_rk lam hlam0
    unfold quadRank at hge
    rw [hpol_eq] at hge
    have hle := altRank_linear_comb_le_two_weight G hGrk (ψ₂ lam)
    omega
  have hinj : Function.Injective ψ₂ := by
    rw [injective_iff_map_eq_zero]
    intro lam h0; by_contra hne
    have hge := hψ₂_dist lam hne
    rw [h0] at hge
    have hw0 : hammingWeight (0 : Fin m₂ → ZMod 2) = 0 := by unfold hammingWeight; simp
    omega
  have hC2_dim : Module.finrank (ZMod 2) (LinearMap.range ψ₂) = n := by
    rw [LinearMap.finrank_range_of_inj hinj, Subspace.dual_finrank_eq, hKdim]
  have hC2_dist : ∀ u ∈ LinearMap.range ψ₂, u ≠ 0 → n - m₁ ≤ hammingWeight u := by
    rintro _ ⟨lam, rfl⟩ hne
    exact hψ₂_dist lam (fun h0 => hne (by rw [h0, map_zero]))
  have hgries := griesmer_bound n (LinearMap.range ψ₂) hC2_dim hC2_dist
  have hd_pos : 1 ≤ n - m₁ := by omega
  have hlt : (n - m₁) - 1 < 2 ^ n := lt_of_lt_of_le (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hsum := griesmer_sum_eq (k := n) (d := n - m₁) hd_pos hlt
  have hpop := natPopcount_le_clog ((n - m₁) - 1)
  have hclog_mono : Nat.clog 2 ((n - m₁) - 1 + 1) ≤ Nat.clog 2 n := Nat.clog_mono_right 2 (by omega)
  omega

/-- **Track 3 Unified Headline (`fieldMulBool_depth2_layer_bottleneck` & `gf2nMul_depth2_layer_bottleneck`):**
Every multiplicative-depth-`≤ 2` circuit `C` computing `GF(2^n)` multiplication satisfies BOTH:
1. `progLayerCount C.prog 1 + progLayerCount C.prog 2 = C.mcSize`,
2. **Exact `2.5 n` jump:** `2 * C.mcSize + 4 < 5 * n → n - 1 ≤ progLayerCount C.prog 2`, AND
3. **Layer-1 Griesmer floor:** `3 * n ≤ C.mcSize + progLayerCount C.prog 1 + Nat.clog 2 n + 2`!
In particular, at `C.mcSize = (2 + ε) n` with `0 ≤ ε < 1/2`, BOTH layers are locked inside the razor-thin
balanced window `m₁ ∈ [(1 - ε) n - ⌈log₂ n⌉ - 2, (1 + ε) n + 1]`, `m₂ ∈ [n - 1, (1 + 2 ε) n + ⌈log₂ n⌉ + 2]`! -/
theorem fieldMulBool_depth2_layer_bottleneck {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (hn : 1 ≤ n) (b : Module.Basis (Fin n) (ZMod 2) K)
    (C : MCCircuit (n + n) n) (hC : C.computes (fieldMulBool b))
    (hd2 : mcCircuit_multDepth C ≤ 2) :
    (progLayerCount C.prog 1 + progLayerCount C.prog 2 = C.mcSize) ∧
    (2 * C.mcSize + 4 < 5 * n → n - 1 ≤ progLayerCount C.prog 2) ∧
    (3 * n ≤ C.mcSize + progLayerCount C.prog 1 + Nat.clog 2 n + 2) :=
  ⟨depth2_layer1_add_layer2_eq C.prog hd2,
   fieldMulBool_depth2_layer2_ge_n_sub_1 hn b C hC hd2,
   fieldMulBool_depth2_layer1_ge hn b C hC hd2⟩

theorem gf2nMul_depth2_layer_bottleneck {P : Polynomial (ZMod 2)} {n : ℕ}
    (hn : 1 ≤ n) (hP : Irreducible P) (hdeg : P.natDegree = n)
    (C : MCCircuit (n + n) n) (hC : C.computes (gf2nMul P n))
    (hd2 : mcCircuit_multDepth C ≤ 2) :
    (progLayerCount C.prog 1 + progLayerCount C.prog 2 = C.mcSize) ∧
    (2 * C.mcSize + 4 < 5 * n → n - 1 ≤ progLayerCount C.prog 2) ∧
    (3 * n ≤ C.mcSize + progLayerCount C.prog 1 + Nat.clog 2 n + 2) := by
  have : Fact (Irreducible P) := ⟨hP⟩
  let _ : Field (AdjoinRoot P) := AdjoinRoot.instField
  rcases gf2nMul_eq_fieldMulBool hP hdeg with ⟨b, hb⟩
  rw [hb] at hC
  exact fieldMulBool_depth2_layer_bottleneck hn b C hC hd2

end RhoFloor.FiniteFieldMulMCFloor
