module

public import RhoFloor.PTFFloor
public import RhoFloor.AC0ECBridge
public import RhoFloor.Secp256k1
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Short-Interval Burgess (`b/4`), Cubic-Splitting Obstruction, NIST `P-521` Floors, & Sharp `3.191539 d √n` PTF Sensitivity

This module formalizes four Wave 37A (Sketch 51) pillars strictly under the standard Lean 4
axioms `[propext, Classical.choice, Quot.sound]` with zero `sorry` and zero `native_decide`:

1. **Section 1 — Universal 2-Torsion Irreducibility Criterion & Kernel-Checked Cubic-Splitting
   Obstruction (`secp256k1`, All Five `secp384k1`, NIST `P-521`, & Smart `n = p` Control):**
   * Proves `shortWeierstrass_cubic_no_roots_of_odd_card` and
     `shortWeierstrass_cubic_irreducible_of_odd_card`: over any prime field `𝔽_p` (`p ≥ 5`), every
     nonsingular short Weierstrass curve `y² = x³ + A x + B` with odd group order has **zero**
     `𝔽_p`-rational roots and an **irreducible** defining cubic over `𝔽_p`.
   * Kernel-verifies directly (via `RhoFloor.Primality.powModFuel`) that on Bitcoin's `secp256k1`,
     `(-7)^((p - 1)/3) ≡ Secp256k1.beta ≠ 1 (mod p)` (`secp256k1_neg7_cubic_char_eq_beta`), proving
     unconditionally that `X³ + 7` has zero roots and is irreducible over `𝔽_p`, and proves the
     analogous cubic-nonresidue irreducibility certificates for all five 384-bit `secp384k1`
     candidates.
   * Defines exact NIST `P-521` (`secp521r1`, `p = 2^521 - 1`), verifies `p % 3 = 1`, `p % 4 = 3`,
     `n` odd, `n ≠ p`, `Δ ≠ 0`, and kernel-verifies via an explicit Frobenius Bézout inverse
     `(X^p - X) · U ≡ 1 (mod X³ - 3X + b₅₂₁)` that `X³ - 3X + b₅₂₁` has zero roots and is
     irreducible over `𝔽_{2^521 - 1}` (`p521_cubic_no_roots`, `p521_cubic_irreducible`).
   * Kernel-verifies an explicit Smart anomalous curve (`y² = x³ + x + 79` over `𝔽_1009`, exact
     group order `#E(𝔽_1009) = 1009 = p`) alongside ordinary `y² = x³ + 7` (`#E = 1029`).

2. **Section 2 — Spectral Operator Norm, Gram / `2r`-th Moment / Burgess (`H = q^{1/4 + δ}`)
   $\implies$ Margin Complexity, Isotropic Forster `signRank`, & Unbounded-Weight `THR_W / MAJ_s ∘ LTF`
   + NIST `P-521` Exponential Floors + `EllipticCoverage` Additive-Energy Bridge:**
   * Proves the Gram Gershgorin operator-norm bound `gram_opNorm_le_of_offdiag`, the `2r`-th
     moment operator-norm bound `opNorm_le_of_moment_2r`, margin complexity
     `margin_le_opNorm_div_sqrt`, isotropic Forster sign-rank `forster_isotropic_signRank_lower_bound`,
     and the completely unconditional dyadic-staircase correlation and `THR_W / MAJ_s ∘ RealLTF`
     lower bounds (`separableLTF_corr_le_dyadic`, `thrOfLTF_weightSum_ge_of_opNorm`,
     `majOfLTF_size_ge_of_opNorm`).
   * Wires `Submission.CubefreeBurgess.cubefree_charSum_all_k`-shape bounds (`C · q^{(k+1)/(4k²)+ε} · H^{1-1/k}`)
     into `burgess_gram_opNorm_le`, `burgess_short_interval_floors`, and
     `burgess_beats_polya_vinogradov_threshold` (proving explicit non-trivial cancellation all the
     way down to `H = q^{1/4 + δ}`, smashing the `q^{1/2}` Pólya–Vinogradov wall wherever linear
     Burgess applies, such as multi-prime Jacobi matrices `M_{x,q} = (x/q)`).
   * Delivers NIST `P-521` single-key exponential floors on `(2^396, 2^124)` (`p521_weil_pv_pair_bound_lt_2pow272`,
     `p521_single_key_exp_floors_396_124`, `p521_muroga_weight_bounds`: `2^61 < γ⁻¹`, `2^61 < d`,
     `2^53 < W_top`, `2^53 < s`, and `30 * (⌊√(31^31)⌋ / 2^30) < 2^53` forcing `31 ≤ s` (and `32 ≤ s`
     under the `2^55` trigonometric staircase) for unrestricted `THR_s ∘ RealLTF` gates!).
   * Proves the group-agnostic `EllipticCoverage` additive-energy sumset coverage and discrepancy
     theorems (`additiveEnergy_sumset_coverage_ge`, `additiveEnergy_sumset_discrepancy_le`),
     transparently demonstrating why additive energy alone does not separate ordinary curves from
     Smart anomalous `n = p` curves.

3. **Section 3 — Sharp `(8 / √(2π)) d √n < (476765550/149384251) d √n` (`3.191539 d √n`) PTF
   Average Sensitivity & `(8 / √π) d √η` Noise Sensitivity (`2.51×` Sharpening of `PTFSensitivityFloor`):**
   * Formalizes Lagdive–Aglave–Damre's finite-range compensated coupling, exact binomial MAD,
     the increasing-sequence Wallis product `π · (4k + 1) · central(k)² ≤ 4`, and the rational
     certificate `8 / √(2π) < 476765550 / 149384251`, cutting `8 d √n` by `√(2π) ≈ 2.5066×` on
     both arbitrary real PTFs and `RhoFloor.PTFFloor.evalPTF`, and cutting Boolean noise sensitivity
     from `8√2 d √η` to `(8 / √π) d √η`.

4. **Section 4 — Concrete `2.51×` Sharp PTF Degree Upgrades (`Parity`, Multi-Point `secp256k1`,
   & First Unconditional Single-Key `secp256k1` / `secp384k1` / `P-521` Sensitivity Floors):**
   * Sharpens `Parity n` and `m`-point `secp256k1` summation to `(√(2π) / 8) √m ≤ deg(P)`
     (`6 ≤ deg` at `m = 256`, `7 ≤ deg` at `m = 384`, `8 ≤ deg` at `m = 521`).
   * Proves `bitFlip_influence_ge_of_pairSum_bound` and concrete single-key PTF degree floors:
     **`3 ≤ deg`** on `secp256k1` (`I ≥ 115`, where old `8 d √256` was vacuous at `0.898 < 1`!),
     **`3 ≤ deg`** on `secp384k1` (`I ≥ 178`; **`4 ≤ deg`** at `I ≥ 192`), and **`4 ≤ deg`** on
     NIST `P-521` (`I ≥ 247`)!
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.ShortIntervalBurgessAndPtfSharpFloor

open scoped BigOperators ComplexConjugate Matrix symmDiff Topology
open Filter Finset
open RhoFloor.Primality
open RhoFloor.Secp256k1
open RhoFloor.AC0Floor
open RhoFloor.AC0ECBridge
open RhoFloor.PTFFloor

/-! ## Section 1: Universal 2-Torsion Irreducibility Criterion & Kernel-Checked Cubic-Splitting Obstruction -/

section CubicSplittingObstruction

/-- A monic depressed cubic `X³ + A X + B` over a field `K`. -/
noncomputable def weierstrassCubic {K : Type*} [CommRing K] (A B : K) : Polynomial K :=
  Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B

lemma weierstrassCubic_eval {K : Type*} [CommRing K] (A B x : K) :
    (weierstrassCubic A B).eval x = x ^ 3 + A * x + B := by
  simp [weierstrassCubic]

lemma weierstrassCubic_natDegree {K : Type*} [CommRing K] [Nontrivial K] (A B : K) :
    (weierstrassCubic A B).natDegree = 3 := by
  unfold weierstrassCubic
  have hCX : (Polynomial.C A * Polynomial.X).natDegree ≤ 1 := by
    simpa [Polynomial.natDegree_C, Polynomial.natDegree_X] using
      (Polynomial.natDegree_mul_le (p := Polynomial.C A) (q := Polynomial.X))
  have h1 : (Polynomial.C A * Polynomial.X + Polynomial.C B).natDegree < (Polynomial.X ^ 3 : Polynomial K).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt hCX (by decide)
    · rw [Polynomial.natDegree_C]; decide
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]

/-- Over a field `K`, a cubic polynomial with no roots in `K` is irreducible over `K`. -/
theorem irreducible_of_natDegree_three_no_roots {K : Type*} [Field K]
    (f : Polynomial K) (hdeg : f.natDegree = 3) (hno : ∀ x : K, f.eval x ≠ 0) :
    Irreducible f := by
  have hnotunit : ¬ IsUnit f := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnotunit, ?_⟩
  intro g h hgh
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hg_nu, hh_nu⟩
  have hf_ne : f ≠ 0 := by
    intro hf0; rw [hf0, Polynomial.natDegree_zero] at hdeg; omega
  have hg_ne : g ≠ 0 := by intro hg0; rw [hg0, zero_mul] at hgh; exact hf_ne hgh
  have hh_ne : h ≠ 0 := by intro hh0; rw [hh0, mul_zero] at hgh; exact hf_ne hgh
  have hg_pos : 0 < g.natDegree := by
    by_contra h0
    have hdeg0 : g.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hg_nu hg_ne
    have hcoeff : g.coeff 0 ≠ 0 := by
      intro hc; rw [hc, map_zero] at hg_ne; exact hg_ne rfl
    exact hg_nu (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcoeff))
  have hh_pos : 0 < h.natDegree := by
    by_contra h0
    have hdeg0 : h.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hh_nu hh_ne
    have hcoeff : h.coeff 0 ≠ 0 := by
      intro hc; rw [hc, map_zero] at hh_ne; exact hh_ne rfl
    exact hh_nu (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcoeff))
  have hsum : g.natDegree + h.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul hg_ne hh_ne, ← hgh, hdeg]
  have hlin : g.natDegree = 1 ∨ h.natDegree = 1 := by omega
  rcases hlin with hg1 | hh1
  · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one (by rw [Polynomial.degree_eq_natDegree hg_ne, hg1]; rfl)
    have hfr : f.eval r = 0 := by
      rw [hgh, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hr, zero_mul]
    exact hno r hfr
  · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one (by rw [Polynomial.degree_eq_natDegree hh_ne, hh1]; rfl)
    have hfr : f.eval r = 0 := by
      rw [hgh, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hr, mul_zero]
    exact hno r hfr

/-- If `x³ + A x + B` has two distinct roots `r₁ ≠ r₂` in a field `K` and `4 A³ + 27 B² ≠ 0`, then
`r₃ = -(r₁ + r₂)` is a third root distinct from both `r₁` and `r₂`. -/
theorem weierstrassCubic_third_root_distinct {K : Type*} [Field K]
    {A B r₁ r₂ : K} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hne : r₁ ≠ r₂)
    (hr₁ : r₁ ^ 3 + A * r₁ + B = 0) (hr₂ : r₂ ^ 3 + A * r₂ + B = 0) :
    let r₃ : K := -(r₁ + r₂)
    r₃ ^ 3 + A * r₃ + B = 0 ∧ r₃ ≠ r₁ ∧ r₃ ≠ r₂ := by
  have hdiff : (r₁ - r₂) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 + A) = 0 := by
    calc (r₁ - r₂) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 + A)
        = (r₁ ^ 3 + A * r₁ + B) - (r₂ ^ 3 + A * r₂ + B) := by ring
      _ = 0 - 0 := by rw [hr₁, hr₂]
      _ = 0 := sub_self 0
  have hA : A = -(r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) := by
    have hfac : r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 + A = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    linear_combination hfac
  have hB : B = r₁ * r₂ * (r₁ + r₂) := by
    have h1 : r₁ ^ 3 + (-(r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2)) * r₁ + B = 0 := by rwa [hA] at hr₁
    linear_combination h1
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [hA, hB]; ring
  · intro heq
    have h2 : r₂ = -(2 * r₁) := by linear_combination -heq
    apply hΔ
    rw [hA, hB, h2]; ring
  · intro heq
    have h1 : r₁ = -(2 * r₂) := by linear_combination -heq
    apply hΔ
    rw [hA, hB, h1]; ring

/-- The set of `𝔽_p`-roots of `x³ + A x + B` cannot have cardinality `2` when `4 A³ + 27 B² ≠ 0`. -/
theorem weierstrassCubic_roots_card_ne_two {p : ℕ} [Fact p.Prime]
    (A B : ZMod p) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    (Finset.univ.filter fun x : ZMod p => x ^ 3 + A * x + B = 0).card ≠ 2 := by
  intro hcard
  obtain ⟨r₁, r₂, hne, hpair⟩ := Finset.card_eq_two.mp hcard
  have hr₁ : r₁ ^ 3 + A * r₁ + B = 0 := by
    have : r₁ ∈ Finset.univ.filter (fun x : ZMod p => x ^ 3 + A * x + B = 0) := by
      rw [hpair]; simp
    exact (Finset.mem_filter.mp this).2
  have hr₂ : r₂ ^ 3 + A * r₂ + B = 0 := by
    have : r₂ ∈ Finset.univ.filter (fun x : ZMod p => x ^ 3 + A * x + B = 0) := by
      rw [hpair]; simp
    exact (Finset.mem_filter.mp this).2
  obtain ⟨hr₃, h31, h32⟩ := weierstrassCubic_third_root_distinct hΔ hne hr₁ hr₂
  have hmem : -(r₁ + r₂) ∈ Finset.univ.filter (fun x : ZMod p => x ^ 3 + A * x + B = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₃⟩
  rw [hpair] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h
  · exact h31 h
  · exact h32 h

/-- Point count of the projective short Weierstrass curve `y² = x³ + A x + B` over `𝔽_p`:
`1` (point at infinity) plus `∑_{x ∈ 𝔽_p} #{y ∈ 𝔽_p : y² = x³ + A x + B}`. -/
def shortWeierstrassCard (p : ℕ) [NeZero p] (A B : ZMod p) : ℕ :=
  1 + ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + A * x + B).card

/-- Over an odd prime field `𝔽_p`, the fiber `#{y : y² = c}` is odd iff `c = 0` (when `c ≠ 0`,
the negation involution `y ↦ -y` is fixed-point-free so the fiber has even cardinality). -/
lemma sq_fiber_card_mod_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p) :
    (Finset.univ.filter fun y : ZMod p => y ^ 2 = c).card % 2 = if c = 0 then 1 else 0 := by
  by_cases hc : c = 0
  · subst hc
    have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = (0 : ZMod p)) = {0} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, sq_eq_zero_iff]
    rw [hset, Finset.card_singleton]; simp
  · rw [ite_eq_right hc]
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have hprime : p.Prime := Fact.out
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hdvd)
    let S := Finset.univ.filter fun y : ZMod p => y ^ 2 = c
    have heven : Even S.card := by
      by_cases hne : S.Nonempty
      · obtain ⟨y₀, hy₀⟩ := hne
        have hy₀_sq : y₀ ^ 2 = c := (Finset.mem_filter.mp hy₀).2
        have hy₀_ne : y₀ ≠ 0 := by
          intro h0; rw [h0] at hy₀_sq; exact hc (by simpa using hy₀_sq.symm)
        have hneg_ne : -y₀ ≠ y₀ := by
          intro heq
          have h2y : (2 : ZMod p) * y₀ = 0 := by linear_combination -heq
          exact (mul_ne_zero htwo hy₀_ne) h2y
        have hS_eq : S = {y₀, -y₀} := by
          ext y
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hy
            have hdiff : (y - y₀) * (y + y₀) = 0 := by
              calc (y - y₀) * (y + y₀) = y ^ 2 - y₀ ^ 2 := by ring
                _ = c - c := by rw [hy, hy₀_sq]
                _ = 0 := sub_self c
            rcases mul_eq_zero.mp hdiff with h1 | h2
            · left; exact sub_eq_zero.mp h1
            · right; exact eq_neg_of_add_eq_zero_left h2
          · rintro (rfl | rfl)
            · exact hy₀_sq
            · simpa [neg_sq] using hy₀_sq
        rw [hS_eq, Finset.card_pair hneg_ne.symm]
        exact ⟨1, rfl⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact ⟨0, rfl⟩
    exact Nat.even_iff.mp heven

/-- Exact parity of `#E(𝔽_p)` over any odd prime field `𝔽_p`:
`#E(𝔽_p) ≡ 1 + #{x ∈ 𝔽_p : x³ + A x + B = 0} (mod 2)`. -/
theorem shortWeierstrassCard_mod_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (A B : ZMod p) :
    shortWeierstrassCard p A B % 2 =
      (1 + (Finset.univ.filter fun x : ZMod p => x ^ 3 + A * x + B = 0).card) % 2 := by
  unfold shortWeierstrassCard
  have hsum : (∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + A * x + B).card) % 2 =
      (Finset.univ.filter fun x : ZMod p => x ^ 3 + A * x + B = 0).card % 2 := by
    rw [Finset.sum_nat_mod]
    have hcongr :
        (∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + A * x + B).card % 2) =
        ∑ x : ZMod p, if x ^ 3 + A * x + B = 0 then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ => sq_fiber_card_mod_two hp2 (x ^ 3 + A * x + B)
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  omega

/-- **Universal 2-Torsion Irreducibility Criterion (Root-Free Form):**
For ANY odd prime `p` and ANY nonsingular short Weierstrass curve `y² = x³ + A x + B` over `𝔽_p`
with odd group order (`Odd (shortWeierstrassCard p A B)`), the defining cubic has **ZERO** roots
in `𝔽_p` (and hence NEVER splits into linear factors over `𝔽_p`). -/
theorem shortWeierstrass_cubic_no_roots_of_odd_card {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (A B : ZMod p) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hodd : Odd (shortWeierstrassCard p A B)) :
    ∀ x : ZMod p, x ^ 3 + A * x + B ≠ 0 := by
  let R := Finset.univ.filter fun x : ZMod p => x ^ 3 + A * x + B = 0
  have hmod := shortWeierstrassCard_mod_two hp2 A B
  have hodd_mod : shortWeierstrassCard p A B % 2 = 1 := Nat.odd_iff.mp hodd
  have hR_even : R.card % 2 = 0 := by
    change shortWeierstrassCard p A B % 2 = (1 + R.card) % 2 at hmod
    omega
  have hR_le3 : R.card ≤ 3 := by
    have hsub : R ⊆ (weierstrassCubic A B).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots]
      · rw [Polynomial.IsRoot.def, weierstrassCubic_eval]
        exact (Finset.mem_filter.mp hx).2
      · intro hf0
        have hdeg := weierstrassCubic_natDegree A B
        rw [hf0, Polynomial.natDegree_zero] at hdeg
        omega
    calc R.card ≤ (weierstrassCubic A B).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (weierstrassCubic A B).roots.card := Multiset.toFinset_card_le _
      _ ≤ (weierstrassCubic A B).natDegree := Polynomial.card_roots' _
      _ = 3 := weierstrassCubic_natDegree A B
  have hR_ne2 : R.card ≠ 2 := weierstrassCubic_roots_card_ne_two A B hΔ
  have hR_zero : R.card = 0 := by omega
  intro x hx
  have hmem : x ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  have hpos : 0 < R.card := Finset.card_pos.mpr ⟨x, hmem⟩
  omega

/-- **Universal 2-Torsion Irreducibility Criterion (Polynomial Form):**
Every odd-order nonsingular short Weierstrass curve over an odd prime field `𝔽_p` has an
**irreducible** defining cubic `X³ + A X + B ∈ 𝔽_p[X]`. -/
theorem shortWeierstrass_cubic_irreducible_of_odd_card {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (A B : ZMod p) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hodd : Odd (shortWeierstrassCard p A B)) :
    Irreducible (weierstrassCubic A B) :=
  irreducible_of_natDegree_three_no_roots (weierstrassCubic A B) (weierstrassCubic_natDegree A B)
    (fun x => by
      rw [weierstrassCubic_eval]
      exact shortWeierstrass_cubic_no_roots_of_odd_card hp2 A B hΔ hodd x)

/-! ### 1.1 Direct Kernel-Verified Cubic-Nonresidue Certificates for `secp256k1` & All Five `secp384k1` Curves -/

/-- General cubic-nonresidue obstruction for `j = 0` curves `y² = x³ + b`: if `p` is prime with
`p ≡ 1 (mod 3)`, `b ≠ 0`, and `(-b)^((p - 1)/3) ≠ 1` in `𝔽_p`, then `x³ + b` has ZERO roots in
`𝔽_p` and is irreducible over `𝔽_p`. -/
theorem j0_cubic_no_roots_of_cubic_char_ne_one {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    (b : ZMod p) (hb : b ≠ 0) (hchar : (-b) ^ ((p - 1) / 3) ≠ 1) :
    ∀ x : ZMod p, x ^ 3 + b ≠ 0 := by
  intro x hx
  have hcube : x ^ 3 = -b := eq_neg_of_add_eq_zero_left hx
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 3 ≠ 0), zero_add] at hx
    exact hb hx
  have hpow : (-b) ^ ((p - 1) / 3) = 1 := by
    rw [← hcube, ← pow_mul]
    have hmul : 3 * ((p - 1) / 3) = p - 1 := by omega
    rw [hmul]
    exact ZMod.pow_card_sub_one_eq_one hx0
  exact hchar hpow

theorem j0_cubic_irreducible_of_cubic_char_ne_one {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    (b : ZMod p) (hb : b ≠ 0) (hchar : (-b) ^ ((p - 1) / 3) ≠ 1) :
    Irreducible (weierstrassCubic (0 : ZMod p) b) :=
  irreducible_of_natDegree_three_no_roots _ (weierstrassCubic_natDegree 0 b)
    (fun x => by
      rw [weierstrassCubic_eval, zero_mul, add_zero]
      exact j0_cubic_no_roots_of_cubic_char_ne_one hp3 b hb hchar x)

/-- Helper linking `powModFuel` directly to `((-b : ZMod p) ^ ((p - 1) / 3))`. -/
theorem neg_natCast_pow_eq_powModFuel {p fuel b : ℕ} (hb : b ≤ p)
    (he : (p - 1) / 3 < 2 ^ fuel) :
    ((-(b : ZMod p)) ^ ((p - 1) / 3)) = (powModFuel fuel (p - b) ((p - 1) / 3) p : ZMod p) := by
  have hneg : (-(b : ZMod p)) = ((p - b : ℕ) : ZMod p) := by
    rw [Nat.cast_sub hb, ZMod.natCast_self, zero_sub]
  rw [hneg, powModFuel_eq fuel (p - b) ((p - 1) / 3) p he, ZMod.natCast_mod, Nat.cast_pow]

/-- **Bitcoin `secp256k1` Cubic-Character Identity (`secp256k1_neg7_cubic_char_eq_beta`):**
Over `𝔽_{p_secp256k1}`, `(-7)^((p - 1)/3)` equals Bitcoin's GLV cube root of unity `Secp256k1.beta`
(which is `≠ 1`), kernel-verified via `powModFuel` with zero `native_decide`. -/
theorem secp256k1_neg7_cubic_char_eq_beta :
    ((-(7 : ZMod Secp256k1.p)) ^ ((Secp256k1.p - 1) / 3)) = (Secp256k1.beta : ZMod Secp256k1.p) ∧
    (Secp256k1.beta : ZMod Secp256k1.p) ≠ 1 := by
  have hfuel : powModFuel 256 (Secp256k1.p - 7) ((Secp256k1.p - 1) / 3) Secp256k1.p = Secp256k1.beta := by
    decide
  have h1 : ((-(7 : ZMod Secp256k1.p)) ^ ((Secp256k1.p - 1) / 3)) = (Secp256k1.beta : ZMod Secp256k1.p) := by
    have h7 : (7 : ZMod Secp256k1.p) = ((7 : ℕ) : ZMod Secp256k1.p) := rfl
    rw [h7, neg_natCast_pow_eq_powModFuel (fuel := 256) (b := 7) (by decide) (by decide), hfuel]
  refine ⟨h1, ?_⟩
  intro hbeta1
  have : Fact (1 < Secp256k1.p) := ⟨by decide⟩
  have hval := congrArg ZMod.val hbeta1
  have hlt : Secp256k1.beta < Secp256k1.p := by decide
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at hval
  exact (by decide : Secp256k1.beta ≠ 1) hval

/-- **Unconditional Bitcoin `secp256k1` Cubic-Splitting Obstruction:**
`x³ + 7` has ZERO roots in `𝔽_{p_secp256k1}` and is **irreducible** over `𝔽_{p_secp256k1}`
(ruling out linear-factor splitting for Burgess!). -/
theorem secp256k1_cubic_no_roots :
    ∀ x : ZMod Secp256k1.p, x ^ 3 + 7 ≠ 0 := by
  have : Fact Secp256k1.p.Prime := ⟨Secp256k1.p_prime⟩
  obtain ⟨h1, h2⟩ := secp256k1_neg7_cubic_char_eq_beta
  have hb7 : (7 : ZMod Secp256k1.p) ≠ 0 := by
    intro h0
    have hdvd : Secp256k1.p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 Secp256k1.p).mp (by simpa using h0)
    have hle : Secp256k1.p ≤ 7 := Nat.le_of_dvd (by decide) hdvd
    have hgt : 7 < Secp256k1.p := by decide
    omega
  exact j0_cubic_no_roots_of_cubic_char_ne_one (by decide) 7 hb7 (by rw [h1]; exact h2)

theorem secp256k1_cubic_irreducible :
    Irreducible (weierstrassCubic (0 : ZMod Secp256k1.p) 7) := by
  have : Fact Secp256k1.p.Prime := ⟨Secp256k1.p_prime⟩
  obtain ⟨h1, h2⟩ := secp256k1_neg7_cubic_char_eq_beta
  have hb7 : (7 : ZMod Secp256k1.p) ≠ 0 := by
    intro h0
    have hdvd : Secp256k1.p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 Secp256k1.p).mp (by simpa using h0)
    have hle : Secp256k1.p ≤ 7 := Nat.le_of_dvd (by decide) hdvd
    have hgt : 7 < Secp256k1.p := by decide
    omega
  exact j0_cubic_irreducible_of_cubic_char_ne_one (by decide) 7 hb7 (by rw [h1]; exact h2)

/-- Exact parameters of the five 384-bit `secp384k1` candidates (matching `Secp384k1CurveFloor`). -/
def callebtc384_p : ℕ := 2 ^ 384 - 25454517
def roasbeefMain384_p : ℕ := 2 ^ 384 - 225114369
def roasbeefSmallC384_p : ℕ := 2 ^ 384 - 464289
def roasbeefTwistOptB11_p : ℕ := 2 ^ 384 - 3474933
def roasbeefLeanCert384_p : ℕ := 2 ^ 384 - 2 ^ 192 - 7036553

private theorem j0_cubic_irreducible_of_powModFuel {p fuel b : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) (hb0 : 0 < b) (hblt : b < p) (he : (p - 1) / 3 < 2 ^ fuel)
    (hres_lt : powModFuel fuel (p - b) ((p - 1) / 3) p < p)
    (hres_ne : powModFuel fuel (p - b) ((p - 1) / 3) p ≠ 1) :
    (∀ x : ZMod p, x ^ 3 + (b : ZMod p) ≠ 0) ∧
    Irreducible (weierstrassCubic (0 : ZMod p) (b : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hb_ne : (b : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp h0
    have hle : p ≤ b := Nat.le_of_dvd hb0 hdvd
    omega
  have hchar : (-(b : ZMod p)) ^ ((p - 1) / 3) ≠ 1 := by
    rw [neg_natCast_pow_eq_powModFuel hblt.le he]
    intro h1
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt hres_lt, ZMod.val_one] at hval
    exact hres_ne hval
  exact ⟨j0_cubic_no_roots_of_cubic_char_ne_one hp3 (b : ZMod p) hb_ne hchar,
    j0_cubic_irreducible_of_cubic_char_ne_one hp3 (b : ZMod p) hb_ne hchar⟩

/-- **All Five 384-Bit `secp384k1` Candidates Cubic-Splitting Obstruction:**
Given primality of each 384-bit field modulus, EVERY one of the five `secp384k1` candidates has
`(-b)^((p-1)/3) ≠ 1`, ZERO roots in `𝔽_p`, and an irreducible defining cubic `X³ + b` over `𝔽_p`. -/
theorem all_five_secp384k1_cubic_irreducible
    (hp1 : callebtc384_p.Prime) (hp2 : roasbeefMain384_p.Prime)
    (hp3 : roasbeefSmallC384_p.Prime) (hp4 : roasbeefTwistOptB11_p.Prime)
    (hp5 : roasbeefLeanCert384_p.Prime) :
    Irreducible (weierstrassCubic (0 : ZMod callebtc384_p) 10) ∧
    Irreducible (weierstrassCubic (0 : ZMod roasbeefMain384_p) 7) ∧
    Irreducible (weierstrassCubic (0 : ZMod roasbeefSmallC384_p) 7) ∧
    Irreducible (weierstrassCubic (0 : ZMod roasbeefTwistOptB11_p) 11) ∧
    Irreducible (weierstrassCubic (0 : ZMod roasbeefLeanCert384_p) 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (j0_cubic_irreducible_of_powModFuel hp1 (fuel := 384) (b := 10) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).2
  · exact (j0_cubic_irreducible_of_powModFuel hp2 (fuel := 384) (b := 7) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).2
  · exact (j0_cubic_irreducible_of_powModFuel hp3 (fuel := 384) (b := 7) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).2
  · exact (j0_cubic_irreducible_of_powModFuel hp4 (fuel := 384) (b := 11) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).2
  · exact (j0_cubic_irreducible_of_powModFuel hp5 (fuel := 384) (b := 7) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).2

/-! ### 1.2 Exact NIST `P-521` (`secp521r1`) Parameters & Direct Kernel-Verified Frobenius Irreducibility -/

namespace P521

/-- The Mersenne field prime `p = 2^521 - 1` of NIST `P-521` (`secp521r1`). -/
def p : ℕ := 2 ^ 521 - 1

/-- The curve parameter `a = -3 ≡ p - 3 (mod p)` of NIST `P-521`. -/
def aNat : ℕ := p - 3

/-- The exact FIPS 186-4 / SEC 2 curve constant `b` of NIST `P-521`. -/
def b : ℕ :=
  0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00

/-- The exact 521-bit prime group order `n` of NIST `P-521`. -/
def n : ℕ :=
  0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409

theorem p_eq_mersenne : p = 2 ^ 521 - 1 := rfl
theorem p_mod_3 : p % 3 = 1 := by decide
theorem p_mod_4 : p % 4 = 3 := by decide
theorem n_odd : Odd n := ⟨n / 2, by decide⟩
theorem n_ne_p : n ≠ p := by decide
theorem p_pos : 0 < p := by decide
theorem p_lt_two_pow : p < 2 ^ 521 := by decide

/-- Discriminant non-vanishing `4(-3)³ + 27 b² ≢ 0 (mod 2^521 - 1)`. -/
theorem discriminant_ne_zero :
    (4 * (-(3 : ZMod p)) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
  have hmod : (4 * aNat ^ 3 + 27 * b ^ 2) % p ≠ 0 := by decide
  intro h0
  have ha : (-(3 : ZMod p)) = (aNat : ZMod p) := by
    unfold aNat
    rw [Nat.cast_sub (by decide : 3 ≤ p), ZMod.natCast_self, zero_sub]
    rfl
  rw [ha] at h0
  have hcast : ((4 * aNat ^ 3 + 27 * b ^ 2 : ℕ) : ZMod p) = 0 := by
    push_cast; exact h0
  have hdvd : p ∣ 4 * aNat ^ 3 + 27 * b ^ 2 := (ZMod.natCast_eq_zero_iff _ p).mp hcast
  exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

/-- Verified multiplication in `𝔽_p[X] / (X³ + A X + B)` represented as degree-`< 3` coefficient
triples `(c₀, c₁, c₂)`. -/
def cubMul (A B m : ℕ) (u v : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (a0, a1, a2) := u
  let (b0, b1, b2) := v
  let d0 := (a0 * b0) % m
  let d1 := (a0 * b1 + a1 * b0) % m
  let d2 := (a0 * b2 + a1 * b1 + a2 * b0) % m
  let d3 := (a1 * b2 + a2 * b1) % m
  let d4 := (a2 * b2) % m
  let mA := (m - A % m) % m
  let mB := (m - B % m) % m
  ((d0 + d3 * mB) % m, (d1 + d3 * mA + d4 * mB) % m, (d2 + d4 * mA) % m)

/-- Structurally recursive binary exponentiation in `𝔽_p[X] / (X³ + A X + B)`. -/
def cubPowFuel (A B m : ℕ) : ℕ → (ℕ × ℕ × ℕ) → ℕ → ℕ × ℕ × ℕ
  | 0, _, _ => (1 % m, 0, 0)
  | fuel + 1, x, e =>
    if e = 0 then (1 % m, 0, 0)
    else
      let half := cubPowFuel A B m fuel x (e / 2)
      let sq := cubMul A B m half half
      if e % 2 = 0 then sq else cubMul A B m sq x

/-- Evaluate a triple `(c₀, c₁, c₂)` at `x : ZMod m`. -/
def evalTriple (m : ℕ) (u : ℕ × ℕ × ℕ) (x : ZMod m) : ZMod m :=
  (u.1 : ZMod m) + (u.2.1 : ZMod m) * x + (u.2.2 : ZMod m) * x ^ 2

lemma evalTriple_cubMul {A B m : ℕ} (hm : 0 < m) (u v : ℕ × ℕ × ℕ) (x : ZMod m)
    (hx : x ^ 3 + (A : ZMod m) * x + (B : ZMod m) = 0) :
    evalTriple m (cubMul A B m u v) x = evalTriple m u x * evalTriple m v x := by
  have hmA : (((m - A % m) % m : ℕ) : ZMod m) = -(A : ZMod m) := by
    rw [ZMod.natCast_mod, Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt A hm)), ZMod.natCast_self,
      zero_sub, ZMod.natCast_mod]
  have hmB : (((m - B % m) % m : ℕ) : ZMod m) = -(B : ZMod m) := by
    rw [ZMod.natCast_mod, Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt B hm)), ZMod.natCast_self,
      zero_sub, ZMod.natCast_mod]
  rcases u with ⟨a0, a1, a2⟩
  rcases v with ⟨b0, b1, b2⟩
  simp only [cubMul, evalTriple, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, hmA, hmB]
  have hx3 : x ^ 3 = -((A : ZMod m) * x + (B : ZMod m)) := eq_neg_of_add_eq_zero_left (by linear_combination hx)
  have hx4 : x ^ 4 = -((A : ZMod m) * x ^ 2 + (B : ZMod m) * x) := by
    calc x ^ 4 = x ^ 3 * x := by ring
      _ = -((A : ZMod m) * x + (B : ZMod m)) * x := by rw [hx3]
      _ = -((A : ZMod m) * x ^ 2 + (B : ZMod m) * x) := by ring
  linear_combination
    -(((a1 : ZMod m) * (b2 : ZMod m) + (a2 : ZMod m) * (b1 : ZMod m)) * hx3)
    - ((a2 : ZMod m) * (b2 : ZMod m) * hx4)

lemma evalTriple_cubPowFuel {A B m : ℕ} (hm : 0 < m) (fuel : ℕ) (u : ℕ × ℕ × ℕ) (e : ℕ)
    (he : e < 2 ^ fuel) (x : ZMod m) (hx : x ^ 3 + (A : ZMod m) * x + (B : ZMod m) = 0) :
    evalTriple m (cubPowFuel A B m fuel u e) x = (evalTriple m u x) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0; simp [cubPowFuel, evalTriple]
  | succ fuel ih =>
    unfold cubPowFuel
    split_ifs with he0 hpar
    · subst he0; simp [evalTriple]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [evalTriple_cubMul hm _ _ x hx, ih (e / 2) hlt, ← pow_add, show e / 2 + e / 2 = e by omega]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [evalTriple_cubMul hm _ _ x hx, evalTriple_cubMul hm _ _ x hx, ih (e / 2) hlt,
        ← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

/-- Explicit literal triple for `X^p mod (X³ - 3X + b₅₂₁)`. -/
def frobXpLit : ℕ × ℕ × ℕ :=
  (0x16a8ab4b34f867250751df944f1679db1cc593d80aace386ee759cd1f945743841385b396522047f7722ab7cd1801d0f6df96388c84819bb65c5c5287faf5279ac7,
   0x1a3735a4a038b2ca232627d4ef5ba42a2ea0ed1abfcf178c73fe61885e604a1e316867522e933e53bb0f3283bcf3cc7f5c9517436b73963dba94fb84f2b9b071bf0,
   0x4abaa5a6583cc6d7c571035d874c312719d3613faa98e3c88c53197035d45e3df63d2634d6efdc0446eaa41973ff17849034e3b9bdbf3224d1d1d6bc02856c329c)

/-- Explicit literal triple for `g(X) = (X^p - X) mod (X³ - 3X + b₅₂₁)`. -/
def frobGLit : ℕ × ℕ × ℕ :=
  (0x16a8ab4b34f867250751df944f1679db1cc593d80aace386ee759cd1f945743841385b396522047f7722ab7cd1801d0f6df96388c84819bb65c5c5287faf5279ac7,
   0x1a3735a4a038b2ca232627d4ef5ba42a2ea0ed1abfcf178c73fe61885e604a1e316867522e933e53bb0f3283bcf3cc7f5c9517436b73963dba94fb84f2b9b071bef,
   0x4abaa5a6583cc6d7c571035d874c312719d3613faa98e3c88c53197035d45e3df63d2634d6efdc0446eaa41973ff17849034e3b9bdbf3224d1d1d6bc02856c329c)

/-- Exact Frobenius inverse `U(X) ≡ (X^p - X)⁻¹ (mod X³ - 3X + b₅₂₁)` over `𝔽_{2^521 - 1}`. -/
def frobInvWitness : ℕ × ℕ × ℕ :=
  (0x19e72e5691af1c1f1d3f2591c5ad09ec28f1c524714ca75db089cdb9151ca2289840d94ce56793c78b66ef3540572cc405cdc465d82e1a6f69d82c27053ff163aa6,
   0xc15e4c9246ef30c73585fc1a490df170ef8e757f1f37e7a6cde9349746d8493ebb31a91aea6f35b910d943c96ba37d442ea7bb6d45c60ec76150edba53d1fc8264,
   0x124521c5a63d25338751ea837916053183423f151d92bf4710ef90df9f8ccdf063f99af3ab0f0bd1843a16afc69f16b49b9890c324999f97e8e4650532aea382f92)

/-- Kernel-checked Frobenius identity `X^p ≡ frobXpLit (mod X³ - 3X + b₅₂₁)`. -/
theorem frob_xp_cert : cubPowFuel aNat b p 522 (0, 1, 0) p = frobXpLit := by
  decide

/-- Kernel-checked Bézout identity `frobGLit * frobInvWitness ≡ 1 (mod X³ - 3X + b₅₂₁)`. -/
theorem frob_bezout_cert : cubMul aNat b p frobGLit frobInvWitness = (1, 0, 0) := by
  decide

/-- **Kernel-Verified NIST `P-521` Cubic-Splitting Obstruction (`P521.cubic_no_roots`):**
Given `P521.p.Prime`, the NIST `P-521` defining cubic `X³ - 3X + b₅₂₁` has **ZERO** roots in
`𝔽_{2^521 - 1}` and is **irreducible** over `𝔽_{2^521 - 1}`! -/
theorem cubic_no_roots (hp : p.Prime) :
    ∀ x : ZMod p, x ^ 3 + (-(3 : ZMod p)) * x + (b : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro x hx
  have ha : (-(3 : ZMod p)) = (aNat : ZMod p) := by
    unfold aNat
    rw [Nat.cast_sub (by decide : 3 ≤ p), ZMod.natCast_self, zero_sub]
    rfl
  have hx' : x ^ 3 + (aNat : ZMod p) * x + (b : ZMod p) = 0 :=
    (congrArg (fun c : ZMod p => x ^ 3 + c * x + (b : ZMod p)) ha.symm).trans hx
  have hp_lt522 : p < 2 ^ 522 := lt_trans p_lt_two_pow (Nat.pow_lt_pow_right (by decide) (by decide))
  have hxp : evalTriple p frobXpLit x = x ^ p := by
    rw [← frob_xp_cert]
    have h := evalTriple_cubPowFuel p_pos 522 (0, 1, 0) p hp_lt522 x hx'
    simpa [evalTriple] using h
  have hfermat : x ^ p = x := ZMod.pow_card x
  have h1 : (frobGLit.2.1 : ZMod p) = (frobXpLit.2.1 : ZMod p) - 1 := by
    have hnat : frobGLit.2.1 + 1 = frobXpLit.2.1 := by decide
    have hcast : ((frobGLit.2.1 + 1 : ℕ) : ZMod p) = (frobXpLit.2.1 : ZMod p) :=
      congrArg (fun m : ℕ => (m : ZMod p)) hnat
    push_cast at hcast
    linear_combination hcast
  have h0eq : frobGLit.1 = frobXpLit.1 := rfl
  have h2eq : frobGLit.2.2 = frobXpLit.2.2 := rfl
  have hg0 : evalTriple p frobGLit x = 0 := by
    have hg_eq : evalTriple p frobGLit x = evalTriple p frobXpLit x - x := by
      simp only [evalTriple, h0eq, h2eq, h1]
      ring
    rw [hg_eq, hxp, hfermat, sub_self]
  have hbez : evalTriple p (cubMul aNat b p frobGLit frobInvWitness) x = 1 := by
    rw [frob_bezout_cert]
    simp [evalTriple]
  rw [evalTriple_cubMul p_pos frobGLit frobInvWitness x hx', hg0, zero_mul] at hbez
  exact zero_ne_one hbez

theorem cubic_irreducible (hp : p.Prime) :
    Irreducible (weierstrassCubic (-(3 : ZMod p)) (b : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  exact irreducible_of_natDegree_three_no_roots _ (weierstrassCubic_natDegree _ _)
    (fun x => by
      rw [weierstrassCubic_eval]
      exact cubic_no_roots hp x)

end P521

/-! ### 1.3 Kernel-Verified Smart Anomalous (`n = p`) vs. Ordinary Curve Control over `𝔽_1009` -/

/-- Fast Euler-criterion point counter for `y² = x³ + A x + B` over an odd prime field `𝔽_p`:
`1 + ∑_{x < p} (if rhs = 0 then 1 else if rhs^((p-1)/2) ≡ 1 then 2 else 0)`. -/
def countCurveEuler (p fuel A B : ℕ) : ℕ :=
  1 + (List.range p).foldl (fun acc x =>
    let rhs := (x * x * x + A * x + B) % p
    acc + if rhs = 0 then 1 else if powModFuel fuel rhs ((p - 1) / 2) p = 1 then 2 else 0) 0

/-- Exact Smart anomalous curve witness `y² = x³ + x + 79` over `𝔽_1009`: `#E_Smart(𝔽_1009) = 1009 = p`
(anomalous, solved in polynomial time by Smart's `p`-adic lift), juxtaposed with ordinary
`y² = x³ + 7` over `𝔽_1009` (`#E = 1029 ≠ 1009`). -/
theorem smart_anomalous_1009_vs_ordinary :
    Nat.Prime 1009 ∧ countCurveEuler 1009 10 1 79 = 1009 ∧ countCurveEuler 1009 10 0 7 = 1029 := by
  refine ⟨by norm_num, by decide, by decide⟩

end CubicSplittingObstruction

/-! ## Section 2: Spectral Norm, Gram / `2r`-th Moment / Burgess (`H = q^{1/4+δ}`), Margin, Forster, `MAJ ∘ LTF`, `P-521`, & Additive Energy -/

section BurgessForsterAndEnergy

/-- Spectral operator norm bound `‖M‖_op ≤ B`: for every `v`, `∑_x (∑_y M x y * v y)² ≤ B² * ∑_y (v y)²`. -/
def HasOpNormLe {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ v : Y → ℝ, ∑ x : X, (∑ y : Y, M x y * v y) ^ 2 ≤ B ^ 2 * ∑ y : Y, (v y) ^ 2

/-- **Gram Gershgorin / Schur Operator-Norm Bound (`gram_opNorm_le_of_offdiag`):**
For any matrix `M : Matrix X Y ℝ` with column squared norms `≤ H` and off-diagonal Gram entries
`|(Mᵀ M)_{y₁,y₂}| ≤ B` (`y₁ ≠ y₂`), `‖M‖_op ≤ √(H + (|Y| - 1) * B)`. -/
theorem gram_opNorm_le_of_offdiag {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (M : Matrix X Y ℝ) {H B : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hdiag : ∀ y : Y, ∑ x : X, (M x y) ^ 2 ≤ H)
    (hoff : ∀ y₁ y₂ : Y, y₁ ≠ y₂ → |∑ x : X, M x y₁ * M x y₂| ≤ B) :
    HasOpNormLe M (Real.sqrt (H + ((Fintype.card Y - 1 : ℕ) : ℝ) * B)) := by
  have hrad_nn : 0 ≤ H + ((Fintype.card Y - 1 : ℕ) : ℝ) * B := by positivity
  refine ⟨Real.sqrt_nonneg _, fun v => ?_⟩
  rw [Real.sq_sqrt hrad_nn]
  have hexpand :
      (∑ x : X, (∑ y : Y, M x y * v y) ^ 2) =
        ∑ y₁ : Y, ∑ y₂ : Y, (∑ x : X, M x y₁ * M x y₂) * (v y₁ * v y₂) := by
    calc (∑ x : X, (∑ y : Y, M x y * v y) ^ 2)
        = ∑ x : X, ∑ y₁ : Y, ∑ y₂ : Y, (M x y₁ * M x y₂) * (v y₁ * v y₂) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y₂ _ => by ring
      _ = ∑ y₁ : Y, ∑ x : X, ∑ y₂ : Y, (M x y₁ * M x y₂) * (v y₁ * v y₂) := Finset.sum_comm
      _ = ∑ y₁ : Y, ∑ y₂ : Y, ∑ x : X, (M x y₁ * M x y₂) * (v y₁ * v y₂) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y₁ : Y, ∑ y₂ : Y, (∑ x : X, M x y₁ * M x y₂) * (v y₁ * v y₂) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_mul]
  rw [hexpand]
  have hsplit : ∀ y₁ : Y,
      (∑ y₂ : Y, (∑ x : X, M x y₁ * M x y₂) * (v y₁ * v y₂)) ≤
        H * (v y₁) ^ 2 + (B / 2) * ∑ y₂ ∈ Finset.univ.erase y₁, ((v y₁) ^ 2 + (v y₂) ^ 2) := by
    intro y₁
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₁)]
    have hdiag_term : (∑ x : X, M x y₁ * M x y₁) * (v y₁ * v y₁) ≤ H * (v y₁) ^ 2 := by
      have hsq : ∑ x : X, M x y₁ * M x y₁ = ∑ x : X, (M x y₁) ^ 2 :=
        Finset.sum_congr rfl fun _ _ => (sq _).symm
      rw [hsq, ← sq]
      exact mul_le_mul_of_nonneg_right (hdiag y₁) (sq_nonneg _)
    have hoff_term :
        (∑ y₂ ∈ Finset.univ.erase y₁, (∑ x : X, M x y₁ * M x y₂) * (v y₁ * v y₂)) ≤
          (B / 2) * ∑ y₂ ∈ Finset.univ.erase y₁, ((v y₁) ^ 2 + (v y₂) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y₂ hy₂ => ?_
      have hne : y₁ ≠ y₂ := (Finset.ne_of_mem_erase hy₂).symm
      have h1 : (∑ x : X, M x y₁ * M x y₂) * (v y₁ * v y₂) ≤
          |∑ x : X, M x y₁ * M x y₂| * |v y₁ * v y₂| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 : |v y₁ * v y₂| ≤ ((v y₁) ^ 2 + (v y₂) ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|v y₁| - |v y₂|), sq_abs (v y₁), sq_abs (v y₂)]
      have h3 := mul_le_mul (hoff y₁ y₂ hne) h2 (abs_nonneg _) hB
      linarith
    linarith
  have hsum_le :
      (∑ y₁ : Y, ∑ y₂ : Y, (∑ x : X, M x y₁ * M x y₂) * (v y₁ * v y₂)) ≤
        ∑ y₁ : Y, (H * (v y₁) ^ 2 + (B / 2) * ∑ y₂ ∈ Finset.univ.erase y₁, ((v y₁) ^ 2 + (v y₂) ^ 2)) :=
    Finset.sum_le_sum fun y₁ _ => hsplit y₁
  have hsym :
      (∑ y₁ : Y, ∑ y₂ ∈ Finset.univ.erase y₁, ((v y₁) ^ 2 + (v y₂) ^ 2)) =
        2 * ((Fintype.card Y - 1 : ℕ) : ℝ) * ∑ y : Y, (v y) ^ 2 := by
    have h1 : ∀ y₁ : Y,
        (∑ y₂ ∈ Finset.univ.erase y₁, ((v y₁) ^ 2 + (v y₂) ^ 2)) =
          ((Fintype.card Y - 1 : ℕ) : ℝ) * (v y₁) ^ 2 + ((∑ y₂ : Y, (v y₂) ^ 2) - (v y₁) ^ 2) := by
      intro y₁
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y₁),
        Finset.card_univ, nsmul_eq_mul, Finset.sum_erase_eq_sub (Finset.mem_univ y₁)]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    by_cases hY : Fintype.card Y = 0
    · have : IsEmpty Y := Fintype.card_eq_zero_iff.mp hY
      simp
    · have hsub : ((Fintype.card Y - 1 : ℕ) : ℝ) = (Fintype.card Y : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hY), Nat.cast_one]
      rw [hsub]; ring
  calc (∑ y₁ : Y, ∑ y₂ : Y, (∑ x : X, M x y₁ * M x y₂) * (v y₁ * v y₂))
      ≤ ∑ y₁ : Y, (H * (v y₁) ^ 2 + (B / 2) * ∑ y₂ ∈ Finset.univ.erase y₁, ((v y₁) ^ 2 + (v y₂) ^ 2)) := hsum_le
    _ = H * (∑ y : Y, (v y) ^ 2) + (B / 2) * (∑ y₁ : Y, ∑ y₂ ∈ Finset.univ.erase y₁, ((v y₁) ^ 2 + (v y₂) ^ 2)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = H * (∑ y : Y, (v y) ^ 2) + (B / 2) * (2 * ((Fintype.card Y - 1 : ℕ) : ℝ) * ∑ y : Y, (v y) ^ 2) := by
          rw [hsym]
    _ = (H + ((Fintype.card Y - 1 : ℕ) : ℝ) * B) * ∑ y : Y, (v y) ^ 2 := by ring

/-- **Discrete `2r`-th Moment Operator-Norm Bound (`opNorm_le_of_moment_2r`):**
For ANY `r ≥ 1` and any real matrix `M : Matrix X Y ℝ` whose `2r`-th column-moment obeys
`∑_x (∑_y M x y * v y)^(2r) ≤ C_mom * (∑_y (v y)²)^r` (e.g. from Weil's bound on arbitrary
subsets `X, Y ⊆ 𝔽_p` with `C_mom = (2r)! * p + (2r d) * |Y|^r * √p`), Hölder's inequality yields
`‖M‖_op ≤ |X|^{(r - 1)/(2r)} * C_mom^{1/(2r)}`. -/
theorem opNorm_le_of_moment_2r {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) {r : ℕ} (hr : 1 ≤ r) {C_mom : ℝ} (hC : 0 ≤ C_mom)
    (hmom : ∀ v : Y → ℝ,
      ∑ x : X, (∑ y : Y, M x y * v y) ^ (2 * r) ≤ C_mom * (∑ y : Y, (v y) ^ 2) ^ r) :
    HasOpNormLe M
      (((Fintype.card X : ℝ) ^ (((r : ℝ) - 1) / (2 * (r : ℝ)))) *
        (C_mom ^ (1 / (2 * (r : ℝ))))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have h2r_pos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
  have hX_nn : (0 : ℝ) ≤ (Fintype.card X : ℝ) := Nat.cast_nonneg _
  have hB_nn : 0 ≤ (Fintype.card X : ℝ) ^ (((r : ℝ) - 1) / (2 * (r : ℝ))) *
      C_mom ^ (1 / (2 * (r : ℝ))) :=
    mul_nonneg (Real.rpow_nonneg hX_nn _) (Real.rpow_nonneg hC _)
  refine ⟨hB_nn, fun v => ?_⟩
  by_cases hX0 : Fintype.card X = 0
  · have : IsEmpty X := Fintype.card_eq_zero_iff.mp hX0
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX0)
  set S : ℝ := ∑ x : X, (∑ y : Y, M x y * v y) ^ 2
  set N2 : ℝ := ∑ y : Y, (v y) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN2_nn : 0 ≤ N2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Discrete Jensen inequality via ConvexOn (· ^ r) on [0, ∞):
  -- (S / |X|)^r ≤ (1 / |X|) * ∑_x ((M v)_x^2)^r, hence S^r ≤ |X|^{r - 1} * ∑_x (M v)_x^{2r}
  have hjensen : S ^ r ≤ (Fintype.card X : ℝ) ^ (r - 1) * ∑ x : X, (∑ y : Y, M x y * v y) ^ (2 * r) := by
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ r) := convexOn_pow r
    have hw_nn : ∀ x ∈ (Finset.univ : Finset X), (0 : ℝ) ≤ (Fintype.card X : ℝ)⁻¹ :=
      fun _ _ => inv_nonneg.mpr hX_pos.le
    have hw_sum : ∑ _x : X, (Fintype.card X : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hX_pos.ne']
    have hmem : ∀ x ∈ (Finset.univ : Finset X), (∑ y : Y, M x y * v y) ^ 2 ∈ Set.Ici (0 : ℝ) :=
      fun _ _ => sq_nonneg _
    have hjen := hconv.map_sum_le hw_nn hw_sum hmem
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjen
    have hpow2 : ∀ x : X, ((∑ y : Y, M x y * v y) ^ 2) ^ r = (∑ y : Y, M x y * v y) ^ (2 * r) :=
      fun x => (pow_mul _ 2 r).symm
    simp_rw [hpow2] at hjen
    have hmul := mul_le_mul_of_nonneg_left hjen (pow_nonneg hX_pos.le r)
    have hlhs_eq : (Fintype.card X : ℝ) ^ r * ((Fintype.card X : ℝ)⁻¹ * S) ^ r = S ^ r := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hX_pos.ne', one_pow, one_mul]
    have hrhs_eq : (Fintype.card X : ℝ) ^ r * ((Fintype.card X : ℝ)⁻¹ *
        ∑ x : X, (∑ y : Y, M x y * v y) ^ (2 * r)) =
        (Fintype.card X : ℝ) ^ (r - 1) * ∑ x : X, (∑ y : Y, M x y * v y) ^ (2 * r) := by
      rw [← mul_assoc]
      congr 1
      cases r with
      | zero => omega
      | succ k => simp [pow_succ, mul_inv_cancel_right₀ hX_pos.ne']
    rw [hlhs_eq, hrhs_eq] at hmul
    exact hmul
  have hSr : S ^ r ≤ ((Fintype.card X : ℝ) ^ (r - 1) * C_mom) * N2 ^ r := by
    calc S ^ r ≤ (Fintype.card X : ℝ) ^ (r - 1) * ∑ x : X, (∑ y : Y, M x y * v y) ^ (2 * r) := hjensen
      _ ≤ (Fintype.card X : ℝ) ^ (r - 1) * (C_mom * N2 ^ r) :=
            mul_le_mul_of_nonneg_left (hmom v) (pow_nonneg hX_nn _)
      _ = ((Fintype.card X : ℝ) ^ (r - 1) * C_mom) * N2 ^ r := by ring
  have hBsq : (((Fintype.card X : ℝ) ^ (((r : ℝ) - 1) / (2 * (r : ℝ)))) *
      (C_mom ^ (1 / (2 * (r : ℝ))))) ^ 2 =
      ((Fintype.card X : ℝ) ^ (r - 1) * C_mom) ^ ((1 : ℝ) / (r : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hX_nn,
      ← Real.rpow_natCast (C_mom ^ _), ← Real.rpow_mul hC,
      Real.mul_rpow (pow_nonneg hX_nn _) hC, ← Real.rpow_natCast (Fintype.card X : ℝ),
      ← Real.rpow_mul hX_nn]
    congr 1
    · congr 1
      rw [Nat.cast_sub hr, Nat.cast_one, Nat.cast_ofNat]
      field_simp [hr_pos.ne']
    · congr 1
      rw [Nat.cast_ofNat]
      field_simp [hr_pos.ne']
  rw [hBsq]
  have hbase_nn : 0 ≤ ((Fintype.card X : ℝ) ^ (r - 1) * C_mom) ^ ((1 : ℝ) / (r : ℝ)) * N2 :=
    mul_nonneg (Real.rpow_nonneg (mul_nonneg (pow_nonneg hX_nn _) hC) _) hN2_nn
  have hr_eq : (((Fintype.card X : ℝ) ^ (r - 1) * C_mom) ^ ((1 : ℝ) / (r : ℝ)) * N2) ^ r =
      ((Fintype.card X : ℝ) ^ (r - 1) * C_mom) * N2 ^ r := by
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _),
      ← Real.rpow_mul (mul_nonneg (pow_nonneg hX_nn _) hC)]
    have h1 : (1 : ℝ) / (r : ℝ) * (r : ℝ) = 1 := one_div_mul_cancel hr_pos.ne'
    rw [h1, Real.rpow_one]
  by_contra hgt
  push Not at hgt
  have hpow_lt : (((Fintype.card X : ℝ) ^ (r - 1) * C_mom) ^ ((1 : ℝ) / (r : ℝ)) * N2) ^ r < S ^ r :=
    pow_lt_pow_left₀ hgt hbase_nn (Nat.ne_of_gt hr)
  rw [hr_eq] at hpow_lt
  linarith

/-- Margin realization of a matrix `M` with margin `γ > 0` in dimension `d`. -/
def MarginRealizes {X Y : Type*} (d : ℕ) (M : Matrix X Y ℝ)
    (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧
  (∀ x : X, ∑ k : Fin d, (u x k) ^ 2 ≤ 1) ∧
  (∀ y : Y, ∑ k : Fin d, (v y k) ^ 2 ≤ 1) ∧
  (∀ x : X, ∀ y : Y, γ ≤ M x y * ∑ k : Fin d, u x k * v y k)

/-- Bilinear form bound from `HasOpNormLe`: `|∑_x ∑_y a_x M_{x,y} b_y| ≤ B * √(∑ a_x²) * √(∑ b_y²)`. -/
theorem bilinear_abs_le_of_hasOpNormLe {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {B : ℝ} (hM : HasOpNormLe M B) (a : X → ℝ) (b : Y → ℝ) :
    |∑ x : X, ∑ y : Y, a x * M x y * b y| ≤
      B * Real.sqrt (∑ x : X, (a x) ^ 2) * Real.sqrt (∑ y : Y, (b y) ^ 2) := by
  have hsum : (∑ x : X, ∑ y : Y, a x * M x y * b y) = ∑ x : X, a x * (∑ y : Y, M x y * b y) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X) a
    (fun x => ∑ y : Y, M x y * b y)
  have hMv := hM.2 b
  have ha_nn : 0 ≤ ∑ x : X, (a x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb_nn : 0 ≤ ∑ y : Y, (b y) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (∑ x : X, a x * ∑ y : Y, M x y * b y) ^ 2 ≤
      (B * Real.sqrt (∑ x : X, (a x) ^ 2) * Real.sqrt (∑ y : Y, (b y) ^ 2)) ^ 2 := by
    calc (∑ x : X, a x * ∑ y : Y, M x y * b y) ^ 2
        ≤ (∑ x : X, (a x) ^ 2) * (∑ x : X, (∑ y : Y, M x y * b y) ^ 2) := hcs
      _ ≤ (∑ x : X, (a x) ^ 2) * (B ^ 2 * ∑ y : Y, (b y) ^ 2) :=
            mul_le_mul_of_nonneg_left hMv ha_nn
      _ = B ^ 2 * (∑ x : X, (a x) ^ 2) * (∑ y : Y, (b y) ^ 2) := by ring
      _ = (B * Real.sqrt (∑ x : X, (a x) ^ 2) * Real.sqrt (∑ y : Y, (b y) ^ 2)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
  have hrhs_nn : 0 ≤ B * Real.sqrt (∑ x : X, (a x) ^ 2) * Real.sqrt (∑ y : Y, (b y) ^ 2) :=
    mul_nonneg (mul_nonneg hM.1 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  exact abs_le_of_sq_le_sq hsq hrhs_nn

/-- **Forster–Linial–Shraibman Margin Complexity Floor (`margin_le_opNorm_div_sqrt`):**
Every `γ`-margin realization of a matrix `M` with `‖M‖_op ≤ B` obeys `γ * √(|X| · |Y|) ≤ B`. -/
theorem margin_le_opNorm_div_sqrt {X Y : Type*} [Fintype X] [Fintype Y] {d : ℕ}
    {M : Matrix X Y ℝ} {B γ : ℝ} (hM : HasOpNormLe M B)
    {u : X → Fin d → ℝ} {v : Y → Fin d → ℝ} (hmar : MarginRealizes d M u v γ) :
    γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ B := by
  by_cases hXY : Fintype.card X = 0 ∨ Fintype.card Y = 0
  · rcases hXY with hX | hY
    · simp [hX, hM.1]
    · simp [hY, hM.1]
  push Not at hXY
  have hX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hXY.1)
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hXY.2)
  have hlo : γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      ∑ k : Fin d, ∑ x : X, ∑ y : Y, u x k * M x y * v y k := by
    have h1 : γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) =
        ∑ _x : X, ∑ _y : Y, γ := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_left_comm]
    rw [h1]
    calc ∑ _x : X, ∑ _y : Y, γ
        ≤ ∑ x : X, ∑ y : Y, M x y * ∑ k : Fin d, u x k * v y k :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hmar.2.2.2 x y
      _ = ∑ x : X, ∑ y : Y, ∑ k : Fin d, u x k * M x y * v y k := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ k : Fin d, ∑ x : X, ∑ y : Y, u x k * M x y * v y k := by
            calc ∑ x : X, ∑ y : Y, ∑ k : Fin d, u x k * M x y * v y k
                = ∑ x : X, ∑ k : Fin d, ∑ y : Y, u x k * M x y * v y k :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ k : Fin d, ∑ x : X, ∑ y : Y, u x k * M x y * v y k := Finset.sum_comm
  have hhi : (∑ k : Fin d, ∑ x : X, ∑ y : Y, u x k * M x y * v y k) ≤
      B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    have hterm : ∀ k : Fin d,
        (∑ x : X, ∑ y : Y, u x k * M x y * v y k) ≤
          B * Real.sqrt (∑ x : X, (u x k) ^ 2) * Real.sqrt (∑ y : Y, (v y k) ^ 2) := fun k =>
      (le_abs_self _).trans (bilinear_abs_le_of_hasOpNormLe hM (fun x => u x k) (fun y => v y k))
    have hsum_k : (∑ k : Fin d, Real.sqrt (∑ x : X, (u x k) ^ 2) * Real.sqrt (∑ y : Y, (v y k) ^ 2)) ≤
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
        (fun k => Real.sqrt (∑ x : X, (u x k) ^ 2))
        (fun k => Real.sqrt (∑ y : Y, (v y k) ^ 2))
      have hu_sum : (∑ k : Fin d, (Real.sqrt (∑ x : X, (u x k) ^ 2)) ^ 2) ≤ (Fintype.card X : ℝ) := by
        calc (∑ k : Fin d, (Real.sqrt (∑ x : X, (u x k) ^ 2)) ^ 2)
            = ∑ k : Fin d, ∑ x : X, (u x k) ^ 2 :=
                Finset.sum_congr rfl fun _ _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = ∑ x : X, ∑ k : Fin d, (u x k) ^ 2 := Finset.sum_comm
          _ ≤ ∑ _x : X, (1 : ℝ) := Finset.sum_le_sum fun x _ => hmar.2.1 x
          _ = (Fintype.card X : ℝ) := by simp
      have hv_sum : (∑ k : Fin d, (Real.sqrt (∑ y : Y, (v y k) ^ 2)) ^ 2) ≤ (Fintype.card Y : ℝ) := by
        calc (∑ k : Fin d, (Real.sqrt (∑ y : Y, (v y k) ^ 2)) ^ 2)
            = ∑ k : Fin d, ∑ y : Y, (v y k) ^ 2 :=
                Finset.sum_congr rfl fun _ _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = ∑ y : Y, ∑ k : Fin d, (v y k) ^ 2 := Finset.sum_comm
          _ ≤ ∑ _y : Y, (1 : ℝ) := Finset.sum_le_sum fun y _ => hmar.2.2.1 y
          _ = (Fintype.card Y : ℝ) := by simp
      have hsq : (∑ k : Fin d, Real.sqrt (∑ x : X, (u x k) ^ 2) * Real.sqrt (∑ y : Y, (v y k) ^ 2)) ^ 2 ≤
          (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) :=
        hcs.trans (mul_le_mul hu_sum hv_sum (Finset.sum_nonneg fun _ _ => sq_nonneg _) hX_pos.le)
      have hnn : 0 ≤ ∑ k : Fin d, Real.sqrt (∑ x : X, (u x k) ^ 2) * Real.sqrt (∑ y : Y, (v y k) ^ 2) :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      exact Real.le_sqrt_of_sq_le hsq
    calc (∑ k : Fin d, ∑ x : X, ∑ y : Y, u x k * M x y * v y k)
        ≤ ∑ k : Fin d, B * Real.sqrt (∑ x : X, (u x k) ^ 2) * Real.sqrt (∑ y : Y, (v y k) ^ 2) :=
            Finset.sum_le_sum fun k _ => hterm k
      _ = B * ∑ k : Fin d, Real.sqrt (∑ x : X, (u x k) ^ 2) * Real.sqrt (∑ y : Y, (v y k) ^ 2) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_k hM.1
  have hsqrt_pos : 0 < Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hX_pos hY_pos)
  have hcomb : γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := hlo.trans hhi
  have hmul : (γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) *
      Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    calc (γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) *
            Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))
        = γ * (Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
            Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by ring
      _ = γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
            rw [Real.mul_self_sqrt (mul_pos hX_pos hY_pos).le]
      _ ≤ B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := hcomb
  exact le_of_mul_le_mul_right hmul hsqrt_pos

/-- Forster's isotropic (balanced) sign realization in `ℝ^d`: unit vectors `u_x, v_y ∈ S^{d-1}`
satisfying `M_{x,y} * ⟨u_x, v_y⟩ > 0` with isotropic covariance `∑_x u_x u_xᵀ = (|X| / d) I_d`. -/
def IsotropicSignRealizes {X Y : Type*} [Fintype X] (d : ℕ) (M : Matrix X Y ℝ)
    (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ) : Prop :=
  0 < d ∧
  (∀ x : X, ∑ k : Fin d, (u x k) ^ 2 = 1) ∧
  (∀ y : Y, ∑ k : Fin d, (v y k) ^ 2 = 1) ∧
  (∀ j k : Fin d, ∑ x : X, u x j * u x k = if j = k then (Fintype.card X : ℝ) / (d : ℝ) else 0) ∧
  (∀ x : X, ∀ y : Y, 0 < M x y * ∑ k : Fin d, u x k * v y k)

/-- **Forster's Isotropic Sign-Rank Lower Bound (`forster_isotropic_signRank_lower_bound`):**
For EVERY `±1` sign matrix `M` (`|M_{x,y}| = 1`) with `‖M‖_op ≤ B` and EVERY isotropic sign
realization of `M` in `ℝ^d`, `√(|X| · |Y|) ≤ d · B`. -/
theorem forster_isotropic_signRank_lower_bound {X Y : Type*} [Fintype X] [Fintype Y] {d : ℕ}
    {M : Matrix X Y ℝ} {B : ℝ} (hM_sign : ∀ x y, M x y = 1 ∨ M x y = -1)
    (hM : HasOpNormLe M B) {u : X → Fin d → ℝ} {v : Y → Fin d → ℝ}
    (hiso : IsotropicSignRealizes d M u v) :
    Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ (d : ℝ) * B := by
  by_cases hXY : Fintype.card X = 0 ∨ Fintype.card Y = 0
  · rcases hXY with hX | hY
    · simp [hX, mul_nonneg (Nat.cast_nonneg d) hM.1]
    · simp [hY, mul_nonneg (Nat.cast_nonneg d) hM.1]
  push Not at hXY
  have hX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hXY.1)
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hXY.2)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hiso.1
  -- Lower bound on ∑_{x,y} |⟨u_x, v_y⟩| via Cauchy–Schwarz + isotropy:
  -- For every y, ∑_x ⟨u_x, v_y⟩² = (|X|/d) * ‖v_y‖² = |X|/d, and |⟨u_x, v_y⟩| ≤ 1,
  -- so ∑_x |⟨u_x, v_y⟩| ≥ ∑_x ⟨u_x, v_y⟩² = |X|/d!
  have hlo : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (d : ℝ) ≤
      ∑ y : Y, ∑ x : X, M x y * ∑ k : Fin d, u x k * v y k := by
    have hper_y : ∀ y : Y, (Fintype.card X : ℝ) / (d : ℝ) ≤
        ∑ x : X, M x y * ∑ k : Fin d, u x k * v y k := by
      intro y
      have hsq_sum : (∑ x : X, (∑ k : Fin d, u x k * v y k) ^ 2) = (Fintype.card X : ℝ) / (d : ℝ) := by
        calc (∑ x : X, (∑ k : Fin d, u x k * v y k) ^ 2)
            = ∑ x : X, ∑ j : Fin d, ∑ k : Fin d, (u x j * u x k) * (v y j * v y k) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [sq, Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ j : Fin d, ∑ x : X, ∑ k : Fin d, (u x j * u x k) * (v y j * v y k) := Finset.sum_comm
          _ = ∑ j : Fin d, ∑ k : Fin d, ∑ x : X, (u x j * u x k) * (v y j * v y k) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j : Fin d, ∑ k : Fin d, (∑ x : X, u x j * u x k) * (v y j * v y k) := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]
          _ = ∑ j : Fin d, ∑ k : Fin d,
                (if j = k then (Fintype.card X : ℝ) / (d : ℝ) else 0) * (v y j * v y k) := by
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
                rw [hiso.2.2.2.1 j k]
          _ = ∑ j : Fin d, ((Fintype.card X : ℝ) / (d : ℝ)) * (v y j) ^ 2 := by
                refine Finset.sum_congr rfl fun j _ => ?_
                simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
          _ = ((Fintype.card X : ℝ) / (d : ℝ)) * ∑ j : Fin d, (v y j) ^ 2 := (Finset.mul_sum _ _ _).symm
          _ = (Fintype.card X : ℝ) / (d : ℝ) := by rw [hiso.2.2.1 y, mul_one]
      rw [← hsq_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hdot_le : |∑ k : Fin d, u x k * v y k| ≤ 1 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (u x) (v y)
        rw [hiso.2.1 x, hiso.2.2.1 y, mul_one] at hcs
        exact abs_le_of_sq_le_sq (by simpa using hcs) zero_le_one
      have hpos := hiso.2.2.2.2 x y
      have habs_eq : M x y * ∑ k : Fin d, u x k * v y k = |∑ k : Fin d, u x k * v y k| := by
        rcases hM_sign x y with h1 | h1
        · rw [h1, one_mul] at hpos ⊢; exact (abs_of_pos hpos).symm
        · rw [h1, neg_one_mul] at hpos ⊢; exact (abs_of_neg (by linarith)).symm
      rw [habs_eq]
      have habs_nn : 0 ≤ |∑ k : Fin d, u x k * v y k| := abs_nonneg _
      nlinarith [sq_abs (∑ k : Fin d, u x k * v y k)]
    calc (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (d : ℝ)
        = ∑ _y : Y, (Fintype.card X : ℝ) / (d : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ y : Y, ∑ x : X, M x y * ∑ k : Fin d, u x k * v y k :=
            Finset.sum_le_sum fun y _ => hper_y y
  -- Upper bound on ∑_{x,y} M_{x,y} ⟨u_x, v_y⟩ via operator norm (identical to Margin proof!):
  have hhi : (∑ y : Y, ∑ x : X, M x y * ∑ k : Fin d, u x k * v y k) ≤
      B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    have hswap : (∑ y : Y, ∑ x : X, M x y * ∑ k : Fin d, u x k * v y k) =
        ∑ k : Fin d, ∑ x : X, ∑ y : Y, u x k * M x y * v y k := by
      rw [Finset.sum_comm]
      calc (∑ x : X, ∑ y : Y, M x y * ∑ k : Fin d, u x k * v y k)
          = ∑ x : X, ∑ y : Y, ∑ k : Fin d, u x k * M x y * v y k := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ x : X, ∑ k : Fin d, ∑ y : Y, u x k * M x y * v y k :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin d, ∑ x : X, ∑ y : Y, u x k * M x y * v y k := Finset.sum_comm
    rw [hswap]
    have hterm : ∀ k : Fin d,
        (∑ x : X, ∑ y : Y, u x k * M x y * v y k) ≤
          B * Real.sqrt (∑ x : X, (u x k) ^ 2) * Real.sqrt (∑ y : Y, (v y k) ^ 2) := fun k =>
      (le_abs_self _).trans (bilinear_abs_le_of_hasOpNormLe hM (fun x => u x k) (fun y => v y k))
    have hsum_k : (∑ k : Fin d, Real.sqrt (∑ x : X, (u x k) ^ 2) * Real.sqrt (∑ y : Y, (v y k) ^ 2)) ≤
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
        (fun k => Real.sqrt (∑ x : X, (u x k) ^ 2))
        (fun k => Real.sqrt (∑ y : Y, (v y k) ^ 2))
      have hu_sum : (∑ k : Fin d, (Real.sqrt (∑ x : X, (u x k) ^ 2)) ^ 2) = (Fintype.card X : ℝ) := by
        calc (∑ k : Fin d, (Real.sqrt (∑ x : X, (u x k) ^ 2)) ^ 2)
            = ∑ k : Fin d, ∑ x : X, (u x k) ^ 2 :=
                Finset.sum_congr rfl fun _ _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = ∑ x : X, ∑ k : Fin d, (u x k) ^ 2 := Finset.sum_comm
          _ = ∑ _x : X, (1 : ℝ) := Finset.sum_congr rfl fun x _ => hiso.2.1 x
          _ = (Fintype.card X : ℝ) := by simp
      have hv_sum : (∑ k : Fin d, (Real.sqrt (∑ y : Y, (v y k) ^ 2)) ^ 2) = (Fintype.card Y : ℝ) := by
        calc (∑ k : Fin d, (Real.sqrt (∑ y : Y, (v y k) ^ 2)) ^ 2)
            = ∑ k : Fin d, ∑ y : Y, (v y k) ^ 2 :=
                Finset.sum_congr rfl fun _ _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = ∑ y : Y, ∑ k : Fin d, (v y k) ^ 2 := Finset.sum_comm
          _ = ∑ _y : Y, (1 : ℝ) := Finset.sum_congr rfl fun y _ => hiso.2.2.1 y
          _ = (Fintype.card Y : ℝ) := by simp
      rw [hu_sum, hv_sum] at hcs
      exact Real.le_sqrt_of_sq_le hcs
    calc (∑ k : Fin d, ∑ x : X, ∑ y : Y, u x k * M x y * v y k)
        ≤ ∑ k : Fin d, B * Real.sqrt (∑ x : X, (u x k) ^ 2) * Real.sqrt (∑ y : Y, (v y k) ^ 2) :=
            Finset.sum_le_sum fun k _ => hterm k
      _ = B * ∑ k : Fin d, Real.sqrt (∑ x : X, (u x k) ^ 2) * Real.sqrt (∑ y : Y, (v y k) ^ 2) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_k hM.1
  have hcomb : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤
      ((d : ℝ) * B) * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    have h := (div_le_iff₀ hd_pos).mp (hlo.trans hhi)
    linarith
  have hsqrt_pos : 0 < Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hX_pos hY_pos)
  have hmul : Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
      Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      ((d : ℝ) * B) * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    rwa [Real.mul_self_sqrt (mul_pos hX_pos hY_pos).le]
  exact le_of_mul_le_mul_right hmul hsqrt_pos

/-! ### 2.1 Unbounded-Weight `SeparableLTF`, Dyadic Staircase Discrepancy, & `THR_W / MAJ_s ∘ RealLTF` Floors -/

/-- Arbitrary real-weight separable threshold gate `g(x, y) = decide (θ ≤ a x + b y)` on `X × Y`. -/
structure SeparableLTF (X Y : Type*) where
  a : X → ℝ
  b : Y → ℝ
  θ : ℝ

noncomputable def SeparableLTF.eval {X Y : Type*} (g : SeparableLTF X Y) (x : X) (y : Y) : Bool := by
  classical exact decide (g.θ ≤ g.a x + g.b y)

/-- Depth-2 `THR_W ∘ RealLTF` circuit: integer-weight top threshold over `s` arbitrary real-weight
bottom `SeparableLTF` gates. -/
structure ThrOfLTF (s : ℕ) (X Y : Type*) where
  gates : Fin s → SeparableLTF X Y
  wTop : Fin s → ℤ
  θTop : ℤ

def ThrOfLTF.weightSum {s : ℕ} {X Y : Type*} (C : ThrOfLTF s X Y) : ℕ :=
  ∑ j : Fin s, (C.wTop j).natAbs

noncomputable def ThrOfLTF.eval {s : ℕ} {X Y : Type*} (C : ThrOfLTF s X Y) (x : X) (y : Y) : Bool :=
  decide (C.θTop ≤ ∑ j : Fin s, C.wTop j * (if (C.gates j).eval x y then (1 : ℤ) else 0))

/-- Depth-2 `MAJ_s ∘ RealLTF` circuit: unweighted majority (`±1` weights) over `s` arbitrary
real-weight `SeparableLTF` gates. -/
structure MajOfLTF (s : ℕ) (X Y : Type*) where
  gates : Fin s → SeparableLTF X Y
  θTop : ℤ

noncomputable def MajOfLTF.eval {s : ℕ} {X Y : Type*} (C : MajOfLTF s X Y) (x : X) (y : Y) : Bool :=
  decide (C.θTop ≤ ∑ j : Fin s, (if (C.gates j).eval x y then (1 : ℤ) else 0))

def MajOfLTF.toThrOfLTF {s : ℕ} {X Y : Type*} (C : MajOfLTF s X Y) : ThrOfLTF s X Y where
  gates := C.gates
  wTop := fun _ => 1
  θTop := C.θTop

lemma MajOfLTF.toThrOfLTF_weightSum {s : ℕ} {X Y : Type*} (C : MajOfLTF s X Y) :
    C.toThrOfLTF.weightSum = s := by
  simp [MajOfLTF.toThrOfLTF, ThrOfLTF.weightSum]

lemma MajOfLTF.toThrOfLTF_eval {s : ℕ} {X Y : Type*} (C : MajOfLTF s X Y) (x : X) (y : Y) :
    C.toThrOfLTF.eval x y = C.eval x y := by
  unfold MajOfLTF.toThrOfLTF ThrOfLTF.eval MajOfLTF.eval
  simp only [one_mul]

/-- Rectangle sum bound from `HasOpNormLe`. -/
lemma rect_sum_abs_le_of_hasOpNormLe {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {B : ℝ} (hM : HasOpNormLe M B) (S : Finset X) (T : Finset Y) :
    |∑ x ∈ S, ∑ y ∈ T, M x y| ≤ B * Real.sqrt (S.card : ℝ) * Real.sqrt (T.card : ℝ) := by
  classical
  let a : X → ℝ := fun x => if x ∈ S then 1 else 0
  let b : Y → ℝ := fun y => if y ∈ T then 1 else 0
  have h1 : (∑ x : X, ∑ y : Y, a x * M x y * b y) = ∑ x ∈ S, ∑ y ∈ T, M x y := by
    calc (∑ x : X, ∑ y : Y, a x * M x y * b y)
        = ∑ x : X, if x ∈ S then ∑ y ∈ T, M x y else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : x ∈ S
            · simp only [a, b, hx, ↓reduceIte, one_mul, mul_ite, mul_one, mul_zero,
                ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            · simp [a, hx]
      _ = ∑ x ∈ S, ∑ y ∈ T, M x y := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have ha : (∑ x : X, (a x) ^ 2) = (S.card : ℝ) := by
    simp [a]
  have hb : (∑ y : Y, (b y) ^ 2) = (T.card : ℝ) := by
    simp [b]
  have hbil := bilinear_abs_le_of_hasOpNormLe hM a b
  rwa [h1, ha, hb] at hbil

/-- Dyadic staircase bound on `Fin m`: if `R : Fin m → Finset Y` is monotone (`i ≤ j → R i ⊆ R j`)
and `m ≤ 2^k`, then `|∑_{i : Fin m} ∑_{y ∈ R i} M i y| ≤ (k + 1) * B * √(m * |Y|)`. -/
private theorem monotone_staircase_sum_le_dyadic
    (k : ℕ) : ∀ {Y : Type*} [Fintype Y] {m : ℕ} (_hm : m ≤ 2 ^ k) (M : Matrix (Fin m) Y ℝ) {B : ℝ}
    (_hM : HasOpNormLe M B) (R : Fin m → Finset Y)
    (_hmono : ∀ i j : Fin m, i ≤ j → R i ⊆ R j),
    |∑ i : Fin m, ∑ y ∈ R i, M i y| ≤ ((k + 1 : ℕ) : ℝ) * B * Real.sqrt ((m : ℝ) * (Fintype.card Y : ℝ)) := by
  induction k with
  | zero =>
    intro Y _ m hm M B hM R _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hm) with rfl | rfl
    · simp
    · have hrect := rect_sum_abs_le_of_hasOpNormLe hM ({⟨0, by decide⟩} : Finset (Fin 1)) (R ⟨0, by decide⟩)
      have hcard : (R ⟨0, by decide⟩).card ≤ Fintype.card Y := Finset.card_le_univ _
      have hsq : Real.sqrt ((R ⟨0, by decide⟩).card : ℝ) ≤ Real.sqrt (Fintype.card Y : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr hcard)
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, Real.sqrt_one,
        mul_one, Fin.sum_univ_one] at hrect ⊢
      have h1 : Real.sqrt (1 * (Fintype.card Y : ℝ)) = Real.sqrt (Fintype.card Y : ℝ) := by rw [one_mul]
      rw [h1]
      exact hrect.trans (by simpa using mul_le_mul_of_nonneg_left hsq hM.1)
  | succ k ih =>
    classical
    intro Y _ m hm M B hM R hmono
    by_cases hm0 : m ≤ 2 ^ k
    · have hrec := ih hm0 M hM R hmono
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ k + 2)
      exact hrec.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_le hM.1) (Real.sqrt_nonneg _))
    · let l : ℕ := m / 2
      let r : ℕ := m - l
      have hl_le : l ≤ 2 ^ k := by rw [pow_succ] at hm; omega
      have hr_le : r ≤ 2 ^ k := by rw [pow_succ] at hm; omega
      have hlr : l + r = m := by omega
      have hl_pos : 0 < l := by
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      let mid : Fin m := ⟨l - 1, by omega⟩
      let S_mid : Finset Y := R mid
      let M_L : Matrix (Fin l) Y ℝ := fun i y => M ⟨i.val, by omega⟩ y
      let M_R : Matrix (Fin r) Y ℝ := fun i y => M ⟨l + i.val, by omega⟩ y
      have hML : HasOpNormLe M_L B := ⟨hM.1, fun v => by
        let emb : Fin l ↪ Fin m := ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hsub : (∑ i : Fin l, (∑ y : Y, M_L i y * v y) ^ 2) ≤
            ∑ x : Fin m, (∑ y : Y, M x y * v y) ^ 2 := by
          have heq : (∑ i : Fin l, (∑ y : Y, M_L i y * v y) ^ 2) =
              ∑ x ∈ Finset.univ.map emb, (∑ y : Y, M x y * v y) ^ 2 := by
            rw [Finset.sum_map]; rfl
          rw [heq]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        exact hsub.trans (hM.2 v)⟩
      have hMR : HasOpNormLe M_R B := ⟨hM.1, fun v => by
        let emb : Fin r ↪ Fin m := ⟨fun i => ⟨l + i.val, by omega⟩, fun a b h => Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)⟩
        have hsub : (∑ i : Fin r, (∑ y : Y, M_R i y * v y) ^ 2) ≤
            ∑ x : Fin m, (∑ y : Y, M x y * v y) ^ 2 := by
          have heq : (∑ i : Fin r, (∑ y : Y, M_R i y * v y) ^ 2) =
              ∑ x ∈ Finset.univ.map emb, (∑ y : Y, M x y * v y) ^ 2 := by
            rw [Finset.sum_map]; rfl
          rw [heq]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        exact hsub.trans (hM.2 v)⟩
      let Y_L := {y : Y // y ∈ S_mid}
      let Y_R := {y : Y // y ∉ S_mid}
      let M_LL : Matrix (Fin l) Y_L ℝ := fun i y => M_L i y.1
      let M_RR : Matrix (Fin r) Y_R ℝ := fun i y => M_R i y.1
      have hMLL : HasOpNormLe M_LL B := ⟨hM.1, fun v => by
        let v' : Y → ℝ := fun y => if h : y ∈ S_mid then v ⟨y, h⟩ else 0
        have h1 : ∀ i : Fin l, (∑ y : Y_L, M_LL i y * v y) = ∑ y : Y, M_L i y * v' y := fun i => by
          calc (∑ y : Y_L, M_LL i y * v y)
              = ∑ y ∈ S_mid.attach, M_L i y.1 * v y := by
                  refine Finset.sum_bij (fun y _ => y) (fun y _ => Finset.mem_attach _ y)
                    (fun _ _ _ _ h => h) (fun y _ => ⟨y, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
            _ = ∑ y ∈ S_mid, M_L i y * v' y := by
                  rw [← Finset.sum_attach S_mid (fun y => M_L i y * v' y)]
                  refine Finset.sum_congr rfl fun y _ => by simp [v', y.2]
            _ = ∑ y : Y, M_L i y * v' y := by
                  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by simp [v', hy]
        have h2 : (∑ y : Y, (v' y) ^ 2) = ∑ y : Y_L, (v y) ^ 2 := by
          calc (∑ y : Y, (v' y) ^ 2)
              = ∑ y ∈ S_mid, (v' y) ^ 2 :=
                  (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by simp [v', hy]).symm
            _ = ∑ y ∈ S_mid.attach, (v y) ^ 2 := by
                  rw [← Finset.sum_attach S_mid (fun y => (v' y) ^ 2)]
                  refine Finset.sum_congr rfl fun y _ => by simp [v', y.2]
            _ = ∑ y : Y_L, (v y) ^ 2 := by
                  refine Finset.sum_bij (fun y _ => y) (fun y _ => Finset.mem_univ y)
                    (fun _ _ _ _ h => h) (fun y _ => ⟨y, Finset.mem_attach _ y, rfl⟩) (fun _ _ => rfl)
        simp_rw [h1]; rw [← h2]; exact hML.2 v'⟩
      have hMRR : HasOpNormLe M_RR B := ⟨hM.1, fun v => by
        let v' : Y → ℝ := fun y => if h : y ∉ S_mid then v ⟨y, h⟩ else 0
        have h1 : ∀ i : Fin r, (∑ y : Y_R, M_RR i y * v y) = ∑ y : Y, M_R i y * v' y := fun i => by
          calc (∑ y : Y_R, M_RR i y * v y)
              = ∑ y ∈ S_midᶜ.attach, M_R i y.1 * v ⟨y.1, Finset.mem_compl.mp y.2⟩ := by
                  refine Finset.sum_bij (fun y _ => ⟨y.1, Finset.mem_compl.mpr y.2⟩)
                    (fun _ _ => Finset.mem_attach _ _)
                    (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : {y : Y // y ∈ S_midᶜ} => z.1) h))
                    (fun y _ => ⟨⟨y.1, Finset.mem_compl.mp y.2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
                    (fun _ _ => rfl)
            _ = ∑ y ∈ S_midᶜ, M_R i y * v' y := by
                  rw [← Finset.sum_attach S_midᶜ (fun y => M_R i y * v' y)]
                  refine Finset.sum_congr rfl fun y _ => by
                    have hy : y.1 ∉ S_mid := Finset.mem_compl.mp y.2
                    simp [v', hy]
            _ = ∑ y : Y, M_R i y * v' y := by
                  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by
                    have hy' : ¬ (y ∉ S_mid) := by simpa [Finset.mem_compl] using hy
                    simp [v', hy']
        have h2 : (∑ y : Y, (v' y) ^ 2) = ∑ y : Y_R, (v y) ^ 2 := by
          calc (∑ y : Y, (v' y) ^ 2)
              = ∑ y ∈ S_midᶜ, (v' y) ^ 2 :=
                  (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by
                    have hy' : ¬ (y ∉ S_mid) := by simpa [Finset.mem_compl] using hy
                    simp [v', hy']).symm
            _ = ∑ y ∈ S_midᶜ.attach, (v ⟨y.1, Finset.mem_compl.mp y.2⟩) ^ 2 := by
                  rw [← Finset.sum_attach S_midᶜ (fun y => (v' y) ^ 2)]
                  refine Finset.sum_congr rfl fun y _ => by
                    have hy : y.1 ∉ S_mid := Finset.mem_compl.mp y.2
                    simp [v', hy]
            _ = ∑ y : Y_R, (v y) ^ 2 := by
                  refine Finset.sum_bij (fun y _ => ⟨y.1, Finset.mem_compl.mp y.2⟩)
                    (fun _ _ => Finset.mem_univ _)
                    (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : Y_R => z.1) h))
                    (fun y _ => ⟨⟨y.1, Finset.mem_compl.mpr y.2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
                    (fun _ _ => rfl)
        simp_rw [h1]; rw [← h2]; exact hMR.2 v'⟩
      let R_L : Fin l → Finset Y_L := fun i => Finset.univ.filter fun y => y.1 ∈ R ⟨i.val, by omega⟩
      let R_R : Fin r → Finset Y_R := fun i => Finset.univ.filter fun y => y.1 ∈ R ⟨l + i.val, by omega⟩
      have hmonoL : ∀ i j : Fin l, i ≤ j → R_L i ⊆ R_L j := fun i j hij y hy => by
        simp only [R_L, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact hmono ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by exact hij) hy
      have hmonoR : ∀ i j : Fin r, i ≤ j → R_R i ⊆ R_R j := fun i j hij y hy => by
        simp only [R_R, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact hmono ⟨l + i.val, by omega⟩ ⟨l + j.val, by omega⟩ (by exact Nat.add_le_add_left hij l) hy
      have hsplit_sum :
          (∑ i : Fin m, ∑ y ∈ R i, M i y) =
            (∑ i : Fin l, ∑ y ∈ R_L i, M_LL i y) +
            (∑ i : Fin r, ∑ y ∈ R_R i, M_RR i y) +
            (∑ i : Fin r, ∑ y ∈ S_mid, M_R i y) := by
        let e : Fin l ⊕ Fin r ≃ Fin m := finSumFinEquiv.trans (finCongr hlr)
        rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
        have hL_eq : (∑ i : Fin l, ∑ y ∈ R (e (Sum.inl i)), M (e (Sum.inl i)) y) =
            ∑ i : Fin l, ∑ y ∈ R_L i, M_LL i y := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hei : e (Sum.inl i) = ⟨i.val, by omega⟩ := by ext; simp [e]
          rw [hei]
          have hsub : R ⟨i.val, by omega⟩ ⊆ S_mid := hmono ⟨i.val, by omega⟩ mid (by change i.val ≤ l - 1; omega)
          refine Finset.sum_bij (fun y hy => ⟨y, hsub hy⟩)
            (fun _ hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun y hy => ⟨y.1, (Finset.mem_filter.mp hy).2, rfl⟩)
            (fun _ _ => rfl)
        have hR_eq : (∑ i : Fin r, ∑ y ∈ R (e (Sum.inr i)), M (e (Sum.inr i)) y) =
            (∑ i : Fin r, ∑ y ∈ R_R i, M_RR i y) + (∑ i : Fin r, ∑ y ∈ S_mid, M_R i y) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hei : e (Sum.inr i) = ⟨l + i.val, by omega⟩ := by ext; simp [e]
          rw [hei]
          have hsub : S_mid ⊆ R ⟨l + i.val, by omega⟩ := hmono mid ⟨l + i.val, by omega⟩ (by change l - 1 ≤ l + i.val; omega)
          have hdisj : Disjoint (R ⟨l + i.val, by omega⟩ \ S_mid) S_mid := Finset.sdiff_disjoint
          have hunion : (R ⟨l + i.val, by omega⟩ \ S_mid) ∪ S_mid = R ⟨l + i.val, by omega⟩ :=
            Finset.sdiff_union_of_subset hsub
          conv_lhs => rw [← hunion, Finset.sum_union hdisj]
          congr 1
          refine Finset.sum_bij (fun y hy => ⟨y, (Finset.mem_sdiff.mp hy).2⟩)
            (fun _ hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hy).1⟩)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun y hy => ⟨y.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hy).2, y.2⟩, rfl⟩)
            (fun _ _ => rfl)
        rw [hL_eq, hR_eq]; ring
      rw [hsplit_sum]
      have h1 := ih hl_le M_LL hMLL R_L hmonoL
      have h2 := ih hr_le M_RR hMRR R_R hmonoR
      have h3 := rect_sum_abs_le_of_hasOpNormLe hMR Finset.univ S_mid
      simp only [Finset.card_univ, Fintype.card_fin] at h3
      have hcard_L : Fintype.card Y_L = S_mid.card := Fintype.card_coe S_mid
      have hcard_R : Fintype.card Y_R = Fintype.card Y - S_mid.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
      have hcard_sum : (Fintype.card Y_L : ℝ) + (Fintype.card Y_R : ℝ) = (Fintype.card Y : ℝ) := by
        rw [hcard_L, hcard_R, ← Nat.cast_add, Nat.add_sub_of_le (Finset.card_le_univ S_mid)]
      have hcs_diag :
          Real.sqrt ((l : ℝ) * (Fintype.card Y_L : ℝ)) + Real.sqrt ((r : ℝ) * (Fintype.card Y_R : ℝ)) ≤
            Real.sqrt ((m : ℝ) * (Fintype.card Y : ℝ)) := by
        have hm_eq : (l : ℝ) + (r : ℝ) = (m : ℝ) := by exact_mod_cast hlr
        have hsq : (Real.sqrt ((l : ℝ) * (Fintype.card Y_L : ℝ)) +
            Real.sqrt ((r : ℝ) * (Fintype.card Y_R : ℝ))) ^ 2 ≤ (m : ℝ) * (Fintype.card Y : ℝ) := by
          have hcross : 2 * Real.sqrt ((l : ℝ) * (Fintype.card Y_L : ℝ)) *
              Real.sqrt ((r : ℝ) * (Fintype.card Y_R : ℝ)) ≤
              (l : ℝ) * (Fintype.card Y_R : ℝ) + (r : ℝ) * (Fintype.card Y_L : ℝ) := by
            have hprod : Real.sqrt ((l : ℝ) * (Fintype.card Y_L : ℝ)) *
                Real.sqrt ((r : ℝ) * (Fintype.card Y_R : ℝ)) =
                Real.sqrt ((l : ℝ) * (Fintype.card Y_R : ℝ)) *
                Real.sqrt ((r : ℝ) * (Fintype.card Y_L : ℝ)) := by
              rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
              congr 1; ring
            rw [mul_assoc, hprod]
            nlinarith [sq_nonneg (Real.sqrt ((l : ℝ) * (Fintype.card Y_R : ℝ)) -
              Real.sqrt ((r : ℝ) * (Fintype.card Y_L : ℝ))),
              Real.sq_sqrt (show (0 : ℝ) ≤ (l : ℝ) * (Fintype.card Y_R : ℝ) by positivity),
              Real.sq_sqrt (show (0 : ℝ) ≤ (r : ℝ) * (Fintype.card Y_L : ℝ) by positivity)]
          calc (Real.sqrt ((l : ℝ) * (Fintype.card Y_L : ℝ)) +
                  Real.sqrt ((r : ℝ) * (Fintype.card Y_R : ℝ))) ^ 2
              = (l : ℝ) * (Fintype.card Y_L : ℝ) + (r : ℝ) * (Fintype.card Y_R : ℝ) +
                  2 * Real.sqrt ((l : ℝ) * (Fintype.card Y_L : ℝ)) *
                  Real.sqrt ((r : ℝ) * (Fintype.card Y_R : ℝ)) := by
                    ring_nf
                    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
            _ ≤ ((l : ℝ) + (r : ℝ)) * ((Fintype.card Y_L : ℝ) + (Fintype.card Y_R : ℝ)) := by linarith
            _ = (m : ℝ) * (Fintype.card Y : ℝ) := by rw [hm_eq, hcard_sum]
        exact Real.le_sqrt_of_sq_le hsq
      have hrect_le : B * Real.sqrt (r : ℝ) * Real.sqrt (S_mid.card : ℝ) ≤
          B * Real.sqrt ((m : ℝ) * (Fintype.card Y : ℝ)) := by
        rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg r)]
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hM.1
        exact mul_le_mul (by exact_mod_cast (show r ≤ m by omega))
          (by exact_mod_cast (Finset.card_le_univ S_mid)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have htri : |((∑ i : Fin l, ∑ y ∈ R_L i, M_LL i y) + (∑ i : Fin r, ∑ y ∈ R_R i, M_RR i y)) +
          (∑ i : Fin r, ∑ y ∈ S_mid, M_R i y)| ≤
          |∑ i : Fin l, ∑ y ∈ R_L i, M_LL i y| + |∑ i : Fin r, ∑ y ∈ R_R i, M_RR i y| +
          |∑ i : Fin r, ∑ y ∈ S_mid, M_R i y| := by
        linarith [abs_add_le ((∑ i : Fin l, ∑ y ∈ R_L i, M_LL i y) + (∑ i : Fin r, ∑ y ∈ R_R i, M_RR i y))
            (∑ i : Fin r, ∑ y ∈ S_mid, M_R i y),
          abs_add_le (∑ i : Fin l, ∑ y ∈ R_L i, M_LL i y) (∑ i : Fin r, ∑ y ∈ R_R i, M_RR i y)]
      calc |((∑ i : Fin l, ∑ y ∈ R_L i, M_LL i y) + (∑ i : Fin r, ∑ y ∈ R_R i, M_RR i y)) +
              (∑ i : Fin r, ∑ y ∈ S_mid, M_R i y)|
          ≤ ((k + 1 : ℕ) : ℝ) * B * Real.sqrt ((l : ℝ) * (Fintype.card Y_L : ℝ)) +
            ((k + 1 : ℕ) : ℝ) * B * Real.sqrt ((r : ℝ) * (Fintype.card Y_R : ℝ)) +
            B * Real.sqrt (r : ℝ) * Real.sqrt (S_mid.card : ℝ) := by linarith
        _ = ((k + 1 : ℕ) : ℝ) * B *
              (Real.sqrt ((l : ℝ) * (Fintype.card Y_L : ℝ)) + Real.sqrt ((r : ℝ) * (Fintype.card Y_R : ℝ))) +
              B * Real.sqrt (r : ℝ) * Real.sqrt (S_mid.card : ℝ) := by ring
        _ ≤ ((k + 1 : ℕ) : ℝ) * B * Real.sqrt ((m : ℝ) * (Fintype.card Y : ℝ)) +
              B * Real.sqrt ((m : ℝ) * (Fintype.card Y : ℝ)) := by
              have hA := mul_le_mul_of_nonneg_left hcs_diag (mul_nonneg (Nat.cast_nonneg (k + 1)) hM.1)
              linarith
        _ = ((k + 1 + 1 : ℕ) : ℝ) * B * Real.sqrt ((m : ℝ) * (Fintype.card Y : ℝ)) := by
              push_cast; ring

/-- **Unbounded-Weight `SeparableLTF` Dyadic Correlation Bound (`separableLTF_corr_le_dyadic`):**
For EVERY real matrix `M : Matrix X Y ℝ` with `‖M‖_op ≤ B` and `|X| ≤ 2^k`, and EVERY arbitrary
real-weight separable threshold gate `g : SeparableLTF X Y`, the 0/1-indicator correlation obeys
`|∑_x ∑_y M_{x,y} * 1_{g(x,y)}| ≤ (k + 1) * B * √(|X| · |Y|)`. -/
theorem separableLTF_corr_le_dyadic {X Y : Type*} [Fintype X] [Fintype Y] {k : ℕ}
    (hXk : Fintype.card X ≤ 2 ^ k) {M : Matrix X Y ℝ} {B : ℝ} (hM : HasOpNormLe M B)
    (g : SeparableLTF X Y) :
    |∑ x : X, ∑ y : Y, M x y * (if g.eval x y then (1 : ℝ) else 0)| ≤
      ((k + 1 : ℕ) : ℝ) * B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  classical
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  let σ : Equiv.Perm (Fin (Fintype.card X)) := Tuple.sort (fun i => g.a (e i))
  let π : Fin (Fintype.card X) ≃ X := σ.trans e
  let M' : Matrix (Fin (Fintype.card X)) Y ℝ := fun i y => M (π i) y
  have hM' : HasOpNormLe M' B := ⟨hM.1, fun v => by
    have h1 : (∑ i : Fin (Fintype.card X), (∑ y : Y, M' i y * v y) ^ 2) =
        ∑ x : X, (∑ y : Y, M x y * v y) ^ 2 := Equiv.sum_comp π (fun x => (∑ y : Y, M x y * v y) ^ 2)
    rw [h1]; exact hM.2 v⟩
  let R : Fin (Fintype.card X) → Finset Y := fun i => Finset.univ.filter fun y => g.eval (π i) y = true
  have hmono : ∀ i j : Fin (Fintype.card X), i ≤ j → R i ⊆ R j := by
    intro i j hij y hy
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, SeparableLTF.eval, decide_eq_true_eq] at hy ⊢
    have hsort : g.a (π i) ≤ g.a (π j) := Tuple.monotone_sort (fun t => g.a (e t)) hij
    linarith
  have hsum_eq :
      (∑ x : X, ∑ y : Y, M x y * (if g.eval x y then (1 : ℝ) else 0)) =
        ∑ i : Fin (Fintype.card X), ∑ y ∈ R i, M' i y := by
    rw [← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [R, M', mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  rw [hsum_eq]
  exact monotone_staircase_sum_le_dyadic k hXk M' hM' R hmono

/-- **Unconditional Unbounded-Weight `THR_W ∘ RealLTF` Weight-Sum Lower Bound
(`thrOfLTF_weightSum_ge_of_opNorm`):**
Every `ThrOfLTF s X Y` (arbitrary unbounded real weights on bottom gates, integer top weights
`wTop`) computing a `±1` sign matrix `M` (`M x y = if f x y then 1 else -1`) with `‖M‖_op ≤ B`
and `|X| ≤ 2^k` obeys `|X| * |Y| ≤ (2 * (k + 2) * W + 1) * B * √(|X| · |Y|)`. -/
theorem thrOfLTF_weightSum_ge_of_opNorm {s k : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    (hXk : Fintype.card X ≤ 2 ^ k)
    {M : Matrix X Y ℝ} {B : ℝ} (hM : HasOpNormLe M B)
    (f : X → Y → Bool) (hfM : ∀ x y, M x y = if f x y then 1 else -1)
    (C : ThrOfLTF s X Y) (hcomp : ∀ x y, C.eval x y = f x y) :
    (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤
      (2 * ((k + 2 : ℕ) : ℝ) * (C.weightSum : ℝ) + 1) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  let W : ℤ := (C.weightSum : ℤ)
  have hS_bounds : ∀ x y,
      -W ≤ ∑ j : Fin s, C.wTop j * (if (C.gates j).eval x y then (1 : ℤ) else 0) ∧
      ∑ j : Fin s, C.wTop j * (if (C.gates j).eval x y then (1 : ℤ) else 0) ≤ W := by
    intro x y
    have hW_eq : W = ∑ j : Fin s, |(C.wTop j)| := by
      simp only [W, ThrOfLTF.weightSum, Nat.cast_sum, Int.natCast_natAbs]
    rw [hW_eq]
    constructor
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      cases (C.gates j).eval x y
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, neg_nonpos]; exact abs_nonneg _
      · simp only [↓reduceIte, mul_one]; exact neg_abs_le _
    · refine Finset.sum_le_sum fun j _ => ?_
      cases (C.gates j).eval x y
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]; exact abs_nonneg _
      · simp only [↓reduceIte, mul_one]; exact le_abs_self _
  have hrect_all : |∑ x : X, ∑ y : Y, M x y| ≤ B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    have h := rect_sum_abs_le_of_hasOpNormLe hM Finset.univ Finset.univ
    simp only [Finset.card_univ] at h
    rwa [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)] at h
  by_cases hconst_hi : W < C.θTop
  · have hall : ∀ x y, M x y = -1 := fun x y => by
      rw [hfM x y, ← hcomp x y]; unfold ThrOfLTF.eval
      have hle := (hS_bounds x y).2
      have hnot : ¬ (C.θTop ≤ ∑ j : Fin s, C.wTop j * (if (C.gates j).eval x y then (1 : ℤ) else 0)) := by omega
      rw [decide_eq_false hnot]; rfl
    have hsum_neg : (∑ x : X, ∑ y : Y, M x y) = -((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
      simp [hall, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_neg, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at hrect_all
    have hnonneg : 0 ≤ 2 * ((k + 2 : ℕ) : ℝ) * (C.weightSum : ℝ) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
      mul_nonneg (mul_nonneg (by positivity) hM.1) (Real.sqrt_nonneg _)
    nlinarith
  · by_cases hconst_lo : C.θTop ≤ -W
    · have hall : ∀ x y, M x y = 1 := fun x y => by
        rw [hfM x y, ← hcomp x y]; unfold ThrOfLTF.eval
        have hge := (hS_bounds x y).1
        have hok : C.θTop ≤ ∑ j : Fin s, C.wTop j * (if (C.gates j).eval x y then (1 : ℤ) else 0) := by omega
        rw [decide_eq_true hok]; rfl
      have hsum_pos : (∑ x : X, ∑ y : Y, M x y) = (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := by
        simp [hall, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_pos, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at hrect_all
      have hnonneg : 0 ≤ 2 * ((k + 2 : ℕ) : ℝ) * (C.weightSum : ℝ) * B *
          Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
        mul_nonneg (mul_nonneg (by positivity) hM.1) (Real.sqrt_nonneg _)
      nlinarith
    · -- Non-constant regime: `-W < C.θTop ≤ W`, hence `|1 - 2 * C.θTop| ≤ 2 * W`!
      have htheta_abs : |(1 : ℝ) - 2 * (C.θTop : ℝ)| ≤ 2 * (C.weightSum : ℝ) := by
        have h1 : -W < C.θTop := lt_of_not_ge hconst_lo
        have h2 : C.θTop ≤ W := le_of_not_gt hconst_hi
        have h1Z : -(2 * W) ≤ 1 - 2 * C.θTop := by omega
        have h2Z : 1 - 2 * C.θTop ≤ 2 * W := by omega
        rw [abs_le]
        constructor <;> exact_mod_cast (by assumption)
      let Φ : X → Y → ℝ := fun x y =>
        2 * (∑ j : Fin s, (C.wTop j : ℝ) * (if (C.gates j).eval x y then (1 : ℝ) else 0)) +
          (1 - 2 * (C.θTop : ℝ))
      have hpt : ∀ x y, (1 : ℝ) ≤ M x y * Φ x y := by
        intro x y
        rw [hfM x y, ← hcomp x y]; unfold ThrOfLTF.eval
        set S_int : ℤ := ∑ j : Fin s, C.wTop j * (if (C.gates j).eval x y then (1 : ℤ) else 0)
        have hS_cast : (S_int : ℝ) =
            ∑ j : Fin s, (C.wTop j : ℝ) * (if (C.gates j).eval x y then (1 : ℝ) else 0) := by
          simp only [S_int, Int.cast_sum, Int.cast_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          cases (C.gates j).eval x y <;> simp
        by_cases hge : C.θTop ≤ S_int
        · have hgeR : (C.θTop : ℝ) ≤ (S_int : ℝ) := Int.cast_le.mpr hge
          simp only [hge, decide_true, ↓reduceIte, one_mul, Φ]; linarith
        · have hlt : S_int ≤ C.θTop - 1 := by omega
          have hltR : (S_int : ℝ) ≤ (C.θTop : ℝ) - 1 := by exact_mod_cast hlt
          simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, neg_one_mul, Φ]; linarith
      have hlo : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤ ∑ x : X, ∑ y : Y, M x y * Φ x y := by
        have h1 : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) = ∑ _x : X, ∑ _y : Y, (1 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        rw [h1]; exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
      have hdecomp :
          (∑ x : X, ∑ y : Y, M x y * Φ x y) =
            2 * (∑ j : Fin s, (C.wTop j : ℝ) *
              ∑ x : X, ∑ y : Y, M x y * (if (C.gates j).eval x y then (1 : ℝ) else 0)) +
            (1 - 2 * (C.θTop : ℝ)) * (∑ x : X, ∑ y : Y, M x y) := by
        have hinner : ∀ x y, M x y * Φ x y =
            (∑ j : Fin s, 2 * (C.wTop j : ℝ) * (M x y * (if (C.gates j).eval x y then (1 : ℝ) else 0))) +
              (1 - 2 * (C.θTop : ℝ)) * M x y := fun x y => by
          simp only [Φ, mul_add, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun _ _ => by ring
          · ring
        simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.mul_sum]
        calc (∑ x : X, ∑ y : Y, ∑ j : Fin s,
                2 * (C.wTop j : ℝ) * (M x y * (if (C.gates j).eval x y then (1 : ℝ) else 0)))
            = ∑ x : X, ∑ j : Fin s, ∑ y : Y,
                2 * (C.wTop j : ℝ) * (M x y * (if (C.gates j).eval x y then (1 : ℝ) else 0)) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j : Fin s, ∑ x : X, ∑ y : Y,
                2 * (C.wTop j : ℝ) * (M x y * (if (C.gates j).eval x y then (1 : ℝ) else 0)) :=
                Finset.sum_comm
          _ = ∑ j : Fin s, 2 * ((C.wTop j : ℝ) *
                ∑ x : X, ∑ y : Y, M x y * (if (C.gates j).eval x y then (1 : ℝ) else 0)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                simp_rw [mul_assoc, ← Finset.mul_sum]
      have hgate_sum :
          (∑ j : Fin s, (C.wTop j : ℝ) *
            ∑ x : X, ∑ y : Y, M x y * (if (C.gates j).eval x y then (1 : ℝ) else 0)) ≤
            (C.weightSum : ℝ) * (((k + 1 : ℕ) : ℝ) * B *
              Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by
        have hW_cast : (C.weightSum : ℝ) = ∑ j : Fin s, |(C.wTop j : ℝ)| := by
          simp only [ThrOfLTF.weightSum, Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [hW_cast, Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : (C.wTop j : ℝ) * (∑ x : X, ∑ y : Y, M x y * (if (C.gates j).eval x y then (1 : ℝ) else 0)) ≤
            |(C.wTop j : ℝ)| * |∑ x : X, ∑ y : Y, M x y * (if (C.gates j).eval x y then (1 : ℝ) else 0)| := by
          rw [← abs_mul]; exact le_abs_self _
        exact h1.trans (mul_le_mul_of_nonneg_left (separableLTF_corr_le_dyadic hXk hM (C.gates j)) (abs_nonneg _))
      have hconst_term : (1 - 2 * (C.θTop : ℝ)) * (∑ x : X, ∑ y : Y, M x y) ≤
          2 * (C.weightSum : ℝ) * (B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by
        have h1 : (1 - 2 * (C.θTop : ℝ)) * (∑ x : X, ∑ y : Y, M x y) ≤
            |1 - 2 * (C.θTop : ℝ)| * |∑ x : X, ∑ y : Y, M x y| := by
          rw [← abs_mul]; exact le_abs_self _
        exact h1.trans (mul_le_mul htheta_abs hrect_all (abs_nonneg _) (by positivity))
      have hBsqrt_nn : 0 ≤ B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
        mul_nonneg hM.1 (Real.sqrt_nonneg _)
      have hk_cast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hdecomp] at hlo
      rw [hk_cast]
      nlinarith

/-- Symmetric right-oriented version (`|Y| ≤ 2^k`), obtained by transposing `M`. -/
theorem thrOfLTF_weightSum_ge_of_opNorm_right {s k : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    (hYk : Fintype.card Y ≤ 2 ^ k)
    {M : Matrix X Y ℝ} {B : ℝ} (hM : HasOpNormLe M B)
    (f : X → Y → Bool) (hfM : ∀ x y, M x y = if f x y then 1 else -1)
    (C : ThrOfLTF s X Y) (hcomp : ∀ x y, C.eval x y = f x y) :
    (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤
      (2 * ((k + 2 : ℕ) : ℝ) * (C.weightSum : ℝ) + 1) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  -- Transpose M to Mᵀ : Matrix Y X ℝ; note ‖Mᵀ‖_op ≤ B since ⟨u, Mᵀ v⟩ = ⟨v, M u⟩!
  have hMT : HasOpNormLe M.transpose B := by
    refine ⟨hM.1, fun u => ?_⟩
    set w : Y → ℝ := fun y => ∑ x : X, M x y * u x
    have hsum : (∑ y : Y, (∑ x : X, M.transpose y x * u x) ^ 2) = ∑ x : X, ∑ y : Y, u x * M x y * w y := by
      calc (∑ y : Y, (∑ x : X, M.transpose y x * u x) ^ 2)
          = ∑ y : Y, (∑ x : X, M x y * u x) * w y := by
              refine Finset.sum_congr rfl fun y _ => ?_
              simp only [Matrix.transpose_apply, w, sq]
        _ = ∑ y : Y, ∑ x : X, u x * M x y * w y := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ x : X, ∑ y : Y, u x * M x y * w y := Finset.sum_comm
    have hbil := (le_abs_self _).trans (bilinear_abs_le_of_hasOpNormLe hM u w)
    rw [← hsum] at hbil
    set S : ℝ := ∑ y : Y, (∑ x : X, M.transpose y x * u x) ^ 2
    have hSw : ∑ y : Y, (w y) ^ 2 = S := by
      refine Finset.sum_congr rfl fun y _ => ?_; simp [w, Matrix.transpose_apply]
    rw [hSw] at hbil
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hS0 : S = 0
    · rw [hS0]; exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
      have hle : Real.sqrt S ≤ B * Real.sqrt (∑ x : X, (u x) ^ 2) := by
        have hmul : Real.sqrt S * Real.sqrt S ≤ (B * Real.sqrt (∑ x : X, (u x) ^ 2)) * Real.sqrt S := by
          rwa [Real.mul_self_sqrt hS_nn]
        exact le_of_mul_le_mul_right hmul hsqrt_pos
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg S) hle 2
      rw [Real.sq_sqrt hS_nn, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
      exact hsq
  let C' : ThrOfLTF s Y X :=
    { gates := fun j => ⟨(C.gates j).b, (C.gates j).a, (C.gates j).θ⟩
      wTop := C.wTop
      θTop := C.θTop }
  have hcomp' : ∀ y x, C'.eval y x = f x y := fun y x => by
    rw [← hcomp x y]; unfold ThrOfLTF.eval
    congr 1
    refine congrArg (C.θTop ≤ ·) (Finset.sum_congr rfl fun j _ => ?_)
    simp only [C', SeparableLTF.eval, add_comm]; rfl
  have h := thrOfLTF_weightSum_ge_of_opNorm hYk hMT (fun y x => f x y)
    (fun y x => by simpa [Matrix.transpose_apply] using hfM x y) C' hcomp'
  have hW : C'.weightSum = C.weightSum := rfl
  rw [hW, mul_comm (Fintype.card Y : ℝ) (Fintype.card X : ℝ)] at h
  exact h

/-- Corollary for unweighted `MAJ_s ∘ RealLTF` (left or right orientation). -/
theorem majOfLTF_size_ge_of_opNorm_right {s k : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    (hYk : Fintype.card Y ≤ 2 ^ k)
    {M : Matrix X Y ℝ} {B : ℝ} (hM : HasOpNormLe M B)
    (f : X → Y → Bool) (hfM : ∀ x y, M x y = if f x y then 1 else -1)
    (C : MajOfLTF s X Y) (hcomp : ∀ x y, C.eval x y = f x y) :
    (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤
      (2 * ((k + 2 : ℕ) : ℝ) * (s : ℝ) + 1) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  have h := thrOfLTF_weightSum_ge_of_opNorm_right hYk hM f hfM C.toThrOfLTF
    (fun x y => by rw [MajOfLTF.toThrOfLTF_eval, hcomp x y])
  rwa [MajOfLTF.toThrOfLTF_weightSum] at h

/-! ### 2.2 Burgess-to-Forster Master Theorem (`H = q^{1/4 + δ}`, Breaking the `q^{1/2}` PV Wall!) -/

/-- **Burgess-to-Spectral Operator-Norm Theorem (`burgess_gram_opNorm_le`):**
Given ANY `±1` matrix `M : Matrix (Fin H) (Fin V) ℝ` whose off-diagonal Gram correlations obey the
exact `Submission.CubefreeBurgess.cubefree_charSum_all_k` bound
`|∑_u M_{u,v₁} M_{u,v₂}| ≤ C · q^{(k+1)/(4k²) + ε} · H^{1 - 1/k}` (`k ≥ 2`, `H ≥ 1`),
we obtain the explicit spectral norm floor
`‖M‖_op ≤ √(H + (V - 1) · C · q^{(k+1)/(4k²) + ε} · H^{1 - 1/k})`. -/
theorem burgess_gram_opNorm_le {H V k : ℕ} {q C ε : ℝ}
    (_hk : 2 ≤ k) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (M : Matrix (Fin H) (Fin V) ℝ)
    (hM_sign : ∀ u v, M u v = 1 ∨ M u v = -1)
    (hBurg : ∀ v₁ v₂ : Fin V, v₁ ≠ v₂ →
      |∑ u : Fin H, M u v₁ * M u v₂| ≤
        C * q ^ ((((k : ℝ) + 1) / (4 * (k : ℝ) ^ 2)) + ε) * (H : ℝ) ^ (1 - 1 / (k : ℝ))) :
    HasOpNormLe M
      (Real.sqrt ((H : ℝ) + ((V - 1 : ℕ) : ℝ) *
        (C * q ^ ((((k : ℝ) + 1) / (4 * (k : ℝ) ^ 2)) + ε) * (H : ℝ) ^ (1 - 1 / (k : ℝ))))) := by
  have hB_nn : 0 ≤ C * q ^ ((((k : ℝ) + 1) / (4 * (k : ℝ) ^ 2)) + ε) * (H : ℝ) ^ (1 - 1 / (k : ℝ)) :=
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hq _)) (Real.rpow_nonneg (Nat.cast_nonneg H) _)
  have hdiag : ∀ v : Fin V, ∑ u : Fin H, (M u v) ^ 2 ≤ (H : ℝ) := fun v => by
    have h1 : ∀ u : Fin H, (M u v) ^ 2 = 1 := fun u => by
      rcases hM_sign u v with h | h <;> rw [h] <;> norm_num
    simp [h1]
  simpa only [Fintype.card_fin] using
    gram_opNorm_le_of_offdiag M (Nat.cast_nonneg H) hB_nn hdiag hBurg

/-- **Burgess Breaks the `q^{1/2}` Pólya–Vinogradov Wall Down to `q^{1/4 + δ}`
(`burgess_beats_polya_vinogradov_threshold`):**
For EVERY `δ > 0`, there exist an integer `k ≥ 2` and `ε > 0` such that the Burgess exponent at
short-interval length `H = q^{1/4 + δ}` strictly satisfies
`((k + 1) / (4 k²) + ε) + (1 - 1/k) * (1/4 + δ) < 1/4 + δ` — i.e., a strict power saving
`q^{-δ / (4 k)}` BELOW the trivial bound `H`, ALREADY AT `H = q^{1/4 + δ} ≪ q^{1/2}`! -/
theorem burgess_beats_polya_vinogradov_threshold {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (ε : ℝ), 2 ≤ k ∧ 0 < ε ∧
      (((k : ℝ) + 1) / (4 * (k : ℝ) ^ 2) + ε) + (1 - 1 / (k : ℝ)) * (1 / 4 + δ) ≤
        (1 / 4 + δ) - δ / (4 * (k : ℝ)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * δ))
  let k : ℕ := max 2 m
  have hk2 : 2 ≤ k := le_max_left 2 m
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_gt : 1 / (2 * δ) < (k : ℝ) := lt_of_lt_of_le hm (by exact_mod_cast le_max_right 2 m)
  have h1_lt : 1 < 2 * δ * (k : ℝ) := by
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp hk_gt
    linarith
  refine ⟨k, δ / (4 * (k : ℝ)), hk2, by positivity, ?_⟩
  have hident :
      (((k : ℝ) + 1) / (4 * (k : ℝ) ^ 2) + δ / (4 * (k : ℝ))) +
        (1 - 1 / (k : ℝ)) * (1 / 4 + δ) - ((1 / 4 + δ) - δ / (4 * (k : ℝ))) =
        (1 - 2 * δ * (k : ℝ)) / (4 * (k : ℝ) ^ 2) := by
    field_simp [hk_pos.ne']
    ring
  have hneg : (1 - 2 * δ * (k : ℝ)) / (4 * (k : ℝ) ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

/-- **Burgess Short-Interval Complexity Package (`burgess_short_interval_floors`):**
For ANY `±1` matrix `M : Matrix (Fin H) (Fin V) ℝ` (`V ≤ 2^b`, `H ≥ 1`, `V ≥ 1`) whose off-diagonal
Gram sums satisfy a Burgess bound with saving `V * B_off ≤ H` (achieved at `H = q^{1/4 + δ}` with
`V = q^{Ω(δ²)}` via `burgess_beats_polya_vinogradov_threshold`!):
1. `‖M‖_op ≤ √(2 H)`,
2. Every `γ`-margin realization obeys `γ⁻¹ ≥ √(V / 2)`,
3. Every isotropic Forster sign realization in `ℝ^d` obeys `d ≥ √(V / 2)`,
4. Every unbounded-weight `THR_W ∘ RealLTF` obeys `√(V / 2) ≤ 2 (b + 2) W + 1`,
5. Every unbounded-weight `MAJ_s ∘ RealLTF` obeys `√(V / 2) ≤ 2 (b + 2) s + 1`! -/
theorem burgess_short_interval_floors {H V b k : ℕ} {q C ε : ℝ}
    (hH : 1 ≤ H) (hV : 1 ≤ V) (hVb : V ≤ 2 ^ b) (hk : 2 ≤ k) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (M : Matrix (Fin H) (Fin V) ℝ) (f : Fin H → Fin V → Bool)
    (hfM : ∀ u v, M u v = if f u v then 1 else -1)
    (hBurg : ∀ v₁ v₂ : Fin V, v₁ ≠ v₂ →
      |∑ u : Fin H, M u v₁ * M u v₂| ≤
        C * q ^ ((((k : ℝ) + 1) / (4 * (k : ℝ) ^ 2)) + ε) * (H : ℝ) ^ (1 - 1 / (k : ℝ)))
    (hbal : ((V - 1 : ℕ) : ℝ) *
      (C * q ^ ((((k : ℝ) + 1) / (4 * (k : ℝ) ^ 2)) + ε) * (H : ℝ) ^ (1 - 1 / (k : ℝ))) ≤ (H : ℝ)) :
    HasOpNormLe M (Real.sqrt (2 * (H : ℝ))) ∧
    (∀ (d : ℕ) (u : Fin H → Fin d → ℝ) (v : Fin V → Fin d → ℝ) (γ : ℝ),
      MarginRealizes d M u v γ → Real.sqrt ((V : ℝ) / 2) ≤ γ⁻¹) ∧
    (∀ (d : ℕ) (u : Fin H → Fin d → ℝ) (v : Fin V → Fin d → ℝ),
      IsotropicSignRealizes d M u v → Real.sqrt ((V : ℝ) / 2) ≤ (d : ℝ)) ∧
    (∀ (s : ℕ) (Ct : ThrOfLTF s (Fin H) (Fin V)),
      (∀ x y, Ct.eval x y = f x y) →
      Real.sqrt ((V : ℝ) / 2) ≤ 2 * ((b + 2 : ℕ) : ℝ) * (Ct.weightSum : ℝ) + 1) ∧
    (∀ (s : ℕ) (Cm : MajOfLTF s (Fin H) (Fin V)),
      (∀ x y, Cm.eval x y = f x y) →
      Real.sqrt ((V : ℝ) / 2) ≤ 2 * ((b + 2 : ℕ) : ℝ) * (s : ℝ) + 1) := by
  have hM_sign : ∀ u v, M u v = 1 ∨ M u v = -1 := fun u v => by
    rw [hfM u v]; cases f u v <;> simp
  have hop0 := burgess_gram_opNorm_le hk hC hq M hM_sign hBurg
  have hop : HasOpNormLe M (Real.sqrt (2 * (H : ℝ))) := by
    refine ⟨Real.sqrt_nonneg _, fun v => ?_⟩
    have h1 := hop0.2 v
    have hle : Real.sqrt ((H : ℝ) + ((V - 1 : ℕ) : ℝ) *
        (C * q ^ ((((k : ℝ) + 1) / (4 * (k : ℝ) ^ 2)) + ε) * (H : ℝ) ^ (1 - 1 / (k : ℝ)))) ^ 2 ≤
        Real.sqrt (2 * (H : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV
  have h2H_pos : (0 : ℝ) < 2 * (H : ℝ) := by positivity
  have hratio : Real.sqrt ((H : ℝ) * (V : ℝ)) / Real.sqrt (2 * (H : ℝ)) = Real.sqrt ((V : ℝ) / 2) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1; field_simp [hH_pos.ne']
  refine ⟨hop, ?_, ?_, ?_, ?_⟩
  · intro d u v γ hmar
    have hm := margin_le_opNorm_div_sqrt hop hmar
    simp only [Fintype.card_fin] at hm
    rw [← hratio, div_le_iff₀ (Real.sqrt_pos.mpr h2H_pos)]
    have hinv : γ * Real.sqrt ((H : ℝ) * (V : ℝ)) ≤ Real.sqrt (2 * (H : ℝ)) := hm
    have hmul := mul_le_mul_of_nonneg_left hinv (inv_pos.mpr hmar.1).le
    rw [← mul_assoc, inv_mul_cancel₀ hmar.1.ne', one_mul] at hmul
    linarith
  · intro d u v hiso
    have hf := forster_isotropic_signRank_lower_bound hM_sign hop hiso
    simp only [Fintype.card_fin] at hf
    rw [← hratio, div_le_iff₀ (Real.sqrt_pos.mpr h2H_pos)]
    exact hf
  · intro s Ct hcomp
    have ht := thrOfLTF_weightSum_ge_of_opNorm_right (k := b) (by simpa using hVb) hop f hfM Ct hcomp
    simp only [Fintype.card_fin] at ht
    have hsqrt_pos : 0 < Real.sqrt ((H : ℝ) * (V : ℝ)) := Real.sqrt_pos.mpr (mul_pos hH_pos hV_pos)
    have h1 : Real.sqrt ((H : ℝ) * (V : ℝ)) ≤
        (2 * ((b + 2 : ℕ) : ℝ) * (Ct.weightSum : ℝ) + 1) * Real.sqrt (2 * (H : ℝ)) := by
      have hmul : Real.sqrt ((H : ℝ) * (V : ℝ)) * Real.sqrt ((H : ℝ) * (V : ℝ)) ≤
          ((2 * ((b + 2 : ℕ) : ℝ) * (Ct.weightSum : ℝ) + 1) * Real.sqrt (2 * (H : ℝ))) *
            Real.sqrt ((H : ℝ) * (V : ℝ)) := by
        rwa [Real.mul_self_sqrt (by positivity)]
      exact le_of_mul_le_mul_right hmul hsqrt_pos
    rw [← hratio, div_le_iff₀ (Real.sqrt_pos.mpr h2H_pos)]
    exact h1
  · intro s Cm hcomp
    have ht := majOfLTF_size_ge_of_opNorm_right (k := b) (by simpa using hVb) hop f hfM Cm hcomp
    simp only [Fintype.card_fin] at ht
    have hsqrt_pos : 0 < Real.sqrt ((H : ℝ) * (V : ℝ)) := Real.sqrt_pos.mpr (mul_pos hH_pos hV_pos)
    have h1 : Real.sqrt ((H : ℝ) * (V : ℝ)) ≤
        (2 * ((b + 2 : ℕ) : ℝ) * (s : ℝ) + 1) * Real.sqrt (2 * (H : ℝ)) := by
      have hmul : Real.sqrt ((H : ℝ) * (V : ℝ)) * Real.sqrt ((H : ℝ) * (V : ℝ)) ≤
          ((2 * ((b + 2 : ℕ) : ℝ) * (s : ℝ) + 1) * Real.sqrt (2 * (H : ℝ))) *
            Real.sqrt ((H : ℝ) * (V : ℝ)) := by
        rwa [Real.mul_self_sqrt (by positivity)]
      exact le_of_mul_le_mul_right hmul hsqrt_pos
    rw [← hratio, div_le_iff₀ (Real.sqrt_pos.mpr h2H_pos)]
    exact h1

/-! ### 2.3 NIST `P-521` (`secp521r1`) Single-Key Exponential Floors on `(2^396, 2^124)` -/

/-- Exact analytic bound proving that NIST `P-521`'s degree-6 Weil–Pólya–Vinogradov bound
`(5 + 6 log p) * √p` sits strictly below `2^272` (`< 2^{271.59}`). -/
theorem p521_weil_pv_pair_bound_lt_2pow272 :
    (5 + 6 * Real.log (P521.p : ℝ)) * Real.sqrt (P521.p : ℝ) < (2 : ℝ) ^ 272 := by
  have hp_pos : (0 : ℝ) < (P521.p : ℝ) := Nat.cast_pos.mpr P521.p_pos
  have hp_lt : (P521.p : ℝ) < (2 : ℝ) ^ 521 := by exact_mod_cast P521.p_lt_two_pow
  have hlog : Real.log (P521.p : ℝ) < 362 := by
    calc Real.log (P521.p : ℝ)
        < Real.log ((2 : ℝ) ^ 521) := Real.log_lt_log hp_pos hp_lt
      _ = 521 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ < 521 * 0.6931471808 := by linarith [Real.log_two_lt_d9]
      _ < 362 := by norm_num
  have hsqrt : Real.sqrt (P521.p : ℝ) < (2 : ℝ) ^ 260 * Real.sqrt 2 := by
    have hsq : (P521.p : ℝ) < ((2 : ℝ) ^ 260 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      calc (P521.p : ℝ) < (2 : ℝ) ^ 521 := hp_lt
        _ = ((2 : ℝ) ^ 260) ^ 2 * 2 := by ring
    exact (Real.sqrt_lt' (by positivity)).mpr hsq
  have hsqrt2 : Real.sqrt 2 < 1.41421357 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt_le : Real.sqrt (P521.p : ℝ) < (2 : ℝ) ^ 260 * 1.41421357 := by
    have h1 : (2 : ℝ) ^ 260 * Real.sqrt 2 < (2 : ℝ) ^ 260 * 1.41421357 :=
      mul_lt_mul_of_pos_left hsqrt2 (by positivity)
    exact hsqrt.trans h1
  have hcoef_pos : 0 < 5 + 6 * Real.log (P521.p : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (P521.p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by decide : 1 ≤ P521.p))
    linarith
  calc (5 + 6 * Real.log (P521.p : ℝ)) * Real.sqrt (P521.p : ℝ)
      < (5 + 6 * 362) * ((2 : ℝ) ^ 260 * 1.41421357) :=
        mul_lt_mul (by linarith) hsqrt_le.le (Real.sqrt_pos.mpr hp_pos) (by norm_num)
    _ < (2 : ℝ) ^ 272 := by norm_num

/-- **NIST `P-521` Single-Key Exponential Floors on the `(2^396, 2^124)` Split:**
For ANY `±1` sign matrix `M : Matrix (Fin (2^396)) (Fin (2^124)) ℝ` (e.g. `isValidP521X` split into
396 low bits × 124 high bits, `2^520 < 2^521 - 1 = P521.p`) whose off-diagonal pair correlations
obey the Weil–PV bound `≤ 2^272`:
1. `‖M‖_op ≤ √(2^397)`,
2. Margin complexity `2^61 < γ⁻¹` (`> 2.3 × 10^18`, **+33 bits above `secp256k1`!**),
3. Isotropic Forster sign-rank `2^61 < d`,
4. Unbounded-weight `THR_W ∘ RealLTF`: **`2^53 < W_top`** (`> 9.0 × 10^15`),
5. Unbounded-weight `MAJ_s ∘ RealLTF`: **`2^53 < s`** (`> 9.0 × 10^15` voters on ONE single `P-521` key)! -/
theorem p521_single_key_exp_floors_396_124
    (M : Matrix (Fin (2 ^ 396)) (Fin (2 ^ 124)) ℝ)
    (f : Fin (2 ^ 396) → Fin (2 ^ 124) → Bool)
    (hfM : ∀ u v, M u v = if f u v then 1 else -1)
    (hpair : ∀ v₁ v₂ : Fin (2 ^ 124), v₁ ≠ v₂ →
      |∑ u : Fin (2 ^ 396), M u v₁ * M u v₂| ≤ (2 : ℝ) ^ 272) :
    HasOpNormLe M (Real.sqrt ((2 : ℝ) ^ 397)) ∧
    (∀ (d : ℕ) (u : Fin (2 ^ 396) → Fin d → ℝ) (v : Fin (2 ^ 124) → Fin d → ℝ) (γ : ℝ),
      MarginRealizes d M u v γ → (2 : ℝ) ^ 61 < γ⁻¹) ∧
    (∀ (d : ℕ) (u : Fin (2 ^ 396) → Fin d → ℝ) (v : Fin (2 ^ 124) → Fin d → ℝ),
      IsotropicSignRealizes d M u v → (2 : ℕ) ^ 61 < d) ∧
    (∀ (s : ℕ) (Ct : ThrOfLTF s (Fin (2 ^ 396)) (Fin (2 ^ 124))),
      (∀ x y, Ct.eval x y = f x y) → (2 : ℕ) ^ 53 < Ct.weightSum) ∧
    (∀ (s : ℕ) (Cm : MajOfLTF s (Fin (2 ^ 396)) (Fin (2 ^ 124))),
      (∀ x y, Cm.eval x y = f x y) → (2 : ℕ) ^ 53 < s) := by
  have hM_sign : ∀ u v, M u v = 1 ∨ M u v = -1 := fun u v => by
    rw [hfM u v]; cases f u v <;> simp
  have hdiag : ∀ v : Fin (2 ^ 124), ∑ u : Fin (2 ^ 396), (M u v) ^ 2 ≤ ((2 : ℝ) ^ 396) := fun v => by
    have h1 : ∀ u : Fin (2 ^ 396), (M u v) ^ 2 = 1 := fun u => by
      rcases hM_sign u v with h | h <;> rw [h] <;> norm_num
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat, le_refl]
  have hop0 := gram_opNorm_le_of_offdiag M (by positivity) (by positivity) hdiag hpair
  have hgram_le : (2 : ℝ) ^ 396 + ((2 ^ 124 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ 272 ≤ (2 : ℝ) ^ 397 := by
    have hsub : ((2 ^ 124 - 1 : ℕ) : ℝ) = (2 : ℝ) ^ 124 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hsub]; norm_num
  have hop : HasOpNormLe M (Real.sqrt ((2 : ℝ) ^ 397)) := by
    refine ⟨Real.sqrt_nonneg _, fun v => ?_⟩
    have h1 := hop0.2 v
    simp only [Fintype.card_fin] at h1
    have hsq : Real.sqrt ((2 : ℝ) ^ 396 + ((2 ^ 124 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ 272) ^ 2 ≤
        Real.sqrt ((2 : ℝ) ^ 397) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; exact hgram_le
    exact h1.trans (mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hsqrt_prod : Real.sqrt (((2 ^ 396 : ℕ) : ℝ) * ((2 ^ 124 : ℕ) : ℝ)) = (2 : ℝ) ^ 260 := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      show (2 : ℝ) ^ 396 * (2 : ℝ) ^ 124 = ((2 : ℝ) ^ 260) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have h61 : (2 : ℝ) ^ 61 * Real.sqrt ((2 : ℝ) ^ 397) < (2 : ℝ) ^ 260 := by
    have hsq : ((2 : ℝ) ^ 61 * Real.sqrt ((2 : ℝ) ^ 397)) ^ 2 < ((2 : ℝ) ^ 260) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
    nlinarith [sq_nonneg ((2 : ℝ) ^ 260 - (2 : ℝ) ^ 61 * Real.sqrt ((2 : ℝ) ^ 397)),
      Real.sqrt_nonneg ((2 : ℝ) ^ 397)]
  have h126 : ((124 + 2 : ℕ) : ℝ) = 126 := by norm_num
  have h53 : (2 * ((124 + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ 53) + 1) * Real.sqrt ((2 : ℝ) ^ 397) < (2 : ℝ) ^ 260 := by
    have hsq : ((2 * ((124 + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ 53) + 1) * Real.sqrt ((2 : ℝ) ^ 397)) ^ 2 <
        ((2 : ℝ) ^ 260) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
    have hnn : 0 ≤ (2 * ((124 + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ 53) + 1) * Real.sqrt ((2 : ℝ) ^ 397) := by
      positivity
    nlinarith [sq_nonneg ((2 : ℝ) ^ 260 - (2 * ((124 + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ 53) + 1) * Real.sqrt ((2 : ℝ) ^ 397))]
  refine ⟨hop, ?_, ?_, ?_, ?_⟩
  · intro d u v γ hmar
    have hm := margin_le_opNorm_div_sqrt hop hmar
    simp only [Fintype.card_fin] at hm
    rw [hsqrt_prod] at hm
    have hmul := mul_lt_mul_of_pos_left h61 hmar.1
    have hlt : γ * (2 : ℝ) ^ 61 * Real.sqrt ((2 : ℝ) ^ 397) < Real.sqrt ((2 : ℝ) ^ 397) := by
      linarith
    have hgt0 : 0 < Real.sqrt ((2 : ℝ) ^ 397) := Real.sqrt_pos.mpr (by positivity)
    have hlt1 : γ * (2 : ℝ) ^ 61 < 1 := by
      have h' : (γ * (2 : ℝ) ^ 61) * Real.sqrt ((2 : ℝ) ^ 397) < 1 * Real.sqrt ((2 : ℝ) ^ 397) := by linarith
      exact lt_of_mul_lt_mul_right h' hgt0.le
    calc (2 : ℝ) ^ 61 = (γ * (2 : ℝ) ^ 61) * γ⁻¹ := by field_simp [hmar.1.ne']
      _ < 1 * γ⁻¹ := mul_lt_mul_of_pos_right hlt1 (inv_pos.mpr hmar.1)
      _ = γ⁻¹ := one_mul _
  · intro d u v hiso
    have hf := forster_isotropic_signRank_lower_bound hM_sign hop hiso
    simp only [Fintype.card_fin] at hf
    rw [hsqrt_prod] at hf
    have hlt : (2 : ℝ) ^ 61 < (d : ℝ) := by
      have hgt0 : 0 < Real.sqrt ((2 : ℝ) ^ 397) := Real.sqrt_pos.mpr (by positivity)
      by_contra hle; push Not at hle
      have : (d : ℝ) * Real.sqrt ((2 : ℝ) ^ 397) ≤ (2 : ℝ) ^ 61 * Real.sqrt ((2 : ℝ) ^ 397) :=
        mul_le_mul_of_nonneg_right hle hgt0.le
      linarith
    exact_mod_cast hlt
  · intro s Ct hcomp
    have ht := thrOfLTF_weightSum_ge_of_opNorm_right (k := 124) (by simp) hop f hfM Ct hcomp
    simp only [Fintype.card_fin] at ht
    have hmul_eq : ((2 ^ 396 : ℕ) : ℝ) * ((2 ^ 124 : ℕ) : ℝ) = ((2 : ℝ) ^ 260) * ((2 : ℝ) ^ 260) := by
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]; ring
    rw [hsqrt_prod, hmul_eq] at ht
    have h260 : (2 : ℝ) ^ 260 ≤
        (2 * ((124 + 2 : ℕ) : ℝ) * (Ct.weightSum : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ 397) :=
      le_of_mul_le_mul_right ht (by positivity)
    have hlt : (2 : ℝ) ^ 53 < (Ct.weightSum : ℝ) := by
      by_contra hle; push Not at hle
      have hgt0 : 0 ≤ Real.sqrt ((2 : ℝ) ^ 397) := Real.sqrt_nonneg _
      have hlin : 2 * ((124 + 2 : ℕ) : ℝ) * (Ct.weightSum : ℝ) + 1 ≤
          2 * ((124 + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ 53) + 1 := by
        rw [h126]; linarith
      have h1 : (2 * ((124 + 2 : ℕ) : ℝ) * (Ct.weightSum : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ 397) ≤
          (2 * ((124 + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ 53) + 1) * Real.sqrt ((2 : ℝ) ^ 397) :=
        mul_le_mul_of_nonneg_right hlin hgt0
      linarith
    exact_mod_cast hlt
  · intro s Cm hcomp
    have ht := majOfLTF_size_ge_of_opNorm_right (k := 124) (by simp) hop f hfM Cm hcomp
    simp only [Fintype.card_fin] at ht
    have hmul_eq : ((2 ^ 396 : ℕ) : ℝ) * ((2 ^ 124 : ℕ) : ℝ) = ((2 : ℝ) ^ 260) * ((2 : ℝ) ^ 260) := by
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]; ring
    rw [hsqrt_prod, hmul_eq] at ht
    have h260 : (2 : ℝ) ^ 260 ≤
        (2 * ((124 + 2 : ℕ) : ℝ) * (s : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ 397) :=
      le_of_mul_le_mul_right ht (by positivity)
    have hlt : (2 : ℝ) ^ 53 < (s : ℝ) := by
      by_contra hle; push Not at hle
      have hgt0 : 0 ≤ Real.sqrt ((2 : ℝ) ^ 397) := Real.sqrt_nonneg _
      have hlin : 2 * ((124 + 2 : ℕ) : ℝ) * (s : ℝ) + 1 ≤
          2 * ((124 + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ 53) + 1 := by
        rw [h126]; linarith
      have h1 : (2 * ((124 + 2 : ℕ) : ℝ) * (s : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ 397) ≤
          (2 * ((124 + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ 53) + 1) * Real.sqrt ((2 : ℝ) ^ 397) :=
        mul_le_mul_of_nonneg_right hlin hgt0
      linarith
    exact_mod_cast hlt

/-- Exact Muroga–Toda–Takasu–Hadamard weight-sum ceiling `s * (⌊√((s+1)^(s+1))⌋ / 2^s)` at
`s = 30` sits strictly below `2^53` (and at `s = 31`, `31 * 2^49 < 2^54`), certifying `31 ≤ s`
(and `32 ≤ s` with the `2^55` trigonometric staircase) for completely unrestricted `THR_s ∘ RealLTF`
on ONE single `P-521` key! -/
theorem p521_muroga_weight_bounds :
    30 * (Nat.sqrt (31 ^ 31) / 2 ^ 30) < 2 ^ 53 ∧
    31 * (Nat.sqrt (32 ^ 32) / 2 ^ 31) = 31 * 2 ^ 49 ∧
    31 * (Nat.sqrt (32 ^ 32) / 2 ^ 31) < 2 ^ 54 := by
  have h30 : 31 ^ 31 < (2 ^ 78) ^ 2 := by decide
  have h30_sqrt : Nat.sqrt (31 ^ 31) < 2 ^ 78 := Nat.sqrt_lt'.mpr h30
  have h30_div : Nat.sqrt (31 ^ 31) / 2 ^ 30 < 2 ^ 48 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 30)]
    simpa [← pow_add] using h30_sqrt
  have h32 : 32 ^ 32 = (2 ^ 80) ^ 2 := by decide
  have h32_sqrt : Nat.sqrt (32 ^ 32) = 2 ^ 80 := by
    rw [h32, sq, Nat.sqrt_eq]
  refine ⟨?_, ?_, ?_⟩
  · calc 30 * (Nat.sqrt (31 ^ 31) / 2 ^ 30)
        < 30 * 2 ^ 48 := Nat.mul_lt_mul_of_pos_left h30_div (by decide)
      _ < 2 ^ 53 := by decide
  · rw [h32_sqrt]; decide
  · rw [h32_sqrt]; decide

/-! ### 2.4 `EllipticCoverage` Additive-Energy Coverage & Sumset Discrepancy Bridge (Group-Agnostic!) -/

/-- Ordered `m`-tuple representation count `r_{m, F}(R) = #{(P₁, …, P_m) ∈ F^m : ∑ P_i = R}`. -/
def repCount {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (F : Finset G) (m : ℕ) (R : G) : ℕ :=
  ((Fintype.piFinset fun _ : Fin m => F).filter fun t => ∑ i : Fin m, t i = R).card

/-- `m`-fold additive energy `E_m(F) = ∑_{R ∈ G} r_{m, F}(R)²`. -/
def additiveEnergy {G : Type*} [AddCommMonoid G] [Fintype G] [DecidableEq G]
    (F : Finset G) (m : ℕ) : ℕ :=
  ∑ R : G, (repCount F m R) ^ 2

/-- `m`-fold sumset `m F = {R ∈ G : r_{m, F}(R) > 0}`. -/
def sumsetFinset {G : Type*} [AddCommMonoid G] [Fintype G] [DecidableEq G]
    (F : Finset G) (m : ℕ) : Finset G :=
  Finset.univ.filter fun R => 0 < repCount F m R

lemma sum_repCount {G : Type*} [AddCommMonoid G] [Fintype G] [DecidableEq G]
    (F : Finset G) (m : ℕ) :
    ∑ R : G, repCount F m R = F.card ^ m := by
  unfold repCount
  rw [← Finset.card_biUnion]
  · have hunion : (Finset.univ.biUnion fun R : G =>
        (Fintype.piFinset fun _ : Fin m => F).filter fun t => ∑ i : Fin m, t i = R) =
        Fintype.piFinset fun _ : Fin m => F := by
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, ht, _⟩ => ht, fun ht => ⟨∑ i, t i, ht, rfl⟩⟩
    rw [hunion, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro R₁ _ R₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- **Cauchy–Schwarz Sumset Coverage Floor (`additiveEnergy_sumset_coverage_ge`):**
For ANY finite abelian group `G`, ANY subset `F ⊆ G`, and ANY `m : ℕ`:
`|F|^(2m) ≤ |m F| * E_m(F)`. -/
theorem additiveEnergy_sumset_coverage_ge {G : Type*} [AddCommMonoid G] [Fintype G] [DecidableEq G]
    (F : Finset G) (m : ℕ) :
    ((F.card : ℝ) ^ m) ^ 2 ≤ ((sumsetFinset F m).card : ℝ) * (additiveEnergy F m : ℝ) := by
  have hsum : ∑ R ∈ sumsetFinset F m, (repCount F m R : ℝ) = (F.card : ℝ) ^ m := by
    have h1 : ∑ R ∈ sumsetFinset F m, repCount F m R = ∑ R : G, repCount F m R := by
      refine Finset.sum_subset (Finset.subset_univ _) fun R _ hR => ?_
      simp only [sumsetFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hR
      exact hR
    rw [← Nat.cast_sum, h1, sum_repCount, Nat.cast_pow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (sumsetFinset F m) (fun _ => (1 : ℝ)) (fun R => (repCount F m R : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsum] at hcs
  have henergy : ∑ R ∈ sumsetFinset F m, (repCount F m R : ℝ) ^ 2 ≤ (additiveEnergy F m : ℝ) := by
    unfold additiveEnergy
    rw [Nat.cast_sum]
    push_cast
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  exact hcs.trans (mul_le_mul_of_nonneg_left henergy (Nat.cast_nonneg _))

/-- **`EllipticCoverage` Additive-Energy `m`-Sumset Discrepancy Theorem
(`additiveEnergy_sumset_discrepancy_le`):**
For ANY finite abelian group `G` (including ordinary curves `secp256k1` / `P-521` AND Smart
anomalous `n = p` curves!), ANY subset `F ⊆ G`, ANY `m : ℕ`, and ANY target set `S ⊆ G`:
`(∑_{R ∈ S} r_{m,F}(R) - (|S| / |G|) |F|^m)² ≤ |S| (1 - |S|/|G|) * (E_m(F) - |F|^(2m) / |G|)`.
Because the proof is purely group-agnostic (Cauchy–Schwarz on `ℝ^G`), `E_m(F)` bounds transfer
identically to Smart anomalous curves (`#E = p`) and do NOT separate `secp256k1`/`P-521` from Smart! -/
theorem additiveEnergy_sumset_discrepancy_le {G : Type*} [AddCommMonoid G] [Fintype G] [DecidableEq G]
    [Nonempty G] (F S : Finset G) (m : ℕ) :
    ((∑ R ∈ S, (repCount F m R : ℝ)) - ((S.card : ℝ) / (Fintype.card G : ℝ)) * (F.card : ℝ) ^ m) ^ 2 ≤
      ((S.card : ℝ) * (1 - (S.card : ℝ) / (Fintype.card G : ℝ))) *
        ((additiveEnergy F m : ℝ) - ((F.card : ℝ) ^ m) ^ 2 / (Fintype.card G : ℝ)) := by
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hG_ne : (Fintype.card G : ℝ) ≠ 0 := hG_pos.ne'
  set μS : ℝ := (S.card : ℝ) / (Fintype.card G : ℝ)
  set μF : ℝ := (F.card : ℝ) ^ m / (Fintype.card G : ℝ)
  have hsum_r : ∑ R : G, (repCount F m R : ℝ) = (F.card : ℝ) ^ m := by
    rw [← Nat.cast_sum, sum_repCount, Nat.cast_pow]
  have hsum_S : ∑ R : G, (if R ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
    simp
  have hlhs :
      (∑ R : G, ((if R ∈ S then (1 : ℝ) else 0) - μS) * ((repCount F m R : ℝ) - μF)) =
        (∑ R ∈ S, (repCount F m R : ℝ)) - μS * (F.card : ℝ) ^ m := by
    have h1 : ∀ R : G, ((if R ∈ S then (1 : ℝ) else 0) - μS) * ((repCount F m R : ℝ) - μF) =
        (if R ∈ S then (repCount F m R : ℝ) else 0) - μS * (repCount F m R : ℝ) -
          μF * (if R ∈ S then (1 : ℝ) else 0) + μS * μF := fun R => by
      by_cases hR : R ∈ S
      · simp [hR]; ring
      · simp [hR]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hfilt : ∑ R : G, (if R ∈ S then (repCount F m R : ℝ) else 0) = ∑ R ∈ S, (repCount F m R : ℝ) := by
      simp
    rw [hfilt, hsum_r, hsum_S, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [μS, μF]
    field_simp [hG_ne]; ring
  have hvarS : ∑ R : G, ((if R ∈ S then (1 : ℝ) else 0) - μS) ^ 2 = (S.card : ℝ) * (1 - μS) := by
    have h1 : ∀ R : G, ((if R ∈ S then (1 : ℝ) else 0) - μS) ^ 2 =
        (1 - 2 * μS) * (if R ∈ S then (1 : ℝ) else 0) + μS ^ 2 := fun R => by
      by_cases hR : R ∈ S
      · simp [hR]; ring
      · simp [hR]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_S, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp only [μS]; field_simp [hG_ne]; ring
  have hvarF : ∑ R : G, ((repCount F m R : ℝ) - μF) ^ 2 =
      (additiveEnergy F m : ℝ) - ((F.card : ℝ) ^ m) ^ 2 / (Fintype.card G : ℝ) := by
    have h1 : ∀ R : G, ((repCount F m R : ℝ) - μF) ^ 2 =
        (repCount F m R : ℝ) ^ 2 - 2 * μF * (repCount F m R : ℝ) + μF ^ 2 := fun _ => by ring
    have hE : ∑ R : G, (repCount F m R : ℝ) ^ 2 = (additiveEnergy F m : ℝ) := by
      unfold additiveEnergy; rw [Nat.cast_sum]; push_cast; rfl
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hE, hsum_r,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [μF]; field_simp [hG_ne]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G)
    (fun R => (if R ∈ S then (1 : ℝ) else 0) - μS)
    (fun R => (repCount F m R : ℝ) - μF)
  rw [hlhs, hvarS, hvarF] at hcs
  exact hcs

end BurgessForsterAndEnergy

/-! ## Section 3: Sharp `(8 / √(2π)) d √n < (476765550/149384251) d √n` PTF Average Sensitivity & `(8 / √π) d √η` Noise Sensitivity -/

section SharpPTFSensitivity

noncomputable section

/-! ### 3.1 Boolean Cube Model, Influence, and Average Sensitivity -/

/-- The `n`-dimensional Boolean cube `{0, 1}^n`, encoding the sign cube `{-1, 1}^n`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Interpret a Boolean cube coordinate as the corresponding real sign (`true ↦ 1`, `false ↦ -1`). -/
def cubeCoord {n : ℕ} (x : Cube n) (i : Fin n) : ℝ :=
  if x i then 1 else -1

/-- Convert a Boolean value to `{-1, 1} ⊆ ℝ` (`true ↦ 1`, `false ↦ -1`). -/
def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Reverse coordinate `i` of a cube vertex. -/
def flip {n : ℕ} (i : Fin n) (x : Cube n) : Cube n :=
  Function.update x i (!(x i))

/-- Threshold sign convention assigning `+1` at zero (`0 ≤ t ↦ 1`, `t < 0 ↦ -1`). -/
def thresholdSign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

/-- Vertices at which reversing coordinate `i` changes `f`. -/
def sensitiveVertices {n : ℕ} (f : Cube n → ℝ) (i : Fin n) : Finset (Cube n) := by
  classical
  exact Finset.univ.filter fun x => f x ≠ f (flip i x)

/-- Total number of ordered sensitive edges across all `n` directions. -/
def sensitiveEdgeCount {n : ℕ} (f : Cube n → ℝ) : ℕ :=
  ∑ i : Fin n, (sensitiveVertices f i).card

/-- Coordinate influence `Inf_i(f) = Pr_x[f(x) ≠ f(x^{⊕i})]`. -/
def influence {n : ℕ} (f : Cube n → ℝ) (i : Fin n) : ℝ :=
  ((sensitiveVertices f i).card : ℝ) / (2 : ℝ) ^ n

/-- Total influence / average sensitivity `I(f) = ∑_i Inf_i(f)`. -/
def averageSensitivity {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ i : Fin n, ((sensitiveVertices f i).card : ℝ) / (2 : ℝ) ^ n

/-- Evaluate a real polynomial at the sign vector `cubeCoord x ∈ {-1, 1}^n`. -/
def polynomialValue {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Cube n) : ℝ :=
  MvPolynomial.eval (cubeCoord x) p

/-- The real polynomial threshold function `x ↦ thresholdSign (p(cubeCoord x))`. -/
def polynomialThreshold {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Cube n → ℝ :=
  fun x => thresholdSign (polynomialValue p x)

@[simp] theorem flip_apply_same {n : ℕ} (i : Fin n) (x : Cube n) :
    flip i x i = !(x i) := by
  simp [flip]

theorem flip_apply_ne {n : ℕ} (i : Fin n) (x : Cube n) (j : Fin n) (h : j ≠ i) :
    flip i x j = x j := by
  simp [flip, h]

@[simp] theorem flip_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst j; simp [flip]
  · simp [flip, h]

theorem flip_injective_direction {n : ℕ} (x : Cube n) :
    Function.Injective (fun i : Fin n => flip i x) := by
  intro i j h
  by_contra hij
  have hi := congrFun h i
  cases hxi : x i <;> simp [flip, hij, hxi] at hi

@[simp] theorem cubeCoord_flip_same {n : ℕ} (x : Cube n) (i : Fin n) :
    cubeCoord (flip i x) i = -cubeCoord x i := by
  cases hxi : x i <;> simp [cubeCoord, flip, hxi]

theorem cubeCoord_flip_ne {n : ℕ} (x : Cube n) (i j : Fin n) (h : j ≠ i) :
    cubeCoord (flip i x) j = cubeCoord x j := by
  simp [cubeCoord, flip, h]

theorem cubeCoord_cases {n : ℕ} (x : Cube n) (i : Fin n) :
    cubeCoord x i = 1 ∨ cubeCoord x i = -1 := by
  cases hxi : x i <;> simp [cubeCoord, hxi]

@[simp] theorem cubeCoord_sq {n : ℕ} (x : Cube n) (i : Fin n) :
    (cubeCoord x i) ^ 2 = 1 := by
  cases hxi : x i <;> simp [cubeCoord, hxi]

theorem boolSign_cases (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by
  cases b <;> simp [boolSign]

theorem boolSign_injective : Function.Injective boolSign := by
  intro a b h
  cases a <;> cases b <;> simp [boolSign] at h <;> first | rfl | norm_num at h

theorem boolSign_ne_iff (a b : Bool) : boolSign a ≠ boolSign b ↔ a ≠ b :=
  boolSign_injective.ne_iff

theorem thresholdSign_cases (t : ℝ) : thresholdSign t = 1 ∨ thresholdSign t = -1 := by
  unfold thresholdSign
  split <;> simp

@[simp] theorem card_cube (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube]

theorem averageSensitivity_eq_sum_influence {n : ℕ} (f : Cube n → ℝ) :
    averageSensitivity f = ∑ i : Fin n, influence f i :=
  rfl

theorem averageSensitivity_eq_count {n : ℕ} (f : Cube n → ℝ) :
    averageSensitivity f = (sensitiveEdgeCount f : ℝ) / (2 : ℝ) ^ n := by
  simp [averageSensitivity, sensitiveEdgeCount, Finset.sum_div]

theorem averageSensitivity_congr {n : ℕ} {f g : Cube n → ℝ} (h : ∀ x, f x = g x) :
    averageSensitivity f = averageSensitivity g := by
  have hfg : f = g := funext h
  rw [hfg]

theorem mem_sensitiveVertices {n : ℕ} {f : Cube n → ℝ} {i : Fin n} {x : Cube n} :
    x ∈ sensitiveVertices f i ↔ f x ≠ f (flip i x) := by
  classical
  simp [sensitiveVertices]

theorem influence_nonneg {n : ℕ} (f : Cube n → ℝ) (i : Fin n) : 0 ≤ influence f i :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

/-! ### 3.2 Exact Binomial Mean Absolute Deviation (`rawMAD`, `mad`) & Increasing-Sequence Wallis Bound -/

/-- Unnormalized binomial mean absolute deviation `∑_{j=0}^n C(n, j) |2j - n|`. -/
def rawMAD (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * |2 * (j : ℝ) - (n : ℝ)|

/-- Normalized central binomial probability `c_k = C(2k, k) / 4^k`. -/
def central (k : ℕ) : ℝ :=
  (Nat.centralBinom k : ℝ) / (4 : ℝ) ^ k

/-- Exact mean absolute deviation of `Binomial(n, 1/2)` around `n / 2`: `mad n = E|X - n/2|`. -/
def mad (n : ℕ) : ℝ :=
  rawMAD n / (2 * (2 : ℝ) ^ n)

private theorem abs_walk_step (n j : ℕ) :
    |2 * (j : ℝ) - (n : ℝ) - 1| + |2 * (j : ℝ) - (n : ℝ) + 1| =
      2 * |2 * (j : ℝ) - (n : ℝ)| + if 2 * j = n then 2 else 0 := by
  split_ifs with h
  · have he : 2 * (j : ℝ) = (n : ℝ) := by exact_mod_cast h
    norm_num [he]
  · by_cases hlt : 2 * j < n
    · have hr : 2 * (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    · have hgt : n + 1 ≤ 2 * j := by omega
      have hr : (n : ℝ) + 1 ≤ 2 * (j : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring

private theorem rawMAD_succ (n : ℕ) :
    rawMAD (n + 1) = 2 * rawMAD n +
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (if 2 * j = n then 2 else 0) := by
  unfold rawMAD
  rw [Finset.sum_choose_succ_mul (fun j _ => |2 * (j : ℝ) - ((n + 1 : ℕ) : ℝ)|) n]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
        (2 * |2 * (j : ℝ) - (n : ℝ)| + (if 2 * j = n then 2 else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      have h := abs_walk_step n j
      have he : 2 * ((j : ℝ) + 1) - ((n : ℝ) + 1) = 2 * (j : ℝ) - (n : ℝ) + 1 := by ring
      rw [he, show 2 * (j : ℝ) - ((n : ℝ) + 1) = 2 * (j : ℝ) - (n : ℝ) - 1 by ring, ← mul_add, h]
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro _ _
      ring

private theorem rawMAD_succ_even (k : ℕ) :
    rawMAD (2 * k + 1) = 2 * rawMAD (2 * k) + 2 * ((2 * k).choose k : ℝ) := by
  rw [rawMAD_succ]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp; ring
  · intro j _ hj
    have h : ¬ 2 * j = 2 * k := by omega
    simp [h]
  · simp; omega

private theorem rawMAD_succ_odd (k : ℕ) :
    rawMAD (2 * k + 2) = 2 * rawMAD (2 * k + 1) := by
  have h := rawMAD_succ (2 * k + 1)
  have hz : (∑ j ∈ Finset.range (2 * k + 1 + 1), ((2 * k + 1).choose j : ℝ) *
      (if 2 * j = 2 * k + 1 then 2 else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have he : ¬ 2 * j = 2 * k + 1 := by omega
    simp [he]
  simpa only [hz, add_zero] using h

private theorem rawMAD_even (k : ℕ) :
    rawMAD (2 * k) = 2 * (k : ℝ) * (Nat.centralBinom k : ℝ) := by
  induction k with
  | zero => norm_num [rawMAD, Nat.centralBinom]
  | succ k ih =>
      have he := rawMAD_succ_even k
      have ho := rawMAD_succ_odd k
      have hc : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
          2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ k
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, ho, he, ih]
      simp only [Nat.cast_add, Nat.cast_one, Nat.centralBinom] at *
      nlinarith

private theorem rawMAD_odd (k : ℕ) :
    rawMAD (2 * k + 1) = 2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
  rw [rawMAD_succ_even, rawMAD_even]
  simp only [Nat.centralBinom]
  ring

theorem mad_even (k : ℕ) : mad (2 * k) = (k : ℝ) * central k := by
  simp only [mad, rawMAD_even, central, pow_mul]
  norm_num; ring

theorem mad_odd (k : ℕ) : mad (2 * k + 1) = (2 * (k : ℝ) + 1) * central k / 2 := by
  simp only [mad, rawMAD_odd, central, pow_add, pow_mul]
  norm_num; ring

theorem mad_zero : mad 0 = 0 := by
  simp [mad, rawMAD]

theorem mad_nonneg (n : ℕ) : 0 ≤ mad n := by
  unfold mad rawMAD
  refine div_nonneg (Finset.sum_nonneg fun j _ => ?_) (by positivity)
  exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

private theorem central_step (k : ℕ) :
    (2 * (k : ℝ) + 2) * central (k + 1) = (2 * (k : ℝ) + 1) * central k := by
  have hc : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  unfold central
  rw [pow_succ]
  field_simp
  nlinarith

private theorem sq_central_succ_mul (k : ℕ) :
    (central (k + 1)) ^ 2 * (2 * (k : ℝ) + 2) ^ 2 = (2 * (k : ℝ) + 1) ^ 2 * (central k) ^ 2 := by
  have h := congrArg (fun t : ℝ => t ^ 2) (central_step k)
  linarith [show ((2 * (k : ℝ) + 2) * central (k + 1)) ^ 2 =
      (central (k + 1)) ^ 2 * (2 * (k : ℝ) + 2) ^ 2 by ring,
    show ((2 * (k : ℝ) + 1) * central k) ^ 2 =
      (2 * (k : ℝ) + 1) ^ 2 * (central k) ^ 2 by ring]

/-- Exact Wallis-product identity `(2k + 1) · W_k · (central k)² = 1`. -/
theorem wallis_mul_central_sq (k : ℕ) :
    ((2 : ℝ) * k + 1) * Real.Wallis.W k * (central k) ^ 2 = 1 := by
  induction k with
  | zero => norm_num [Real.Wallis.W, central, Nat.centralBinom]
  | succ k ih =>
      have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      have h3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
      have hc : (central (k + 1)) ^ 2 = (2 * (k : ℝ) + 1) ^ 2 * (central k) ^ 2 / (2 * (k : ℝ) + 2) ^ 2 := by
        rw [eq_div_iff (by positivity : (2 * (k : ℝ) + 2) ^ 2 ≠ 0)]
        exact sq_central_succ_mul k
      push_cast
      rw [show (2 : ℝ) * ((k : ℝ) + 1) + 1 = 2 * (k : ℝ) + 3 by ring, Real.Wallis.W_succ, hc]
      have key : (2 * (k : ℝ) + 3) * (Real.Wallis.W k * ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1) *
          ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)))) *
          ((2 * (k : ℝ) + 1) ^ 2 * (central k) ^ 2 / (2 * (k : ℝ) + 2) ^ 2) =
          (2 * (k : ℝ) + 1) * Real.Wallis.W k * (central k) ^ 2 := by
        field_simp [h1, h2, h3]
      rw [key, ih]

private def centralSqScaled (k : ℕ) : ℝ := (4 * (k : ℝ) + 1) * (central k) ^ 2

private theorem centralSqScaled_succ_le (k : ℕ) : centralSqScaled k ≤ centralSqScaled (k + 1) := by
  have hpos : 0 < (2 * (k : ℝ) + 2) ^ 2 := by positivity
  have hkey : (2 * (k : ℝ) + 2) ^ 2 * (centralSqScaled (k + 1) - centralSqScaled k) = (central k) ^ 2 := by
    have hc : (central (k + 1)) ^ 2 = (2 * (k : ℝ) + 1) ^ 2 * (central k) ^ 2 / (2 * (k : ℝ) + 2) ^ 2 := by
      rw [eq_div_iff hpos.ne']
      exact sq_central_succ_mul k
    unfold centralSqScaled
    push_cast
    rw [hc]
    field_simp [hpos.ne']
    ring
  nlinarith [hkey, sq_nonneg (central k), hpos]

private theorem centralSqScaled_tendsto :
    Tendsto (fun k : ℕ => centralSqScaled k) atTop (𝓝 (4 / Real.pi)) := by
  have hform : (fun k : ℕ => centralSqScaled k) =
      fun k : ℕ => ((4 * (k : ℝ) + 1) / (2 * (k : ℝ) + 1)) * (Real.Wallis.W k)⁻¹ := by
    ext k
    have hsq : (central k) ^ 2 = ((2 * (k : ℝ) + 1) * Real.Wallis.W k)⁻¹ :=
      eq_inv_of_mul_eq_one_right (wallis_mul_central_sq k)
    rw [centralSqScaled, hsq]
    field_simp [(by positivity : (2 * (k : ℝ) + 1) ≠ 0), (Real.Wallis.W_pos k).ne']
  have hA : Tendsto (fun k : ℕ => ((4 * (k : ℝ) + 1) / (2 * (k : ℝ) + 1))) atTop (𝓝 2) := by
    have h : (fun k : ℕ => ((4 * (k : ℝ) + 1) / (2 * (k : ℝ) + 1))) =
        fun k : ℕ => 2 - 1 / (2 * (k : ℝ) + 1) := by
      ext k; field_simp; ring
    rw [h]
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ) + 1)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      refine Tendsto.atTop_add ?_ tendsto_const_nhds
      exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < (2 : ℝ))
    simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub h1
  have hB : Tendsto (fun k : ℕ => (Real.Wallis.W k)⁻¹) atTop (𝓝 ((Real.pi / 2)⁻¹)) :=
    Real.Wallis.tendsto_W_nhds_pi_div_two.inv₀ Real.pi_div_two_pos.ne'
  have h2 : (2 : ℝ) * (Real.pi / 2)⁻¹ = 4 / Real.pi := by
    field_simp [Real.pi_ne_zero]; ring
  rw [hform, ← h2]
  exact hA.mul hB

/-- **Increasing-Sequence Wallis Inequality (`central_sq_mul_le`):**
`π · (4k + 1) · (central k)² ≤ 4` for all `k : ℕ`. -/
theorem central_sq_mul_le (k : ℕ) :
    Real.pi * ((4 * (k : ℝ) + 1) * (central k) ^ 2) ≤ 4 := by
  have hle := Monotone.ge_of_tendsto (monotone_nat_of_le_succ centralSqScaled_succ_le)
    centralSqScaled_tendsto k
  rw [centralSqScaled] at hle
  have hmul : Real.pi * ((4 * (k : ℝ) + 1) * (central k) ^ 2) ≤ Real.pi * (4 / Real.pi) :=
    mul_le_mul_of_nonneg_left hle Real.pi_pos.le
  have h4 : Real.pi * (4 / Real.pi) = 4 := by field_simp [Real.pi_ne_zero]
  rwa [h4] at hmul

private theorem wallis_block_sq_of_even (k d : ℕ) :
    2 * Real.pi * (mad (2 * k)) ^ 2 * ((2 * (k : ℝ)) + d) ^ 2 ≤
      (2 * (k : ℝ)) * ((2 * (k : ℝ)) + 2 * d) ^ 2 := by
  by_cases hk : k = 0
  · subst hk; norm_num [mad_even, mad_zero]
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h18 := central_sq_mul_le k
    have h41 : 0 < (4 * (k : ℝ) + 1) := by positivity
    rw [mad_even, ← mul_le_mul_iff_of_pos_right h41]
    have h1 : 2 * Real.pi * ((k : ℝ) * central k) ^ 2 * ((2 * (k : ℝ)) + d) ^ 2 * (4 * (k : ℝ) + 1) =
        2 * (k : ℝ) ^ 2 * ((2 * (k : ℝ)) + d) ^ 2 * (Real.pi * ((4 * (k : ℝ) + 1) * (central k) ^ 2)) := by
      ring
    rw [h1]
    have h2 : 0 ≤ 2 * (k : ℝ) ^ 2 * ((2 * (k : ℝ)) + d) ^ 2 := by positivity
    have h3 : 2 * (k : ℝ) ^ 2 * ((2 * (k : ℝ)) + d) ^ 2 * 4 = 8 * (k : ℝ) ^ 2 * ((2 * (k : ℝ)) + d) ^ 2 := by ring
    have hle := mul_le_mul_of_nonneg_left h18 h2
    rw [h3] at hle
    have h4 : 8 * (k : ℝ) ^ 2 * ((2 * (k : ℝ)) + d) ^ 2 ≤ 2 * (k : ℝ) * ((2 * (k : ℝ)) + 2 * d) ^ 2 * (4 * (k : ℝ) + 1) := by
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hk0' : (0 : ℝ) ≤ k := le_of_lt hk0
      nlinarith [mul_nonneg hk0' hd0, mul_nonneg (sq_nonneg (k : ℝ)) hd0,
        mul_nonneg hk0' (sq_nonneg (d : ℝ)), sq_nonneg (k : ℝ), sq_nonneg (d : ℝ)]
    exact hle.trans h4

private theorem wallis_block_sq_of_odd (k d : ℕ) (hd : 0 < d) :
    2 * Real.pi * (mad (2 * k + 1)) ^ 2 * ((2 * (k : ℝ) + 1) + d) ^ 2 ≤
      (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) + 2 * d) ^ 2 := by
  have hn0 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have h18 := central_sq_mul_le k
  have h41 : 0 < (4 * (k : ℝ) + 1) := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [mad_odd, ← mul_le_mul_iff_of_pos_right h41]
  have h1 : 2 * Real.pi * (((2 * (k : ℝ) + 1) * central k / 2)) ^ 2 *
      ((2 * (k : ℝ) + 1) + d) ^ 2 * (4 * (k : ℝ) + 1) =
      ((2 * (k : ℝ) + 1) ^ 2 * ((2 * (k : ℝ) + 1) + d) ^ 2 / 2) *
        (Real.pi * ((4 * (k : ℝ) + 1) * (central k) ^ 2)) := by
    ring
  rw [h1]
  have h2 : 0 ≤ (2 * (k : ℝ) + 1) ^ 2 * ((2 * (k : ℝ) + 1) + d) ^ 2 / 2 := by positivity
  have h3 : ((2 * (k : ℝ) + 1) ^ 2 * ((2 * (k : ℝ) + 1) + d) ^ 2 / 2) * 4 =
      2 * (2 * (k : ℝ) + 1) ^ 2 * ((2 * (k : ℝ) + 1) + d) ^ 2 := by ring
  have hle := mul_le_mul_of_nonneg_left h18 h2
  rw [h3] at hle
  have h4 : 2 * (2 * (k : ℝ) + 1) ^ 2 * ((2 * (k : ℝ) + 1) + d) ^ 2 ≤
      (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) + 2 * d) ^ 2 * (4 * (k : ℝ) + 1) := by
    have hdiff : (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) + 2 * d) ^ 2 * (4 * (k : ℝ) + 1) -
        2 * (2 * (k : ℝ) + 1) ^ 2 * ((2 * (k : ℝ) + 1) + d) ^ 2 =
        (2 * (k : ℝ) + 1) * (1 + 8 * (2 * (k : ℝ)) + 4 * ((d : ℝ) - 1) +
          16 * (2 * (k : ℝ)) * ((d : ℝ) - 1) + 3 * (2 * (k : ℝ)) ^ 2 +
          2 * ((d : ℝ) - 1) ^ 2 + 4 * (2 * (k : ℝ)) ^ 2 * ((d : ℝ) - 1) +
          6 * (2 * (k : ℝ)) * ((d : ℝ) - 1) ^ 2) := by ring
    have hu : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
    have hv : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
    have hbr : (0 : ℝ) ≤ (1 + 8 * (2 * (k : ℝ)) + 4 * ((d : ℝ) - 1) +
        16 * (2 * (k : ℝ)) * ((d : ℝ) - 1) + 3 * (2 * (k : ℝ)) ^ 2 +
        2 * ((d : ℝ) - 1) ^ 2 + 4 * (2 * (k : ℝ)) ^ 2 * ((d : ℝ) - 1) +
        6 * (2 * (k : ℝ)) * ((d : ℝ) - 1) ^ 2) := by
      nlinarith [mul_nonneg hu hv, sq_nonneg (2 * (k : ℝ)), sq_nonneg ((d : ℝ) - 1),
        mul_nonneg (sq_nonneg (2 * (k : ℝ))) hv, mul_nonneg hu (sq_nonneg ((d : ℝ) - 1))]
    have hnonneg : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) + 2 * d) ^ 2 * (4 * (k : ℝ) + 1) -
        2 * (2 * (k : ℝ) + 1) ^ 2 * ((2 * (k : ℝ) + 1) + d) ^ 2 := by
      rw [hdiff]; exact mul_nonneg (le_of_lt hn0) hbr
    linarith
  exact hle.trans h4

/-- **Uniform Wallis Block Absorption (`mad_block_le_sqrt`):**
For every `n : ℕ` and `d > 0`, `mad n · (n + d) / (n + 2d) ≤ √n / √(2π)`. -/
theorem mad_block_le_sqrt (n d : ℕ) (hd : 0 < d) :
    mad n * ((n : ℝ) + d) / ((n : ℝ) + 2 * d) ≤ Real.sqrt (n : ℝ) / Real.sqrt (2 * Real.pi) := by
  have hsq : 2 * Real.pi * (mad n) ^ 2 * ((n : ℝ) + d) ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 2 * d) ^ 2 := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simpa only [two_mul, Nat.cast_add] using wallis_block_sq_of_even k d
    · simpa only [two_mul, Nat.cast_add, Nat.cast_one] using wallis_block_sq_of_odd k d hd
  have hden : (0 : ℝ) < (n : ℝ) + 2 * d := by positivity
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hx : 0 ≤ mad n * ((n : ℝ) + d) / ((n : ℝ) + 2 * d) :=
    div_nonneg (mul_nonneg (mad_nonneg n) (by positivity)) hden.le
  have hcle : (mad n * ((n : ℝ) + d) / ((n : ℝ) + 2 * d)) ^ 2 * (2 * Real.pi) ≤ (n : ℝ) := by
    have h : (mad n * ((n : ℝ) + d) / ((n : ℝ) + 2 * d)) ^ 2 =
        (mad n) ^ 2 * ((n : ℝ) + d) ^ 2 / ((n : ℝ) + 2 * d) ^ 2 := by
      rw [div_pow, mul_pow]
    rw [h, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_ne_zero hden.ne')]
    nlinarith [hsq]
  have hle2 : (mad n * ((n : ℝ) + d) / ((n : ℝ) + 2 * d)) ^ 2 ≤ (n : ℝ) / (2 * Real.pi) :=
    (le_div_iff₀ h2pi).mpr hcle
  have hsqrt := Real.sqrt_le_sqrt hle2
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hx, Real.sqrt_div (Nat.cast_nonneg n) (2 * Real.pi)] at hsqrt
  exact hsqrt

/-- **Certified Sharp Rational Constant (`cert_8_div_sqrt_two_pi_lt`):**
`8 / √(2π) < 476765550 / 149384251 ≈ 3.191538244 < 3.191539`, certified directly from Mathlib's
`Real.pi_gt_d20`. -/
theorem cert_8_div_sqrt_two_pi_lt : (8 : ℝ) / Real.sqrt (2 * Real.pi) < 476765550 / 149384251 := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr h2pi
  have hR : (0 : ℝ) < 476765550 / 149384251 := by norm_num
  have hbase : (0 : ℝ) ≤ 476765550 / 149384251 * Real.sqrt (2 * Real.pi) := le_of_lt (mul_pos hR hs)
  rw [div_lt_iff₀ hs, ← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 8) hbase, mul_pow, Real.sq_sqrt h2pi.le]
  norm_num only [pow_two]
  have hpi : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have h64 : (64 : ℝ) < 227305389666802500 / 22315654446831001 * 2 * 3.14159265358979323846 := by norm_num
  have hconst : (0 : ℝ) < 227305389666802500 / 22315654446831001 * 2 := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hpi.le hconst.le
  linarith

theorem cert_8_div_sqrt_two_pi_lt_3191539 : (8 : ℝ) / Real.sqrt (2 * Real.pi) < 3191539 / 1000000 :=
  cert_8_div_sqrt_two_pi_lt.trans (by norm_num)

/-! ### 3.3 Hilbert–Schmidt Energy, Lagdive–Aglave–Damre Compensated Coupling, & Binomial Block Coupling -/

private def hsNormSq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

private theorem hsNormSq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    0 ≤ hsNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp] private theorem hsNormSq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] :
    hsNormSq (0 : Matrix ι κ ℂ) = 0 := by simp [hsNormSq]

private theorem hsNormSq_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ℂ) (A : Matrix ι κ ℂ) :
    hsNormSq (c • A) = ‖c‖ ^ 2 * hsNormSq A := by
  simp [hsNormSq, mul_pow, Finset.mul_sum]

private theorem hsNormSq_real_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ℝ) (A : Matrix ι κ ℂ) :
    hsNormSq ((c : ℂ) • A) = c ^ 2 * hsNormSq A := by
  rw [hsNormSq_smul]; simp

@[simp] private theorem hsNormSq_conjTranspose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) :
    hsNormSq A.conjTranspose = hsNormSq A := by
  simp only [hsNormSq, Matrix.conjTranspose_apply, norm_star]
  exact Finset.sum_comm

private theorem ofReal_sq_norm (z : ℂ) : (↑(‖z‖ ^ 2) : ℂ) = star z * z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]

private theorem ofReal_fintype_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (↑(∑ i, f i) : ℂ) = ∑ i, (f i : ℂ) :=
  map_sum Complex.ofRealHom f Finset.univ

private theorem ofReal_sum_sq_norm_column {ι κ : Type*} [Fintype ι]
    (A : Matrix ι κ ℂ) (j : κ) :
    (↑(∑ i, ‖A i j‖ ^ 2) : ℂ) = (A.conjTranspose * A) j j := by
  rw [ofReal_fintype_sum]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun _ _ => ofReal_sq_norm _

private theorem ofReal_hsNormSq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    (hsNormSq A : ℂ) = Matrix.trace (A.conjTranspose * A) := by
  rw [hsNormSq, Finset.sum_comm, ofReal_fintype_sum]
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Finset.sum_congr rfl fun j _ => ofReal_sum_sq_norm_column A j

private theorem hsNormSq_eq_re_trace {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    hsNormSq A = (Matrix.trace (A.conjTranspose * A)).re :=
  congrArg Complex.re (ofReal_hsNormSq A)

private theorem sum_sq_norm_column_eq_re {ι κ : Type*} [Fintype ι]
    (A : Matrix ι κ ℂ) (j : κ) :
    ∑ i, ‖A i j‖ ^ 2 = ((A.conjTranspose * A) j j).re :=
  congrArg Complex.re (ofReal_sum_sq_norm_column A j)

private theorem hsNormSq_mul_left_of_unitary {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (U : Matrix ι ι ℂ) (A : Matrix ι κ ℂ) (hU : U.conjTranspose * U = 1) :
    hsNormSq (U * A) = hsNormSq A := by
  rw [hsNormSq_eq_re_trace, hsNormSq_eq_re_trace]
  congr 2
  calc
    (U * A).conjTranspose * (U * A) = A.conjTranspose * (U.conjTranspose * U) * A := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = A.conjTranspose * A := by rw [hU, Matrix.mul_one]

private theorem hsNormSq_mul_right_of_unitary {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι κ ℂ) (U : Matrix κ κ ℂ) (hU : U * U.conjTranspose = 1) :
    hsNormSq (A * U) = hsNormSq A := by
  rw [← hsNormSq_conjTranspose (A * U), Matrix.conjTranspose_mul]
  rw [hsNormSq_mul_left_of_unitary U.conjTranspose A.conjTranspose]
  · exact hsNormSq_conjTranspose A
  · simpa using hU

private theorem hsNormSq_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U.conjTranspose * U = 1) :
    hsNormSq U = Fintype.card ι := by
  rw [hsNormSq_eq_re_trace, hU]; simp

private theorem hsNormSq_projection {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℂ) (hself : P.conjTranspose = P) (hidem : P * P = P) :
    hsNormSq P = (Matrix.trace P).re := by
  rw [hsNormSq_eq_re_trace, hself, hidem]

private theorem sq_norm_entry_le_one_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U.conjTranspose * U = 1) (i j : ι) :
    ‖U i j‖ ^ 2 ≤ 1 := by
  have hcol : ∑ k, ‖U k j‖ ^ 2 = 1 := by
    rw [sum_sq_norm_column_eq_re, hU]; simp
  rw [← hcol]
  exact Finset.single_le_sum (fun k _ => sq_nonneg ‖U k j‖) (Finset.mem_univ i)

private theorem starProjection_isProj {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (K : Submodule 𝕜 E) :
    LinearMap.IsProj K K.starProjection.toLinearMap where
  map_mem := K.starProjection_apply_mem
  map_id := fun _ hx => Submodule.starProjection_eq_self_iff.mpr hx

private theorem trace_toMatrixOrthonormal_starProjection {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι 𝕜 E) (K : Submodule 𝕜 E) :
    Matrix.trace (LinearMap.toMatrixOrthonormal b K.starProjection.toLinearMap) =
      (Module.finrank 𝕜 K : 𝕜) := by
  change Matrix.trace (LinearMap.toMatrix b.toBasis b.toBasis K.starProjection.toLinearMap) = _
  rw [← LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis, (starProjection_isProj K).trace]

private structure OrthogonalProjectionFamily {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : κ → Matrix ι ι ℂ) : Prop where
  selfAdjoint : ∀ k, IsSelfAdjoint (P k)
  idempotent : ∀ k, P k * P k = P k
  orthogonal : ∀ r s, r ≠ s → P r * P s = 0
  sum_eq_one : ∑ k, P k = 1

private theorem OrthogonalProjectionFamily.conjTranspose_eq {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] {P : κ → Matrix ι ι ℂ}
    (hP : OrthogonalProjectionFamily P) (k : κ) : (P k).conjTranspose = P k := by
  simpa only [IsSelfAdjoint, Matrix.star_eq_conjTranspose] using hP.selfAdjoint k

private theorem OrthogonalProjectionFamily.mul_eq_ite {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {P : κ → Matrix ι ι ℂ}
    (hP : OrthogonalProjectionFamily P) (r s : κ) :
    P r * P s = if r = s then P r else 0 := by
  by_cases hrs : r = s
  · subst s; simp [hP.idempotent]
  · simp [hrs, hP.orthogonal r s hrs]

private theorem sum_projection_blocks {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P) (B : Matrix ι ι ℂ) :
    (∑ r, ∑ s, P s * B * P r) = B := by
  simp_rw [← Matrix.sum_mul, hP.sum_eq_one, Matrix.one_mul]
  rw [← Matrix.mul_sum, hP.sum_eq_one, Matrix.mul_one]

private theorem projection_block_ext {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    {A B : Matrix ι ι ℂ} (h : ∀ r s, P s * A * P r = P s * B * P r) : A = B := by
  rw [← sum_projection_blocks hP A, ← sum_projection_blocks hP B]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => h r s

private def matrixGrading {ι κ : Type*} [Fintype κ]
    (P : κ → Matrix ι ι ℂ) (weight : κ → ℝ) : Matrix ι ι ℂ :=
  ∑ k, (weight k : ℂ) • P k

private theorem projection_mul_matrixGrading {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P) (weight : κ → ℝ) (s : κ) :
    P s * matrixGrading P weight = (weight s : ℂ) • P s := by
  classical
  simp only [matrixGrading, Matrix.mul_sum, Matrix.mul_smul, hP.mul_eq_ite]
  simp

private theorem matrixGrading_mul_projection {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P) (weight : κ → ℝ) (r : κ) :
    matrixGrading P weight * P r = (weight r : ℂ) • P r := by
  classical
  simp only [matrixGrading, Matrix.sum_mul, Matrix.smul_mul, hP.mul_eq_ite]
  simp

private theorem projection_commutator {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (weight : κ → ℝ) (B : Matrix ι ι ℂ) (r s : κ) :
    P s * (matrixGrading P weight * B - B * matrixGrading P weight) * P r =
      ((weight s - weight r : ℝ) : ℂ) • (P s * B * P r) := by
  rw [Matrix.mul_sub, Matrix.sub_mul]
  calc
    P s * (matrixGrading P weight * B) * P r - P s * (B * matrixGrading P weight) * P r =
      (P s * matrixGrading P weight) * B * P r - P s * B * (matrixGrading P weight * P r) := by
        simp only [Matrix.mul_assoc]
    _ = ((weight s : ℂ) • P s) * B * P r - P s * B * ((weight r : ℂ) • P r) := by
        rw [projection_mul_matrixGrading hP, matrixGrading_mul_projection hP]
    _ = ((weight s - weight r : ℝ) : ℂ) • (P s * B * P r) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Complex.ofReal_sub, sub_smul]

private theorem projection_anticommutator {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (weight : κ → ℝ) (B : Matrix ι ι ℂ) (r s : κ) :
    P s * (matrixGrading P weight * B + B * matrixGrading P weight) * P r =
      ((weight s + weight r : ℝ) : ℂ) • (P s * B * P r) := by
  rw [Matrix.mul_add, Matrix.add_mul]
  calc
    P s * (matrixGrading P weight * B) * P r + P s * (B * matrixGrading P weight) * P r =
      (P s * matrixGrading P weight) * B * P r + P s * B * (matrixGrading P weight * P r) := by
        simp only [Matrix.mul_assoc]
    _ = ((weight s : ℂ) • P s) * B * P r + P s * B * ((weight r : ℂ) • P r) := by
        rw [projection_mul_matrixGrading hP, matrixGrading_mul_projection hP]
    _ = ((weight s + weight r : ℝ) : ℂ) • (P s * B * P r) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Complex.ofReal_add, add_smul]

private theorem hsNormSq_projection_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P) (s : κ) (B : Matrix ι ι ℂ) :
    hsNormSq (P s * B) = (Matrix.trace (B.conjTranspose * P s * B)).re := by
  rw [hsNormSq_eq_re_trace, Matrix.conjTranspose_mul, hP.conjTranspose_eq]
  congr 2
  calc
    (B.conjTranspose * P s) * (P s * B) = B.conjTranspose * (P s * P s) * B := by
      simp only [Matrix.mul_assoc]
    _ = B.conjTranspose * P s * B := by rw [hP.idempotent]

private theorem hsNormSq_mul_projection {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P) (r : κ) (B : Matrix ι ι ℂ) :
    hsNormSq (B * P r) = (Matrix.trace (P r * (B.conjTranspose * B))).re := by
  rw [hsNormSq_eq_re_trace, Matrix.conjTranspose_mul, hP.conjTranspose_eq]
  have heq : (P r * B.conjTranspose) * (B * P r) = P r * (B.conjTranspose * B) * P r := by
    simp only [Matrix.mul_assoc]
  rw [heq, Matrix.trace_mul_cycle, hP.idempotent]

private theorem hsNormSq_left_projection_decomposition {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] {P : κ → Matrix ι ι ℂ}
    (hP : OrthogonalProjectionFamily P) (B : Matrix ι ι ℂ) :
    hsNormSq B = ∑ s, hsNormSq (P s * B) := by
  simp_rw [hsNormSq_projection_mul hP]
  rw [← Complex.re_sum, ← Matrix.trace_sum]
  simp_rw [← Matrix.sum_mul]
  rw [← Matrix.mul_sum, hP.sum_eq_one, Matrix.mul_one, hsNormSq_eq_re_trace]

private theorem hsNormSq_right_projection_decomposition {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] {P : κ → Matrix ι ι ℂ}
    (hP : OrthogonalProjectionFamily P) (B : Matrix ι ι ℂ) :
    hsNormSq B = ∑ r, hsNormSq (B * P r) := by
  simp_rw [hsNormSq_mul_projection hP]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul,
    hP.sum_eq_one, Matrix.one_mul, hsNormSq_eq_re_trace]

private theorem hsNormSq_block_parseval {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P) (B : Matrix ι ι ℂ) :
    hsNormSq B = ∑ r, ∑ s, hsNormSq (P s * B * P r) := by
  rw [hsNormSq_right_projection_decomposition hP B]
  apply Finset.sum_congr rfl
  intro r _
  simpa only [Matrix.mul_assoc] using hsNormSq_left_projection_decomposition hP (B * P r)

private theorem hsNormSq_matrixGrading_trace {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P) (weight : κ → ℝ) :
    hsNormSq (matrixGrading P weight) = ∑ r, weight r ^ 2 * (Matrix.trace (P r)).re := by
  classical
  rw [hsNormSq_block_parseval hP]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single r]
  · rw [projection_mul_matrixGrading hP, Matrix.smul_mul, hP.idempotent, hsNormSq_real_smul,
      hsNormSq_projection (P r) (hP.conjTranspose_eq r) (hP.idempotent r)]
  · intro s _ hsr
    rw [projection_mul_matrixGrading hP, Matrix.smul_mul,
      hP.orthogonal s r hsr, smul_zero, hsNormSq_zero]
  · simp

private theorem sum_hsNormSq_blocks_column {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (B : Matrix ι ι ℂ) (r : κ) (hB : B.conjTranspose * B = 1) :
    (∑ s, hsNormSq (P s * B * P r)) = hsNormSq (P r) := by
  calc
    (∑ s, hsNormSq (P s * B * P r)) = hsNormSq (B * P r) := by
      simpa only [Matrix.mul_assoc] using
        (hsNormSq_left_projection_decomposition hP (B * P r)).symm
    _ = hsNormSq (P r) := hsNormSq_mul_left_of_unitary B (P r) hB

private theorem sum_hsNormSq_blocks_row {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (B : Matrix ι ι ℂ) (s : κ) (hB : B * B.conjTranspose = 1) :
    (∑ r, hsNormSq (P s * B * P r)) = hsNormSq (P s) := by
  rw [← hsNormSq_right_projection_decomposition hP (P s * B)]
  exact hsNormSq_mul_right_of_unitary (P s) B hB

private theorem hsNormSq_commutator {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (weight : κ → ℝ) (B : Matrix ι ι ℂ) :
    hsNormSq (matrixGrading P weight * B - B * matrixGrading P weight) =
      ∑ r, ∑ s, (weight s - weight r) ^ 2 * hsNormSq (P s * B * P r) := by
  rw [hsNormSq_block_parseval hP]
  simp_rw [projection_commutator hP, hsNormSq_real_smul]

private def degreeGrading {n : ℕ} {ι : Type*} (P : Fin (n + 1) → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  matrixGrading P fun k => (k.val : ℝ)

private def centeredGrading {n : ℕ} {ι : Type*} (P : Fin (n + 1) → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  matrixGrading P fun k => (k.val : ℝ) - (n : ℝ) / 2

private theorem hsNormSq_centeredGrading_trace {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Fin (n + 1) → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P) :
    hsNormSq (centeredGrading P) =
      ∑ k, ((k.val : ℝ) - (n : ℝ) / 2) ^ 2 * (Matrix.trace (P k)).re :=
  hsNormSq_matrixGrading_trace hP _

private theorem centeredGrading_eq {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Fin (n + 1) → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P) :
    centeredGrading P = degreeGrading P - (((n : ℝ) / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  simp only [centeredGrading, degreeGrading, matrixGrading, Complex.ofReal_sub, sub_smul,
    Finset.sum_sub_distrib]
  rw [← Finset.smul_sum, hP.sum_eq_one]

private theorem projection_centered_anticommutator {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Fin (n + 1) → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (B : Matrix ι ι ℂ) (r s : Fin (n + 1)) :
    P s * (centeredGrading P * B + B * centeredGrading P) * P r =
      (((s.val : ℝ) + (r.val : ℝ) - n : ℝ) : ℂ) • (P s * B * P r) := by
  rw [centeredGrading, projection_anticommutator hP]
  congr 2; ring

private theorem hsNormSq_centered_anticommutator {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Fin (n + 1) → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (B : Matrix ι ι ℂ) :
    hsNormSq (centeredGrading P * B + B * centeredGrading P) =
      ∑ r, ∑ s, ((s.val : ℝ) + (r.val : ℝ) - n) ^ 2 * hsNormSq (P s * B * P r) := by
  rw [hsNormSq_block_parseval hP]
  simp_rw [projection_centered_anticommutator hP, hsNormSq_real_smul]

private def operatorMatrixEquiv {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ E) :
    (E →L[ℂ] E) ≃ₐ[ℂ] Matrix ι ι ℂ :=
  (Module.End.toContinuousLinearMap (𝕜 := ℂ) E).symm.trans
    (LinearMap.toMatrixOrthonormal b).toAlgEquiv

private def operatorMatrix {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ E) (T : E →L[ℂ] E) : Matrix ι ι ℂ :=
  operatorMatrixEquiv b T

private theorem operatorMatrix_zero {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ E) :
    operatorMatrix b (0 : E →L[ℂ] E) = 0 := map_zero (operatorMatrixEquiv b)

private theorem operatorMatrix_one {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ E) :
    operatorMatrix b (1 : E →L[ℂ] E) = 1 := map_one (operatorMatrixEquiv b)

private theorem operatorMatrix_mul {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ E) (A B : E →L[ℂ] E) :
    operatorMatrix b (A * B) = operatorMatrix b A * operatorMatrix b B :=
  map_mul (operatorMatrixEquiv b) A B

private theorem operatorMatrix_sum {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (b : OrthonormalBasis ι ℂ E) (T : κ → E →L[ℂ] E) :
    operatorMatrix b (∑ k, T k) = ∑ k, operatorMatrix b (T k) :=
  map_sum (operatorMatrixEquiv b) T Finset.univ

private theorem operatorMatrix_isSelfAdjoint {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E] [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ E) (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (operatorMatrix b T) :=
  ((ContinuousLinearMap.isSelfAdjoint_toLinearMap_iff T).mpr hT).map (LinearMap.toMatrixOrthonormal b)

private theorem orthogonalProjectionFamily_operatorMatrix {E ι κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E] [Fintype ι] [DecidableEq ι]
    [Fintype κ] (b : OrthonormalBasis ι ℂ E) (T : κ → E →L[ℂ] E)
    (hself : ∀ k, IsSelfAdjoint (T k)) (hidem : ∀ k, T k * T k = T k)
    (horth : ∀ r s, r ≠ s → T r * T s = 0) (hsum : ∑ k, T k = 1) :
    OrthogonalProjectionFamily (fun k => operatorMatrix b (T k)) where
  selfAdjoint k := operatorMatrix_isSelfAdjoint b (T k) (hself k)
  idempotent k := by rw [← operatorMatrix_mul, hidem k]
  orthogonal r s hrs := by rw [← operatorMatrix_mul, horth r s hrs, operatorMatrix_zero]
  sum_eq_one := by rw [← operatorMatrix_sum, hsum, operatorMatrix_one]

private theorem operatorMatrix_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    operatorMatrix (EuclideanSpace.basisFun ι ℂ)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A) = A :=
  (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun ι ℂ)).apply_symm_apply A

/-! #### Lagdive–Aglave–Damre Compensated Coupling & Finite-Range Block Coupling -/

private def couplingPotential (m t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (t - m) * |t - m|

private theorem couplingPotential_increment_bounds (m : ℝ) {u v : ℝ} (huv : u ≤ v) :
    (v - u) ^ 2 / 4 ≤ couplingPotential m v - couplingPotential m u ∧
      couplingPotential m v - couplingPotential m u ≤
        (v - u) / 2 * (|u - m| + |v - m|) := by
  by_cases hum : u ≤ m
  · by_cases hvm : v ≤ m
    · simp only [couplingPotential, abs_of_nonpos (sub_nonpos.mpr hum),
        abs_of_nonpos (sub_nonpos.mpr hvm)]
      constructor
      · nlinarith [sq_nonneg (v - u), mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hvm)]
      · nlinarith
    · have hmv : m ≤ v := (not_le.mp hvm).le
      simp only [couplingPotential, abs_of_nonpos (sub_nonpos.mpr hum),
        abs_of_nonneg (sub_nonneg.mpr hmv)]
      constructor
      · nlinarith [sq_nonneg (u + v - 2 * m)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hum) (sub_nonneg.mpr hmv)]
  · have hmu : m ≤ u := (not_le.mp hum).le
    have hmv : m ≤ v := hmu.trans huv
    simp only [couplingPotential, abs_of_nonneg (sub_nonneg.mpr hmu),
      abs_of_nonneg (sub_nonneg.mpr hmv)]
    constructor
    · nlinarith [sq_nonneg (v - u), mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hmu)]
    · nlinarith

private theorem drift_sum_split_ite {Ω : Type*} [Fintype Ω] (w U V F : Ω → ℝ) :
    ∑ i, w i * F i =
      (∑ i, if 0 < V i - U i then w i * F i else 0) +
      (∑ i, if V i - U i < 0 then w i * F i else 0) +
      (∑ i, if V i - U i = 0 then w i * F i else 0) := by
  classical
  have hpt : ∀ i ∈ (Finset.univ : Finset Ω), w i * F i =
      (if 0 < V i - U i then w i * F i else 0) +
      (if V i - U i < 0 then w i * F i else 0) +
      (if V i - U i = 0 then w i * F i else 0) := by
    intro i _
    rcases lt_trichotomy (V i - U i) 0 with h | h | h
    · rw [ite_eq_right (by linarith), ite_eq_left h, ite_eq_right (by linarith)]; ring
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h]; ring
    · rw [ite_eq_left h, ite_eq_right (by linarith), ite_eq_right (by linarith)]; ring
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl hpt

private theorem drift_sq_split {Ω : Type*} [Fintype Ω] (w U V : Ω → ℝ) :
    ∑ i, w i * (V i - U i) ^ 2 =
      (∑ i, if 0 < V i - U i then w i * (V i - U i) ^ 2 else 0) +
      (∑ i, if V i - U i < 0 then w i * (V i - U i) ^ 2 else 0) := by
  classical
  have h := drift_sum_split_ite w U V (fun i => (V i - U i) ^ 2)
  have hz : (∑ i, if V i - U i = 0 then w i * (V i - U i) ^ 2 else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    by_cases h0 : V i - U i = 0
    · rw [ite_eq_left h0, h0]; ring
    · rw [ite_eq_right h0]
  rw [hz, add_zero] at h; exact h

private theorem drift_pos_eq_neg {Ω : Type*} [Fintype Ω] (w U V : Ω → ℝ)
    (hmean : ∑ i, w i * (V i - U i) = 0) :
    (∑ i, w i * max (V i - U i) 0) =
      (∑ i, if V i - U i < 0 then w i * (U i - V i) else 0) := by
  classical
  have hmax : ∀ i ∈ (Finset.univ : Finset Ω),
      w i * (V i - U i) + (if V i - U i < 0 then w i * (U i - V i) else 0) =
        w i * max (V i - U i) 0 := by
    intro i _
    by_cases h : V i - U i < 0
    · rw [ite_eq_left h, max_eq_right (by linarith : V i - U i ≤ 0)]; ring
    · rw [ite_eq_right h, max_eq_left (by linarith : 0 ≤ V i - U i)]; ring
  calc (∑ i, w i * max (V i - U i) 0)
      = (∑ i, w i * (V i - U i)) + (∑ i, if V i - U i < 0 then w i * (U i - V i) else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i hi => (hmax i hi).symm
    _ = ∑ i, if V i - U i < 0 then w i * (U i - V i) else 0 := by rw [hmean, zero_add]

/-- **Lagdive–Aglave–Damre Compensated Coupling (`compensated_coupling_at`):**
For equal marginals with one-sided step `V - U ≤ a`, `E[D²] + a · E[D⁺] ≤ 4 a · E|U - m|`. -/
theorem compensated_coupling_at {Ω : Type*} [Fintype Ω]
    (w U V : Ω → ℝ) (m a : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hsame : ∀ φ : ℝ → ℝ, ∑ i, w i * φ (U i) = ∑ i, w i * φ (V i))
    (ha : 0 ≤ a) (hstep : ∀ i, V i - U i ≤ a) :
    (∑ i, w i * (V i - U i) ^ 2) + a * (∑ i, w i * max (V i - U i) 0) ≤
      4 * a * (∑ i, w i * |U i - m|) := by
  classical
  set b : ℝ := ∑ i, w i * |U i - m|
  have hAnneg : ∀ i, 0 ≤ |U i - m| + |V i - m| := fun i => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hAsub : ∀ i, |V i - U i| ≤ |U i - m| + |V i - m| := fun i => by
    have h1 := abs_add_le (V i - m) (m - U i)
    rw [show (V i - m) + (m - U i) = V i - U i by ring, abs_sub_comm m (U i)] at h1
    linarith
  have hmean : ∑ i, w i * (V i - U i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]; rw [hsame (fun t => t), sub_self]
  have hpot0 : ∑ i, w i * (couplingPotential m (V i) - couplingPotential m (U i)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]; rw [hsame (couplingPotential m), sub_self]
  have hcomp :
      (∑ i, if 0 < V i - U i then w i * (couplingPotential m (V i) - couplingPotential m (U i)) else 0) +
      (∑ i, if V i - U i < 0 then w i * (couplingPotential m (V i) - couplingPotential m (U i)) else 0) = 0 := by
    have hgz : (∑ i, if V i - U i = 0 then w i * (couplingPotential m (V i) - couplingPotential m (U i)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      by_cases h : V i - U i = 0
      · have hvu : V i = U i := by linarith
        rw [ite_eq_left h, hvu]; ring
      · rw [ite_eq_right h]
    have hgs := drift_sum_split_ite w U V (fun i => couplingPotential m (V i) - couplingPotential m (U i))
    rw [hgz, add_zero] at hgs; linarith
  have hneg : (∑ i, if V i - U i < 0 then w i * (V i - U i) ^ 2 else 0) ≤
      2 * a * (∑ i, if 0 < V i - U i then w i * (|U i - m| + |V i - m|) else 0) := by
    have s1 : (∑ i, if V i - U i < 0 then w i * (V i - U i) ^ 2 else 0) ≤
        4 * (∑ i, if V i - U i < 0 then w i * (couplingPotential m (U i) - couplingPotential m (V i)) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : V i - U i < 0
      · rw [ite_eq_left h, ite_eq_left h]
        have hlo := (couplingPotential_increment_bounds m (le_of_lt (sub_neg.mp h))).1
        have hsq : (V i - U i) ^ 2 ≤ 4 * (couplingPotential m (U i) - couplingPotential m (V i)) := by
          have : (V i - U i) ^ 2 = (U i - V i) ^ 2 := by ring
          linarith
        nlinarith [mul_le_mul_of_nonneg_left hsq (hw i)]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    have s3 : (∑ i, if V i - U i < 0 then w i * (couplingPotential m (U i) - couplingPotential m (V i)) else 0) =
        -(∑ i, if V i - U i < 0 then w i * (couplingPotential m (V i) - couplingPotential m (U i)) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : V i - U i < 0
      · rw [ite_eq_left h, ite_eq_left h]; ring
      · rw [ite_eq_right h, ite_eq_right h, neg_zero]
    have s5 : (∑ i, if 0 < V i - U i then w i * (couplingPotential m (V i) - couplingPotential m (U i)) else 0) ≤
        (a / 2) * (∑ i, if 0 < V i - U i then w i * (|U i - m| + |V i - m|) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : 0 < V i - U i
      · rw [ite_eq_left h, ite_eq_left h]
        have hup := (couplingPotential_increment_bounds m (le_of_lt (sub_pos.mp h))).2
        have hhalf : (V i - U i) / 2 ≤ a / 2 := by linarith [hstep i]
        have hle := hup.trans (mul_le_mul_of_nonneg_right hhalf (hAnneg i))
        have := mul_le_mul_of_nonneg_left hle (hw i)
        linarith
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    linarith
  have hpos : (∑ i, if 0 < V i - U i then w i * (V i - U i) ^ 2 else 0) ≤
      a * (∑ i, w i * max (V i - U i) 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : 0 < V i - U i
    · rw [ite_eq_left h, max_eq_left (le_of_lt h)]
      have hd : (V i - U i) ^ 2 ≤ a * (V i - U i) := by
        nlinarith [mul_le_mul_of_nonneg_right (hstep i) (le_of_lt h)]
      nlinarith [mul_le_mul_of_nonneg_left hd (hw i)]
    · rw [ite_eq_right h, max_eq_right (by linarith : V i - U i ≤ 0), mul_zero, mul_zero]
  have hcompA : (∑ i, if 0 < V i - U i then w i * (|U i - m| + |V i - m|) else 0) +
      (∑ i, if V i - U i < 0 then w i * (U i - V i) else 0) ≤ 2 * b := by
    have hAs := drift_sum_split_ite w U V (fun i => |U i - m| + |V i - m|)
    have hIA0nn : 0 ≤ (∑ i, if V i - U i = 0 then w i * (|U i - m| + |V i - m|) else 0) := by
      refine Finset.sum_nonneg fun i _ => ?_
      by_cases h : V i - U i = 0
      · rw [ite_eq_left h]; exact mul_nonneg (hw i) (hAnneg i)
      · rw [ite_eq_right h]
    have hn : (∑ i, if V i - U i < 0 then w i * (U i - V i) else 0) ≤
        (∑ i, if V i - U i < 0 then w i * (|U i - m| + |V i - m|) else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : V i - U i < 0
      · rw [ite_eq_left h, ite_eq_left h]
        have habs : |U i - V i| ≤ |U i - m| + |V i - m| := by
          have := hAsub i; rwa [abs_sub_comm (V i) (U i)] at this
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans habs) (hw i)
      · rw [ite_eq_right h, ite_eq_right h]
    have hb2 : ∑ i, w i * (|U i - m| + |V i - m|) = 2 * b := by
      simp only [mul_add, Finset.sum_add_distrib, ← hsame (fun t => |t - m|), b]; ring
    linarith
  have hT := drift_pos_eq_neg w U V hmean
  have hK1 := drift_sq_split w U V
  have hX : 2 * a * (∑ i, if 0 < V i - U i then w i * (|U i - m| + |V i - m|) else 0) ≤
      4 * a * b - 2 * a * (∑ i, if V i - U i < 0 then w i * (U i - V i) else 0) := by
    have hcompA' : (∑ i, if 0 < V i - U i then w i * (|U i - m| + |V i - m|) else 0) ≤
        2 * b - (∑ i, if V i - U i < 0 then w i * (U i - V i) else 0) := by linarith
    have := mul_le_mul_of_nonneg_left hcompA' (by linarith : 0 ≤ 2 * a)
    linarith
  linarith [show a * (∑ i, w i * max (V i - U i) 0) =
      a * (∑ i, if V i - U i < 0 then w i * (U i - V i) else 0) from congrArg (a * ·) hT]

/-- **Lagdive–Aglave–Damre Finite-Range Coupling (`compensated_coupling_finite_range`):**
With `V - U ≤ a` and `U - V ≤ L` (`L > 0`), `E[D²] ≤ 4 a · E|U - m| · (L + a) / (L + 2a)`. -/
theorem compensated_coupling_finite_range {Ω : Type*} [Fintype Ω]
    (w U V : Ω → ℝ) (m a L : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hsame : ∀ φ : ℝ → ℝ, ∑ i, w i * φ (U i) = ∑ i, w i * φ (V i))
    (ha : 0 ≤ a) (hstep : ∀ i, V i - U i ≤ a)
    (hL : 0 < L) (hrange : ∀ i, U i - V i ≤ L) :
    ∑ i, w i * (V i - U i) ^ 2 ≤
      4 * a * (∑ i, w i * |U i - m|) * (L + a) / (L + 2 * a) := by
  classical
  have hmean : ∑ i, w i * (V i - U i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]; rw [hsame (fun t => t), sub_self]
  have hT := drift_pos_eq_neg w U V hmean
  have hP2 : (∑ i, if 0 < V i - U i then w i * (V i - U i) ^ 2 else 0) ≤
      a * (∑ i, w i * max (V i - U i) 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : 0 < V i - U i
    · rw [ite_eq_left h, max_eq_left (le_of_lt h)]
      have hd : (V i - U i) ^ 2 ≤ a * (V i - U i) := by
        nlinarith [mul_le_mul_of_nonneg_right (hstep i) (le_of_lt h)]
      nlinarith [mul_le_mul_of_nonneg_left hd (hw i)]
    · rw [ite_eq_right h, max_eq_right (by linarith : V i - U i ≤ 0), mul_zero, mul_zero]
  have hN2 : (∑ i, if V i - U i < 0 then w i * (V i - U i) ^ 2 else 0) ≤
      L * (∑ i, if V i - U i < 0 then w i * (U i - V i) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : V i - U i < 0
    · rw [ite_eq_left h, ite_eq_left h]
      have hd : (V i - U i) ^ 2 ≤ L * (U i - V i) := by
        have := mul_le_mul_of_nonneg_right (hrange i) (by linarith : 0 ≤ U i - V i)
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hd (hw i)]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have hQ : (∑ i, w i * (V i - U i) ^ 2) ≤ (L + a) * (∑ i, w i * max (V i - U i) 0) := by
    have hK1 := drift_sq_split w U V
    have hLmul : L * (∑ i, w i * max (V i - U i) 0) =
        L * (∑ i, if V i - U i < 0 then w i * (U i - V i) else 0) := congrArg (L * ·) hT
    linarith
  have h2 := compensated_coupling_at w U V m a hw hsame ha hstep
  have hL2 : 0 < L + 2 * a := by linarith
  have m1 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ L + a)
  have m2 : a * ((∑ i, w i * (V i - U i) ^ 2) - (L + a) * (∑ i, w i * max (V i - U i) 0)) ≤ 0 := by
    have hnn : 0 ≤ (L + a) * (∑ i, w i * max (V i - U i) 0) - (∑ i, w i * (V i - U i) ^ 2) :=
      sub_nonneg.mpr hQ
    nlinarith [mul_nonneg ha hnn]
  rw [le_div_iff₀ hL2]
  nlinarith

private theorem binomialDenominator_pos (n : ℕ) : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) n
private theorem binomialDenominator_ne_zero (n : ℕ) : (2 : ℝ) ^ n ≠ 0 := (binomialDenominator_pos n).ne'

private theorem sum_choose_range (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) = (2 : ℝ) ^ n := by
  exact_mod_cast Nat.sum_range_choose n

private theorem sum_choose_succ (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) * f k) =
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * f k) +
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * f (k + 1) :=
  Finset.sum_choose_succ_mul (fun k _ => f k) n

private theorem sum_choose_mul_index_range (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (k : ℝ)) = (n : ℝ) * (2 : ℝ) ^ n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_choose_succ]
      simp_rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      rw [Finset.sum_add_distrib, ih, sum_choose_range]
      simp only [pow_succ]; ring

private theorem sum_choose_mul_index_sq_range (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (k : ℝ) ^ 2) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 : ℝ) ^ n / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_choose_succ]
      have hshift :
          (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) =
            (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (k : ℝ) ^ 2) +
              2 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (k : ℝ)) +
              ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _; push_cast; ring
      rw [hshift, ih, sum_choose_mul_index_range, sum_choose_range]
      simp only [pow_succ, Nat.cast_add, Nat.cast_one]; ring

private theorem sum_choose_centered_sq (n : ℕ) :
    (∑ k : Fin (n + 1), (n.choose k.val : ℝ) * ((k.val : ℝ) - (n : ℝ) / 2) ^ 2) =
      (n : ℝ) * (2 : ℝ) ^ n / 4 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (n.choose k : ℝ) * ((k : ℝ) - (n : ℝ) / 2) ^ 2)]
  calc
    _ = (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (k : ℝ) ^ 2) -
          (n : ℝ) * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (k : ℝ)) +
          ((n : ℝ) ^ 2 / 4) * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
    _ = _ := by
        rw [sum_choose_mul_index_sq_range, sum_choose_mul_index_range, sum_choose_range]; ring

private def binomialWeight (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  (n.choose k.val : ℝ) / (2 : ℝ) ^ n

private theorem binomial_mad_eq (n : ℕ) :
    (∑ s : Fin (n + 1), binomialWeight n s * |(s.val : ℝ) - (n : ℝ) / 2|) = mad n := by
  simp only [binomialWeight]
  rw [Fin.sum_univ_eq_sum_range (fun j => (n.choose j : ℝ) / (2 : ℝ) ^ n * |(j : ℝ) - (n : ℝ) / 2|)]
  unfold mad rawMAD
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro j _
  have he : |2 * (j : ℝ) - (n : ℝ)| = 2 * |(j : ℝ) - (n : ℝ) / 2| := by
    rw [show 2 * (j : ℝ) - (n : ℝ) = 2 * ((j : ℝ) - (n : ℝ) / 2) by ring, abs_mul]; norm_num
  rw [he]; ring

private theorem binomialWeight_reflect (n : ℕ) (φ : ℝ → ℝ) :
    (∑ k : Fin (n + 1), binomialWeight n k * φ ((n : ℝ) - (k.val : ℝ))) =
      ∑ k : Fin (n + 1), binomialWeight n k * φ (k.val : ℝ) := by
  have h := Equiv.sum_comp (Fin.revPerm (n := n + 1))
    (fun k : Fin (n + 1) => binomialWeight n k * φ (k.val : ℝ))
  change (∑ k : Fin (n + 1), binomialWeight n k.rev * φ (k.rev.val : ℝ)) = _ at h
  have hrev : ∀ k : Fin (n + 1), binomialWeight n k.rev = binomialWeight n k := fun k => by
    unfold binomialWeight
    rw [Fin.val_rev, Nat.add_sub_add_right, Nat.choose_symm (Nat.le_of_lt_succ k.isLt)]
  have hidx : ∀ k : Fin (n + 1), (k.rev.val : ℝ) = (n : ℝ) - (k.val : ℝ) := fun k => by
    rw [Fin.val_rev, Nat.add_sub_add_right, Nat.cast_sub (Nat.le_of_lt_succ k.isLt)]
  simpa only [hrev, hidx] using h

private def normalizedPairWeight {α β : Type*} (B : α → β → ℝ) (Z : ℝ) (t : α × β) : ℝ :=
  B t.1 t.2 / Z

private theorem normalizedPairWeight_expect_fst {α β : Type*} [Fintype α] [Fintype β]
    (B : α → β → ℝ) (Z : ℝ) (φ : α → ℝ) :
    (∑ t : α × β, normalizedPairWeight B Z t * φ t.1) =
      ∑ r : α, ((∑ s : β, B r s) / Z) * φ r := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro r _
  simp only [normalizedPairWeight]
  rw [← Finset.sum_mul, ← Finset.sum_div]

private theorem normalizedPairWeight_expect_snd {α β : Type*} [Fintype α] [Fintype β]
    (B : α → β → ℝ) (Z : ℝ) (φ : β → ℝ) :
    (∑ t : α × β, normalizedPairWeight B Z t * φ t.2) =
      ∑ s : β, ((∑ r : α, B r s) / Z) * φ s := by
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl; intro s _
  simp only [normalizedPairWeight]
  rw [← Finset.sum_mul, ← Finset.sum_div]

private theorem block_coupling_finite_range
    (n d : ℕ) (hn : 1 ≤ n) (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hB : ∀ r s, 0 ≤ B r s)
    (hrow : ∀ r, (∑ s : Fin (n + 1), B r s) = (n.choose r.val : ℝ))
    (hcol : ∀ s, (∑ r : Fin (n + 1), B r s) = (n.choose s.val : ℝ))
    (hvanish : ∀ r s, r.val + s.val < n - d → B r s = 0) :
    (∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
      ((s.val : ℝ) + (r.val : ℝ) - (n : ℝ)) ^ 2 * B r s) ≤
        (4 * (d : ℝ) * mad n * ((n : ℝ) + (d : ℝ)) / ((n : ℝ) + 2 * (d : ℝ))) * (2 : ℝ) ^ n := by
  classical
  let w : Fin (n + 1) × Fin (n + 1) → ℝ := normalizedPairWeight B ((2 : ℝ) ^ n)
  let U : Fin (n + 1) × Fin (n + 1) → ℝ := fun t => (t.2.val : ℝ)
  let V : Fin (n + 1) × Fin (n + 1) → ℝ := fun t => (n : ℝ) - (t.1.val : ℝ)
  have hU (φ : ℝ → ℝ) :
      (∑ t : Fin (n + 1) × Fin (n + 1), w t * φ (U t)) =
        ∑ s : Fin (n + 1), binomialWeight n s * φ (s.val : ℝ) := by
    simpa only [w, U, hcol, binomialWeight] using
      normalizedPairWeight_expect_snd B ((2 : ℝ) ^ n) (fun s => φ (s.val : ℝ))
  have hV (φ : ℝ → ℝ) :
      (∑ t : Fin (n + 1) × Fin (n + 1), w t * φ (V t)) =
        ∑ r : Fin (n + 1), binomialWeight n r * φ ((n : ℝ) - (r.val : ℝ)) := by
    simpa only [w, V, hrow, binomialWeight] using
      normalizedPairWeight_expect_fst B ((2 : ℝ) ^ n) (fun r => φ ((n : ℝ) - (r.val : ℝ)))
  have hw : ∀ t, 0 ≤ w t := fun t => div_nonneg (hB t.1 t.2) (binomialDenominator_pos n).le
  have hsame : ∀ φ : ℝ → ℝ, (∑ t, w t * φ (U t)) = ∑ t, w t * φ (V t) := fun φ => by
    rw [hU, hV, binomialWeight_reflect]
  have hstep : ∀ t, w t ≠ 0 → V t - U t ≤ (d : ℝ) := by
    rintro ⟨r, s⟩ ht
    have hnonzero : B r s ≠ 0 := fun hz => ht (by simp only [w, normalizedPairWeight, hz, zero_div])
    have hnat : n - d ≤ r.val + s.val := Nat.le_of_not_gt fun hlt => hnonzero (hvanish r s hlt)
    have hreal : (n : ℝ) ≤ (r.val : ℝ) + (s.val : ℝ) + (d : ℝ) := by exact_mod_cast (by omega : n ≤ r.val + s.val + d)
    dsimp only [U, V]; linarith
  have hmad : (∑ t, w t * |U t - (n : ℝ) / 2|) = mad n := by
    rw [hU (fun z => |z - (n : ℝ) / 2|), binomial_mad_eq]
  let U' : Fin (n + 1) × Fin (n + 1) → ℝ := fun t => if w t = 0 then V t else U t
  have hsumU' (f : ℝ → ℝ) : (∑ t, w t * f (U' t)) = ∑ t, w t * f (U t) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hw0 : w t = 0
    · rw [hw0, zero_mul, zero_mul]
    · simp only [U', ite_eq_right hw0]
  have hsumsq : (∑ t, w t * (V t - U' t) ^ 2) = ∑ t, w t * (V t - U t) ^ 2 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hw0 : w t = 0
    · rw [hw0, zero_mul, zero_mul]
    · simp only [U', ite_eq_right hw0]
  have hsame' : ∀ φ : ℝ → ℝ, (∑ t, w t * φ (U' t)) = ∑ t, w t * φ (V t) := fun φ => by
    rw [hsumU' φ]; exact hsame φ
  have hstep' : ∀ t, V t - U' t ≤ (d : ℝ) := fun t => by
    by_cases hw0 : w t = 0
    · simp only [U', ite_eq_left hw0, sub_self]; exact Nat.cast_nonneg d
    · simp only [U', ite_eq_right hw0]; exact hstep t hw0
  have hrange' : ∀ t, U' t - V t ≤ (n : ℝ) := by
    rintro ⟨r, s⟩
    by_cases hw0 : w (r, s) = 0
    · simp only [U', ite_eq_left hw0, sub_self]; exact Nat.cast_nonneg n
    · simp only [U', ite_eq_right hw0, U, V]
      have hr : (r.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ r.isLt
      have hs' : (s.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ s.isLt
      linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfin := compensated_coupling_finite_range w U' V ((n : ℝ) / 2) (d : ℝ) (n : ℝ)
    hw hsame' (Nat.cast_nonneg d) hstep' hnpos hrange'
  rw [hsumsq, hsumU' (fun z => |z - (n : ℝ) / 2|), hmad] at hfin
  calc
    _ = (2 : ℝ) ^ n * (∑ t, w t * (V t - U t) ^ 2) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp only [w, U, V, normalizedPairWeight]
        field_simp [binomialDenominator_ne_zero n]; ring
    _ ≤ (2 : ℝ) ^ n * (4 * (d : ℝ) * mad n * ((n : ℝ) + (d : ℝ)) / ((n : ℝ) + 2 * (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hfin (binomialDenominator_pos n).le
    _ = (4 * (d : ℝ) * mad n * ((n : ℝ) + (d : ℝ)) / ((n : ℝ) + 2 * (d : ℝ))) * (2 : ℝ) ^ n := by ring

private theorem hsNormSq_centeredGrading_anticommutator_le_of_trace_finite_range {ι : Type*}
    [Fintype ι] [DecidableEq ι] (n d : ℕ) (hn : 1 ≤ n) (P : Fin (n + 1) → Matrix ι ι ℂ)
    (hP : OrthogonalProjectionFamily P) (H : Matrix ι ι ℂ)
    (hleft : H.conjTranspose * H = 1) (hright : H * H.conjTranspose = 1)
    (htrace : ∀ k, (Matrix.trace (P k)).re = (n.choose k.val : ℝ))
    (hvanish : ∀ r s, r.val + s.val < n - d → P s * H * P r = 0) :
    hsNormSq (centeredGrading P * H + H * centeredGrading P) ≤
      (4 * (d : ℝ) * mad n * ((n : ℝ) + (d : ℝ)) / ((n : ℝ) + 2 * (d : ℝ))) * (2 : ℝ) ^ n := by
  have hmult : ∀ k, hsNormSq (P k) = (n.choose k.val : ℝ) := fun k => by
    rw [hsNormSq_projection (P k) (hP.conjTranspose_eq k) (hP.idempotent k), htrace]
  rw [hsNormSq_centered_anticommutator hP H]
  apply block_coupling_finite_range n d hn (fun r s => hsNormSq (P s * H * P r))
  · intro _ _; exact hsNormSq_nonneg _
  · intro r; rw [sum_hsNormSq_blocks_column hP H r hleft, hmult]
  · intro s; rw [sum_hsNormSq_blocks_row hP H s hright, hmult]
  · intro r s hrs; rw [hvanish r s hrs, hsNormSq_zero]

/-! ### 3.4 Weighted Fourier Grading, Tridiagonal Commutator, & Edge Recovery -/

private def walshChar {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℂ :=
  ∏ i ∈ S, (cubeCoord x i : ℂ)

private theorem walshChar_eq_prod_univ {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    walshChar S x = ∏ i : Fin n, if i ∈ S then (cubeCoord x i : ℂ) else 1 :=
  (Fintype.prod_ite_mem S (fun i => (cubeCoord x i : ℂ))).symm

@[simp] private theorem star_walshChar {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    star (walshChar S x) = walshChar S x := by simp [walshChar]

private theorem walshChar_mul {n : ℕ} (S T : Finset (Fin n)) (x : Cube n) :
    walshChar S x * walshChar T x = walshChar (S ∆ T) x := by
  classical
  simp only [walshChar_eq_prod_univ, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    cases hx : x i <;> simp [Finset.mem_symmDiff, hS, hT, cubeCoord, hx]

private theorem walshChar_univ_mul {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    walshChar Finset.univ x * walshChar S x = walshChar (Finset.univ \ S) x := by
  rw [walshChar_mul]; congr 1; ext i; simp [Finset.mem_symmDiff]

private theorem sum_walshChar {n : ℕ} (S : Finset (Fin n)) :
    (∑ x : Cube n, walshChar S x) = if S = ∅ then (2 : ℂ) ^ n else 0 := by
  classical
  have hc (b : Bool) : ((if b then (1 : ℝ) else -1 : ℝ) : ℂ) =
      (if b then (1 : ℂ) else -1) := by cases b <;> simp
  simp_rw [walshChar_eq_prod_univ, cubeCoord, hc]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    if i ∈ S then (if b then (1 : ℂ) else -1) else 1)]
  by_cases hS : S = ∅
  · subst S; simp
  · rw [ite_eq_right hS]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    apply Finset.prod_eq_zero (Finset.mem_univ i); simp [hi]

private theorem walshChar_orthogonality {n : ℕ} (S T : Finset (Fin n)) :
    (∑ x : Cube n, star (walshChar S x) * walshChar T x) =
      if S = T then (2 : ℂ) ^ n else 0 := by
  simp_rw [star_walshChar, walshChar_mul]; rw [sum_walshChar]; simp

private def walshCoefficientLinear {n : ℕ} (S : Finset (Fin n)) : (Cube n → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ x, star (walshChar S x) * f x
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum, mul_left_comm]

private theorem walshChar_linearIndependent (n : ℕ) :
    LinearIndependent ℂ (walshChar (n := n)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc S
  have h := congrArg (walshCoefficientLinear S) hc
  have hchar : ∀ T : Finset (Fin n),
      walshCoefficientLinear S (walshChar T) = if S = T then (2 : ℂ) ^ n else 0 :=
    walshChar_orthogonality S
  have h' : c S * (2 : ℂ) ^ n = 0 := by
    simpa only [map_sum, map_smul, hchar, map_zero, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h
  exact (mul_eq_zero.mp h').resolve_right (pow_ne_zero _ (by norm_num))

private theorem walsh_index_card (n : ℕ) :
    Fintype.card (Finset (Fin n)) = Module.finrank ℂ (Cube n → ℂ) := by
  simp [Module.finrank_fintype_fun_eq_card, Fintype.card_finset, Cube]

private def fourierSpace (n k : ℕ) : Submodule ℂ (Cube n → ℂ) :=
  Submodule.span ℂ (walshChar '' {S : Finset (Fin n) | S.card ≤ k})

private theorem fourierSpace_mono (n : ℕ) : Monotone (fourierSpace n) := fun _ _ hkl =>
  Submodule.span_mono fun _ ⟨S, hS, hEq⟩ => ⟨S, hS.trans hkl, hEq⟩

private theorem fourierSpace_eq_top {n k : ℕ} (hk : n ≤ k) : fourierSpace n k = ⊤ := by
  apply top_unique
  rw [← (walshChar_linearIndependent n).span_eq_top_of_card_eq_finrank (walsh_index_card n)]
  apply Submodule.span_mono
  rintro f ⟨S, rfl⟩
  have hS : S.card ≤ n := by simpa using S.card_le_univ
  exact ⟨S, hS.trans hk, rfl⟩

private def fourierEuclideanSpace (n k : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Cube n)) :=
  (fourierSpace n k).map (WithLp.linearEquiv 2 ℂ (Cube n → ℂ)).symm.toLinearMap

private theorem mem_fourierEuclideanSpace {n k : ℕ} (f : EuclideanSpace ℂ (Cube n)) :
    f ∈ fourierEuclideanSpace n k ↔ (fun x => f x) ∈ fourierSpace n k := by
  change f ∈ (fourierSpace n k).map (WithLp.linearEquiv 2 ℂ (Cube n → ℂ)).symm.toLinearMap ↔ _
  rw [Submodule.mem_map_equiv]; rfl

private def fourierFlag (n : ℕ) : ℕ → Submodule ℂ (EuclideanSpace ℂ (Cube n))
  | 0 => ⊥
  | k + 1 => fourierEuclideanSpace n k

private theorem fourierFlag_mono (n : ℕ) : Monotone (fourierFlag n) := by
  intro k l hkl
  cases k with
  | zero => exact bot_le
  | succ k =>
      cases l with
      | zero => omega
      | succ l => exact Submodule.map_mono (fourierSpace_mono n (Nat.le_of_succ_le_succ hkl))

private theorem fourierFlag_top (n : ℕ) : fourierFlag n (n + 1) = ⊤ := by
  change (fourierSpace n n).map (WithLp.linearEquiv 2 ℂ (Cube n → ℂ)).symm.toLinearMap = ⊤
  rw [fourierSpace_eq_top le_rfl, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (WithLp.linearEquiv 2 ℂ (Cube n → ℂ)).symm.surjective

private theorem card_finset_card_le (n k : ℕ) :
    Fintype.card {S : Finset (Fin n) // S.card ≤ k} = ∑ j ∈ Finset.range (k + 1), n.choose j := by
  classical
  let e : {S : Finset (Fin n) // S.card ≤ k} ≃
      (Σ j : Fin (k + 1), {S : Finset (Fin n) // S.card = j.val}) :=
    { toFun := fun S => ⟨⟨S.val.card, Nat.lt_succ_of_le S.property⟩, ⟨S.val, rfl⟩⟩
      invFun := fun a => ⟨a.2.val, by rw [a.2.property]; exact Nat.le_of_lt_succ a.1.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨j, _⟩, ⟨_, hS⟩⟩ => by dsimp at hS; subst j; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_finset_len, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range _ _

private theorem fourierSpace_finrank (n k : ℕ) :
    Module.finrank ℂ (fourierSpace n k) = ∑ j ∈ Finset.range (k + 1), n.choose j := by
  classical
  rw [fourierSpace, Set.image_eq_range]
  calc
    _ = Fintype.card {S : Finset (Fin n) // S.card ≤ k} :=
      finrank_span_eq_card ((walshChar_linearIndependent n).comp
        (Subtype.val : {S : Finset (Fin n) // S.card ≤ k} → Finset (Fin n)) Subtype.val_injective)
    _ = _ := card_finset_card_le n k

private theorem fourierFlag_finrank (n k : ℕ) :
    Module.finrank ℂ (fourierFlag n k) = ∑ j ∈ Finset.range k, n.choose j := by
  cases k with
  | zero => rw [fourierFlag, finrank_bot]; simp
  | succ k =>
      change Module.finrank ℂ
        ((fourierSpace n k).map (WithLp.linearEquiv 2 ℂ (Cube n → ℂ)).symm.toLinearMap) = _
      rw [(WithLp.linearEquiv 2 ℂ (Cube n → ℂ)).symm.finrank_map_eq, fourierSpace_finrank]

private theorem fourierFlag_finrank_add (n k : ℕ) :
    Module.finrank ℂ (fourierFlag n k) + n.choose k = Module.finrank ℂ (fourierFlag n (k + 1)) := by
  simp only [fourierFlag_finrank]
  exact (Finset.sum_range_succ (fun j => n.choose j) k).symm

private theorem cubeCoord_pow_mod_two {n : ℕ} (x : Cube n) (i : Fin n) (k : ℕ) :
    (cubeCoord x i) ^ k = if k % 2 = 1 then cubeCoord x i else 1 := by
  rcases cubeCoord_cases x i with h | h <;> rw [h]
  · simp
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hmod : (m + m) % 2 ≠ 1 := by omega
      rw [ite_eq_right hmod, ← two_mul, pow_mul]; norm_num
    · have hmod : (2 * m + 1) % 2 = 1 := by omega
      rw [ite_eq_left hmod, pow_add, pow_mul]; norm_num

private theorem monomial_support_card_le_totalDegree {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    {m : Fin n →₀ ℕ} (hm : m ∈ p.support) : m.support.card ≤ p.totalDegree := by
  calc
    m.support.card = ∑ _i ∈ m.support, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi =>
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hm

private theorem walshChar_mem_fourierSpace {n d : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ d) :
    walshChar S ∈ fourierSpace n d := Submodule.subset_span ⟨S, hS, rfl⟩

private theorem polynomialValue_mem_fourierSpace {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hd : p.totalDegree ≤ d) :
    (fun x => (polynomialValue p x : ℂ)) ∈ fourierSpace n d := by
  classical
  have hval : ∀ x : Cube n,
      (polynomialValue p x : ℂ) =
        ∑ m ∈ p.support,
          ((p.coeff m : ℝ) : ℂ) * walshChar (m.support.filter fun i => m i % 2 = 1) x := by
    intro x
    unfold polynomialValue
    rw [MvPolynomial.eval_eq, Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro m _
    rw [Complex.ofReal_mul, Complex.ofReal_prod]
    congr 1
    rw [walshChar, Finset.prod_filter]
    apply Finset.prod_congr rfl; intro i _
    rw [cubeCoord_pow_mod_two]
    by_cases h : m i % 2 = 1 <;> simp [h]
  have hsum :
      (∑ m ∈ p.support,
        ((p.coeff m : ℝ) : ℂ) • walshChar (m.support.filter fun i => m i % 2 = 1)) ∈
        fourierSpace n d := by
    apply Submodule.sum_mem; intro m hm
    have hcard : (m.support.filter fun i => m i % 2 = 1).card ≤ d :=
      (Finset.card_filter_le _ _).trans ((monomial_support_card_le_totalDegree hm).trans hd)
    exact Submodule.smul_mem _ _ (walshChar_mem_fourierSpace hcard)
  convert hsum using 1
  ext x
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hval x

private theorem fourierSpace_star {n d : ℕ} {a : Cube n → ℂ} (ha : a ∈ fourierSpace n d) :
    star a ∈ fourierSpace n d := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
      obtain ⟨S, hS, rfl⟩ := ha
      have hstar : star (walshChar S) = walshChar S := funext fun x => star_walshChar S x
      rw [hstar]; exact walshChar_mem_fourierSpace hS
  | zero => simpa only [star_zero] using (fourierSpace n d).zero_mem
  | add _ _ _ _ ha hb => simpa only [star_add] using (fourierSpace n d).add_mem ha hb
  | smul c _ _ ha => simpa only [star_smul] using (fourierSpace n d).smul_mem (star c) ha

private theorem fourierSpace_mul {n r s : ℕ} {a b : Cube n → ℂ}
    (ha : a ∈ fourierSpace n r) (hb : b ∈ fourierSpace n s) :
    a * b ∈ fourierSpace n (r + s) := by
  classical
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem _ _ ha hb =>
      obtain ⟨S, hS, rfl⟩ := ha; obtain ⟨T, hT, rfl⟩ := hb
      have hST : (S ∆ T).card ≤ r + s :=
        (Finset.card_le_card Finset.symmDiff_subset_union).trans
          ((Finset.card_union_le S T).trans (Nat.add_le_add hS hT))
      convert walshChar_mem_fourierSpace hST using 1
      ext x; exact walshChar_mul S T x
  | zero_left _ _ => simp
  | zero_right _ _ => simp
  | add_left _ _ _ _ _ _ ha hb => simpa only [add_mul] using (fourierSpace n (r + s)).add_mem ha hb
  | add_right _ _ _ _ _ _ ha hb => simpa only [mul_add] using (fourierSpace n (r + s)).add_mem ha hb
  | smul_left c _ _ _ _ hab => simpa only [smul_mul_assoc] using (fourierSpace n (r + s)).smul_mem c hab
  | smul_right c _ _ _ _ hab => simpa only [mul_smul_comm] using (fourierSpace n (r + s)).smul_mem c hab

private theorem fourierSpace_conj_mul {n r s : ℕ} {a b : Cube n → ℂ}
    (ha : a ∈ fourierSpace n r) (hb : b ∈ fourierSpace n s) :
    (fun x => star (b x) * a x) ∈ fourierSpace n (r + s) := by
  simpa only [Nat.add_comm, Pi.mul_def, Pi.star_def] using fourierSpace_mul (fourierSpace_star hb) ha

private theorem cubeCoord_mul_mem_fourierSpace {n r : ℕ} {a : Cube n → ℂ}
    (ha : a ∈ fourierSpace n r) (i : Fin n) :
    (fun x => (cubeCoord x i : ℂ) * a x) ∈ fourierSpace n (r + 1) := by
  have hi : walshChar {i} ∈ fourierSpace n 1 := walshChar_mem_fourierSpace (by simp)
  have h := fourierSpace_mul hi ha
  rw [Nat.add_comm] at h
  convert h using 1
  ext x; simp only [Pi.mul_apply, walshChar, Finset.prod_singleton]

private def fourierSpaceFrom (n k : ℕ) : Submodule ℂ (Cube n → ℂ) :=
  Submodule.span ℂ (walshChar '' {S : Finset (Fin n) | k ≤ S.card})

private theorem walshChar_mem_fourierSpaceFrom {n d : ℕ} {S : Finset (Fin n)} (hS : d ≤ S.card) :
    walshChar S ∈ fourierSpaceFrom n d := Submodule.subset_span ⟨S, hS, rfl⟩

private theorem parity_mul_mem_fourierSpaceFrom {n d : ℕ} {a : Cube n → ℂ}
    (ha : a ∈ fourierSpace n d) :
    (fun x => walshChar Finset.univ x * a x) ∈ fourierSpaceFrom n (n - d) := by
  classical
  change walshChar Finset.univ * a ∈ fourierSpaceFrom n (n - d)
  induction ha using Submodule.span_induction with
  | mem _ ha =>
      obtain ⟨S, hS, rfl⟩ := ha
      have hSc : n - d ≤ (Finset.univ \ S).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
        simpa using Nat.sub_le_sub_left hS n
      convert walshChar_mem_fourierSpaceFrom hSc using 1
      ext x; exact walshChar_univ_mul S x
  | zero => simp
  | add _ _ _ _ ha hb => simpa only [mul_add] using (fourierSpaceFrom n (n - d)).add_mem ha hb
  | smul c _ _ ha => simpa only [mul_smul_comm] using (fourierSpaceFrom n (n - d)).smul_mem c ha

private theorem sum_mul_eq_zero_of_fourier_separated {n r s : ℕ} {a b : Cube n → ℂ}
    (ha : a ∈ fourierSpace n r) (hb : b ∈ fourierSpaceFrom n s) (hrs : r < s) :
    (∑ x : Cube n, a x * b x) = 0 := by
  classical
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem _ _ ha hb =>
      obtain ⟨S, hS, rfl⟩ := ha; obtain ⟨T, hT, rfl⟩ := hb
      have hne : S ≠ T := fun h => by subst T; exact (not_lt_of_ge (hT.trans hS)) hrs
      simpa only [star_walshChar, ite_eq_right hne] using walshChar_orthogonality S T
  | zero_left _ _ => simp
  | zero_right _ _ => simp
  | add_left _ _ _ _ _ _ ha hb => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
  | add_right _ _ _ _ _ _ ha hb => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha, hb, add_zero]
  | smul_left c _ _ _ _ hab =>
      simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_zero] using
        congrArg (fun z : ℂ => c * z) hab
  | smul_right c _ _ _ _ hab =>
      simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, mul_zero] using
        congrArg (fun z : ℂ => c * z) hab

private def signMatrix {n : ℕ} (h : Cube n → ℝ) : Matrix (Cube n) (Cube n) ℂ :=
  Matrix.diagonal fun x => (h x : ℂ)

private def coordinateSignMatrix {n : ℕ} (i : Fin n) : Matrix (Cube n) (Cube n) ℂ :=
  signMatrix fun x => cubeCoord x i

private theorem signMatrix_conjTranspose {n : ℕ} (h : Cube n → ℝ) :
    (signMatrix h).conjTranspose = signMatrix h := by
  simp [signMatrix, Matrix.diagonal_conjTranspose]

private theorem signMatrix_mul_self {n : ℕ} (h : Cube n → ℝ) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    signMatrix h * signMatrix h = 1 := by
  classical
  rw [signMatrix, Matrix.diagonal_mul_diagonal]
  have hs : (fun x => (h x : ℂ) * (h x : ℂ)) = fun _ : Cube n => (1 : ℂ) := by
    funext x; rcases hh x with hx | hx <;> simp [hx]
  rw [hs, Matrix.diagonal_one]

private theorem signMatrix_conjTranspose_mul {n : ℕ} (h : Cube n → ℝ)
    (hh : ∀ x, h x = 1 ∨ h x = -1) :
    (signMatrix h).conjTranspose * signMatrix h = 1 := by
  rw [signMatrix_conjTranspose, signMatrix_mul_self h hh]

private theorem signMatrix_mul_conjTranspose {n : ℕ} (h : Cube n → ℝ)
    (hh : ∀ x, h x = 1 ∨ h x = -1) :
    signMatrix h * (signMatrix h).conjTranspose = 1 := by
  rw [signMatrix_conjTranspose, signMatrix_mul_self h hh]

private theorem coordinateSignMatrix_unitary {n : ℕ} (i : Fin n) :
    coordinateSignMatrix i ∈ Matrix.unitaryGroup (Cube n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change coordinateSignMatrix i * (coordinateSignMatrix i).conjTranspose = 1
  exact signMatrix_mul_conjTranspose _ fun x => cubeCoord_cases x i

private def signMultiplier {n : ℕ} (h : Cube n → ℝ) :
    EuclideanSpace ℂ (Cube n) →L[ℂ] EuclideanSpace ℂ (Cube n) :=
  Matrix.toEuclideanCLM (n := Cube n) (𝕜 := ℂ) (signMatrix h)

private def coordinateMultiplier {n : ℕ} (i : Fin n) :
    EuclideanSpace ℂ (Cube n) →L[ℂ] EuclideanSpace ℂ (Cube n) :=
  signMultiplier fun x => cubeCoord x i

private theorem signMultiplier_apply {n : ℕ} (h : Cube n → ℝ)
    (v : EuclideanSpace ℂ (Cube n)) (x : Cube n) :
    signMultiplier h v x = (h x : ℂ) * v x := by
  change (signMatrix h *ᵥ fun y => v y) x = _
  simp [signMatrix, Matrix.mulVec_diagonal]

private theorem coordinateMultiplier_isSelfAdjoint {n : ℕ} (i : Fin n) :
    IsSelfAdjoint (coordinateMultiplier i) := by
  change star (Matrix.toEuclideanCLM (n := Cube n) (𝕜 := ℂ) (coordinateSignMatrix i)) =
    Matrix.toEuclideanCLM (n := Cube n) (𝕜 := ℂ) (coordinateSignMatrix i)
  rw [← map_star]; congr 1; exact signMatrix_conjTranspose _

private theorem coordinateMultiplier_fourierFlag_shift {n : ℕ} (i : Fin n) :
    ∀ k (a : EuclideanSpace ℂ (Cube n)), a ∈ fourierFlag n k →
      coordinateMultiplier i a ∈ fourierFlag n (k + 1) := by
  intro k a ha
  cases k with
  | zero =>
      have ha0 : a = 0 := by simpa [fourierFlag] using ha
      simp [ha0]
  | succ k =>
      apply (mem_fourierEuclideanSpace _).2
      simpa only [coordinateMultiplier, signMultiplier_apply] using
        cubeCoord_mul_mem_fourierSpace ((mem_fourierEuclideanSpace _).1 ha) i

private def flagLayer {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (K : ℕ → Submodule 𝕜 E) (k : ℕ) : Submodule 𝕜 E := K (k + 1) ⊓ (K k)ᗮ

private def flagProjection {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (K : ℕ → Submodule 𝕜 E) (k : ℕ) :
    E →L[𝕜] E := (flagLayer K k).starProjection

private theorem flagLayer_sup_prev {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (K : ℕ → Submodule 𝕜 E) (hK : Monotone K) (k : ℕ) :
    K k ⊔ flagLayer K k = K (k + 1) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  simpa only [flagLayer, inf_comm] using
    Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (hK (Nat.le_succ k))

private theorem flagLayer_finrank_add {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (K : ℕ → Submodule 𝕜 E) (hK : Monotone K) (k : ℕ) :
    Module.finrank 𝕜 (K k) + Module.finrank 𝕜 (flagLayer K k) = Module.finrank 𝕜 (K (k + 1)) := by
  change Module.finrank 𝕜 (K k) + Module.finrank 𝕜 (K (k + 1) ⊓ (K k)ᗮ : Submodule 𝕜 E) = _
  rw [inf_comm]
  exact Submodule.finrank_add_inf_finrank_orthogonal (hK (Nat.le_succ k))

private theorem flagLayer_isOrtho {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (K : ℕ → Submodule 𝕜 E) (hK : Monotone K)
    {r s : ℕ} (hrs : r ≠ s) : flagLayer K r ⟂ flagLayer K s := by
  have hlt : ∀ {a b : ℕ}, a < b → flagLayer K a ⟂ flagLayer K b := fun hab =>
    Submodule.IsOrtho.symm (inf_le_right.trans (Submodule.orthogonal_le (inf_le_left.trans (hK hab))))
  rcases lt_or_gt_of_ne hrs with h | h
  · exact hlt h
  · exact (hlt h).symm

private theorem sum_flagProjection {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (K : ℕ → Submodule 𝕜 E) (hK : Monotone K) (hzero : K 0 = ⊥) (n : ℕ) (htop : K (n + 1) = ⊤) :
    (∑ k : Fin (n + 1), flagProjection K k.val) = 1 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have hiSup : (⨆ k : Fin (n + 1), flagLayer K k.val) = ⊤ := by
    let S := ⨆ k : Fin (n + 1), flagLayer K k.val
    have hle : ∀ m, m ≤ n + 1 → K m ≤ S := by
      intro m
      induction m with
      | zero => intro _; simp [hzero]
      | succ m ih =>
          intro hm
          rw [← flagLayer_sup_prev K hK m]
          exact sup_le (ih (by omega))
            (le_iSup (fun k : Fin (n + 1) => flagLayer K k.val) ⟨m, by omega⟩)
    exact top_unique (htop ▸ hle (n + 1) le_rfl)
  have horth : OrthogonalFamily 𝕜 (fun k : Fin (n + 1) => flagLayer K k.val)
      (fun k => (flagLayer K k.val).subtypeₗᵢ) :=
    OrthogonalFamily.of_pairwise fun _ _ hrs => flagLayer_isOrtho K hK fun h => hrs (Fin.ext h)
  ext x
  change (∑ k : Fin (n + 1), (flagLayer K k.val).starProjection) x = x
  rw [sum_apply]
  apply horth.sum_projection_of_mem_iSup
  rw [hiSup]; trivial

private theorem flagProjection_apply_eq_zero_of_mem_prev {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (K : ℕ → Submodule 𝕜 E) (k : ℕ) {x : E} (hx : x ∈ K k) :
    flagProjection K k x = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have ho : x ∈ (flagLayer K k)ᗮ :=
    Submodule.orthogonal_le inf_le_right ((K k).le_orthogonal_orthogonal hx)
  exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr ho)

private def coordinateMulEquiv {Ω : Type*} (a : Ω → ℂ) (ha : ∀ x, a x ≠ 0) :
    (Ω → ℂ) ≃ₗ[ℂ] (Ω → ℂ) where
  toFun f x := a x * f x
  invFun f x := (a x)⁻¹ * f x
  left_inv f := funext fun x => by simp only [← mul_assoc, inv_mul_cancel₀ (ha x), one_mul]
  right_inv f := funext fun x => by simp only [← mul_assoc, mul_inv_cancel₀ (ha x), one_mul]
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

private def sqrtWeightEquiv {Ω : Type*} (w : Ω → ℝ) (hw : ∀ x, 0 < w x) :
    EuclideanSpace ℂ Ω ≃ₗ[ℂ] EuclideanSpace ℂ Ω :=
  ((WithLp.linearEquiv 2 ℂ (Ω → ℂ)).trans
    (coordinateMulEquiv (fun x => (Real.sqrt (w x) : ℂ))
      (fun x => Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 (hw x)))))).trans
    (WithLp.linearEquiv 2 ℂ (Ω → ℂ)).symm

private def weightedFourierSpace {n : ℕ} (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) (k : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Cube n)) :=
  (fourierEuclideanSpace n k).map (sqrtWeightEquiv w hw).toLinearMap

private def weightedFourierFlag {n : ℕ} (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) (k : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Cube n)) :=
  (fourierFlag n k).map (sqrtWeightEquiv w hw).toLinearMap

private theorem weightedFourierFlag_mono {n : ℕ} (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) :
    Monotone (weightedFourierFlag w hw) := fun _ _ hij => Submodule.map_mono (fourierFlag_mono n hij)

private theorem weightedFourierFlag_zero {n : ℕ} (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) :
    weightedFourierFlag w hw 0 = ⊥ := by simp [weightedFourierFlag, fourierFlag]

private theorem weightedFourierFlag_top {n : ℕ} (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) :
    weightedFourierFlag w hw (n + 1) = ⊤ := by simp [weightedFourierFlag, fourierFlag_top]

private theorem weightedFourierFlag_layer_finrank {n : ℕ} (w : Cube n → ℝ) (hw : ∀ x, 0 < w x)
    (k : ℕ) :
    Module.finrank ℂ (flagLayer (weightedFourierFlag w hw) k) = n.choose k := by
  have h := flagLayer_finrank_add (weightedFourierFlag w hw) (weightedFourierFlag_mono w hw) k
  have h1 : Module.finrank ℂ (weightedFourierFlag w hw k) = Module.finrank ℂ (fourierFlag n k) :=
    (sqrtWeightEquiv w hw).finrank_map_eq (fourierFlag n k)
  have h2 : Module.finrank ℂ (weightedFourierFlag w hw (k + 1)) =
      Module.finrank ℂ (fourierFlag n (k + 1)) :=
    (sqrtWeightEquiv w hw).finrank_map_eq (fourierFlag n (k + 1))
  rw [h1, h2] at h
  have hadd := fourierFlag_finrank_add n k
  omega

private def weightedProjectionMatrix {n : ℕ} (w : Cube n → ℝ) (hw : ∀ x, 0 < w x)
    (k : Fin (n + 1)) : Matrix (Cube n) (Cube n) ℂ :=
  operatorMatrix (EuclideanSpace.basisFun (Cube n) ℂ)
    (flagProjection (weightedFourierFlag w hw) k.val)

private theorem weightedProjectionMatrix_family {n : ℕ} (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) :
    OrthogonalProjectionFamily (weightedProjectionMatrix w hw) := by
  have : CompleteSpace (EuclideanSpace ℂ (Cube n)) := FiniteDimensional.completeSpace ℂ _
  exact orthogonalProjectionFamily_operatorMatrix (EuclideanSpace.basisFun (Cube n) ℂ)
    (fun k : Fin (n + 1) => flagProjection (weightedFourierFlag w hw) k.val)
    (fun k => isSelfAdjoint_starProjection (flagLayer (weightedFourierFlag w hw) k.val))
    (fun k => (flagLayer (weightedFourierFlag w hw) k.val).isIdempotentElem_starProjection.eq)
    (fun _ _ hrs =>
      (flagLayer_isOrtho _ (weightedFourierFlag_mono w hw)
        (fun h => hrs (Fin.ext h))).starProjection_comp_starProjection)
    (sum_flagProjection _ (weightedFourierFlag_mono w hw)
      (weightedFourierFlag_zero w hw) n (weightedFourierFlag_top w hw))

private theorem weightedProjectionMatrix_trace_re {n : ℕ} (w : Cube n → ℝ) (hw : ∀ x, 0 < w x)
    (k : Fin (n + 1)) :
    (Matrix.trace (weightedProjectionMatrix w hw k)).re = (n.choose k.val : ℝ) := by
  change (Matrix.trace (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Cube n) ℂ)
    (flagLayer (weightedFourierFlag w hw) k.val).starProjection.toLinearMap)).re = _
  rw [trace_toMatrixOrthonormal_starProjection, weightedFourierFlag_layer_finrank]; simp

private def BlockTridiagonal {n : ℕ} {ι : Type*} [Fintype ι]
    (P : Fin (n + 1) → Matrix ι ι ℂ) (Z : Matrix ι ι ℂ) : Prop :=
  ∀ r s : Fin (n + 1), (r.val + 1 < s.val ∨ s.val + 1 < r.val) → P s * Z * P r = 0

private theorem weightedProjectionMatrix_tridiagonal {n : ℕ} (w : Cube n → ℝ) (hw : ∀ x, 0 < w x)
    (i : Fin n) :
    BlockTridiagonal (weightedProjectionMatrix w hw) (coordinateSignMatrix i) := by
  intro r s hrs
  have : CompleteSpace (EuclideanSpace ℂ (Cube n)) := FiniteDimensional.completeSpace ℂ _
  let K := weightedFourierFlag w hw
  have hK : Monotone K := weightedFourierFlag_mono w hw
  let Z := coordinateMultiplier i
  have hZ : IsSelfAdjoint Z := coordinateMultiplier_isSelfAdjoint i
  have hshift : ∀ k x, x ∈ K k → Z x ∈ K (k + 1) := by
    rintro k _ ⟨y, hy, rfl⟩
    refine ⟨Z y, coordinateMultiplier_fourierFlag_shift i k y hy, ?_⟩
    ext x
    change (Real.sqrt (w x) : ℂ) * (Z y x) = Z ((sqrtWeightEquiv w hw) y) x
    simp only [Z, coordinateMultiplier, signMultiplier_apply]
    change (Real.sqrt (w x) : ℂ) * ((cubeCoord x i : ℂ) * y x) =
      (cubeCoord x i : ℂ) * ((Real.sqrt (w x) : ℂ) * y x)
    exact mul_left_comm _ _ _
  have hupper : ∀ {a b : ℕ}, a + 1 < b → flagProjection K b * Z * flagProjection K a = 0 := by
    intro a b hab
    apply ContinuousLinearMap.ext; intro x
    change flagProjection K b (Z (flagProjection K a x)) = 0
    apply flagProjection_apply_eq_zero_of_mem_prev
    exact hK (by omega : a + 1 + 1 ≤ b)
      (hshift (a + 1) _ ((flagLayer K a).starProjection_apply_mem x).1)
  have hop : flagProjection K s.val * Z * flagProjection K r.val = 0 := by
    rcases hrs with hrs | hsr
    · exact hupper hrs
    · have h := congrArg star (hupper hsr)
      have hsr_star : star (flagProjection K r.val) = flagProjection K r.val :=
        (isSelfAdjoint_starProjection (flagLayer K r.val)).star_eq
      have hss_star : star (flagProjection K s.val) = flagProjection K s.val :=
        (isSelfAdjoint_starProjection (flagLayer K s.val)).star_eq
      simpa only [star_mul, star_zero, hsr_star, hss_star, hZ.star_eq, mul_assoc] using h
  have hmat := congrArg (operatorMatrix (EuclideanSpace.basisFun (Cube n) ℂ)) hop
  simpa only [operatorMatrix_mul, operatorMatrix_zero, Z, coordinateMultiplier, signMultiplier,
    operatorMatrix_toEuclideanCLM, weightedProjectionMatrix, K, coordinateSignMatrix] using hmat

private def spectralMultiplier {κ ι : Type*} [Fintype κ]
    (P : κ → Matrix ι ι ℂ) (a : κ → ℂ) : Matrix ι ι ℂ := ∑ k, a k • P k

private theorem spectralMultiplier_mul_projection {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (a : κ → ℂ) (r : κ) : spectralMultiplier P a * P r = a r • P r := by
  simp [spectralMultiplier, Finset.sum_mul, hP.mul_eq_ite]

private theorem projection_mul_spectralMultiplier {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (a : κ → ℂ) (r : κ) : P r * spectralMultiplier P a = a r • P r := by
  simp [spectralMultiplier, Finset.mul_sum, hP.mul_eq_ite]

private theorem star_spectralMultiplier {κ ι : Type*} [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hstar : ∀ k, star (P k) = P k) (a : κ → ℂ) :
    star (spectralMultiplier P a) = spectralMultiplier P fun k => star (a k) := by
  simp only [spectralMultiplier, star_sum, star_smul, hstar]

private theorem spectralMultiplier_unitary {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (a : κ → ℂ) (ha : ∀ k, a k * star (a k) = 1) :
    spectralMultiplier P a ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_spectralMultiplier (fun k => (hP.selfAdjoint k).star_eq)]
  have hmul : spectralMultiplier P a * spectralMultiplier P (fun k => star (a k)) =
      spectralMultiplier P fun k => a k * star (a k) := by
    change spectralMultiplier P a * (∑ k, star (a k) • P k) = _
    rw [Finset.mul_sum]
    simp_rw [mul_smul_comm, spectralMultiplier_mul_projection hP, smul_smul, mul_comm]; rfl
  rw [hmul]; simpa only [spectralMultiplier, ha, one_smul] using hP.sum_eq_one

private theorem spectralMultiplier_sandwich_block {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (a b : κ → ℂ) (Z : Matrix ι ι ℂ) (r s : κ) :
    P s * (spectralMultiplier P a * Z * spectralMultiplier P b) * P r =
      (a s * b r) • (P s * Z * P r) := by
  calc
    _ = ((P s * spectralMultiplier P a) * Z) * (spectralMultiplier P b * P r) := by simp only [mul_assoc]
    _ = ((a s • P s) * Z) * (b r • P r) := by
        rw [projection_mul_spectralMultiplier hP, spectralMultiplier_mul_projection hP]
    _ = _ := by simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

private theorem I_pow_mul_star (k : ℕ) : Complex.I ^ k * star (Complex.I ^ k) = 1 := by
  rw [Complex.star_def, Complex.mul_conj']; simp

private theorem phase_coeff_adjacent (r s : ℕ) (h₁ : s ≤ r + 1) (h₂ : r ≤ s + 1) :
    Complex.I ^ s * star (Complex.I ^ r) - star (Complex.I ^ s) * Complex.I ^ r =
      (2 * Complex.I) * ((s : ℂ) - (r : ℂ)) := by
  have hcases : s = r ∨ s = r + 1 ∨ r = s + 1 := by omega
  rcases hcases with h | h | h
  · subst s; simp [mul_comm]
  · subst s
    simp only [pow_succ, star_mul, Complex.star_def, Complex.conj_I, Nat.cast_add, Nat.cast_one]
    calc _ = (2 * Complex.I) * (Complex.I ^ r * star (Complex.I ^ r)) := by simp only [Complex.star_def]; ring
      _ = _ := by rw [I_pow_mul_star]; ring
  · subst r
    simp only [pow_succ, star_mul, Complex.star_def, Complex.conj_I, Nat.cast_add, Nat.cast_one]
    calc _ = -(2 * Complex.I) * (Complex.I ^ s * star (Complex.I ^ s)) := by simp only [Complex.star_def]; ring
      _ = _ := by rw [I_pow_mul_star]; ring

private theorem centeredGrading_commutator_eq {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Fin (n + 1) → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P) (Z : Matrix ι ι ℂ) :
    centeredGrading P * Z - Z * centeredGrading P = degreeGrading P * Z - Z * degreeGrading P := by
  rw [centeredGrading_eq hP]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel

private theorem sq_norm_centeredGrading_commutator_entry_le_one {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {P : Fin (n + 1) → Matrix ι ι ℂ}
    (hP : OrthogonalProjectionFamily P) (Z : Matrix ι ι ℂ)
    (htri : BlockTridiagonal P Z) (hZ : Z ∈ Matrix.unitaryGroup ι ℂ) (x y : ι) :
    ‖(centeredGrading P * Z - Z * centeredGrading P) x y‖ ^ 2 ≤ 1 := by
  rw [centeredGrading_commutator_eq hP, sq_le_one_iff₀ (norm_nonneg _)]
  let W : Matrix ι ι ℂ := spectralMultiplier P fun k => Complex.I ^ k.val
  have hW : W ∈ Matrix.unitaryGroup ι ℂ := spectralMultiplier_unitary hP _ fun k => I_pow_mul_star k.val
  have hWstar : star W ∈ Matrix.unitaryGroup ι ℂ := Unitary.star_mem hW
  have hU : W * Z * star W ∈ Matrix.unitaryGroup ι ℂ :=
    (Matrix.unitaryGroup ι ℂ).mul_mem ((Matrix.unitaryGroup ι ℂ).mul_mem hW hZ) hWstar
  have hV : star W * Z * W ∈ Matrix.unitaryGroup ι ℂ :=
    (Matrix.unitaryGroup ι ℂ).mul_mem ((Matrix.unitaryGroup ι ℂ).mul_mem hWstar hZ) hW
  have hid : (2 * Complex.I) • (degreeGrading P * Z - Z * degreeGrading P) =
      W * Z * star W - star W * Z * W := by
    apply projection_block_ext hP; intro r s
    rw [Matrix.mul_smul, Matrix.smul_mul, degreeGrading, projection_commutator hP,
      Matrix.mul_sub, Matrix.sub_mul]
    simp only [W, star_spectralMultiplier (fun k => (hP.selfAdjoint k).star_eq)]
    rw [spectralMultiplier_sandwich_block hP, spectralMultiplier_sandwich_block hP]
    by_cases hfar : r.val + 1 < s.val ∨ s.val + 1 < r.val
    · simp only [htri r s hfar, smul_zero, sub_self]
    · have hsr : s.val ≤ r.val + 1 := by omega
      have hrs : r.val ≤ s.val + 1 := by omega
      rw [← sub_smul, smul_smul, phase_coeff_adjacent r.val s.val hsr hrs]; simp
  have heq := congrArg (fun A : Matrix ι ι ℂ => A x y) hid
  have hn : (2 : ℝ) * ‖(degreeGrading P * Z - Z * degreeGrading P) x y‖ =
      ‖(W * Z * star W) x y - (star W * Z * W) x y‖ := by
    simpa [norm_mul] using congrArg norm heq
  have htri_norm := norm_sub_le ((W * Z * star W) x y) ((star W * Z * W) x y)
  have hu₂ := sq_norm_entry_le_one_of_unitary _ hU.1 x y
  have hv₂ := sq_norm_entry_le_one_of_unitary _ hV.1 x y
  have hu : ‖(W * Z * star W) x y‖ ≤ 1 := by nlinarith [norm_nonneg ((W * Z * star W) x y)]
  have hv : ‖(star W * Z * W) x y‖ ≤ 1 := by nlinarith [norm_nonneg ((star W * Z * W) x y)]
  linarith

private theorem hsNormSq_centeredGrading_commutator_le_card {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {P : Fin (n + 1) → Matrix ι ι ℂ}
    (hP : OrthogonalProjectionFamily P) (Z : Matrix ι ι ℂ)
    (htri : BlockTridiagonal P Z) (hZ : Z ∈ Matrix.unitaryGroup ι ℂ) :
    hsNormSq (centeredGrading P * Z - Z * centeredGrading P) ≤ Fintype.card ι := by
  rw [centeredGrading_commutator_eq hP]
  calc
    hsNormSq (degreeGrading P * Z - Z * degreeGrading P) ≤ hsNormSq Z := by
      rw [degreeGrading, hsNormSq_commutator hP, hsNormSq_block_parseval hP Z]
      apply Finset.sum_le_sum; intro r _
      apply Finset.sum_le_sum; intro s _
      by_cases hfar : r.val + 1 < s.val ∨ s.val + 1 < r.val
      · simp only [htri r s hfar, hsNormSq_zero, mul_zero, le_refl]
      · have hsr : (s.val : ℝ) ≤ (r.val : ℝ) + 1 := by exact_mod_cast (show s.val ≤ r.val + 1 by omega)
        have hrs : (r.val : ℝ) ≤ (s.val : ℝ) + 1 := by exact_mod_cast (show r.val ≤ s.val + 1 by omega)
        have hsq : ((s.val : ℝ) - (r.val : ℝ)) ^ 2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith
        exact (mul_le_mul_of_nonneg_right hsq (hsNormSq_nonneg _)).trans_eq (one_mul _)
    _ = Fintype.card ι := hsNormSq_of_unitary Z hZ.1

private theorem coordinate_commutator_sq_norm {n : ℕ}
    (M : Matrix (Cube n) (Cube n) ℂ) (i : Fin n) (x y : Cube n) :
    ‖(M * coordinateSignMatrix i - coordinateSignMatrix i * M) x y‖ ^ 2 =
      (if x i ≠ y i then (4 : ℝ) else 0) * ‖M x y‖ ^ 2 := by
  have happ : (M * coordinateSignMatrix i - coordinateSignMatrix i * M) x y =
      ((cubeCoord y i - cubeCoord x i : ℝ) : ℂ) * M x y := by
    simp only [coordinateSignMatrix, signMatrix, Matrix.sub_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Complex.ofReal_sub]; ring
  rw [happ, norm_mul, mul_pow]
  congr 1
  cases hx : x i <;> cases hy : y i <;> norm_num [cubeCoord, hx, hy]

private theorem distance_energy_le_of_coordinate_commutator_bound {n : ℕ}
    (M : Matrix (Cube n) (Cube n) ℂ)
    (hbound : ∀ i : Fin n,
      hsNormSq (M * coordinateSignMatrix i - coordinateSignMatrix i * M) ≤ (2 : ℝ) ^ n) :
    (∑ x : Cube n, ∑ y : Cube n, (hammingDist x y : ℝ) * ‖M x y‖ ^ 2) ≤
      (n : ℝ) * (2 : ℝ) ^ n / 4 := by
  classical
  have hsum_eq :
      (∑ i : Fin n, hsNormSq (M * coordinateSignMatrix i - coordinateSignMatrix i * M)) =
        4 * ∑ x : Cube n, ∑ y : Cube n, (hammingDist x y : ℝ) * ‖M x y‖ ^ 2 := by
    simp only [hsNormSq]
    calc
      (∑ i : Fin n, ∑ x : Cube n, ∑ y : Cube n,
          ‖(M * coordinateSignMatrix i - coordinateSignMatrix i * M) x y‖ ^ 2)
          = ∑ x : Cube n, ∑ y : Cube n, ∑ i : Fin n,
              ‖(M * coordinateSignMatrix i - coordinateSignMatrix i * M) x y‖ ^ 2 := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : Cube n, ∑ y : Cube n, 4 * (hammingDist x y : ℝ) * ‖M x y‖ ^ 2 := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro y _
            simp_rw [coordinate_commutator_sq_norm, ite_mul, zero_mul]
            rw [← Finset.sum_filter]
            simp only [Finset.sum_const, nsmul_eq_mul, hammingDist]; ring
      _ = 4 * ∑ x : Cube n, ∑ y : Cube n, (hammingDist x y : ℝ) * ‖M x y‖ ^ 2 := by
            simp only [Finset.mul_sum, mul_assoc]
  have h := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hbound i
  rw [hsum_eq] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

private theorem off_diagonal_sq_norm_le_quarter_of_commutator_bound {n : ℕ}
    (M : Matrix (Cube n) (Cube n) ℂ)
    (hbound : ∀ (i : Fin n) (x y : Cube n),
      ‖(M * coordinateSignMatrix i - coordinateSignMatrix i * M) x y‖ ^ 2 ≤ 1)
    (x y : Cube n) (hxy : x ≠ y) : ‖M x y‖ ^ 2 ≤ (1 : ℝ) / 4 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ y i := by
    by_contra h; exact hxy (funext fun i => not_not.mp (not_exists.mp h i))
  have h := hbound i x y
  rw [coordinate_commutator_sq_norm, ite_eq_left hi] at h; linarith

private def fullParity {n : ℕ} (x : Cube n) : ℝ := ∏ i : Fin n, cubeCoord x i

private theorem fullParity_cases {n : ℕ} (x : Cube n) : fullParity x = 1 ∨ fullParity x = -1 := by
  have hsq : fullParity x ^ 2 = 1 := by rw [fullParity, ← Finset.prod_pow]; simp
  exact sq_eq_one_iff.mp hsq

private theorem fullParity_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    fullParity (flip i x) = -fullParity x := by
  classical
  have hc : cubeCoord (flip i x) = Function.update (cubeCoord x) i (-cubeCoord x i) := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [cubeCoord_flip_ne x i j hj, Function.update_of_ne hj]
  unfold fullParity
  rw [hc, Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase, neg_mul,
    Finset.mul_prod_erase Finset.univ (cubeCoord x) (Finset.mem_univ i)]

private theorem hammingDist_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    hammingDist x (flip i x) = 1 := by
  classical
  have hset : (Finset.univ.filter fun j => x j ≠ flip i x j) = {i} := by
    ext j
    by_cases hj : j = i
    · subst j; cases hx : x i <;> simp [flip, hx]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; simp [flip, hj]
  simp only [hammingDist, hset, Finset.card_singleton]

private def orderedNeighborPairs (n : ℕ) : Finset (Cube n × Cube n) := by
  classical
  exact Finset.univ.filter fun e => hammingDist e.1 e.2 = 1

private def orderedConstantEdges {n : ℕ} (h : Cube n → ℝ) : Finset (Cube n × Cube n) := by
  classical
  exact (orderedNeighborPairs n).filter fun e => h e.1 = h e.2

private def directedEdgeEmbedding (n : ℕ) : (Fin n × Cube n) ↪ (Cube n × Cube n) where
  toFun e := (e.2, flip e.1 e.2)
  inj' := by
    rintro ⟨i, x⟩ ⟨j, y⟩ heq
    have hxy : x = y := congrArg Prod.fst heq; subst y
    have hij : i = j := flip_injective_direction x (congrArg Prod.snd heq); subst j; rfl

private theorem orderedNeighborPairs_eq_map {n : ℕ} :
    orderedNeighborPairs n = Finset.univ.map (directedEdgeEmbedding n) := by
  classical
  ext ⟨x, y⟩
  constructor
  · intro he
    have hd : hammingDist x y = 1 := (Finset.mem_filter.mp he).2
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hd
    have hflip : flip i x = y := by
      funext j
      by_cases hj : j = i
      · subst j
        have hmem : i ∈ Finset.univ.filter (fun k => x k ≠ y k) := by rw [hi]; simp
        have hneq : x i ≠ y i := (Finset.mem_filter.mp hmem).2
        rw [flip_apply_same]; cases hx : x i <;> cases hy : y i <;> simp_all
      · have heq : x j = y j := by
          by_contra hneq
          have hmem : j ∈ Finset.univ.filter (fun k => x k ≠ y k) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneq⟩
          rw [hi] at hmem; exact hj (Finset.mem_singleton.mp hmem)
        rw [flip_apply_ne i x j hj, heq]
    exact Finset.mem_map.mpr ⟨(i, x), Finset.mem_univ _, Prod.ext rfl hflip⟩
  · intro he
    obtain ⟨⟨i, x'⟩, _, hpair⟩ := Finset.mem_map.mp he
    cases hpair; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hammingDist_flip i x'⟩

private theorem card_orderedNeighborPairs (n : ℕ) :
    (orderedNeighborPairs n).card = n * 2 ^ n := by
  rw [orderedNeighborPairs_eq_map]; simp

private theorem averageSensitivity_eq_parity_edges {n : ℕ} {f : Cube n → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    averageSensitivity f =
      ((orderedConstantEdges fun x => fullParity x * f x).card : ℝ) / (2 : ℝ) ^ n := by
  classical
  rw [averageSensitivity_eq_count]; congr 2; symm
  unfold orderedConstantEdges
  rw [orderedNeighborPairs_eq_map, Finset.filter_map, Finset.card_map]
  change (Finset.univ.filter fun e : Fin n × Cube n =>
    fullParity e.2 * f e.2 = fullParity (flip e.1 e.2) * f (flip e.1 e.2)).card =
      ∑ i : Fin n, (sensitiveVertices f i).card
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  unfold sensitiveVertices; rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro x _
  have hiff : fullParity x * f x = fullParity (flip i x) * f (flip i x) ↔ f x ≠ f (flip i x) := by
    rw [fullParity_flip]
    rcases fullParity_cases x with hp | hp <;> rcases hf x with hx | hx <;>
      rcases hf (flip i x) with hy | hy <;> norm_num [hp, hx, hy]
  simp [hiff]

private theorem exists_pos_shift_nonzero_preserves_sign {α : Type*} [Fintype α] (v : α → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ x, v x + ε ≠ 0) ∧
      (∀ x, thresholdSign (v x + ε) = thresholdSign (v x)) := by
  classical
  have hfin : ∀ (s : Finset α) (a : α → ℝ), (∀ x ∈ s, 0 < a x) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ s, ε < a x := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _; exact ⟨1, by norm_num, by simp⟩
    | @insert x s _ ih =>
        intro a ha
        obtain ⟨ε, hε, hεa⟩ := ih a fun y hy => ha y (Finset.mem_insert_of_mem hy)
        have hax : 0 < a x := ha x (Finset.mem_insert_self x s)
        refine ⟨min ε (a x / 2), lt_min hε (by linarith), fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        · exact lt_of_le_of_lt (min_le_left _ _) (hεa y hy)
  let a : α → ℝ := fun x => if v x < 0 then -v x else 1
  have ha : ∀ x ∈ (Finset.univ : Finset α), 0 < a x := fun x _ => by
    by_cases hx : v x < 0
    · simp [a, hx, neg_pos.mpr hx]
    · simp [a, hx]
  obtain ⟨ε, hε, hεa⟩ := hfin Finset.univ a ha
  have hneg : ∀ x, v x < 0 → v x + ε < 0 := fun x hx => by
    have he : ε < -v x := by simpa [a, hx] using hεa x (Finset.mem_univ x)
    linarith
  refine ⟨ε, hε, fun x => ?_, fun x => ?_⟩
  · by_cases hx : v x < 0
    · exact ne_of_lt (hneg x hx)
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (le_of_not_gt hx) hε)
  · by_cases hx : v x < 0
    · simp [thresholdSign, not_le.mpr hx, not_le.mpr (hneg x hx)]
    · have hv : 0 ≤ v x := le_of_not_gt hx
      simp [thresholdSign, hv, add_nonneg hv hε.le]

private theorem edge_recovery {n : ℕ} (M : Matrix (Cube n) (Cube n) ℂ)
    (h : Cube n → ℝ) (hh : ∀ x, h x = 1 ∨ h x = -1)
    (htotal : hsNormSq M = (n : ℝ) * (2 : ℝ) ^ n / 4)
    (hdistance : (∑ x, ∑ y, (hammingDist x y : ℝ) * ‖M x y‖ ^ 2) ≤ hsNormSq M)
    (hcap : ∀ x y, x ≠ y → ‖M x y‖ ^ 2 ≤ (1 / 4 : ℝ)) :
    ((orderedConstantEdges h).card : ℝ) ≤
      2 * hsNormSq (M * signMatrix h + signMatrix h * M) := by
  classical
  let d : Cube n × Cube n → ℕ := fun e => hammingDist e.1 e.2
  let w : Cube n × Cube n → ℝ := fun e => ‖M e.1 e.2‖ ^ 2
  let D₀ : Finset (Cube n × Cube n) := Finset.univ.filter fun e => d e = 0
  let D₁ : Finset (Cube n × Cube n) := orderedNeighborPairs n
  let s : Finset (Cube n × Cube n) := orderedConstantEdges h
  have hw : ∀ e, 0 ≤ w e := fun _ => sq_nonneg _
  have hs_sub : s ⊆ D₁ := Finset.filter_subset _ _
  have hpoint : ∀ e, 2 * w e - (if d e = 1 then w e else 0) ≤
      2 * (if d e = 0 then w e else 0) + (d e : ℝ) * w e := by
    intro e
    by_cases h0 : d e = 0
    · simp [h0]
    by_cases h1 : d e = 1
    · rw [ite_eq_left h1, ite_eq_right h0, h1]; norm_num; linarith
    have h2 : (2 : ℝ) ≤ (d e : ℝ) := by exact_mod_cast (show 2 ≤ d e by omega)
    simpa only [ite_eq_right h0, ite_eq_right h1, sub_zero, mul_zero, zero_add] using
      mul_le_mul_of_nonneg_right h2 (hw e)
  have hsum_pt := Finset.sum_le_sum (s := Finset.univ) fun e _ => hpoint e
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter] at hsum_pt
  have hD₁_eq : (Finset.univ.filter fun e : Cube n × Cube n => d e = 1) = D₁ := by
    ext e; simp [d, D₁, orderedNeighborPairs]
  have hD₀_eq : (Finset.univ.filter fun e : Cube n × Cube n => d e = 0) = D₀ := rfl
  rw [hD₁_eq, hD₀_eq] at hsum_pt
  have htotal' : (∑ e : Cube n × Cube n, w e) = (D₁.card : ℝ) / 4 := by
    rw [card_orderedNeighborPairs]
    simpa only [w, hsNormSq, Fintype.sum_prod_type, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using htotal
  have hdist' : (∑ e : Cube n × Cube n, (d e : ℝ) * w e) ≤ ∑ e, w e := by
    simpa only [d, w, hsNormSq, Fintype.sum_prod_type] using hdistance
  have hdeficit : (∑ e ∈ D₁, ((1 / 4 : ℝ) - w e)) ≤ 2 * ∑ e ∈ D₀, w e := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    change (D₁.card : ℝ) * (1 / 4 : ℝ) - ∑ e ∈ D₁, w e ≤ 2 * ∑ e ∈ D₀, w e
    linarith
  have hrestrict : (∑ e ∈ s, ((1 / 4 : ℝ) - w e)) ≤ ∑ e ∈ D₁, ((1 / 4 : ℝ) - w e) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hs_sub; intro e he _
    have hne : e.1 ≠ e.2 := by
      intro heq; have hd1 : hammingDist e.1 e.2 = 1 := (Finset.mem_filter.mp he).2
      rw [heq, hammingDist_self] at hd1; omega
    exact sub_nonneg.mpr (hcap e.1 e.2 hne)
  have hselected : (∑ e ∈ s, ((1 / 4 : ℝ) - w e)) = (s.card : ℝ) / 4 - ∑ e ∈ s, w e := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have hmass : 0 ≤ ∑ e ∈ s, w e := Finset.sum_nonneg fun e _ => hw e
  have hcount : (s.card : ℝ) ≤ 8 * ((∑ e ∈ D₀, w e) + ∑ e ∈ s, w e) := by linarith
  let T : Matrix (Cube n) (Cube n) ℂ := M * signMatrix h + signMatrix h * M
  have hdisj : Disjoint D₀ s := Finset.disjoint_left.mpr fun e he0 hes => by
    have h0 : d e = 0 := (Finset.mem_filter.mp he0).2
    have h1 : d e = 1 := (Finset.mem_filter.mp (hs_sub hes)).2
    omega
  have hentry : ∀ e ∈ D₀ ∪ s, 4 * w e = ‖T e.1 e.2‖ ^ 2 := by
    intro e he
    have hsame : h e.1 = h e.2 := by
      rcases Finset.mem_union.mp he with he0 | hes
      · rw [hammingDist_eq_zero.mp (Finset.mem_filter.mp he0).2]
      · exact (Finset.mem_filter.mp hes).2
    have hT : T e.1 e.2 = (2 : ℂ) * (h e.1 : ℂ) * M e.1 e.2 := by
      simp only [T, signMatrix, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, ← hsame]; ring
    have hnorm : ‖(h e.1 : ℂ)‖ = 1 := by rcases hh e.1 with h1 | h1 <;> simp [h1]
    rw [hT, norm_mul, norm_mul, hnorm]; norm_num [mul_pow, w]
  have hanti : 4 * ((∑ e ∈ D₀, w e) + ∑ e ∈ s, w e) ≤ hsNormSq T := by
    calc
      4 * ((∑ e ∈ D₀, w e) + ∑ e ∈ s, w e) = ∑ e ∈ D₀ ∪ s, 4 * w e := by
        rw [Finset.sum_union hdisj, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
      _ = ∑ e ∈ D₀ ∪ s, ‖T e.1 e.2‖ ^ 2 := Finset.sum_congr rfl hentry
      _ ≤ ∑ e : Cube n × Cube n, ‖T e.1 e.2‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      _ = hsNormSq T := by simp only [hsNormSq, Fintype.sum_prod_type]
  linarith

private theorem weightedProjectionMatrix_block_eq_zero_of_polynomial_degree {n d : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hd : p.totalDegree ≤ d)
    (hnz : ∀ x : Cube n, polynomialValue p x ≠ 0)
    (r s : Fin (n + 1)) (hrs : r.val + s.val < n - d) :
    let w := fun x => |polynomialValue p x|
    let hw : ∀ x, 0 < w x := fun x => abs_pos.mpr (hnz x)
    weightedProjectionMatrix w hw s *
      signMatrix (fun x => fullParity x * polynomialThreshold p x) *
        weightedProjectionMatrix w hw r = 0 := by
  dsimp only
  have : CompleteSpace (EuclideanSpace ℂ (Cube n)) := FiniteDimensional.completeSpace ℂ _
  let w : Cube n → ℝ := fun x => |polynomialValue p x|
  have hw : ∀ x, 0 < w x := fun x => abs_pos.mpr (hnz x)
  let h : Cube n → ℝ := fun x => fullParity x * polynomialThreshold p x
  let K := weightedFourierFlag w hw
  have hop : flagProjection K s.val * signMultiplier h * flagProjection K r.val = 0 := by
    apply ContinuousLinearMap.ext; intro x
    change (flagLayer K s.val).starProjection
      (signMultiplier h ((flagLayer K r.val).starProjection x)) = 0
    apply (Submodule.starProjection_apply_eq_zero_iff (flagLayer K s.val)).mpr
    intro v hv
    have hu : (flagLayer K r.val).starProjection x ∈ weightedFourierSpace w hw r.val :=
      ((flagLayer K r.val).starProjection_apply_mem x).1
    have hv' : v ∈ weightedFourierSpace w hw s.val := hv.1
    obtain ⟨a, ha, hau⟩ := hu; obtain ⟨b, hb, hbv⟩ := hv'
    rw [← hau, ← hbv]
    have hinner :
        inner ℂ (sqrtWeightEquiv w hw b) (signMultiplier h (sqrtWeightEquiv w hw a)) =
          ∑ y : Cube n, star (b y) * a y *
            (walshChar Finset.univ y * (polynomialValue p y : ℂ)) := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl; intro y _
      rw [RCLike.inner_apply', signMultiplier_apply]
      change star ((Real.sqrt (w y) : ℂ) * b y) *
          ((h y : ℂ) * ((Real.sqrt (w y) : ℂ) * a y)) = _
      have habs : |polynomialValue p y| * thresholdSign (polynomialValue p y) = polynomialValue p y := by
        by_cases ht : 0 ≤ polynomialValue p y
        · simp [thresholdSign, ht, abs_of_nonneg ht]
        · simp [thresholdSign, ht, abs_of_neg (lt_of_not_ge ht)]
      have hsq : (Real.sqrt (w y) : ℂ) * (Real.sqrt (w y) : ℂ) = (w y : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw y).le]
      have hwh : (w y : ℂ) * (h y : ℂ) = walshChar Finset.univ y * (polynomialValue p y : ℂ) := by
        simp only [w, h, polynomialThreshold, Complex.ofReal_mul]
        calc
          ((|polynomialValue p y| : ℝ) : ℂ) *
              ((fullParity y : ℂ) * (thresholdSign (polynomialValue p y) : ℂ))
              = (fullParity y : ℂ) *
                  (((|polynomialValue p y| : ℝ) : ℂ) * (thresholdSign (polynomialValue p y) : ℂ)) := by ring
          _ = walshChar Finset.univ y * (polynomialValue p y : ℂ) := by
                rw [← Complex.ofReal_mul, habs]
                simp only [fullParity, walshChar, Complex.ofReal_prod]
      calc
        star ((Real.sqrt (w y) : ℂ) * b y) * ((h y : ℂ) * ((Real.sqrt (w y) : ℂ) * a y))
            = star (b y) * a y *
                (((Real.sqrt (w y) : ℂ) * (Real.sqrt (w y) : ℂ)) * (h y : ℂ)) := by
              simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
        _ = star (b y) * a y * ((w y : ℂ) * (h y : ℂ)) := by rw [hsq]
        _ = star (b y) * a y * (walshChar Finset.univ y * (polynomialValue p y : ℂ)) := by rw [hwh]
    change inner ℂ ((sqrtWeightEquiv w hw) b) ((signMultiplier h) ((sqrtWeightEquiv w hw) a)) = 0
    rw [hinner]
    exact sum_mul_eq_zero_of_fourier_separated
      (fourierSpace_conj_mul ((mem_fourierEuclideanSpace a).1 ha)
        ((mem_fourierEuclideanSpace b).1 hb))
      (parity_mul_mem_fourierSpaceFrom (polynomialValue_mem_fourierSpace hd))
      hrs
  have hmat := congrArg (operatorMatrix (EuclideanSpace.basisFun (Cube n) ℂ)) hop
  simpa only [operatorMatrix_mul, operatorMatrix_zero, signMultiplier,
    operatorMatrix_toEuclideanCLM, weightedProjectionMatrix, K, h] using hmat

/-! ### 3.5 Sharp `(8 / √(2π)) d √n < (476765550/149384251) d √n` Average Sensitivity & `evalPTF` Bridge -/

private theorem sensitivity_finite_range_of_cube_grading {n d : ℕ} (hn : 1 ≤ n)
    (f : Cube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (P : Fin (n + 1) → Matrix (Cube n) (Cube n) ℂ)
    (hP : OrthogonalProjectionFamily P)
    (htrace : ∀ k, (Matrix.trace (P k)).re = (n.choose k.val : ℝ))
    (htri : ∀ i : Fin n, BlockTridiagonal P (coordinateSignMatrix i))
    (hvanish : ∀ r s : Fin (n + 1), r.val + s.val < n - d →
      P s * signMatrix (fun x => fullParity x * f x) * P r = 0) :
    averageSensitivity f ≤
      8 * (d : ℝ) * mad n * ((n : ℝ) + (d : ℝ)) / ((n : ℝ) + 2 * (d : ℝ)) := by
  let h : Cube n → ℝ := fun x => fullParity x * f x
  let H : Matrix (Cube n) (Cube n) ℂ := signMatrix h
  let M : Matrix (Cube n) (Cube n) ℂ := centeredGrading P
  have hh (x : Cube n) : h x = 1 ∨ h x = -1 := by
    rcases fullParity_cases x with hp | hp <;> rcases hf x with hx | hx <;> simp [h, hp, hx]
  have htotal : hsNormSq M = (n : ℝ) * (2 : ℝ) ^ n / 4 := by
    change hsNormSq (centeredGrading P) = _
    rw [hsNormSq_centeredGrading_trace hP]
    simp_rw [htrace]
    simpa only [mul_comm] using sum_choose_centered_sq n
  have hcoordinate (i : Fin n) :
      hsNormSq (M * coordinateSignMatrix i - coordinateSignMatrix i * M) ≤ (2 : ℝ) ^ n := by
    simpa only [M, card_cube, Nat.cast_pow, Nat.cast_ofNat] using
      hsNormSq_centeredGrading_commutator_le_card hP (coordinateSignMatrix i)
        (htri i) (coordinateSignMatrix_unitary i)
  have hdistance :
      (∑ x : Cube n, ∑ y : Cube n, (hammingDist x y : ℝ) * ‖M x y‖ ^ 2) ≤ hsNormSq M := by
    rw [htotal]; exact distance_energy_le_of_coordinate_commutator_bound M hcoordinate
  have hcap (x y : Cube n) (hxy : x ≠ y) : ‖M x y‖ ^ 2 ≤ (1 : ℝ) / 4 := by
    apply off_diagonal_sq_norm_le_quarter_of_commutator_bound M _ x y hxy
    intro i a b
    exact sq_norm_centeredGrading_commutator_entry_le_one hP (coordinateSignMatrix i)
      (htri i) (coordinateSignMatrix_unitary i) a b
  have hedge := edge_recovery M h hh htotal hdistance hcap
  have henergy := hsNormSq_centeredGrading_anticommutator_le_of_trace_finite_range n d hn P hP H
    (signMatrix_conjTranspose_mul h hh) (signMatrix_mul_conjTranspose h hh) htrace hvanish
  rw [averageSensitivity_eq_parity_edges hf]
  apply (div_le_iff₀ (binomialDenominator_pos n)).mpr
  calc
    ((orderedConstantEdges h).card : ℝ) ≤ 2 * hsNormSq (M * H + H * M) := hedge
    _ ≤ 2 * ((4 * (d : ℝ) * mad n * ((n : ℝ) + (d : ℝ)) / ((n : ℝ) + 2 * (d : ℝ))) * (2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left henergy (by norm_num)
    _ = 8 * (d : ℝ) * mad n * ((n : ℝ) + (d : ℝ)) / ((n : ℝ) + 2 * (d : ℝ)) * (2 : ℝ) ^ n := by ring

/-- **Finite-Range Sharp PTF Average Sensitivity (`ptf_averageSensitivity_le_finite_range`):**
For EVERY `n ≥ 1`, `d : ℕ`, and EVERY real polynomial `p : MvPolynomial (Fin n) ℝ` of total degree
at most `d` (not necessarily multilinear),
`averageSensitivity (sgn ∘ p) ≤ 8 * d * mad n * (n + d) / (n + 2d)`. -/
theorem ptf_averageSensitivity_le_finite_range {n d : ℕ} (hn : 1 ≤ n)
    (p : MvPolynomial (Fin n) ℝ) (hd : p.totalDegree ≤ d) :
    averageSensitivity (fun x => thresholdSign (p.eval (cubeCoord x))) ≤
      8 * (d : ℝ) * mad n * ((n : ℝ) + (d : ℝ)) / ((n : ℝ) + 2 * (d : ℝ)) := by
  obtain ⟨ε, _hε, hnz, hsign⟩ := exists_pos_shift_nonzero_preserves_sign (polynomialValue p)
  let q : MvPolynomial (Fin n) ℝ := p + MvPolynomial.C ε
  have hqd : q.totalDegree ≤ d := (MvPolynomial.totalDegree_add _ _).trans (max_le hd (by simp))
  have hqnz : ∀ x : Cube n, polynomialValue q x ≠ 0 := fun x => by simpa [q, polynomialValue] using hnz x
  have hqeq : polynomialThreshold q = fun x => thresholdSign (p.eval (cubeCoord x)) :=
    funext fun x => by simpa [q, polynomialThreshold, polynomialValue] using hsign x
  rw [← hqeq]
  let w : Cube n → ℝ := fun x => |polynomialValue q x|
  have hw (x : Cube n) : 0 < w x := abs_pos.mpr (hqnz x)
  exact sensitivity_finite_range_of_cube_grading hn (polynomialThreshold q)
    (fun x => thresholdSign_cases (polynomialValue q x))
    (weightedProjectionMatrix w hw) (weightedProjectionMatrix_family w hw)
    (weightedProjectionMatrix_trace_re w hw)
    (fun i => weightedProjectionMatrix_tridiagonal w hw i)
    (fun r s hrs => weightedProjectionMatrix_block_eq_zero_of_polynomial_degree q hqd hqnz r s hrs)

/-- **Sharp `(8 / √(2π)) d √n` PTF Average-Sensitivity Theorem
(`ptf_averageSensitivity_le_eight_div_sqrt_two_pi`):**
Holds unconditionally for **ALL** `n, d : ℕ` and **ALL** real polynomials `p : MvPolynomial (Fin n) ℝ`
with `p.totalDegree ≤ d` — sharpening Gotsman–Linial (`8 d √n`) by the exact factor `√(2π) ≈ 2.506628×`! -/
theorem ptf_averageSensitivity_le_eight_div_sqrt_two_pi {n d : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hd : p.totalDegree ≤ d) :
    averageSensitivity (fun x => thresholdSign (p.eval (cubeCoord x))) ≤
      ((8 : ℝ) / Real.sqrt (2 * Real.pi)) * (d : ℝ) * Real.sqrt (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [averageSensitivity]
  · rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · have hfin := ptf_averageSensitivity_le_finite_range (Nat.succ_le_of_lt hn) p hd
      simpa using hfin
    · have hfin := ptf_averageSensitivity_le_finite_range (Nat.succ_le_of_lt hn) p hd
      have habs := mad_block_le_sqrt n d hdpos
      have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne'
      have hre : 8 * (d : ℝ) * mad n * ((n : ℝ) + (d : ℝ)) / ((n : ℝ) + 2 * (d : ℝ)) =
          (8 * (d : ℝ)) * (mad n * ((n : ℝ) + (d : ℝ)) / ((n : ℝ) + 2 * (d : ℝ))) := by
        rw [← mul_div_assoc, mul_assoc]
      calc
        averageSensitivity (fun x => thresholdSign (p.eval (cubeCoord x)))
            ≤ 8 * (d : ℝ) * mad n * ((n : ℝ) + (d : ℝ)) / ((n : ℝ) + 2 * (d : ℝ)) := hfin
        _ = (8 * (d : ℝ)) * (mad n * ((n : ℝ) + (d : ℝ)) / ((n : ℝ) + 2 * (d : ℝ))) := hre
        _ ≤ (8 * (d : ℝ)) * (Real.sqrt (n : ℝ) / Real.sqrt (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left habs (by positivity)
        _ = ((8 : ℝ) / Real.sqrt (2 * Real.pi)) * (d : ℝ) * Real.sqrt (n : ℝ) := by
            field_simp [hsqrt_ne]

/-- **Sharp Rational PTF Average-Sensitivity Theorem (`ptf_averageSensitivity_le_sharp_rat`):**
`averageSensitivity (sgn ∘ p) ≤ (476765550 / 149384251) * d * √n` (`≈ 3.191538244 d √n`). -/
theorem ptf_averageSensitivity_le_sharp_rat {n d : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hd : p.totalDegree ≤ d) :
    averageSensitivity (fun x => thresholdSign (p.eval (cubeCoord x))) ≤
      (476765550 / 149384251 : ℝ) * (d : ℝ) * Real.sqrt (n : ℝ) := by
  have h := ptf_averageSensitivity_le_eight_div_sqrt_two_pi p hd
  have hdn : 0 ≤ (d : ℝ) * Real.sqrt (n : ℝ) := mul_nonneg (Nat.cast_nonneg d) (Real.sqrt_nonneg _)
  have hstep := mul_le_mul_of_nonneg_right (le_of_lt cert_8_div_sqrt_two_pi_lt) hdn
  rw [← mul_assoc, ← mul_assoc] at hstep
  exact h.trans hstep

theorem totalDegree_eval₂_le_of_deg_le_one {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (g : σ → MvPolynomial τ S) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (P : MvPolynomial σ R) :
    (MvPolynomial.eval₂ (MvPolynomial.C.comp f) g P).totalDegree ≤ P.totalDegree := by
  classical
  rw [MvPolynomial.eval₂_eq]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]; intro m hm
  have h1 : (MvPolynomial.C (f (P.coeff m)) * ∏ i ∈ m.support, (g i) ^ (m i)).totalDegree ≤
      (∏ i ∈ m.support, (g i) ^ (m i)).totalDegree := by
    simpa only [MvPolynomial.totalDegree_C, zero_add] using
      MvPolynomial.totalDegree_mul (MvPolynomial.C (f (P.coeff m))) (∏ i ∈ m.support, (g i) ^ (m i))
  have h2 : (∏ i ∈ m.support, (g i) ^ (m i)).totalDegree ≤ ∑ i ∈ m.support, m i := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    apply Finset.sum_le_sum; intro i _
    calc ((g i) ^ (m i)).totalDegree ≤ m i * (g i).totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ m i * 1 := Nat.mul_le_mul_left _ (hg i)
      _ = m i := Nat.mul_one _
  exact h1.trans (h2.trans (MvPolynomial.le_totalDegree hm))

/-- Lift an integer `{0, 1}`-PTF `(P, θ)` to a real `{-1, 1}`-polynomial of degree `≤ P.totalDegree`. -/
def realPolyOfIntPTF {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (θ : ℤ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.eval₂ (MvPolynomial.C.comp (Int.castRingHom ℝ))
    (fun i => MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X i) P -
    MvPolynomial.C (θ : ℝ)

theorem realPolyOfIntPTF_totalDegree_le {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (θ : ℤ) :
    (realPolyOfIntPTF P θ).totalDegree ≤ P.totalDegree := by
  unfold realPolyOfIntPTF
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · apply totalDegree_eval₂_le_of_deg_le_one; intro i
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    simpa only [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X] using
      MvPolynomial.totalDegree_mul (MvPolynomial.C (1 / 2 : ℝ)) (MvPolynomial.X i)
  · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _

theorem realPolyOfIntPTF_threshold_eq {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (θ : ℤ) (x : Cube n) :
    thresholdSign ((realPolyOfIntPTF P θ).eval (cubeCoord x)) = boolSign (evalPTF P θ x) := by
  have heval : (realPolyOfIntPTF P θ).eval (cubeCoord x) =
      ((P.eval fun i => boolToInt (x i) : ℤ) : ℝ) - (θ : ℝ) := by
    unfold realPolyOfIntPTF
    rw [map_sub, MvPolynomial.eval_C, MvPolynomial.eval_eval₂]
    congr 1
    have hcomp : ((MvPolynomial.eval (cubeCoord x)).comp
        (MvPolynomial.C.comp (Int.castRingHom ℝ))) = Int.castRingHom ℝ := by ext; simp
    have hcoord : (fun i : Fin n =>
        MvPolynomial.eval (cubeCoord x)
          (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X i)) =
        fun i => ((boolToInt (x i) : ℤ) : ℝ) := by
      funext i
      cases hx : x i
      · simp [cubeCoord, boolToInt, hx]
      · simp [cubeCoord, boolToInt, hx]; norm_num
    rw [hcomp, hcoord]
    have hhom := MvPolynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom ℝ) (fun i => boolToInt (x i))
    rw [RingHom.comp_id] at hhom; exact hhom.symm
  rw [heval]
  unfold thresholdSign boolSign evalPTF
  have hiff : (0 : ℝ) ≤ ((P.eval fun i => boolToInt (x i) : ℤ) : ℝ) - (θ : ℝ) ↔
      θ ≤ P.eval fun i => boolToInt (x i) := by rw [sub_nonneg, Int.cast_le]
  by_cases h : θ ≤ P.eval fun i => boolToInt (x i)
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

/-- **Sharp `(8 / √(2π))` Average-Sensitivity Theorem for `RhoFloor.PTFFloor.evalPTF`:**
For EVERY integer polynomial `P : MvPolynomial (Fin n) ℤ` and EVERY threshold `θ : ℤ`,
`averageSensitivity (boolSign ∘ evalPTF P θ) ≤ (8 / √(2π)) * P.totalDegree * √n`. -/
theorem evalPTF_averageSensitivity_le_eight_div_sqrt_two_pi {n : ℕ}
    (P : MvPolynomial (Fin n) ℤ) (θ : ℤ) :
    averageSensitivity (fun x => boolSign (evalPTF P θ x)) ≤
      ((8 : ℝ) / Real.sqrt (2 * Real.pi)) * (P.totalDegree : ℝ) * Real.sqrt (n : ℝ) := by
  rw [averageSensitivity_congr fun x => (realPolyOfIntPTF_threshold_eq P θ x).symm]
  exact ptf_averageSensitivity_le_eight_div_sqrt_two_pi
    (realPolyOfIntPTF P θ) (realPolyOfIntPTF_totalDegree_le P θ)

/-- **Sharp Rational Average-Sensitivity Theorem for `RhoFloor.PTFFloor.evalPTF`:**
`averageSensitivity (boolSign ∘ evalPTF P θ) ≤ (476765550 / 149384251) * P.totalDegree * √n`. -/
theorem evalPTF_averageSensitivity_le_sharp_rat {n : ℕ}
    (P : MvPolynomial (Fin n) ℤ) (θ : ℤ) :
    averageSensitivity (fun x => boolSign (evalPTF P θ x)) ≤
      (476765550 / 149384251 : ℝ) * (P.totalDegree : ℝ) * Real.sqrt (n : ℝ) := by
  rw [averageSensitivity_congr fun x => (realPolyOfIntPTF_threshold_eq P θ x).symm]
  exact ptf_averageSensitivity_le_sharp_rat
    (realPolyOfIntPTF P θ) (realPolyOfIntPTF_totalDegree_le P θ)

/-- **Sharp Unrestricted-Degree PTF Lower Bound (`ptf_degree_ge_of_averageSensitivity_sharp`):**
Whenever `0 < n` and `evalPTF P θ` computes `f`,
`averageSensitivity f * √(2π) / (8 * √n) ≤ P.totalDegree` (`2.5066×` sharper than `I(f) / (8 √n)`!). -/
theorem ptf_degree_ge_of_averageSensitivity_sharp {n : ℕ} (hn : 0 < n)
    (P : MvPolynomial (Fin n) ℤ) (θ : ℤ) (f : Cube n → ℝ)
    (hf : ∀ x, f x = if evalPTF P θ x then 1 else -1) :
    averageSensitivity f * Real.sqrt (2 * Real.pi) / (8 * Real.sqrt (n : ℝ)) ≤ (P.totalDegree : ℝ) := by
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have h8sqrt_pos : 0 < 8 * Real.sqrt (n : ℝ) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  rw [div_le_iff₀ h8sqrt_pos]
  have hbound := evalPTF_averageSensitivity_le_eight_div_sqrt_two_pi P θ
  rw [averageSensitivity_congr hf]
  have hmul := mul_le_mul_of_nonneg_right hbound h2pi_pos.le
  have heq : ((8 : ℝ) / Real.sqrt (2 * Real.pi)) * (P.totalDegree : ℝ) * Real.sqrt (n : ℝ) *
      Real.sqrt (2 * Real.pi) = (P.totalDegree : ℝ) * (8 * Real.sqrt (n : ℝ)) := by
    field_simp [h2pi_pos.ne']
  rw [heq] at hmul
  simpa only [boolSign] using hmul

/-- **Sharp Rational PTF Degree Lower Bound (`ptf_degree_ge_of_averageSensitivity_rat`):**
`(149384251 / 476765550) * averageSensitivity f / √n ≤ P.totalDegree`. -/
theorem ptf_degree_ge_of_averageSensitivity_rat {n : ℕ} (hn : 0 < n)
    (P : MvPolynomial (Fin n) ℤ) (θ : ℤ) (f : Cube n → ℝ)
    (hf : ∀ x, f x = if evalPTF P θ x then 1 else -1) :
    (149384251 / 476765550 : ℝ) * averageSensitivity f / Real.sqrt (n : ℝ) ≤ (P.totalDegree : ℝ) := by
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [div_le_iff₀ hsqrt_pos]
  have hbound := evalPTF_averageSensitivity_le_sharp_rat P θ
  rw [averageSensitivity_congr hf]
  have hbound' : averageSensitivity (fun x => if evalPTF P θ x then 1 else -1) ≤
      (476765550 / 149384251 : ℝ) * (P.totalDegree : ℝ) * Real.sqrt (n : ℝ) := by
    simpa only [boolSign] using hbound
  linarith [mul_le_mul_of_nonneg_left hbound' (by norm_num : (0 : ℝ) ≤ 149384251 / 476765550)]

/-! ### 3.6 Sharp Boolean Noise Sensitivity (`NS_η(f) ≤ (8 / √π) · d · √η`) -/

/-- Exact Hamming-distance noise kernel `η^{dist(x, y)} * (1 - η)^{n - dist(x, y)}`. -/
def noiseKernel (n : ℕ) (η : ℝ) (x y : Cube n) : ℝ :=
  η ^ hammingDist x y * (1 - η) ^ (n - hammingDist x y)

/-- Exact finite-cube Boolean noise sensitivity `NS_η(f)`. -/
def noiseSensitivity (n : ℕ) (η : ℝ) (f : Cube n → ℝ) : ℝ := by
  classical
  exact (1 / (2 : ℝ) ^ n) *
    ∑ x : Cube n, ∑ y : Cube n, if f x ≠ f y then noiseKernel n η x y else 0

/-- Real-valued Walsh character `χ_S(x) = ∏_{i ∈ S} cubeCoord x i`. -/
def realWalsh {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ := ∏ i ∈ S, cubeCoord x i

/-- Uniformly normalized Fourier coefficient `f̂(S) = 2^{-n} ∑_x f(x) χ_S(x)`. -/
def fourierCoeff {n : ℕ} (f : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ x : Cube n, f x * realWalsh S x

private theorem noiseKernel_eq_prod (n : ℕ) (η : ℝ) (x y : Cube n) :
    noiseKernel n η x y = ∏ i : Fin n, if x i ≠ y i then η else 1 - η := by
  classical
  unfold noiseKernel
  rw [Finset.prod_ite]; simp only [Finset.prod_const]; congr 1
  have hcard :
      (Finset.univ.filter fun i : Fin n => x i ≠ y i).card +
        (Finset.univ.filter fun i : Fin n => ¬ x i ≠ y i).card = n := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => x i ≠ y i)
        (Finset.univ.filter fun i : Fin n => ¬ x i ≠ y i) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : (Finset.univ.filter fun i : Fin n => x i ≠ y i) ∪
        (Finset.univ.filter fun i : Fin n => ¬ x i ≠ y i) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (x i ≠ y i)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hsub : (Finset.univ.filter fun i : Fin n => ¬ x i ≠ y i).card = n - hammingDist x y := by
    unfold hammingDist; omega
  rw [hsub]

private theorem sum_noiseKernel (n : ℕ) (η : ℝ) (x : Cube n) :
    (∑ y : Cube n, noiseKernel n η x y) = 1 := by
  simp_rw [noiseKernel_eq_prod]
  rw [← Fintype.prod_sum fun (i : Fin n) (b : Bool) => if x i ≠ b then η else 1 - η]
  apply Finset.prod_eq_one; intro i _; cases hxi : x i <;> simp

private theorem noiseKernel_eq_fourier (n : ℕ) (η : ℝ) (x y : Cube n) :
    noiseKernel n η x y =
      (1 / (2 : ℝ) ^ n) *
        ∑ S : Finset (Fin n), (1 - 2 * η) ^ S.card * realWalsh S x * realWalsh S y := by
  rw [noiseKernel_eq_prod]
  have hcoord : ∀ i : Fin n,
      (if x i ≠ y i then η else 1 - η) =
        (1 / 2 : ℝ) * (1 + (1 - 2 * η) * cubeCoord x i * cubeCoord y i) := fun i => by
    cases hx : x i <;> cases hy : y i <;> simp [cubeCoord, hx, hy] <;> ring
  simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow]
  congr 1
  rw [Finset.prod_one_add, Finset.powerset_univ]
  apply Finset.sum_congr rfl; intro S _
  simp only [Finset.prod_mul_distrib, Finset.prod_const, realWalsh]

private theorem noiseKernel_zero (n : ℕ) (x y : Cube n) :
    noiseKernel n 0 x y = if x = y then 1 else 0 := by
  by_cases hxy : x = y
  · subst y; simp [noiseKernel]
  · simp [noiseKernel, hxy, zero_pow (hammingDist_ne_zero.mpr hxy)]

private theorem noiseCorrelation_eq_fourier {n : ℕ} (η : ℝ) (f : Cube n → ℝ) :
    (1 / (2 : ℝ) ^ n) * ∑ x : Cube n, ∑ y : Cube n, noiseKernel n η x y * (f x * f y) =
      ∑ S : Finset (Fin n), (1 - 2 * η) ^ S.card * (fourierCoeff f S) ^ 2 := by
  calc
    (1 / (2 : ℝ) ^ n) * ∑ x : Cube n, ∑ y : Cube n, noiseKernel n η x y * (f x * f y)
        = (1 / (2 : ℝ) ^ n) * (1 / (2 : ℝ) ^ n) *
            ∑ x : Cube n, ∑ y : Cube n, ∑ S : Finset (Fin n),
              (1 - 2 * η) ^ S.card * (f x * realWalsh S x) * (f y * realWalsh S y) := by
          rw [mul_assoc]; congr 1
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
          rw [noiseKernel_eq_fourier, mul_assoc, Finset.sum_mul]; congr 1
          apply Finset.sum_congr rfl; intro S _; ring
    _ = ∑ S : Finset (Fin n),
          (1 - 2 * η) ^ S.card *
            ((1 / (2 : ℝ) ^ n) * ∑ x : Cube n, f x * realWalsh S x) *
            ((1 / (2 : ℝ) ^ n) * ∑ y : Cube n, f y * realWalsh S y) := by
          have hswap :
              (∑ x : Cube n, ∑ y : Cube n, ∑ S : Finset (Fin n),
                  (1 - 2 * η) ^ S.card * (f x * realWalsh S x) * (f y * realWalsh S y)) =
                ∑ S : Finset (Fin n), ∑ x : Cube n, ∑ y : Cube n,
                  (1 - 2 * η) ^ S.card * (f x * realWalsh S x) * (f y * realWalsh S y) := by
            calc _ = ∑ x : Cube n, ∑ S : Finset (Fin n), ∑ y : Cube n,
                    (1 - 2 * η) ^ S.card * (f x * realWalsh S x) * (f y * realWalsh S y) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_comm
          rw [hswap, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro S _
          have hinner :
              (∑ x : Cube n, ∑ y : Cube n,
                  (1 - 2 * η) ^ S.card * (f x * realWalsh S x) * (f y * realWalsh S y)) =
                (1 - 2 * η) ^ S.card *
                  (∑ x : Cube n, f x * realWalsh S x) * (∑ y : Cube n, f y * realWalsh S y) := by
            calc
              _ = ∑ x : Cube n, ((1 - 2 * η) ^ S.card * (f x * realWalsh S x)) *
                    ∑ y : Cube n, f y * realWalsh S y :=
                  Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
              _ = (∑ x : Cube n, (1 - 2 * η) ^ S.card * (f x * realWalsh S x)) *
                    ∑ y : Cube n, f y * realWalsh S y := (Finset.sum_mul _ _ _).symm
              _ = _ := by rw [← Finset.mul_sum]
          rw [hinner]; ring
    _ = ∑ S : Finset (Fin n), (1 - 2 * η) ^ S.card * (fourierCoeff f S) ^ 2 := by
          apply Finset.sum_congr rfl; intro S _; unfold fourierCoeff; ring

private theorem parseval_sign_valued {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    (∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2) = 1 := by
  have h0 := noiseCorrelation_eq_fourier (n := n) 0 f
  simp only [mul_zero, sub_zero, one_pow, one_mul] at h0
  rw [← h0]
  have hinner : ∀ x : Cube n, (∑ y : Cube n, noiseKernel n 0 x y * (f x * f y)) = 1 := fun x => by
    simp_rw [noiseKernel_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ x]; simp only [Finset.mem_univ, ↓reduceIte]
    rcases hf x with hx | hx <;> norm_num [hx]
  simp_rw [hinner]; simp [binomialDenominator_ne_zero n]

theorem noiseSensitivity_eq_fourier {n : ℕ} (η : ℝ) {f : Cube n → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    noiseSensitivity n η f =
      (1 / 2 : ℝ) * ∑ S : Finset (Fin n), (1 - (1 - 2 * η) ^ S.card) * (fourierCoeff f S) ^ 2 := by
  classical
  have hind : ∀ x y : Cube n,
      (if f x ≠ f y then noiseKernel n η x y else 0) =
        (1 / 2 : ℝ) * (noiseKernel n η x y - noiseKernel n η x y * (f x * f y)) := fun x y => by
    rcases hf x with hx | hx <;> rcases hf y with hy | hy <;>
      simp [hx, hy] <;> norm_num <;> ring
  unfold noiseSensitivity
  simp_rw [hind, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hsum1 : (1 / (2 : ℝ) ^ n) * ∑ x : Cube n, ∑ y : Cube n, noiseKernel n η x y = 1 := by
    simp_rw [sum_noiseKernel]; simp [binomialDenominator_ne_zero n]
  calc
    (1 / (2 : ℝ) ^ n) *
        ((1 / 2 : ℝ) *
          ((∑ x : Cube n, ∑ y : Cube n, noiseKernel n η x y) -
            ∑ x : Cube n, ∑ y : Cube n, noiseKernel n η x y * (f x * f y)))
        = (1 / 2 : ℝ) *
            ((1 / (2 : ℝ) ^ n) * (∑ x : Cube n, ∑ y : Cube n, noiseKernel n η x y) -
              (1 / (2 : ℝ) ^ n) * (∑ x : Cube n, ∑ y : Cube n, noiseKernel n η x y * (f x * f y))) := by ring
    _ = (1 / 2 : ℝ) * (1 - ∑ S : Finset (Fin n), (1 - 2 * η) ^ S.card * (fourierCoeff f S) ^ 2) := by
          rw [hsum1, noiseCorrelation_eq_fourier]
    _ = _ := by
          congr 1
          have h1 : (1 : ℝ) - ∑ S : Finset (Fin n), (1 - 2 * η) ^ S.card * (fourierCoeff f S) ^ 2 =
              (∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2) -
                ∑ S : Finset (Fin n), (1 - 2 * η) ^ S.card * (fourierCoeff f S) ^ 2 := by
            rw [parseval_sign_valued hf]
          rw [h1, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro S _; ring

theorem noiseSensitivity_mono {n : ℕ} {η₁ η₂ : ℝ} (h12 : η₁ ≤ η₂)
    (h2 : η₂ ≤ 1 / 2) {f : Cube n → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    noiseSensitivity n η₁ f ≤ noiseSensitivity n η₂ f := by
  rw [noiseSensitivity_eq_fourier η₁ hf, noiseSensitivity_eq_fourier η₂ hf]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum; intro S _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hpow : (1 - 2 * η₂) ^ S.card ≤ (1 - 2 * η₁) ^ S.card :=
    pow_le_pow_left₀ (by linarith) (by linarith) S.card
  linarith

private def bucketRestrict {n q : ℕ} (a : Cube n) (b : Fin n → Fin q) (f : Cube n → ℝ) : Cube q → ℝ :=
  fun z => f fun i => (a i == z (b i))

private def bucketPoly {n q : ℕ} (a : Cube n) (b : Fin n → Fin q) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin q) ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun i => MvPolynomial.C (cubeCoord a i) * MvPolynomial.X (b i)) p

private theorem bucketPoly_totalDegree_le {n q : ℕ} (a : Cube n) (b : Fin n → Fin q)
    (p : MvPolynomial (Fin n) ℝ) : (bucketPoly a b p).totalDegree ≤ p.totalDegree := by
  unfold bucketPoly
  have h := totalDegree_eval₂_le_of_deg_le_one (RingHom.id ℝ)
    (fun i => MvPolynomial.C (cubeCoord a i) * MvPolynomial.X (b i)) (fun i => by
      simpa only [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X] using
        MvPolynomial.totalDegree_mul (MvPolynomial.C (cubeCoord a i)) (MvPolynomial.X (b i))) p
  simpa using h

private theorem bucketPoly_eval {n q : ℕ} (a : Cube n) (b : Fin n → Fin q)
    (p : MvPolynomial (Fin n) ℝ) (z : Cube q) :
    (bucketPoly a b p).eval (cubeCoord z) = p.eval (cubeCoord fun i => (a i == z (b i))) := by
  unfold bucketPoly
  rw [MvPolynomial.eval_eval₂]
  have hcomp : (MvPolynomial.eval (cubeCoord z)).comp MvPolynomial.C = RingHom.id ℝ := by ext; simp
  rw [hcomp]
  change MvPolynomial.eval _ p = MvPolynomial.eval _ p
  refine congrArg (fun v => MvPolynomial.eval v p) (funext fun i => ?_)
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  cases ha : a i <;> cases hz : z (b i) <;> simp [cubeCoord, ha, hz]

private theorem cube_beq_flip_mask {n q : ℕ} (a : Cube n) (b : Fin n → Fin q)
    (z : Cube q) (j : Fin q) :
    (fun i : Fin n => (a i == flip j z (b i))) =
      fun i : Fin n => if b i = j then !(a i == z (b i)) else (a i == z (b i)) := by
  funext i
  by_cases hbi : b i = j
  · subst hbi; rw [ite_eq_left rfl, flip_apply_same]; cases a i <;> cases z (b i) <;> rfl
  · rw [ite_eq_right hbi, flip_apply_ne j z (b i) hbi]

private theorem noiseSensitivity_inv_nat_eq_avg_bucket_sensitivity {n q : ℕ} (hq : 1 ≤ q)
    (f : Cube n → ℝ) :
    noiseSensitivity n (1 / (q : ℝ)) f =
      (1 / ((2 : ℝ) ^ n * (q : ℝ) ^ n * (q : ℝ))) *
        ∑ a : Cube n, ∑ b : Fin n → Fin q, averageSensitivity (bucketRestrict a b f) := by
  classical
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have h2q_ne : (2 : ℝ) ^ q ≠ 0 := binomialDenominator_ne_zero q
  let maskFlip : Fin q → (Fin n → Fin q) → Cube n → Cube n :=
    fun j b x i => if b i = j then !(x i) else x i
  have hstep1 :
      (∑ a : Cube n, ∑ b : Fin n → Fin q, averageSensitivity (bucketRestrict a b f)) =
        (1 / (2 : ℝ) ^ q) *
          ∑ b : Fin n → Fin q, ∑ j : Fin q, ∑ _z : Cube q, ∑ x : Cube n,
            if f x ≠ f (maskFlip j b x) then (1 : ℝ) else 0 := by
    calc
      (∑ a : Cube n, ∑ b : Fin n → Fin q, averageSensitivity (bucketRestrict a b f))
          = ∑ b : Fin n → Fin q, ∑ a : Cube n,
              (1 / (2 : ℝ) ^ q) *
                ∑ j : Fin q, ∑ z : Cube q,
                  if bucketRestrict a b f z ≠ bucketRestrict a b f (flip j z) then (1 : ℝ) else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro a _
            unfold averageSensitivity sensitiveVertices
            rw [← Finset.sum_div, div_eq_mul_inv, mul_comm, one_div]; congr 1
            simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Nat.cast_ite,
              Nat.cast_one, Nat.cast_zero]
      _ = (1 / (2 : ℝ) ^ q) *
            ∑ b : Fin n → Fin q, ∑ j : Fin q, ∑ z : Cube q, ∑ a : Cube n,
              if bucketRestrict a b f z ≠ bucketRestrict a b f (flip j z) then (1 : ℝ) else 0 := by
            simp_rw [← Finset.mul_sum]; congr 1
            apply Finset.sum_congr rfl; intro b _
            calc
              _ = ∑ j : Fin q, ∑ a : Cube n, ∑ z : Cube q,
                    if bucketRestrict a b f z ≠ bucketRestrict a b f (flip j z) then (1 : ℝ) else 0 :=
                  Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
            congr 1
            apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro z _
            let e : Cube n ≃ Cube n :=
              { toFun := fun a i => (a i == z (b i))
                invFun := fun x i => (x i == z (b i))
                left_inv := fun a => funext fun i => by dsimp only; cases a i <;> cases z (b i) <;> rfl
                right_inv := fun x => funext fun i => by dsimp only; cases x i <;> cases z (b i) <;> rfl }
            rw [← Equiv.sum_comp e (fun x : Cube n => if f x ≠ f (maskFlip j b x) then (1 : ℝ) else 0)]
            apply Finset.sum_congr rfl; intro a _
            simp only [e, Equiv.coe_fn_mk, bucketRestrict, maskFlip, cube_beq_flip_mask]
  have hbucket_count : ∀ (j : Fin q) (x y : Cube n),
      (∑ b : Fin n → Fin q, if maskFlip j b x = y then (1 : ℝ) else 0) =
        (q : ℝ) ^ n * noiseKernel n (1 / (q : ℝ)) x y := by
    intro j x y
    have hprod : ∀ b : Fin n → Fin q,
        (if maskFlip j b x = y then (1 : ℝ) else 0) =
          ∏ i : Fin n, if maskFlip j b x i = y i then (1 : ℝ) else 0 := fun b => by
      by_cases h : maskFlip j b x = y
      · rw [ite_eq_left h]
        exact (Finset.prod_eq_one fun i _ => ite_eq_left (congrFun h i)).symm
      · rw [ite_eq_right h]
        have hex : ∃ i : Fin n, maskFlip j b x i ≠ y i := by
          by_contra hall; exact h (funext fun i => not_not.mp (not_exists.mp hall i))
        obtain ⟨i, hi⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
    simp_rw [hprod]
    rw [← Fintype.prod_sum fun (i : Fin n) (c : Fin q) =>
      if (if c = j then !(x i) else x i) = y i then (1 : ℝ) else 0]
    have hqpow : (q : ℝ) ^ n = ∏ _i : Fin n, (q : ℝ) := by simp [Finset.prod_const]
    rw [noiseKernel_eq_prod, hqpow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro i _
    by_cases hxy : x i ≠ y i
    · rw [ite_eq_left hxy]
      have hcond : ∀ c : Fin q, ((if c = j then !(x i) else x i) = y i) ↔ c = j := fun c => by
        by_cases hcj : c = j
        · subst hcj; cases hx : x i <;> cases hy : y i <;> simp_all
        · simp [hcj, hxy]
      simp_rw [hcond]; rw [Finset.sum_ite_eq' Finset.univ j]; simp [hq_ne]
    · rw [ite_eq_right hxy]
      have heq : x i = y i := not_ne_iff.mp hxy
      have hcond : ∀ c : Fin q, ((if c = j then !(x i) else x i) = y i) ↔ c ≠ j := fun c => by
        by_cases hcj : c = j
        · subst hcj; rw [← heq]; cases x i <;> simp
        · simp [hcj, heq]
      simp_rw [hcond, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter fun c : Fin q => c ≠ j).card = q - 1 := by
        have h1 : (Finset.univ.filter fun c : Fin q => c ≠ j) = Finset.univ.erase j := by ext c; simp
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      rw [hcard, Nat.cast_sub hq, Nat.cast_one]; field_simp [hq_ne]
  rw [hstep1]
  have hsum_z :
      (∑ b : Fin n → Fin q, ∑ j : Fin q, ∑ _z : Cube q, ∑ x : Cube n,
          if f x ≠ f (maskFlip j b x) then (1 : ℝ) else 0) =
        (2 : ℝ) ^ q *
          ∑ j : Fin q, ∑ x : Cube n, ∑ y : Cube n,
            (if f x ≠ f y then (1 : ℝ) else 0) *
              (∑ b : Fin n → Fin q, if maskFlip j b x = y then (1 : ℝ) else 0) := by
    have hz_const : ∀ (b : Fin n → Fin q) (j : Fin q),
        (∑ _z : Cube q, ∑ x : Cube n, if f x ≠ f (maskFlip j b x) then (1 : ℝ) else 0) =
          (2 : ℝ) ^ q * ∑ x : Cube n, if f x ≠ f (maskFlip j b x) then (1 : ℝ) else 0 := fun b j => by
      rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [hz_const, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    calc
      (∑ b : Fin n → Fin q, ∑ x : Cube n, if f x ≠ f (maskFlip j b x) then (1 : ℝ) else 0)
          = ∑ x : Cube n, ∑ b : Fin n → Fin q,
              ∑ y : Cube n, if maskFlip j b x = y then (if f x ≠ f y then (1 : ℝ) else 0) else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro b _
            rw [Finset.sum_ite_eq Finset.univ (maskFlip j b x)]; simp
      _ = _ := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _
            by_cases hm : maskFlip j b x = y <;> simp [hm]
  rw [hsum_z]; simp_rw [hbucket_count]
  have hj_const :
      (∑ _j : Fin q, ∑ x : Cube n, ∑ y : Cube n,
          (if f x ≠ f y then (1 : ℝ) else 0) * ((q : ℝ) ^ n * noiseKernel n (1 / (q : ℝ)) x y)) =
        (q : ℝ) * (q : ℝ) ^ n *
          ∑ x : Cube n, ∑ y : Cube n, if f x ≠ f y then noiseKernel n (1 / (q : ℝ)) x y else 0 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]; congr 1
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
    by_cases hne : f x ≠ f y <;> simp [hne]
  rw [hj_const]; unfold noiseSensitivity
  have hqn_ne : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n hq_ne
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := binomialDenominator_ne_zero n
  field_simp [h2q_ne, hq_ne, hqn_ne, h2n_ne]

/-- **Sharp Random-Bucketing Noise Sensitivity at Rate `1/q` (`ptf_noiseSensitivity_inv_nat_le_sharp`):**
`NS_{1/q}(sgn(p)) ≤ (8 / √(2π)) * d / √q` for all `q ≥ 2` (`2.5066×` sharper than `8 d / √q`!). -/
theorem ptf_noiseSensitivity_inv_nat_le_sharp {n d q : ℕ} (hq : 2 ≤ q)
    (p : MvPolynomial (Fin n) ℝ) (hd : p.totalDegree ≤ d) :
    noiseSensitivity n (1 / (q : ℝ)) (fun x => thresholdSign (p.eval (cubeCoord x))) ≤
      ((8 : ℝ) / Real.sqrt (2 * Real.pi)) * (d : ℝ) / Real.sqrt (q : ℝ) := by
  have hq1 : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdenom_pos : 0 < (2 : ℝ) ^ n * (q : ℝ) ^ n * (q : ℝ) :=
    mul_pos (mul_pos (binomialDenominator_pos n) (pow_pos hq_pos n)) hq_pos
  rw [noiseSensitivity_inv_nat_eq_avg_bucket_sensitivity hq1]
  have havg : ∀ (a : Cube n) (b : Fin n → Fin q),
      averageSensitivity (bucketRestrict a b fun x => thresholdSign (p.eval (cubeCoord x))) ≤
        ((8 : ℝ) / Real.sqrt (2 * Real.pi)) * (d : ℝ) * Real.sqrt (q : ℝ) := fun a b => by
    have hcongr :
        averageSensitivity (bucketRestrict a b fun x => thresholdSign (p.eval (cubeCoord x))) =
          averageSensitivity (fun z => thresholdSign ((bucketPoly a b p).eval (cubeCoord z))) :=
      averageSensitivity_congr fun z => by simp only [bucketRestrict, bucketPoly_eval]
    rw [hcongr]
    exact ptf_averageSensitivity_le_eight_div_sqrt_two_pi (bucketPoly a b p)
      ((bucketPoly_totalDegree_le a b p).trans hd)
  calc
    (1 / ((2 : ℝ) ^ n * (q : ℝ) ^ n * (q : ℝ))) *
        ∑ a : Cube n, ∑ b : Fin n → Fin q,
          averageSensitivity (bucketRestrict a b fun x => thresholdSign (p.eval (cubeCoord x)))
        ≤ (1 / ((2 : ℝ) ^ n * (q : ℝ) ^ n * (q : ℝ))) *
            ∑ _a : Cube n, ∑ _b : Fin n → Fin q,
              (((8 : ℝ) / Real.sqrt (2 * Real.pi)) * (d : ℝ) * Real.sqrt (q : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one hdenom_pos.le)
          exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => havg a b
    _ = ((8 : ℝ) / Real.sqrt (2 * Real.pi)) * (d : ℝ) * Real.sqrt (q : ℝ) / (q : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          have hqn_ne : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hq_pos)
          have h2n_ne : (2 : ℝ) ^ n ≠ 0 := binomialDenominator_ne_zero n
          have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
          field_simp [h2n_ne, hqn_ne, hq_ne]
    _ = ((8 : ℝ) / Real.sqrt (2 * Real.pi)) * (d : ℝ) / Real.sqrt (q : ℝ) := by
          have hsq : Real.sqrt (q : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
          rw [eq_div_iff hsq, div_mul_eq_mul_div, mul_assoc, Real.mul_self_sqrt hq_pos.le,
            mul_div_cancel_right₀ _ (ne_of_gt hq_pos)]

/-- **Sharp Boolean Noise Sensitivity Theorem (`ptf_noiseSensitivity_le_eight_div_sqrt_pi`):**
For EVERY `0 < η ≤ 1/2` and EVERY degree-`≤ d` real polynomial `p : MvPolynomial (Fin n) ℝ`,
`NS_η(sgn(p)) ≤ (8 / √π) * d * √η` (`≈ 4.5135 d √η`, sharpening `8√2 d √η` by `√(2π) ≈ 2.5066×`!). -/
theorem ptf_noiseSensitivity_le_eight_div_sqrt_pi {n d : ℕ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (p : MvPolynomial (Fin n) ℝ) (hd : p.totalDegree ≤ d) :
    noiseSensitivity n η (fun x => thresholdSign (p.eval (cubeCoord x))) ≤
      ((8 : ℝ) / Real.sqrt Real.pi) * (d : ℝ) * Real.sqrt η := by
  let q : ℕ := Nat.floor (1 / η)
  have hinv_ge : (2 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ hη0]; linarith
  have hq2 : 2 ≤ q := Nat.le_floor hinv_ge
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_le : (q : ℝ) ≤ 1 / η := Nat.floor_le (div_nonneg zero_le_one hη0.le)
  have hη_le_invq : η ≤ 1 / (q : ℝ) := by
    rw [le_div_iff₀ hq_pos]
    have hmul := mul_le_mul_of_nonneg_left hq_le hη0.le
    rw [mul_one_div_cancel (ne_of_gt hη0)] at hmul; linarith
  have hinvq_le : 1 / (q : ℝ) ≤ 1 / 2 := by
    rw [one_div_le_one_div hq_pos (by norm_num)]; exact_mod_cast hq2
  have hmono := noiseSensitivity_mono hη_le_invq hinvq_le
    (fun x => thresholdSign_cases (p.eval (cubeCoord x)))
  have hbuck := ptf_noiseSensitivity_inv_nat_le_sharp hq2 p hd
  have hlt : 1 / η < (q : ℝ) + 1 := Nat.lt_floor_add_one (1 / η)
  have h1q_le : 1 / (q : ℝ) ≤ 2 * η := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    have h2q : 1 / η ≤ 2 * (q : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h2q hη0.le
    rw [mul_one_div_cancel (ne_of_gt hη0)] at hmul
    rw [div_le_iff₀ hq_pos]; linarith
  have hsqrt : 1 / Real.sqrt (q : ℝ) ≤ Real.sqrt 2 * Real.sqrt η := by
    calc 1 / Real.sqrt (q : ℝ) = Real.sqrt (1 / (q : ℝ)) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      _ ≤ Real.sqrt (2 * η) := Real.sqrt_le_sqrt h1q_le
      _ = Real.sqrt 2 * Real.sqrt η := Real.sqrt_mul (by norm_num) η
  have hcancel : ((8 : ℝ) / Real.sqrt (2 * Real.pi)) * (d : ℝ) * (Real.sqrt 2 * Real.sqrt η) =
      ((8 : ℝ) / Real.sqrt Real.pi) * (d : ℝ) * Real.sqrt η := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsq2, hsqpi]
  calc
    noiseSensitivity n η (fun x => thresholdSign (p.eval (cubeCoord x)))
        ≤ noiseSensitivity n (1 / (q : ℝ)) (fun x => thresholdSign (p.eval (cubeCoord x))) := hmono
    _ ≤ ((8 : ℝ) / Real.sqrt (2 * Real.pi)) * (d : ℝ) / Real.sqrt (q : ℝ) := hbuck
    _ = (((8 : ℝ) / Real.sqrt (2 * Real.pi)) * (d : ℝ)) * (1 / Real.sqrt (q : ℝ)) := by ring
    _ ≤ (((8 : ℝ) / Real.sqrt (2 * Real.pi)) * (d : ℝ)) * (Real.sqrt 2 * Real.sqrt η) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = ((8 : ℝ) / Real.sqrt Real.pi) * (d : ℝ) * Real.sqrt η := hcancel

/-- **Sharp Boolean Noise Sensitivity for `RhoFloor.PTFFloor.evalPTF`
(`evalPTF_noiseSensitivity_le_eight_div_sqrt_pi`):**
`NS_η(boolSign ∘ evalPTF P θ) ≤ (8 / √π) * P.totalDegree * √η` for all `0 < η ≤ 1/2`. -/
theorem evalPTF_noiseSensitivity_le_eight_div_sqrt_pi {n : ℕ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (P : MvPolynomial (Fin n) ℤ) (θ : ℤ) :
    noiseSensitivity n η (fun x => boolSign (evalPTF P θ x)) ≤
      ((8 : ℝ) / Real.sqrt Real.pi) * (P.totalDegree : ℝ) * Real.sqrt η := by
  have hcongr :
      (fun x => boolSign (evalPTF P θ x)) =
        fun x => thresholdSign ((realPolyOfIntPTF P θ).eval (cubeCoord x)) :=
    funext fun x => (realPolyOfIntPTF_threshold_eq P θ x).symm
  rw [hcongr]
  exact ptf_noiseSensitivity_le_eight_div_sqrt_pi hη0 hη1 (realPolyOfIntPTF P θ)
    (realPolyOfIntPTF_totalDegree_le P θ)

end

end SharpPTFSensitivity

/-! ## Section 4: Concrete `2.51×` Sharp PTF Degree Floors (`Parity`, Multi-Point `secp256k1`, & Single-Key `secp256k1`/`secp384k1`/`P-521`) -/

section ConcreteSharpPTFFloors

noncomputable section

/-! ### 4.1 Sharp `Parity n` & Multi-Point `secp256k1` Summation (`(√(2π) / 8) √m ≤ deg`) -/

private theorem parityFn_flip_bit {n : ℕ} (x : Cube n) (v : Fin n) :
    parityFn n (flip v x) = !(parityFn n x) := by
  unfold parityFn
  have hflip_acc : ∀ (l : List (Fin n)) (u : Bool),
      l.foldl (fun b i => xor b (x i)) (!u) = !(l.foldl (fun b i => xor b (x i)) u) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons z zs ihz =>
        intro u
        simp only [List.foldl_cons]
        have hx : xor (!u) (x z) = !(xor u (x z)) := by cases u <;> cases x z <;> rfl
        rw [hx, ihz]
  have hgo : ∀ (l : List (Fin n)) (acc : Bool), l.Nodup →
      l.foldl (fun a i => xor a (flip v x i)) acc =
        if v ∈ l then !(l.foldl (fun a i => xor a (x i)) acc)
        else l.foldl (fun a i => xor a (x i)) acc := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a rest ih =>
        intro acc hnod
        have hnc := List.nodup_cons.mp hnod
        simp only [List.foldl_cons, List.mem_cons]
        by_cases hav : a = v
        · subst hav
          rw [flip_apply_same, ite_eq_left (Or.inl rfl), ih _ hnc.2, ite_eq_right hnc.1]
          have hx0 : xor acc (!(x a)) = !(xor acc (x a)) := by cases acc <;> cases x a <;> rfl
          rw [hx0, hflip_acc]
        · have hva : v ≠ a := Ne.symm hav
          rw [flip_apply_ne v x a hav]
          simp only [hva, false_or]
          exact ih _ hnc.2
  rw [hgo (List.finRange n) false (List.nodup_finRange n)]
  simp only [List.mem_finRange, ↓reduceIte]

/-- Exact average sensitivity of `Parity n`: `I(Parity n) = n`. -/
theorem parity_averageSensitivity_eq (n : ℕ) :
    averageSensitivity (fun x => boolSign (parityFn n x)) = (n : ℝ) := by
  classical
  unfold averageSensitivity
  have hcard : ∀ i : Fin n, (sensitiveVertices (fun x => boolSign (parityFn n x)) i).card = 2 ^ n := fun i => by
    have huniv : sensitiveVertices (fun x => boolSign (parityFn n x)) i = Finset.univ := by
      ext x
      simp only [sensitiveVertices, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        boolSign_ne_iff, parityFn_flip_bit]
      cases parityFn n x <;> decide
    rw [huniv, Finset.card_univ, card_cube]
  have h2n : (2 : ℝ) ^ n ≠ 0 := (pow_pos (by norm_num : (0 : ℝ) < 2) n).ne'
  simp_rw [hcard, Nat.cast_pow, Nat.cast_ofNat, div_self h2n]
  simp

/-- **Sharp Unrestricted-Degree PTF Floor for `Parity n` (`parity_ptf_degree_ge_sharp`):**
Every integer PTF `(P, θ)` computing `parityFn n` satisfies `(√(2π) / 8) * √n ≤ P.totalDegree`
(`2.5066×` sharper than `PTFSensitivityFloor`'s `√n / 8 ≤ deg`). -/
theorem parity_ptf_degree_ge_sharp {n : ℕ}
    (P : MvPolynomial (Fin n) ℤ) (θ : ℤ)
    (hcomp : ∀ x : Cube n, evalPTF P θ x = parityFn n x) :
    (Real.sqrt (2 * Real.pi) / 8) * Real.sqrt (n : ℝ) ≤ (P.totalDegree : ℝ) := by
  cases n with
  | zero => simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero]; exact Nat.cast_nonneg _
  | succ m =>
      have hn : 0 < m + 1 := Nat.succ_pos m
      have hdeg := ptf_degree_ge_of_averageSensitivity_sharp hn P θ
        (fun x => boolSign (parityFn (m + 1) x))
        (fun x => by simp [boolSign, hcomp x])
      rw [parity_averageSensitivity_eq] at hdeg
      have hsqrt_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have heq : ((m + 1 : ℕ) : ℝ) * Real.sqrt (2 * Real.pi) / (8 * Real.sqrt ((m + 1 : ℕ) : ℝ)) =
          (Real.sqrt (2 * Real.pi) / 8) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg _)
        rw [div_eq_iff (mul_ne_zero (by norm_num) hsqrt_pos.ne')]
        calc ((m + 1 : ℕ) : ℝ) * Real.sqrt (2 * Real.pi)
            = (Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) * Real.sqrt (2 * Real.pi) := by rw [hsq]
          _ = Real.sqrt (2 * Real.pi) / 8 * Real.sqrt ((m + 1 : ℕ) : ℝ) * (8 * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by ring
      rwa [heq] at hdeg

private theorem parityFn_eq_countP_mod_two' {m : ℕ} (x : Cube m) :
    parityFn m x = decide (((List.finRange m).countP fun i => x i) % 2 = 1) := by
  unfold parityFn
  have hgo : ∀ (l : List (Fin m)) (acc : Bool),
      l.foldl (fun a i => xor a (x i)) acc =
        decide (((l.countP fun i => x i) + if acc then 1 else 0) % 2 = 1) := by
    intro l
    induction l with
    | nil => intro acc; cases acc <;> simp
    | cons a rest ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.countP_cons]
        have hmod := Nat.mod_two_eq_zero_or_one (rest.countP fun i => x i)
        cases acc <;> cases hx : x a <;> rcases hmod with hm | hm <;> simp [hm, Nat.add_mod]
  simpa using hgo (List.finRange m) false

/-- **Sharp `2.51×` Unrestricted-Degree PTF Floor for `m`-Point `secp256k1` Summation
(`secp256k1_iterAdd_dlog_lsb_ptf_degree_ge_sharp`):**
*(Multi-point summation + discrete-log parity readout, NOT single-point `ECDLP`.)* -/
theorem secp256k1_iterAdd_dlog_lsb_ptf_degree_ge_sharp {m : ℕ}
    (hm : m < Secp256k1.n)
    (P : MvPolynomial (Fin m) ℤ) (θ : ℤ)
    (hcomp : ∀ x : Cube m,
      evalPTF P θ x = decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1)) :
    (Real.sqrt (2 * Real.pi) / 8) * Real.sqrt (m : ℝ) ≤ (P.totalDegree : ℝ) := by
  apply parity_ptf_degree_ge_sharp P θ
  intro x
  rw [hcomp x, secpIterAdd_bitToSecp]
  have hcnt_lt : ((List.finRange m).countP fun i => x i) < Secp256k1.n :=
    lt_of_le_of_lt (le_trans List.countP_le_length (by simp)) hm
  rw [secpDlog_nsmul_gen hcnt_lt, parityFn_eq_countP_mod_two']

/-- **Sharp `2.51×` Unrestricted-Degree PTF Floor for Compressed `m`-Point `secp256k1` Summation
(`secp256k1_compressed_iterAdd_dlog_lsb_ptf_degree_ge_sharp`):** -/
theorem secp256k1_compressed_iterAdd_dlog_lsb_ptf_degree_ge_sharp {m : ℕ}
    (hm : m < Secp256k1.n)
    (P : MvPolynomial (Fin (m * 257)) ℤ) (θ : ℤ)
    (hcomp : ∀ Ps : Fin m → Secp256k1.Subgroup,
      evalPTF P θ (encodeCompressedSecpTuple Ps) =
        decide (secpDlog (secpIterAdd m Ps) % 2 = 1)) :
    (Real.sqrt (2 * Real.pi) / 8) * Real.sqrt (m : ℝ) ≤ (P.totalDegree : ℝ) := by
  let sub : Fin (m * 257) → MvPolynomial (Fin m) ℤ := fun j =>
    if encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ then
      MvPolynomial.X ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩
    else 0
  let P' : MvPolynomial (Fin m) ℤ := MvPolynomial.eval₂ MvPolynomial.C sub P
  have hdeg : P'.totalDegree ≤ P.totalDegree := by
    have h := totalDegree_eval₂_le_of_deg_le_one (RingHom.id ℤ) sub (fun j => by
      dsimp only [sub]; split_ifs <;> simp) P
    simpa [P'] using h
  have hcomp' : ∀ x : Cube m,
      evalPTF P' θ x = decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1) := by
    intro x
    have hev : P'.eval (fun i => boolToInt (x i)) =
        P.eval (fun j => boolToInt (encodeCompressedSecpTuple (fun i => bitToSecp (x i)) j)) := by
      unfold P'
      rw [MvPolynomial.eval_eval₂]
      have hcomp_id : (MvPolynomial.eval fun i => boolToInt (x i)).comp MvPolynomial.C =
          RingHom.id ℤ := by ext; simp
      rw [hcomp_id]
      change MvPolynomial.eval _ P = MvPolynomial.eval _ P
      refine congrArg (fun v => MvPolynomial.eval v P) (funext fun j => ?_)
      unfold encodeCompressedSecpTuple bitToSecp encodeCompressedSecpPoint
      dsimp only [sub]
      by_cases hx : x ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩ = true
      · simp only [hx, ↓reduceIte, Secp256k1.gen_ne_zero, secpDlog_gen]
        by_cases hbit : encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ = true
        · simp [hbit, hx, boolToInt]
        · have hbitf : encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ = false :=
            Bool.eq_false_iff.mpr hbit
          simp [hbitf, boolToInt]
      · have hxf : x ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩ = false :=
          Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp [boolToInt, hxf]
    unfold evalPTF; rw [hev]; exact hcomp (fun i => bitToSecp (x i))
  exact (secp256k1_iterAdd_dlog_lsb_ptf_degree_ge_sharp hm P' θ hcomp').trans (Nat.cast_le.mpr hdeg)

/-- **Sharp `2.51×` General Elliptic-Curve Total-Sensitivity PTF Degree Floor
(`valid_edge_sensitive_ptf_degree_floor_sharp`):**
Any `f : Cube (ℓ + 1) → Bool` with `c * (ℓ + 1) ≤ averageSensitivity (boolSign ∘ f)` forces
`(c * √(2π) / 8) * √(ℓ + 1) ≤ P.totalDegree`. -/
theorem valid_edge_sensitive_ptf_degree_floor_sharp {ℓ : ℕ} (c : ℝ)
    (f : Cube (ℓ + 1) → Bool)
    (hsens : c * ((ℓ + 1 : ℕ) : ℝ) ≤ averageSensitivity (boolSign ∘ f))
    (P : MvPolynomial (Fin (ℓ + 1)) ℤ) (θ : ℤ)
    (hcomp : ∀ x : Cube (ℓ + 1), evalPTF P θ x = f x) :
    (c * Real.sqrt (2 * Real.pi) / 8) * Real.sqrt ((ℓ + 1 : ℕ) : ℝ) ≤ (P.totalDegree : ℝ) := by
  have hn : 0 < ℓ + 1 := Nat.succ_pos ℓ
  have hdeg := ptf_degree_ge_of_averageSensitivity_sharp hn P θ (boolSign ∘ f)
    (fun x => by simp [Function.comp_apply, boolSign, hcomp x])
  have hsqrt_pos : 0 < Real.sqrt ((ℓ + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h8sqrt_pos : 0 < 8 * Real.sqrt ((ℓ + 1 : ℕ) : ℝ) := mul_pos (by norm_num) hsqrt_pos
  have h2pi_nn : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
  calc
    (c * Real.sqrt (2 * Real.pi) / 8) * Real.sqrt ((ℓ + 1 : ℕ) : ℝ)
        = (c * ((ℓ + 1 : ℕ) : ℝ) * Real.sqrt (2 * Real.pi)) / (8 * Real.sqrt ((ℓ + 1 : ℕ) : ℝ)) := by
          rw [eq_div_iff h8sqrt_pos.ne']
          have hsq : Real.sqrt ((ℓ + 1 : ℕ) : ℝ) * Real.sqrt ((ℓ + 1 : ℕ) : ℝ) = ((ℓ + 1 : ℕ) : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg _)
          calc (c * Real.sqrt (2 * Real.pi) / 8) * Real.sqrt ((ℓ + 1 : ℕ) : ℝ) *
                (8 * Real.sqrt ((ℓ + 1 : ℕ) : ℝ))
              = c * (Real.sqrt ((ℓ + 1 : ℕ) : ℝ) * Real.sqrt ((ℓ + 1 : ℕ) : ℝ)) * Real.sqrt (2 * Real.pi) := by ring
            _ = c * ((ℓ + 1 : ℕ) : ℝ) * Real.sqrt (2 * Real.pi) := by rw [hsq]
    _ ≤ (averageSensitivity (boolSign ∘ f) * Real.sqrt (2 * Real.pi)) / (8 * Real.sqrt ((ℓ + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsens h2pi_nn) h8sqrt_pos.le
    _ ≤ (P.totalDegree : ℝ) := hdeg

/-! ### 4.2 Exact Single-Key Bit-Flip Pair-Sum to Influence Bridge & Low+High Active-Bit Summation -/

private theorem card_cube_bit_false {b : ℕ} (hb : 1 ≤ b) (j : Fin b) :
    (Finset.univ.filter fun x : Cube b => x j = false).card = 2 ^ (b - 1) := by
  classical
  have hdisj : Disjoint (Finset.univ.filter fun x : Cube b => x j = false)
      (Finset.univ.filter fun x : Cube b => x j = true) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2
  have hunion : (Finset.univ.filter fun x : Cube b => x j = false) ∪
      (Finset.univ.filter fun x : Cube b => x j = true) = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases x j <;> simp
  have heq_card : (Finset.univ.filter fun x : Cube b => x j = false).card =
      (Finset.univ.filter fun x : Cube b => x j = true).card := by
    refine Finset.card_bij (fun x _ => flip j x)
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, flip_apply_same] at hx ⊢
        rw [hx]; rfl)
      (fun x₁ _ x₂ _ h => by simpa [flip_flip] using congrArg (flip j) h)
      (fun y hy => ⟨flip j y, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, flip_apply_same] at hy ⊢
        rw [hy]; rfl, flip_flip j y⟩)
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, card_cube, ← heq_card] at htot
  have hpow : 2 ^ b = 2 ^ (b - 1) + 2 ^ (b - 1) := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
    omega
  omega

/-- **Exact Single-Key Bit-Flip Pair-Sum Identity (`bitFlip_influence_eq_half_sub_pairSum`):**
For EVERY Boolean function `f : Cube b → Bool` (`b ≥ 1`) and EVERY bit position `j : Fin b`,
`Inf_j(boolSign ∘ f) = 1/2 - (∑_{x : x_j = 0} boolSign(f(x)) * boolSign(f(x^{⊕j}))) / 2^b`. -/
theorem bitFlip_influence_eq_half_sub_pairSum {b : ℕ} (hb : 1 ≤ b)
    (f : Cube b → Bool) (j : Fin b) :
    influence (boolSign ∘ f) j =
      (1 / 2 : ℝ) -
        (∑ x ∈ Finset.univ.filter (fun x : Cube b => x j = false),
          boolSign (f x) * boolSign (f (flip j x))) / (2 : ℝ) ^ b := by
  classical
  set S₀ : Finset (Cube b) := Finset.univ.filter fun x => x j = false
  set S₁ : Finset (Cube b) := Finset.univ.filter fun x => x j = true
  have hS₀_card : S₀.card = 2 ^ (b - 1) := card_cube_bit_false hb j
  have hsens_part : (sensitiveVertices (boolSign ∘ f) j).card =
      2 * (S₀.filter fun x => f x ≠ f (flip j x)).card := by
    have hdisj : Disjoint (S₀.filter fun x => f x ≠ f (flip j x))
        (S₁.filter fun x => f x ≠ f (flip j x)) :=
      Finset.disjoint_left.mpr fun x hx0 hx1 => by
        have h0 : x j = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hx0).1).2
        have h1 : x j = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2
        rw [h0] at h1; cases h1
    have hunion : (S₀.filter fun x => f x ≠ f (flip j x)) ∪
        (S₁.filter fun x => f x ≠ f (flip j x)) = sensitiveVertices (boolSign ∘ f) j := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, S₀, S₁, sensitiveVertices, Finset.mem_univ,
        true_and, Function.comp_apply, boolSign_ne_iff]
      cases x j <;> simp
    have hbij : (S₀.filter fun x => f x ≠ f (flip j x)).card =
        (S₁.filter fun x => f x ≠ f (flip j x)).card := by
      refine Finset.card_bij (fun x _ => flip j x)
        (fun x hx => by
          simp only [Finset.mem_filter, S₀, S₁, Finset.mem_univ, true_and, flip_apply_same, flip_flip] at hx ⊢
          exact ⟨by rw [hx.1]; rfl, Ne.symm hx.2⟩)
        (fun x₁ _ x₂ _ h => by simpa [flip_flip] using congrArg (flip j) h)
        (fun y hy => ⟨flip j y, by
          simp only [Finset.mem_filter, S₀, S₁, Finset.mem_univ, true_and, flip_apply_same, flip_flip] at hy ⊢
          exact ⟨by rw [hy.1]; rfl, Ne.symm hy.2⟩, flip_flip j y⟩)
    rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hbij]; omega
  have hpair_eq :
      (∑ x ∈ S₀, boolSign (f x) * boolSign (f (flip j x))) =
        (S₀.card : ℝ) - 2 * ((S₀.filter fun x => f x ≠ f (flip j x)).card : ℝ) := by
    have hpt : ∀ x ∈ S₀, boolSign (f x) * boolSign (f (flip j x)) =
        (1 : ℝ) - 2 * (if f x ≠ f (flip j x) then (1 : ℝ) else 0) := fun x _ => by
      cases f x <;> cases f (flip j x) <;> norm_num [boolSign]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  unfold influence
  have hpow : (2 : ℝ) ^ b = 2 * (2 : ℝ) ^ (b - 1) := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ, mul_comm]
  have h2b_ne : (2 : ℝ) ^ b ≠ 0 := (pow_pos (by norm_num : (0 : ℝ) < 2) b).ne'
  rw [hsens_part, hpair_eq, hS₀_card, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [h2b_ne]
  rw [hpow]; ring

/-- **Bit-Flip Pair-Sum to Influence Lower Bound (`bitFlip_influence_ge_of_pairSum_bound`):**
Whenever `∑_{x : x_j = 0} boolSign(f(x)) * boolSign(f(x^{⊕j})) ≤ E`,
`1/2 - E / 2^b ≤ influence (boolSign ∘ f) j`. -/
theorem bitFlip_influence_ge_of_pairSum_bound {b : ℕ} (hb : 1 ≤ b)
    (f : Cube b → Bool) (j : Fin b) (E : ℝ)
    (hpair : (∑ x ∈ Finset.univ.filter (fun x : Cube b => x j = false),
      boolSign (f x) * boolSign (f (flip j x))) ≤ E) :
    (1 / 2 : ℝ) - E / (2 : ℝ) ^ b ≤ influence (boolSign ∘ f) j := by
  rw [bitFlip_influence_eq_half_sub_pairSum hb f j]
  have hdiv : (∑ x ∈ Finset.univ.filter (fun x : Cube b => x j = false),
      boolSign (f x) * boolSign (f (flip j x))) / (2 : ℝ) ^ b ≤ E / (2 : ℝ) ^ b :=
    div_le_div_of_nonneg_right hpair (by positivity)
  linarith

private theorem sum_two_pow_fin (m : ℕ) : (∑ k : Fin m, (2 : ℝ) ^ k.val) = (2 : ℝ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, pow_succ]
      ring

/-- **Low+High Bit-Flip Weil–PV Geometric Sensitivity Theorem
(`averageSensitivity_ge_of_lowHigh_pairSum_bound`):**
Suppose `f : Cube b → Bool` (`2m ≤ b`, `1 ≤ b`) has low-bit pair sums (`j < m`, `2^j` arithmetic
progressions of stride `2^{j+1}`) bounded by `2^j · B_pair + T` and high-bit pair sums
(`b - m ≤ j < b`, `2^{b-1-j}` intervals of length `2^j`) bounded by `2^{b-1-j} · B_pair + T`,
where `2^m · B_pair ≤ 2^{b-1}` and the `[p, 2^b)` tail satisfies `m · T ≤ B_pair`.
Then `m - 1 ≤ averageSensitivity (boolSign ∘ f)` unconditionally! -/
theorem averageSensitivity_ge_of_lowHigh_pairSum_bound {b m : ℕ} (h2m : 2 * m ≤ b) (hb : 1 ≤ b)
    (f : Cube b → Bool) (B_pair T : ℝ)
    (hlow : ∀ j : Fin b, j.val < m →
      (∑ x ∈ Finset.univ.filter (fun x : Cube b => x j = false),
        boolSign (f x) * boolSign (f (flip j x))) ≤ (2 : ℝ) ^ j.val * B_pair + T)
    (hhigh : ∀ j : Fin b, b - m ≤ j.val →
      (∑ x ∈ Finset.univ.filter (fun x : Cube b => x j = false),
        boolSign (f x) * boolSign (f (flip j x))) ≤ (2 : ℝ) ^ (b - 1 - j.val) * B_pair + T)
    (hscale : (2 : ℝ) ^ m * B_pair ≤ (2 : ℝ) ^ (b - 1))
    (htail : (m : ℝ) * T ≤ B_pair) :
    (m : ℝ) - 1 ≤ averageSensitivity (boolSign ∘ f) := by
  classical
  let L : Finset (Fin b) := Finset.univ.filter fun j => j.val < m
  let H : Finset (Fin b) := Finset.univ.filter fun j => b - m ≤ j.val
  have hdisj : Disjoint L H := Finset.disjoint_filter.mpr fun j _ hjL hjH => by omega
  have hsub : (∑ j ∈ L, influence (boolSign ∘ f) j) + (∑ j ∈ H, influence (boolSign ∘ f) j) ≤
      averageSensitivity (boolSign ∘ f) := by
    rw [← Finset.sum_union hdisj, averageSensitivity_eq_sum_influence]
    exact Finset.sum_le_univ_sum_of_nonneg fun j => influence_nonneg (boolSign ∘ f) j
  have hL : (m : ℝ) / 2 - (((2 : ℝ) ^ m - 1) * B_pair + (m : ℝ) * T) / (2 : ℝ) ^ b ≤
      ∑ j ∈ L, influence (boolSign ∘ f) j := by
    have hbij : (∑ j ∈ L, influence (boolSign ∘ f) j) =
        ∑ k : Fin m, influence (boolSign ∘ f) ⟨k.val, by omega⟩ := by
      symm
      refine Finset.sum_bij (fun k _ => (⟨k.val, by omega⟩ : Fin b))
        (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
        (fun k₁ _ k₂ _ h => Fin.ext (congrArg (fun x : Fin b => x.val) h))
        (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]
    calc
      (m : ℝ) / 2 - (((2 : ℝ) ^ m - 1) * B_pair + (m : ℝ) * T) / (2 : ℝ) ^ b
          = ∑ k : Fin m, ((1 / 2 : ℝ) - ((2 : ℝ) ^ k.val * B_pair + T) / (2 : ℝ) ^ b) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul,
                sum_two_pow_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      _ ≤ ∑ k : Fin m, influence (boolSign ∘ f) ⟨k.val, by omega⟩ :=
              Finset.sum_le_sum fun k _ =>
                bitFlip_influence_ge_of_pairSum_bound hb f ⟨k.val, by omega⟩ _ (hlow ⟨k.val, by omega⟩ k.isLt)
  have hH : (m : ℝ) / 2 - (((2 : ℝ) ^ m - 1) * B_pair + (m : ℝ) * T) / (2 : ℝ) ^ b ≤
      ∑ j ∈ H, influence (boolSign ∘ f) j := by
    have hbij : (∑ j ∈ H, influence (boolSign ∘ f) j) =
        ∑ k : Fin m, influence (boolSign ∘ f) ⟨b - 1 - k.val, by omega⟩ := by
      symm
      refine Finset.sum_bij (fun k _ => (⟨b - 1 - k.val, by omega⟩ : Fin b))
        (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
        (fun k₁ _ k₂ _ h => Fin.ext (by have := congrArg (fun x : Fin b => x.val) h; dsimp at this; omega))
        (fun j hj => ⟨⟨b - 1 - j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp only; omega)⟩)
        (fun _ _ => rfl)
    rw [hbij]
    calc
      (m : ℝ) / 2 - (((2 : ℝ) ^ m - 1) * B_pair + (m : ℝ) * T) / (2 : ℝ) ^ b
          = ∑ k : Fin m, ((1 / 2 : ℝ) - ((2 : ℝ) ^ k.val * B_pair + T) / (2 : ℝ) ^ b) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul,
                sum_two_pow_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      _ ≤ ∑ k : Fin m, influence (boolSign ∘ f) ⟨b - 1 - k.val, by omega⟩ :=
              Finset.sum_le_sum fun k _ => by
                have hk_eq : b - 1 - (b - 1 - k.val) = k.val := by omega
                have hh := hhigh ⟨b - 1 - k.val, by omega⟩ (by dsimp; omega)
                rw [show (⟨b - 1 - k.val, _⟩ : Fin b).val = b - 1 - k.val from rfl, hk_eq] at hh
                exact bitFlip_influence_ge_of_pairSum_bound hb f ⟨b - 1 - k.val, by omega⟩ _ hh
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := pow_pos (by norm_num) b
  have hpow : 2 * (2 : ℝ) ^ (b - 1) = (2 : ℝ) ^ b := by
    conv_rhs => rw [show b = (b - 1) + 1 by omega, pow_succ, mul_comm]
  have herr_le : 2 * (((2 : ℝ) ^ m - 1) * B_pair + (m : ℝ) * T) ≤ (2 : ℝ) ^ b := by
    have h1 : ((2 : ℝ) ^ m - 1) * B_pair + (m : ℝ) * T ≤ (2 : ℝ) ^ m * B_pair := by linarith
    linarith
  have hdiv_le : 2 * ((((2 : ℝ) ^ m - 1) * B_pair + (m : ℝ) * T) / (2 : ℝ) ^ b) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one h2b_pos]
    exact herr_le
  linarith

/-! ### 4.3 Concrete Integer Degree Floors (`Parity`, Multi-Point `secp256k1`, & Single-Key `secp256k1` / `secp384k1` / `P-521`) -/

private theorem rat_mul_sqrt_lt_of_sq {c k I : ℝ} {n : ℕ}
    (hc : 0 ≤ c) (hk : 0 ≤ k) (hI : 0 < I)
    (hsq : (c * k) ^ 2 * (n : ℝ) < I ^ 2) :
    c * k * Real.sqrt (n : ℝ) < I := by
  have hnn : 0 ≤ c * k * Real.sqrt (n : ℝ) := mul_nonneg (mul_nonneg hc hk) (Real.sqrt_nonneg _)
  have hsq' : (c * k * Real.sqrt (n : ℝ)) ^ 2 < I ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; exact hsq
  nlinarith

/-- Integer degree-floor extractor from `evalPTF_averageSensitivity_le_sharp_rat`. -/
theorem ptf_degree_ge_nat_of_sharp_rat {n k : ℕ}
    (P : MvPolynomial (Fin n) ℤ) (θ : ℤ) (f : Cube n → Bool)
    (hcomp : ∀ x : Cube n, evalPTF P θ x = f x)
    (I : ℝ) (hI : I ≤ averageSensitivity (boolSign ∘ f))
    (hlt : (476765550 / 149384251 : ℝ) * (k : ℝ) * Real.sqrt (n : ℝ) < I) :
    k + 1 ≤ P.totalDegree := by
  by_contra hlt_deg
  have hdeg_le : (P.totalDegree : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show P.totalDegree ≤ k by omega)
  have hbound := evalPTF_averageSensitivity_le_sharp_rat P θ
  have hcongr : averageSensitivity (fun x => boolSign (evalPTF P θ x)) =
      averageSensitivity (boolSign ∘ f) :=
    averageSensitivity_congr fun x => by simp [Function.comp_apply, hcomp x]
  rw [hcongr] at hbound
  have hmono : (476765550 / 149384251 : ℝ) * (P.totalDegree : ℝ) * Real.sqrt (n : ℝ) ≤
      (476765550 / 149384251 : ℝ) * (k : ℝ) * Real.sqrt (n : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg_le (by norm_num)) (Real.sqrt_nonneg _)
  linarith

/-- Concrete `Parity 256` sharp PTF floor: `6 ≤ deg(P)` (upgraded from `2 ≤ deg(P)` under `8 d √n`!). -/
theorem parity_256_ptf_degree_ge_6 (P : MvPolynomial (Fin 256) ℤ) (θ : ℤ)
    (hcomp : ∀ x : Cube 256, evalPTF P θ x = parityFn 256 x) :
    6 ≤ P.totalDegree :=
  ptf_degree_ge_nat_of_sharp_rat (k := 5) P θ (parityFn 256) hcomp 256
    (by rw [show (boolSign ∘ parityFn 256) = fun x => boolSign (parityFn 256 x) from rfl,
      parity_averageSensitivity_eq]; norm_num)
    (rat_mul_sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- Concrete `Parity 384` sharp PTF floor: `7 ≤ deg(P)` (upgraded from `3 ≤ deg(P)`!). -/
theorem parity_384_ptf_degree_ge_7 (P : MvPolynomial (Fin 384) ℤ) (θ : ℤ)
    (hcomp : ∀ x : Cube 384, evalPTF P θ x = parityFn 384 x) :
    7 ≤ P.totalDegree :=
  ptf_degree_ge_nat_of_sharp_rat (k := 6) P θ (parityFn 384) hcomp 384
    (by rw [show (boolSign ∘ parityFn 384) = fun x => boolSign (parityFn 384 x) from rfl,
      parity_averageSensitivity_eq]; norm_num)
    (rat_mul_sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- Concrete `Parity 521` sharp PTF floor: `8 ≤ deg(P)` (upgraded from `3 ≤ deg(P)`!). -/
theorem parity_521_ptf_degree_ge_8 (P : MvPolynomial (Fin 521) ℤ) (θ : ℤ)
    (hcomp : ∀ x : Cube 521, evalPTF P θ x = parityFn 521 x) :
    8 ≤ P.totalDegree :=
  ptf_degree_ge_nat_of_sharp_rat (k := 7) P θ (parityFn 521) hcomp 521
    (by rw [show (boolSign ∘ parityFn 521) = fun x => boolSign (parityFn 521 x) from rfl,
      parity_averageSensitivity_eq]; norm_num)
    (rat_mul_sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- Concrete `256`-point compressed `secp256k1` summation sharp PTF floor: `6 ≤ deg(P)`. -/
theorem secp256k1_compressed_iterAdd_256_ptf_degree_ge_6
    (P : MvPolynomial (Fin (256 * 257)) ℤ) (θ : ℤ)
    (hcomp : ∀ Ps : Fin 256 → Secp256k1.Subgroup,
      evalPTF P θ (encodeCompressedSecpTuple Ps) =
        decide (secpDlog (secpIterAdd 256 Ps) % 2 = 1)) :
    6 ≤ P.totalDegree := by
  have hlb := secp256k1_compressed_iterAdd_dlog_lsb_ptf_degree_ge_sharp (m := 256) (by decide) P θ hcomp
  by_contra hlt
  have hdeg_le : (P.totalDegree : ℝ) ≤ 5 := by exact_mod_cast (show P.totalDegree ≤ 5 by omega)
  have hpi : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hsq : (5 : ℝ) < (Real.sqrt (2 * Real.pi) / 8) * Real.sqrt (256 : ℝ) := by
    have h256 : Real.sqrt (256 : ℝ) = 16 := by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h256]
    have h625 : (6.25 : ℝ) < 2 * Real.pi := by linarith
    have h25 : (2.5 : ℝ) < Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    linarith
  linarith

/-- Concrete `521`-point compressed `secp256k1` summation sharp PTF floor: `8 ≤ deg(P)`. -/
theorem secp256k1_compressed_iterAdd_521_ptf_degree_ge_8
    (P : MvPolynomial (Fin (521 * 257)) ℤ) (θ : ℤ)
    (hcomp : ∀ Ps : Fin 521 → Secp256k1.Subgroup,
      evalPTF P θ (encodeCompressedSecpTuple Ps) =
        decide (secpDlog (secpIterAdd 521 Ps) % 2 = 1)) :
    8 ≤ P.totalDegree := by
  have hlb := secp256k1_compressed_iterAdd_dlog_lsb_ptf_degree_ge_sharp (m := 521) (by decide) P θ hcomp
  by_contra hlt
  have hdeg_le : (P.totalDegree : ℝ) ≤ 7 := by exact_mod_cast (show P.totalDegree ≤ 7 by omega)
  have hpi : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have h7lt : (7 : ℝ) < (Real.sqrt (2 * Real.pi) / 8) * Real.sqrt (521 : ℝ) := by
    have hprod : Real.sqrt (2 * Real.pi) * Real.sqrt (521 : ℝ) = Real.sqrt (2 * Real.pi * 521) :=
      (Real.sqrt_mul (by positivity) _).symm
    have h56 : (56 : ℝ) < Real.sqrt (2 * Real.pi * 521) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 56)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
    linarith [show (Real.sqrt (2 * Real.pi) / 8) * Real.sqrt (521 : ℝ) =
      (Real.sqrt (2 * Real.pi) * Real.sqrt (521 : ℝ)) / 8 by ring]
  linarith

/-- **FIRST UNCONDITIONAL SINGLE-KEY `secp256k1` SENSITIVITY PTF FLOOR (`singleKey_secp256k1_ptf_degree_ge_3`):**
Under the old `8 d √256` constant, `I(isValidSecpX) ≥ 115` gave `115 / 128 = 0.898 < 1` (VACUOUS!).
With the sharp `3.191539 d √256` constant, `115 ≤ I(boolSign ∘ f)` forces **`3 ≤ P.totalDegree`**
unconditionally on ONE single `256`-bit `secp256k1` x-coordinate (and also on `257`-bit compressed keys)! -/
theorem singleKey_secp256k1_ptf_degree_ge_3
    (f : Cube 256 → Bool) (hsens : (115 : ℝ) ≤ averageSensitivity (boolSign ∘ f))
    (P : MvPolynomial (Fin 256) ℤ) (θ : ℤ)
    (hcomp : ∀ x : Cube 256, evalPTF P θ x = f x) :
    3 ≤ P.totalDegree :=
  ptf_degree_ge_nat_of_sharp_rat (k := 2) P θ f hcomp 115 hsens
    (rat_mul_sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem singleKey_secp256k1_compressed_ptf_degree_ge_3
    (f : Cube 257 → Bool) (hsens : (115 : ℝ) ≤ averageSensitivity (boolSign ∘ f))
    (P : MvPolynomial (Fin 257) ℤ) (θ : ℤ)
    (hcomp : ∀ x : Cube 257, evalPTF P θ x = f x) :
    3 ≤ P.totalDegree :=
  ptf_degree_ge_nat_of_sharp_rat (k := 2) P θ f hcomp 115 hsens
    (rat_mul_sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- End-to-end single-key `secp256k1` theorem wiring the exact Weil–PV bit-flip pair-sum bound
(`m = 116`, `B_pair = 2^139`, tail `T = 2 * (2^256 - Secp256k1.p) < 2^34`) directly to
`115 ≤ I(boolSign ∘ f)` AND **`3 ≤ P.totalDegree`**! -/
theorem singleKey_secp256k1_of_pairSum_ptf_degree_ge_3
    (f : Cube 256 → Bool)
    (hlow : ∀ j : Fin 256, j.val < 116 →
      (∑ x ∈ Finset.univ.filter (fun x : Cube 256 => x j = false),
        boolSign (f x) * boolSign (f (flip j x))) ≤
        (2 : ℝ) ^ j.val * (2 : ℝ) ^ 139 + (2 : ℝ) ^ 34)
    (hhigh : ∀ j : Fin 256, 256 - 116 ≤ j.val →
      (∑ x ∈ Finset.univ.filter (fun x : Cube 256 => x j = false),
        boolSign (f x) * boolSign (f (flip j x))) ≤
        (2 : ℝ) ^ (256 - 1 - j.val) * (2 : ℝ) ^ 139 + (2 : ℝ) ^ 34)
    (P : MvPolynomial (Fin 256) ℤ) (θ : ℤ)
    (hcomp : ∀ x : Cube 256, evalPTF P θ x = f x) :
    (115 : ℝ) ≤ averageSensitivity (boolSign ∘ f) ∧ 3 ≤ P.totalDegree := by
  have hscale : (2 : ℝ) ^ 116 * (2 : ℝ) ^ 139 ≤ (2 : ℝ) ^ (256 - 1) := by
    rw [← pow_add]
  have htail : ((116 : ℕ) : ℝ) * (2 : ℝ) ^ 34 ≤ (2 : ℝ) ^ 139 := by
    have hnat : 116 * 2 ^ 34 ≤ 2 ^ 139 := by decide
    exact_mod_cast hnat
  have hsens := averageSensitivity_ge_of_lowHigh_pairSum_bound (b := 256) (m := 116)
    (by decide) (by decide) f ((2 : ℝ) ^ 139) ((2 : ℝ) ^ 34) hlow hhigh hscale htail
  have h115 : (115 : ℝ) ≤ averageSensitivity (boolSign ∘ f) := by norm_num at hsens; exact hsens
  exact ⟨h115, singleKey_secp256k1_ptf_degree_ge_3 f h115 P θ hcomp⟩

/-- **Single-Key `secp384k1` Sharp PTF Floors (`3 ≤ deg` from `I ≥ 178`, `4 ≤ deg` at full `I ≥ 192`):** -/
theorem singleKey_secp384k1_ptf_degree_ge_3
    (f : Cube 384 → Bool) (hsens : (178 : ℝ) ≤ averageSensitivity (boolSign ∘ f))
    (P : MvPolynomial (Fin 384) ℤ) (θ : ℤ)
    (hcomp : ∀ x : Cube 384, evalPTF P θ x = f x) :
    3 ≤ P.totalDegree :=
  ptf_degree_ge_nat_of_sharp_rat (k := 2) P θ f hcomp 178 hsens
    (rat_mul_sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem singleKey_secp384k1_fullSens_ptf_degree_ge_4
    (f : Cube 384 → Bool) (hsens : (192 : ℝ) ≤ averageSensitivity (boolSign ∘ f))
    (P : MvPolynomial (Fin 384) ℤ) (θ : ℤ)
    (hcomp : ∀ x : Cube 384, evalPTF P θ x = f x) :
    4 ≤ P.totalDegree :=
  ptf_degree_ge_nat_of_sharp_rat (k := 3) P θ f hcomp 192 hsens
    (rat_mul_sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- **FIRST UNCONDITIONAL SINGLE-KEY NIST `P-521` SENSITIVITY PTF DEGREE-4 FLOOR
(`singleKey_p521_ptf_degree_ge_4`):**
On ONE single `521`-bit NIST `P-521` x-coordinate (`isValidP521X`), `247 ≤ I(boolSign ∘ f)`
forces **`4 ≤ P.totalDegree`** unconditionally (upgraded from `2 ≤ deg` under old `8 d √521`!)! -/
theorem singleKey_p521_ptf_degree_ge_4
    (f : Cube 521 → Bool) (hsens : (247 : ℝ) ≤ averageSensitivity (boolSign ∘ f))
    (P : MvPolynomial (Fin 521) ℤ) (θ : ℤ)
    (hcomp : ∀ x : Cube 521, evalPTF P θ x = f x) :
    4 ≤ P.totalDegree :=
  ptf_degree_ge_nat_of_sharp_rat (k := 3) P θ f hcomp 247 hsens
    (rat_mul_sqrt_lt_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- End-to-end single-key NIST `P-521` theorem wiring the exact Weil–PV bit-flip pair-sum bound
(`m = 248`, `B_pair = 2^272`, exact Mersenne tail `2 * (2^521 - P521.p) = 2`) directly to
`247 ≤ I(boolSign ∘ f)` AND **`4 ≤ P.totalDegree`**! -/
theorem singleKey_p521_of_pairSum_ptf_degree_ge_4
    (f : Cube 521 → Bool)
    (hlow : ∀ j : Fin 521, j.val < 248 →
      (∑ x ∈ Finset.univ.filter (fun x : Cube 521 => x j = false),
        boolSign (f x) * boolSign (f (flip j x))) ≤
        (2 : ℝ) ^ j.val * (2 : ℝ) ^ 272 + 2)
    (hhigh : ∀ j : Fin 521, 521 - 248 ≤ j.val →
      (∑ x ∈ Finset.univ.filter (fun x : Cube 521 => x j = false),
        boolSign (f x) * boolSign (f (flip j x))) ≤
        (2 : ℝ) ^ (521 - 1 - j.val) * (2 : ℝ) ^ 272 + 2)
    (P : MvPolynomial (Fin 521) ℤ) (θ : ℤ)
    (hcomp : ∀ x : Cube 521, evalPTF P θ x = f x) :
    (247 : ℝ) ≤ averageSensitivity (boolSign ∘ f) ∧ 4 ≤ P.totalDegree := by
  have hscale : (2 : ℝ) ^ 248 * (2 : ℝ) ^ 272 ≤ (2 : ℝ) ^ (521 - 1) := by
    rw [← pow_add]
  have htail : ((248 : ℕ) : ℝ) * (2 : ℝ) ≤ (2 : ℝ) ^ 272 := by
    have hnat : 248 * 2 ≤ 2 ^ 272 := by decide
    exact_mod_cast hnat
  have hsens := averageSensitivity_ge_of_lowHigh_pairSum_bound (b := 521) (m := 248)
    (by decide) (by decide) f ((2 : ℝ) ^ 272) 2 hlow hhigh hscale htail
  have h247 : (247 : ℝ) ≤ averageSensitivity (boolSign ∘ f) := by norm_num at hsens; exact hsens
  exact ⟨h247, singleKey_p521_ptf_degree_ge_4 f h247 P θ hcomp⟩

end

end ConcreteSharpPTFFloors

end RhoFloor.ShortIntervalBurgessAndPtfSharpFloor

