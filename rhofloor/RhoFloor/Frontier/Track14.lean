module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic

/-!
# Track 14 Frontier Formalization: Exact Symplectic Sheet-Cover Tightness & Multilinear (`k`-Tensor) Adaptive Surjectivity

Self-contained, zero-`sorry`, zero-custom-`axiom`, zero-`native_decide` Lean 4 formalization:

- **Section 0:** Nontrivial additive characters on every finite field `𝔽_q`, exact quadratic
  Gauss-sum squaring bound, bilinear polar-rank `2 * rank(M)`, and subspace polar-rank drop.
- **Section 1 (`[ADVANCE 1]`):** Exact hyperbolic affine-sheet dimension thresholds for
  `Q_b(x, y) = x · y` over EVERY finite field `𝔽_q` (even & odd `q`):
  - Avoiding `t ≠ 0`: exact maximum dimension `b` (matching upper + lower bounds).
  - Avoiding `0`: exact maximum dimension `b - 1` (via totally singular orthogonal-slice
    character counting, matching upper + lower bounds).
- **Section 2 (`[ADVANCE 2]`):** Exact binary (`𝔽₂`) affine sheet-cover tightness for `Q_b`:
  - `Q_b⁻¹(1)`: exact cover number `2^b - 1` for EVERY `b ≥ 1` (recovering Cohen–Shinkar 2014,
    Theorem 1.5, for one-sided `DNF_⊕(IP_b)`).
  - `Q_b⁻¹(0)`: lower bound `2^{b-1} + 1` for EVERY `b ≥ 1`, pairwise non-disjointness of
    all `b`-dimensional sheets, and exact Kerdock-spread construction of size `2^{b-1} + 1`
    for EVERY even `b = 2k ≥ 2` (following Kantor 1982 / Calderbank–Cameron–Kantor–Seidel 1997).
  - Full cube `𝔽₂^{2b}`: exact two-sided monochromatic affine-cover number `3 · 2^{b-1}` for
    all even `b = 2k ≥ 2`, vs. exact disjoint affine-partition / parity-decision-tree leaf
    complexity `2^{b+1} - 1` for EVERY `b ≥ 1` — giving exact ratio `(2^{b+1} - 1) / (3 · 2^{b-1})
    = 4/3 - 1 / (3 · 2^{b-1})` (asymptotic `4/3` separation between two-sided monochromatic
    covers and disjoint partitions, and asymptotic `2` separation vs. one-sided `DNF_⊕`).
- **Section 3 (`[ADVANCE 3]`):** Multi-output symplectic Gauss-sum bounds, sharp arbitrary-field
  matrix multiplication `b - m + 1`, & exact `⊕`-DT leaf complexity (motivated by `Res(⊕)`):
  - Pencil-rank-`ρ` bilinear maps `𝔽_q^b × 𝔽_q^b → 𝔽_q^m`: `codim(W) ≥ ρ - m + 1`,
    cover size `≥ q^{ρ - m + 1}`, with exact matching tightness witnesses for `m = 1` (all `q`)
    and `m = 2` (all `ρ ≥ 2` over `𝔽₂`).
  - Matrix multiplication `X * Yᵀ`: both the finite-field rank-stratified Gauss-sum bound
    `codim(W) ≥ b - 2m` (`cover ≥ q^{b - 2m}`) AND the sharp arbitrary-field linear-algebraic
    bound `codim(W) ≥ b - m + 1` (`cover ≥ q^{b - m + 1}` for all `1 ≤ m ≤ b`, suggested by
    Astra-6.3), matching `m = 1` (`b`) and the `m = 2, b = 2` adjugate hyperplane wall (`1`) on the nose!
  - Exact parity-decision-tree (`⊕`-DT) leaf complexity `= 2^{b+1} - 1` for `Q_b` (both lower
    bound via `≤ leafCount` induced disjoint partition AND matching explicit `ParityDT` witness).
- **Section 4 (`[ADVANCE 4]` & `[ADVANCE 5]`):** Multilinear (`k`-Tensor) Sharp Adaptive
  Surjectivity & Exact Slice-Rank Characterization:
  - Sharp `k`-linear diagonal surjectivity at `b ≥ 1 + kr` (and sharpness wall at `b = kr`).
  - Zero-slack `(1, m, m)` trilinear-to-bilinear lifting reduction `b ≥ m + 3r → b' ≥ m + 2r`
    (assuming a projected bilinear solution, supplied separately by Track 10; wall at `m + 3r - 1`).
  - Exact iff characterization of single-output trilinear affine surjectivity via balanced
    slice decompositions (building on Sawin–Tao 2016, Lemma 1(iv)), plus the **3-Tensor
    Flattening-Rank Wall** (all 3 flattening ranks `= b` arbitrarily large, yet slice rank `≤ 3`
    and killed by codim `1`).
- **Section 5 (`[WALLS]`):** Universal `k`-linear orthogonality bound `∑ dim W_p ≤ (k - 1) b`
  (sharp; cf. Tao 2016 diagonal slice-rank lemma), `(m, m, m)` zero-target failure walls
  (`m = 3, r = 1, b = 3` over `𝔽₂` & `q^b - 1` over `𝔽_q`), and the strict 3-level ordered-mode
  adaptivity hierarchy (`Adaptive ≻ 1-Fixed ≻ 2-Fixed`) for `k = 3`.
-/

@[expose] public section

namespace RhoFloor.Frontier.Track14

open scoped BigOperators
open Module Submodule

/-! ## Section 0: Additive Characters, Quadratic Gauss-Sum Bound & Polar-Rank Drop -/

section CharactersAndGauss

/-- A nontrivial additive character `ψ : K → ℂ` on a finite field `K`. -/
structure NontrivialAddChar (K : Type*) [Field K] [Fintype K] where
  toFun : K → ℂ
  map_zero : toFun 0 = 1
  map_add : ∀ x y : K, toFun (x + y) = toFun x * toFun y
  conj_eq_neg : ∀ x : K, starRingEnd ℂ (toFun x) = toFun (-x)
  norm_eq_one : ∀ x : K, ‖toFun x‖ = 1
  map_one_ne_one : toFun 1 ≠ 1

/-- Every finite field `K` admits a nontrivial additive character `K → ℂ`. -/
lemma exists_nontrivialAddChar (K : Type*) [Field K] [Fintype K] :
    Nonempty (NontrivialAddChar K) := by
  classical
  let p : ℕ := ringChar K
  have hp_ne : p ≠ 0 := CharP.ringChar_ne_zero_of_finite K
  have hp_prime : Nat.Prime p := (CharP.char_is_prime_or_zero K p).resolve_right hp_ne
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have : CharP K p := ringChar.charP K
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  -- Construct a `ZMod p`-linear functional `φ : K →ₗ[ZMod p] ZMod p` with `φ 1 = 1`.
  let ι : (ZMod p) →ₗ[ZMod p] K := Algebra.linearMap (ZMod p) K
  have hι_inj : Function.Injective ι := RingHom.injective (algebraMap (ZMod p) K)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective ι (LinearMap.ker_eq_bot.mpr hι_inj)
  have hφ1 : φ 1 = 1 := by
    have h := LinearMap.congr_fun hφ (1 : ZMod p)
    simpa [ι] using h
  let f : K → ℂ := fun x =>
    Complex.exp (↑(2 * Real.pi * ((φ x).val : ℝ) / (p : ℝ)) * Complex.I)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp_neR : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hf_add : ∀ x y : K, f (x + y) = f x * f y := by
    intro x y
    simp only [f, ← Complex.exp_add, map_add]
    have hval : (((φ x + φ y).val : ℕ) : ℝ) +
        ((((φ x).val + (φ y).val) / p : ℕ) : ℝ) * (p : ℝ) =
        ((φ x).val : ℝ) + ((φ y).val : ℝ) := by
      have hmod : (φ x + φ y).val = ((φ x).val + (φ y).val) % p := ZMod.val_add (φ x) (φ y)
      have hdiv := Nat.mod_add_div ((φ x).val + (φ y).val) p
      rw [← hmod] at hdiv
      have hcast : (((φ x + φ y).val + p * (((φ x).val + (φ y).val) / p) : ℕ) : ℝ) =
          (((φ x).val + (φ y).val : ℕ) : ℝ) := by exact_mod_cast hdiv
      push_cast at hcast
      linarith
    set q : ℕ := ((φ x).val + (φ y).val) / p
    have hdiff : (↑(2 * Real.pi * ((φ x).val : ℝ) / (p : ℝ)) * Complex.I +
        ↑(2 * Real.pi * ((φ y).val : ℝ) / (p : ℝ)) * Complex.I) =
        ↑(2 * Real.pi * ((φ x + φ y).val : ℝ) / (p : ℝ)) * Complex.I +
        (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      have hre : 2 * Real.pi * ((φ x).val : ℝ) / (p : ℝ) +
          2 * Real.pi * ((φ y).val : ℝ) / (p : ℝ) =
          2 * Real.pi * ((φ x + φ y).val : ℝ) / (p : ℝ) + (q : ℝ) * (2 * Real.pi) := by
        field_simp [hp_neR]
        nlinarith [hval]
      have hcast : ((2 * Real.pi * ((φ x).val : ℝ) / (p : ℝ) +
          2 * Real.pi * ((φ y).val : ℝ) / (p : ℝ) : ℝ) : ℂ) =
          ((2 * Real.pi * ((φ x + φ y).val : ℝ) / (p : ℝ) + (q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) :=
        congrArg Complex.ofReal hre
      push_cast at hcast ⊢
      linear_combination hcast * Complex.I
    rw [hdiff, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  have hf_zero : f 0 = 1 := by
    simp [f]
  have hf_conj : ∀ x : K, starRingEnd ℂ (f x) = f (-x) := by
    intro x
    have h1 : f x * f (-x) = 1 := by
      rw [← hf_add, add_neg_cancel, hf_zero]
    have h2 : f x * starRingEnd ℂ (f x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      simp
    have hne : f x ≠ 0 := Complex.exp_ne_zero _
    exact mul_left_cancel₀ hne (h2.trans h1.symm)
  have hf_one : f 1 ≠ 1 := by
    intro h1
    rw [show f 1 = Complex.exp (↑(2 * Real.pi * ((1 : ZMod p).val : ℝ) / (p : ℝ)) * Complex.I)
      by simp [f, hφ1]] at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hval1 : (1 : ZMod p).val = 1 := ZMod.val_one p
    rw [hval1] at hn
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hdiv : ((1 : ℂ) / (p : ℂ)) * (2 * ↑Real.pi * Complex.I) =
        (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast at hn
      linear_combination hn
    have heqC : (1 : ℂ) / (p : ℂ) = (n : ℂ) := mul_right_cancel₀ h2piI hdiv
    have heqR : (1 : ℝ) / (p : ℝ) = (n : ℝ) := by
      have := congrArg Complex.re heqC
      simpa using this
    have hmul : (n : ℝ) * (p : ℝ) = 1 := by
      field_simp [hp_neR] at heqR
      linarith
    have hmulZ : n * (p : ℤ) = 1 := by exact_mod_cast hmul
    have hlt1 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp_prime.two_le
    have hle : (p : ℤ).natAbs ∣ (1 : ℤ).natAbs := by
      have hd : (p : ℤ) ∣ 1 := ⟨n, by linarith⟩
      exact Int.natAbs_dvd_natAbs.mpr hd
    simp only [Int.natAbs_natCast, Int.natAbs_one, Nat.dvd_one] at hle
    exact hp_prime.ne_one hle
  exact ⟨{
    toFun := f
    map_zero := hf_zero
    map_add := hf_add
    conj_eq_neg := hf_conj
    norm_eq_one := fun x => Complex.norm_exp_ofReal_mul_I _
    map_one_ne_one := hf_one
  }⟩

namespace NontrivialAddChar

variable {K : Type*} [Field K] [Fintype K] (χ : NontrivialAddChar K)

lemma map_neg (x : K) : χ.toFun (-x) = (χ.toFun x)⁻¹ := by
  have h : χ.toFun x * χ.toFun (-x) = 1 := by rw [← χ.map_add, add_neg_cancel, χ.map_zero]
  exact eq_inv_of_mul_eq_one_right h

lemma map_sub (x y : K) : χ.toFun (x - y) = χ.toFun x * starRingEnd ℂ (χ.toFun y) := by
  rw [sub_eq_add_neg, χ.map_add, χ.conj_eq_neg]

/-- Orthogonality of a nontrivial additive character composed with a `K`-linear functional. -/
lemma sum_linear_eq_zero {W : Type*} [AddCommGroup W] [Module K W] [Fintype W]
    (L : W →ₗ[K] K) (hL : L ≠ 0) :
    ∑ w : W, χ.toFun (L w) = 0 := by
  have hex : ∃ w₀ : W, L w₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hL (LinearMap.ext h)
  obtain ⟨w₀, hw₀⟩ := hex
  let w₁ : W := (L w₀)⁻¹ • w₀
  have hw₁ : L w₁ = 1 := by simp [w₁, inv_mul_cancel₀ hw₀]
  have hshift : χ.toFun 1 * ∑ w : W, χ.toFun (L w) = ∑ w : W, χ.toFun (L w) := by
    rw [Finset.mul_sum]
    calc ∑ w : W, χ.toFun 1 * χ.toFun (L w)
        = ∑ w : W, χ.toFun (L (w₁ + w)) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [L.map_add, hw₁, χ.map_add]
      _ = ∑ w : W, χ.toFun (L w) :=
            Fintype.sum_equiv (Equiv.addLeft w₁) _ _ (fun _ => rfl)
  have hsub : (χ.toFun 1 - 1) * ∑ w : W, χ.toFun (L w) = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr χ.map_one_ne_one)

/-- Character sum over `K` itself vanishes: `∑ a : K, χ(a) = 0`. -/
lemma sum_univ_eq_zero : ∑ a : K, χ.toFun a = 0 := by
  simpa using χ.sum_linear_eq_zero (LinearMap.id : K →ₗ[K] K) (by
    intro h; exact one_ne_zero (LinearMap.congr_fun h (1 : K)))

/-- Indicator identity for `v = 0` in `Fin m → K`:
`∑ λ : Fin m → K, χ(λ · v) = if v = 0 then |K|^m else 0`. -/
lemma sum_dotProduct_eq_ite [DecidableEq K] {m : ℕ} (v : Fin m → K) :
    ∑ lam : Fin m → K, χ.toFun (dotProduct lam v) =
      if v = 0 then ((Fintype.card K ^ m : ℕ) : ℂ) else 0 := by
  let L : (Fin m → K) →ₗ[K] K :=
    { toFun := fun lam => dotProduct lam v
      map_add' := fun l₁ l₂ => add_dotProduct l₁ l₂ v
      map_smul' := fun c l => smul_dotProduct c l v }
  by_cases hv : v = 0
  · subst hv
    simp [χ.map_zero, Fintype.card_pi]
  · simp only [hv, ↓reduceIte]
    have hL : L ≠ 0 := by
      intro h0
      apply hv
      ext i
      have hi := LinearMap.congr_fun h0 (Pi.single i 1)
      simpa [L, single_dotProduct] using hi
    exact χ.sum_linear_eq_zero L hL

/-- Exact indicator sum over `K`: `∑ a : K, χ(a * x) = if x = 0 then |K| else 0`. -/
lemma sum_mul_eq_ite [DecidableEq K] (x : K) :
    ∑ a : K, χ.toFun (a * x) = if x = 0 then (Fintype.card K : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx; simp [χ.map_zero]
  · simp only [hx, ↓reduceIte]
    let L : K →ₗ[K] K :=
      { toFun := fun a => a * x
        map_add' := fun a b => add_mul a b x
        map_smul' := fun c a => by simp [smul_eq_mul, mul_assoc] }
    have hL : L ≠ 0 := by
      intro h0
      have h1 := LinearMap.congr_fun h0 1
      exact hx (by simpa [L] using h1)
    exact χ.sum_linear_eq_zero L hL

/-- **Core Quadratic Gauss-Sum Squaring Bound (every finite field `𝔽_q`, even & odd `q`!):**
If `q : W → K` has polar bilinear form `ω : W →ₗ[K] W →ₗ[K] K` satisfying
`q (w + u) - q w = q u - q 0 + ω u w`, then
`‖∑ w : W, χ (q w)‖ ^ 2 ≤ |W| * |K| ^ (finrank K (ker ω))`. -/
theorem quad_gauss_sum_sq_le
    {W : Type*} [AddCommGroup W] [Module K W] [Fintype W]
    (q : W → K) (ω : W →ₗ[K] W →ₗ[K] K)
    (hpolar : ∀ u w : W, q (w + u) - q w = q u - q 0 + ω u w) :
    ‖∑ w : W, χ.toFun (q w)‖ ^ 2 ≤
      (Fintype.card W : ℝ) * ((Fintype.card K : ℝ) ^ finrank K (LinearMap.ker ω)) := by
  classical
  set S : ℂ := ∑ w : W, χ.toFun (q w)
  have hsq : (‖S‖ ^ 2 : ℂ) = S * starRingEnd ℂ S := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hprod : S * starRingEnd ℂ S =
      ∑ u : W, χ.toFun (q u - q 0) * ∑ w : W, χ.toFun (ω u w) := by
    have h1 : S * starRingEnd ℂ S =
        ∑ w₁ : W, ∑ w₂ : W, χ.toFun (q w₁) * starRingEnd ℂ (χ.toFun (q w₂)) := by
      simp only [S, map_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w₁ _ => Finset.mul_sum _ _ _
    rw [h1]
    calc ∑ w₁ : W, ∑ w₂ : W, χ.toFun (q w₁) * starRingEnd ℂ (χ.toFun (q w₂))
        = ∑ w₂ : W, ∑ w₁ : W, χ.toFun (q w₁) * starRingEnd ℂ (χ.toFun (q w₂)) :=
            Finset.sum_comm
      _ = ∑ w₂ : W, ∑ u : W, χ.toFun (q (w₂ + u)) * starRingEnd ℂ (χ.toFun (q w₂)) := by
            refine Finset.sum_congr rfl fun w₂ _ => ?_
            exact (Fintype.sum_equiv (Equiv.addLeft w₂) _ _ (fun _ => rfl)).symm
      _ = ∑ u : W, ∑ w₂ : W, χ.toFun (q u - q 0) * χ.toFun (ω u w₂) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w₂ _ => ?_
            rw [← χ.map_sub, hpolar u w₂, χ.map_add]
      _ = ∑ u : W, χ.toFun (q u - q 0) * ∑ w₂ : W, χ.toFun (ω u w₂) := by
            refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  have hinner : ∀ u : W,
      ∑ w : W, χ.toFun (ω u w) = if u ∈ LinearMap.ker ω then (Fintype.card W : ℂ) else 0 := by
    intro u
    by_cases hu : u ∈ LinearMap.ker ω
    · simp only [hu, ↓reduceIte]
      have h0 : ω u = 0 := hu
      simp [h0, χ.map_zero]
    · simp only [hu, ↓reduceIte]
      exact χ.sum_linear_eq_zero (ω u) hu
  have hfilt : S * starRingEnd ℂ S =
      (Fintype.card W : ℂ) * ∑ u ∈ Finset.univ.filter (fun u : W => u ∈ LinearMap.ker ω),
        χ.toFun (q u - q 0) := by
    rw [hprod]
    simp_rw [hinner]
    rw [Finset.mul_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  have hnorm : ‖S‖ ^ 2 = ‖S * starRingEnd ℂ S‖ := by
    rw [← hsq]
    have hnn : (0 : ℝ) ≤ ‖S‖ ^ 2 := sq_nonneg _
    rw [show (‖S‖ ^ 2 : ℂ) = ((‖S‖ ^ 2 : ℝ) : ℂ) by norm_cast, Complex.norm_real,
      Real.norm_of_nonneg hnn]
  rw [hnorm, hfilt, norm_mul, Complex.norm_natCast]
  have hcard_ker : (Finset.univ.filter (fun u : W => u ∈ LinearMap.ker ω)).card =
      Fintype.card K ^ finrank K (LinearMap.ker ω) := by
    rw [← Fintype.card_subtype (fun u : W => u ∈ LinearMap.ker ω)]
    exact Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker ω)
  have htri : ‖∑ u ∈ Finset.univ.filter (fun u : W => u ∈ LinearMap.ker ω),
      χ.toFun (q u - q 0)‖ ≤ ((Fintype.card K : ℝ) ^ finrank K (LinearMap.ker ω)) := by
    calc ‖∑ u ∈ Finset.univ.filter (fun u : W => u ∈ LinearMap.ker ω), χ.toFun (q u - q 0)‖
        ≤ ∑ u ∈ Finset.univ.filter (fun u : W => u ∈ LinearMap.ker ω), ‖χ.toFun (q u - q 0)‖ :=
          norm_sum_le _ _
      _ = ∑ _u ∈ Finset.univ.filter (fun u : W => u ∈ LinearMap.ker ω), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun u _ => χ.norm_eq_one _
      _ = ((Finset.univ.filter (fun u : W => u ∈ LinearMap.ker ω)).card : ℝ) := by simp
      _ = ((Fintype.card K : ℝ) ^ finrank K (LinearMap.ker ω)) := by
          rw [hcard_ker]; push_cast; rfl
  exact mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg _)

/-- Dimension-form Quadratic Gauss-Sum Bound:
if `finrank K (LinearMap.range ω) ≥ 2 * r`, then
`‖∑ w : W, χ (q w)‖ * (|K| : ℝ) ^ r ≤ |W|`. -/
theorem quad_gauss_sum_norm_mul_pow_le
    {W : Type*} [AddCommGroup W] [Module K W] [Fintype W]
    (q : W → K) (ω : W →ₗ[K] W →ₗ[K] K)
    (hpolar : ∀ u w : W, q (w + u) - q w = q u - q 0 + ω u w)
    {r : ℕ} (hr : 2 * r ≤ finrank K (LinearMap.range ω)) :
    ‖∑ w : W, χ.toFun (q w)‖ * ((Fintype.card K : ℝ) ^ r) ≤ (Fintype.card W : ℝ) := by
  have hsq := χ.quad_gauss_sum_sq_le q ω hpolar
  have hcardW : Fintype.card W = Fintype.card K ^ finrank K W :=
    Module.card_eq_pow_finrank (K := K) (V := W)
  have hrn := LinearMap.finrank_range_add_finrank_ker ω
  have hker_le : finrank K (LinearMap.ker ω) + 2 * r ≤ finrank K W := by omega
  have hpow : ((Fintype.card K : ℝ) ^ finrank K (LinearMap.ker ω)) * ((Fintype.card K : ℝ) ^ (2 * r)) ≤
      (Fintype.card W : ℝ) := by
    rw [hcardW]
    norm_cast
    rw [← pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos hker_le
  have hmul : (‖∑ w : W, χ.toFun (q w)‖ * ((Fintype.card K : ℝ) ^ r)) ^ 2 ≤
      ((Fintype.card W : ℝ)) ^ 2 := by
    have h1 : (‖∑ w : W, χ.toFun (q w)‖ * ((Fintype.card K : ℝ) ^ r)) ^ 2 =
        ‖∑ w : W, χ.toFun (q w)‖ ^ 2 * ((Fintype.card K : ℝ) ^ (2 * r)) := by
      rw [mul_pow, ← pow_mul, mul_comm r 2]
    rw [h1]
    calc ‖∑ w : W, χ.toFun (q w)‖ ^ 2 * ((Fintype.card K : ℝ) ^ (2 * r))
        ≤ ((Fintype.card W : ℝ) * ((Fintype.card K : ℝ) ^ finrank K (LinearMap.ker ω))) *
            ((Fintype.card K : ℝ) ^ (2 * r)) :=
          mul_le_mul_of_nonneg_right hsq (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (Fintype.card W : ℝ) *
            (((Fintype.card K : ℝ) ^ finrank K (LinearMap.ker ω)) * ((Fintype.card K : ℝ) ^ (2 * r))) := by ring
      _ ≤ (Fintype.card W : ℝ) * (Fintype.card W : ℝ) :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ = (Fintype.card W : ℝ) ^ 2 := (sq _).symm
  nlinarith [norm_nonneg (∑ w : W, χ.toFun (q w)),
    pow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card K)) r,
    Nat.cast_nonneg (α := ℝ) (Fintype.card W)]

end NontrivialAddChar

/-- Restrict a bilinear form `ω : E →ₗ[K] E →ₗ[K] K` to a submodule `W ≤ E`. -/
def restrictBilin {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (ω : E →ₗ[K] E →ₗ[K] K) (W : Submodule K E) : W →ₗ[K] W →ₗ[K] K where
  toFun u := (ω u.1).comp W.subtype
  map_add' u₁ u₂ := by ext v; simp
  map_smul' c u := by ext v; simp

/-- **Subspace Polar-Rank Drop Lemma:**
Restricting a bilinear form `ω : E →ₗ[K] E →ₗ[K] K` to a subspace `W ≤ E` of codimension `k`
drops its rank by at most `2k`:
`rank(ω|_W) + 2k ≥ rank(ω)`. -/
lemma finrank_range_restrictBilin_add_two_mul_codim
    {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (ω : E →ₗ[K] E →ₗ[K] K) (W : Submodule K E) {k : ℕ}
    (hk : finrank K W + k = finrank K E) :
    finrank K (LinearMap.range ω) ≤
      finrank K (LinearMap.range (restrictBilin ω W)) + 2 * k := by
  let rest : (E →ₗ[K] K) →ₗ[K] (W →ₗ[K] K) :=
    { toFun := fun φ => φ.comp W.subtype
      map_add' := fun φ₁ φ₂ => by ext w; simp
      map_smul' := fun c φ => by ext w; simp }
  have hrest_surj : Function.Surjective rest := by
    intro ψ
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
    refine ⟨ψ.comp r, ?_⟩
    ext w
    change ψ (r w.1) = ψ w
    have hrw : r w.1 = w := LinearMap.congr_fun hr w
    rw [hrw]
  have hker_rest : finrank K (LinearMap.ker rest) = k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker rest
    rw [LinearMap.range_eq_top.mpr hrest_surj, finrank_top,
      Module.finrank_linearMap, Module.finrank_linearMap, Module.finrank_self, mul_one, mul_one] at hrn
    omega
  -- Map `K_W := map W.subtype (ker (restrictBilin ω W)) ≤ E` into `E →ₗ[K] K` via `ω`:
  -- its image lies in `ker rest` (dim `k`) and its kernel lies in `ker ω`!
  let KW : Submodule K E := (LinearMap.ker (restrictBilin ω W)).map W.subtype
  have hdim_KW : finrank K KW = finrank K (LinearMap.ker (restrictBilin ω W)) :=
    Submodule.finrank_map_subtype_eq _ _
  let g : KW →ₗ[K] (E →ₗ[K] K) := ω.comp KW.subtype
  have hrg_le : LinearMap.range g ≤ LinearMap.ker rest := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    rcases hx with ⟨u, hu, rfl⟩
    exact hu
  have hg_ker : finrank K (LinearMap.ker g) ≤ finrank K (LinearMap.ker ω) := by
    let emb : LinearMap.ker g →ₗ[K] LinearMap.ker ω :=
      { toFun := fun u => ⟨u.1.1, u.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective emb := by
      intro u₁ u₂ h
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun x : LinearMap.ker ω => x.1) h
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hker_bound : finrank K (LinearMap.ker (restrictBilin ω W)) ≤
      finrank K (LinearMap.ker ω) + k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    have hrg : finrank K (LinearMap.range g) ≤ k := by
      rw [← hker_rest]
      exact Submodule.finrank_mono hrg_le
    omega
  have hrn_E := LinearMap.finrank_range_add_finrank_ker ω
  have hrn_W := LinearMap.finrank_range_add_finrank_ker (restrictBilin ω W)
  omega

/-- Bilinear quadratic form `Q_M(x, y) = x · (M *ᵥ y)` on `(Fin b → K) × (Fin b → K)`. -/
def matBilinQ {K : Type*} [Field K] {b : ℕ} (M : Matrix (Fin b) (Fin b) K)
    (z : (Fin b → K) × (Fin b → K)) : K :=
  dotProduct z.1 (M.mulVec z.2)

/-- Polar bilinear form of `matBilinQ M`:
`ω_M((x₁, y₁), (x₂, y₂)) = x₁ · (M *ᵥ y₂) + x₂ · (M *ᵥ y₁)`. -/
def matBilinPolar {K : Type*} [Field K] {b : ℕ} (M : Matrix (Fin b) (Fin b) K) :
    ((Fin b → K) × (Fin b → K)) →ₗ[K] ((Fin b → K) × (Fin b → K)) →ₗ[K] K where
  toFun z₁ :=
    { toFun := fun z₂ => dotProduct z₁.1 (M.mulVec z₂.2) + dotProduct z₂.1 (M.mulVec z₁.2)
      map_add' := fun a b => by simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct]; ring
      map_smul' := fun c a => by
        simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring }
  map_add' a b := by
    apply LinearMap.ext; intro z₂
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
      Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    ring
  map_smul' c a := by
    apply LinearMap.ext; intro z₂
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul]
    ring

lemma matBilinQ_polar {K : Type*} [Field K] {b : ℕ} (M : Matrix (Fin b) (Fin b) K)
    (u w : (Fin b → K) × (Fin b → K)) :
    matBilinQ M (w + u) - matBilinQ M w =
      matBilinQ M u - matBilinQ M 0 + matBilinPolar M u w := by
  simp only [matBilinQ, matBilinPolar, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    zero_dotProduct, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_add, dotProduct_add,
    add_dotProduct]
  ring

/-- **Exact Bilinear Polar-Rank Identity (all characteristics, including char 2!):**
For any `b × b` matrix `M` over any field `K`, the polar bilinear form `matBilinPolar M`
on `K^b × K^b` has rank exactly `2 * M.rank`. -/
lemma finrank_range_matBilinPolar {K : Type*} [Field K] {b : ℕ} (M : Matrix (Fin b) (Fin b) K) :
    finrank K (LinearMap.range (matBilinPolar M)) = 2 * M.rank := by
  have hker_iff : ∀ z : (Fin b → K) × (Fin b → K),
      z ∈ LinearMap.ker (matBilinPolar M) ↔
        M.transpose.mulVec z.1 = 0 ∧ M.mulVec z.2 = 0 := by
    intro ⟨x, y⟩
    constructor
    · intro hz
      constructor
      · ext t
        have h := LinearMap.congr_fun hz (0, Pi.single t 1)
        simp only [matBilinPolar, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
          zero_dotProduct, add_zero] at h
        have hdot : dotProduct x (M.mulVec (Pi.single t 1)) = (M.transpose.mulVec x) t := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single t]
          · simp [mul_comm]
          · intro j _ hne; simp [hne]
          · intro hc; exact absurd (Finset.mem_univ t) hc
        rwa [← hdot]
      · ext t
        have h := LinearMap.congr_fun hz (Pi.single t 1, 0)
        simp only [matBilinPolar, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
          Matrix.mulVec_zero, dotProduct_zero, zero_add, single_dotProduct, one_mul] at h
        exact h
    · rintro ⟨hx, hy⟩
      apply LinearMap.ext
      rintro ⟨x₂, y₂⟩
      simp only [matBilinPolar, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, hy,
        dotProduct_zero, add_zero]
      have htr : dotProduct x (M.mulVec y₂) = dotProduct (M.transpose.mulVec x) y₂ := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        calc ∑ i : Fin b, x i * ∑ j : Fin b, M i j * y₂ j
            = ∑ i : Fin b, ∑ j : Fin b, x i * (M i j * y₂ j) := by
                refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
          _ = ∑ j : Fin b, ∑ i : Fin b, (M i j * x i) * y₂ j := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ j : Fin b, (∑ i : Fin b, M i j * x i) * y₂ j := by
                refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      rw [htr, hx, zero_dotProduct]
  let e : LinearMap.ker (matBilinPolar M) ≃ₗ[K]
      (LinearMap.ker M.transpose.mulVecLin × LinearMap.ker M.mulVecLin) :=
    { toFun := fun z =>
        (⟨z.1.1, (hker_iff z.1).mp z.2 |>.1⟩, ⟨z.1.2, (hker_iff z.1).mp z.2 |>.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), (hker_iff (p.1.1, p.2.1)).mpr ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_dim : finrank K (LinearMap.ker (matBilinPolar M)) =
      finrank K (LinearMap.ker M.transpose.mulVecLin) + finrank K (LinearMap.ker M.mulVecLin) := by
    rw [e.finrank_eq, Module.finrank_prod]
  have hrn_tot := LinearMap.finrank_range_add_finrank_ker (matBilinPolar M)
  have hrn_M := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hrn_Mt := LinearMap.finrank_range_add_finrank_ker M.transpose.mulVecLin
  have hdom : finrank K ((Fin b → K) × (Fin b → K)) = 2 * b := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype]; simp; omega
  have hb_dim : finrank K (Fin b → K) = b := by rw [Module.finrank_pi_fintype]; simp
  have htr_rk : M.transpose.rank = M.rank := Matrix.rank_transpose M
  change M.rank + finrank K (LinearMap.ker M.mulVecLin) = _ at hrn_M
  change M.transpose.rank + finrank K (LinearMap.ker M.transpose.mulVecLin) = _ at hrn_Mt
  rw [hdom] at hrn_tot
  rw [hb_dim] at hrn_M hrn_Mt
  omega

end CharactersAndGauss

/-! ## Section 1 `[ADVANCE 1]`: Exact Hyperbolic Sheet-Dimension Thresholds Over Every `𝔽_q` -/

section HyperbolicExact

/-- The standard hyperbolic quadratic form `Q_b(x, y) = x · y` on `K^b × K^b`. -/
def hyperbolicQ (K : Type*) [Field K] (b : ℕ) (z : (Fin b → K) × (Fin b → K)) : K :=
  dotProduct z.1 z.2

/-- Its nondegenerate polar bilinear form `ω((x₁, y₁), (x₂, y₂)) = x₁ · y₂ + x₂ · y₁`. -/
def hyperbolicPolar (K : Type*) [Field K] (b : ℕ) :
    ((Fin b → K) × (Fin b → K)) →ₗ[K] ((Fin b → K) × (Fin b → K)) →ₗ[K] K :=
  matBilinPolar (1 : Matrix (Fin b) (Fin b) K)

lemma hyperbolicQ_eq_matBilinQ (K : Type*) [Field K] (b : ℕ)
    (z : (Fin b → K) × (Fin b → K)) :
    hyperbolicQ K b z = matBilinQ (1 : Matrix (Fin b) (Fin b) K) z := by
  simp [hyperbolicQ, matBilinQ]

lemma hyperbolicPolar_apply {K : Type*} [Field K] {b : ℕ}
    (z₁ z₂ : (Fin b → K) × (Fin b → K)) :
    hyperbolicPolar K b z₁ z₂ = dotProduct z₁.1 z₂.2 + dotProduct z₂.1 z₁.2 := by
  simp [hyperbolicPolar, matBilinPolar]

lemma hyperbolicQ_add {K : Type*} [Field K] {b : ℕ}
    (z₁ z₂ : (Fin b → K) × (Fin b → K)) :
    hyperbolicQ K b (z₁ + z₂) =
      hyperbolicQ K b z₁ + hyperbolicQ K b z₂ + hyperbolicPolar K b z₁ z₂ := by
  simp only [hyperbolicQ, hyperbolicPolar_apply, Prod.fst_add, Prod.snd_add, dotProduct_add,
    add_dotProduct]
  ring

lemma hyperbolicQ_smul {K : Type*} [Field K] {b : ℕ}
    (c : K) (z : (Fin b → K) × (Fin b → K)) :
    hyperbolicQ K b (c • z) = c ^ 2 * hyperbolicQ K b z := by
  simp only [hyperbolicQ, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  ring

lemma hyperbolicPolar_symm {K : Type*} [Field K] {b : ℕ}
    (z₁ z₂ : (Fin b → K) × (Fin b → K)) :
    hyperbolicPolar K b z₁ z₂ = hyperbolicPolar K b z₂ z₁ := by
  simp only [hyperbolicPolar_apply]; ring

lemma finrank_range_hyperbolicPolar (K : Type*) [Field K] (b : ℕ) :
    finrank K (LinearMap.range (hyperbolicPolar K b)) = 2 * b := by
  rw [hyperbolicPolar, finrank_range_matBilinPolar, Matrix.rank_one, Fintype.card_fin]

lemma ker_hyperbolicPolar (K : Type*) [Field K] (b : ℕ) :
    LinearMap.ker (hyperbolicPolar K b) = ⊥ := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (hyperbolicPolar K b)
  rw [finrank_range_hyperbolicPolar] at hrn
  have hdom : finrank K ((Fin b → K) × (Fin b → K)) = 2 * b := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype]; simp; omega
  rw [hdom] at hrn
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- Polar orthogonal complement `U⊥ = {z | ∀ u ∈ U, ω(z, u) = 0}` for `hyperbolicPolar`. -/
def hypPerp {K : Type*} [Field K] {b : ℕ}
    (U : Submodule K ((Fin b → K) × (Fin b → K))) :
    Submodule K ((Fin b → K) × (Fin b → K)) where
  carrier := { z | ∀ u ∈ U, hyperbolicPolar K b z u = 0 }
  zero_mem' := fun u _ => by simp
  add_mem' := fun {z₁ z₂} h₁ h₂ u hu => by simp [h₁ u hu, h₂ u hu]
  smul_mem' := fun c {z} h u hu => by simp [h u hu]

lemma finrank_add_finrank_hypPerp {K : Type*} [Field K] {b : ℕ}
    (U : Submodule K ((Fin b → K) × (Fin b → K))) :
    finrank K U + finrank K (hypPerp U) = 2 * b := by
  let rest : ((Fin b → K) × (Fin b → K)) →ₗ[K] (U →ₗ[K] K) :=
    { toFun := fun z => (hyperbolicPolar K b z).comp U.subtype
      map_add' := fun z₁ z₂ => by ext u; simp
      map_smul' := fun c z => by ext u; simp }
  have hker : LinearMap.ker rest = hypPerp U := by
    ext z
    simp only [LinearMap.mem_ker, hypPerp, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro h u hu; exact LinearMap.congr_fun h ⟨u, hu⟩
    · intro h; ext ⟨u, hu⟩; exact h u hu
  have hsurj : Function.Surjective rest := by
    have hinj : Function.Injective (hyperbolicPolar K b) :=
      LinearMap.ker_eq_bot.mp (ker_hyperbolicPolar K b)
    have hdim : finrank K ((Fin b → K) × (Fin b → K)) =
        finrank K (((Fin b → K) × (Fin b → K)) →ₗ[K] K) := by
      rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
    have hbij : Function.Surjective (hyperbolicPolar K b) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    intro φ
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective U.subtype (Submodule.ker_subtype U)
    obtain ⟨z, hz⟩ := hbij (φ.comp r)
    refine ⟨z, ?_⟩
    ext u
    change hyperbolicPolar K b z u.1 = φ u
    rw [LinearMap.congr_fun hz u.1]
    change φ (r u.1) = φ u
    have hru : r u.1 = u := LinearMap.congr_fun hr u
    rw [hru]
  have hrn := LinearMap.finrank_range_add_finrank_ker rest
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker,
    Module.finrank_linearMap, Module.finrank_self, mul_one] at hrn
  have hdom : finrank K ((Fin b → K) × (Fin b → K)) = 2 * b := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype]; simp; omega
  omega

/-- Key auxiliary lemma: if `restrictBilin (hyperbolicPolar K b) W` has rank `≥ 2`, then
`z₀ + W` maps **surjectively onto ALL of `K`** under `hyperbolicQ K b`. -/
lemma hyperbolic_sheet_surjective_of_polar_rank_ge_two
    {K : Type*} [Field K] [Fintype K] {b : ℕ}
    (z₀ : (Fin b → K) × (Fin b → K))
    (W : Submodule K ((Fin b → K) × (Fin b → K)))
    (hrk : 2 ≤ finrank K (LinearMap.range (restrictBilin (hyperbolicPolar K b) W)))
    (t : K) :
    ∃ w ∈ W, hyperbolicQ K b (z₀ + w) = t := by
  classical
  obtain ⟨χ⟩ := exists_nontrivialAddChar K
  by_contra hno
  push Not at hno
  -- Indicator sum `∑ a : K, ∑ w : W, χ (a * (Q(z₀ + w) - t))` equals `0` because `Q(z₀ + w) ≠ t`.
  have hsum_zero : ∑ a : K, ∑ w : W, χ.toFun (a * (hyperbolicQ K b (z₀ + w.1) - t)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [χ.sum_mul_eq_ite]
    have hne : hyperbolicQ K b (z₀ + w.1) - t ≠ 0 := sub_ne_zero.mpr (hno w.1 w.2)
    simp [hne]
  -- Split off `a = 0` (`|W|`) and bound each `a ≠ 0` term by `|W| / |K|`.
  have hsplit : ∑ a : K, ∑ w : W, χ.toFun (a * (hyperbolicQ K b (z₀ + w.1) - t)) =
      (Fintype.card W : ℂ) +
      ∑ a ∈ Finset.univ.erase (0 : K), ∑ w : W, χ.toFun (a * (hyperbolicQ K b (z₀ + w.1) - t)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
    simp [χ.map_zero]
  rw [hsplit] at hsum_zero
  have hbound : ∀ a ∈ Finset.univ.erase (0 : K),
      ‖∑ w : W, χ.toFun (a * (hyperbolicQ K b (z₀ + w.1) - t))‖ * (Fintype.card K : ℝ) ≤
        (Fintype.card W : ℝ) := by
    intro a ha
    have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
    let q : W → K := fun w => a * (hyperbolicQ K b (z₀ + w.1) - t)
    let ωa : W →ₗ[K] W →ₗ[K] K := a • restrictBilin (hyperbolicPolar K b) W
    have hpolar : ∀ u w : W, q (w + u) - q w = q u - q 0 + ωa u w := by
      intro u w
      simp only [q, ωa, Submodule.coe_add, Submodule.coe_zero, add_zero, LinearMap.smul_apply,
        restrictBilin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, Submodule.coe_subtype,
        smul_eq_mul]
      have h1 : z₀ + (w.1 + u.1) = (z₀ + w.1) + u.1 := by abel
      rw [h1, hyperbolicQ_add (z₀ + w.1) u.1, hyperbolicQ_add z₀ u.1, map_add,
        LinearMap.add_apply, hyperbolicPolar_symm u.1 w.1]
      ring
    have hrk_a : 2 ≤ finrank K (LinearMap.range ωa) := by
      have hker_eq : LinearMap.ker ωa = LinearMap.ker (restrictBilin (hyperbolicPolar K b) W) := by
        ext u
        simp only [LinearMap.mem_ker, ωa, LinearMap.smul_apply]
        constructor
        · intro h
          ext v
          have hv := LinearMap.congr_fun h v
          simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hv
          exact (mul_eq_zero.mp hv).resolve_left ha0
        · intro h
          rw [h, smul_zero]
      have hr1 := LinearMap.finrank_range_add_finrank_ker ωa
      have hr2 := LinearMap.finrank_range_add_finrank_ker (restrictBilin (hyperbolicPolar K b) W)
      rw [hker_eq] at hr1
      omega
    simpa [pow_one] using χ.quad_gauss_sum_norm_mul_pow_le q ωa hpolar (r := 1) hrk_a
  have hnorm_eq : (Fintype.card W : ℝ) =
      ‖∑ a ∈ Finset.univ.erase (0 : K),
        ∑ w : W, χ.toFun (a * (hyperbolicQ K b (z₀ + w.1) - t))‖ := by
    have hneg : (Fintype.card W : ℂ) =
        -(∑ a ∈ Finset.univ.erase (0 : K),
          ∑ w : W, χ.toFun (a * (hyperbolicQ K b (z₀ + w.1) - t))) :=
      eq_neg_of_add_eq_zero_left hsum_zero
    have h1 := congrArg norm hneg
    rw [Complex.norm_natCast, norm_neg] at h1
    exact h1
  have hle_sum : (Fintype.card W : ℝ) * (Fintype.card K : ℝ) ≤
      ((Finset.univ.erase (0 : K)).card : ℝ) * (Fintype.card W : ℝ) := by
    calc (Fintype.card W : ℝ) * (Fintype.card K : ℝ)
        = ‖∑ a ∈ Finset.univ.erase (0 : K),
            ∑ w : W, χ.toFun (a * (hyperbolicQ K b (z₀ + w.1) - t))‖ * (Fintype.card K : ℝ) := by
          rw [← hnorm_eq]
      _ ≤ (∑ a ∈ Finset.univ.erase (0 : K),
            ‖∑ w : W, χ.toFun (a * (hyperbolicQ K b (z₀ + w.1) - t))‖) * (Fintype.card K : ℝ) :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)
      _ = ∑ a ∈ Finset.univ.erase (0 : K),
            ‖∑ w : W, χ.toFun (a * (hyperbolicQ K b (z₀ + w.1) - t))‖ * (Fintype.card K : ℝ) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _a ∈ Finset.univ.erase (0 : K), (Fintype.card W : ℝ) := Finset.sum_le_sum hbound
      _ = ((Finset.univ.erase (0 : K)).card : ℝ) * (Fintype.card W : ℝ) := by simp
  have hcard_erase : (Finset.univ.erase (0 : K)).card = Fintype.card K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hWpos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hKpos : 1 ≤ Fintype.card K := Fintype.card_pos
  have hleK : (Fintype.card K : ℝ) ≤ ((Fintype.card K - 1 : ℕ) : ℝ) := by
    rw [hcard_erase] at hle_sum
    nlinarith
  have hnat : Fintype.card K ≤ Fintype.card K - 1 := by exact_mod_cast hleK
  omega

/-- **`[ADVANCE 1A]` Exact Symplectic Affine-Sheet Surjectivity Above Dimension `b` (Every `𝔽_q`):**
Over EVERY finite field `K` (`𝔽_q`, even or odd `q`) and every `b ≥ 1`, EVERY nonempty affine
subspace `z₀ + W ⊆ K^b × K^b` with `dim W ≥ b + 1` (equivalently `codim W ≤ b - 1`) maps
**surjectively onto ALL of `K`** under `Q_b(x, y) = x · y`.
Consequently, every fiber-avoiding affine sheet has `dim W ≤ b` (`codim W ≥ b`). -/
theorem hyperbolic_sheet_surjective_of_dim_gt
    {K : Type*} [Field K] [Fintype K] {b : ℕ}
    (z₀ : (Fin b → K) × (Fin b → K))
    (W : Submodule K ((Fin b → K) × (Fin b → K)))
    (hW : b + 1 ≤ finrank K W) (t : K) :
    ∃ w ∈ W, hyperbolicQ K b (z₀ + w) = t := by
  have hdom : finrank K ((Fin b → K) × (Fin b → K)) = 2 * b := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype]; simp; omega
  have hWle : finrank K W ≤ 2 * b := by
    rw [← hdom]; exact Submodule.finrank_le W
  have hdrop := finrank_range_restrictBilin_add_two_mul_codim
    (hyperbolicPolar K b) W (k := 2 * b - finrank K W) (by omega)
  rw [finrank_range_hyperbolicPolar] at hdrop
  exact hyperbolic_sheet_surjective_of_polar_rank_ge_two z₀ W (by omega) t

/-- **Matching Upper Witness (`dim W = b`):**
Over every field `K` and every `b : ℕ`, the `b`-dimensional subspace `W = K^b × {0}` satisfies
`Q_b(0 + w) = 0` identically, hence avoids EVERY nonzero target `t ≠ 0`. -/
theorem hyperbolic_nonzero_avoiding_dim_b (K : Type*) [Field K] (b : ℕ) :
    ∃ (z₀ : (Fin b → K) × (Fin b → K)) (W : Submodule K ((Fin b → K) × (Fin b → K))),
      finrank K W = b ∧ ∀ t : K, t ≠ 0 → ∀ w ∈ W, hyperbolicQ K b (z₀ + w) ≠ t := by
  let W : Submodule K ((Fin b → K) × (Fin b → K)) :=
    { carrier := { z | z.2 = 0 }
      zero_mem' := rfl
      add_mem' := fun {a c} ha hc => by
        change a.2 + c.2 = 0
        rw [show a.2 = 0 from ha, show c.2 = 0 from hc, add_zero]
      smul_mem' := fun c {a} ha => by
        change c • a.2 = 0
        rw [show a.2 = 0 from ha, smul_zero] }
  let e : W ≃ₗ[K] (Fin b → K) :=
    { toFun := fun z => z.1.1
      invFun := fun x => ⟨(x, 0), rfl⟩
      left_inv := fun ⟨⟨x, y⟩, hy⟩ => by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · exact (show y = 0 from hy).symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨0, W, ?_, ?_⟩
  · rw [e.finrank_eq, Module.finrank_pi_fintype]; simp
  · intro t ht w hw
    have hy : w.2 = 0 := hw
    simp [hyperbolicQ, hy, ht.symm]

/-- **Golden Orthogonal-Slice Counting Lemma (every finite field `𝔽_q`, even & odd `q`!):**
For any totally singular subspace `W₀ ≤ K^b × K^b` (`Q_b|_{W₀} = 0` and `ω|_{W₀} = 0`) of
dimension `b - 1` (with `b ≥ 1`), the exact number of zeros of `Q_b` inside `W₀⊥` is
`(2 * |K| - 1) * |K| ^ (b - 1)`. -/
lemma totSing_perp_zero_card
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {b : ℕ} (hb : 1 ≤ b)
    (W₀ : Submodule K ((Fin b → K) × (Fin b → K)))
    [Fintype (hypPerp W₀)]
    (hdim : finrank K W₀ = b - 1)
    (hQ0 : ∀ u ∈ W₀, hyperbolicQ K b u = 0) :
    (Finset.univ.filter fun z : hypPerp W₀ => hyperbolicQ K b z.1 = 0).card =
      (2 * Fintype.card K - 1) * Fintype.card K ^ (b - 1) := by
  classical
  obtain ⟨χ⟩ := exists_nontrivialAddChar K
  have hsum_full : ∀ a : K, a ≠ 0 →
      ∑ z : (Fin b → K) × (Fin b → K), χ.toFun (a * hyperbolicQ K b z) =
        ((Fintype.card K ^ b : ℕ) : ℂ) := by
    intro a ha
    rw [Fintype.sum_prod_type]
    have hrow : ∀ x : Fin b → K,
        ∑ y : Fin b → K, χ.toFun (a * dotProduct x y) =
          if x = 0 then ((Fintype.card K ^ b : ℕ) : ℂ) else 0 := by
      intro x
      have heq : ∀ y : Fin b → K, a * dotProduct x y = dotProduct y (a • x) := by
        intro y
        rw [dotProduct_smul, dotProduct_comm, smul_eq_mul]
      simp_rw [heq]
      rw [χ.sum_dotProduct_eq_ite (a • x)]
      have h0 : a • x = 0 ↔ x = 0 := smul_eq_zero.trans (or_iff_right ha)
      simp [h0]
    simp_rw [hyperbolicQ, hrow]
    simp
  -- Average over `W₀`: for `a ≠ 0`, `∑_{z ∈ W₀⊥} χ(a * Q(z)) = ∑_{z ∈ E} χ(a * Q(z)) = |K|^b`.
  have hsum_perp : ∀ a : K, a ≠ 0 →
      ∑ z : hypPerp W₀, χ.toFun (a * hyperbolicQ K b z.1) =
        ((Fintype.card K ^ b : ℕ) : ℂ) := by
    intro a ha
    have havg : (Fintype.card W₀ : ℂ) *
        ∑ z : (Fin b → K) × (Fin b → K), χ.toFun (a * hyperbolicQ K b z) =
        (Fintype.card W₀ : ℂ) *
        ∑ z : hypPerp W₀, χ.toFun (a * hyperbolicQ K b z.1) := by
      calc (Fintype.card W₀ : ℂ) *
            ∑ z : (Fin b → K) × (Fin b → K), χ.toFun (a * hyperbolicQ K b z)
          = ∑ _u : W₀, ∑ z : (Fin b → K) × (Fin b → K), χ.toFun (a * hyperbolicQ K b z) := by
              simp
        _ = ∑ u : W₀, ∑ z : (Fin b → K) × (Fin b → K), χ.toFun (a * hyperbolicQ K b (z + u.1)) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              exact (Fintype.sum_equiv (Equiv.addRight u.1) _ _ (fun _ => rfl)).symm
        _ = ∑ z : (Fin b → K) × (Fin b → K),
              χ.toFun (a * hyperbolicQ K b z) *
              ∑ u : W₀, χ.toFun (a * hyperbolicPolar K b z u.1) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [hyperbolicQ_add, hQ0 u.1 u.2, add_zero, mul_add, χ.map_add]
        _ = ∑ z : (Fin b → K) × (Fin b → K),
              if z ∈ hypPerp W₀ then χ.toFun (a * hyperbolicQ K b z) * (Fintype.card W₀ : ℂ)
              else 0 := by
              refine Finset.sum_congr rfl fun z _ => ?_
              let Lz : W₀ →ₗ[K] K := a • ((hyperbolicPolar K b z).comp W₀.subtype)
              have hLz_zero : Lz = 0 ↔ z ∈ hypPerp W₀ := by
                constructor
                · intro h u hu
                  have h1 := LinearMap.congr_fun h ⟨u, hu⟩
                  simp only [Lz, LinearMap.smul_apply, LinearMap.comp_apply, Submodule.coe_subtype,
                    smul_eq_mul, LinearMap.zero_apply] at h1
                  exact (mul_eq_zero.mp h1).resolve_left ha
                · intro h
                  ext ⟨u, hu⟩
                  simp [Lz, h u hu]
              by_cases hz : z ∈ hypPerp W₀
              · simp only [hz, ↓reduceIte]
                have h0 : Lz = 0 := hLz_zero.mpr hz
                have hall : ∀ u : W₀, a * hyperbolicPolar K b z u.1 = 0 := fun u =>
                  LinearMap.congr_fun h0 u
                simp [hall, χ.map_zero]
              · simp only [hz, ↓reduceIte]
                have hne : Lz ≠ 0 := fun h => hz (hLz_zero.mp h)
                have hzero := χ.sum_linear_eq_zero Lz hne
                change ∑ u : W₀, χ.toFun (a * hyperbolicPolar K b z u.1) = 0 at hzero
                rw [hzero, mul_zero]
        _ = (Fintype.card W₀ : ℂ) *
              ∑ z ∈ Finset.univ.filter (fun z => z ∈ hypPerp W₀),
                χ.toFun (a * hyperbolicQ K b z) := by
              rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
        _ = (Fintype.card W₀ : ℂ) *
              ∑ z : hypPerp W₀, χ.toFun (a * hyperbolicQ K b z.1) := by
              congr 1
              exact Finset.sum_subtype (p := fun z => z ∈ hypPerp W₀)
                (Finset.univ.filter fun z => z ∈ hypPerp W₀)
                (fun z => by simp) (fun z => χ.toFun (a * hyperbolicQ K b z))
    have hW₀_ne : (Fintype.card W₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have heq := mul_left_cancel₀ hW₀_ne havg
    rw [← heq, hsum_full a ha]
  -- Now sum over all `a : K`!
  have hcount : (Fintype.card K : ℂ) *
      ((Finset.univ.filter fun z : hypPerp W₀ => hyperbolicQ K b z.1 = 0).card : ℂ) =
      ∑ a : K, ∑ z : hypPerp W₀, χ.toFun (a * hyperbolicQ K b z.1) := by
    rw [Finset.sum_comm]
    simp_rw [χ.sum_mul_eq_ite]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hrhs : ∑ a : K, ∑ z : hypPerp W₀, χ.toFun (a * hyperbolicQ K b z.1) =
      (Fintype.card (hypPerp W₀) : ℂ) +
      ((Fintype.card K - 1 : ℕ) : ℂ) * ((Fintype.card K ^ b : ℕ) : ℂ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
    have h0 : ∑ z : hypPerp W₀, χ.toFun (0 * hyperbolicQ K b z.1) = (Fintype.card (hypPerp W₀) : ℂ) := by
      simp [χ.map_zero]
    rw [h0]
    congr 1
    calc ∑ a ∈ Finset.univ.erase (0 : K), ∑ z : hypPerp W₀, χ.toFun (a * hyperbolicQ K b z.1)
        = ∑ _a ∈ Finset.univ.erase (0 : K), ((Fintype.card K ^ b : ℕ) : ℂ) :=
          Finset.sum_congr rfl fun a ha => hsum_perp a (Finset.ne_of_mem_erase ha)
      _ = ((Finset.univ.erase (0 : K)).card : ℂ) * ((Fintype.card K ^ b : ℕ) : ℂ) := by simp
      _ = ((Fintype.card K - 1 : ℕ) : ℂ) * ((Fintype.card K ^ b : ℕ) : ℂ) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hperp_dim : finrank K (hypPerp W₀) = b + 1 := by
    have h := finrank_add_finrank_hypPerp W₀; omega
  have hperp_card : Fintype.card (hypPerp W₀) = Fintype.card K ^ (b + 1) := by
    rw [Module.card_eq_pow_finrank (K := K) (V := hypPerp W₀), hperp_dim]
  have hnat_eq : Fintype.card K *
      (Finset.univ.filter fun z : hypPerp W₀ => hyperbolicQ K b z.1 = 0).card =
      Fintype.card K ^ (b + 1) + (Fintype.card K - 1) * Fintype.card K ^ b := by
    have hC : ((Fintype.card K *
        (Finset.univ.filter fun z : hypPerp W₀ => hyperbolicQ K b z.1 = 0).card : ℕ) : ℂ) =
        ((Fintype.card K ^ (b + 1) + (Fintype.card K - 1) * Fintype.card K ^ b : ℕ) : ℂ) := by
      push_cast
      rw [hcount, hrhs, hperp_card]
      push_cast
      rfl
    exact_mod_cast hC
  have hKpos : 0 < Fintype.card K := Fintype.card_pos
  have hKge1 : 1 ≤ Fintype.card K := hKpos
  have hpow : Fintype.card K ^ b = Fintype.card K * Fintype.card K ^ (b - 1) := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ, mul_comm]
  have hrhs_fact : Fintype.card K ^ (b + 1) + (Fintype.card K - 1) * Fintype.card K ^ b =
      Fintype.card K * ((2 * Fintype.card K - 1) * Fintype.card K ^ (b - 1)) := by
    rw [pow_succ, hpow]
    have h1 : Fintype.card K * Fintype.card K ^ (b - 1) * Fintype.card K +
        (Fintype.card K - 1) * (Fintype.card K * Fintype.card K ^ (b - 1)) =
        Fintype.card K * ((Fintype.card K + (Fintype.card K - 1)) * Fintype.card K ^ (b - 1)) := by
      ring
    rw [h1]
    congr 2
    omega
  rw [hrhs_fact] at hnat_eq
  exact Nat.eq_of_mul_eq_mul_left hKpos hnat_eq

/-- Shared contradiction step for both char `2` and odd char:
if `W₀` is totally singular of dim `b - 1`, then there cannot exist `z₀, w* ∈ W₀⊥` with
`w* ∉ W₀`, `z₀ ∉ W₀ + K•w*`, `Q_b(w*) ≠ 0`, and `∀ t : K, Q_b(z₀ + t • w*) ≠ 0`. -/
lemma totSing_perp_no_avoiding_line
    {K : Type*} [Field K] [Fintype K] {b : ℕ} (hb : 1 ≤ b)
    (W₀ : Submodule K ((Fin b → K) × (Fin b → K)))
    (hdim : finrank K W₀ = b - 1)
    (hQ0 : ∀ u ∈ W₀, hyperbolicQ K b u = 0)
    (hω0 : ∀ u ∈ W₀, ∀ v ∈ W₀, hyperbolicPolar K b u v = 0)
    (z₀ wstar : (Fin b → K) × (Fin b → K))
    (hz₀_perp : z₀ ∈ hypPerp W₀) (hw_perp : wstar ∈ hypPerp W₀)
    (hw_not : wstar ∉ W₀)
    (hz₀_not : z₀ ∉ W₀ ⊔ Submodule.span K {wstar})
    (hQw : hyperbolicQ K b wstar ≠ 0)
    (havoid : ∀ t : K, hyperbolicQ K b (z₀ + t • wstar) ≠ 0) : False := by
  classical
  -- Show `W₀ ⊔ span {wstar} ⊔ span {z₀} = hypPerp W₀` by dimension count (`(b - 1) + 1 + 1 = b + 1`).
  let W₁ : Submodule K ((Fin b → K) × (Fin b → K)) := W₀ ⊔ Submodule.span K {wstar}
  let W₂ : Submodule K ((Fin b → K) × (Fin b → K)) := W₁ ⊔ Submodule.span K {z₀}
  have hW₀_le_perp : W₀ ≤ hypPerp W₀ := fun u hu v hv => hω0 u hu v hv
  have hW₁_le_perp : W₁ ≤ hypPerp W₀ := sup_le hW₀_le_perp (Submodule.span_le.mpr (by simpa using hw_perp))
  have hW₂_le_perp : W₂ ≤ hypPerp W₀ := sup_le hW₁_le_perp (Submodule.span_le.mpr (by simpa using hz₀_perp))
  have hdim_span_w : finrank K (Submodule.span K ({wstar} : Set _)) = 1 :=
    finrank_span_singleton (fun h => hw_not (h ▸ W₀.zero_mem))
  have hinf1 : W₀ ⊓ Submodule.span K {wstar} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hx₀, hx₁⟩
    change x ∈ Submodule.span K {wstar} at hx₁
    rw [Submodule.mem_span_singleton] at hx₁
    obtain ⟨c, rfl⟩ := hx₁
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have hmem : wstar ∈ W₀ := by
        have := W₀.smul_mem c⁻¹ hx₀
        simpa [inv_smul_smul₀ hc] using this
      exact hw_not hmem
  have hdimW₁ : finrank K W₁ = b := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W₀ (Submodule.span K {wstar})
    rw [hinf1, finrank_bot, add_zero, hdim, hdim_span_w] at h
    change finrank K W₁ = _ at h
    omega
  have hdim_span_z : finrank K (Submodule.span K ({z₀} : Set _)) = 1 :=
    finrank_span_singleton (fun h => hz₀_not (h ▸ W₁.zero_mem))
  have hinf2 : W₁ ⊓ Submodule.span K {z₀} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hx₁, hx₂⟩
    change x ∈ Submodule.span K {z₀} at hx₂
    rw [Submodule.mem_span_singleton] at hx₂
    obtain ⟨c, rfl⟩ := hx₂
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have hmem : z₀ ∈ W₁ := by
        have := W₁.smul_mem c⁻¹ hx₁
        simpa [inv_smul_smul₀ hc] using this
      exact hz₀_not hmem
  have hdimW₂ : finrank K W₂ = b + 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W₁ (Submodule.span K {z₀})
    rw [hinf2, finrank_bot, add_zero, hdimW₁, hdim_span_z] at h
    change finrank K W₂ = _ at h
    omega
  have hperp_dim : finrank K (hypPerp W₀) = b + 1 := by
    have h := finrank_add_finrank_hypPerp W₀; omega
  have hW₂_eq : W₂ = hypPerp W₀ :=
    Submodule.eq_of_le_of_finrank_eq hW₂_le_perp (by omega)
  -- Therefore every zero of `Q_b` in `hypPerp W₀` MUST lie in `W₀`!
  have hzero_in_W₀ : ∀ z : hypPerp W₀, hyperbolicQ K b z.1 = 0 → z.1 ∈ W₀ := by
    intro ⟨z, hz⟩ hQz
    have hz₂ : z ∈ W₂ := hW₂_eq.symm ▸ hz
    rcases Submodule.mem_sup.mp hz₂ with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rcases Submodule.mem_sup.mp hy₁ with ⟨u, hu, yw, hyw, rfl⟩
    rw [Submodule.mem_span_singleton] at hyw hy₂
    obtain ⟨c, rfl⟩ := hyw
    obtain ⟨a, rfl⟩ := hy₂
    -- `Q_b(u + (c • wstar + a • z₀)) = Q_b(c • wstar + a • z₀)` since `u ∈ W₀` and `c•wstar + a•z₀ ∈ W₀⊥`!
    have hperp_sum : c • wstar + a • z₀ ∈ hypPerp W₀ :=
      (hypPerp W₀).add_mem ((hypPerp W₀).smul_mem c hw_perp) ((hypPerp W₀).smul_mem a hz₀_perp)
    have hQeq : hyperbolicQ K b (u + c • wstar + a • z₀) =
        hyperbolicQ K b (a • z₀ + c • wstar) := by
      have hrw : u + c • wstar + a • z₀ = u + (c • wstar + a • z₀) := by abel
      rw [hrw, hyperbolicQ_add, hQ0 u hu, zero_add, hyperbolicPolar_symm, hperp_sum u hu, add_zero,
        add_comm (c • wstar) (a • z₀)]
    rw [hQeq] at hQz
    by_cases ha : a = 0
    · subst ha
      simp only [zero_smul, zero_add, hyperbolicQ_smul, mul_eq_zero, sq_eq_zero_iff] at hQz
      have hc : c = 0 := hQz.resolve_right hQw
      subst hc
      simpa using hu
    · exfalso
      have hfac : a • z₀ + c • wstar = a • (z₀ + (a⁻¹ * c) • wstar) := by
        rw [smul_add, smul_smul, mul_inv_cancel_left₀ ha]
      rw [hfac, hyperbolicQ_smul, mul_eq_zero, sq_eq_zero_iff] at hQz
      exact havoid (a⁻¹ * c) (hQz.resolve_left ha)
  -- Compare cardinalities: `(2q - 1) * q^(b - 1) ≤ q^(b - 1)`, impossible for `q ≥ 2`!
  have hcard_eq := totSing_perp_zero_card hb W₀ hdim hQ0
  let f : { z : hypPerp W₀ // hyperbolicQ K b z.1 = 0 } → W₀ :=
    fun z => ⟨z.1.1, hzero_in_W₀ z.1 z.2⟩
  have hf_inj : Function.Injective f := by
    intro a c h
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun x : W₀ => x.1) h
  have hle : (Finset.univ.filter fun z : hypPerp W₀ => hyperbolicQ K b z.1 = 0).card ≤
      Fintype.card W₀ := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_le_of_injective f hf_inj
  have hW₀_card : Fintype.card W₀ = Fintype.card K ^ (b - 1) := by
    rw [Module.card_eq_pow_finrank (K := K) (V := W₀), hdim]
  rw [hcard_eq, hW₀_card] at hle
  have hpow_pos : 0 < Fintype.card K ^ (b - 1) := pow_pos Fintype.card_pos _
  have hK2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have h2K : 2 * Fintype.card K - 1 ≤ 1 := by
    have : (2 * Fintype.card K - 1) * Fintype.card K ^ (b - 1) ≤ 1 * Fintype.card K ^ (b - 1) := by
      simpa using hle
    exact Nat.le_of_mul_le_mul_right this hpow_pos
  omega

/-- **`[ADVANCE 1B]` Exact Zero-Avoidance Bound (`dim W ≤ b - 1`, Every Finite Field `𝔽_q`!):**
Over EVERY finite field `K` (`𝔽_q`, both even AND odd `q`!) and EVERY `b ≥ 1`, NO `b`-dimensional
affine sheet `z₀ + W ⊆ K^b × K^b` can avoid `0` under `Q_b(x, y) = x · y`.
Hence every `0`-avoiding affine sheet has `finrank K W ≤ b - 1` (`codim W ≥ b + 1`). -/
theorem hyperbolic_zero_avoiding_dim_le
    {K : Type*} [Field K] [Fintype K] {b : ℕ} (hb : 1 ≤ b)
    (z₀ : (Fin b → K) × (Fin b → K))
    (W : Submodule K ((Fin b → K) × (Fin b → K)))
    (havoid : ∀ w ∈ W, hyperbolicQ K b (z₀ + w) ≠ 0) :
    finrank K W ≤ b - 1 := by
  classical
  -- First, `finrank K W ≤ b` by `[ADVANCE 1A]`.
  have hle_b : finrank K W ≤ b := by
    by_contra hgt
    push Not at hgt
    obtain ⟨w, hw, h0⟩ := hyperbolic_sheet_surjective_of_dim_gt z₀ W (by omega) 0
    exact havoid w hw h0
  by_contra hgt_pred
  push Not at hgt_pred
  have hdimW : finrank K W = b := by omega
  -- Also `z₀ ∉ W` (otherwise `-z₀ ∈ W` gives `Q_b(z₀ + (-z₀)) = 0`).
  have hz₀_notW : z₀ ∉ W := by
    intro hmem
    have h0 := havoid (-z₀) (W.neg_mem hmem)
    rw [add_neg_cancel] at h0
    exact h0 (by simp [hyperbolicQ])
  -- Polar rank of `ω|_W` must be `≤ 1` (since `≥ 2` implies surjectivity!).
  have hrk_le1 : finrank K (LinearMap.range (restrictBilin (hyperbolicPolar K b) W)) ≤ 1 := by
    by_contra hge2
    push Not at hge2
    obtain ⟨w, hw, h0⟩ := hyperbolic_sheet_surjective_of_polar_rank_ge_two z₀ W (by omega) 0
    exact havoid w hw h0
  -- Split by `ringChar K = 2` vs `ringChar K ≠ 2`!
  by_cases hchar2 : (2 : K) = 0
  · -- Characteristic 2: `ω(w, w) = 2 * Q(w) = 0`, so `restrictBilin` is alternating (even rank!),
    -- hence `rk ≤ 1` forces `rk = 0` (`W ⊆ W⊥`, and `dim W = b ⇒ W⊥ = W`)!
    have halt : ∀ w : W, restrictBilin (hyperbolicPolar K b) W w w = 0 := by
      intro w
      change hyperbolicPolar K b w.1 w.1 = 0
      rw [hyperbolicPolar_apply]
      have : dotProduct w.1.1 w.1.2 + dotProduct w.1.1 w.1.2 = (2 : K) * dotProduct w.1.1 w.1.2 := by ring
      rw [this, hchar2, zero_mul]
    have hrk0 : finrank K (LinearMap.range (restrictBilin (hyperbolicPolar K b) W)) = 0 := by
      by_contra hne0
      have hrk1 : finrank K (LinearMap.range (restrictBilin (hyperbolicPolar K b) W)) = 1 := by omega
      -- If rank is 1, pick `u, v ∈ W` with `ω(u, v) ≠ 0`; then `ω(u, ·)` and `ω(v, ·)` are linearly independent!
      have hne_bot : LinearMap.range (restrictBilin (hyperbolicPolar K b) W) ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hrk1; omega
      obtain ⟨_, ⟨u, rfl⟩, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hex_v : ∃ v : W, restrictBilin (hyperbolicPolar K b) W u v ≠ 0 := by
        by_contra hall; push Not at hall; exact hu_ne (LinearMap.ext hall)
      obtain ⟨v, huv⟩ := hex_v
      have hvu : restrictBilin (hyperbolicPolar K b) W v u ≠ 0 := by
        change hyperbolicPolar K b v.1 u.1 ≠ 0
        rw [hyperbolicPolar_symm]
        exact huv
      -- Both `ω u` and `ω v` lie in `range` (dim 1), so they are proportional; evaluating at `u` gives contradiction!
      have hspan_le : Submodule.span K ({restrictBilin (hyperbolicPolar K b) W u} : Set _) ≤
          LinearMap.range (restrictBilin (hyperbolicPolar K b) W) :=
        Submodule.span_le.mpr (by simp)
      have hspan_eq : Submodule.span K ({restrictBilin (hyperbolicPolar K b) W u} : Set _) =
          LinearMap.range (restrictBilin (hyperbolicPolar K b) W) :=
        Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_singleton hu_ne, hrk1])
      have hmem : restrictBilin (hyperbolicPolar K b) W v ∈
          Submodule.span K ({restrictBilin (hyperbolicPolar K b) W u} : Set _) :=
        hspan_eq.symm ▸ ⟨v, rfl⟩
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hval := LinearMap.congr_fun hc u
      simp only [LinearMap.smul_apply, smul_eq_mul, halt u, mul_zero] at hval
      exact hvu hval.symm
    have hW_iso : ∀ u ∈ W, ∀ v ∈ W, hyperbolicPolar K b u v = 0 := by
      have hbot : LinearMap.range (restrictBilin (hyperbolicPolar K b) W) = ⊥ :=
        Submodule.finrank_eq_zero.mp hrk0
      intro u hu v hv
      have h0 : restrictBilin (hyperbolicPolar K b) W ⟨u, hu⟩ = 0 := by
        have hm : restrictBilin (hyperbolicPolar K b) W ⟨u, hu⟩ ∈ (⊥ : Submodule K _) :=
          hbot ▸ ⟨⟨u, hu⟩, rfl⟩
        exact (Submodule.mem_bot (R := K)).mp hm
      exact LinearMap.congr_fun h0 ⟨v, hv⟩
    -- Since `K` is a finite field of char 2, squaring `x ↦ x^2` is a bijection on `K`!
    have hsq_inj : Function.Injective (fun x : K => x ^ 2) := by
      intro x y hxy
      dsimp only at hxy
      have hdiff : (x - y) ^ 2 = 0 := by
        have : (x - y) ^ 2 = x ^ 2 - (2 : K) * x * y + y ^ 2 := by ring
        rw [this, hchar2, zero_mul, zero_mul, sub_zero, hxy]
        have hadd : y ^ 2 + y ^ 2 = (2 : K) * y ^ 2 := by ring
        rw [hadd, hchar2, zero_mul]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
    have hsq_bij : Function.Bijective (fun x : K => x ^ 2) :=
      (Finite.injective_iff_bijective).mp hsq_inj
    let sqEquiv : K ≃ K := Equiv.ofBijective (fun x : K => x ^ 2) hsq_bij
    -- Define the `K`-linear functional `φ : W →ₗ[K] K` by `φ(w) = sqEquiv.symm (Q_b(w))`.
    have hQ_add_W : ∀ u v : W, hyperbolicQ K b (u.1 + v.1) =
        hyperbolicQ K b u.1 + hyperbolicQ K b v.1 := by
      intro u v
      rw [hyperbolicQ_add, hW_iso u.1 u.2 v.1 v.2, add_zero]
    have hsq_add : ∀ x y : K, (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
      intro x y
      have : (x + y) ^ 2 = x ^ 2 + (2 : K) * x * y + y ^ 2 := by ring
      rw [this, hchar2, zero_mul, zero_mul, add_zero]
    let φ : W →ₗ[K] K :=
      { toFun := fun w => sqEquiv.symm (hyperbolicQ K b w.1)
        map_add' := fun u v => by
          apply sqEquiv.injective
          change (sqEquiv.symm (hyperbolicQ K b (u.1 + v.1))) ^ 2 =
            (sqEquiv.symm (hyperbolicQ K b u.1) + sqEquiv.symm (hyperbolicQ K b v.1)) ^ 2
          rw [hsq_add]
          have h1 : (sqEquiv.symm (hyperbolicQ K b (u.1 + v.1))) ^ 2 = hyperbolicQ K b (u.1 + v.1) :=
            sqEquiv.apply_symm_apply _
          have h2 : (sqEquiv.symm (hyperbolicQ K b u.1)) ^ 2 = hyperbolicQ K b u.1 :=
            sqEquiv.apply_symm_apply _
          have h3 : (sqEquiv.symm (hyperbolicQ K b v.1)) ^ 2 = hyperbolicQ K b v.1 :=
            sqEquiv.apply_symm_apply _
          rw [h1, h2, h3, hQ_add_W]
        map_smul' := fun c w => by
          apply sqEquiv.injective
          change (sqEquiv.symm (hyperbolicQ K b (c • w.1))) ^ 2 =
            (c * sqEquiv.symm (hyperbolicQ K b w.1)) ^ 2
          rw [mul_pow]
          have h1 : (sqEquiv.symm (hyperbolicQ K b (c • w.1))) ^ 2 = hyperbolicQ K b (c • w.1) :=
            sqEquiv.apply_symm_apply _
          have h2 : (sqEquiv.symm (hyperbolicQ K b w.1)) ^ 2 = hyperbolicQ K b w.1 :=
            sqEquiv.apply_symm_apply _
          rw [h1, h2, hyperbolicQ_smul] }
    by_cases hφ0 : φ = 0
    · -- `Q_b|_W = 0`, so `Q_b(z₀ + w) = Q_b(z₀) + ω(z₀, w)` is affine-linear on `W`.
      have hQW0 : ∀ w ∈ W, hyperbolicQ K b w = 0 := by
        intro w hw
        have h1 : sqEquiv.symm (hyperbolicQ K b w) = 0 := LinearMap.congr_fun hφ0 ⟨w, hw⟩
        have h2 := congrArg sqEquiv h1
        rw [sqEquiv.apply_symm_apply] at h2
        simpa [sqEquiv] using h2
      by_cases hz_perp : z₀ ∈ hypPerp W
      · -- `W ≤ hypPerp W` and `dim W = b = dim (hypPerp W)`, so `hypPerp W = W`, contradicting `z₀ ∉ W`!
        have hW_eq : W = hypPerp W :=
          Submodule.eq_of_le_of_finrank_eq (fun u hu v hv => hW_iso u hu v hv) (by
            have h := finrank_add_finrank_hypPerp W; omega)
        exact hz₀_notW (hW_eq ▸ hz_perp)
      · -- Pick `w ∈ W` with `ω(z₀, w) ≠ 0`, then `Q_b(z₀ + c • w) = 0` for `c = -Q_b(z₀) / ω(z₀, w)`.
        have hex : ∃ w ∈ W, hyperbolicPolar K b z₀ w ≠ 0 := by
          by_contra hall; push Not at hall; exact hz_perp hall
        obtain ⟨w, hw, hne⟩ := hex
        let c : K := -(hyperbolicQ K b z₀) * (hyperbolicPolar K b z₀ w)⁻¹
        have h0 : hyperbolicQ K b (z₀ + c • w) = 0 := by
          rw [hyperbolicQ_add, hQW0 (c • w) (W.smul_mem c hw), add_zero, map_smul, smul_eq_mul]
          simp [c, mul_assoc, inv_mul_cancel₀ hne]
        exact havoid (c • w) (W.smul_mem c hw) h0
    · -- `φ ≠ 0`: `W₀ = map W.subtype (ker φ)` is totally singular of dim `b - 1`!
      let W₀ : Submodule K ((Fin b → K) × (Fin b → K)) := (LinearMap.ker φ).map W.subtype
      have hW₀_le : W₀ ≤ W := by
        rintro _ ⟨w, _, rfl⟩; exact w.2
      have hdim_ker : finrank K (LinearMap.ker φ) = b - 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        have hrg1 : finrank K (LinearMap.range φ) = 1 := by
          have hle1 : finrank K (LinearMap.range φ) ≤ 1 := by
            have := Submodule.finrank_le (LinearMap.range φ)
            simpa [Module.finrank_self] using this
          have hne0 : finrank K (LinearMap.range φ) ≠ 0 := by
            intro h0
            have hbot := Submodule.finrank_eq_zero.mp h0
            apply hφ0; ext w
            exact (Submodule.mem_bot (R := K)).mp (hbot ▸ ⟨w, rfl⟩)
          omega
        omega
      have hdimW₀ : finrank K W₀ = b - 1 := by
        rw [Submodule.finrank_map_subtype_eq, hdim_ker]
      have hQ0 : ∀ u ∈ W₀, hyperbolicQ K b u = 0 := by
        rintro _ ⟨w, hw, rfl⟩
        have h1 : sqEquiv.symm (hyperbolicQ K b w.1) = 0 := hw
        have h2 := congrArg sqEquiv h1
        rw [sqEquiv.apply_symm_apply] at h2
        simpa [sqEquiv] using h2
      have hω0 : ∀ u ∈ W₀, ∀ v ∈ W₀, hyperbolicPolar K b u v = 0 :=
        fun u hu v hv => hW_iso u (hW₀_le hu) v (hW₀_le hv)
      -- Check `z₀ ∈ hypPerp W₀`: if not, some `u ∈ W₀` has `ω(z₀, u) ≠ 0`, hitting `0`!
      have hz₀_perp : z₀ ∈ hypPerp W₀ := by
        intro u hu
        by_contra hne
        let c : K := -(hyperbolicQ K b z₀) * (hyperbolicPolar K b z₀ u)⁻¹
        have h0 : hyperbolicQ K b (z₀ + c • u) = 0 := by
          rw [hyperbolicQ_add, hQ0 (c • u) (W₀.smul_mem c hu), add_zero, map_smul, smul_eq_mul]
          simp [c, mul_assoc, inv_mul_cancel₀ hne]
        exact havoid (c • u) (W.smul_mem c (hW₀_le hu)) h0
      -- Pick `wstar ∈ W \ W₀`:
      have hex_w : ∃ w : W, φ w ≠ 0 := by
        by_contra hall; push Not at hall; exact hφ0 (LinearMap.ext hall)
      obtain ⟨wstar, hw_ne⟩ := hex_w
      have hw_not : wstar.1 ∉ W₀ := by
        rintro ⟨w', hw', heq⟩
        have : w' = wstar := Subtype.ext heq
        subst this
        exact hw_ne hw'
      have hQw : hyperbolicQ K b wstar.1 ≠ 0 := by
        intro h0
        apply hw_ne
        change sqEquiv.symm (hyperbolicQ K b wstar.1) = 0
        rw [h0]
        apply sqEquiv.injective
        rw [sqEquiv.apply_symm_apply]
        simp [sqEquiv]
      have hw_perp : wstar.1 ∈ hypPerp W₀ :=
        fun u hu => hW_iso wstar.1 wstar.2 u (hW₀_le hu)
      have hz₀_not : z₀ ∉ W₀ ⊔ Submodule.span K {wstar.1} := by
        intro hm
        have hsub : W₀ ⊔ Submodule.span K {wstar.1} ≤ W :=
          sup_le hW₀_le (Submodule.span_le.mpr (by simp))
        exact hz₀_notW (hsub hm)
      exact totSing_perp_no_avoiding_line hb W₀ hdimW₀ hQ0 hω0 z₀ wstar.1 hz₀_perp hw_perp
        hw_not hz₀_not hQw (fun t => havoid (t • wstar.1) (W.smul_mem t wstar.2))
  · -- Odd characteristic (`(2 : K) ≠ 0`): `2 * Q_b(u) = ω(u, u)`, so `ker(ω|_W)` is totally singular!
    let R : Submodule K ((Fin b → K) × (Fin b → K)) :=
      (LinearMap.ker (restrictBilin (hyperbolicPolar K b) W)).map W.subtype
    have hR_le : R ≤ W := by rintro _ ⟨w, _, rfl⟩; exact w.2
    have hR_iso : ∀ u ∈ R, ∀ v ∈ W, hyperbolicPolar K b u v = 0 := by
      rintro _ ⟨u, hu, rfl⟩ v hv
      exact LinearMap.congr_fun hu ⟨v, hv⟩
    have hQR0 : ∀ u ∈ R, hyperbolicQ K b u = 0 := by
      intro u hu
      have h2Q : (2 : K) * hyperbolicQ K b u = 0 := by
        have h := hR_iso u hu u (hR_le hu)
        rw [hyperbolicPolar_apply] at h
        have h2 : (2 : K) * hyperbolicQ K b u = dotProduct u.1 u.2 + dotProduct u.1 u.2 := by
          simp only [hyperbolicQ]; ring
        rw [h2]; exact h
      exact (mul_eq_zero.mp h2Q).resolve_left hchar2
    have hz₀_perpR : z₀ ∈ hypPerp R := by
      intro u hu
      by_contra hne
      let c : K := -(hyperbolicQ K b z₀) * (hyperbolicPolar K b z₀ u)⁻¹
      have h0 : hyperbolicQ K b (z₀ + c • u) = 0 := by
        rw [hyperbolicQ_add, hQR0 (c • u) (R.smul_mem c hu), add_zero, map_smul, smul_eq_mul]
        simp [c, mul_assoc, inv_mul_cancel₀ hne]
      exact havoid (c • u) (W.smul_mem c (hR_le hu)) h0
    have hrn := LinearMap.finrank_range_add_finrank_ker (restrictBilin (hyperbolicPolar K b) W)
    have hdimR : finrank K R = finrank K (LinearMap.ker (restrictBilin (hyperbolicPolar K b) W)) :=
      Submodule.finrank_map_subtype_eq _ _
    by_cases hrk0 : finrank K (LinearMap.range (restrictBilin (hyperbolicPolar K b) W)) = 0
    · -- `R = W` (`dim R = b`), so `W = hypPerp W`, contradicting `z₀ ∉ W`!
      have hReq : R = W := Submodule.eq_of_le_of_finrank_eq hR_le (by omega)
      have hW_eq : W = hypPerp W :=
        Submodule.eq_of_le_of_finrank_eq (fun u hu v hv => hR_iso u (hReq.symm ▸ hu) v hv) (by
          have h := finrank_add_finrank_hypPerp W; omega)
      exact hz₀_notW (hW_eq ▸ (hReq ▸ hz₀_perpR))
    · -- `rank(ω|_W) = 1`, so `dim R = b - 1` and `R` is totally singular!
      have hdimR_eq : finrank K R = b - 1 := by omega
      have hR_lt : R ≠ W := by intro h; rw [h, hdimW] at hdimR_eq; omega
      have hex_w : ∃ w ∈ W, w ∉ R := by
        by_contra hall; push Not at hall
        exact hR_lt (le_antisymm hR_le hall)
      obtain ⟨wstar, hwW, hw_not⟩ := hex_w
      have hw_perp : wstar ∈ hypPerp R := fun u hu => by
        rw [hyperbolicPolar_symm]; exact hR_iso u hu wstar hwW
      -- Show `Q_b(wstar) ≠ 0` (since `W = R ⊕ K•wstar`, if `ω(wstar, wstar) = 0` then `wstar ∈ R`!).
      have hQw : hyperbolicQ K b wstar ≠ 0 := by
        intro hQ0
        have hww : hyperbolicPolar K b wstar wstar = 0 := by
          rw [hyperbolicPolar_apply]
          have : dotProduct wstar.1 wstar.2 + dotProduct wstar.1 wstar.2 =
              (2 : K) * hyperbolicQ K b wstar := by simp [hyperbolicQ]; ring
          rw [this, hQ0, mul_zero]
        -- `W = R ⊔ span {wstar}` by dimension count!
        have hinf : R ⊓ Submodule.span K {wstar} = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro x ⟨hxR, hxS⟩
          change x ∈ Submodule.span K {wstar} at hxS
          rw [Submodule.mem_span_singleton] at hxS
          obtain ⟨c, rfl⟩ := hxS
          by_cases hc : c = 0
          · simp [hc]
          · exfalso
            have := R.smul_mem c⁻¹ hxR
            exact hw_not (by simpa [inv_smul_smul₀ hc] using this)
        have hdim_sup : finrank K ↥(R ⊔ Submodule.span K {wstar}) = b := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq R (Submodule.span K {wstar})
          rw [hinf, finrank_bot, add_zero, hdimR_eq,
            finrank_span_singleton (fun (h : wstar = 0) => hw_not (h ▸ R.zero_mem))] at h
          omega
        have hW_eq : R ⊔ Submodule.span K {wstar} = W :=
          Submodule.eq_of_le_of_finrank_eq
            (sup_le hR_le (Submodule.span_le.mpr (by simpa using hwW))) (by omega)
        -- Thus `ω(wstar, v) = 0` for ALL `v ∈ W`, meaning `wstar ∈ R`, contradiction!
        have hw_in_R : wstar ∈ R := by
          refine ⟨⟨wstar, hwW⟩, ?_, rfl⟩
          ext ⟨v, hv⟩
          have hv' : v ∈ R ⊔ Submodule.span K {wstar} := hW_eq.symm ▸ hv
          rcases Submodule.mem_sup.mp hv' with ⟨u, hu, y, hy, rfl⟩
          rw [Submodule.mem_span_singleton] at hy
          obtain ⟨c, rfl⟩ := hy
          change hyperbolicPolar K b wstar (u + c • wstar) = 0
          rw [map_add, map_smul, smul_eq_mul, hww, mul_zero, add_zero, hyperbolicPolar_symm,
            hR_iso u hu wstar hwW]
        exact hw_not hw_in_R
      have hz₀_not : z₀ ∉ R ⊔ Submodule.span K {wstar} := by
        intro hm
        have hsub : R ⊔ Submodule.span K {wstar} ≤ W :=
          sup_le hR_le (Submodule.span_le.mpr (by simpa using hwW))
        exact hz₀_notW (hsub hm)
      exact totSing_perp_no_avoiding_line hb R hdimR_eq hQR0
        (fun u hu v hv => hR_iso u hu v (hR_le hv)) z₀ wstar hz₀_perpR hw_perp hw_not hz₀_not hQw
        (fun t => havoid (t • wstar) (W.smul_mem t hwW))

/-- **Matching Upper Witness (`dim W = b - 1` avoiding `0`):**
Over every field `K` and every `b ≥ 1`, taking `z₀ = (e₀, e₀)` and `W = {(x, 0) | x 0 = 0}` gives
an affine subspace of exact dimension `b - 1` on which `Q_b ≡ 1 ≠ 0` (avoiding `0`). -/
theorem hyperbolic_zero_avoiding_dim_pred (K : Type*) [Field K] {b : ℕ} (hb : 1 ≤ b) :
    ∃ (z₀ : (Fin b → K) × (Fin b → K)) (W : Submodule K ((Fin b → K) × (Fin b → K))),
      finrank K W = b - 1 ∧ ∀ w ∈ W, hyperbolicQ K b (z₀ + w) ≠ 0 := by
  let i₀ : Fin b := ⟨0, by omega⟩
  let z₀ : (Fin b → K) × (Fin b → K) := (Pi.single i₀ 1, Pi.single i₀ 1)
  let W : Submodule K ((Fin b → K) × (Fin b → K)) :=
    { carrier := { z | z.2 = 0 ∧ z.1 i₀ = 0 }
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun {a c} ha hc => ⟨by simp [ha.1, hc.1], by simp [ha.2, hc.2]⟩
      smul_mem' := fun c {a} ha => ⟨by simp [ha.1], by simp [ha.2]⟩ }
  let L : (Fin b → K) →ₗ[K] K := LinearMap.proj i₀
  have hker_dim : finrank K (LinearMap.ker L) = b - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hsurj : Function.Surjective L := fun c => ⟨Pi.single i₀ c, by simp [L]⟩
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_pi_fintype] at hrn
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hrn
    omega
  let e : W ≃ₗ[K] LinearMap.ker L :=
    { toFun := fun z => ⟨z.1.1, z.2.2⟩
      invFun := fun x => ⟨(x.1, 0), ⟨rfl, x.2⟩⟩
      left_inv := fun ⟨⟨x, y⟩, ⟨hy, _⟩⟩ => by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · exact (show y = 0 from hy).symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨z₀, W, ?_, ?_⟩
  · rw [e.finrank_eq, hker_dim]
  · intro ⟨x, y⟩ ⟨hy, hx⟩
    change y = 0 at hy
    change x i₀ = 0 at hx
    simp only [hyperbolicQ, z₀, Prod.fst_add, Prod.snd_add, hy, add_zero, dotProduct_single,
      mul_one, Pi.add_apply, Pi.single_eq_same, hx]
    exact one_ne_zero

end HyperbolicExact

/-! ## Section 2 `[ADVANCE 2]`: Exact `𝔽₂` Sheet-Cover Tightness, Kerdock Spread & Disjoint-Partition Separation -/

section BinaryExactCovers

private lemma zmod2_mul_self (c : ZMod 2) : c * c = c := by fin_cases c <;> rfl
private lemma zmod2_add_self (c : ZMod 2) : c + c = 0 := by fin_cases c <;> rfl
private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

/-- The finite point set of an affine sheet `z₀ + W` in a finite vector space `V`. -/
noncomputable def affineSheetSet {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    (z₀ : V) (W : Submodule K V) : Finset V := by
  classical
  exact Finset.univ.filter fun z : V => z - z₀ ∈ W

lemma mem_affineSheetSet {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    (z₀ : V) (W : Submodule K V) (z : V) :
    z ∈ affineSheetSet z₀ W ↔ z - z₀ ∈ W := by
  classical
  simp [affineSheetSet]

lemma card_affineSheetSet {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] (z₀ : V) (W : Submodule K V) :
    (affineSheetSet z₀ W).card = Fintype.card K ^ finrank K W := by
  classical
  have heq : affineSheetSet z₀ W =
      (Finset.univ.filter fun w : V => w ∈ W).image (fun w => z₀ + w) := by
    ext z
    simp only [mem_affineSheetSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hz; exact ⟨z - z₀, hz, add_sub_cancel z₀ z⟩
    · rintro ⟨w, hw, rfl⟩; simpa using hw
  rw [heq, Finset.card_image_of_injective _ (add_right_injective z₀)]
  rw [← Fintype.card_subtype (fun w : V => w ∈ W)]
  exact Module.card_eq_pow_finrank (K := K) (V := W)

/-- For any nonzero `y : Fin b → ZMod 2`, the hyperplane `{x | x · y = c}` has cardinality `2^(b-1)`. -/
lemma card_dotProduct_eq_f2 {b : ℕ} (hb : 1 ≤ b) (y : Fin b → ZMod 2) (hy : y ≠ 0) (c : ZMod 2) :
    (Finset.univ.filter fun x : Fin b → ZMod 2 => dotProduct x y = c).card = 2 ^ (b - 1) := by
  classical
  let L : (Fin b → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => dotProduct x y
      map_add' := fun x₁ x₂ => add_dotProduct x₁ x₂ y
      map_smul' := fun a x => smul_dotProduct a x y }
  have hex : ∃ i : Fin b, y i ≠ 0 := by
    by_contra hall; push Not at hall; exact hy (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hsurj : Function.Surjective L := by
    intro t
    refine ⟨Pi.single i (t * (y i)⁻¹), ?_⟩
    change dotProduct (Pi.single i (t * (y i)⁻¹)) y = t
    rw [single_dotProduct, mul_assoc, inv_mul_cancel₀ hi, mul_one]
  obtain ⟨x₀, hx₀⟩ := hsurj c
  have hker_dim : finrank (ZMod 2) (LinearMap.ker L) = b - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_pi_fintype] at hrn
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hrn
    omega
  have hset : (Finset.univ.filter fun x : Fin b → ZMod 2 => dotProduct x y = c) =
      affineSheetSet x₀ (LinearMap.ker L) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_affineSheetSet, LinearMap.mem_ker]
    change dotProduct x y = c ↔ L (x - x₀) = 0
    rw [map_sub, hx₀, sub_eq_zero]
    rfl
  rw [hset, card_affineSheetSet, ZMod.card, hker_dim]

/-- Exact cardinality of `Q_b⁻¹(1)` in `𝔽₂^{2b}`: `2^(2b - 1) - 2^(b - 1)`. -/
lemma ip_f2_fiber1_card {b : ℕ} (hb : 1 ≤ b) :
    (Finset.univ.filter fun z : (Fin b → ZMod 2) × (Fin b → ZMod 2) =>
      hyperbolicQ (ZMod 2) b z = 1).card = 2 ^ (2 * b - 1) - 2 ^ (b - 1) := by
  classical
  have hslice : (Finset.univ.filter fun z : (Fin b → ZMod 2) × (Fin b → ZMod 2) =>
      hyperbolicQ (ZMod 2) b z = 1).card =
      ∑ y : Fin b → ZMod 2,
        (Finset.univ.filter fun x : Fin b → ZMod 2 => dotProduct x y = 1).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_filter]
    rfl
  rw [hslice, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin b → ZMod 2))]
  have hzero : (Finset.univ.filter fun x : Fin b → ZMod 2 => dotProduct x 0 = 1).card = 0 := by
    simp
  rw [hzero, zero_add]
  have hne : ∀ y ∈ Finset.univ.erase (0 : Fin b → ZMod 2),
      (Finset.univ.filter fun x : Fin b → ZMod 2 => dotProduct x y = 1).card = 2 ^ (b - 1) :=
    fun y hy => card_dotProduct_eq_f2 hb y (Finset.ne_of_mem_erase hy) 1
  rw [Finset.sum_congr rfl hne, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi]
  simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : (2 ^ b - 1) * 2 ^ (b - 1) = 2 ^ b * 2 ^ (b - 1) - 1 * 2 ^ (b - 1) :=
    Nat.sub_mul (2 ^ b) 1 (2 ^ (b - 1))
  rw [h1, one_mul, ← pow_add, show b + (b - 1) = 2 * b - 1 by omega]

/-- Exact cardinality of `Q_b⁻¹(0)` in `𝔽₂^{2b}`: `2^(2b - 1) + 2^(b - 1)`. -/
lemma ip_f2_fiber0_card {b : ℕ} (hb : 1 ≤ b) :
    (Finset.univ.filter fun z : (Fin b → ZMod 2) × (Fin b → ZMod 2) =>
      hyperbolicQ (ZMod 2) b z = 0).card = 2 ^ (2 * b - 1) + 2 ^ (b - 1) := by
  classical
  have htot : (Finset.univ.filter fun z : (Fin b → ZMod 2) × (Fin b → ZMod 2) =>
      hyperbolicQ (ZMod 2) b z = 0).card +
      (Finset.univ.filter fun z : (Fin b → ZMod 2) × (Fin b → ZMod 2) =>
      hyperbolicQ (ZMod 2) b z = 1).card = 2 ^ (2 * b) := by
    have hdisj : Disjoint
        (Finset.univ.filter fun z : (Fin b → ZMod 2) × (Fin b → ZMod 2) =>
          hyperbolicQ (ZMod 2) b z = 0)
        (Finset.univ.filter fun z : (Fin b → ZMod 2) × (Fin b → ZMod 2) =>
          hyperbolicQ (ZMod 2) b z = 1) := by
      rw [Finset.disjoint_filter]
      intro z _ h0 h1; rw [h0] at h1; exact zero_ne_one h1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (Finset.univ.filter fun z : (Fin b → ZMod 2) × (Fin b → ZMod 2) =>
        hyperbolicQ (ZMod 2) b z = 0) ∪
        (Finset.univ.filter fun z : (Fin b → ZMod 2) × (Fin b → ZMod 2) =>
        hyperbolicQ (ZMod 2) b z = 1) = Finset.univ := by
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact zmod2_eq_zero_or_one (hyperbolicQ (ZMod 2) b z)
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_pi]
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_add, show b + b = 2 * b by omega]
  rw [ip_f2_fiber1_card hb] at htot
  have h2b : 2 ^ (2 * b) = 2 ^ (2 * b - 1) + 2 ^ (2 * b - 1) := by
    conv_lhs => rw [show 2 * b = (2 * b - 1) + 1 by omega, pow_succ]
    omega
  have hle : 2 ^ (b - 1) ≤ 2 ^ (2 * b - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- **`[ADVANCE 2A]` Exact Minimum Affine Cover of `Q_b⁻¹(1)` (Lower Bound: `≥ 2^b - 1`, ALL `b ≥ 1`):**
Every cover of `Q_b⁻¹(1)` by affine sheets contained in `Q_b⁻¹(1)` has size `≥ 2^b - 1`. -/
theorem ip_f2_fiber1_cover_lb {b : ℕ} (hb : 1 ≤ b)
    {ι : Type*} (I : Finset ι)
    (zOf : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (WOf : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hsub : ∀ α ∈ I, ∀ w ∈ WOf α, hyperbolicQ (ZMod 2) b (zOf α + w) = 1)
    (hcover : ∀ z : (Fin b → ZMod 2) × (Fin b → ZMod 2),
      hyperbolicQ (ZMod 2) b z = 1 → ∃ α ∈ I, z ∈ affineSheetSet (zOf α) (WOf α)) :
    2 ^ b - 1 ≤ I.card := by
  classical
  have hsize : ∀ α ∈ I, (affineSheetSet (zOf α) (WOf α)).card ≤ 2 ^ (b - 1) := by
    intro α hα
    rw [card_affineSheetSet, ZMod.card]
    have hdim := hyperbolic_zero_avoiding_dim_le (K := ZMod 2) hb (zOf α) (WOf α)
      (fun w hw => by rw [hsub α hα w hw]; exact one_ne_zero)
    exact Nat.pow_le_pow_right (by omega) hdim
  have hinc : (Finset.univ.filter fun z : (Fin b → ZMod 2) × (Fin b → ZMod 2) =>
      hyperbolicQ (ZMod 2) b z = 1) ⊆ I.biUnion (fun α => affineSheetSet (zOf α) (WOf α)) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨α, hα, hmem⟩ := hcover z hz.2
    exact Finset.mem_biUnion.mpr ⟨α, hα, hmem⟩
  have h1 : 2 ^ (2 * b - 1) - 2 ^ (b - 1) ≤ I.card * 2 ^ (b - 1) := by
    calc 2 ^ (2 * b - 1) - 2 ^ (b - 1)
        = (Finset.univ.filter fun z : (Fin b → ZMod 2) × (Fin b → ZMod 2) =>
            hyperbolicQ (ZMod 2) b z = 1).card := (ip_f2_fiber1_card hb).symm
      _ ≤ (I.biUnion (fun α => affineSheetSet (zOf α) (WOf α))).card := Finset.card_le_card hinc
      _ ≤ ∑ α ∈ I, (affineSheetSet (zOf α) (WOf α)).card := Finset.card_biUnion_le
      _ ≤ ∑ _α ∈ I, 2 ^ (b - 1) := Finset.sum_le_sum hsize
      _ = I.card * 2 ^ (b - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hfact : (2 ^ b - 1) * 2 ^ (b - 1) = 2 ^ (2 * b - 1) - 2 ^ (b - 1) := by
    rw [Nat.sub_mul, one_mul, ← pow_add, show b + (b - 1) = 2 * b - 1 by omega]
  rw [← hfact] at h1
  exact Nat.le_of_mul_le_mul_right h1 (by positivity)

/-- **Matching Upper Construction for `Q_b⁻¹(1)` (EXACT Disjoint Partition of size `2^b - 1`, ALL `b ≥ 1`):**
Partitioning `Q_b⁻¹(1)` by nonzero `y ∈ 𝔽₂^b \ {0}` gives `2^b - 1` pairwise-disjoint
`(b - 1)`-dimensional affine sheets exactly covering `Q_b⁻¹(1)`. -/
theorem ip_f2_fiber1_partition_exact {b : ℕ} :
    ∃ (I : Finset (Fin b → ZMod 2))
      (zOf : (Fin b → ZMod 2) → (Fin b → ZMod 2) × (Fin b → ZMod 2))
      (WOf : (Fin b → ZMod 2) → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2))),
      I.card = 2 ^ b - 1 ∧
      (∀ y ∈ I, ∀ w ∈ WOf y, hyperbolicQ (ZMod 2) b (zOf y + w) = 1) ∧
      (∀ y₁ ∈ I, ∀ y₂ ∈ I, y₁ ≠ y₂ →
        Disjoint (affineSheetSet (zOf y₁) (WOf y₁)) (affineSheetSet (zOf y₂) (WOf y₂))) ∧
      (∀ z : (Fin b → ZMod 2) × (Fin b → ZMod 2),
        hyperbolicQ (ZMod 2) b z = 1 → ∃ y ∈ I, z ∈ affineSheetSet (zOf y) (WOf y)) := by
  classical
  let I : Finset (Fin b → ZMod 2) := Finset.univ.erase 0
  have hx0 : ∀ y : Fin b → ZMod 2, y ≠ 0 → ∃ x : Fin b → ZMod 2, dotProduct x y = 1 := by
    intro y hy
    have hex : ∃ i : Fin b, y i ≠ 0 := by
      by_contra hall; push Not at hall; exact hy (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hyi : y i = 1 := by
      generalize y i = v at hi; fin_cases v <;> [exact absurd rfl hi; rfl]
    refine ⟨Pi.single i 1, ?_⟩
    rw [single_dotProduct, one_mul, hyi]
  let zOf : (Fin b → ZMod 2) → (Fin b → ZMod 2) × (Fin b → ZMod 2) := fun y =>
    if hy : y = 0 then 0 else (Classical.choose (hx0 y hy), y)
  let WOf : (Fin b → ZMod 2) → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)) :=
    fun y =>
      { carrier := { w | w.2 = 0 ∧ dotProduct w.1 y = 0 }
        zero_mem' := ⟨rfl, zero_dotProduct y⟩
        add_mem' := fun {a c} ha hc =>
          ⟨by change a.2 + c.2 = 0; rw [show a.2 = 0 from ha.1, show c.2 = 0 from hc.1, add_zero],
           by change dotProduct (a.1 + c.1) y = 0; rw [add_dotProduct, ha.2, hc.2, add_zero]⟩
        smul_mem' := fun c {a} ha =>
          ⟨by change c • a.2 = 0; rw [show a.2 = 0 from ha.1, smul_zero],
           by change dotProduct (c • a.1) y = 0; rw [smul_dotProduct, ha.2, smul_zero]⟩ }
  refine ⟨I, zOf, WOf, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi]
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro y hy w hw
    have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
    have hzx : dotProduct (Classical.choose (hx0 y hy0)) y = 1 := Classical.choose_spec (hx0 y hy0)
    have hwy : w.2 = 0 := hw.1
    have hwx : dotProduct w.1 y = 0 := hw.2
    have hzOf_eq : zOf y = (Classical.choose (hx0 y hy0), y) := by simp [zOf, hy0]
    rw [hzOf_eq]
    simp only [hyperbolicQ, Prod.fst_add, Prod.snd_add, hwy, add_zero, add_dotProduct, hzx, hwx]
  · intro y₁ hy₁ y₂ hy₂ hne
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [mem_affineSheetSet] at hz₁ hz₂
    have hy₁0 : y₁ ≠ 0 := Finset.ne_of_mem_erase hy₁
    have hy₂0 : y₂ ≠ 0 := Finset.ne_of_mem_erase hy₂
    have hzOf₁ : zOf y₁ = (Classical.choose (hx0 y₁ hy₁0), y₁) := by simp [zOf, hy₁0]
    have hzOf₂ : zOf y₂ = (Classical.choose (hx0 y₂ hy₂0), y₂) := by simp [zOf, hy₂0]
    have h1 : z.2 - y₁ = 0 := by simpa [hzOf₁] using hz₁.1
    have h2 : z.2 - y₂ = 0 := by simpa [hzOf₂] using hz₂.1
    exact hne ((sub_eq_zero.mp h1).symm.trans (sub_eq_zero.mp h2))
  · intro ⟨x, y⟩ hxy
    have hy0 : y ≠ 0 := by
      intro h0; subst h0; simp [hyperbolicQ] at hxy
    refine ⟨y, Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ y⟩, ?_⟩
    rw [mem_affineSheetSet]
    have hzx : dotProduct (Classical.choose (hx0 y hy0)) y = 1 := Classical.choose_spec (hx0 y hy0)
    have hzOf_eq : zOf y = (Classical.choose (hx0 y hy0), y) := by simp [zOf, hy0]
    constructor
    · change y - (zOf y).2 = 0
      rw [hzOf_eq]; exact sub_self y
    · change dotProduct (x - (zOf y).1) y = 0
      rw [hzOf_eq, sub_dotProduct, hzx]
      change hyperbolicQ (ZMod 2) b (x, y) - 1 = 0
      rw [hxy, sub_self]

/-- **`[ADVANCE 2B-1]` Lower Bound on Affine Sheet Covers of `Q_b⁻¹(0)` (`≥ 2^{b-1} + 1`, ALL `b ≥ 1`):** -/
theorem ip_f2_fiber0_cover_lb {b : ℕ} (hb : 1 ≤ b)
    {ι : Type*} (I : Finset ι)
    (zOf : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (WOf : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hsub : ∀ α ∈ I, ∀ w ∈ WOf α, hyperbolicQ (ZMod 2) b (zOf α + w) = 0)
    (hcover : ∀ z : (Fin b → ZMod 2) × (Fin b → ZMod 2),
      hyperbolicQ (ZMod 2) b z = 0 → ∃ α ∈ I, z ∈ affineSheetSet (zOf α) (WOf α)) :
    2 ^ (b - 1) + 1 ≤ I.card := by
  classical
  have hsize : ∀ α ∈ I, (affineSheetSet (zOf α) (WOf α)).card ≤ 2 ^ b := by
    intro α hα
    rw [card_affineSheetSet, ZMod.card]
    have hdim : finrank (ZMod 2) (WOf α) ≤ b := by
      by_contra hgt; push Not at hgt
      obtain ⟨w, hw, h1⟩ := hyperbolic_sheet_surjective_of_dim_gt (K := ZMod 2) (zOf α) (WOf α)
        (by omega) 1
      rw [hsub α hα w hw] at h1
      exact zero_ne_one h1
    exact Nat.pow_le_pow_right (by omega) hdim
  have hinc : (Finset.univ.filter fun z : (Fin b → ZMod 2) × (Fin b → ZMod 2) =>
      hyperbolicQ (ZMod 2) b z = 0) ⊆ I.biUnion (fun α => affineSheetSet (zOf α) (WOf α)) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨α, hα, hmem⟩ := hcover z hz.2
    exact Finset.mem_biUnion.mpr ⟨α, hα, hmem⟩
  have h1 : 2 ^ (2 * b - 1) + 2 ^ (b - 1) ≤ I.card * 2 ^ b := by
    calc 2 ^ (2 * b - 1) + 2 ^ (b - 1)
        = (Finset.univ.filter fun z : (Fin b → ZMod 2) × (Fin b → ZMod 2) =>
            hyperbolicQ (ZMod 2) b z = 0).card := (ip_f2_fiber0_card hb).symm
      _ ≤ (I.biUnion (fun α => affineSheetSet (zOf α) (WOf α))).card := Finset.card_le_card hinc
      _ ≤ ∑ α ∈ I, (affineSheetSet (zOf α) (WOf α)).card := Finset.card_biUnion_le
      _ ≤ ∑ _α ∈ I, 2 ^ b := Finset.sum_le_sum hsize
      _ = I.card * 2 ^ b := by rw [Finset.sum_const, smul_eq_mul]
  have hpow : 2 ^ (2 * b - 1) = 2 ^ (b - 1) * 2 ^ b := by
    rw [← pow_add, show (b - 1) + b = 2 * b - 1 by omega]
  have hpos : 0 < 2 ^ (b - 1) := by positivity
  have hlt : 2 ^ (b - 1) * 2 ^ b < I.card * 2 ^ b := by omega
  have hgt : 2 ^ (b - 1) < I.card := Nat.lt_of_mul_lt_mul_right hlt
  omega

/-- **`[ADVANCE 2B-2]` Pairwise Non-Disjointness of Maximal (`b`-Dimensional) Affine Sheets in `Q_b⁻¹(0)`:**
For EVERY `b ≥ 1`, ANY two `b`-dimensional affine sheets `z₁ + W₁` and `z₂ + W₂` lying inside
`Q_b⁻¹(0) ⊆ 𝔽₂^{2b}` MUST have **nonempty intersection**! -/
theorem ip_f2_dim_b_sheets_nonempty_inter {b : ℕ}
    (z₁ z₂ : (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (W₁ W₂ : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hdim₁ : finrank (ZMod 2) W₁ = b) (hdim₂ : finrank (ZMod 2) W₂ = b)
    (hQ₁ : ∀ w ∈ W₁, hyperbolicQ (ZMod 2) b (z₁ + w) = 0)
    (hQ₂ : ∀ w ∈ W₂, hyperbolicQ (ZMod 2) b (z₂ + w) = 0) :
    ∃ z : (Fin b → ZMod 2) × (Fin b → ZMod 2), z - z₁ ∈ W₁ ∧ z - z₂ ∈ W₂ := by
  -- Every `b`-dim sheet in `Q_b⁻¹(0)` has totally isotropic `W_i`, hence `W_i = hypPerp W_i`!
  have hiso : ∀ (z₀ : (Fin b → ZMod 2) × (Fin b → ZMod 2))
      (W : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2))),
      (∀ w ∈ W, hyperbolicQ (ZMod 2) b (z₀ + w) = 0) →
      W ≤ hypPerp W := by
    intro z₀ W hQ u hu v hv
    have h0 := hQ 0 W.zero_mem
    have hu0 := hQ u hu
    have hv0 := hQ v hv
    have huv0 := hQ (u + v) (W.add_mem hu hv)
    rw [add_zero] at h0
    have hexp : hyperbolicQ (ZMod 2) b (z₀ + (u + v)) =
        hyperbolicQ (ZMod 2) b (z₀ + u) + hyperbolicQ (ZMod 2) b (z₀ + v) -
        hyperbolicQ (ZMod 2) b z₀ + hyperbolicPolar (ZMod 2) b u v := by
      have h1 : z₀ + (u + v) = (z₀ + u) + v := by abel
      rw [h1, hyperbolicQ_add (z₀ + u) v, hyperbolicQ_add z₀ u, hyperbolicQ_add z₀ v,
        map_add, LinearMap.add_apply]
      ring
    rw [huv0, hu0, hv0, h0] at hexp
    simpa using hexp.symm
  have hW₁_eq : W₁ = hypPerp W₁ :=
    Submodule.eq_of_le_of_finrank_eq (hiso z₁ W₁ hQ₁) (by
      have h := finrank_add_finrank_hypPerp W₁; omega)
  have hW₂_eq : W₂ = hypPerp W₂ :=
    Submodule.eq_of_le_of_finrank_eq (hiso z₂ W₂ hQ₂) (by
      have h := finrank_add_finrank_hypPerp W₂; omega)
  -- For any `w ∈ W₁ ⊓ W₂`, `ω(z₁, w) = Q_b(w) = ω(z₂, w)` (in char 2), so `z₁ - z₂ ∈ hypPerp (W₁ ⊓ W₂)`.
  have hdiff_perp : z₁ - z₂ ∈ hypPerp (W₁ ⊓ W₂) := by
    intro w ⟨hw₁, hw₂⟩
    have h1 := hQ₁ w hw₁
    have h10 := hQ₁ 0 W₁.zero_mem
    rw [add_zero] at h10
    rw [hyperbolicQ_add, h10, zero_add] at h1
    have h2 := hQ₂ w hw₂
    have h20 := hQ₂ 0 W₂.zero_mem
    rw [add_zero] at h20
    rw [hyperbolicQ_add, h20, zero_add] at h2
    rw [map_sub, LinearMap.sub_apply]
    have h1' : hyperbolicPolar (ZMod 2) b z₁ w = -hyperbolicQ (ZMod 2) b w :=
      eq_neg_of_add_eq_zero_right h1
    have h2' : hyperbolicPolar (ZMod 2) b z₂ w = -hyperbolicQ (ZMod 2) b w :=
      eq_neg_of_add_eq_zero_right h2
    rw [h1', h2', sub_self]
  -- Show `W₁ ⊔ W₂ = hypPerp (W₁ ⊓ W₂)` by inclusion + dimension!
  have hsup_le : W₁ ⊔ W₂ ≤ hypPerp (W₁ ⊓ W₂) := by
    refine sup_le ?_ ?_
    · intro u hu w hw; exact (hW₁_eq ▸ hu) w hw.1
    · intro u hu w hw; exact (hW₂_eq ▸ hu) w hw.2
  have hsup_eq : W₁ ⊔ W₂ = hypPerp (W₁ ⊓ W₂) := by
    refine Submodule.eq_of_le_of_finrank_eq hsup_le ?_
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    have h2 := finrank_add_finrank_hypPerp (W₁ ⊓ W₂)
    omega
  have hmem : z₁ - z₂ ∈ W₁ ⊔ W₂ := hsup_eq.symm ▸ hdiff_perp
  rcases Submodule.mem_sup.mp hmem with ⟨w₁, hw₁, w₂, hw₂, hsum⟩
  refine ⟨z₁ - w₁, ?_, ?_⟩
  · have : (z₁ - w₁) - z₁ = -w₁ := by abel
    rw [this]; exact W₁.neg_mem hw₁
  · have : (z₁ - w₁) - z₂ = w₂ := by
      have : z₁ - z₂ = w₁ + w₂ := hsum.symm
      calc (z₁ - w₁) - z₂ = (z₁ - z₂) - w₁ := by abel
        _ = (w₁ + w₂) - w₁ := by rw [this]
        _ = w₂ := by abel
    rw [this]; exact hw₂

/-- **Kerdock Spread Helper 1 (`Tr(x^2) = Tr(x)` over `𝔽_{2^d}`):** -/
lemma trace_sq_galoisField_two {d : ℕ} (x : GaloisField 2 d) :
    Algebra.trace (ZMod 2) (GaloisField 2 d) (x ^ 2) =
      Algebra.trace (ZMod 2) (GaloisField 2 d) x := by
  let F := GaloisField 2 d
  have h2 : (2 : F) = 0 := by
    have := CharP.cast_eq_zero F 2
    simpa using this
  -- Frobenius `y ↦ y^2` is a `ZMod 2`-linear equivalence `e : F ≃ₗ[ZMod 2] F`.
  have hfrob_inj : Function.Injective (fun y : F => y ^ 2) := by
    intro a c hac
    dsimp only at hac
    have hsub : (a - c) ^ 2 = 0 := by
      have : (a - c) ^ 2 = a ^ 2 - (2 : F) * a * c + c ^ 2 := by ring
      rw [this, h2, zero_mul, zero_mul, sub_zero, hac]
      have : c ^ 2 + c ^ 2 = (2 : F) * c ^ 2 := by ring
      rw [this, h2, zero_mul]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)
  have hfrob_bij : Function.Bijective (fun y : F => y ^ 2) :=
    (Finite.injective_iff_bijective).mp hfrob_inj
  let fEquiv : F ≃ F := Equiv.ofBijective (fun y : F => y ^ 2) hfrob_bij
  have hsq_add : ∀ a c : F, (a + c) ^ 2 = a ^ 2 + c ^ 2 := by
    intro a c
    have : (a + c) ^ 2 = a ^ 2 + (2 : F) * a * c + c ^ 2 := by ring
    rw [this, h2, zero_mul, zero_mul, add_zero]
  have hsq_smul : ∀ (c : ZMod 2) (a : F), (c • a) ^ 2 = c • a ^ 2 := by
    intro c a
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp
  let e : F ≃ₗ[ZMod 2] F :=
    { toEquiv := fEquiv
      map_add' := hsq_add
      map_smul' := hsq_smul }
  have hconj : e.conj (Algebra.lmul (ZMod 2) F x) = Algebra.lmul (ZMod 2) F (x ^ 2) := by
    apply LinearMap.ext; intro y
    change (x * fEquiv.symm y) ^ 2 = x ^ 2 * y
    rw [mul_pow]
    have hy : (fEquiv.symm y) ^ 2 = y := fEquiv.apply_symm_apply y
    rw [hy]
  calc Algebra.trace (ZMod 2) F (x ^ 2)
      = LinearMap.trace (ZMod 2) F (Algebra.lmul (ZMod 2) F (x ^ 2)) := rfl
    _ = LinearMap.trace (ZMod 2) F (e.conj (Algebra.lmul (ZMod 2) F x)) := by rw [hconj]
    _ = LinearMap.trace (ZMod 2) F (Algebra.lmul (ZMod 2) F x) := LinearMap.trace_conj' _ e
    _ = Algebra.trace (ZMod 2) F x := rfl

/-- **Kerdock Spread Helper 2 (`Tr(1) = 1` over `𝔽_{2^d}` for odd `d = 2k - 1`):** -/
lemma trace_one_galoisField_two_odd {k : ℕ} (hk : 1 ≤ k) :
    Algebra.trace (ZMod 2) (GaloisField 2 (2 * k - 1)) 1 = 1 := by
  have hd : 2 * k - 1 ≠ 0 := by omega
  have h1 := Algebra.trace_algebraMap (R := ZMod 2) (S := GaloisField 2 (2 * k - 1)) (1 : ZMod 2)
  rw [map_one, GaloisField.finrank 2 hd, nsmul_eq_mul, mul_one] at h1
  rw [h1]
  have hodd : (2 * k - 1) % 2 = 1 := by omega
  have hcast : ((2 * k - 1 : ℕ) : ZMod 2) = (((2 * k - 1) % 2 : ℕ) : ZMod 2) := by
    rw [ZMod.natCast_mod]
  rw [hcast, hodd]; rfl

/-- **`[ADVANCE 2B-3]` Exact Kerdock Spread Covering `Q_{2k}⁻¹(0)` in `2^{2k-1} + 1` Sheets (ALL Even `b = 2k ≥ 2`!):**
Over `𝔽₂^{4k}`, for EVERY `k ≥ 1`, there exist **exact `2^{2k-1} + 1`** linear subspaces of
dimension `2k` contained in `Q_{2k}⁻¹(0)` that cover ALL of `Q_{2k}⁻¹(0)`, matching
`ip_f2_fiber0_cover_lb` to the **EXACT INTEGER**! -/
theorem ip_f2_fiber0_kerdock_spread_exact {k : ℕ} (hk : 1 ≤ k) :
    ∃ (ι : Type) (_ : Fintype ι) (I : Finset ι)
      (zOf : ι → (Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2))
      (WOf : ι → Submodule (ZMod 2) ((Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2))),
      I.card = 2 ^ (2 * k - 1) + 1 ∧
      (∀ α ∈ I, finrank (ZMod 2) (WOf α) = 2 * k) ∧
      (∀ α ∈ I, ∀ w ∈ WOf α, hyperbolicQ (ZMod 2) (2 * k) (zOf α + w) = 0) ∧
      (∀ z : (Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2),
        hyperbolicQ (ZMod 2) (2 * k) z = 0 → ∃ α ∈ I, z ∈ affineSheetSet (zOf α) (WOf α)) := by
  classical
  let d : ℕ := 2 * k - 1
  have hd : d ≠ 0 := by omega
  let F := GaloisField 2 d
  let _ : Fintype F := Fintype.ofFinite F
  let tr : F →ₗ[ZMod 2] ZMod 2 := Algebra.trace (ZMod 2) F
  have htr1 : tr 1 = 1 := trace_one_galoisField_two_odd hk
  have htr_sq : ∀ x : F, tr (x ^ 2) = tr x := trace_sq_galoisField_two
  have h2F : ∀ x : F, x + x = 0 := by
    intro x
    have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
    have : x + x = (2 : F) * x := by ring
    rw [this, h2, zero_mul]
  let E := F × ZMod 2
  -- Nondegenerate symmetric bilinear pairing `β((u₁, a₁), (u₂, a₂)) = tr(u₁ * u₂) + a₁ * a₂` on `E`.
  let β : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun p₁ =>
        { toFun := fun p₂ => tr (p₁.1 * p₂.1) + p₁.2 * p₂.2
          map_add' := fun ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ => by
            change tr (p₁.1 * (u₁ + u₂)) + p₁.2 * (b₁ + b₂) =
              (tr (p₁.1 * u₁) + p₁.2 * b₁) + (tr (p₁.1 * u₂) + p₁.2 * b₂)
            rw [mul_add, map_add]; ring
          map_smul' := fun c ⟨u, b⟩ => by
            change tr (p₁.1 * (c • u)) + p₁.2 * (c * b) = c * (tr (p₁.1 * u) + p₁.2 * b)
            rw [mul_smul_comm, map_smul, smul_eq_mul]; ring }
      map_add' := fun ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ => by
        apply LinearMap.ext; intro p₂
        change tr ((u₁ + u₂) * p₂.1) + (b₁ + b₂) * p₂.2 =
          (tr (u₁ * p₂.1) + b₁ * p₂.2) + (tr (u₂ * p₂.1) + b₂ * p₂.2)
        rw [add_mul, map_add]; ring
      map_smul' := fun c ⟨u, b⟩ => by
        apply LinearMap.ext; intro p₂
        change tr ((c • u) * p₂.1) + (c * b) * p₂.2 = c * (tr (u * p₂.1) + b * p₂.2)
        rw [smul_mul_assoc, map_smul, smul_eq_mul]; ring }
  have hβ_nondegen : ∀ p : E, (∀ q : E, β p q = 0) → p = 0 := by
    intro ⟨u, a⟩ h
    have ha : a = 0 := by simpa [β] using h (0, 1)
    have hu : u = 0 := by
      by_contra hu0
      have h1 := h (u⁻¹, 0)
      simp only [β, LinearMap.coe_mk, AddHom.coe_mk, mul_inv_cancel₀ hu0, mul_zero, add_zero,
        htr1] at h1
      exact one_ne_zero h1
    ext <;> [exact hu; exact ha]
  have hdimE : finrank (ZMod 2) E = 2 * k := by
    rw [Module.finrank_prod, GaloisField.finrank 2 hd, Module.finrank_self]; omega
  -- Identify `E` with `Fin (2*k) → ZMod 2` on the left via a basis `eB`, and on the right via its `β`-dual basis `fB`!
  let eB : Module.Basis (Fin (2 * k)) (ZMod 2) E :=
    (Module.finBasis (ZMod 2) E).reindex (finCongr hdimE)
  have hβ_inj : Function.Injective β := LinearMap.ker_eq_bot.mp (by
    rw [Submodule.eq_bot_iff]; intro p hp
    exact hβ_nondegen p (fun q => by simpa using LinearMap.congr_fun hp q))
  have hβ_surj : Function.Surjective β := by
    have hdim : finrank (ZMod 2) E = finrank (ZMod 2) (E →ₗ[ZMod 2] ZMod 2) := by
      rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hβ_inj
  let βEquiv : E ≃ₗ[ZMod 2] (E →ₗ[ZMod 2] ZMod 2) := LinearEquiv.ofBijective β ⟨hβ_inj, hβ_surj⟩
  -- Left map `φL : (Fin (2*k) → ZMod 2) ≃ₗ E` sends `x ↦ ∑ i, x i • eB i`.
  let φL : (Fin (2 * k) → ZMod 2) ≃ₗ[ZMod 2] E := eB.equivFun.symm
  -- Right map `φR : (Fin (2*k) → ZMod 2) ≃ₗ E`: `φR y = βEquiv.symm (fun p => dotProduct (eB.repr p) y)`!
  -- Wait: since `β` is symmetric (`β p q = β q p`), `β (φL x) (φR y) = x · y`!
  have hβ_symm : ∀ p q : E, β p q = β q p := fun p q => by
    simp only [β, LinearMap.coe_mk, AddHom.coe_mk, mul_comm]
  let dualEval : (Fin (2 * k) → ZMod 2) ≃ₗ[ZMod 2] (E →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun y =>
        { toFun := fun p => dotProduct (eB.repr p) y
          map_add' := fun p₁ p₂ => by simp [add_dotProduct]
          map_smul' := fun c p => by simp [smul_dotProduct] }
      invFun := fun ψ i => ψ (eB i)
      left_inv := fun y => by
        ext i; simp [dotProduct, Finsupp.single_apply]
      right_inv := fun ψ => by
        apply LinearMap.ext; intro p
        have hp := (eB.sum_repr p).symm
        change ∑ i : Fin (2 * k), eB.repr p i * ψ (eB i) = ψ p
        conv_rhs => rw [hp, map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul]
      map_add' := fun y₁ y₂ => by
        apply LinearMap.ext; intro p; simp [dotProduct_add]
      map_smul' := fun c y => by
        apply LinearMap.ext; intro p; simp [dotProduct_smul] }
  let φR : (Fin (2 * k) → ZMod 2) ≃ₗ[ZMod 2] E := dualEval.trans βEquiv.symm
  let Φ : ((Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2)) ≃ₗ[ZMod 2] (E × E) :=
    LinearEquiv.prodCongr φL φR
  have hΦ_Q : ∀ z : (Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2),
      β (Φ z).1 (Φ z).2 = hyperbolicQ (ZMod 2) (2 * k) z := by
    intro ⟨x, y⟩
    change β (φL x) (φR y) = dotProduct x y
    rw [hβ_symm]
    have h1 : β (φR y) (φL x) = dualEval y (φL x) := by
      change (βEquiv (βEquiv.symm (dualEval y))) (φL x) = dualEval y (φL x)
      rw [βEquiv.apply_symm_apply]
    rw [h1]
    change dotProduct (eB.repr (eB.equivFun.symm x)) y = dotProduct x y
    have h2 : eB.repr (eB.equivFun.symm x) = x := by
      ext i; exact congrFun (eB.equivFun.apply_symm_apply x) i
    rw [h2]
  -- Define the Kerdock alternating maps `M_t : E →ₗ[ZMod 2] E` for each `t : F`:
  -- `M_t (u, a) = (t * (tr (t * u) : F) + t^2 * u + t * (a : F), tr (t * u))`.
  let M : F → (E →ₗ[ZMod 2] E) := fun t =>
    { toFun := fun p => (tr (t * p.1) • t + t ^ 2 * p.1 + p.2 • t, tr (t * p.1))
      map_add' := fun ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ => by
        apply Prod.ext
        · change tr (t * (u₁ + u₂)) • t + t ^ 2 * (u₁ + u₂) + (a₁ + a₂) • t =
            (tr (t * u₁) • t + t ^ 2 * u₁ + a₁ • t) + (tr (t * u₂) • t + t ^ 2 * u₂ + a₂ • t)
          rw [mul_add, mul_add, map_add, add_smul, add_smul]
          abel
        · change tr (t * (u₁ + u₂)) = tr (t * u₁) + tr (t * u₂)
          rw [mul_add, map_add]
      map_smul' := fun c ⟨u, a⟩ => by
        apply Prod.ext
        · change tr (t * (c • u)) • t + t ^ 2 * (c • u) + (c * a) • t =
            c • (tr (t * u) • t + t ^ 2 * u + a • t)
          rw [mul_smul_comm, mul_smul_comm, map_smul, smul_add, smul_add, smul_assoc, mul_smul]
        · change tr (t * (c • u)) = c * tr (t * u)
          rw [mul_smul_comm, map_smul, smul_eq_mul] }
  -- Property 1: `M_t` is alternating (`β (M_t y) y = 0` for all `t, y`)!
  have hM_alt : ∀ (t : F) (y : E), β (M t y) y = 0 := by
    intro t ⟨u, a⟩
    simp only [β, M, LinearMap.coe_mk, AddHom.coe_mk]
    have hmul : (tr (t * u) • t + t ^ 2 * u + a • t) * u =
        tr (t * u) • (t * u) + (t * u) ^ 2 + a • (t * u) := by
      simp only [add_mul, smul_mul_assoc]; ring
    rw [hmul, map_add, map_add, map_smul, map_smul, htr_sq (t * u), smul_eq_mul, smul_eq_mul]
    rw [zmod2_mul_self (tr (t * u)), zmod2_add_self (tr (t * u)), zero_add,
      mul_comm (tr (t * u)) a, zmod2_add_self]
  -- Property 2: For `t ≠ s`, `M_t y = M_s y → y = 0`!
  have hM_diff_inj : ∀ (t s : F), t ≠ s → ∀ y : E, M t y = M s y → y = 0 := by
    intro t s hne ⟨u, a⟩ heq
    have h2 : tr (t * u) = tr (s * u) := congrArg Prod.snd heq
    have h1 : tr (t * u) • t + t ^ 2 * u + a • t = tr (s * u) • s + s ^ 2 * u + a • s :=
      congrArg Prod.fst heq
    set c : ZMod 2 := tr (t * u)
    have hts_tr : tr ((t + s) * u) = 0 := by
      rw [add_mul, map_add, ← h2]
      exact zmod2_add_self _
    have hts_ne : t + s ≠ 0 := by
      intro h0
      apply hne
      have : t + s + s = 0 + s := congrArg (· + s) h0
      rw [add_assoc, h2F s, add_zero, zero_add] at this
      exact this
    have h1' : (t + s) ^ 2 * u = (c + a) • (t + s) := by
      have hsq_sum : (t + s) ^ 2 = t ^ 2 + s ^ 2 := by
        have h2zero : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
        have : (t + s) ^ 2 = t ^ 2 + (2 : F) * t * s + s ^ 2 := by ring
        rw [this, h2zero, zero_mul, zero_mul, add_zero]
      rw [hsq_sum, add_mul, add_smul, smul_add, smul_add]
      have h_rhs : c • t + t ^ 2 * u + a • t + (c • s + s ^ 2 * u + a • s) = 0 := by
        rw [show c • t + t ^ 2 * u + a • t = c • s + s ^ 2 * u + a • s by
          simpa [c, ← h2] using h1]
        exact h2F _
      have h_add : (t ^ 2 * u + s ^ 2 * u) + (c • t + c • s + (a • t + a • s)) = 0 := by
        have hrw : (t ^ 2 * u + s ^ 2 * u) + (c • t + c • s + (a • t + a • s)) =
            c • t + t ^ 2 * u + a • t + (c • s + s ^ 2 * u + a • s) := by abel
        rw [hrw, h_rhs]
      have h_fin := congrArg (· + (c • t + c • s + (a • t + a • s))) h_add
      rw [add_assoc, h2F, add_zero, zero_add] at h_fin
      exact h_fin
    -- Divide by `t + s`!
    have hmul_u : (t + s) * u = (c + a) • (1 : F) := by
      have hdiv : (t + s) * ((t + s) * u) = (t + s) * ((c + a) • (1 : F)) := by
        rw [← mul_assoc, ← sq, h1', mul_smul_comm, mul_one]
      exact mul_left_cancel₀ hts_ne hdiv
    -- Apply `tr` to `hmul_u`: `0 = tr((t+s)*u) = (c + a) * tr(1) = c + a`!
    have hca : c + a = 0 := by
      have h := congrArg tr hmul_u
      rw [hts_tr, map_smul, htr1, smul_eq_mul, mul_one] at h
      exact h.symm
    have htsu0 : (t + s) * u = 0 := by rw [hmul_u, hca, zero_smul]
    have hu0 : u = 0 := (mul_eq_zero.mp htsu0).resolve_left hts_ne
    have hc0 : c = 0 := by simp [c, hu0]
    have ha0 : a = 0 := by rw [hc0, zero_add] at hca; exact hca
    ext <;> [exact hu0; exact ha0]
  -- Property 3: For every `y ≠ 0` and `x ∈ E` with `β x y = 0`, `∃ t : F, M t y = x`!
  have hM_cover : ∀ (x y : E), y ≠ 0 → β x y = 0 → ∃ t : F, M t y = x := by
    intro x y hy hβ0
    let perpY : Submodule (ZMod 2) E := LinearMap.ker (β.flip y)
    have hcardF : Fintype.card F = 2 ^ d := by
      rw [Fintype.card_eq_nat_card, GaloisField.card 2 d hd]
    have hcardPerp : Fintype.card perpY = 2 ^ d := by
      have hsurj : Function.Surjective (β.flip y) := by
        have hne : β.flip y ≠ 0 := by
          intro h0
          apply hy
          exact hβ_nondegen y (fun q => by rw [hβ_symm]; exact LinearMap.congr_fun h0 q)
        have hex : ∃ q : E, β.flip y q ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (LinearMap.ext hall)
        obtain ⟨q, hq⟩ := hex
        intro c
        refine ⟨(c * (β.flip y q)⁻¹) • q, ?_⟩
        rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hq, mul_one]
      have hrn := LinearMap.finrank_range_add_finrank_ker (β.flip y)
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hdimE] at hrn
      change 1 + finrank (ZMod 2) perpY = 2 * k at hrn
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := perpY), ZMod.card]
      congr 1; dsimp only [d]; omega
    let g : F → perpY := fun t => ⟨M t y, hM_alt t y⟩
    have hg_inj : Function.Injective g := by
      intro t s hts
      by_contra hne
      exact hy (hM_diff_inj t s hne y (congrArg Subtype.val hts))
    have hg_surj : Function.Surjective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcardF.trans hcardPerp.symm⟩ |>.2
    obtain ⟨t, ht⟩ := hg_surj ⟨x, hβ0⟩
    exact ⟨t, congrArg Subtype.val ht⟩
  -- Build the `Option F` family of `2^{2k-1} + 1` subspaces of `E × E`, then pull back via `Φ`!
  let subE : Option F → Submodule (ZMod 2) (E × E)
    | none =>
        { carrier := { p | p.2 = 0 }
          zero_mem' := rfl
          add_mem' := fun {a c} ha hc => by
            change a.2 + c.2 = 0; rw [show a.2 = 0 from ha, show c.2 = 0 from hc, add_zero]
          smul_mem' := fun c {a} ha => by
            change c • a.2 = 0; rw [show a.2 = 0 from ha, smul_zero] }
    | some t =>
        { carrier := { p | p.1 = M t p.2 }
          zero_mem' := by simp
          add_mem' := fun {a c} ha hc => by
            change a.1 + c.1 = M t (a.2 + c.2)
            rw [map_add, show a.1 = M t a.2 from ha, show c.1 = M t c.2 from hc]
          smul_mem' := fun c {a} ha => by
            change c • a.1 = M t (c • a.2)
            rw [map_smul, show a.1 = M t a.2 from ha] }
  let WOf : Option F → Submodule (ZMod 2) ((Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2)) :=
    fun α => (subE α).comap Φ.toLinearMap
  refine ⟨Option F, inferInstance, Finset.univ, fun _ => 0, WOf, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_univ, Fintype.card_option, Fintype.card_eq_nat_card, GaloisField.card 2 d hd]
  · intro α _
    have hdim_subE : finrank (ZMod 2) (subE α) = 2 * k := by
      cases α with
      | none =>
        let eqv : subE none ≃ₗ[ZMod 2] E :=
          { toFun := fun p => p.1.1
            invFun := fun x => ⟨(x, 0), rfl⟩
            left_inv := fun ⟨⟨x, y⟩, hy⟩ =>
              Subtype.ext (Prod.ext rfl (show y = 0 from hy).symm)
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        rw [eqv.finrank_eq, hdimE]
      | some t =>
        let eqv : subE (some t) ≃ₗ[ZMod 2] E :=
          { toFun := fun p => p.1.2
            invFun := fun y => ⟨(M t y, y), rfl⟩
            left_inv := fun ⟨⟨x, y⟩, hxy⟩ =>
              Subtype.ext (Prod.ext (show x = M t y from hxy).symm rfl)
            right_inv := fun _ => rfl
            map_add' := fun _ _ => by simp
            map_smul' := fun _ _ => by simp }
        rw [eqv.finrank_eq, hdimE]
    let eqvW : WOf α ≃ₗ[ZMod 2] subE α :=
      { toFun := fun z => ⟨Φ z.1, z.2⟩
        invFun := fun p => ⟨Φ.symm p.1, by
          change Φ (Φ.symm p.1) ∈ subE α
          rw [Φ.apply_symm_apply]; exact p.2⟩
        left_inv := fun ⟨z, _⟩ => by apply Subtype.ext; exact Φ.symm_apply_apply z
        right_inv := fun ⟨p, _⟩ => by apply Subtype.ext; exact Φ.apply_symm_apply p
        map_add' := fun _ _ => by apply Subtype.ext; exact map_add Φ _ _
        map_smul' := fun _ _ => by apply Subtype.ext; exact map_smul Φ _ _ }
    rw [eqvW.finrank_eq, hdim_subE]
  · intro α _ w hw
    rw [zero_add, ← hΦ_Q w]
    cases α with
    | none =>
      have hy : (Φ w).2 = 0 := hw
      rw [hy, map_zero]
    | some t =>
      have hx : (Φ w).1 = M t (Φ w).2 := hw
      rw [hx]
      exact hM_alt t (Φ w).2
  · intro z hQz
    have hβ0 : β (Φ z).1 (Φ z).2 = 0 := by rw [hΦ_Q z, hQz]
    by_cases hy : (Φ z).2 = 0
    · refine ⟨none, Finset.mem_univ _, ?_⟩
      rw [mem_affineSheetSet, sub_zero]
      exact hy
    · obtain ⟨t, ht⟩ := hM_cover (Φ z).1 (Φ z).2 hy hβ0
      refine ⟨some t, Finset.mem_univ _, ?_⟩
      rw [mem_affineSheetSet, sub_zero]
      exact ht.symm

/-- **`[ADVANCE 2C-1]` Full-Cube Fiber-Avoiding Cover Lower Bound (`≥ 3 · 2^{b-1}`, ALL `b ≥ 1`):**
Every cover of `𝔽₂^{2b}` by affine sheets that each avoid some target `t_α ∈ 𝔽₂` under `Q_b`
requires **at least `3 * 2 ^ (b - 1)` sheets**!
(At `b = 3`: `≥ 12` sheets, beating Track 10's `4` by `3×` and naive symplectic `8` by `1.5×`!) -/
theorem ip_f2_full_cube_cover_lb {b : ℕ} (hb : 1 ≤ b)
    {ι : Type*} (I : Finset ι)
    (zOf : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (WOf : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (tOf : ι → ZMod 2)
    (havoid : ∀ α ∈ I, ∀ w ∈ WOf α, hyperbolicQ (ZMod 2) b (zOf α + w) ≠ tOf α)
    (hcover : ∀ z : (Fin b → ZMod 2) × (Fin b → ZMod 2),
      ∃ α ∈ I, z ∈ affineSheetSet (zOf α) (WOf α)) :
    3 * 2 ^ (b - 1) ≤ I.card := by
  classical
  let I0 := I.filter fun α => tOf α = 1
  let I1 := I.filter fun α => tOf α = 0
  have hdisj : Disjoint I0 I1 := by
    rw [Finset.disjoint_filter]
    intro α _ h1 h0; rw [h1] at h0; exact one_ne_zero h0
  have hsub_u : I0 ∪ I1 ⊆ I := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h0_sub : ∀ α ∈ I0, ∀ w ∈ WOf α, hyperbolicQ (ZMod 2) b (zOf α + w) = 0 := by
    intro α hα w hw
    have hne := havoid α (Finset.mem_of_mem_filter α hα) w hw
    rw [(Finset.mem_filter.mp hα).2] at hne
    generalize hyperbolicQ (ZMod 2) b (zOf α + w) = v at hne
    fin_cases v <;> [rfl; exact absurd rfl hne]
  have h1_sub : ∀ α ∈ I1, ∀ w ∈ WOf α, hyperbolicQ (ZMod 2) b (zOf α + w) = 1 := by
    intro α hα w hw
    have hne := havoid α (Finset.mem_of_mem_filter α hα) w hw
    rw [(Finset.mem_filter.mp hα).2] at hne
    generalize hyperbolicQ (ZMod 2) b (zOf α + w) = v at hne
    fin_cases v <;> [exact absurd rfl hne; rfl]
  have hcov0 : ∀ z, hyperbolicQ (ZMod 2) b z = 0 → ∃ α ∈ I0, z ∈ affineSheetSet (zOf α) (WOf α) := by
    intro z hQz
    obtain ⟨α, hα, hmem⟩ := hcover z
    rw [mem_affineSheetSet] at hmem
    have hne := havoid α hα (z - zOf α) hmem
    rw [add_sub_cancel, hQz] at hne
    have ht1 : tOf α = 1 := by
      generalize tOf α = v at hne; fin_cases v <;> [exact absurd rfl hne; rfl]
    exact ⟨α, Finset.mem_filter.mpr ⟨hα, ht1⟩, (mem_affineSheetSet _ _ _).mpr hmem⟩
  have hcov1 : ∀ z, hyperbolicQ (ZMod 2) b z = 1 → ∃ α ∈ I1, z ∈ affineSheetSet (zOf α) (WOf α) := by
    intro z hQz
    obtain ⟨α, hα, hmem⟩ := hcover z
    rw [mem_affineSheetSet] at hmem
    have hne := havoid α hα (z - zOf α) hmem
    rw [add_sub_cancel, hQz] at hne
    have ht0 : tOf α = 0 := by
      generalize tOf α = v at hne; fin_cases v <;> [rfl; exact absurd rfl hne]
    exact ⟨α, Finset.mem_filter.mpr ⟨hα, ht0⟩, (mem_affineSheetSet _ _ _).mpr hmem⟩
  have hlb0 := ip_f2_fiber0_cover_lb hb I0 zOf WOf h0_sub hcov0
  have hlb1 := ip_f2_fiber1_cover_lb hb I1 zOf WOf h1_sub hcov1
  have hsum : I0.card + I1.card ≤ I.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub_u
  have h2b : 2 ^ b = 2 * 2 ^ (b - 1) := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ, mul_comm]
  have hpos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
  omega

/-- **`[ADVANCE 2C-2]` Exact Full-Cube Cover Tightness (`= 3 · 2^{2k-1}`, ALL Even `b = 2k ≥ 2`!):**
Combining the Kerdock spread (`2^{2k-1} + 1`) for `Q_{2k}⁻¹(0)` with the disjoint partition
(`2^{2k} - 1`) for `Q_{2k}⁻¹(1)` gives an explicit fiber-avoiding affine cover of `𝔽₂^{4k}`
of exact size `3 * 2 ^ (2 * k - 1)`, **matching `ip_f2_full_cube_cover_lb` with ZERO gap**! -/
theorem ip_f2_full_cube_cover_exact_even {k : ℕ} (hk : 1 ≤ k) :
    ∃ (ι : Type) (_ : Fintype ι) (I : Finset ι)
      (zOf : ι → (Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2))
      (WOf : ι → Submodule (ZMod 2) ((Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2)))
      (tOf : ι → ZMod 2),
      I.card = 3 * 2 ^ (2 * k - 1) ∧
      (∀ α ∈ I, ∀ w ∈ WOf α, hyperbolicQ (ZMod 2) (2 * k) (zOf α + w) ≠ tOf α) ∧
      (∀ z : (Fin (2 * k) → ZMod 2) × (Fin (2 * k) → ZMod 2),
        ∃ α ∈ I, z ∈ affineSheetSet (zOf α) (WOf α)) := by
  classical
  obtain ⟨ι₀, _, I₀, z₀, W₀, hcard₀, _, hQ₀, hcov₀⟩ := ip_f2_fiber0_kerdock_spread_exact hk
  obtain ⟨I₁, z₁, W₁, hcard₁, hQ₁, _, hcov₁⟩ := ip_f2_fiber1_partition_exact (b := 2 * k)
  let I : Finset (ι₀ ⊕ (Fin (2 * k) → ZMod 2)) := I₀.disjSum I₁
  refine ⟨ι₀ ⊕ (Fin (2 * k) → ZMod 2), inferInstance, I,
    Sum.elim z₀ z₁, Sum.elim W₀ W₁, Sum.elim (fun _ => 1) (fun _ => 0), ?_, ?_, ?_⟩
  · rw [Finset.card_disjSum, hcard₀, hcard₁]
    have h2b : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
      conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ, mul_comm]
    have hpos : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
    omega
  · intro α hα w hw
    cases α with
    | inl a =>
      have ha : a ∈ I₀ := by simpa [I] using hα
      simp [hQ₀ a ha w hw]
    | inr y =>
      have hy : y ∈ I₁ := by simpa [I] using hα
      simp [hQ₁ y hy w hw]
  · intro z
    have hval : hyperbolicQ (ZMod 2) (2 * k) z = 0 ∨ hyperbolicQ (ZMod 2) (2 * k) z = 1 :=
      zmod2_eq_zero_or_one _
    rcases hval with h0 | h1
    · obtain ⟨a, ha, hmem⟩ := hcov₀ z h0
      exact ⟨Sum.inl a, Finset.inl_mem_disjSum.mpr ha, hmem⟩
    · obtain ⟨y, hy, hmem⟩ := hcov₁ z h1
      exact ⟨Sum.inr y, Finset.inr_mem_disjSum.mpr hy, hmem⟩

/-- **`[ADVANCE 2D-1]` Disjoint Affine Partition of `Q_b⁻¹(0)` Requires `≥ 2^b` Sheets (ALL `b ≥ 1`):**
Because NO two `b`-dimensional sheets in `Q_b⁻¹(0)` are disjoint (`ip_f2_dim_b_sheets_nonempty_inter`),
at most ONE sheet in any pairwise-disjoint partition of `Q_b⁻¹(0)` can have dimension `b`; all
others have dimension `≤ b - 1`, forcing `I.card ≥ 2^b`! -/
theorem ip_f2_fiber0_disjoint_partition_lb {b : ℕ} (hb : 1 ≤ b)
    {ι : Type*} (I : Finset ι)
    (zOf : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (WOf : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hsub : ∀ α ∈ I, ∀ w ∈ WOf α, hyperbolicQ (ZMod 2) b (zOf α + w) = 0)
    (hdisj : ∀ α ∈ I, ∀ β ∈ I, α ≠ β →
      Disjoint (affineSheetSet (zOf α) (WOf α)) (affineSheetSet (zOf β) (WOf β)))
    (hcover : ∀ z : (Fin b → ZMod 2) × (Fin b → ZMod 2),
      hyperbolicQ (ZMod 2) b z = 0 → ∃ α ∈ I, z ∈ affineSheetSet (zOf α) (WOf α)) :
    2 ^ b ≤ I.card := by
  classical
  have hdim_le : ∀ α ∈ I, finrank (ZMod 2) (WOf α) ≤ b := by
    intro α hα
    by_contra hgt; push Not at hgt
    obtain ⟨w, hw, h1⟩ := hyperbolic_sheet_surjective_of_dim_gt (K := ZMod 2) (zOf α) (WOf α)
      (by omega) 1
    rw [hsub α hα w hw] at h1
    exact zero_ne_one h1
  -- At most one `α ∈ I` has `finrank (WOf α) = b`!
  let Ibig := I.filter fun α => finrank (ZMod 2) (WOf α) = b
  have hbig_le1 : Ibig.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro α hα β hβ
    by_contra hne
    have hαI := (Finset.mem_filter.mp hα).1
    have hβI := (Finset.mem_filter.mp hβ).1
    obtain ⟨z, hzα, hzβ⟩ := ip_f2_dim_b_sheets_nonempty_inter (zOf α) (zOf β) (WOf α) (WOf β)
      (Finset.mem_filter.mp hα).2 (Finset.mem_filter.mp hβ).2 (hsub α hαI) (hsub β hβI)
    have hdj := hdisj α hαI β hβI hne
    exact Finset.disjoint_left.mp hdj ((mem_affineSheetSet _ _ _).mpr hzα)
      ((mem_affineSheetSet _ _ _).mpr hzβ)
  -- Sum sheet sizes: at most `Ibig.card * 2^b + (I.card - Ibig.card) * 2^(b-1)`.
  have hsum_le : ∑ α ∈ I, (affineSheetSet (zOf α) (WOf α)).card ≤
      (I.card + Ibig.card) * 2 ^ (b - 1) := by
    have hsplit : ∑ α ∈ I, (affineSheetSet (zOf α) (WOf α)).card =
        (∑ α ∈ Ibig, (affineSheetSet (zOf α) (WOf α)).card) +
        (∑ α ∈ I.filter (fun α => ¬ finrank (ZMod 2) (WOf α) = b),
          (affineSheetSet (zOf α) (WOf α)).card) :=
      (Finset.sum_filter_add_sum_filter_not I (fun α => finrank (ZMod 2) (WOf α) = b) _).symm
    rw [hsplit]
    have h1 : ∑ α ∈ Ibig, (affineSheetSet (zOf α) (WOf α)).card ≤ Ibig.card * (2 * 2 ^ (b - 1)) := by
      calc ∑ α ∈ Ibig, (affineSheetSet (zOf α) (WOf α)).card
          ≤ ∑ _α ∈ Ibig, 2 * 2 ^ (b - 1) := by
            refine Finset.sum_le_sum fun α hα => ?_
            rw [card_affineSheetSet, ZMod.card, (Finset.mem_filter.mp hα).2]
            conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
            omega
        _ = Ibig.card * (2 * 2 ^ (b - 1)) := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : ∑ α ∈ I.filter (fun α => ¬ finrank (ZMod 2) (WOf α) = b),
        (affineSheetSet (zOf α) (WOf α)).card ≤
        (I.filter (fun α => ¬ finrank (ZMod 2) (WOf α) = b)).card * 2 ^ (b - 1) := by
      calc _ ≤ ∑ _α ∈ I.filter (fun α => ¬ finrank (ZMod 2) (WOf α) = b), 2 ^ (b - 1) := by
            refine Finset.sum_le_sum fun α hα => ?_
            rw [card_affineSheetSet, ZMod.card]
            have hle := hdim_le α (Finset.mem_filter.mp hα).1
            have hne := (Finset.mem_filter.mp hα).2
            exact Nat.pow_le_pow_right (by omega) (by omega)
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have hcard_split : Ibig.card + (I.filter (fun α => ¬ finrank (ZMod 2) (WOf α) = b)).card = I.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1
      ext α
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    calc _ ≤ Ibig.card * (2 * 2 ^ (b - 1)) +
            (I.filter (fun α => ¬ finrank (ZMod 2) (WOf α) = b)).card * 2 ^ (b - 1) :=
          Nat.add_le_add h1 h2
      _ = (Ibig.card + (Ibig.card + (I.filter (fun α => ¬ finrank (ZMod 2) (WOf α) = b)).card)) *
            2 ^ (b - 1) := by ring
      _ = (I.card + Ibig.card) * 2 ^ (b - 1) := by rw [hcard_split, add_comm]
  have hinc : (Finset.univ.filter fun z : (Fin b → ZMod 2) × (Fin b → ZMod 2) =>
      hyperbolicQ (ZMod 2) b z = 0) ⊆ I.biUnion (fun α => affineSheetSet (zOf α) (WOf α)) := by
    intro z hz
    obtain ⟨α, hα, hmem⟩ := hcover z (Finset.mem_filter.mp hz).2
    exact Finset.mem_biUnion.mpr ⟨α, hα, hmem⟩
  have hcov_ineq : 2 ^ (2 * b - 1) + 2 ^ (b - 1) ≤ (I.card + Ibig.card) * 2 ^ (b - 1) := by
    calc 2 ^ (2 * b - 1) + 2 ^ (b - 1)
        = (Finset.univ.filter fun z : (Fin b → ZMod 2) × (Fin b → ZMod 2) =>
            hyperbolicQ (ZMod 2) b z = 0).card := (ip_f2_fiber0_card hb).symm
      _ ≤ (I.biUnion (fun α => affineSheetSet (zOf α) (WOf α))).card := Finset.card_le_card hinc
      _ ≤ ∑ α ∈ I, (affineSheetSet (zOf α) (WOf α)).card := Finset.card_biUnion_le
      _ ≤ (I.card + Ibig.card) * 2 ^ (b - 1) := hsum_le
  have hfact : (2 ^ b + 1) * 2 ^ (b - 1) = 2 ^ (2 * b - 1) + 2 ^ (b - 1) := by
    rw [add_mul, one_mul, ← pow_add, show b + (b - 1) = 2 * b - 1 by omega]
  rw [← hfact] at hcov_ineq
  have hge := Nat.le_of_mul_le_mul_right hcov_ineq (by positivity : 0 < 2 ^ (b - 1))
  omega

/-- **`[ADVANCE 2D-2]` Exact Disjoint Affine-Partition / Parity-Decision-Tree Complexity of `Q_b` (`= 2^{b+1} - 1`, ALL `b ≥ 1`!):**
1. **Lower bound:** Every pairwise-disjoint fiber-avoiding affine partition of `𝔽₂^{2b}` (in
   particular, the induced affine partition of ANY parity decision tree computing `Q_b`) has
   **at least `2^{b+1} - 1` sheets**.
2. **Exact matching upper construction:** There exists a pairwise-disjoint fiber-avoiding affine
   partition of `𝔽₂^{2b}` of size **EXACTLY `2^{b+1} - 1`** (`{y = 0}` plus `{x · y = 0}` and
   `{x · y = 1}` for each `y ≠ 0`).
Together with `ip_f2_full_cube_cover_exact_even` (`3 · 2^{b-1}` two-sided monochromatic affine
sheets, i.e. `DNF_⊕(Q_b) + DNF_⊕(¬Q_b)`), this yields the exact ratio
`(2^{b+1} - 1) / (3 · 2^{b-1}) = 4/3 - 1 / (3 · 2^{b-1})` (asymptotic `4/3` separation between
two-sided monochromatic affine covers and disjoint affine partitions / `⊕`-DTs for even `b = 2k ≥ 2`,
and `(2^{b+1} - 1) / (2^b - 1) = 2 + 1 / (2^b - 1)` vs. one-sided `DNF_⊕(Q_b)`). -/
theorem ip_f2_full_cube_disjoint_partition_lb {b : ℕ} (hb : 1 ≤ b)
    {ι : Type*} (I : Finset ι)
    (zOf : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (WOf : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (tOf : ι → ZMod 2)
    (havoid : ∀ α ∈ I, ∀ w ∈ WOf α, hyperbolicQ (ZMod 2) b (zOf α + w) ≠ tOf α)
    (hdisj : ∀ α ∈ I, ∀ β ∈ I, α ≠ β →
      Disjoint (affineSheetSet (zOf α) (WOf α)) (affineSheetSet (zOf β) (WOf β)))
    (hcover : ∀ z : (Fin b → ZMod 2) × (Fin b → ZMod 2),
      ∃ α ∈ I, z ∈ affineSheetSet (zOf α) (WOf α)) :
    2 ^ (b + 1) - 1 ≤ I.card := by
  classical
  let I0 := I.filter fun α => tOf α = 1
  let I1 := I.filter fun α => tOf α = 0
  have hdisjI : Disjoint I0 I1 := by
    rw [Finset.disjoint_filter]
    intro α _ h1 h0; rw [h1] at h0; exact one_ne_zero h0
  have h0_sub : ∀ α ∈ I0, ∀ w ∈ WOf α, hyperbolicQ (ZMod 2) b (zOf α + w) = 0 := by
    intro α hα w hw
    have hne := havoid α (Finset.mem_filter.mp hα).1 w hw
    rw [(Finset.mem_filter.mp hα).2] at hne
    generalize hyperbolicQ (ZMod 2) b (zOf α + w) = v at hne; fin_cases v <;> [rfl; exact absurd rfl hne]
  have h1_sub : ∀ α ∈ I1, ∀ w ∈ WOf α, hyperbolicQ (ZMod 2) b (zOf α + w) = 1 := by
    intro α hα w hw
    have hne := havoid α (Finset.mem_filter.mp hα).1 w hw
    rw [(Finset.mem_filter.mp hα).2] at hne
    generalize hyperbolicQ (ZMod 2) b (zOf α + w) = v at hne; fin_cases v <;> [exact absurd rfl hne; rfl]
  have hcov0 : ∀ z, hyperbolicQ (ZMod 2) b z = 0 → ∃ α ∈ I0, z ∈ affineSheetSet (zOf α) (WOf α) := by
    intro z hQz
    obtain ⟨α, hα, hmem⟩ := hcover z
    rw [mem_affineSheetSet] at hmem
    have hne := havoid α hα (z - zOf α) hmem
    rw [add_sub_cancel, hQz] at hne
    have ht1 : tOf α = 1 := by generalize tOf α = v at hne; fin_cases v <;> [exact absurd rfl hne; rfl]
    exact ⟨α, Finset.mem_filter.mpr ⟨hα, ht1⟩, (mem_affineSheetSet _ _ _).mpr hmem⟩
  have hcov1 : ∀ z, hyperbolicQ (ZMod 2) b z = 1 → ∃ α ∈ I1, z ∈ affineSheetSet (zOf α) (WOf α) := by
    intro z hQz
    obtain ⟨α, hα, hmem⟩ := hcover z
    rw [mem_affineSheetSet] at hmem
    have hne := havoid α hα (z - zOf α) hmem
    rw [add_sub_cancel, hQz] at hne
    have ht0 : tOf α = 0 := by generalize tOf α = v at hne; fin_cases v <;> [rfl; exact absurd rfl hne]
    exact ⟨α, Finset.mem_filter.mpr ⟨hα, ht0⟩, (mem_affineSheetSet _ _ _).mpr hmem⟩
  have hlb0 := ip_f2_fiber0_disjoint_partition_lb hb I0 zOf WOf h0_sub
    (fun α hα β hβ => hdisj α (Finset.mem_filter.mp hα).1 β (Finset.mem_filter.mp hβ).1) hcov0
  have hlb1 := ip_f2_fiber1_cover_lb hb I1 zOf WOf h1_sub hcov1
  have hsum : I0.card + I1.card ≤ I.card := by
    rw [← Finset.card_union_of_disjoint hdisjI]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ]; omega
  have hpos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
  omega

/-- Matching exact `2^{b+1} - 1` disjoint affine partition of `𝔽₂^{2b}` (all `b ≥ 1`). -/
theorem ip_f2_full_cube_disjoint_partition_exact {b : ℕ} :
    ∃ (ι : Type) (_ : Fintype ι) (I : Finset ι)
      (zOf : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2))
      (WOf : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
      (tOf : ι → ZMod 2),
      I.card = 2 ^ (b + 1) - 1 ∧
      (∀ α ∈ I, ∀ w ∈ WOf α, hyperbolicQ (ZMod 2) b (zOf α + w) ≠ tOf α) ∧
      (∀ α ∈ I, ∀ β ∈ I, α ≠ β →
        Disjoint (affineSheetSet (zOf α) (WOf α)) (affineSheetSet (zOf β) (WOf β))) ∧
      (∀ z : (Fin b → ZMod 2) × (Fin b → ZMod 2),
        ∃ α ∈ I, z ∈ affineSheetSet (zOf α) (WOf α)) := by
  classical
  obtain ⟨I₁, z₁, W₁, hcard₁, hQ₁, hdisj₁, hcov₁⟩ := ip_f2_fiber1_partition_exact (b := b)
  -- For `Q_b⁻¹(0)`: `{y = 0}` (`Unit`) plus `{(x, y) | x · y = 0}` for each `y ∈ I₀ := univ.erase 0`!
  let I₀ : Finset (Fin b → ZMod 2) := Finset.univ.erase 0
  let Wzero : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)) :=
    { carrier := { w | w.2 = 0 }
      zero_mem' := rfl
      add_mem' := fun {a c} ha hc => by
        change a.2 + c.2 = 0; rw [show a.2 = 0 from ha, show c.2 = 0 from hc, add_zero]
      smul_mem' := fun c {a} ha => by
        change c • a.2 = 0; rw [show a.2 = 0 from ha, smul_zero] }
  let z0 : (Fin b → ZMod 2) → (Fin b → ZMod 2) × (Fin b → ZMod 2) := fun y => (0, y)
  let W0 : (Fin b → ZMod 2) → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)) :=
    fun y =>
      { carrier := { w | w.2 = 0 ∧ dotProduct w.1 y = 0 }
        zero_mem' := ⟨rfl, zero_dotProduct y⟩
        add_mem' := fun {a c} ha hc =>
          ⟨by change a.2 + c.2 = 0; rw [show a.2 = 0 from ha.1, show c.2 = 0 from hc.1, add_zero],
           by change dotProduct (a.1 + c.1) y = 0; rw [add_dotProduct, ha.2, hc.2, add_zero]⟩
        smul_mem' := fun c {a} ha =>
          ⟨by change c • a.2 = 0; rw [show a.2 = 0 from ha.1, smul_zero],
           by change dotProduct (c • a.1) y = 0; rw [smul_dotProduct, ha.2, smul_zero]⟩ }
  let I : Finset (Unit ⊕ ((Fin b → ZMod 2) ⊕ (Fin b → ZMod 2))) :=
    (Finset.univ : Finset Unit).disjSum (I₀.disjSum I₁)
  let zOf : Unit ⊕ ((Fin b → ZMod 2) ⊕ (Fin b → ZMod 2)) →
      (Fin b → ZMod 2) × (Fin b → ZMod 2) :=
    Sum.elim (fun _ => 0) (Sum.elim z0 z₁)
  let WOf : Unit ⊕ ((Fin b → ZMod 2) ⊕ (Fin b → ZMod 2)) →
      Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)) :=
    Sum.elim (fun _ => Wzero) (Sum.elim W0 W₁)
  let tOf : Unit ⊕ ((Fin b → ZMod 2) ⊕ (Fin b → ZMod 2)) → ZMod 2 :=
    Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => 0))
  have hQ_all : ∀ α ∈ I, ∀ w ∈ WOf α, hyperbolicQ (ZMod 2) b (zOf α + w) ≠ tOf α := by
    intro α hα w hw
    rcases α with ⟨⟩ | y | y
    · have hy : w.2 = 0 := hw
      simp [zOf, tOf, hyperbolicQ, hy]
    · have hwy : w.2 = 0 := hw.1
      have hwx : dotProduct w.1 y = 0 := hw.2
      simp [zOf, z0, tOf, hyperbolicQ, hwy, hwx]
    · have hy : y ∈ I₁ := by simpa [I] using hα
      simp [zOf, tOf, hQ₁ y hy w hw]
  have hQ_eq0 : ∀ α ∈ I, tOf α = 1 → ∀ z ∈ affineSheetSet (zOf α) (WOf α),
      hyperbolicQ (ZMod 2) b z = 0 := by
    intro α hα ht z hz
    rw [mem_affineSheetSet] at hz
    have h := hQ_all α hα (z - zOf α) hz
    rw [add_sub_cancel, ht] at h
    generalize hyperbolicQ (ZMod 2) b z = v at h; fin_cases v <;> [rfl; exact absurd rfl h]
  have hQ_eq1 : ∀ α ∈ I, tOf α = 0 → ∀ z ∈ affineSheetSet (zOf α) (WOf α),
      hyperbolicQ (ZMod 2) b z = 1 := by
    intro α hα ht z hz
    rw [mem_affineSheetSet] at hz
    have h := hQ_all α hα (z - zOf α) hz
    rw [add_sub_cancel, ht] at h
    generalize hyperbolicQ (ZMod 2) b z = v at h; fin_cases v <;> [exact absurd rfl h; rfl]
  refine ⟨Unit ⊕ ((Fin b → ZMod 2) ⊕ (Fin b → ZMod 2)), inferInstance, I, zOf, WOf, tOf,
    ?_, hQ_all, ?_, ?_⟩
  · have hcard0 : I₀.card = 2 ^ b - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi]
      simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_disjSum, Finset.card_disjSum, Finset.card_univ, Fintype.card_unit,
      hcard0, hcard₁]
    have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ]; omega
    have hpos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
    omega
  · intro α hα β hβ hne
    rw [Finset.disjoint_left]
    intro z hzα hzβ
    -- If `tOf α ≠ tOf β`, then `Q(z) = 0` and `Q(z) = 1` gives instant contradiction!
    rcases α with ⟨⟩ | y₁ | y₁ <;> rcases β with ⟨⟩ | y₂ | y₂
    · exact hne rfl
    · have hy₂ : y₂ ∈ I₀ := by simpa [I] using hβ
      rw [mem_affineSheetSet] at hzα hzβ
      have h1 : z.2 = 0 := by simpa [zOf, WOf, Wzero] using hzα
      have h2 : z.2 - y₂ = 0 := by simpa [zOf, z0, WOf, W0] using hzβ.1
      have : y₂ = 0 := by rw [h1, zero_sub, neg_eq_zero] at h2; exact h2
      exact Finset.ne_of_mem_erase hy₂ this
    · have h0 := hQ_eq0 _ hα rfl z hzα
      have h1 := hQ_eq1 _ hβ rfl z hzβ
      rw [h0] at h1; exact zero_ne_one h1
    · have hy₁ : y₁ ∈ I₀ := by simpa [I] using hα
      rw [mem_affineSheetSet] at hzα hzβ
      have h1 : z.2 - y₁ = 0 := by simpa [zOf, z0, WOf, W0] using hzα.1
      have h2 : z.2 = 0 := by simpa [zOf, WOf, Wzero] using hzβ
      have : y₁ = 0 := by rw [h2, zero_sub, neg_eq_zero] at h1; exact h1
      exact Finset.ne_of_mem_erase hy₁ this
    · rw [mem_affineSheetSet] at hzα hzβ
      have h1 : z.2 - y₁ = 0 := by simpa [zOf, z0, WOf, W0] using hzα.1
      have h2 : z.2 - y₂ = 0 := by simpa [zOf, z0, WOf, W0] using hzβ.1
      have heq : y₁ = y₂ := (sub_eq_zero.mp h1).symm.trans (sub_eq_zero.mp h2)
      exact hne (by rw [heq])
    · have h0 := hQ_eq0 _ hα rfl z hzα
      have h1 := hQ_eq1 _ hβ rfl z hzβ
      rw [h0] at h1; exact zero_ne_one h1
    · have h1 := hQ_eq1 _ hα rfl z hzα
      have h0 := hQ_eq0 _ hβ rfl z hzβ
      rw [h0] at h1; exact zero_ne_one h1
    · have h1 := hQ_eq1 _ hα rfl z hzα
      have h0 := hQ_eq0 _ hβ rfl z hzβ
      rw [h0] at h1; exact zero_ne_one h1
    · have hy₁ : y₁ ∈ I₁ := by simpa [I] using hα
      have hy₂ : y₂ ∈ I₁ := by simpa [I] using hβ
      have hne' : y₁ ≠ y₂ := fun h => hne (by rw [h])
      exact Finset.disjoint_left.mp (hdisj₁ y₁ hy₁ y₂ hy₂ hne') hzα hzβ
  · intro ⟨x, y⟩
    have hval : hyperbolicQ (ZMod 2) b (x, y) = 0 ∨ hyperbolicQ (ZMod 2) b (x, y) = 1 :=
      zmod2_eq_zero_or_one _
    rcases hval with h0 | h1
    · by_cases hy : y = 0
      · refine ⟨Sum.inl (), Finset.inl_mem_disjSum.mpr (Finset.mem_univ ()), ?_⟩
        rw [mem_affineSheetSet]
        change (x, y).2 - (0 : (Fin b → ZMod 2) × (Fin b → ZMod 2)).2 = 0
        simp [hy]
      · refine ⟨Sum.inr (Sum.inl y),
          Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr
            (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)), ?_⟩
        rw [mem_affineSheetSet]
        exact ⟨by change y - y = 0; exact sub_self y, by change dotProduct (x - 0) y = 0; simpa [hyperbolicQ] using h0⟩
    · obtain ⟨y', hy', hmem⟩ := hcov₁ (x, y) h1
      exact ⟨Sum.inr (Sum.inr y'),
        Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr hy'), hmem⟩

end BinaryExactCovers

/-! ## Section 3 `[ADVANCE 3]`: Multi-Output Symplectic Gauss-Sum Bounds, Matrix Multiplication `q^{b-2m}` & `Res(⊕)` / `⊕`-DT Complexity -/

section MultiOutputAndProofComplexity

/-- An `m`-output bilinear map `B(x, y) = (x · A_0 y, ..., x · A_{m-1} y)` on `K^b × K^b`. -/
def multiBilin {K : Type*} [Field K] {m b : ℕ}
    (A : Fin m → Matrix (Fin b) (Fin b) K)
    (z : (Fin b → K) × (Fin b → K)) : Fin m → K :=
  fun i => matBilinQ (A i) z

lemma dotProduct_multiBilin {K : Type*} [Field K] {m b : ℕ}
    (A : Fin m → Matrix (Fin b) (Fin b) K)
    (lam : Fin m → K) (z : (Fin b → K) × (Fin b → K)) :
    dotProduct lam (multiBilin A z) = matBilinQ (∑ i : Fin m, lam i • A i) z := by
  simp only [dotProduct, multiBilin, matBilinQ, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  calc ∑ i : Fin m, lam i * ∑ t : Fin b, z.1 t * ∑ s : Fin b, A i t s * z.2 s
      = ∑ i : Fin m, ∑ t : Fin b, ∑ s : Fin b, lam i * (z.1 t * (A i t s * z.2 s)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
    _ = ∑ t : Fin b, ∑ s : Fin b, ∑ i : Fin m, z.1 t * ((lam i * A i t s) * z.2 s) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ t : Fin b, z.1 t * ∑ s : Fin b, (∑ i : Fin m, lam i * A i t s) * z.2 s := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]

/-- **`[ADVANCE 3A-1]` Multi-Output Symplectic Surjectivity Above Codimension `ρ - m` (Every `𝔽_q`):**
Let `B : K^b × K^b → K^m` be ANY `m`-output bilinear map over a finite field `K` (`𝔽_q`) whose
nonzero linear combinations `∑ λ_i A_i` all have matrix rank `≥ ρ` (pencil rank `≥ ρ`).
Then EVERY nonempty affine sheet `z₀ + W ⊆ K^b × K^b` of codimension `k ≤ ρ - m`
(`finrank K W + k = 2 * b` and `k + m ≤ ρ`) maps **surjectively onto ALL of `K^m`**! -/
theorem multi_bilinear_surjective_of_codim_le
    {K : Type*} [Field K] [Fintype K] {m b ρ k : ℕ}
    (A : Fin m → Matrix (Fin b) (Fin b) K)
    (hρ : ∀ lam : Fin m → K, lam ≠ 0 → ρ ≤ (∑ i : Fin m, lam i • A i).rank)
    (z₀ : (Fin b → K) × (Fin b → K))
    (W : Submodule K ((Fin b → K) × (Fin b → K)))
    (hk : finrank K W + k = 2 * b)
    (hkm : k + m ≤ ρ)
    (c : Fin m → K) :
    ∃ w ∈ W, multiBilin A (z₀ + w) = c := by
  classical
  obtain ⟨χ⟩ := exists_nontrivialAddChar K
  by_contra hno
  push Not at hno
  have hsum_zero : ∑ lam : Fin m → K, ∑ w : W,
      χ.toFun (dotProduct lam (multiBilin A (z₀ + w.1) - c)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [χ.sum_dotProduct_eq_ite]
    have hne : multiBilin A (z₀ + w.1) - c ≠ 0 := sub_ne_zero.mpr (hno w.1 w.2)
    simp [hne]
  have hsplit : ∑ lam : Fin m → K, ∑ w : W,
      χ.toFun (dotProduct lam (multiBilin A (z₀ + w.1) - c)) =
      (Fintype.card W : ℂ) +
      ∑ lam ∈ Finset.univ.erase (0 : Fin m → K), ∑ w : W,
        χ.toFun (dotProduct lam (multiBilin A (z₀ + w.1) - c)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m → K))]
    simp [χ.map_zero]
  rw [hsplit] at hsum_zero
  have hdom : finrank K ((Fin b → K) × (Fin b → K)) = 2 * b := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype]; simp; omega
  have hbound : ∀ lam ∈ Finset.univ.erase (0 : Fin m → K),
      ‖∑ w : W, χ.toFun (dotProduct lam (multiBilin A (z₀ + w.1) - c))‖ *
        ((Fintype.card K : ℝ) ^ m) ≤ (Fintype.card W : ℝ) := by
    intro lam hlam
    have hlam0 : lam ≠ 0 := Finset.ne_of_mem_erase hlam
    let M : Matrix (Fin b) (Fin b) K := ∑ i : Fin m, lam i • A i
    let q : W → K := fun w => dotProduct lam (multiBilin A (z₀ + w.1) - c)
    let ωW : W →ₗ[K] W →ₗ[K] K := restrictBilin (matBilinPolar M) W
    have hpolar : ∀ u w : W, q (w + u) - q w = q u - q 0 + ωW u w := by
      intro u w
      have hq : ∀ v : W, q v = matBilinQ M (z₀ + v.1) - dotProduct lam c := by
        intro v
        simp only [q, dotProduct_sub, dotProduct_multiBilin, M]
      rw [hq (w + u), hq w, hq u, hq 0]
      simp only [Submodule.coe_add, Submodule.coe_zero, add_zero]
      have h1 : matBilinQ M (z₀ + (w.1 + u.1)) - matBilinQ M (z₀ + w.1) =
          matBilinQ M u.1 - matBilinQ M 0 + matBilinPolar M u.1 (z₀ + w.1) := by
        have hrw : z₀ + (w.1 + u.1) = (z₀ + w.1) + u.1 := by abel
        rw [hrw]; exact matBilinQ_polar M u.1 (z₀ + w.1)
      have h2 : matBilinQ M (z₀ + u.1) - matBilinQ M z₀ =
          matBilinQ M u.1 - matBilinQ M 0 + matBilinPolar M u.1 z₀ := matBilinQ_polar M u.1 z₀
      have h3 : matBilinPolar M u.1 (z₀ + w.1) =
          matBilinPolar M u.1 z₀ + ωW u w := map_add (matBilinPolar M u.1) z₀ w.1
      linear_combination h1 - h2 + h3
    have hrk : 2 * m ≤ finrank K (LinearMap.range ωW) := by
      have hdrop := finrank_range_restrictBilin_add_two_mul_codim
        (matBilinPolar M) W (k := k) (by rw [hdom]; exact hk)
      rw [finrank_range_matBilinPolar M] at hdrop
      have hM : ρ ≤ M.rank := hρ lam hlam0
      change 2 * M.rank ≤ finrank K (LinearMap.range ωW) + 2 * k at hdrop
      omega
    exact χ.quad_gauss_sum_norm_mul_pow_le q ωW hpolar hrk
  have hnorm_eq : (Fintype.card W : ℝ) =
      ‖∑ lam ∈ Finset.univ.erase (0 : Fin m → K),
        ∑ w : W, χ.toFun (dotProduct lam (multiBilin A (z₀ + w.1) - c))‖ := by
    have hneg : (Fintype.card W : ℂ) =
        -(∑ lam ∈ Finset.univ.erase (0 : Fin m → K),
          ∑ w : W, χ.toFun (dotProduct lam (multiBilin A (z₀ + w.1) - c))) :=
      eq_neg_of_add_eq_zero_left hsum_zero
    have h1 := congrArg norm hneg
    rw [Complex.norm_natCast, norm_neg] at h1
    exact h1
  have hle_sum : (Fintype.card W : ℝ) * ((Fintype.card K : ℝ) ^ m) ≤
      ((Finset.univ.erase (0 : Fin m → K)).card : ℝ) * (Fintype.card W : ℝ) := by
    calc (Fintype.card W : ℝ) * ((Fintype.card K : ℝ) ^ m)
        = ‖∑ lam ∈ Finset.univ.erase (0 : Fin m → K),
            ∑ w : W, χ.toFun (dotProduct lam (multiBilin A (z₀ + w.1) - c))‖ *
            ((Fintype.card K : ℝ) ^ m) := by rw [← hnorm_eq]
      _ ≤ (∑ lam ∈ Finset.univ.erase (0 : Fin m → K),
            ‖∑ w : W, χ.toFun (dotProduct lam (multiBilin A (z₀ + w.1) - c))‖) *
            ((Fintype.card K : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg (Nat.cast_nonneg _) _)
      _ = ∑ lam ∈ Finset.univ.erase (0 : Fin m → K),
            ‖∑ w : W, χ.toFun (dotProduct lam (multiBilin A (z₀ + w.1) - c))‖ *
            ((Fintype.card K : ℝ) ^ m) := Finset.sum_mul _ _ _
      _ ≤ ∑ _lam ∈ Finset.univ.erase (0 : Fin m → K), (Fintype.card W : ℝ) :=
          Finset.sum_le_sum hbound
      _ = ((Finset.univ.erase (0 : Fin m → K)).card : ℝ) * (Fintype.card W : ℝ) := by simp
  have hcard_erase : (Finset.univ.erase (0 : Fin m → K)).card = Fintype.card K ^ m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi]
    simp
  have hWpos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hleKm : ((Fintype.card K ^ m : ℕ) : ℝ) ≤ ((Fintype.card K ^ m - 1 : ℕ) : ℝ) := by
    rw [hcard_erase] at hle_sum
    push_cast
    nlinarith
  have hnat : Fintype.card K ^ m ≤ Fintype.card K ^ m - 1 := by exact_mod_cast hleKm
  have hpos : 1 ≤ Fintype.card K ^ m := Nat.one_le_pow _ _ Fintype.card_pos
  omega

/-- **`[ADVANCE 3A-2]` Multi-Output Bilinear Sheet-Cover Lower Bound (`≥ q^{ρ - m + 1}`):**
For any `m`-output bilinear map `B : K^b × K^b → K^m` of pencil rank `≥ ρ` (with `m ≤ ρ`),
any finite cover of `K^b × K^b` by affine sheets that each avoid some target `c_α ∈ K^m`
requires **at least `|K| ^ (ρ - m + 1)` sheets**! -/
theorem multi_bilinear_sheet_cover_lb
    {K : Type*} [Field K] [Fintype K] {m b ρ : ℕ} (hρ1 : 1 ≤ ρ) (hmρ : m ≤ ρ) (hρb : ρ ≤ b)
    (A : Fin m → Matrix (Fin b) (Fin b) K)
    (hρ : ∀ lam : Fin m → K, lam ≠ 0 → ρ ≤ (∑ i : Fin m, lam i • A i).rank)
    {ι : Type*} (I : Finset ι)
    (zOf : ι → (Fin b → K) × (Fin b → K))
    (WOf : ι → Submodule K ((Fin b → K) × (Fin b → K)))
    (cOf : ι → Fin m → K)
    (havoid : ∀ α ∈ I, ∀ w ∈ WOf α, multiBilin A (zOf α + w) ≠ cOf α)
    (hcover : ∀ z : (Fin b → K) × (Fin b → K), ∃ α ∈ I, z ∈ affineSheetSet (zOf α) (WOf α)) :
    Fintype.card K ^ (ρ - m + 1) ≤ I.card := by
  classical
  have hdom : finrank K ((Fin b → K) × (Fin b → K)) = 2 * b := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype]; simp; omega
  have hdim_le : ∀ α ∈ I, finrank K (WOf α) ≤ 2 * b - (ρ - m + 1) := by
    intro α hα
    have hWle : finrank K (WOf α) ≤ 2 * b := by
      rw [← hdom]; exact Submodule.finrank_le _
    by_contra hgt; push Not at hgt
    obtain ⟨w, hw, hhit⟩ := multi_bilinear_surjective_of_codim_le A hρ (zOf α) (WOf α)
      (k := 2 * b - finrank K (WOf α)) (by omega) (by omega) (cOf α)
    exact havoid α hα w hw hhit
  have htot : (Finset.univ : Finset ((Fin b → K) × (Fin b → K))).card =
      Fintype.card K ^ (2 * b) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_add, show b + b = 2 * b by omega]
  have hsub : (Finset.univ : Finset ((Fin b → K) × (Fin b → K))) ⊆
      I.biUnion (fun α => affineSheetSet (zOf α) (WOf α)) := by
    intro z _; obtain ⟨α, hα, hm⟩ := hcover z; exact Finset.mem_biUnion.mpr ⟨α, hα, hm⟩
  have hle : Fintype.card K ^ (2 * b) ≤ I.card * Fintype.card K ^ (2 * b - (ρ - m + 1)) := by
    calc Fintype.card K ^ (2 * b)
        = (Finset.univ : Finset ((Fin b → K) × (Fin b → K))).card := htot.symm
      _ ≤ (I.biUnion (fun α => affineSheetSet (zOf α) (WOf α))).card := Finset.card_le_card hsub
      _ ≤ ∑ α ∈ I, (affineSheetSet (zOf α) (WOf α)).card := Finset.card_biUnion_le
      _ ≤ ∑ _α ∈ I, Fintype.card K ^ (2 * b - (ρ - m + 1)) := by
          refine Finset.sum_le_sum fun α hα => ?_
          rw [card_affineSheetSet]
          exact Nat.pow_le_pow_right Fintype.card_pos (hdim_le α hα)
      _ = I.card * Fintype.card K ^ (2 * b - (ρ - m + 1)) := by rw [Finset.sum_const, smul_eq_mul]
  have hle_exp : ρ - m + 1 ≤ 2 * b := by
    have : ρ - m ≤ ρ := Nat.sub_le ρ m
    omega
  have hpow : Fintype.card K ^ (2 * b) =
      Fintype.card K ^ (ρ - m + 1) * Fintype.card K ^ (2 * b - (ρ - m + 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow] at hle
  exact Nat.le_of_mul_le_mul_right hle (pow_pos Fintype.card_pos _)

/-- **`[ADVANCE 3A-3]` Exact Tightness Witness for `m = 2`, ALL `ρ ≥ 2` over `𝔽₂` (`codim = ρ - 1 = ρ - m + 1`):**
For EVERY `ρ ≥ 2` and `b = ρ + 1`, the explicit direct-sum bilinear map
`B = (𝔽₄-mult) ⊕ Toeplitz_{ρ - 2} : 𝔽₂^b × 𝔽₂^b → 𝔽₂²` has:
1. Exact pencil rank `≥ ρ` (every nonzero `λ · B` has matrix rank `≥ ρ`);
2. An explicit fiber-avoiding affine sheet `z₀ + W` of exact codimension `ρ - 1 = ρ - m + 1`
   (`finrank W = 2 * b - (ρ - 1)`) avoiding `c = ![1, 0]`!
Together with `hyperbolic_nonzero_avoiding_dim_b` (`m = 1`), this proves `codim(W) ≥ ρ - m + 1`
is **pointwise tight** for `m = 1` (all `𝔽_q`) and `m = 2` (all `ρ ≥ 2` over `𝔽₂`)! -/
theorem multi_bilinear_tight_witness_m2_f2 {ρ : ℕ} (hρ2 : 2 ≤ ρ) :
    let b := ρ + 1
    ∃ (A : Fin 2 → Matrix (Fin b) (Fin b) (ZMod 2))
      (z₀ : (Fin b → ZMod 2) × (Fin b → ZMod 2))
      (W : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
      (c : Fin 2 → ZMod 2),
      (∀ lam : Fin 2 → ZMod 2, lam ≠ 0 → ρ ≤ (∑ i : Fin 2, lam i • A i).rank) ∧
      finrank (ZMod 2) W + (ρ - 1) = 2 * b ∧
      ∀ w ∈ W, multiBilin A (z₀ + w) ≠ c := by
  let b : ℕ := ρ + 1
  -- `A0`: identity on `0..ρ-1` (so `(A0) i j = 1` iff `i.val < ρ ∧ i.val = j.val`).
  let A0 : Matrix (Fin b) (Fin b) (ZMod 2) := fun i j =>
    if i.val < ρ ∧ i.val = j.val then 1 else 0
  -- `A1`: `[[0, 1], [1, 1]]` on `{0, 1}`, and `(A1) i j = 1` iff `2 ≤ i.val ∧ i.val < ρ ∧ j.val = i.val + 1`.
  let A1 : Matrix (Fin b) (Fin b) (ZMod 2) := fun i j =>
    if i.val = 0 ∧ j.val = 1 then 1
    else if i.val = 1 ∧ j.val = 0 then 1
    else if i.val = 1 ∧ j.val = 1 then 1
    else if 2 ≤ i.val ∧ i.val < ρ ∧ j.val = i.val + 1 then 1
    else 0
  let A : Fin 2 → Matrix (Fin b) (Fin b) (ZMod 2) := ![A0, A1]
  -- Helper: show a matrix `M` has `ρ ≤ M.rank` by exhibiting `ρ` vectors whose images are linearly independent,
  -- or by showing `M *ᵥ v = 0 → ∀ i < ρ, v i = 0` on a `ρ`-dim subspace!
  -- Actually even easier: for each `M ∈ {A0, A1, A0 + A1}`, show `LinearMap.ker M.mulVecLin` has finrank `≤ 1`!
  -- Because `M.rank + finrank (ker M) = b = ρ + 1`, so `finrank (ker M) ≤ 1 ↔ ρ ≤ M.rank`!!
  -- CHECK THAT!!
  --   * For `A0`: `A0 *ᵥ v = 0 → ∀ i < ρ, v i = 0` => `ker A0 ≤ span {e_ρ}` (dim `≤ 1`)!
  --   * For `A1`: `A1 *ᵥ v = 0` gives:
  --       row 0: `v 1 = 0`, row 1: `v 0 + v 1 = 0 ⇒ v 0 = 0`,
  --       row `i` (`2 ≤ i < ρ`): `v (i + 1) = 0`!
  --       So ALL coords EXCEPT `v 2` are `0` => `ker A1 ≤ span {e_2}` (dim `≤ 1`)!
  --   * For `A0 + A1`: `(A0 + A1) *ᵥ v = 0` gives:
  --       row 0: `v 0 + v 1 = 0`, row 1: `v 0 = 0 ⇒ v 0 = v 1 = 0`,
  --       row `i` (`2 ≤ i < ρ`): `v i + v (i + 1) = 0 ⇒ v i = v (i + 1)`!
  --       So ALL `v 2 = v 3 = ... = v ρ` => `ker (A0 + A1) ≤ span {∑_{t ≥ 2} e_t}` (dim `≤ 1`)!
  -- OH!! WHAT A 10-LINE GEM!!
  have hker_le_one : ∀ (M : Matrix (Fin b) (Fin b) (ZMod 2)) (u : Fin b → ZMod 2),
      (∀ v : Fin b → ZMod 2, M.mulVec v = 0 → ∃ a : ZMod 2, v = a • u) →
      ρ ≤ M.rank := by
    intro M u hu
    have hle : LinearMap.ker M.mulVecLin ≤ Submodule.span (ZMod 2) {u} := by
      intro v hv
      obtain ⟨a, rfl⟩ := hu v hv
      exact Submodule.mem_span_singleton.mpr ⟨a, rfl⟩
    have hker_le : finrank (ZMod 2) (LinearMap.ker M.mulVecLin) ≤ 1 := by
      calc finrank (ZMod 2) (LinearMap.ker M.mulVecLin)
          ≤ finrank (ZMod 2) (Submodule.span (ZMod 2) ({u} : Set (Fin b → ZMod 2))) :=
            Submodule.finrank_mono hle
        _ ≤ 1 := by
            by_cases hu0 : u = 0
            · subst hu0
              rw [Submodule.span_zero_singleton, finrank_bot]
              exact Nat.zero_le 1
            · rw [finrank_span_singleton hu0]
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hdom : finrank (ZMod 2) (Fin b → ZMod 2) = b := by rw [Module.finrank_pi_fintype]; simp
    rw [hdom] at hrn
    change M.rank + finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = b at hrn
    omega
  have hA0_rk : ρ ≤ A0.rank := by
    refine hker_le_one A0 (Pi.single ⟨ρ, by omega⟩ 1) ?_
    intro v hv
    refine ⟨v ⟨ρ, by omega⟩, ?_⟩
    ext t
    by_cases ht : t.val < ρ
    · have hrow : ∑ j : Fin b, A0 t j * v j = 0 := congrFun hv t
      have hsum : ∑ j : Fin b, A0 t j * v j = v t := by
        rw [Finset.sum_eq_single t]
        · simp [A0, ht]
        · intro j _ hne
          have hne' : t.val ≠ j.val := fun h => hne (Fin.ext h.symm)
          simp [A0, hne']
        · intro h; exact absurd (Finset.mem_univ t) h
      rw [hsum] at hrow
      have htne : t ≠ ⟨ρ, by omega⟩ := fun h => by
        have hv' := congrArg Fin.val h; dsimp at hv'; omega
      simp [hrow, Pi.single_eq_of_ne htne]
    · have hteq : t = ⟨ρ, by omega⟩ := Fin.ext (by
        have hlt : t.val < ρ + 1 := t.isLt
        change t.val = ρ
        omega)
      rw [hteq]
      simp
  have hA1_rk : ρ ≤ A1.rank := by
    let u : Fin b → ZMod 2 := Pi.single ⟨2, by omega⟩ 1
    refine hker_le_one A1 u ?_
    intro v hv
    have hv1 : v ⟨1, by omega⟩ = 0 := by
      have h0 : ∑ j : Fin b, A1 ⟨0, by omega⟩ j * v j = 0 := congrFun hv ⟨0, by omega⟩
      have hsum : ∑ j : Fin b, A1 ⟨0, by omega⟩ j * v j = v ⟨1, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨1, by omega⟩]
        · simp [A1]
        · intro j _ hne
          have hne' : j.val ≠ 1 := fun h => hne (Fin.ext h)
          simp [A1, hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hsum.symm.trans h0
    have hv0 : v ⟨0, by omega⟩ = 0 := by
      have h1 : ∑ j : Fin b, A1 ⟨1, by omega⟩ j * v j = 0 := congrFun hv ⟨1, by omega⟩
      have hsum : ∑ j : Fin b, A1 ⟨1, by omega⟩ j * v j =
          v ⟨0, by omega⟩ + v ⟨1, by omega⟩ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin b))]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ (⟨1, by omega⟩ : Fin b)⟩)]
        have hrest : ∑ j ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin b)).erase ⟨1, by omega⟩,
            A1 ⟨1, by omega⟩ j * v j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne1 : j.val ≠ 1 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
          have hne0 : j.val ≠ 0 := fun h => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) (Fin.ext h)
          have hval : A1 ⟨1, by omega⟩ j = 0 := by
            simp only [A1, hne0, hne1, and_false, ↓reduceIte]
            simp
          rw [hval, zero_mul]
        rw [hrest, add_zero]
        simp [A1]
      rw [hsum, hv1, add_zero] at h1
      exact h1
    have hv_gt2 : ∀ t : Fin b, 3 ≤ t.val → v t = 0 := by
      intro t ht
      have hrow : ∑ j : Fin b, A1 ⟨t.val - 1, by omega⟩ j * v j = 0 := congrFun hv ⟨t.val - 1, by omega⟩
      have hsum : ∑ j : Fin b, A1 ⟨t.val - 1, by omega⟩ j * v j = v t := by
        rw [Finset.sum_eq_single t]
        · have h1 : t.val - 1 ≠ 0 := by omega
          have h2 : t.val - 1 ≠ 1 := by omega
          have h3 : 2 ≤ t.val - 1 := by omega
          have h4 : t.val - 1 < ρ := by have := t.isLt; change t.val < ρ + 1 at this; omega
          have h5 : t.val - 1 + 1 = t.val := by omega
          have hval : A1 ⟨t.val - 1, by omega⟩ t = 1 := by
            simp only [A1, h1, h2, h3, h4, h5, false_and, ↓reduceIte, and_self]
          rw [hval, one_mul]
        · intro j _ hne
          have h1 : t.val - 1 ≠ 0 := by omega
          have h2 : t.val - 1 ≠ 1 := by omega
          have h5 : j.val ≠ t.val - 1 + 1 := fun h => hne (Fin.ext (by omega))
          have hval : A1 ⟨t.val - 1, by omega⟩ j = 0 := by
            simp only [A1, h1, h2, h5, false_and, and_false, ↓reduceIte]
          rw [hval, zero_mul]
        · intro h; exact absurd (Finset.mem_univ t) h
      exact hsum.symm.trans hrow
    refine ⟨v ⟨2, by omega⟩, ?_⟩
    ext t
    by_cases h2 : t.val = 2
    · have hteq : t = ⟨2, by omega⟩ := Fin.ext h2
      rw [hteq]; simp [u]
    · have htne : t ≠ ⟨2, by omega⟩ := fun h => h2 (congrArg Fin.val h)
      simp only [Pi.smul_apply, smul_eq_mul, u, Pi.single_eq_of_ne htne, mul_zero]
      by_cases h0 : t.val = 0
      · exact (Fin.ext h0 : t = ⟨0, by omega⟩) ▸ hv0
      · by_cases h1 : t.val = 1
        · exact (Fin.ext h1 : t = ⟨1, by omega⟩) ▸ hv1
        · exact hv_gt2 t (by omega)
  have hA01_rk : ρ ≤ (A0 + A1).rank := by
    let u : Fin b → ZMod 2 := fun t => if 2 ≤ t.val then 1 else 0
    refine hker_le_one (A0 + A1) u ?_
    intro v hv
    have hv0 : v ⟨0, by omega⟩ = 0 := by
      have h1 : ∑ j : Fin b, (A0 ⟨1, by omega⟩ j + A1 ⟨1, by omega⟩ j) * v j = 0 :=
        congrFun hv ⟨1, by omega⟩
      have hsum : ∑ j : Fin b, (A0 ⟨1, by omega⟩ j + A1 ⟨1, by omega⟩ j) * v j =
          v ⟨0, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [A0, A1]
        · intro j _ hne
          by_cases hj1 : j.val = 1
          · have h1ρ : 1 < ρ := by omega
            have hval : A0 ⟨1, by omega⟩ j + A1 ⟨1, by omega⟩ j = 0 := by
              simp [A0, A1, hj1, h1ρ, zmod2_add_self]
            rw [hval, zero_mul]
          · have hj0 : j.val ≠ 0 := fun h => hne (Fin.ext h)
            have h1j : (1 : ℕ) ≠ j.val := fun h => hj1 h.symm
            have hval : A0 ⟨1, by omega⟩ j + A1 ⟨1, by omega⟩ j = 0 := by
              simp only [A0, A1, hj0, hj1, h1j, and_false, ↓reduceIte]
              simp
            rw [hval, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hsum.symm.trans h1
    have hv1 : v ⟨1, by omega⟩ = 0 := by
      have h0 : ∑ j : Fin b, (A0 ⟨0, by omega⟩ j + A1 ⟨0, by omega⟩ j) * v j = 0 :=
        congrFun hv ⟨0, by omega⟩
      have hsum : ∑ j : Fin b, (A0 ⟨0, by omega⟩ j + A1 ⟨0, by omega⟩ j) * v j =
          v ⟨0, by omega⟩ + v ⟨1, by omega⟩ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin b))]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ (⟨1, by omega⟩ : Fin b)⟩)]
        have hrest : ∑ j ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin b)).erase ⟨1, by omega⟩,
            (A0 ⟨0, by omega⟩ j + A1 ⟨0, by omega⟩ j) * v j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne1 : j.val ≠ 1 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
          have hne0 : (0 : ℕ) ≠ j.val := fun h => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) (Fin.ext h.symm)
          have hval : A0 ⟨0, by omega⟩ j + A1 ⟨0, by omega⟩ j = 0 := by
            simp only [A0, A1, hne1, hne0, and_false, ↓reduceIte]
            simp
          rw [hval, zero_mul]
        rw [hrest, add_zero]
        have h0ρ : 0 < ρ := by omega
        simp [A0, A1, h0ρ]
      rw [hsum, hv0, zero_add] at h0
      exact h0
    have hstep : ∀ i : ℕ, 2 ≤ i → (hi : i < ρ) →
        v ⟨i, by omega⟩ = v ⟨i + 1, by omega⟩ := by
      intro i hi2 hi
      have hrow : ∑ j : Fin b, (A0 ⟨i, by omega⟩ j + A1 ⟨i, by omega⟩ j) * v j = 0 :=
        congrFun hv ⟨i, by omega⟩
      have hsum : ∑ j : Fin b, (A0 ⟨i, by omega⟩ j + A1 ⟨i, by omega⟩ j) * v j =
          v ⟨i, by omega⟩ + v ⟨i + 1, by omega⟩ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, by omega⟩ : Fin b))]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ (⟨i + 1, by omega⟩ : Fin b)⟩)]
        have hrest : ∑ j ∈ (Finset.univ.erase (⟨i, by omega⟩ : Fin b)).erase ⟨i + 1, by omega⟩,
            (A0 ⟨i, by omega⟩ j + A1 ⟨i, by omega⟩ j) * v j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne1 : j.val ≠ i + 1 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
          have hne0 : i ≠ j.val := fun h => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) (Fin.ext h.symm)
          have hi0 : i ≠ 0 := by omega
          have hi1 : i ≠ 1 := by omega
          have hval : A0 ⟨i, by omega⟩ j + A1 ⟨i, by omega⟩ j = 0 := by
            simp only [A0, A1, hi0, hi1, hne1, hne0, and_false, false_and, ↓reduceIte, add_zero]
          rw [hval, zero_mul]
        rw [hrest, add_zero]
        have hi0 : i ≠ 0 := by omega
        have hi1 : i ≠ 1 := by omega
        have hne_i : i ≠ i + 1 := by omega
        have hval1 : A0 ⟨i, by omega⟩ ⟨i, by omega⟩ + A1 ⟨i, by omega⟩ ⟨i, by omega⟩ = 1 := by
          simp only [A0, A1, hi, hi2, hi0, hi1, hne_i, and_self, and_false, ↓reduceIte, add_zero]
        have hval2 : A0 ⟨i, by omega⟩ ⟨i + 1, by omega⟩ + A1 ⟨i, by omega⟩ ⟨i + 1, by omega⟩ = 1 := by
          simp only [A0, A1, hi, hi2, hi0, hi1, hne_i, and_self, false_and, and_false, ↓reduceIte, zero_add]
        rw [hval1, hval2, one_mul, one_mul]
      rw [hsum] at hrow
      have h := congrArg (· + v ⟨i + 1, by omega⟩) hrow
      rw [add_assoc, zmod2_add_self, add_zero, zero_add] at h
      exact h
    have hconst : ∀ t : ℕ, 2 ≤ t → (ht : t < b) → v ⟨t, ht⟩ = v ⟨2, by omega⟩ := by
      intro t ht2 ht
      induction t with
      | zero => omega
      | succ n ih =>
        by_cases hn2 : n < 2
        · have : n + 1 = 2 := by omega
          congr 1; exact Fin.ext this
        · have h1 := hstep n (by omega) (by change n + 1 < ρ + 1 at ht; omega)
          have h2 := ih (by omega) (by omega)
          exact h1.symm.trans h2
    refine ⟨v ⟨2, by omega⟩, ?_⟩
    ext t
    by_cases ht2 : 2 ≤ t.val
    · change v t = v ⟨2, by omega⟩ * (if 2 ≤ t.val then 1 else 0)
      rw [hconst t.val ht2 t.isLt]
      simp [ht2]
    · have h0' : (if 2 ≤ t.val then (1 : ZMod 2) else 0) = 0 := by simp [ht2]
      change v t = v ⟨2, by omega⟩ * (if 2 ≤ t.val then 1 else 0)
      rw [h0', mul_zero]
      by_cases h0 : t.val = 0
      · exact (Fin.ext h0 : t = ⟨0, by omega⟩) ▸ hv0
      · exact (Fin.ext (show t.val = 1 by omega) : t = ⟨1, by omega⟩) ▸ hv1
  -- Define the codimension `ρ - 1` affine sheet: `x 1 + y 1 = 1` and `x t = 0` for all `2 ≤ t < ρ`!
  let i1 : Fin b := ⟨1, by change 1 < ρ + 1; omega⟩
  let z₀ : (Fin b → ZMod 2) × (Fin b → ZMod 2) := (Pi.single i1 1, 0)
  let L : ((Fin b → ZMod 2) × (Fin b → ZMod 2)) →ₗ[ZMod 2] (Fin (ρ - 1) → ZMod 2) :=
    { toFun := fun z k =>
        if k.val = 0 then z.1 i1 + z.2 i1
        else z.1 ⟨k.val + 1, by change k.val + 1 < ρ + 1; omega⟩
      map_add' := fun a c => by
        ext k; dsimp only [Pi.add_apply]; split_ifs
        · change (a.1 i1 + c.1 i1) + (a.2 i1 + c.2 i1) = (a.1 i1 + a.2 i1) + (c.1 i1 + c.2 i1); ring
        · rfl
      map_smul' := fun s a => by
        ext k; dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs
        · change s * a.1 i1 + s * a.2 i1 = s * (a.1 i1 + a.2 i1); ring
        · rfl }
  have hL_surj : Function.Surjective L := by
    intro rhs
    let x : Fin b → ZMod 2 := fun t =>
      if t.val = 1 then rhs ⟨0, by omega⟩
      else if h : 2 ≤ t.val ∧ t.val < ρ then rhs ⟨t.val - 1, by omega⟩
      else 0
    refine ⟨(x, 0), ?_⟩
    ext k
    by_cases hk0 : k.val = 0
    · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk_eq]
      simp [L, x, i1]
    · change (if k.val = 0 then _ else x ⟨k.val + 1, by change k.val + 1 < ρ + 1; omega⟩) = rhs k
      simp only [hk0, ↓reduceIte, x]
      have hge2 : 2 ≤ k.val + 1 ∧ k.val + 1 < ρ := by omega
      have hne1 : k.val + 1 ≠ 1 := by omega
      simp only [hne1, ↓reduceIte, hge2]
      simp
  let W : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)) := LinearMap.ker L
  refine ⟨A, z₀, W, ![1, 0], ?_, ?_, ?_⟩
  · -- Pencil rank `≥ ρ`!
    intro lam hlam
    have hcases : (lam 0 = 1 ∧ lam 1 = 0) ∨ (lam 0 = 0 ∧ lam 1 = 1) ∨ (lam 0 = 1 ∧ lam 1 = 1) := by
      rcases zmod2_eq_zero_or_one (lam 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (lam 1) with h1 | h1
      · exfalso; apply hlam; ext i; fin_cases i <;> [exact h0; exact h1]
      · right; left; exact ⟨h0, h1⟩
      · left; exact ⟨h0, h1⟩
      · right; right; exact ⟨h0, h1⟩
    rw [Fin.sum_univ_two]
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simpa [A, h0, h1] using hA0_rk
    · simpa [A, h0, h1] using hA1_rk
    · simpa [A, h0, h1] using hA01_rk
  · -- Codimension `= ρ - 1`!
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top] at hrn
    have hdom : finrank (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)) = 2 * b := by
      rw [Module.finrank_prod, Module.finrank_pi_fintype]; simp; omega
    have hcod : finrank (ZMod 2) (Fin (ρ - 1) → ZMod 2) = ρ - 1 := by
      rw [Module.finrank_pi_fintype]; simp
    rw [hdom, hcod] at hrn
    change (ρ - 1) + finrank (ZMod 2) W = 2 * b at hrn
    dsimp only [b] at hrn ⊢
    omega
  · -- Avoids `c = ![1, 0]`!
    intro w hw hhit
    set x := (z₀ + w).1
    set y := (z₀ + w).2
    have hxy1 : x i1 + y i1 = 1 := by
      have h0 := congrFun hw ⟨0, by omega⟩
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Pi.zero_apply] at h0
      change (z₀.1 i1 + w.1 i1) + (z₀.2 i1 + w.2 i1) = 1
      have hz0 : z₀.1 i1 = 1 ∧ z₀.2 i1 = 0 := ⟨by simp [z₀], rfl⟩
      rw [hz0.1, hz0.2]
      calc (1 + w.1 i1) + (0 + w.2 i1) = 1 + (w.1 i1 + w.2 i1) := by ring
        _ = 1 + 0 := by rw [h0]
        _ = 1 := add_zero 1
    have hx_zero : ∀ t : Fin b, 2 ≤ t.val → t.val < ρ → x t = 0 := by
      intro t ht2 htρ
      have hk := congrFun hw ⟨t.val - 1, by omega⟩
      have hne0 : t.val - 1 ≠ 0 := by omega
      change (if t.val - 1 = 0 then _ else w.1 ⟨t.val - 1 + 1, by omega⟩) = 0 at hk
      simp only [hne0, ↓reduceIte] at hk
      have hteq : (⟨t.val - 1 + 1, by omega⟩ : Fin b) = t :=
        Fin.ext (by change t.val - 1 + 1 = t.val; omega)
      rw [hteq] at hk
      change z₀.1 t + w.1 t = 0
      have htne : t ≠ i1 := fun h => by subst h; simp [i1] at ht2
      simp [z₀, Pi.single_eq_of_ne htne, hk]
    have hB0 : x ⟨0, by omega⟩ * y ⟨0, by omega⟩ + x i1 * y i1 = 1 := by
      have h0 : ∑ i : Fin b, x i * ∑ j : Fin b, A0 i j * y j = 1 := congrFun hhit 0
      have hsum : ∑ i : Fin b, x i * ∑ j : Fin b, A0 i j * y j =
          x ⟨0, by omega⟩ * y ⟨0, by omega⟩ + x i1 * y i1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin b))]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff, i1], Finset.mem_univ i1⟩)]
        have hrest : ∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin b)).erase i1,
            x i * ∑ j : Fin b, A0 i j * y j = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hne1 : i.val ≠ 1 := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
          have hne0 : i.val ≠ 0 := fun h => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)) (Fin.ext h)
          by_cases hiρ : i.val < ρ
          · rw [hx_zero i (by omega) hiρ, zero_mul]
          · simp [A0, hiρ]
        rw [hrest, add_zero]
        have ht0 : ∑ j : Fin b, A0 ⟨0, by omega⟩ j * y j = y ⟨0, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [A0, show 0 < ρ by omega]
          · intro j _ hne; have hne' : (0 : ℕ) ≠ j.val := fun h => hne (Fin.ext h.symm); simp [A0, hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        have ht1 : ∑ j : Fin b, A0 i1 j * y j = y i1 := by
          rw [Finset.sum_eq_single i1]
          · simp [A0, i1, show 1 < ρ by omega]
          · intro j _ hne; have hne' : i1.val ≠ j.val := fun h => hne (Fin.ext h.symm); simp [A0, hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [ht0, ht1]
      exact hsum.symm.trans h0
    have hB1 : x ⟨0, by omega⟩ * y i1 + x i1 * y ⟨0, by omega⟩ + x i1 * y i1 = 0 := by
      have h1 : ∑ i : Fin b, x i * ∑ j : Fin b, A1 i j * y j = 0 := congrFun hhit 1
      have hsum : ∑ i : Fin b, x i * ∑ j : Fin b, A1 i j * y j =
          x ⟨0, by omega⟩ * y i1 + x i1 * y ⟨0, by omega⟩ + x i1 * y i1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin b))]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff, i1], Finset.mem_univ i1⟩)]
        have hrest : ∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin b)).erase i1,
            x i * ∑ j : Fin b, A1 i j * y j = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hne1 : i.val ≠ 1 := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
          have hne0 : i.val ≠ 0 := fun h => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)) (Fin.ext h)
          by_cases hiρ : i.val < ρ
          · rw [hx_zero i (by omega) hiρ, zero_mul]
          · have hsum0 : ∑ j : Fin b, A1 i j * y j = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              have hval : A1 i j = 0 := by
                simp only [A1, hne0, hne1, hiρ, false_and, and_false, ↓reduceIte]
              rw [hval, zero_mul]
            rw [hsum0, mul_zero]
        rw [hrest, add_zero]
        have ht0 : ∑ j : Fin b, A1 ⟨0, by omega⟩ j * y j = y i1 := by
          rw [Finset.sum_eq_single i1]
          · simp [A1, i1]
          · intro j _ hne; have hne' : j.val ≠ 1 := fun h => hne (Fin.ext h); simp [A1, hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        have ht1 : ∑ j : Fin b, A1 i1 j * y j = y ⟨0, by omega⟩ + y i1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin b))]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff, i1], Finset.mem_univ i1⟩)]
          have hr : ∑ j ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin b)).erase i1,
              A1 i1 j * y j = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hne1 : j.val ≠ 1 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
            have hne0 : j.val ≠ 0 := fun h => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) (Fin.ext h)
            have hval : A1 i1 j = 0 := by
              simp only [A1, i1, hne0, hne1, and_false, ↓reduceIte]
              simp
            rw [hval, zero_mul]
          rw [hr, add_zero]
          simp [A1, i1]
        rw [ht0, ht1]
        ring
      exact hsum.symm.trans h1
    -- Finally: in `ZMod 2`, `x0*y0 + x1*y1 = 1` and `x0*y1 + x1*y0 + x1*y1 = 0` contradicts `x1 + y1 = 1`!
    set a0 : ZMod 2 := x ⟨0, by omega⟩
    set a1 : ZMod 2 := x i1
    set b0 : ZMod 2 := y ⟨0, by omega⟩
    set b1 : ZMod 2 := y i1
    have hcontr : ∀ p q r s : ZMod 2, p * r + q * s = 1 → p * s + q * r + q * s = 0 → q + s = 1 → False := by
      intro p q r s; fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;> decide
    exact hcontr a0 a1 b0 b1 hB0 hB1 hxy1

/-! ### `[ADVANCE 3B]` Rank-Stratified Symplectic Bound for Matrix Multiplication `X * Yᵀ` (`q^{b - 2m}`) & `m = 2, b = 2` Wall -/

/-- Frobenius inner product of two `m × m` matrices `⟨Λ, T⟩ = ∑ i, ∑ j, Λ i j * T i j`. -/
def matInner {K : Type*} [Field K] {m : ℕ} (Λ T : Matrix (Fin m) (Fin m) K) : K :=
  ∑ i : Fin m, ∑ j : Fin m, Λ i j * T i j

/-- Quadratic form `Q_Λ(X, Y) = ⟨Λ, X * Yᵀ⟩` on `(K^{m × b}) × (K^{m × b})`. -/
def matmulQ {K : Type*} [Field K] {m : ℕ} (b : ℕ) (Λ : Matrix (Fin m) (Fin m) K)
    (z : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) : K :=
  matInner Λ (z.1 * z.2.transpose)

/-- Polar bilinear form of `matmulQ b Λ` on `(K^{m × b}) × (K^{m × b})`. -/
def matmulPolar {K : Type*} [Field K] {m : ℕ} (b : ℕ) (Λ : Matrix (Fin m) (Fin m) K) :
    (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) →ₗ[K]
    (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) →ₗ[K] K where
  toFun z₁ :=
    { toFun := fun z₂ => matInner Λ (z₁.1 * z₂.2.transpose) + matInner Λ (z₂.1 * z₁.2.transpose)
      map_add' := fun a c => by
        simp only [matInner, Prod.fst_add, Prod.snd_add, Matrix.transpose_add, Matrix.mul_add,
          Matrix.add_mul, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun s a => by
        simp only [matInner, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul,
          Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
  map_add' a c := by
    apply LinearMap.ext; intro z₂
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, matInner, Prod.fst_add,
      Prod.snd_add, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
      mul_add, Finset.sum_add_distrib]
    ring
  map_smul' s a := by
    apply LinearMap.ext; intro z₂
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, matInner,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Matrix.transpose_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_apply]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring

lemma matmulQ_polar {K : Type*} [Field K] {m b : ℕ} (Λ : Matrix (Fin m) (Fin m) K)
    (u w : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) :
    matmulQ b Λ (w + u) - matmulQ b Λ w =
      matmulQ b Λ u - matmulQ b Λ 0 + matmulPolar b Λ u w := by
  simp only [matmulQ, matmulPolar, matInner, Prod.fst_add, Prod.snd_add, Prod.fst_zero,
    Prod.snd_zero, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero, sub_zero, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_add,
    Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- **Exact Polar-Rank Formula for `⟨Λ, X * Yᵀ⟩`:**
`finrank K (LinearMap.range (matmulPolar b Λ)) = 2 * b * Λ.rank`! -/
lemma finrank_range_matmulPolar {K : Type*} [Field K] {m : ℕ} (b : ℕ)
    (Λ : Matrix (Fin m) (Fin m) K) :
    finrank K (LinearMap.range (matmulPolar b Λ)) = 2 * b * Λ.rank := by
  have hmatInner_col : ∀ (X Y : Matrix (Fin m) (Fin b) K),
      matInner Λ (X * Y.transpose) =
        ∑ t : Fin b, dotProduct (fun i => X i t) (Λ.mulVec (fun j => Y j t)) := by
    intro X Y
    simp only [matInner, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec]
    calc ∑ i : Fin m, ∑ j : Fin m, Λ i j * ∑ t : Fin b, X i t * Y j t
        = ∑ i : Fin m, ∑ t : Fin b, ∑ j : Fin m, X i t * (Λ i j * Y j t) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            calc ∑ j : Fin m, Λ i j * ∑ t : Fin b, X i t * Y j t
                = ∑ j : Fin m, ∑ t : Fin b, X i t * (Λ i j * Y j t) := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun t _ => by ring
              _ = ∑ t : Fin b, ∑ j : Fin m, X i t * (Λ i j * Y j t) := Finset.sum_comm
      _ = ∑ t : Fin b, ∑ i : Fin m, X i t * ∑ j : Fin m, Λ i j * Y j t := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ =>
              (Finset.mul_sum _ _ _).symm
  have hmatInner_col_tr : ∀ (X Y : Matrix (Fin m) (Fin b) K),
      matInner Λ (X * Y.transpose) =
        ∑ t : Fin b, dotProduct (Λ.transpose.mulVec (fun i => X i t)) (fun j => Y j t) := by
    intro X Y
    rw [hmatInner_col]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
    calc ∑ i : Fin m, X i t * ∑ j : Fin m, Λ i j * Y j t
        = ∑ i : Fin m, ∑ j : Fin m, (Λ i j * X i t) * Y j t := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin m, ∑ i : Fin m, (Λ i j * X i t) * Y j t := Finset.sum_comm
      _ = ∑ j : Fin m, (∑ i : Fin m, Λ i j * X i t) * Y j t := by
            refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  have hker_iff : ∀ z : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K,
      z ∈ LinearMap.ker (matmulPolar b Λ) ↔
        (∀ t : Fin b, Λ.transpose.mulVec (fun i => z.1 i t) = 0) ∧
        (∀ t : Fin b, Λ.mulVec (fun j => z.2 j t) = 0) := by
    intro ⟨X, Y⟩
    constructor
    · intro hz
      constructor
      · intro t; ext j
        let E : Matrix (Fin m) (Fin b) K := fun j' t' => if j' = j ∧ t' = t then 1 else 0
        have h := LinearMap.congr_fun hz (0, E)
        simp only [matmulPolar, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
          Matrix.zero_mul, matInner, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
          add_zero] at h
        rw [show ∑ i : Fin m, ∑ j' : Fin m, Λ i j' * (X * E.transpose) i j' =
          matInner Λ (X * E.transpose) from rfl, hmatInner_col_tr] at h
        have hsum : ∑ t' : Fin b, dotProduct (Λ.transpose.mulVec (fun i => X i t')) (fun j' => E j' t') =
            (Λ.transpose.mulVec (fun i => X i t)) j := by
          rw [Finset.sum_eq_single t]
          · simp only [dotProduct, E]
            rw [Finset.sum_eq_single j]
            · simp
            · intro j' _ hne; simp [hne]
            · intro hc; exact absurd (Finset.mem_univ j) hc
          · intro t' _ hne
            simp [dotProduct, E, hne]
          · intro hc; exact absurd (Finset.mem_univ t) hc
        rwa [hsum] at h
      · intro t; ext i
        let E : Matrix (Fin m) (Fin b) K := fun i' t' => if i' = i ∧ t' = t then 1 else 0
        have h := LinearMap.congr_fun hz (E, 0)
        simp only [matmulPolar, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
          Matrix.transpose_zero, Matrix.mul_zero, matInner, Matrix.zero_apply, mul_zero,
          Finset.sum_const_zero, zero_add] at h
        rw [show ∑ i' : Fin m, ∑ j : Fin m, Λ i' j * (E * Y.transpose) i' j =
          matInner Λ (E * Y.transpose) from rfl, hmatInner_col] at h
        have hsum : ∑ t' : Fin b, dotProduct (fun i' => E i' t') (Λ.mulVec (fun j => Y j t')) =
            (Λ.mulVec (fun j => Y j t)) i := by
          rw [Finset.sum_eq_single t]
          · simp only [dotProduct, E]
            rw [Finset.sum_eq_single i]
            · simp
            · intro i' _ hne; simp [hne]
            · intro hc; exact absurd (Finset.mem_univ i) hc
          · intro t' _ hne
            simp [dotProduct, E, hne]
          · intro hc; exact absurd (Finset.mem_univ t) hc
        rwa [hsum] at h
    · rintro ⟨hX, hY⟩
      apply LinearMap.ext; rintro ⟨X₂, Y₂⟩
      change matInner Λ (X * Y₂.transpose) + matInner Λ (X₂ * Y.transpose) = 0
      rw [hmatInner_col_tr X Y₂, hmatInner_col X₂ Y]
      simp [hX, hY]
  -- Linear equivalence `ker (matmulPolar b Λ) ≃ₗ (Fin b → ker Λᵀ) × (Fin b → ker Λ)`!
  let e : LinearMap.ker (matmulPolar b Λ) ≃ₗ[K]
      ((Fin b → LinearMap.ker Λ.transpose.mulVecLin) × (Fin b → LinearMap.ker Λ.mulVecLin)) :=
    { toFun := fun z =>
        (fun t => ⟨fun i => z.1.1 i t, ((hker_iff z.1).mp z.2).1 t⟩,
         fun t => ⟨fun j => z.1.2 j t, ((hker_iff z.1).mp z.2).2 t⟩)
      invFun := fun p =>
        ⟨(fun i t => (p.1 t).1 i, fun j t => (p.2 t).1 j),
         (hker_iff _).mpr ⟨fun t => (p.1 t).2, fun t => (p.2 t).2⟩⟩
      left_inv := fun ⟨⟨X, Y⟩, _⟩ => rfl
      right_inv := fun ⟨p₁, p₂⟩ => by
        apply Prod.ext <;> (ext t i; rfl)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_dim : finrank K (LinearMap.ker (matmulPolar b Λ)) =
      b * finrank K (LinearMap.ker Λ.transpose.mulVecLin) +
      b * finrank K (LinearMap.ker Λ.mulVecLin) := by
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp [Finset.sum_const, smul_eq_mul]
  have hrn_tot := LinearMap.finrank_range_add_finrank_ker (matmulPolar b Λ)
  have hdom : finrank K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) = 2 * m * b := by
    rw [Module.finrank_prod, Module.finrank_matrix]
    simp; ring
  have hrn_L := LinearMap.finrank_range_add_finrank_ker Λ.mulVecLin
  have hrn_Lt := LinearMap.finrank_range_add_finrank_ker Λ.transpose.mulVecLin
  have hm_dim : finrank K (Fin m → K) = m := by rw [Module.finrank_pi_fintype]; simp
  rw [hm_dim] at hrn_L hrn_Lt
  change Λ.rank + finrank K (LinearMap.ker Λ.mulVecLin) = m at hrn_L
  change Λ.transpose.rank + finrank K (LinearMap.ker Λ.transpose.mulVecLin) = m at hrn_Lt
  have htr : Λ.transpose.rank = Λ.rank := Matrix.rank_transpose Λ
  rw [hdom, hker_dim] at hrn_tot
  nlinarith

/-- **Elementary Rank-`s` Matrix Counting Bound (`N_q(m, s) ≤ q^{2 m s}`):**
Every `m × m` matrix of rank `s` factors as `U * V` (`U : m × s`, `V : s × m`), hence
at most `|K| ^ (2 * m * s)` matrices over `K` have rank `s`! -/
lemma card_matrix_rank_eq_le {K : Type*} [Field K] [Fintype K] [DecidableEq K] (m s : ℕ) :
    (Finset.univ.filter fun Λ : Matrix (Fin m) (Fin m) K => Λ.rank = s).card ≤
      Fintype.card K ^ (2 * m * s) := by
  classical
  let f : Matrix (Fin m) (Fin s) K × Matrix (Fin s) (Fin m) K → Matrix (Fin m) (Fin m) K :=
    fun p => p.1 * p.2
  have hsub : (Finset.univ.filter fun Λ : Matrix (Fin m) (Fin m) K => Λ.rank = s) ⊆
      Finset.univ.image f := by
    intro Λ hΛ
    have hrk : finrank K (LinearMap.range Λ.mulVecLin) = s := (Finset.mem_filter.mp hΛ).2
    let B := (Module.finBasis K (LinearMap.range Λ.mulVecLin)).reindex (finCongr hrk)
    let U : Matrix (Fin m) (Fin s) K := fun i r => (B r).1 i
    have hcol : ∀ j : Fin m, (fun i => Λ i j) ∈ LinearMap.range Λ.mulVecLin := by
      intro j
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      change dotProduct (Λ i) (Pi.single j 1) = Λ i j
      rw [dotProduct_single, mul_one]
    let V : Matrix (Fin s) (Fin m) K := fun r j => B.repr ⟨fun i => Λ i j, hcol j⟩ r
    refine Finset.mem_image.mpr ⟨(U, V), Finset.mem_univ _, ?_⟩
    ext i j
    change ∑ r : Fin s, (B r).1 i * B.repr ⟨fun i' => Λ i' j, hcol j⟩ r = Λ i j
    have hsum := B.sum_repr ⟨fun i' => Λ i' j, hcol j⟩
    have hi := congrArg (fun z : LinearMap.range Λ.mulVecLin => z.1 i) hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hi
    rw [← hi]
    refine Finset.sum_congr rfl fun r _ => mul_comm _ _
  calc (Finset.univ.filter fun Λ : Matrix (Fin m) (Fin m) K => Λ.rank = s).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Matrix (Fin m) (Fin s) K × Matrix (Fin s) (Fin m) K)).card :=
        Finset.card_image_le
    _ = Fintype.card K ^ (2 * m * s) := by
        rw [Finset.card_univ, Fintype.card_prod]
        have h1 : Fintype.card (Matrix (Fin m) (Fin s) K) = Fintype.card K ^ (m * s) := by
          change Fintype.card (Fin m → Fin s → K) = _
          simp [Fintype.card_pi, ← pow_mul, mul_comm]
        have h2 : Fintype.card (Matrix (Fin s) (Fin m) K) = Fintype.card K ^ (s * m) := by
          change Fintype.card (Fin s → Fin m → K) = _
          simp [Fintype.card_pi, ← pow_mul, mul_comm]
        rw [h1, h2, ← pow_add]
        congr 1; ring

/-- **`[ADVANCE 3B-1]` Symplectic Surjectivity of Matrix Multiplication `X * Yᵀ` at Codimension `k ≤ b - 2m - 1`:**
Over EVERY finite field `K` (`𝔽_q`), for EVERY `m ≥ 1` and `b ≥ 2 * m + 1`, EVERY nonempty affine
sheet `z₀ + W ⊆ (K^{m × b})²` of codimension `k ≤ b - 2 * m - 1` maps **surjectively onto ALL
`m × m` matrices `T ∈ K^{m × m}`** under `(X, Y) ↦ X * Yᵀ`! -/
theorem matmul_symplectic_surjective_of_codim_le
    {K : Type*} [Field K] [Fintype K] {m b k : ℕ} (hm : 1 ≤ m) (hb : 2 * m + 1 ≤ b)
    (hk_le : k ≤ b - 2 * m - 1)
    (z₀ : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (hk : finrank K W + k = 2 * m * b)
    (T : Matrix (Fin m) (Fin m) K) :
    ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2.transpose = T := by
  classical
  obtain ⟨χ⟩ := exists_nontrivialAddChar K
  by_contra hno
  push Not at hno
  -- Matrix indicator: `∑ Λ, χ(matInner Λ (X * Yᵀ - T)) = 0` for every `w ∈ W`.
  have hmat_ind : ∀ D : Matrix (Fin m) (Fin m) K, D ≠ 0 →
      ∑ Λ : Matrix (Fin m) (Fin m) K, χ.toFun (matInner Λ D) = 0 := by
    intro D hD
    let L : Matrix (Fin m) (Fin m) K →ₗ[K] K :=
      { toFun := fun Λ => matInner Λ D
        map_add' := fun Λ₁ Λ₂ => by
          simp only [matInner, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c Λ => by
          simp only [matInner, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
            RingHom.id_apply] }
    have hL : L ≠ 0 := by
      intro h0
      apply hD
      ext i j
      let E : Matrix (Fin m) (Fin m) K := fun i' j' => if i' = i ∧ j' = j then 1 else 0
      have hE := LinearMap.congr_fun h0 E
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, matInner, E] at hE
      have hsum : ∑ i' : Fin m, ∑ j' : Fin m, (if i' = i ∧ j' = j then (1 : K) else 0) * D i' j' =
          D i j := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hne; simp [hne]
          · intro hc; exact absurd (Finset.mem_univ j) hc
        · intro i' _ hne; simp [hne]
        · intro hc; exact absurd (Finset.mem_univ i) hc
      exact hsum.symm.trans hE
    exact χ.sum_linear_eq_zero L hL
  have hsum_zero : ∑ Λ : Matrix (Fin m) (Fin m) K, ∑ w : W,
      χ.toFun (matInner Λ ((z₀ + w.1).1 * (z₀ + w.1).2.transpose - T)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun w _ =>
      hmat_ind _ (sub_ne_zero.mpr (hno w.1 w.2))
  have hsplit : ∑ Λ : Matrix (Fin m) (Fin m) K, ∑ w : W,
      χ.toFun (matInner Λ ((z₀ + w.1).1 * (z₀ + w.1).2.transpose - T)) =
      (Fintype.card W : ℂ) +
      ∑ Λ ∈ Finset.univ.erase (0 : Matrix (Fin m) (Fin m) K), ∑ w : W,
        χ.toFun (matInner Λ ((z₀ + w.1).1 * (z₀ + w.1).2.transpose - T)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Matrix (Fin m) (Fin m) K))]
    simp [matInner, χ.map_zero]
  rw [hsplit] at hsum_zero
  have hdom : finrank K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) = 2 * m * b := by
    rw [Module.finrank_prod, Module.finrank_matrix]; simp; ring
  -- Bound each nonzero `Λ` of rank `s ≥ 1` by `|W| * |K|^{-(b*s - k)}`!
  have hterm_bound : ∀ Λ : Matrix (Fin m) (Fin m) K, 1 ≤ Λ.rank →
      ‖∑ w : W, χ.toFun (matInner Λ ((z₀ + w.1).1 * (z₀ + w.1).2.transpose - T))‖ *
        ((Fintype.card K : ℝ) ^ (b * Λ.rank - k)) ≤ (Fintype.card W : ℝ) := by
    intro Λ hΛpos
    let q : W → K := fun w => matInner Λ ((z₀ + w.1).1 * (z₀ + w.1).2.transpose - T)
    let ωW := restrictBilin (matmulPolar b Λ) W
    have hpolar : ∀ u w : W, q (w + u) - q w = q u - q 0 + ωW u w := by
      intro u w
      have hq : ∀ v : W, q v = matmulQ b Λ (z₀ + v.1) - matInner Λ T := by
        intro v
        simp only [q, matmulQ, matInner, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hq (w + u), hq w, hq u, hq 0]
      simp only [Submodule.coe_add, Submodule.coe_zero, add_zero]
      have h1 : matmulQ b Λ (z₀ + (w.1 + u.1)) - matmulQ b Λ (z₀ + w.1) =
          matmulQ b Λ u.1 - matmulQ b Λ 0 + matmulPolar b Λ u.1 (z₀ + w.1) := by
        have hrw : z₀ + (w.1 + u.1) = (z₀ + w.1) + u.1 := by abel
        rw [hrw]; exact matmulQ_polar Λ u.1 (z₀ + w.1)
      have h2 : matmulQ b Λ (z₀ + u.1) - matmulQ b Λ z₀ =
          matmulQ b Λ u.1 - matmulQ b Λ 0 + matmulPolar b Λ u.1 z₀ := matmulQ_polar Λ u.1 z₀
      have h3 : matmulPolar b Λ u.1 (z₀ + w.1) =
          matmulPolar b Λ u.1 z₀ + ωW u w := map_add (matmulPolar b Λ u.1) z₀ w.1
      linear_combination h1 - h2 + h3
    have hrk : 2 * (b * Λ.rank - k) ≤ finrank K (LinearMap.range ωW) := by
      have hdrop := finrank_range_restrictBilin_add_two_mul_codim
        (matmulPolar b Λ) W (k := k) (by rw [hdom]; exact hk)
      rw [finrank_range_matmulPolar b Λ] at hdrop
      have hkb : k ≤ b * Λ.rank := by
        have h1 : b ≤ b * Λ.rank := Nat.le_mul_of_pos_right b (by omega)
        omega
      change 2 * b * Λ.rank ≤ finrank K (LinearMap.range ωW) + 2 * k at hdrop
      rw [mul_assoc] at hdrop
      omega
    exact χ.quad_gauss_sum_norm_mul_pow_le q ωW hpolar hrk
  -- Stratify `Finset.univ.erase 0` by `s = Λ.rank ∈ Finset.Icc 1 m`!
  set qR : ℝ := (Fintype.card K : ℝ)
  have hqR_ge2 : (2 : ℝ) ≤ qR := by
    change (2 : ℝ) ≤ (Fintype.card K : ℝ)
    have h2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
    exact_mod_cast h2
  have hqR_pos : (0 : ℝ) < qR := by linarith
  have hnorm_eq : (Fintype.card W : ℝ) =
      ‖∑ Λ ∈ Finset.univ.erase (0 : Matrix (Fin m) (Fin m) K),
        ∑ w : W, χ.toFun (matInner Λ ((z₀ + w.1).1 * (z₀ + w.1).2.transpose - T))‖ := by
    have hneg : (Fintype.card W : ℂ) =
        -(∑ Λ ∈ Finset.univ.erase (0 : Matrix (Fin m) (Fin m) K),
          ∑ w : W, χ.toFun (matInner Λ ((z₀ + w.1).1 * (z₀ + w.1).2.transpose - T))) :=
      eq_neg_of_add_eq_zero_left hsum_zero
    have h1 := congrArg norm hneg
    rw [Complex.norm_natCast, norm_neg] at h1
    exact h1
  have hsum_strat :
      ∑ Λ ∈ Finset.univ.erase (0 : Matrix (Fin m) (Fin m) K),
        ‖∑ w : W, χ.toFun (matInner Λ ((z₀ + w.1).1 * (z₀ + w.1).2.transpose - T))‖ ≤
      ∑ s ∈ Finset.Icc 1 m,
        ((Finset.univ.filter fun Λ : Matrix (Fin m) (Fin m) K => Λ.rank = s).card : ℝ) *
          ((Fintype.card W : ℝ) / (qR ^ (b * s - k))) := by
    have hpart : Finset.univ.erase (0 : Matrix (Fin m) (Fin m) K) =
        (Finset.Icc 1 m).biUnion (fun s => Finset.univ.filter fun Λ : Matrix (Fin m) (Fin m) K => Λ.rank = s) := by
      ext Λ
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_filter, true_and]
      constructor
      · intro hΛ0
        refine ⟨Λ.rank, ⟨?_, ?_⟩, rfl⟩
        · by_contra h0
          have hrk0 : Λ.rank = 0 := by omega
          apply hΛ0
          have hbot : LinearMap.range Λ.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hrk0
          ext i j
          have hcol : (fun i' => Λ i' j) ∈ LinearMap.range Λ.mulVecLin :=
            ⟨Pi.single j 1, by ext i'; change dotProduct (Λ i') (Pi.single j 1) = Λ i' j; rw [dotProduct_single, mul_one]⟩
          have hzero : (fun i' => Λ i' j) = 0 := (Submodule.mem_bot (R := K)).mp (hbot ▸ hcol)
          exact congrFun hzero i
        · have hle := Submodule.finrank_le (LinearMap.range Λ.mulVecLin)
          have hcod : finrank K (Fin m → K) = m := by rw [Module.finrank_pi_fintype]; simp
          rw [hcod] at hle
          exact hle
      · rintro ⟨s, ⟨hs1, _⟩, hrk⟩ h0
        subst h0
        have : (0 : Matrix (Fin m) (Fin m) K).rank = 0 := Matrix.rank_zero
        omega
    have hpw : Set.PairwiseDisjoint (Finset.Icc 1 m : Set ℕ)
        (fun s => Finset.univ.filter fun Λ : Matrix (Fin m) (Fin m) K => Λ.rank = s) := by
      intro s₁ _ s₂ _ hne
      rw [Function.onFun, Finset.disjoint_filter]
      intro Λ _ h1 h2; exact hne (h1.symm.trans h2)
    rw [hpart, Finset.sum_biUnion hpw]
    refine Finset.sum_le_sum fun s hs => ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    calc ∑ Λ ∈ Finset.univ.filter (fun Λ : Matrix (Fin m) (Fin m) K => Λ.rank = s),
          ‖∑ w : W, χ.toFun (matInner Λ ((z₀ + w.1).1 * (z₀ + w.1).2.transpose - T))‖
        ≤ ∑ _Λ ∈ Finset.univ.filter (fun Λ : Matrix (Fin m) (Fin m) K => Λ.rank = s),
            ((Fintype.card W : ℝ) / (qR ^ (b * s - k))) := by
          refine Finset.sum_le_sum fun Λ hΛ => ?_
          have hΛs : Λ.rank = s := (Finset.mem_filter.mp hΛ).2
          have htb := hterm_bound Λ (by omega)
          rw [hΛs] at htb
          exact (le_div_iff₀ (pow_pos hqR_pos _)).mpr htb
      _ = ((Finset.univ.filter fun Λ : Matrix (Fin m) (Fin m) K => Λ.rank = s).card : ℝ) *
            ((Fintype.card W : ℝ) / (qR ^ (b * s - k))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Now apply `card_matrix_rank_eq_le` and sum the geometric series!
  set Q : ℝ := qR ^ (b - 2 * m)
  have hQ_ge_qR : qR ≤ Q := by
    have h1 : (1 : ℕ) ≤ b - 2 * m := by omega
    calc qR = qR ^ 1 := (pow_one qR).symm
      _ ≤ qR ^ (b - 2 * m) := pow_le_pow_right₀ (by linarith) h1
  have hQ_gt1 : (1 : ℝ) < Q := by linarith
  have hQ_pos : (0 : ℝ) < Q := by linarith
  have hgeom : ∑ s ∈ Finset.Icc 1 m, (Q⁻¹) ^ s < (1 : ℝ) / (Q - 1) := by
    have hshift : ∑ s ∈ Finset.Icc 1 m, (Q⁻¹) ^ s = Q⁻¹ * ∑ i ∈ Finset.range m, (Q⁻¹) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun s _ => s - 1) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
      · intro s₁ hs₁ s₂ hs₂ h
        rw [Finset.mem_Icc] at hs₁ hs₂; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s hs; rw [Finset.mem_Icc] at hs
        conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hshift, geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ hQ_gt1))]
    have hnum : (Q⁻¹ ^ m - 1) / (Q⁻¹ - 1) = (1 - Q⁻¹ ^ m) / (1 - Q⁻¹) := by
      have : Q⁻¹ - 1 = -(1 - Q⁻¹) := by ring
      have : Q⁻¹ ^ m - 1 = -(1 - Q⁻¹ ^ m) := by ring
      rw [‹Q⁻¹ ^ m - 1 = _›, ‹Q⁻¹ - 1 = _›, neg_div_neg_eq]
    rw [hnum]
    have hmul_den : Q⁻¹ * ((1 - Q⁻¹ ^ m) / (1 - Q⁻¹)) = (1 - Q⁻¹ ^ m) / (Q - 1) := by
      have hne : Q ≠ 0 := ne_of_gt hQ_pos
      have hne1 : Q - 1 ≠ 0 := ne_of_gt (by linarith)
      have hne2 : 1 - Q⁻¹ ≠ 0 := by
        intro h; have := sub_eq_zero.mp h; have : Q = 1 := by field_simp [hne] at this; linarith
        linarith
      field_simp [hne, hne1, hne2]
    rw [hmul_den]
    have hpow_pos : (0 : ℝ) < Q⁻¹ ^ m := pow_pos (inv_pos.mpr hQ_pos) m
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  have hfinal_lt :
      ∑ s ∈ Finset.Icc 1 m,
        ((Finset.univ.filter fun Λ : Matrix (Fin m) (Fin m) K => Λ.rank = s).card : ℝ) *
          ((Fintype.card W : ℝ) / (qR ^ (b * s - k))) < (Fintype.card W : ℝ) := by
    have hWpos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hstep1 :
        ∑ s ∈ Finset.Icc 1 m,
          ((Finset.univ.filter fun Λ : Matrix (Fin m) (Fin m) K => Λ.rank = s).card : ℝ) *
            ((Fintype.card W : ℝ) / (qR ^ (b * s - k))) ≤
        (Fintype.card W : ℝ) * (qR ^ k * ∑ s ∈ Finset.Icc 1 m, (Q⁻¹) ^ s) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs => ?_
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hcard_le : ((Finset.univ.filter fun Λ : Matrix (Fin m) (Fin m) K => Λ.rank = s).card : ℝ) ≤
          qR ^ (2 * m * s) := by
        have hnat := card_matrix_rank_eq_le (K := K) m s
        have hcast : (((Finset.univ.filter fun Λ : Matrix (Fin m) (Fin m) K => Λ.rank = s).card : ℕ) : ℝ) ≤
            ((Fintype.card K ^ (2 * m * s) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        simpa only [qR, Nat.cast_pow] using hcast
      have hpow_eq : qR ^ (2 * m * s) / qR ^ (b * s - k) = qR ^ k * (Q⁻¹) ^ s := by
        have hkb : k ≤ b * s := by
          have : b ≤ b * s := Nat.le_mul_of_pos_right b (by omega)
          omega
        have hsplit_e : (b - 2 * m) * s + 2 * m * s = b * s := by
          have : (b - 2 * m) * s = b * s - 2 * m * s := Nat.sub_mul b (2 * m) s
          have h2ms : 2 * m * s ≤ b * s := Nat.mul_le_mul_right s (by omega)
          omega
        have hQpow : Q ^ s = qR ^ ((b - 2 * m) * s) := by
          simp only [Q, ← pow_mul]
        have hden : qR ^ (b * s - k) * qR ^ k = qR ^ (2 * m * s) * Q ^ s := by
          rw [hQpow, ← pow_add, ← pow_add, Nat.sub_add_cancel hkb, add_comm, hsplit_e]
        rw [inv_pow]
        have hne1 : qR ^ (b * s - k) ≠ 0 := ne_of_gt (pow_pos hqR_pos _)
        have hne2 : Q ^ s ≠ 0 := ne_of_gt (pow_pos hQ_pos _)
        field_simp [hne1, hne2]
        linarith [hden]
      calc ((Finset.univ.filter fun Λ : Matrix (Fin m) (Fin m) K => Λ.rank = s).card : ℝ) *
              ((Fintype.card W : ℝ) / qR ^ (b * s - k))
          ≤ qR ^ (2 * m * s) * ((Fintype.card W : ℝ) / qR ^ (b * s - k)) :=
            mul_le_mul_of_nonneg_right hcard_le (div_nonneg (le_of_lt hWpos) (le_of_lt (pow_pos hqR_pos _)))
        _ = (Fintype.card W : ℝ) * (qR ^ (2 * m * s) / qR ^ (b * s - k)) := by ring
        _ = (Fintype.card W : ℝ) * (qR ^ k * (Q⁻¹) ^ s) := by rw [hpow_eq]
    have hqk_le : qR ^ k * ((1 : ℝ) / (Q - 1)) ≤ 1 := by
      have hpow_le : qR ^ k * qR ≤ Q := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by linarith) (by omega)
      have h1 : qR ^ k ≤ Q - 1 := by
        nlinarith [hqR_ge2, hQ_ge_qR, hpow_le]
      rw [mul_one_div]
      exact (div_le_one (by linarith)).mpr h1
    have hlt2 : qR ^ k * ∑ s ∈ Finset.Icc 1 m, (Q⁻¹) ^ s < 1 := by
      calc qR ^ k * ∑ s ∈ Finset.Icc 1 m, (Q⁻¹) ^ s
          < qR ^ k * ((1 : ℝ) / (Q - 1)) :=
            mul_lt_mul_of_pos_left hgeom (pow_pos hqR_pos k)
        _ ≤ 1 := hqk_le
    calc _ ≤ (Fintype.card W : ℝ) * (qR ^ k * ∑ s ∈ Finset.Icc 1 m, (Q⁻¹) ^ s) := hstep1
      _ < (Fintype.card W : ℝ) * 1 := mul_lt_mul_of_pos_left hlt2 hWpos
      _ = (Fintype.card W : ℝ) := mul_one _
  have hcontr : (Fintype.card W : ℝ) < (Fintype.card W : ℝ) := by
    calc (Fintype.card W : ℝ)
        = ‖∑ Λ ∈ Finset.univ.erase (0 : Matrix (Fin m) (Fin m) K),
            ∑ w : W, χ.toFun (matInner Λ ((z₀ + w.1).1 * (z₀ + w.1).2.transpose - T))‖ := hnorm_eq
      _ ≤ ∑ Λ ∈ Finset.univ.erase (0 : Matrix (Fin m) (Fin m) K),
            ‖∑ w : W, χ.toFun (matInner Λ ((z₀ + w.1).1 * (z₀ + w.1).2.transpose - T))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ s ∈ Finset.Icc 1 m,
            ((Finset.univ.filter fun Λ : Matrix (Fin m) (Fin m) K => Λ.rank = s).card : ℝ) *
              ((Fintype.card W : ℝ) / (qR ^ (b * s - k))) := hsum_strat
      _ < (Fintype.card W : ℝ) := hfinal_lt
  exact lt_irrefl _ hcontr

/-- **`[ADVANCE 3B-2]` Exponentially Sharper Matrix-Multiplication Sheet-Cover Lower Bound (`≥ q^{b - 2m}`):**
Over EVERY finite field `K` (`𝔽_q`), for `m ≥ 1` and `b ≥ 2 * m + 1`, every cover of `(K^{m×b})²`
by affine sheets avoiding fibers of `(X, Y) ↦ X * Yᵀ` has size **`≥ |K| ^ (b - 2 * m)`**!
Over `𝔽₂`, this gives **`≥ 2 ^ (b - 2 * m)`**, **doubling Track 10's exponent** from
`⌊(b - m) / 2⌋ + 1 ≈ b / 2` to `b - 2m ≈ b` as `b` grows! -/
theorem matmul_symplectic_sheet_cover_lb
    {K : Type*} [Field K] [Fintype K] {m b : ℕ} (hm : 1 ≤ m) (hb : 2 * m + 1 ≤ b)
    {ι : Type*} (I : Finset ι)
    (zOf : ι → Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (WOf : ι → Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (TOf : ι → Matrix (Fin m) (Fin m) K)
    (havoid : ∀ α ∈ I, ∀ w ∈ WOf α, (zOf α + w).1 * (zOf α + w).2.transpose ≠ TOf α)
    (hcover : ∀ z : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K,
      ∃ α ∈ I, z ∈ affineSheetSet (zOf α) (WOf α)) :
    Fintype.card K ^ (b - 2 * m) ≤ I.card := by
  classical
  have hdom : finrank K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) = 2 * m * b := by
    rw [Module.finrank_prod, Module.finrank_matrix]; simp; ring
  have hdim_le : ∀ α ∈ I, finrank K (WOf α) ≤ 2 * m * b - (b - 2 * m) := by
    intro α hα
    have hWle : finrank K (WOf α) ≤ 2 * m * b := by rw [← hdom]; exact Submodule.finrank_le _
    by_contra hgt; push Not at hgt
    obtain ⟨w, hw, hhit⟩ := matmul_symplectic_surjective_of_codim_le hm hb
      (k := 2 * m * b - finrank K (WOf α)) (by omega) (zOf α) (WOf α) (by omega) (TOf α)
    exact havoid α hα w hw hhit
  have htot : (Finset.univ : Finset (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)).card =
      Fintype.card K ^ (2 * m * b) := by
    rw [Finset.card_univ, Fintype.card_prod]
    have h1 : Fintype.card (Matrix (Fin m) (Fin b) K) = Fintype.card K ^ (m * b) := by
      change Fintype.card (Fin m → Fin b → K) = _
      simp [Fintype.card_pi, ← pow_mul, mul_comm]
    rw [h1, ← pow_add]; congr 1; ring
  have hsub : (Finset.univ : Finset (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)) ⊆
      I.biUnion (fun α => affineSheetSet (zOf α) (WOf α)) := by
    intro z _; obtain ⟨α, hα, hm⟩ := hcover z; exact Finset.mem_biUnion.mpr ⟨α, hα, hm⟩
  have hle : Fintype.card K ^ (2 * m * b) ≤
      I.card * Fintype.card K ^ (2 * m * b - (b - 2 * m)) := by
    calc Fintype.card K ^ (2 * m * b)
        = (Finset.univ : Finset (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)).card :=
          htot.symm
      _ ≤ (I.biUnion (fun α => affineSheetSet (zOf α) (WOf α))).card := Finset.card_le_card hsub
      _ ≤ ∑ α ∈ I, (affineSheetSet (zOf α) (WOf α)).card := Finset.card_biUnion_le
      _ ≤ ∑ _α ∈ I, Fintype.card K ^ (2 * m * b - (b - 2 * m)) := by
          refine Finset.sum_le_sum fun α hα => ?_
          rw [card_affineSheetSet]
          exact Nat.pow_le_pow_right Fintype.card_pos (hdim_le α hα)
      _ = I.card * Fintype.card K ^ (2 * m * b - (b - 2 * m)) := by rw [Finset.sum_const, smul_eq_mul]
  have hb_le : b - 2 * m ≤ 2 * m * b := by
    have : b ≤ 2 * m * b := Nat.le_mul_of_pos_left b (by omega)
    omega
  have hpow : Fintype.card K ^ (2 * m * b) =
      Fintype.card K ^ (b - 2 * m) * Fintype.card K ^ (2 * m * b - (b - 2 * m)) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow] at hle
  exact Nat.le_of_mul_le_mul_right hle (pow_pos Fintype.card_pos _)

/-- **`[ADVANCE 3B']` Sharp Arbitrary-Field Matrix Multiplication Surjectivity (`codim ≤ b - m → surjective`, Every Field `K`!):**
*(Purely linear-algebraic sharpening suggested by Astra-6.3, upgrading `matmul_symplectic_surjective_of_codim_le`
from `b - 2m` over finite fields to the sharp threshold `b - m + 1` over EVERY field `K`, finite or infinite!)*
For EVERY field `K`, ALL `m, b : ℕ` with `m ≤ b`, and ANY affine sheet `z₀ + W ⊆ (K^{m×b})²` of
codimension `k ≤ b - m` (i.e. `2 * m * b - k ≤ finrank K W`), the matrix-product map `(X, Y) ↦ X * Yᵀ`
is **surjective onto ALL of `K^{m×m}`**!
In particular, every fiber-avoiding affine sheet for `X * Yᵀ` has codimension `≥ b - m + 1`,
matching `hyperbolic_sheet_surjective_of_dim_gt` (`b` at `m = 1`) and
`matmul_f2_m2_b2_adjugate_hyperplane_wall` (`1` at `m = b = 2`) on the nose! -/
theorem matmul_sharp_surjective_of_codim_le
    {K : Type*} [Field K] {m b k : ℕ} (hmb : m ≤ b) (hk : k ≤ b - m)
    (z₀ : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (hW : 2 * m * b - k ≤ finrank K W)
    (T : Matrix (Fin m) (Fin m) K) :
    ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2.transpose = T := by
  classical
  have hdimMat : finrank K (Matrix (Fin m) (Fin b) K) = m * b := by
    rw [Module.finrank_matrix]; simp
  -- Step 1: Project `W` onto the first coordinate (`U = π₁(W)`) and take the vertical fiber `D = {Y | (0, Y) ∈ W}`.
  let π₁ : (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) →ₗ[K] Matrix (Fin m) (Fin b) K :=
    LinearMap.fst K _ _
  let U : Submodule K (Matrix (Fin m) (Fin b) K) := W.map π₁
  let D : Submodule K (Matrix (Fin m) (Fin b) K) :=
    { carrier := { Y | ((0 : Matrix (Fin m) (Fin b) K), Y) ∈ W }
      zero_mem' := W.zero_mem
      add_mem' := fun {Y₁ Y₂} h₁ h₂ => by
        have h := W.add_mem h₁ h₂
        simpa using h
      smul_mem' := fun c {Y} hY => by
        have h := W.smul_mem c hY
        simpa using h }
  have hUD : finrank K U + finrank K D = finrank K W := by
    let φ : W →ₗ[K] Matrix (Fin m) (Fin b) K := π₁.comp W.subtype
    have hrg : LinearMap.range φ = U := by
      ext X
      simp only [LinearMap.mem_range, φ, π₁, LinearMap.comp_apply,
        Submodule.coe_subtype, LinearMap.fst_apply]
      constructor
      · rintro ⟨⟨z, hz⟩, rfl⟩; exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
    let eD : LinearMap.ker φ ≃ₗ[K] D :=
      { toFun := fun v => ⟨v.1.1.2, by
          have hx0 : v.1.1.1 = 0 := v.2
          have hvW : v.1.1 ∈ W := v.1.2
          have heq : ((0 : Matrix (Fin m) (Fin b) K), v.1.1.2) = v.1.1 :=
            Prod.ext hx0.symm rfl
          change ((0 : Matrix (Fin m) (Fin b) K), v.1.1.2) ∈ W
          rw [heq]; exact hvW⟩
        invFun := fun y => ⟨⟨(0, y.1), y.2⟩, rfl⟩
        left_inv := fun v => by
          apply Subtype.ext; apply Subtype.ext
          exact Prod.ext (v.2 : v.1.1.1 = 0).symm rfl
        right_inv := fun y => by apply Subtype.ext; rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrg, eD.finrank_eq] at hrn
    exact hrn
  have hU_le : finrank K U ≤ m * b := by rw [← hdimMat]; exact Submodule.finrank_le U
  have hD_le : finrank K D ≤ m * b := by rw [← hdimMat]; exact Submodule.finrank_le D
  let a : ℕ := m * b - finrank K U
  let d : ℕ := m * b - finrank K D
  have h2mb : 2 * m * b = m * b + m * b := by ring
  have had_le : a + d ≤ k := by omega
  have hmd_le : m + d ≤ b - a := by omega
  -- Step 2: Frobenius orthogonal complement `Dperp = {M | ∀ Y ∈ D, ∑ i t, M i t * Y i t = 0}` has dim `d`.
  let frob : Matrix (Fin m) (Fin b) K →ₗ[K] Matrix (Fin m) (Fin b) K →ₗ[K] K :=
    { toFun := fun M =>
        { toFun := fun Y => ∑ i : Fin m, ∑ t : Fin b, M i t * Y i t
          map_add' := fun Y₁ Y₂ => by
            simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c Y => by
            simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring }
      map_add' := fun M₁ M₂ => by
        apply LinearMap.ext; intro Y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Matrix.add_apply,
          add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        apply LinearMap.ext; intro Y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          Matrix.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring }
  have hfrob_inj : Function.Injective frob := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro M hM
    ext i₀ t₀
    let E : Matrix (Fin m) (Fin b) K := fun i t => if i = i₀ ∧ t = t₀ then 1 else 0
    have h := LinearMap.congr_fun hM E
    simp only [frob, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at h
    have hsum : ∑ i : Fin m, ∑ t : Fin b, M i t * E i t = M i₀ t₀ := by
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single t₀]
        · simp [E]
        · intro t _ hne; simp [E, hne]
        · intro hc; exact absurd (Finset.mem_univ t₀) hc
      · intro i _ hne
        refine Finset.sum_eq_zero fun t _ => by simp [E, hne]
      · intro hc; exact absurd (Finset.mem_univ i₀) hc
    rw [hsum] at h
    exact h
  have hfrob_surj : Function.Surjective frob := by
    have hdim : finrank K (Matrix (Fin m) (Fin b) K) =
        finrank K (Matrix (Fin m) (Fin b) K →ₗ[K] K) := by
      rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hfrob_inj
  let restD : Matrix (Fin m) (Fin b) K →ₗ[K] (D →ₗ[K] K) :=
    { toFun := fun M => (frob M).comp D.subtype
      map_add' := fun _ _ => by ext y; simp
      map_smul' := fun _ _ => by ext y; simp }
  have hrestD_surj : Function.Surjective restD := by
    intro ψ
    obtain ⟨ret, hret⟩ := LinearMap.exists_leftInverse_of_injective D.subtype (Submodule.ker_subtype D)
    obtain ⟨M, hM⟩ := hfrob_surj (ψ.comp ret)
    refine ⟨M, ?_⟩
    ext y
    change frob M y.1 = ψ y
    rw [LinearMap.congr_fun hM y.1]
    change ψ (ret y.1) = ψ y
    rw [show ret y.1 = y from LinearMap.congr_fun hret y]
  let Dperp : Submodule K (Matrix (Fin m) (Fin b) K) := LinearMap.ker restD
  have hdimDperp : finrank K Dperp = d := by
    have hrn := LinearMap.finrank_range_add_finrank_ker restD
    rw [LinearMap.range_eq_top.mpr hrestD_surj, finrank_top, Module.finrank_linearMap,
      Module.finrank_self, mul_one, hdimMat] at hrn
    change finrank K D + finrank K Dperp = m * b at hrn
    omega
  -- Step 3: Row filtration of `Dperp` yields `H ≤ (Fin b → K)` of dim `≤ d` containing a nonzero row
  -- of EVERY nonzero `M ∈ Dperp`!
  let F : ℕ → Submodule K (Matrix (Fin m) (Fin b) K) := fun r =>
    { carrier := { M | M ∈ Dperp ∧ ∀ j : Fin m, j.val < r → M j = 0 }
      zero_mem' := ⟨Dperp.zero_mem, fun _ _ => rfl⟩
      add_mem' := fun {M₁ M₂} h₁ h₂ => ⟨Dperp.add_mem h₁.1 h₂.1, fun j hj => by
        change M₁ j + M₂ j = 0; rw [h₁.2 j hj, h₂.2 j hj, add_zero]⟩
      smul_mem' := fun c {M} hM => ⟨Dperp.smul_mem c hM.1, fun j hj => by
        change c • M j = 0; rw [hM.2 j hj, smul_zero]⟩ }
  have hF0 : F 0 = Dperp := by
    ext M
    simp only [F, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, fun j hj => by omega⟩⟩
  have hFm : F m = ⊥ := by
    ext M
    simp only [F, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
      Submodule.mem_bot]
    constructor
    · intro h; ext j t; exact congrFun (h.2 j j.isLt) t
    · intro h; subst h; exact ⟨Dperp.zero_mem, fun _ _ => rfl⟩
  have hex_H : ∀ r : ℕ, r ≤ m →
      ∃ H : Submodule K (Fin b → K),
        finrank K H + finrank K (F r) ≤ d ∧
        ∀ M ∈ Dperp, M ∉ F r → ∃ j : Fin m, M j ≠ 0 ∧ M j ∈ H := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨⊥, by rw [finrank_bot, zero_add, hF0, hdimDperp], fun M hM hnot => by
        rw [hF0] at hnot; exact absurd hM hnot⟩
    | succ r ih =>
      intro hr
      obtain ⟨Hr, hdimHr, hpropHr⟩ := ih (by omega)
      let i : Fin m := ⟨r, by omega⟩
      let rowMap : F r →ₗ[K] (Fin b → K) :=
        { toFun := fun M => M.1 i
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let Hi : Submodule K (Fin b → K) := LinearMap.range rowMap
      let eKer : LinearMap.ker rowMap ≃ₗ[K] F (r + 1) :=
        { toFun := fun M => ⟨M.1.1, M.1.2.1, fun j hj => by
            by_cases hlt : j.val < r
            · exact M.1.2.2 j hlt
            · have hji : j = i := Fin.ext (by change j.val = r; omega)
              subst hji
              exact M.2⟩
          invFun := fun M => ⟨⟨M.1, M.2.1, fun j hj => M.2.2 j (by omega)⟩, M.2.2 i (by simp [i])⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hstep : finrank K Hi + finrank K (F (r + 1)) = finrank K (F r) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker rowMap
        rw [eKer.finrank_eq] at hrn
        exact hrn
      refine ⟨Hr ⊔ Hi, ?_, ?_⟩
      · have hsup := Submodule.finrank_sup_add_finrank_inf_eq Hr Hi
        omega
      · intro M hMperp hnot_succ
        by_cases hMr : M ∈ F r
        · have hMi_ne : M i ≠ 0 := by
            intro hMi0
            apply hnot_succ
            refine ⟨hMperp, fun j hj => ?_⟩
            by_cases hlt : j.val < r
            · exact hMr.2 j hlt
            · have hji : j = i := Fin.ext (by change j.val = r; omega)
              subst hji; exact hMi0
          exact ⟨i, hMi_ne, Submodule.mem_sup_right ⟨⟨M, hMr⟩, rfl⟩⟩
        · obtain ⟨j, hjne, hjHr⟩ := hpropHr M hMperp hMr
          exact ⟨j, hjne, Submodule.mem_sup_left hjHr⟩
  obtain ⟨H, hdimH', hHprop⟩ := hex_H m (le_refl m)
  have hdimH : finrank K H ≤ d := by rw [hFm, finrank_bot, add_zero] at hdimH'; exact hdimH'
  have hH_nonzero : ∀ M ∈ Dperp, M ≠ 0 → ∃ j : Fin m, M j ≠ 0 ∧ M j ∈ H := by
    intro M hM hne
    apply hHprop M hM
    rw [hFm, Submodule.mem_bot]
    exact hne
  -- Step 4: Single-row slice subspaces `U_row i = {v | rowEmbed i v ∈ U}` have dim `≥ b - a ≥ m + d`!
  let rowEmbed : Fin m → (Fin b → K) →ₗ[K] Matrix (Fin m) (Fin b) K := fun i =>
    { toFun := fun v j => if j = i then v else 0
      map_add' := fun v₁ v₂ => by
        ext j t
        change (if j = i then v₁ + v₂ else 0) t =
          (if j = i then v₁ else 0) t + (if j = i then v₂ else 0) t
        by_cases hj : j = i <;> simp [hj]
      map_smul' := fun c v => by
        ext j t
        change (if j = i then c • v else 0) t = c * (if j = i then v else 0) t
        by_cases hj : j = i <;> simp [hj] }
  let U_row : Fin m → Submodule K (Fin b → K) := fun i => Submodule.comap (rowEmbed i) U
  have hdimUrow : ∀ i : Fin m, m + d ≤ finrank K (U_row i) := by
    intro i
    let q : (Fin b → K) →ₗ[K] (Matrix (Fin m) (Fin b) K ⧸ U) := U.mkQ.comp (rowEmbed i)
    have hker : LinearMap.ker q = U_row i := by
      ext v
      simp only [LinearMap.mem_ker, q, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, U_row, Submodule.mem_comap]
    have hq_dim : finrank K (Matrix (Fin m) (Fin b) K ⧸ U) = a := by
      have h := Submodule.finrank_quotient_add_finrank U
      rw [hdimMat] at h; omega
    have hrg : finrank K (LinearMap.range q) ≤ a := by
      rw [← hq_dim]; exact Submodule.finrank_le _
    have hrn := LinearMap.finrank_range_add_finrank_ker q
    rw [hker, Module.finrank_pi_fintype] at hrn
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hrn
    omega
  -- Step 5: Greedily pick `X ∈ z₀.1 + U` whose rows are linearly independent modulo `H`!
  have hex_X : ∀ r : ℕ, r ≤ m →
      ∃ X : Matrix (Fin m) (Fin b) K,
        X - z₀.1 ∈ U ∧
        ∀ i : Fin m, i.val < r →
          X i ∉ H ⊔ Submodule.span K (Set.range fun j : Fin i.val => X ⟨j.val, by omega⟩) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨z₀.1, by simp, fun i hi => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨X, hXU, hXinv⟩ := ih (by omega)
      let i : Fin m := ⟨r, by omega⟩
      let S : Submodule K (Fin b → K) :=
        Submodule.span K (Set.range fun j : Fin r => X ⟨j.val, by omega⟩)
      have hdimS : finrank K S ≤ r := by
        have h1 := finrank_span_le_card (R := K) (Set.range fun j : Fin r => X ⟨j.val, by omega⟩)
        have h2 : (Set.range fun j : Fin r => X ⟨j.val, by omega⟩).toFinset.card ≤ r := by
          calc (Set.range fun j : Fin r => X ⟨j.val, by omega⟩).toFinset.card
              = (Finset.univ.image fun j : Fin r => X ⟨j.val, by omega⟩).card := by
                  congr 1; ext v; simp
            _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
            _ = r := by simp
        exact h1.trans h2
      let E : Submodule K (Fin b → K) := H ⊔ S
      have hdimE_lt : finrank K E < finrank K (U_row i) := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq H S
        have hUr := hdimUrow i
        change finrank K ↥(H ⊔ S) < finrank K (U_row i)
        omega
      have hex_v : ∃ v ∈ U_row i, X i + v ∉ E := by
        by_cases hXi : X i ∉ E
        · exact ⟨0, (U_row i).zero_mem, by simpa using hXi⟩
        · push Not at hXi
          have hnotle : ¬ U_row i ≤ E := by
            intro hle; have := Submodule.finrank_mono hle; omega
          have hex : ∃ v ∈ U_row i, v ∉ E := by
            by_contra hall; push Not at hall; exact hnotle hall
          obtain ⟨v, hvU, hvnot⟩ := hex
          refine ⟨v, hvU, fun hmem => hvnot ?_⟩
          have : v = (X i + v) - X i := by abel
          rw [this]; exact E.sub_mem hmem hXi
      obtain ⟨v, hvU, hvnot⟩ := hex_v
      let X' : Matrix (Fin m) (Fin b) K := X + rowEmbed i v
      have hX'j : ∀ j : Fin m, j ≠ i → X' j = X j := by
        intro j hne; ext t
        change X j t + (if j = i then v else 0) t = X j t
        simp [hne]
      have hX'i : X' i = X i + v := by
        ext t
        change X i t + (if i = i then v else 0) t = X i t + v t
        simp
      refine ⟨X', ?_, ?_⟩
      · have heq : X' - z₀.1 = (X - z₀.1) + rowEmbed i v := by simp [X']; abel
        rw [heq]; exact U.add_mem hXU hvU
      · intro j hj
        by_cases hlt : j.val < r
        · have hjne : j ≠ i := fun h => by subst h; simp [i] at hlt
          rw [hX'j j hjne]
          have hrg_eq : (Set.range fun l : Fin j.val => X' ⟨l.val, by omega⟩) =
              (Set.range fun l : Fin j.val => X ⟨l.val, by omega⟩) := by
            ext u
            simp only [Set.mem_range]
            constructor <;> rintro ⟨l, rfl⟩
            · exact ⟨l, (hX'j ⟨l.val, by omega⟩ (fun h => by
                have := congrArg Fin.val h; change l.val = r at this; omega)).symm⟩
            · exact ⟨l, hX'j ⟨l.val, by omega⟩ (fun h => by
                have := congrArg Fin.val h; change l.val = r at this; omega)⟩
          rw [hrg_eq]
          exact hXinv j hlt
        · have hji : j = i := Fin.ext (by change j.val = r; omega)
          subst hji
          rw [hX'i]
          have hrg_eq : (Set.range fun l : Fin i.val => X' ⟨l.val, by omega⟩) =
              (Set.range fun l : Fin r => X ⟨l.val, by omega⟩) := by
            ext u
            simp only [Set.mem_range]
            constructor <;> rintro ⟨l, rfl⟩
            · exact ⟨⟨l.val, l.isLt⟩, (hX'j ⟨l.val, by omega⟩ (fun h => by
                have := congrArg Fin.val h; change l.val = r at this; have := l.isLt; omega)).symm⟩
            · exact ⟨⟨l.val, l.isLt⟩, hX'j ⟨l.val, by omega⟩ (fun h => by
                have := congrArg Fin.val h; change l.val = r at this; have := l.isLt; omega)⟩
          rw [hrg_eq]
          exact hvnot
  obtain ⟨X, hXU, hXinv⟩ := hex_X m (le_refl m)
  have hX_indep : ∀ c : Fin m → K, (∑ i : Fin m, c i • X i) ∈ H → ∀ i : Fin m, c i = 0 := by
    intro c hcH
    by_contra hne
    push Not at hne
    let Ssupp : Finset (Fin m) := Finset.univ.filter fun i : Fin m => c i ≠ 0
    have hSne : Ssupp.Nonempty := by
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ : Fin m := Ssupp.max' hSne
    have hi₀_ne : c i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem Ssupp hSne)).2
    have hgt_zero : ∀ j : Fin m, i₀.val < j.val → c j = 0 := by
      intro j hlt
      by_contra hjne
      have hmem : j ∈ Ssupp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
      have hle := Finset.le_max' Ssupp j hmem
      have : j.val ≤ i₀.val := hle
      omega
    -- Express `X i₀` as a combination of `∑ i, c i • X i ∈ H` and `{X j | j < i₀}`!
    let Spast : Submodule K (Fin b → K) :=
      Submodule.span K (Set.range fun l : Fin i₀.val => X ⟨l.val, by omega⟩)
    have hsum_split : ∑ i : Fin m, c i • X i =
        c i₀ • X i₀ + ∑ l : Fin i₀.val, c ⟨l.val, by omega⟩ • X ⟨l.val, by omega⟩ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i₀) (fun j : Fin m => j.val < i₀.val)]
      have h0 : ∑ j ∈ (Finset.univ.erase i₀).filter (fun j : Fin m => ¬ j.val < i₀.val), c j • X j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have h1 := Finset.mem_filter.mp hj
        have hne_i0 : j ≠ i₀ := Finset.ne_of_mem_erase h1.1
        have hlt : i₀.val < j.val := by
          have : j.val ≠ i₀.val := fun h => hne_i0 (Fin.ext h)
          omega
        rw [hgt_zero j hlt, zero_smul]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun (j : Fin m) hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin i₀.val))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (fun x : Fin i₀.val => x.val) h)
      · intro l _
        refine ⟨⟨l.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun h => by have := congrArg Fin.val h; change l.val = i₀.val at this; omega,
           Finset.mem_univ _⟩, l.isLt⟩, rfl⟩
      · intro _ _; rfl
    have hpast_mem : (∑ l : Fin i₀.val, c ⟨l.val, by omega⟩ • X ⟨l.val, by omega⟩) ∈ Spast :=
      Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    have hXi0_mem : X i₀ ∈ H ⊔ Spast := by
      have hsub_mem : c i₀ • X i₀ ∈ H ⊔ Spast := by
        have heq : c i₀ • X i₀ =
            (∑ i : Fin m, c i • X i) - ∑ l : Fin i₀.val, c ⟨l.val, by omega⟩ • X ⟨l.val, by omega⟩ := by
          rw [hsum_split]; abel
        rw [heq]
        exact (H ⊔ Spast).sub_mem (Submodule.mem_sup_left hcH) (Submodule.mem_sup_right hpast_mem)
      have hsm := (H ⊔ Spast).smul_mem (c i₀)⁻¹ hsub_mem
      simpa [inv_smul_smul₀ hi₀_ne] using hsm
    exact hXinv i₀ i₀.isLt hXi0_mem
  -- Step 6: Lift `X - z₀.1 ∈ U = W.map π₁` to `(X - z₀.1, Y₁) ∈ W`, and show `Y ↦ X * Yᵀ` on `D` is surjective!
  obtain ⟨⟨dX, Y₁⟩, hW1, hdX⟩ := Submodule.mem_map.mp hXU
  change dX = X - z₀.1 at hdX
  subst hdX
  let Φ : D →ₗ[K] Matrix (Fin m) (Fin m) K :=
    { toFun := fun Y => X * Y.1.transpose
      map_add' := fun Y₁ Y₂ => by
        change X * (Y₁.1 + Y₂.1).transpose = X * Y₁.1.transpose + X * Y₂.1.transpose
        rw [Matrix.transpose_add, Matrix.mul_add]
      map_smul' := fun c Y => by
        change X * (c • Y.1).transpose = c • (X * Y.1.transpose)
        rw [Matrix.transpose_smul, Matrix.mul_smul] }
  have hΦ_surj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hlt : finrank K (LinearMap.range Φ) < m * m := by
      have hdimMM : finrank K (Matrix (Fin m) (Fin m) K) = m * m := by
        rw [Module.finrank_matrix]; simp
      have hle : finrank K (LinearMap.range Φ) ≤ m * m := by
        rw [← hdimMM]; exact Submodule.finrank_le _
      by_contra hge
      exact hne (Submodule.eq_top_of_finrank_eq (by omega))
    -- Pick a nonzero `Λ : Matrix (Fin m) (Fin m) K` orthogonal to `range Φ` under `matInner`!
    let restΦ : Matrix (Fin m) (Fin m) K →ₗ[K] (LinearMap.range Φ →ₗ[K] K) :=
      { toFun := fun Λ =>
          { toFun := fun M => matInner Λ M.1
            map_add' := fun M₁ M₂ => by
              simp only [matInner, Submodule.coe_add, Matrix.add_apply, mul_add,
                Finset.sum_add_distrib]
            map_smul' := fun c M => by
              simp only [matInner, Submodule.coe_smul_of_tower, Matrix.smul_apply, smul_eq_mul,
                RingHom.id_apply]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring }
        map_add' := fun Λ₁ Λ₂ => by
          apply LinearMap.ext; intro M
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, matInner,
            Matrix.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c Λ => by
          apply LinearMap.ext; intro M
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            matInner, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    have hker_pos : 0 < finrank K (LinearMap.ker restΦ) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker restΦ
      have hdom : finrank K (Matrix (Fin m) (Fin m) K) = m * m := by
        rw [Module.finrank_matrix]; simp
      have hrg : finrank K (LinearMap.range restΦ) ≤ finrank K (LinearMap.range Φ) := by
        have h := Submodule.finrank_le (LinearMap.range restΦ)
        rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at h
        exact h
      rw [hdom] at hrn; omega
    have hker_ne : LinearMap.ker restΦ ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨Λ, hΛ_ker, hΛ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    -- Show `Λᵀ * X ∈ Dperp` and `Λᵀ * X ≠ 0`!
    have hM_perp : Λ.transpose * X ∈ Dperp := by
      apply LinearMap.ext; intro Y
      change frob (Λ.transpose * X) Y.1 = 0
      have h0 : matInner Λ (X * Y.1.transpose) = 0 :=
        LinearMap.congr_fun hΛ_ker ⟨X * Y.1.transpose, ⟨Y, rfl⟩⟩
      rw [← h0]
      simp only [frob, matInner, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
        Matrix.transpose_apply]
      calc ∑ j : Fin m, ∑ t : Fin b, (∑ i : Fin m, Λ i j * X i t) * Y.1 j t
          = ∑ j : Fin m, ∑ t : Fin b, ∑ i : Fin m, Λ i j * (X i t * Y.1 j t) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ j : Fin m, ∑ i : Fin m, ∑ t : Fin b, Λ i j * (X i t * Y.1 j t) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ i : Fin m, ∑ j : Fin m, ∑ t : Fin b, Λ i j * (X i t * Y.1 j t) :=
              Finset.sum_comm
        _ = ∑ i : Fin m, ∑ j : Fin m, Λ i j * ∑ t : Fin b, X i t * Y.1 j t := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                (Finset.mul_sum _ _ _).symm
    have hrow_eq : ∀ j : Fin m, (Λ.transpose * X) j = ∑ i : Fin m, Λ i j • X i := by
      intro j; ext t
      simp [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hM_ne : Λ.transpose * X ≠ 0 := by
      intro hM0
      apply hΛ_ne
      ext i j
      have hj0 : (Λ.transpose * X) j = 0 := congrFun hM0 j
      rw [hrow_eq j] at hj0
      exact hX_indep (fun i' => Λ i' j) (by rw [hj0]; exact H.zero_mem) i
    obtain ⟨j₀, hj₀_ne, hj₀_H⟩ := hH_nonzero (Λ.transpose * X) hM_perp hM_ne
    rw [hrow_eq j₀] at hj₀_ne hj₀_H
    have hall0 := hX_indep (fun i => Λ i j₀) hj₀_H
    exact hj₀_ne (by simp [hall0])
  obtain ⟨⟨YΔ, hYΔ⟩, hhit⟩ := hΦ_surj (T - X * (z₀.2 + Y₁).transpose)
  refine ⟨(X - z₀.1, Y₁ + YΔ), ?_, ?_⟩
  · have heq : (X - z₀.1, Y₁ + YΔ) = (X - z₀.1, Y₁) + (0, YΔ) := by simp
    rw [heq]; exact W.add_mem hW1 hYΔ
  · change (z₀.1 + (X - z₀.1)) * (z₀.2 + (Y₁ + YΔ)).transpose = T
    rw [add_sub_cancel, ← add_assoc, Matrix.transpose_add, Matrix.mul_add]
    change X * (z₀.2 + Y₁).transpose + Φ ⟨YΔ, hYΔ⟩ = T
    rw [hhit, add_sub_cancel]

/-- **`[ADVANCE 3B' — COROLLARY]` Sharp Matrix-Multiplication Affine Sheet-Cover Lower Bound (`≥ q^{b - m + 1}`, All `1 ≤ m ≤ b`!):**
Over EVERY finite field `K` (`𝔽_q`) and ALL `1 ≤ m ≤ b`, any cover of `(K^{m×b})²` by affine sheets
avoiding fibers of `(X, Y) ↦ X * Yᵀ` has size **`≥ |K| ^ (b - m + 1)`**!
This improves `matmul_symplectic_sheet_cover_lb` (`q^{b - 2m}`) by a full factor of `q^{m + 1}` and
extends coverage all the way down to `b = m` (hitting `matmul_f2_m2_b2_adjugate_hyperplane_wall` at `m = b = 2`)! -/
theorem matmul_sharp_sheet_cover_lb
    {K : Type*} [Field K] [Fintype K] {m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b)
    {ι : Type*} (I : Finset ι)
    (zOf : ι → Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (WOf : ι → Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (TOf : ι → Matrix (Fin m) (Fin m) K)
    (havoid : ∀ α ∈ I, ∀ w ∈ WOf α, (zOf α + w).1 * (zOf α + w).2.transpose ≠ TOf α)
    (hcover : ∀ z : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K,
      ∃ α ∈ I, z ∈ affineSheetSet (zOf α) (WOf α)) :
    Fintype.card K ^ (b - m + 1) ≤ I.card := by
  classical
  have hdom : finrank K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) = 2 * m * b := by
    rw [Module.finrank_prod, Module.finrank_matrix]; simp; ring
  have hdim_le : ∀ α ∈ I, finrank K (WOf α) ≤ 2 * m * b - (b - m + 1) := by
    intro α hα
    have hWle : finrank K (WOf α) ≤ 2 * m * b := by rw [← hdom]; exact Submodule.finrank_le _
    by_contra hgt; push Not at hgt
    obtain ⟨w, hw, hhit⟩ := matmul_sharp_surjective_of_codim_le hmb
      (k := 2 * m * b - finrank K (WOf α)) (by omega) (zOf α) (WOf α) (by omega) (TOf α)
    exact havoid α hα w hw hhit
  have htot : (Finset.univ : Finset (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)).card =
      Fintype.card K ^ (2 * m * b) := by
    rw [Finset.card_univ, Fintype.card_prod]
    have h1 : Fintype.card (Matrix (Fin m) (Fin b) K) = Fintype.card K ^ (m * b) := by
      change Fintype.card (Fin m → Fin b → K) = _
      simp [Fintype.card_pi, ← pow_mul, mul_comm]
    rw [h1, ← pow_add]; congr 1; ring
  have hsub : (Finset.univ : Finset (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)) ⊆
      I.biUnion (fun α => affineSheetSet (zOf α) (WOf α)) := by
    intro z _; obtain ⟨α, hα, hm⟩ := hcover z; exact Finset.mem_biUnion.mpr ⟨α, hα, hm⟩
  have hle : Fintype.card K ^ (2 * m * b) ≤
      I.card * Fintype.card K ^ (2 * m * b - (b - m + 1)) := by
    calc Fintype.card K ^ (2 * m * b)
        = (Finset.univ : Finset (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)).card :=
          htot.symm
      _ ≤ (I.biUnion (fun α => affineSheetSet (zOf α) (WOf α))).card := Finset.card_le_card hsub
      _ ≤ ∑ α ∈ I, (affineSheetSet (zOf α) (WOf α)).card := Finset.card_biUnion_le
      _ ≤ ∑ _α ∈ I, Fintype.card K ^ (2 * m * b - (b - m + 1)) := by
          refine Finset.sum_le_sum fun α hα => ?_
          rw [card_affineSheetSet]
          exact Nat.pow_le_pow_right Fintype.card_pos (hdim_le α hα)
      _ = I.card * Fintype.card K ^ (2 * m * b - (b - m + 1)) := by rw [Finset.sum_const, smul_eq_mul]
  have hb_le : b - m + 1 ≤ 2 * m * b := by
    have h1 : b ≤ 2 * m * b := Nat.le_mul_of_pos_left b (by omega)
    omega
  have hpow : Fintype.card K ^ (2 * m * b) =
      Fintype.card K ^ (b - m + 1) * Fintype.card K ^ (2 * m * b - (b - m + 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow] at hle
  exact Nat.le_of_mul_le_mul_right hle (pow_pos Fintype.card_pos _)

/-- **`[WALL — ADJUGATE HYPERPLANE WALL]` Matrix Multiplication at `m = 2, b = 2` over `𝔽₂` Matches `b - m + 1 = 1` on the Nose (`1 < b = 2`!):**
On `(𝔽₂^{2×2})²`, the single affine hyperplane `X 0 1 + Y 0 0 = 1` (codimension `1`, dimension `7`)
completely avoids the target fiber `X * Yᵀ = !![0, 1; 1, 0]` (because `Yᵀ = X⁻¹ T = adj(X) T`
forces `Y 0 0 = X 0 1` identically on the fiber!). Thus `codim ≥ b` is FALSE for `m ≥ 2`, while
`matmul_sharp_surjective_of_codim_le`'s threshold `codim ≥ b - m + 1` is EXACT at `m = b = 2`! -/
theorem matmul_f2_m2_b2_adjugate_hyperplane_wall :
    let L : (Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2)) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun z => z.1 0 1 + z.2 0 0
        map_add' := fun a c => by simp; ring
        map_smul' := fun s a => by simp; ring }
    let z₀ : Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      (Matrix.of ![![0, 1], ![0, 0]], 0)
    let T : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![1, 0]]
    finrank (ZMod 2) (LinearMap.ker L) + 1 = 8 ∧
    ∀ w ∈ LinearMap.ker L, (z₀ + w).1 * (z₀ + w).2.transpose ≠ T := by
  intro L z₀ T
  constructor
  · have hsurj : Function.Surjective L := fun c =>
      ⟨(0, Matrix.of ![![c, 0], ![0, 0]]), by simp [L]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, Module.finrank_prod,
      Module.finrank_matrix] at hrn
    simp only [Module.finrank_self, Fintype.card_fin] at hrn
    omega
  · intro w hw hhit
    set X := (z₀ + w).1
    set Y := (z₀ + w).2
    have hhyp : X 0 1 + Y 0 0 = 1 := by
      have hw0 : w.1 0 1 + w.2 0 0 = 0 := hw
      change (z₀.1 0 1 + w.1 0 1) + (z₀.2 0 0 + w.2 0 0) = 1
      have hz : z₀.1 0 1 = 1 ∧ z₀.2 0 0 = 0 := ⟨rfl, rfl⟩
      rw [hz.1, hz.2]
      calc (1 + w.1 0 1) + (0 + w.2 0 0) = 1 + (w.1 0 1 + w.2 0 0) := by ring
        _ = 1 + 0 := by rw [hw0]
        _ = 1 := add_zero 1
    have h00 : X 0 0 * Y 0 0 + X 0 1 * Y 0 1 = 0 := by
      have h := congrFun (congrFun hhit 0) 0
      simpa [T, Matrix.mul_apply, Fin.sum_univ_two] using h
    have h01 : X 0 0 * Y 1 0 + X 0 1 * Y 1 1 = 1 := by
      have h := congrFun (congrFun hhit 0) 1
      simpa [T, Matrix.mul_apply, Fin.sum_univ_two] using h
    have h10 : X 1 0 * Y 0 0 + X 1 1 * Y 0 1 = 1 := by
      have h := congrFun (congrFun hhit 1) 0
      simpa [T, Matrix.mul_apply, Fin.sum_univ_two] using h
    have h11 : X 1 0 * Y 1 0 + X 1 1 * Y 1 1 = 0 := by
      have h := congrFun (congrFun hhit 1) 1
      simpa [T, Matrix.mul_apply, Fin.sum_univ_two] using h
    -- Multiply `h00` by `X 1 1` and `h10` by `X 0 1` to eliminate `Y 0 1`:
    -- `(X 0 0 * X 1 1 + X 0 1 * X 1 0) * Y 0 0 = X 0 1`!
    -- Meanwhile `det(X) * det(Y) = det(T) = 1` forces `X 0 0 * X 1 1 + X 0 1 * X 1 0 = 1`, hence `Y 0 0 = X 0 1`!
    have hdet : X 0 0 * X 1 1 + X 0 1 * X 1 0 = 1 := by
      have hprod : (X 0 0 * X 1 1 + X 0 1 * X 1 0) * (Y 0 0 * Y 1 1 + Y 0 1 * Y 1 0) = 1 := by
        have hid : (X 0 0 * Y 0 0 + X 0 1 * Y 0 1) * (X 1 0 * Y 1 0 + X 1 1 * Y 1 1) +
            (X 0 0 * Y 1 0 + X 0 1 * Y 1 1) * (X 1 0 * Y 0 0 + X 1 1 * Y 0 1) =
            (X 0 0 * X 1 1 + X 0 1 * X 1 0) * (Y 0 0 * Y 1 1 + Y 0 1 * Y 1 0) := by
          have h2 : ∀ a : ZMod 2, a + a = 0 := zmod2_add_self
          have hexp :
              (X 0 0 * Y 0 0 + X 0 1 * Y 0 1) * (X 1 0 * Y 1 0 + X 1 1 * Y 1 1) +
              (X 0 0 * Y 1 0 + X 0 1 * Y 1 1) * (X 1 0 * Y 0 0 + X 1 1 * Y 0 1) =
              (X 0 0 * X 1 1 + X 0 1 * X 1 0) * (Y 0 0 * Y 1 1 + Y 0 1 * Y 1 0) +
              (X 0 0 * X 1 0 * Y 0 0 * Y 1 0 + X 0 0 * X 1 0 * Y 0 0 * Y 1 0) +
              (X 0 1 * X 1 1 * Y 0 1 * Y 1 1 + X 0 1 * X 1 1 * Y 0 1 * Y 1 1) := by ring
          rw [hexp, h2, h2, add_zero, add_zero]
        rw [← hid, h00, h01, h10, h11]; decide
      rcases zmod2_eq_zero_or_one (X 0 0 * X 1 1 + X 0 1 * X 1 0) with hd | hd
      · rw [hd, zero_mul] at hprod; exact absurd hprod zero_ne_one
      · exact hd
    have hY00 : Y 0 0 = X 0 1 := by
      have hcomb : X 1 1 * (X 0 0 * Y 0 0 + X 0 1 * Y 0 1) +
          X 0 1 * (X 1 0 * Y 0 0 + X 1 1 * Y 0 1) =
          (X 0 0 * X 1 1 + X 0 1 * X 1 0) * Y 0 0 := by
        have hexp : X 1 1 * (X 0 0 * Y 0 0 + X 0 1 * Y 0 1) +
            X 0 1 * (X 1 0 * Y 0 0 + X 1 1 * Y 0 1) =
            (X 0 0 * X 1 1 + X 0 1 * X 1 0) * Y 0 0 +
            (X 0 1 * X 1 1 * Y 0 1 + X 0 1 * X 1 1 * Y 0 1) := by ring
        rw [hexp, zmod2_add_self, add_zero]
      rw [h00, h10, mul_zero, mul_one, zero_add, hdet, one_mul] at hcomb
      exact hcomb.symm
    rw [hY00, zmod2_add_self] at hhyp
    exact zero_ne_one hhyp

/-! ### `[ADVANCE 3C]` Exact Parity-Decision-Tree (`⊕`-DT) Leaf Complexity of Inner Product -/

/-- A binary parity decision tree (`⊕`-DT) on an `𝔽₂`-vector space `V`:
each internal node queries an arbitrary `𝔽₂`-linear functional `ℓ : V →ₗ[𝔽₂] 𝔽₂` and branches
on `ℓ(v) = 0` vs `ℓ(v) = 1`; each leaf outputs a Boolean value `ZMod 2`. -/
inductive ParityDT (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
  | leaf (val : ZMod 2) : ParityDT V
  | branch (query : V →ₗ[ZMod 2] ZMod 2) (left right : ParityDT V) : ParityDT V

namespace ParityDT

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Evaluate a parity decision tree at an input `v : V`. -/
def eval : ParityDT V → V → ZMod 2
  | leaf val, _ => val
  | branch q l r, v => if q v = 0 then eval l v else eval r v

/-- Number of leaves of a parity decision tree. -/
def leafCount : ParityDT V → ℕ
  | leaf _ => 1
  | branch _ l r => leafCount l + leafCount r

/-- Every parity decision tree induces a pairwise-disjoint affine-sheet partition of `V`
whose cardinality is `≤ T.leafCount`, such that `T.eval` is constant on every sheet! -/
theorem induces_disjoint_affine_partition [Fintype V] (T : ParityDT V) :
    ∃ (ι : Type) (_ : Fintype ι) (I : Finset ι)
      (zOf : ι → V) (WOf : ι → Submodule (ZMod 2) V) (valOf : ι → ZMod 2),
      I.card ≤ T.leafCount ∧
      (∀ α ∈ I, ∀ w ∈ WOf α, T.eval (zOf α + w) = valOf α) ∧
      (∀ α ∈ I, ∀ β ∈ I, α ≠ β →
        Disjoint (affineSheetSet (zOf α) (WOf α)) (affineSheetSet (zOf β) (WOf β))) ∧
      (∀ v : V, ∃ α ∈ I, v ∈ affineSheetSet (zOf α) (WOf α)) := by
  classical
  -- Prove a stronger statement restricted to any affine sheet `z₀ + W`!
  suffices hgen : ∀ (T : ParityDT V) (z₀ : V) (W : Submodule (ZMod 2) V),
      ∃ (ι : Type) (_ : Fintype ι) (I : Finset ι)
        (zOf : ι → V) (WOf : ι → Submodule (ZMod 2) V) (valOf : ι → ZMod 2),
        I.card ≤ T.leafCount ∧
        (∀ α ∈ I, affineSheetSet (zOf α) (WOf α) ⊆ affineSheetSet z₀ W) ∧
        (∀ α ∈ I, ∀ w ∈ WOf α, T.eval (zOf α + w) = valOf α) ∧
        (∀ α ∈ I, ∀ β ∈ I, α ≠ β →
          Disjoint (affineSheetSet (zOf α) (WOf α)) (affineSheetSet (zOf β) (WOf β))) ∧
        (∀ v ∈ affineSheetSet z₀ W, ∃ α ∈ I, v ∈ affineSheetSet (zOf α) (WOf α)) by
    obtain ⟨ι, hF, I, zOf, WOf, valOf, hcard, _, heval, hdisj, hcov⟩ := hgen T 0 ⊤
    exact ⟨ι, hF, I, zOf, WOf, valOf, hcard, heval, hdisj,
      fun v => hcov v ((mem_affineSheetSet 0 ⊤ v).mpr Submodule.mem_top)⟩
  intro T
  induction T with
  | leaf val =>
    intro z₀ W
    refine ⟨Unit, inferInstance, Finset.univ, fun _ => z₀, fun _ => W, fun _ => val, ?_, ?_, ?_, ?_, ?_⟩
    · simp [leafCount]
    · intro _ _ v hv; exact hv
    · intro _ _ _ _; rfl
    · intro a _ c _ hne; exact absurd (Subsingleton.elim a c) hne
    · intro v hv; exact ⟨(), Finset.mem_univ (), hv⟩
  | branch q l r ihl ihr =>
    intro z₀ W
    -- Split `z₀ + W` along `q v = 0` vs `q v = 1`!
    let W' : Submodule (ZMod 2) V := W ⊓ LinearMap.ker q
    -- Check if `{v ∈ z₀ + W | q v = 0}` and `{v ∈ z₀ + W | q v = 1}` are nonempty!
    by_cases h0 : ∃ v₀ ∈ affineSheetSet z₀ W, q v₀ = 0
    · by_cases h1 : ∃ v₁ ∈ affineSheetSet z₀ W, q v₁ = 1
      · obtain ⟨v₀, hv₀_mem, hv₀_q⟩ := h0
        obtain ⟨v₁, hv₁_mem, hv₁_q⟩ := h1
        have hS0 : ∀ v : V, v ∈ affineSheetSet v₀ W' ↔ v ∈ affineSheetSet z₀ W ∧ q v = 0 := by
          intro v
          rw [mem_affineSheetSet] at hv₀_mem
          rw [mem_affineSheetSet, mem_affineSheetSet]
          constructor
          · rintro ⟨hvW, hvq⟩
            refine ⟨?_, ?_⟩
            · have : v - z₀ = (v - v₀) + (v₀ - z₀) := by abel
              rw [this]; exact W.add_mem hvW hv₀_mem
            · have h : q (v - v₀) = 0 := hvq
              rw [map_sub, hv₀_q, sub_zero] at h; exact h
          · rintro ⟨hvW, hvq⟩
            refine ⟨?_, ?_⟩
            · have : v - v₀ = (v - z₀) - (v₀ - z₀) := by abel
              rw [this]; exact W.sub_mem hvW hv₀_mem
            · change q (v - v₀) = 0
              rw [map_sub, hvq, hv₀_q, sub_self]
        have hS1 : ∀ v : V, v ∈ affineSheetSet v₁ W' ↔ v ∈ affineSheetSet z₀ W ∧ q v = 1 := by
          intro v
          rw [mem_affineSheetSet] at hv₁_mem
          rw [mem_affineSheetSet, mem_affineSheetSet]
          constructor
          · rintro ⟨hvW, hvq⟩
            refine ⟨?_, ?_⟩
            · have : v - z₀ = (v - v₁) + (v₁ - z₀) := by abel
              rw [this]; exact W.add_mem hvW hv₁_mem
            · have h : q (v - v₁) = 0 := hvq
              rw [map_sub, hv₁_q, sub_eq_zero] at h; exact h
          · rintro ⟨hvW, hvq⟩
            refine ⟨?_, ?_⟩
            · have : v - v₁ = (v - z₀) - (v₁ - z₀) := by abel
              rw [this]; exact W.sub_mem hvW hv₁_mem
            · change q (v - v₁) = 0
              rw [map_sub, hvq, hv₁_q, sub_self]
        obtain ⟨ιL, hFL, IL, zL, WL, valL, hcardL, hsubL, hevalL, hdisjL, hcovL⟩ := ihl v₀ W'
        obtain ⟨ιR, hFR, IR, zR, WR, valR, hcardR, hsubR, hevalR, hdisjR, hcovR⟩ := ihr v₁ W'
        let I : Finset (ιL ⊕ ιR) := IL.disjSum IR
        refine ⟨ιL ⊕ ιR, inferInstance, I, Sum.elim zL zR, Sum.elim WL WR, Sum.elim valL valR,
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_disjSum, leafCount]; omega
        · intro α hα v hv
          cases α with
          | inl a => exact (hS0 v).mp (hsubL a (by simpa [I] using hα) hv) |>.1
          | inr c => exact (hS1 v).mp (hsubR c (by simpa [I] using hα) hv) |>.1
        · intro α hα w hw
          cases α with
          | inl a =>
            have ha : a ∈ IL := by simpa [I] using hα
            have hmem : zL a + w ∈ affineSheetSet (zL a) (WL a) := by
              rw [mem_affineSheetSet]; simpa using hw
            have hq0 : q (zL a + w) = 0 := ((hS0 _).mp (hsubL a ha hmem)).2
            simp [eval, hq0, hevalL a ha w hw]
          | inr c =>
            have hc : c ∈ IR := by simpa [I] using hα
            have hmem : zR c + w ∈ affineSheetSet (zR c) (WR c) := by
              rw [mem_affineSheetSet]; simpa using hw
            have hq1 : q (zR c + w) = 1 := ((hS1 _).mp (hsubR c hc hmem)).2
            simp [eval, hq1, hevalR c hc w hw]
        · intro α hα β hβ hne
          cases α with
          | inl a =>
            cases β with
            | inl a' =>
              exact hdisjL a (by simpa [I] using hα) a' (by simpa [I] using hβ) (fun h => hne (by rw [h]))
            | inr c =>
              rw [Finset.disjoint_left]
              intro v hva hvc
              have hq0 := ((hS0 v).mp (hsubL a (by simpa [I] using hα) hva)).2
              have hq1 := ((hS1 v).mp (hsubR c (by simpa [I] using hβ) hvc)).2
              rw [hq0] at hq1; exact zero_ne_one hq1
          | inr c =>
            cases β with
            | inl a =>
              rw [Finset.disjoint_left]
              intro v hvc hva
              have hq0 := ((hS0 v).mp (hsubL a (by simpa [I] using hβ) hva)).2
              have hq1 := ((hS1 v).mp (hsubR c (by simpa [I] using hα) hvc)).2
              rw [hq0] at hq1; exact zero_ne_one hq1
            | inr c' =>
              exact hdisjR c (by simpa [I] using hα) c' (by simpa [I] using hβ) (fun h => hne (by rw [h]))
        · intro v hv
          rcases zmod2_eq_zero_or_one (q v) with hqv | hqv
          · obtain ⟨a, ha, hmem⟩ := hcovL v ((hS0 v).mpr ⟨hv, hqv⟩)
            exact ⟨Sum.inl a, Finset.inl_mem_disjSum.mpr ha, hmem⟩
          · obtain ⟨c, hc, hmem⟩ := hcovR v ((hS1 v).mpr ⟨hv, hqv⟩)
            exact ⟨Sum.inr c, Finset.inr_mem_disjSum.mpr hc, hmem⟩
      · -- `q v = 0` for all `v ∈ z₀ + W`: follow left child `l`!
        push Not at h1
        have hq0_all : ∀ v ∈ affineSheetSet z₀ W, q v = 0 := by
          intro v hv
          rcases zmod2_eq_zero_or_one (q v) with h | h
          · exact h
          · exact absurd h (h1 v hv)
        obtain ⟨ιL, hFL, IL, zL, WL, valL, hcardL, hsubL, hevalL, hdisjL, hcovL⟩ := ihl z₀ W
        refine ⟨ιL, hFL, IL, zL, WL, valL, by rw [leafCount]; omega, hsubL, ?_, hdisjL, hcovL⟩
        intro a ha w hw
        have hmem : zL a + w ∈ affineSheetSet (zL a) (WL a) := by
          rw [mem_affineSheetSet]; simpa using hw
        have hq0 := hq0_all _ (hsubL a ha hmem)
        simp [eval, hq0, hevalL a ha w hw]
    · -- `q v = 1` for all `v ∈ z₀ + W`: follow right child `r`!
      push Not at h0
      have hq1_all : ∀ v ∈ affineSheetSet z₀ W, q v = 1 := by
        intro v hv
        rcases zmod2_eq_zero_or_one (q v) with h | h
        · exact absurd h (h0 v hv)
        · exact h
      obtain ⟨ιR, hFR, IR, zR, WR, valR, hcardR, hsubR, hevalR, hdisjR, hcovR⟩ := ihr z₀ W
      refine ⟨ιR, hFR, IR, zR, WR, valR, by rw [leafCount]; omega, hsubR, ?_, hdisjR, hcovR⟩
      intro c hc w hw
      have hmem : zR c + w ∈ affineSheetSet (zR c) (WR c) := by
        rw [mem_affineSheetSet]; simpa using hw
      have hq1 := hq1_all _ (hsubR c hc hmem)
      simp [eval, hq1, hevalR c hc w hw]

end ParityDT

/-- **`[ADVANCE 3C]` Exact Parity-Decision-Tree (`⊕`-DT) Leaf Complexity of Inner Product (`= 2^{b+1} - 1`):**
Every parity decision tree computing `Q_b(x, y) = x · y` on `𝔽₂^{2b}` (with `b ≥ 1`) MUST have
**at least `2 ^ (b + 1) - 1` leaves** (matched constructively by `parityDT_innerProduct_leafCount_exact`)! -/
theorem parityDT_innerProduct_leafCount_lb {b : ℕ} (hb : 1 ≤ b)
    (T : ParityDT ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hcomp : ∀ z, T.eval z = hyperbolicQ (ZMod 2) b z) :
    2 ^ (b + 1) - 1 ≤ T.leafCount := by
  obtain ⟨_, _, I, zOf, WOf, valOf, hcard, heval, hdisj, hcov⟩ := T.induces_disjoint_affine_partition
  have hlb := ip_f2_full_cube_disjoint_partition_lb hb I zOf WOf (fun α => valOf α + 1)
    (fun α hα w hw => by
      rw [← hcomp (zOf α + w), heval α hα w hw]
      intro h
      have h0 := congrArg (· + valOf α) h
      rw [zmod2_add_self, add_assoc, add_comm 1 (valOf α), ← add_assoc, zmod2_add_self,
        zero_add] at h0
      exact zero_ne_one h0)
    hdisj hcov
  exact hlb.trans hcard

/-- Explicit recursive parity decision tree computing `Q_b(x, y) = x · y` by querying coordinates
`rem - 1, ..., 0` of `y` (storing already-determined coordinates `≥ rem` in `y_acc`), then outputting
`0` on the `y = 0` branch (`1` leaf) and querying the single parity `x · y_acc` on every nonzero
branch (`2` leaves each). Total leaves at `rem = b, y_acc = 0`: `1 + 2(2^b - 1) = 2^{b+1} - 1`! -/
def ipParityTreeFrom (b : ℕ) :
    ∀ (rem : ℕ), rem ≤ b → (Fin b → ZMod 2) → ParityDT ((Fin b → ZMod 2) × (Fin b → ZMod 2))
  | 0, _, y_acc =>
      if y_acc = 0 then ParityDT.leaf 0
      else
        let q : ((Fin b → ZMod 2) × (Fin b → ZMod 2)) →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun z => dotProduct z.1 y_acc
            map_add' := fun z₁ z₂ => add_dotProduct z₁.1 z₂.1 y_acc
            map_smul' := fun c z => smul_dotProduct c z.1 y_acc }
        ParityDT.branch q (ParityDT.leaf 0) (ParityDT.leaf 1)
  | r + 1, hr, y_acc =>
      let idx : Fin b := ⟨r, by omega⟩
      let q : ((Fin b → ZMod 2) × (Fin b → ZMod 2)) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun z => z.2 idx
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      ParityDT.branch q
        (ipParityTreeFrom b r (by omega) y_acc)
        (ipParityTreeFrom b r (by omega) (Function.update y_acc idx 1))

private lemma ipParityTreeFrom_eval (b : ℕ) :
    ∀ (rem : ℕ) (hrem : rem ≤ b) (y_acc : Fin b → ZMod 2)
      (z : (Fin b → ZMod 2) × (Fin b → ZMod 2)),
      (∀ i : Fin b, i.val < rem → y_acc i = 0) →
      (∀ i : Fin b, rem ≤ i.val → z.2 i = y_acc i) →
      (ipParityTreeFrom b rem hrem y_acc).eval z = hyperbolicQ (ZMod 2) b z := by
  intro rem
  induction rem with
  | zero =>
    intro hrem y_acc z _ hmatch
    have hz2 : z.2 = y_acc := funext fun i => hmatch i (Nat.zero_le _)
    unfold ipParityTreeFrom
    by_cases hy : y_acc = 0
    · simp only [hy, ↓reduceIte, ParityDT.eval, hyperbolicQ, hz2, dotProduct_zero]
    · simp only [hy, ↓reduceIte, ParityDT.eval, LinearMap.coe_mk, AddHom.coe_mk, hyperbolicQ, hz2]
      rcases zmod2_eq_zero_or_one (dotProduct z.1 y_acc) with h0 | h1
      · simp [h0]
      · simp [h1]
  | succ r ih =>
    intro hrem y_acc z hbelow habove
    unfold ipParityTreeFrom
    simp only [ParityDT.eval, LinearMap.coe_mk, AddHom.coe_mk]
    let idx : Fin b := ⟨r, by omega⟩
    by_cases hz : z.2 idx = 0
    · simp only [idx, hz, ↓reduceIte]
      apply ih (by omega) y_acc z (fun i hi => hbelow i (by omega))
      intro i hi
      by_cases hgt : r + 1 ≤ i.val
      · exact habove i hgt
      · have hieq : i = idx := Fin.ext (by change i.val = r; omega)
        subst hieq
        rw [hz, hbelow idx (by simp [idx])]
    · simp only [idx, hz, ↓reduceIte]
      have hz1 : z.2 idx = 1 := (zmod2_eq_zero_or_one (z.2 idx)).resolve_left hz
      apply ih (by omega) (Function.update y_acc idx 1) z
      · intro i hi
        have hne : i ≠ idx := fun h => by subst h; simp [idx] at hi
        rw [Function.update_of_ne hne]
        exact hbelow i (by omega)
      · intro i hi
        by_cases hgt : r + 1 ≤ i.val
        · have hne : i ≠ idx := fun h => by subst h; simp [idx] at hgt
          rw [Function.update_of_ne hne]
          exact habove i hgt
        · have hieq : i = idx := Fin.ext (by change i.val = r; omega)
          subst hieq
          rw [Function.update_self, hz1]

private lemma ipParityTreeFrom_leafCount_ne_zero (b : ℕ) :
    ∀ (rem : ℕ) (hrem : rem ≤ b) (y_acc : Fin b → ZMod 2),
      (∃ i : Fin b, rem ≤ i.val ∧ y_acc i ≠ 0) →
      (ipParityTreeFrom b rem hrem y_acc).leafCount = 2 ^ (rem + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro hrem y_acc ⟨i, _, hi⟩
    have hy : y_acc ≠ 0 := fun h0 => hi (by simp [h0])
    simp [ipParityTreeFrom, hy, ParityDT.leafCount]
  | succ r ih =>
    intro hrem y_acc ⟨i, hge, hi⟩
    unfold ipParityTreeFrom
    simp only [ParityDT.leafCount]
    have hne : i ≠ ⟨r, by omega⟩ := fun h => by
      have := congrArg Fin.val h; change i.val = r at this; omega
    have hL := ih (by omega) y_acc ⟨i, by omega, hi⟩
    have hR := ih (by omega) (Function.update y_acc ⟨r, by omega⟩ 1)
      ⟨i, by omega, by rw [Function.update_of_ne hne]; exact hi⟩
    rw [hL, hR]
    ring

private lemma ipParityTreeFrom_leafCount_zero (b : ℕ) :
    ∀ (rem : ℕ) (hrem : rem ≤ b),
      (ipParityTreeFrom b rem hrem 0).leafCount = 2 ^ (rem + 1) - 1 := by
  intro rem
  induction rem with
  | zero =>
    intro hrem
    simp [ipParityTreeFrom, ParityDT.leafCount]
  | succ r ih =>
    intro hrem
    unfold ipParityTreeFrom
    simp only [ParityDT.leafCount]
    have hL := ih (by omega)
    have hR := ipParityTreeFrom_leafCount_ne_zero b r (by omega)
      (Function.update (0 : Fin b → ZMod 2) ⟨r, by omega⟩ 1)
      ⟨⟨r, by omega⟩, le_refl r, by simp⟩
    rw [hL, hR]
    have hpow : 2 ^ (r + 1 + 1) = 2 ^ (r + 1) + 2 ^ (r + 1) := by rw [pow_succ]; omega
    have hpos : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
    omega

/-- **`[ADVANCE 3C — UPPER BOUND]` Exact Matching `ParityDT` Construction for `Q_b` (`leafCount = 2^{b+1} - 1`, All `b`!):**
For every `b : ℕ`, there exists an explicit parity decision tree `T` computing `Q_b(x, y) = x · y`
on `𝔽₂^{2b}` with **exactly `2 ^ (b + 1) - 1` leaves**, matching `parityDT_innerProduct_leafCount_lb`
with zero gap! -/
theorem parityDT_innerProduct_leafCount_exact (b : ℕ) :
    ∃ T : ParityDT ((Fin b → ZMod 2) × (Fin b → ZMod 2)),
      (∀ z, T.eval z = hyperbolicQ (ZMod 2) b z) ∧
      T.leafCount = 2 ^ (b + 1) - 1 :=
  ⟨ipParityTreeFrom b b (le_refl b) 0,
   fun z => ipParityTreeFrom_eval b b (le_refl b) 0 z (fun _ _ => rfl) (fun i hi => by omega),
   ipParityTreeFrom_leafCount_zero b b (le_refl b)⟩

end MultiOutputAndProofComplexity

/-! ## Section 4 `[ADVANCE 4]` & `[ADVANCE 5]`: Multilinear (`k`-Tensor) Sharp Adaptive Surjectivity & Exact Slice-Rank Characterization -/

section MultilinearSurjectivity

/-- Coordinate projection of `Fin b → K` onto a subset `S : Finset (Fin b)`. -/
def coordProj {K : Type*} [Field K] {b : ℕ} (S : Finset (Fin b)) :
    (Fin b → K) →ₗ[K] (S → K) where
  toFun x i := x i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Support-Weight Existence Lemma (every field `K`, every affine subspace!):**
If `U ≤ (Fin b → K)` has `d ≤ finrank K U`, then for EVERY shift `u : Fin b → K`, there exists
`x : Fin b → K` with `x - u ∈ U` whose support `{t | x t ≠ 0}` has cardinality `≥ d`! -/
lemma exists_affine_support_ge {K : Type*} [Field K] [DecidableEq K] {b d : ℕ}
    (u : Fin b → K) (U : Submodule K (Fin b → K)) (hU : d ≤ finrank K U) :
    ∃ x : Fin b → K, x - u ∈ U ∧ d ≤ (Finset.univ.filter fun t : Fin b => x t ≠ 0).card := by
  -- First, by induction on `d`, find `S : Finset (Fin b)` of size `d` such that
  -- `(coordProj S).comp U.subtype : U →ₗ[K] (S → K)` is surjective!
  have hexS : ∀ n : ℕ, n ≤ finrank K U →
      ∃ S : Finset (Fin b), S.card = n ∧
        Function.Surjective ((coordProj (K := K) S).comp U.subtype) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨∅, Finset.card_empty, fun g => ⟨0, by ext ⟨t, ht⟩; exact absurd ht (Finset.notMem_empty t)⟩⟩
    | succ n ih =>
      intro hn
      obtain ⟨S, hScard, hSsurj⟩ := ih (by omega)
      let π := (coordProj (K := K) S).comp U.subtype
      have hker_pos : 0 < finrank K (LinearMap.ker π) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker π
        rw [LinearMap.range_eq_top.mpr hSsurj, finrank_top, Module.finrank_pi_fintype] at hrn
        simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          smul_eq_mul, mul_one, hScard] at hrn
        omega
      have hker_ne : LinearMap.ker π ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
      obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hv_val_ne : v.1 ≠ 0 := fun h0 => hv_ne (Subtype.ext h0)
      have hex_t : ∃ t₀ : Fin b, v.1 t₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hv_val_ne (funext hall)
      obtain ⟨t₀, ht₀⟩ := hex_t
      have ht₀_not : t₀ ∉ S := by
        intro hmem
        have h0 := congrFun hv_ker ⟨t₀, hmem⟩
        exact ht₀ h0
      refine ⟨insert t₀ S, by rw [Finset.card_insert_of_notMem ht₀_not, hScard], ?_⟩
      intro g
      obtain ⟨w, hw⟩ := hSsurj (fun s => g ⟨s.1, Finset.mem_insert_of_mem s.2⟩)
      let c : K := (g ⟨t₀, Finset.mem_insert_self t₀ S⟩ - w.1 t₀) * (v.1 t₀)⁻¹
      refine ⟨w + c • v, ?_⟩
      ext ⟨t, ht⟩
      rcases Finset.mem_insert.mp ht with hteq | htS
      · subst hteq
        change w.1 t + c * v.1 t = g ⟨t, Finset.mem_insert_self t S⟩
        simp only [c, mul_assoc, inv_mul_cancel₀ ht₀, mul_one, add_sub_cancel]
      · have hvt : v.1 t = 0 := congrFun hv_ker ⟨t, htS⟩
        have hwt : w.1 t = g ⟨t, Finset.mem_insert_of_mem htS⟩ := congrFun hw ⟨t, htS⟩
        change w.1 t + c * v.1 t = g ⟨t, Finset.mem_insert_of_mem htS⟩
        rw [hvt, mul_zero, add_zero, hwt]
  obtain ⟨S, hScard, hSsurj⟩ := hexS d hU
  obtain ⟨w, hw⟩ := hSsurj (fun s => 1 - u s.1)
  refine ⟨u + w.1, by simp, ?_⟩
  have hsub : S ⊆ Finset.univ.filter (fun t : Fin b => (u + w.1) t ≠ 0) := by
    intro t ht
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ t, ?_⟩
    have hwt : w.1 t = 1 - u t := congrFun hw ⟨t, ht⟩
    change u t + w.1 t ≠ 0
    rw [hwt, add_sub_cancel]
    exact one_ne_zero
  calc d = S.card := hScard.symm
    _ ≤ (Finset.univ.filter fun t : Fin b => (u + w.1) t ≠ 0).card := Finset.card_le_card hsub

/-- **Coordinate Projection Preserves Codimension:**
If `V ≤ (Fin b → K)` has `b - r ≤ finrank K V`, then for any `S : Finset (Fin b)`,
`V.map (coordProj S) ≤ (S → K)` satisfies `S.card - r ≤ finrank K (V.map (coordProj S))`! -/
lemma coordProj_codim_le {K : Type*} [Field K] {b r : ℕ}
    (S : Finset (Fin b)) (V : Submodule K (Fin b → K)) (hV : b - r ≤ finrank K V) :
    S.card - r ≤ finrank K (V.map (coordProj (K := K) S)) := by
  let π : V →ₗ[K] (S → K) := (coordProj (K := K) S).comp V.subtype
  have hrg : LinearMap.range π = V.map (coordProj (K := K) S) := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, π, LinearMap.comp_apply,
      Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hker_le : finrank K (LinearMap.ker π) ≤ finrank K (LinearMap.ker (coordProj (K := K) S)) := by
    let emb : LinearMap.ker π →ₗ[K] LinearMap.ker (coordProj (K := K) S) :=
      { toFun := fun v => ⟨v.1.1, v.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective emb := by
      intro a c h; apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun x : LinearMap.ker (coordProj (K := K) S) => x.1) h
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hproj_surj : Function.Surjective (coordProj (K := K) S) := by
    classical
    intro g
    refine ⟨fun t => if ht : t ∈ S then g ⟨t, ht⟩ else 0, ?_⟩
    ext ⟨t, ht⟩
    simp [coordProj, ht]
  have hker_proj : finrank K (LinearMap.ker (coordProj (K := K) S)) = b - S.card := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (coordProj (K := K) S)
    rw [LinearMap.range_eq_top.mpr hproj_surj, finrank_top, Module.finrank_pi_fintype,
      Module.finrank_pi_fintype] at hrn
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_coe, smul_eq_mul, mul_one] at hrn
    omega
  have hrn_π := LinearMap.finrank_range_add_finrank_ker π
  rw [hrg] at hrn_π
  have hSle : S.card ≤ b := by
    have := Finset.card_le_univ S; simpa using this
  omega

/-- Weighted `k`-linear diagonal form `∑ t, w t * ∏ p, X p t` on `(Fin k → Fin b → K)`. -/
def kWeightedDiagForm {K : Type*} [Field K] (k b : ℕ) (w : Fin b → K)
    (X : Fin k → Fin b → K) : K :=
  ∑ t : Fin b, w t * ∏ p : Fin k, X p t

/-- Standard `k`-linear diagonal form `∑ t, ∏ p, X p t` on `(Fin k → Fin b → K)`. -/
def kDiagForm (K : Type*) [Field K] (k b : ℕ) (X : Fin k → Fin b → K) : K :=
  kWeightedDiagForm k b (fun _ => 1) X

/-- Auxiliary weighted `k`-linear diagonal surjectivity (for all `k ≥ 2`, `1 + k * r ≤ b`, every field `K`!). -/
lemma klinear_weighted_diag_surjective_m1 {K : Type*} [Field K] :
    ∀ (k : ℕ), 2 ≤ k → ∀ {r b : ℕ}, 1 + k * r ≤ b →
      ∀ (w : Fin b → K), (∀ t : Fin b, w t ≠ 0) →
      ∀ (u : Fin k → Fin b → K) (U : Fin k → Submodule K (Fin b → K)),
        (∀ p : Fin k, b - r ≤ finrank K (U p)) →
      ∀ target : K,
      ∃ X : Fin k → Fin b → K,
        (∀ p : Fin k, X p - u p ∈ U p) ∧ kWeightedDiagForm k b w X = target := by
  classical
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hk2 r b hb w hw u U hU target
    by_cases hk1 : k = 1
    · -- Base case `k + 1 = 2`: `1 + 2 * r ≤ b`, weighted bilinear pairing `B(x, y) = ∑ t, w t * x t * y t`!
      subst hk1
      let B : (Fin b → K) →ₗ[K] (Fin b → K) →ₗ[K] K :=
        { toFun := fun x =>
            { toFun := fun y => ∑ t : Fin b, w t * (x t * y t)
              map_add' := fun a c => by
                simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
              map_smul' := fun s a => by
                simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => by ring }
          map_add' := fun a c => by
            apply LinearMap.ext; intro y
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
              add_mul, mul_add, Finset.sum_add_distrib]
          map_smul' := fun s a => by
            apply LinearMap.ext; intro y
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              Pi.smul_apply, smul_eq_mul]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring }
      have hB_inj : Function.Injective B := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro x hx
        ext t
        have h := LinearMap.congr_fun hx (Pi.single t 1)
        simp only [B, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at h
        have hsum : ∑ i : Fin b, w i * (x i * (Pi.single (M := fun _ : Fin b => K) t (1 : K) i)) = w t * x t := by
          rw [Finset.sum_eq_single t]
          · simp
          · intro i _ hne; simp [Pi.single_eq_of_ne hne]
          · intro hc; exact absurd (Finset.mem_univ t) hc
        rw [hsum] at h
        exact (mul_eq_zero.mp h).resolve_left (hw t)
      have hB_surj : Function.Surjective B := by
        have hdim : finrank K (Fin b → K) = finrank K ((Fin b → K) →ₗ[K] K) := by
          rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
        exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hB_inj
      -- Right-restriction `rest : (Fin b → K) →ₗ[K] (U 1 →ₗ[K] K)` has `ker rest` of dim `b - finrank (U 1) ≤ r`!
      let rest : (Fin b → K) →ₗ[K] (U 1 →ₗ[K] K) :=
        { toFun := fun x => (B x).comp (U 1).subtype
          map_add' := fun a c => by ext y; simp
          map_smul' := fun s a => by ext y; simp }
      have hrest_surj : Function.Surjective rest := by
        intro ψ
        obtain ⟨ret, hret⟩ := LinearMap.exists_leftInverse_of_injective (U 1).subtype (Submodule.ker_subtype _)
        obtain ⟨x, hx⟩ := hB_surj (ψ.comp ret)
        refine ⟨x, ?_⟩
        ext y
        change B x y.1 = ψ y
        rw [LinearMap.congr_fun hx y.1]
        change ψ (ret y.1) = ψ y
        rw [show ret y.1 = y from LinearMap.congr_fun hret y]
      have hker_dim : finrank K (LinearMap.ker rest) ≤ r := by
        have hrn := LinearMap.finrank_range_add_finrank_ker rest
        rw [LinearMap.range_eq_top.mpr hrest_surj, finrank_top, Module.finrank_linearMap,
          Module.finrank_self, mul_one, Module.finrank_pi_fintype] at hrn
        simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one] at hrn
        have := hU 1
        omega
      -- Pick `x₀ ∈ u 0 + U 0` with `x₀ ∉ ker rest`!
      have hex_x : ∃ x₀ : Fin b → K, x₀ - u 0 ∈ U 0 ∧ rest x₀ ≠ 0 := by
        by_cases hu0 : rest (u 0) ≠ 0
        · exact ⟨u 0, by simp, hu0⟩
        · push Not at hu0
          have hnotle : ¬ U 0 ≤ LinearMap.ker rest := by
            intro hle
            have h1 := Submodule.finrank_mono hle
            have h2 := hU 0
            omega
          have hex_d : ∃ d ∈ U 0, d ∉ LinearMap.ker rest := by
            by_contra hall; push Not at hall; exact hnotle hall
          obtain ⟨d, hdU, hd_not⟩ := hex_d
          refine ⟨u 0 + d, by simpa using hdU, ?_⟩
          rw [map_add, hu0, zero_add]
          exact hd_not
      obtain ⟨x₀, hx₀U, hx₀_ne⟩ := hex_x
      have hex_y : ∃ y₁ : U 1, B x₀ y₁.1 ≠ 0 := by
        by_contra hall; push Not at hall; exact hx₀_ne (LinearMap.ext hall)
      obtain ⟨y₁, hy₁⟩ := hex_y
      let c : K := (target - B x₀ (u 1)) * (B x₀ y₁.1)⁻¹
      let y₀ : Fin b → K := u 1 + c • y₁.1
      refine ⟨![x₀, y₀], ?_, ?_⟩
      · intro p; fin_cases p
        · simpa using hx₀U
        · change (u 1 + c • y₁.1) - u 1 ∈ U 1
          simpa using (U 1).smul_mem c y₁.2
      · change ∑ t : Fin b, w t * ∏ p : Fin 2, ![x₀, y₀] p t = target
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        change B x₀ (u 1 + c • y₁.1) = target
        rw [map_add, map_smul, smul_eq_mul]
        simp only [c, mul_assoc, inv_mul_cancel₀ hy₁, mul_one, add_sub_cancel]
    · -- Induction step `k + 1 ≥ 3` (`2 ≤ k`): pick `x₀ ∈ u 0 + U 0` with `|supp x₀| ≥ b - r ≥ 1 + k * r`!
      have hk_ge2 : 2 ≤ k := by omega
      obtain ⟨x₀, hx₀U, hsupp⟩ := exists_affine_support_ge (u 0) (U 0) (hU 0)
      let S : Finset (Fin b) := Finset.univ.filter fun t : Fin b => x₀ t ≠ 0
      have hScard : 1 + k * r ≤ S.card := by
        have h1 : b - r ≤ S.card := hsupp
        have h2 : 1 + (k + 1) * r ≤ b := hb
        have h3 : (k + 1) * r = k * r + r := by ring
        omega
      -- Reindex `S` by `Fin S.card` via `eS : Fin S.card ≃ S`!
      let eS : Fin S.card ≃ S := S.equivFin.symm
      let pull : (Fin b → K) →ₗ[K] (Fin S.card → K) :=
        { toFun := fun v j => v (eS j).1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hpull_dim : ∀ V : Submodule K (Fin b → K), b - r ≤ finrank K V →
          S.card - r ≤ finrank K (V.map pull) := by
        intro V hV
        let eqv : (S → K) ≃ₗ[K] (Fin S.card → K) :=
          { toFun := fun f j => f (eS j)
            invFun := fun g s => g (eS.symm s)
            left_inv := fun f => by ext s; simp
            right_inv := fun g => by ext j; simp
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hmap : V.map pull = (V.map (coordProj (K := K) S)).map eqv.toLinearMap := by
          ext y
          simp only [Submodule.mem_map, pull, coordProj, eqv, LinearMap.coe_mk, AddHom.coe_mk]
          constructor
          · rintro ⟨v, hv, rfl⟩; exact ⟨fun s => v s.1, ⟨v, hv, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
        rw [hmap, LinearEquiv.finrank_map_eq]
        exact coordProj_codim_le S V hV
      let w' : Fin S.card → K := fun j => w (eS j).1 * x₀ (eS j).1
      have hw' : ∀ j : Fin S.card, w' j ≠ 0 := by
        intro j
        have hxne : x₀ (eS j).1 ≠ 0 := (Finset.mem_filter.mp (eS j).2).2
        exact mul_ne_zero (hw (eS j).1) hxne
      let u' : Fin k → Fin S.card → K := fun p => pull (u p.succ)
      let U' : Fin k → Submodule K (Fin S.card → K) := fun p => (U p.succ).map pull
      have hU' : ∀ p : Fin k, S.card - r ≤ finrank K (U' p) := fun p => hpull_dim (U p.succ) (hU p.succ)
      obtain ⟨X', hX'U, hX'val⟩ := ih hk_ge2 hScard w' hw' u' U' hU' target
      -- Lift each `X' p - u' p ∈ (U p.succ).map pull` back to `Y p ∈ U p.succ`!
      have hlift : ∀ p : Fin k, ∃ y : Fin b → K, y ∈ U p.succ ∧ pull y = X' p - u' p :=
        fun p => Submodule.mem_map.mp (hX'U p)
      let X : Fin (k + 1) → Fin b → K :=
        Fin.cons x₀ (fun p => u p.succ + Classical.choose (hlift p))
      refine ⟨X, ?_, ?_⟩
      · intro p
        refine Fin.cases ?_ ?_ p
        · simpa [X] using hx₀U
        · intro p'
          simp only [X, Fin.cons_succ, add_sub_cancel_left]
          exact (Classical.choose_spec (hlift p')).1
      · -- Evaluate `kWeightedDiagForm (k + 1) b w X`: terms outside `S` have `x₀ t = 0`, terms in `S` match `X'`!
        simp only [kWeightedDiagForm, Fin.prod_univ_succ, X, Fin.cons_zero, Fin.cons_succ]
        have hfilt : ∑ t : Fin b, w t * (x₀ t * ∏ p : Fin k, (u p.succ + Classical.choose (hlift p)) t) =
            ∑ t ∈ S, w t * (x₀ t * ∏ p : Fin k, (u p.succ + Classical.choose (hlift p)) t) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin b => x₀ t ≠ 0)]
          have h0 : ∑ t ∈ Finset.univ.filter (fun t : Fin b => ¬ x₀ t ≠ 0),
              w t * (x₀ t * ∏ p : Fin k, (u p.succ + Classical.choose (hlift p)) t) = 0 := by
            refine Finset.sum_eq_zero fun t ht => ?_
            have hxt : x₀ t = 0 := not_not.mp (Finset.mem_filter.mp ht).2
            simp [hxt]
          rw [h0, add_zero]
        rw [hfilt, ← hX'val]
        simp only [kWeightedDiagForm, w']
        rw [← Finset.sum_coe_sort S]
        refine (Fintype.sum_equiv eS
          (fun j : Fin S.card => w (eS j).1 * x₀ (eS j).1 * ∏ p : Fin k, X' p j)
          (fun t : S => w t.1 * (x₀ t.1 * ∏ p : Fin k, (u p.succ + Classical.choose (hlift p)) t.1))
          fun j => ?_).symm
        rw [mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun p _ => ?_
        have hpull_eq := congrFun (Classical.choose_spec (hlift p)).2 j
        change (Classical.choose (hlift p)) (eS j).1 = X' p j - u p.succ (eS j).1 at hpull_eq
        change X' p j = u p.succ (eS j).1 + (Classical.choose (hlift p)) (eS j).1
        rw [hpull_eq, add_sub_cancel]

/-- **`[ADVANCE 4A]` Sharp `k`-Linear Diagonal Surjectivity (`b ≥ 1 + kr`, Every Field `K`, Every `k ≥ 2`):**
Over EVERY field `K` (finite and infinite), for ALL `k ≥ 2`, `r : ℕ`, and `b ≥ 1 + k * r`,
the `k`-linear diagonal form `∑_{t < b} ∏_{p < k} X p t` restricted to ANY nonempty affine
subspaces `u p + U p ⊆ K^b` of codimension `≤ r` is **surjective onto ALL of `K`**! -/
theorem klinear_diag_surjective_m1 {K : Type*} [Field K] {k r b : ℕ}
    (hk : 2 ≤ k) (hb : 1 + k * r ≤ b)
    (u : Fin k → Fin b → K) (U : Fin k → Submodule K (Fin b → K))
    (hU : ∀ p : Fin k, b - r ≤ finrank K (U p)) (target : K) :
    ∃ X : Fin k → Fin b → K, (∀ p : Fin k, X p - u p ∈ U p) ∧ kDiagForm K k b X = target :=
  klinear_weighted_diag_surjective_m1 k hk hb (fun _ => 1) (fun _ => one_ne_zero) u U hU target

/-- **Matching Sharpness Wall (`b = k * r = 1 + k * r - 1`):**
Over EVERY field `K`, for ALL `k ≥ 1, r : ℕ`, at `b = k * r`, killing disjoint `r`-coordinate
blocks on each mode gives codimension-`r` subspaces on which `kDiagForm K k (k * r) X = 0 ≠ 1`! -/
theorem klinear_diag_wall_below (K : Type*) [Field K] (k r : ℕ) :
    ∃ U : Fin k → Submodule K (Fin (k * r) → K),
      (∀ p : Fin k, k * r - r ≤ finrank K (U p)) ∧
      ∀ X : Fin k → Fin (k * r) → K, (∀ p : Fin k, X p ∈ U p) → kDiagForm K k (k * r) X ≠ 1 := by
  let U : Fin k → Submodule K (Fin (k * r) → K) := fun p =>
    { carrier := { v | ∀ t : Fin (k * r), p.val * r ≤ t.val → t.val < (p.val + 1) * r → v t = 0 }
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun {a c} ha hc t h1 h2 => by
        change a t + c t = 0; rw [ha t h1 h2, hc t h1 h2, add_zero]
      smul_mem' := fun s {a} ha t h1 h2 => by
        change s * a t = 0; rw [ha t h1 h2, mul_zero] }
  refine ⟨U, ?_, ?_⟩
  · intro p
    let L : (Fin (k * r) → K) →ₗ[K] (Fin r → K) :=
      { toFun := fun v j => v ⟨p.val * r + j.val, by
          have hp : p.val + 1 ≤ k := p.isLt
          have : (p.val + 1) * r ≤ k * r := Nat.mul_le_mul_right r hp
          have : p.val * r + r = (p.val + 1) * r := by ring
          omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker : LinearMap.ker L = U p := by
      ext v
      simp only [LinearMap.mem_ker, U, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      constructor
      · intro hv t h1 h2
        have hj := congrFun hv ⟨t.val - p.val * r, by
          have : (p.val + 1) * r = p.val * r + r := by ring
          omega⟩
        have hteq : (⟨p.val * r + (t.val - p.val * r), by
          have hp : p.val + 1 ≤ k := p.isLt
          have : (p.val + 1) * r ≤ k * r := Nat.mul_le_mul_right r hp
          have : p.val * r + r = (p.val + 1) * r := by ring
          omega⟩ : Fin (k * r)) = t := Fin.ext (by change p.val * r + (t.val - p.val * r) = t.val; omega)
        simpa [L, hteq] using hj
      · intro hv
        ext j
        have hlt : p.val * r + j.val < k * r := by
          have hp : p.val + 1 ≤ k := p.isLt
          have : (p.val + 1) * r ≤ k * r := Nat.mul_le_mul_right r hp
          have : p.val * r + r = (p.val + 1) * r := by ring
          omega
        exact hv ⟨p.val * r + j.val, hlt⟩ (by change p.val * r ≤ p.val * r + j.val; omega)
          (by change p.val * r + j.val < (p.val + 1) * r
              have : (p.val + 1) * r = p.val * r + r := by ring
              omega)
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [hker, Module.finrank_pi_fintype] at hrn
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hrn
    have hrg : finrank K (LinearMap.range L) ≤ r := by
      have h1 := Submodule.finrank_le (LinearMap.range L)
      rw [Module.finrank_pi_fintype] at h1
      simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at h1
      exact h1
    omega
  · intro X hX
    have h0 : kDiagForm K k (k * r) X = 0 := by
      simp only [kDiagForm, kWeightedDiagForm, one_mul]
      refine Finset.sum_eq_zero fun t _ => ?_
      have hrpos : 0 < r := by
        by_contra hr0
        have hr : r = 0 := by omega
        have ht : t.val < k * r := t.isLt
        have hkr0 : k * r = 0 := by simp [hr]
        omega
      let p : Fin k := ⟨t.val / r, Nat.div_lt_of_lt_mul (calc t.val < k * r := t.isLt
        _ = r * k := mul_comm k r)⟩
      have h1 : p.val * r ≤ t.val := by
        change (t.val / r) * r ≤ t.val
        rw [mul_comm]
        exact Nat.mul_div_le t.val r
      have h2 : t.val < (p.val + 1) * r := by
        change t.val < (t.val / r + 1) * r
        have hdm := Nat.div_add_mod t.val r
        have hmod := Nat.mod_lt t.val hrpos
        nlinarith
      exact Finset.prod_eq_zero (Finset.mem_univ p) (hX p t h1 h2)
    rw [h0]
    exact zero_ne_one

/-- **`[ADVANCE 4B]` Exact Zero-Slack `(1, m, m)` Trilinear-to-Bilinear Lifting Reduction (`b = m + 3r → b' = m + 2r`, Every Field `K`):**
For EVERY field `K`, ALL `m, r, b : ℕ` with `m + 3 * r ≤ b`, and ANY nonempty affine subspace
`u₀ + U₀ ⊆ K^b` (`b - r ≤ dim U₀`), there exists a **target-independent** vector `x ∈ u₀ + U₀`
whose support `S = {t | x t ≠ 0}` has size `b' = |S| ≥ m + 2 * r`, such that ANY solution `(Y', Z')`
to the projected nondegenerate `m × m` bilinear system `∑_{s < b'} x_{eS s} * Y'_i s * Z'_j s = T i j`
on the projected codimension-`≤ r` affine subspaces in `K^{b'}` (existence of such `(Y', Z')` is
supplied separately by Track 10's `adaptive_bilinear_surjective_pairing`) lifts directly to a
`(1, m, m)` trilinear solution `∑_{t < b} x t * Y i t * Z j t = T i j` on `u₀ + U₀, v_i + V_i, w_j + W_j`! -/
theorem trilinear_1mm_reduction_to_bilinear {K : Type*} [Field K] [DecidableEq K]
    {m r b : ℕ} (hb : m + 3 * r ≤ b)
    (u₀ : Fin b → K) (U₀ : Submodule K (Fin b → K)) (hU₀ : b - r ≤ finrank K U₀) :
    ∃ (x : Fin b → K) (b' : ℕ) (emb : Fin b' ↪ Fin b),
      x - u₀ ∈ U₀ ∧ m + 2 * r ≤ b' ∧ (∀ s : Fin b', x (emb s) ≠ 0) ∧
      (∀ (v w : Fin m → Fin b → K) (V W : Fin m → Submodule K (Fin b → K)),
        (∀ i, b - r ≤ finrank K (V i)) → (∀ j, b - r ≤ finrank K (W j)) →
        let pull : (Fin b → K) →ₗ[K] (Fin b' → K) :=
          { toFun := fun f s => f (emb s), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        (∀ i, b' - r ≤ finrank K ((V i).map pull)) ∧
        (∀ j, b' - r ≤ finrank K ((W j).map pull)) ∧
        ∀ (T : Matrix (Fin m) (Fin m) K) (Y' Z' : Matrix (Fin m) (Fin b') K),
          (∀ i, Y' i - pull (v i) ∈ (V i).map pull) →
          (∀ j, Z' j - pull (w j) ∈ (W j).map pull) →
          (∀ i j, ∑ s : Fin b', x (emb s) * (Y' i s * Z' j s) = T i j) →
          ∃ Y Z : Matrix (Fin m) (Fin b) K,
            (∀ i, Y i - v i ∈ V i) ∧ (∀ j, Z j - w j ∈ W j) ∧
            ∀ i j, ∑ t : Fin b, x t * (Y i t * Z j t) = T i j) := by
  classical
  obtain ⟨x, hxU, hsupp⟩ := exists_affine_support_ge u₀ U₀ hU₀
  let S : Finset (Fin b) := Finset.univ.filter fun t : Fin b => x t ≠ 0
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let emb : Fin S.card ↪ Fin b :=
    ⟨fun s => (eS s).1, fun s₁ s₂ h => eS.injective (Subtype.ext h)⟩
  have hScard_ge : m + 2 * r ≤ S.card := by
    have h1 : b - r ≤ S.card := hsupp
    omega
  refine ⟨x, S.card, emb, hxU, hScard_ge,
    fun s => (Finset.mem_filter.mp (eS s).2).2, ?_⟩
  intro v w V W hV hW
  let pull : (Fin b → K) →ₗ[K] (Fin S.card → K) :=
    { toFun := fun f s => f (emb s), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hpull_dim : ∀ U : Submodule K (Fin b → K), b - r ≤ finrank K U →
      S.card - r ≤ finrank K (U.map pull) := by
    intro U hU
    let eqv : (S → K) ≃ₗ[K] (Fin S.card → K) :=
      { toFun := fun f j => f (eS j)
        invFun := fun g s => g (eS.symm s)
        left_inv := fun f => by ext s; simp
        right_inv := fun g => by ext j; simp
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hmap : U.map pull = (U.map (coordProj (K := K) S)).map eqv.toLinearMap := by
      ext y
      simp only [Submodule.mem_map, pull, coordProj, eqv, emb, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨f, hf, rfl⟩; exact ⟨fun s => f s.1, ⟨f, hf, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩
    rw [hmap, LinearEquiv.finrank_map_eq]
    exact coordProj_codim_le S U hU
  refine ⟨fun i => hpull_dim (V i) (hV i), fun j => hpull_dim (W j) (hW j), ?_⟩
  intro T Y' Z' hY' hZ' hT
  have hliftY : ∀ i : Fin m, ∃ dy ∈ V i, pull dy = Y' i - pull (v i) :=
    fun i => Submodule.mem_map.mp (hY' i)
  have hliftZ : ∀ j : Fin m, ∃ dz ∈ W j, pull dz = Z' j - pull (w j) :=
    fun j => Submodule.mem_map.mp (hZ' j)
  let Y : Matrix (Fin m) (Fin b) K := fun i => v i + Classical.choose (hliftY i)
  let Z : Matrix (Fin m) (Fin b) K := fun j => w j + Classical.choose (hliftZ j)
  refine ⟨Y, Z,
    fun i => by simp only [Y, add_sub_cancel_left]; exact (Classical.choose_spec (hliftY i)).1,
    fun j => by simp only [Z, add_sub_cancel_left]; exact (Classical.choose_spec (hliftZ j)).1, ?_⟩
  intro i j
  have hfilt : ∑ t : Fin b, x t * (Y i t * Z j t) = ∑ t ∈ S, x t * (Y i t * Z j t) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin b => x t ≠ 0)]
    have h0 : ∑ t ∈ Finset.univ.filter (fun t : Fin b => ¬ x t ≠ 0), x t * (Y i t * Z j t) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [not_not.mp (Finset.mem_filter.mp ht).2, zero_mul]
    rw [h0, add_zero]
  rw [hfilt, ← hT i j, ← Finset.sum_coe_sort S]
  refine (Fintype.sum_equiv eS _ _ fun s => ?_).symm
  have hYs : Y i (emb s) = Y' i s := by
    have h := congrFun (Classical.choose_spec (hliftY i)).2 s
    change (Classical.choose (hliftY i)) (emb s) = Y' i s - v i (emb s) at h
    change v i (emb s) + (Classical.choose (hliftY i)) (emb s) = Y' i s
    rw [h, add_sub_cancel]
  have hZs : Z j (emb s) = Z' j s := by
    have h := congrFun (Classical.choose_spec (hliftZ j)).2 s
    change (Classical.choose (hliftZ j)) (emb s) = Z' j s - w j (emb s) at h
    change w j (emb s) + (Classical.choose (hliftZ j)) (emb s) = Z' j s
    rw [h, add_sub_cancel]
  exact congrArg (fun p => x (eS s).1 * p) (by rw [← hYs, ← hZs]; rfl)

/-- **Matching `(1, m, m)` Sharpness Wall at `b = m + 3r - 1` (Every Field `K`):**
For ALL `m ≥ 1, r : ℕ`, at `b = m + 3 * r - 1`, killing disjoint `r`-blocks on `x`, `Y`, `Z`
caps the rank of `(Y diag(x) Zᵀ)` at `≤ m - 1`, missing `1 : Matrix (Fin m) (Fin m) K`! -/
theorem trilinear_1mm_wall_below (K : Type*) [Field K] {m r : ℕ} (hm : 1 ≤ m) :
    let b := m + 3 * r - 1
    ∃ (U₀ : Submodule K (Fin b → K)) (V W : Submodule K (Fin b → K)),
      b - r ≤ finrank K U₀ ∧ b - r ≤ finrank K V ∧ b - r ≤ finrank K W ∧
      ∀ (x : Fin b → K) (Y Z : Matrix (Fin m) (Fin b) K),
        x ∈ U₀ → (∀ i, Y i ∈ V) → (∀ j, Z j ∈ W) →
        (Matrix.of fun i j => ∑ t : Fin b, x t * (Y i t * Z j t)) ≠ 1 := by
  let b : ℕ := m + 3 * r - 1
  let blockKill (offset : ℕ) : Submodule K (Fin b → K) :=
    { carrier := { v | ∀ t : Fin b, offset ≤ t.val → t.val < offset + r → v t = 0 }
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun {a c} ha hc t h1 h2 => by
        change a t + c t = 0; rw [ha t h1 h2, hc t h1 h2, add_zero]
      smul_mem' := fun s {a} ha t h1 h2 => by
        change s * a t = 0; rw [ha t h1 h2, mul_zero] }
  have hdim_bk : ∀ offset : ℕ, offset + r ≤ b → b - r ≤ finrank K (blockKill offset) := by
    intro offset hoff
    let L : (Fin b → K) →ₗ[K] (Fin r → K) :=
      { toFun := fun v j => v ⟨offset + j.val, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker : LinearMap.ker L = blockKill offset := by
      ext v
      simp only [LinearMap.mem_ker, blockKill, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      constructor
      · intro hv t h1 h2
        have hj := congrFun hv ⟨t.val - offset, by omega⟩
        have hteq : (⟨offset + (t.val - offset), by omega⟩ : Fin b) = t :=
          Fin.ext (by change offset + (t.val - offset) = t.val; omega)
        simpa [L, hteq] using hj
      · intro hv; ext j
        exact hv ⟨offset + j.val, by omega⟩
          (by change offset ≤ offset + j.val; omega)
          (by change offset + j.val < offset + r; omega)
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [hker, Module.finrank_pi_fintype] at hrn
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hrn
    have hrg : finrank K (LinearMap.range L) ≤ r := by
      have h1 := Submodule.finrank_le (LinearMap.range L)
      rw [Module.finrank_pi_fintype] at h1
      simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at h1
      exact h1
    omega
  refine ⟨blockKill 0, blockKill r, blockKill (2 * r),
    hdim_bk 0 (by omega), hdim_bk r (by omega), hdim_bk (2 * r) (by omega), ?_⟩
  intro x Y Z hx hY hZ h1
  -- The matrix `M = Matrix.of (fun i j => ∑ t, x t * (Y i t * Z j t))` only sums over the `m - 1`
  -- coordinates `t ≥ 3 * r`, so `M = A * B` with inner dim `m - 1`, forcing `M.rank ≤ m - 1 < m = 1.rank`!
  let A : Matrix (Fin m) (Fin (m - 1)) K :=
    fun i s => x ⟨3 * r + s.val, by omega⟩ *
               Y i ⟨3 * r + s.val, by omega⟩
  let B : Matrix (Fin (m - 1)) (Fin m) K :=
    fun s j => Z j ⟨3 * r + s.val, by omega⟩
  have hfac : (Matrix.of fun i j => ∑ t : Fin b, x t * (Y i t * Z j t)) = A * B := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, A, B]
    have hkill : ∀ t : Fin b, t.val < 3 * r → x t * (Y i t * Z j t) = 0 := by
      intro t ht
      by_cases h1' : t.val < r
      · rw [hx t (by omega) (by omega), zero_mul]
      · by_cases h2' : t.val < 2 * r
        · rw [hY i t (by omega) (by omega), zero_mul, mul_zero]
        · rw [hZ j t (by omega) (by omega), mul_zero, mul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin b => 3 * r ≤ t.val)]
    have h0 : ∑ t ∈ Finset.univ.filter (fun t : Fin b => ¬ 3 * r ≤ t.val),
        x t * (Y i t * Z j t) = 0 :=
      Finset.sum_eq_zero fun t ht => hkill t (by have := (Finset.mem_filter.mp ht).2; omega)
    rw [h0, add_zero]
    refine Finset.sum_bij (fun (t : Fin b) ht => (⟨t.val - 3 * r, by
      have hge := (Finset.mem_filter.mp ht).2
      have hlt : t.val < m + 3 * r - 1 := t.isLt
      omega⟩ : Fin (m - 1))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1' := (Finset.mem_filter.mp ht₁).2
      have h2' := (Finset.mem_filter.mp ht₂).2
      have hv : t₁.val - 3 * r = t₂.val - 3 * r := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro s _
      refine ⟨⟨3 * r + s.val, by change 3 * r + s.val < m + 3 * r - 1; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 3 * r ≤ 3 * r + s.val; omega⟩,
        Fin.ext (by change (3 * r + s.val) - 3 * r = s.val; omega)⟩
    · intro t ht
      have hge := (Finset.mem_filter.mp ht).2
      have hteq : (⟨3 * r + (t.val - 3 * r), by change 3 * r + (t.val - 3 * r) < m + 3 * r - 1; omega⟩ : Fin b) = t :=
        Fin.ext (by change 3 * r + (t.val - 3 * r) = t.val; omega)
      rw [hteq, mul_assoc]
  have hrk_le : (A * B).rank ≤ m - 1 := by
    have h1 := Matrix.rank_mul_le_left A B
    have h2 : A.rank ≤ m - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      have hdom : finrank K (Fin (m - 1) → K) = m - 1 := by rw [Module.finrank_pi_fintype]; simp
      rw [hdom] at hrn
      change A.rank + _ = m - 1 at hrn
      omega
    exact h1.trans h2
  rw [hfac] at h1
  have hrk1 : (A * B).rank = m := by rw [h1, Matrix.rank_one, Fintype.card_fin]
  omega

/-! ### `[ADVANCE 5]` Exact Slice-Rank Characterization of Trilinear Affine Surjectivity & The Flattening-Rank Wall -/

/-- A trilinear form `T : E₁ →ₗ E₂ →ₗ E₃ →ₗ K` admits an `(r₁, r₂, r₃)`-balanced slice
decomposition if it is a sum of `r₁` mode-1 slices, `r₂` mode-2 slices, and `r₃` mode-3 slices. -/
def HasBalancedSliceDecomp {K E₁ E₂ E₃ : Type*} [Field K]
    [AddCommGroup E₁] [Module K E₁] [AddCommGroup E₂] [Module K E₂] [AddCommGroup E₃] [Module K E₃]
    (T : E₁ →ₗ[K] E₂ →ₗ[K] E₃ →ₗ[K] K) (r₁ r₂ r₃ : ℕ) : Prop :=
  ∃ (a : Fin r₁ → (E₁ →ₗ[K] K)) (P : Fin r₁ → E₂ →ₗ[K] E₃ →ₗ[K] K)
    (b : Fin r₂ → (E₂ →ₗ[K] K)) (Q : Fin r₂ → E₁ →ₗ[K] E₃ →ₗ[K] K)
    (c : Fin r₃ → (E₃ →ₗ[K] K)) (R : Fin r₃ → E₁ →ₗ[K] E₂ →ₗ[K] K),
    ∀ x y z, T x y z =
      (∑ i : Fin r₁, a i x * P i y z) +
      (∑ j : Fin r₂, b j y * Q j x z) +
      (∑ l : Fin r₃, c l z * R l x y)

/-- Tao's slice rank bound: `T` has slice rank `≤ s` iff it admits a balanced slice decomposition
with `r₁ + r₂ + r₃ ≤ s`. -/
def HasSliceRankLe {K E₁ E₂ E₃ : Type*} [Field K]
    [AddCommGroup E₁] [Module K E₁] [AddCommGroup E₂] [Module K E₂] [AddCommGroup E₃] [Module K E₃]
    (T : E₁ →ₗ[K] E₂ →ₗ[K] E₃ →ₗ[K] K) (s : ℕ) : Prop :=
  ∃ r₁ r₂ r₃ : ℕ, r₁ + r₂ + r₃ ≤ s ∧ HasBalancedSliceDecomp T r₁ r₂ r₃

private lemma finrank_ker_to_pi_ge {K E : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] {r : ℕ}
    (L : E →ₗ[K] (Fin r → K)) : finrank K E - r ≤ finrank K (LinearMap.ker L) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  have hrg : finrank K (LinearMap.range L) ≤ r := by
    have h := Submodule.finrank_le (LinearMap.range L)
    rw [Module.finrank_pi_fintype] at h
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h
    exact h
  omega

/-- **`[ADVANCE 5A]` Exact Characterization of Trilinear Affine Surjectivity via Balanced Slice Rank (Every Field `K`!):**
Over EVERY field `K` (finite and infinite), a trilinear form `T : E₁ × E₂ × E₃ → K` is affinely
surjective onto `K` on EVERY triple of nonempty affine subspaces of codimension `≤ (r₁, r₂, r₃)`
**IF AND ONLY IF** `T` does NOT admit an `(r₁, r₂, r₃)`-balanced slice decomposition!
*(Builds on Sawin–Tao 2016, Lemma 1(iv), which characterizes slice decompositions via vanishing on
products of linear subspaces; retaining individual codimension budgets `(r₁, r₂, r₃)` and upgrading
linear vanishing to full affine surjectivity over every field `K` gives this exact equivalence.)* -/
theorem trilinear_affine_surjective_iff_no_slice_decomp
    {K E₁ E₂ E₃ : Type*} [Field K]
    [AddCommGroup E₁] [Module K E₁] [FiniteDimensional K E₁]
    [AddCommGroup E₂] [Module K E₂] [FiniteDimensional K E₂]
    [AddCommGroup E₃] [Module K E₃] [FiniteDimensional K E₃]
    (T : E₁ →ₗ[K] E₂ →ₗ[K] E₃ →ₗ[K] K) (r₁ r₂ r₃ : ℕ) :
    (∀ (u₁ : E₁) (U₁ : Submodule K E₁) (u₂ : E₂) (U₂ : Submodule K E₂) (u₃ : E₃) (U₃ : Submodule K E₃),
      finrank K E₁ - r₁ ≤ finrank K U₁ →
      finrank K E₂ - r₂ ≤ finrank K U₂ →
      finrank K E₃ - r₃ ≤ finrank K U₃ →
      ∀ target : K, ∃ x y z, x - u₁ ∈ U₁ ∧ y - u₂ ∈ U₂ ∧ z - u₃ ∈ U₃ ∧ T x y z = target) ↔
    ¬ HasBalancedSliceDecomp T r₁ r₂ r₃ := by
  constructor
  · -- `(→)`: if `HasBalancedSliceDecomp T r₁ r₂ r₃`, killing the slice functionals kills `T` identically!
    intro hsurj ⟨a, P, b, Q, c, R, hT⟩
    let L₁ : E₁ →ₗ[K] (Fin r₁ → K) :=
      { toFun := fun x i => a i x, map_add' := fun _ _ => by ext i; simp,
        map_smul' := fun s _ => by ext i; simp }
    let L₂ : E₂ →ₗ[K] (Fin r₂ → K) :=
      { toFun := fun y j => b j y, map_add' := fun _ _ => by ext j; simp,
        map_smul' := fun s _ => by ext j; simp }
    let L₃ : E₃ →ₗ[K] (Fin r₃ → K) :=
      { toFun := fun z l => c l z, map_add' := fun _ _ => by ext l; simp,
        map_smul' := fun s _ => by ext l; simp }
    obtain ⟨x, y, z, hx, hy, hz, h1⟩ := hsurj 0 (LinearMap.ker L₁) 0 (LinearMap.ker L₂)
      0 (LinearMap.ker L₃) (finrank_ker_to_pi_ge L₁) (finrank_ker_to_pi_ge L₂)
      (finrank_ker_to_pi_ge L₃) 1
    rw [sub_zero] at hx hy hz
    rw [hT x y z] at h1
    have h1' : ∀ i : Fin r₁, a i x = 0 := fun i => congrFun hx i
    have h2' : ∀ j : Fin r₂, b j y = 0 := fun j => congrFun hy j
    have h3' : ∀ l : Fin r₃, c l z = 0 := fun l => congrFun hz l
    simp only [h1', h2', h3', zero_mul, Finset.sum_const_zero, add_zero] at h1
    exact zero_ne_one h1
  · -- `(←)`: contrapositive — if `(u₁+U₁, u₂+U₂, u₃+U₃)` misses `target`, then `T|_{U₁ × U₂ × U₃} = 0`,
    -- which produces an `(r₁, r₂, r₃)`-balanced slice decomposition via complementary projections!
    intro hno u₁ U₁ u₂ U₂ u₃ U₃ hU₁ hU₂ hU₃ target
    by_contra hmiss
    push Not at hmiss
    -- Step 1: Show `T x₀ y₀ z₀ = 0` for all `x₀ ∈ U₁, y₀ ∈ U₂, z₀ ∈ U₃`!
    have hvan : ∀ x₀ ∈ U₁, ∀ y₀ ∈ U₂, ∀ z₀ ∈ U₃, T x₀ y₀ z₀ = 0 := by
      intro x₀ hx₀ y₀ hy₀ z₀ hz₀
      by_contra hne
      -- Rescale `z₁ := (T x₀ y₀ z₀)⁻¹ • z₀ ∈ U₃` so `T x₀ y₀ z₁ = 1`!
      let z₁ : E₃ := (T x₀ y₀ z₀)⁻¹ • z₀
      have hz₁ : z₁ ∈ U₃ := U₃.smul_mem _ hz₀
      have hT1 : T x₀ y₀ z₁ = 1 := by
        simp only [z₁, map_smul, smul_eq_mul, inv_mul_cancel₀ hne]
      -- Define `g(a, b) := T (u₁ + a • x₀) (u₂ + b • y₀) z₁ = a * b + α * a + β * b + γ`.
      let α : K := T x₀ u₂ z₁
      let β : K := T u₁ y₀ z₁
      let γ : K := T u₁ u₂ z₁
      have hg : ∀ a b : K, T (u₁ + a • x₀) (u₂ + b • y₀) z₁ =
          (a + β) * (b + α) + (γ - α * β) := by
        intro a b
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hT1, α, β, γ]
        ring
      -- Find `(a₀, b₀) ∈ K²` with `T (u₁ + a₀ • x₀) (u₂ + b₀ • y₀) z₁ ≠ 0`!
      have hex_ab : ∃ a₀ b₀ : K, T (u₁ + a₀ • x₀) (u₂ + b₀ • y₀) z₁ ≠ 0 := by
        by_cases h0 : γ - α * β = 0
        · refine ⟨1 - β, 1 - α, ?_⟩
          rw [hg, h0]; simp
        · refine ⟨-β, -α, ?_⟩
          rw [hg]; simpa using h0
      obtain ⟨a₀, b₀, hab⟩ := hex_ab
      let x := u₁ + a₀ • x₀
      let y := u₂ + b₀ • y₀
      let c₀ : K := (target - T x y u₃) * (T x y z₁)⁻¹
      let z := u₃ + c₀ • z₁
      have hhit : T x y z = target := by
        have hab' : T x y z₁ ≠ 0 := hab
        simp only [z, map_add, map_smul, smul_eq_mul, c₀, mul_assoc, inv_mul_cancel₀ hab',
          mul_one, add_sub_cancel]
      exact hmiss x y z (by simpa [x] using U₁.smul_mem a₀ hx₀)
        (by simpa [y] using U₂.smul_mem b₀ hy₀)
        (by simpa [z] using U₃.smul_mem c₀ hz₁) hhit
    -- Step 2: Complementary projections `E_p = U_p ⊕ C_p` with `dim C_p ≤ r_p` give the slice decomposition!
    apply hno
    obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl U₁
    obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl U₂
    obtain ⟨C₃, hC₃⟩ := Submodule.exists_isCompl U₃
    have hdimC₁ : finrank K C₁ ≤ r₁ := by
      have h := Submodule.finrank_add_eq_of_isCompl hC₁; omega
    have hdimC₂ : finrank K C₂ ≤ r₂ := by
      have h := Submodule.finrank_add_eq_of_isCompl hC₂; omega
    have hdimC₃ : finrank K C₃ ≤ r₃ := by
      have h := Submodule.finrank_add_eq_of_isCompl hC₃; omega
    -- Linear projections `pU_p : E_p →ₗ E_p`, `pC_p : E_p →ₗ C_p` with `pU_p v + (pC_p v).1 = v`!
    let e₁ := Submodule.prodEquivOfIsCompl U₁ C₁ hC₁
    let e₂ := Submodule.prodEquivOfIsCompl U₂ C₂ hC₂
    let e₃ := Submodule.prodEquivOfIsCompl U₃ C₃ hC₃
    let pU₁ : E₁ →ₗ[K] E₁ := U₁.subtype.comp ((LinearMap.fst K U₁ C₁).comp e₁.symm.toLinearMap)
    let pC₁ : E₁ →ₗ[K] C₁ := (LinearMap.snd K U₁ C₁).comp e₁.symm.toLinearMap
    let pU₂ : E₂ →ₗ[K] E₂ := U₂.subtype.comp ((LinearMap.fst K U₂ C₂).comp e₂.symm.toLinearMap)
    let pC₂ : E₂ →ₗ[K] C₂ := (LinearMap.snd K U₂ C₂).comp e₂.symm.toLinearMap
    let pU₃ : E₃ →ₗ[K] E₃ := U₃.subtype.comp ((LinearMap.fst K U₃ C₃).comp e₃.symm.toLinearMap)
    let pC₃ : E₃ →ₗ[K] C₃ := (LinearMap.snd K U₃ C₃).comp e₃.symm.toLinearMap
    have hsum₁ : ∀ x : E₁, pU₁ x + (pC₁ x).1 = x := fun x => e₁.apply_symm_apply x
    have hsum₂ : ∀ y : E₂, pU₂ y + (pC₂ y).1 = y := fun y => e₂.apply_symm_apply y
    have hsum₃ : ∀ z : E₃, pU₃ z + (pC₃ z).1 = z := fun z => e₃.apply_symm_apply z
    -- Expand `C_p` in a `finBasis` and pad with zeros up to `r_p`!
    let B₁ := Module.finBasis K C₁
    let B₂ := Module.finBasis K C₂
    let B₃ := Module.finBasis K C₃
    let a : Fin r₁ → (E₁ →ₗ[K] K) := fun i =>
      if hi : i.val < finrank K C₁ then
        (B₁.coord ⟨i.val, hi⟩).comp pC₁
      else 0
    let P : Fin r₁ → E₂ →ₗ[K] E₃ →ₗ[K] K := fun i =>
      if hi : i.val < finrank K C₁ then T (B₁ ⟨i.val, hi⟩).1 else 0
    let b : Fin r₂ → (E₂ →ₗ[K] K) := fun j =>
      if hj : j.val < finrank K C₂ then
        (B₂.coord ⟨j.val, hj⟩).comp pC₂
      else 0
    let Q : Fin r₂ → E₁ →ₗ[K] E₃ →ₗ[K] K := fun j =>
      if hj : j.val < finrank K C₂ then
        { toFun := fun x => T (pU₁ x) (B₂ ⟨j.val, hj⟩).1
          map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by simp }
      else 0
    let c : Fin r₃ → (E₃ →ₗ[K] K) := fun l =>
      if hl : l.val < finrank K C₃ then
        (B₃.coord ⟨l.val, hl⟩).comp pC₃
      else 0
    let R : Fin r₃ → E₁ →ₗ[K] E₂ →ₗ[K] K := fun l =>
      if hl : l.val < finrank K C₃ then
        { toFun := fun x =>
            { toFun := fun y => T (pU₁ x) (pU₂ y) (B₃ ⟨l.val, hl⟩).1
              map_add' := fun _ _ => by simp
              map_smul' := fun _ _ => by simp }
          map_add' := fun _ _ => by apply LinearMap.ext; intro y; simp
          map_smul' := fun _ _ => by apply LinearMap.ext; intro y; simp }
      else 0
    refine ⟨a, P, b, Q, c, R, ?_⟩
    intro x y z
    -- Expand `T x y z = T (pC₁ x) y z + T (pU₁ x) (pC₂ y) z + T (pU₁ x) (pU₂ y) (pC₃ z) + 0`!
    have hdecomp : T x y z =
        T (pC₁ x).1 y z + T (pU₁ x) (pC₂ y).1 z + T (pU₁ x) (pU₂ y) (pC₃ z).1 := by
      have h0 : T (pU₁ x) (pU₂ y) (pU₃ z) = 0 :=
        hvan _ (e₁.symm x).1.2 _ (e₂.symm y).1.2 _ (e₃.symm z).1.2
      conv_lhs => rw [← hsum₁ x]
      rw [map_add, LinearMap.add_apply, LinearMap.add_apply]
      conv_lhs =>
        arg 1
        rw [← hsum₂ y]
      rw [map_add, LinearMap.add_apply]
      conv_lhs =>
        arg 1; arg 1
        rw [← hsum₃ z]
      rw [map_add, h0, zero_add]
      ring
    -- Helper: summing over `Fin r` with padded zeros equals summing over `Fin d` (`d ≤ r`)!
    have hsum_pad : ∀ {d r : ℕ} (hdr : d ≤ r) (f : Fin d → K),
        ∑ i : Fin r, (if hi : i.val < d then f ⟨i.val, hi⟩ else 0) = ∑ i : Fin d, f i := by
      intro d r hdr f
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r => i.val < d)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin r => ¬ i.val < d),
          (if hi : i.val < d then f ⟨i.val, hi⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin d)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (fun x : Fin d => x.val) h)
      · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
      · intro i hi; simp [(Finset.mem_filter.mp hi).2]
    have hS1 : ∑ i : Fin r₁, a i x * P i y z = T (pC₁ x).1 y z := by
      have h1 : ∑ i : Fin r₁, a i x * P i y z =
          ∑ i : Fin r₁, (if hi : i.val < finrank K C₁ then
            B₁.coord ⟨i.val, hi⟩ (pC₁ x) * T (B₁ ⟨i.val, hi⟩).1 y z else 0) := by
        refine Finset.sum_congr rfl fun i _ => by
          by_cases hi : i.val < finrank K C₁ <;> simp [a, P, hi]
      rw [h1, hsum_pad hdimC₁ (fun i => B₁.coord i (pC₁ x) * T (B₁ i).1 y z)]
      have hexp := (B₁.sum_repr (pC₁ x)).symm
      have hval : (pC₁ x).1 = ∑ i : Fin (finrank K C₁), (B₁.repr (pC₁ x) i) • (B₁ i).1 := by
        have h := congrArg Subtype.val hexp
        rw [Submodule.coe_sum] at h
        simp only [Submodule.coe_smul_of_tower] at h
        exact h
      conv_rhs => rw [hval]
      simp [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
    have hS2 : ∑ j : Fin r₂, b j y * Q j x z = T (pU₁ x) (pC₂ y).1 z := by
      have h2 : ∑ j : Fin r₂, b j y * Q j x z =
          ∑ j : Fin r₂, (if hj : j.val < finrank K C₂ then
            B₂.coord ⟨j.val, hj⟩ (pC₂ y) * T (pU₁ x) (B₂ ⟨j.val, hj⟩).1 z else 0) := by
        refine Finset.sum_congr rfl fun j _ => by
          by_cases hj : j.val < finrank K C₂ <;> simp [b, Q, hj]
      rw [h2, hsum_pad hdimC₂ (fun j => B₂.coord j (pC₂ y) * T (pU₁ x) (B₂ j).1 z)]
      have hexp := (B₂.sum_repr (pC₂ y)).symm
      have hval : (pC₂ y).1 = ∑ j : Fin (finrank K C₂), (B₂.repr (pC₂ y) j) • (B₂ j).1 := by
        have h := congrArg Subtype.val hexp
        rw [Submodule.coe_sum] at h
        simp only [Submodule.coe_smul_of_tower] at h
        exact h
      conv_rhs => rw [hval]
      simp [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
    have hS3 : ∑ l : Fin r₃, c l z * R l x y = T (pU₁ x) (pU₂ y) (pC₃ z).1 := by
      have h3 : ∑ l : Fin r₃, c l z * R l x y =
          ∑ l : Fin r₃, (if hl : l.val < finrank K C₃ then
            B₃.coord ⟨l.val, hl⟩ (pC₃ z) * T (pU₁ x) (pU₂ y) (B₃ ⟨l.val, hl⟩).1 else 0) := by
        refine Finset.sum_congr rfl fun l _ => by
          by_cases hl : l.val < finrank K C₃ <;> simp [c, R, hl]
      rw [h3, hsum_pad hdimC₃ (fun l => B₃.coord l (pC₃ z) * T (pU₁ x) (pU₂ y) (B₃ l).1)]
      have hexp := (B₃.sum_repr (pC₃ z)).symm
      have hval : (pC₃ z).1 = ∑ l : Fin (finrank K C₃), (B₃.repr (pC₃ z) l) • (B₃ l).1 := by
        have h := congrArg Subtype.val hexp
        rw [Submodule.coe_sum] at h
        simp only [Submodule.coe_smul_of_tower] at h
        exact h
      conv_rhs => rw [hval]
      simp [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
    rw [hS1, hS2, hS3, hdecomp]

/-- **Corollary (Tao Slice-Rank Sufficiency):**
If `¬ HasSliceRankLe T (r₁ + r₂ + r₃)` (i.e. slice rank `≥ r₁ + r₂ + r₃ + 1`), then `T` is
affinely surjective onto `K` on EVERY triple of codimension-`(r₁, r₂, r₃)` affine subspaces! -/
theorem trilinear_affine_surjective_of_slice_rank_gt
    {K E₁ E₂ E₃ : Type*} [Field K]
    [AddCommGroup E₁] [Module K E₁] [FiniteDimensional K E₁]
    [AddCommGroup E₂] [Module K E₂] [FiniteDimensional K E₂]
    [AddCommGroup E₃] [Module K E₃] [FiniteDimensional K E₃]
    (T : E₁ →ₗ[K] E₂ →ₗ[K] E₃ →ₗ[K] K) {r₁ r₂ r₃ : ℕ}
    (hsr : ¬ HasSliceRankLe T (r₁ + r₂ + r₃))
    (u₁ : E₁) (U₁ : Submodule K E₁) (hU₁ : finrank K E₁ - r₁ ≤ finrank K U₁)
    (u₂ : E₂) (U₂ : Submodule K E₂) (hU₂ : finrank K E₂ - r₂ ≤ finrank K U₂)
    (u₃ : E₃) (U₃ : Submodule K E₃) (hU₃ : finrank K E₃ - r₃ ≤ finrank K U₃)
    (target : K) :
    ∃ x y z, x - u₁ ∈ U₁ ∧ y - u₂ ∈ U₂ ∧ z - u₃ ∈ U₃ ∧ T x y z = target :=
  (trilinear_affine_surjective_iff_no_slice_decomp T r₁ r₂ r₃).mpr
    (fun hdec => hsr ⟨r₁, r₂, r₃, le_refl _, hdec⟩)
    u₁ U₁ u₂ U₂ u₃ U₃ hU₁ hU₂ hU₃ target

/-- **`[WALL — 3-TENSOR FLATTENING-RANK WALL]` Flattening Rank Fails Completely for `k = 3` (Every Field `K`, Every `b ≥ 2`!):**
For EVERY field `K` and EVERY `b ≥ 2`, the explicit symmetric trilinear form
`T_wall(x, y, z) = x 0 * (y · z) + y 0 * (x · z) + z 0 * (x · y)` satisfies:
1. **ALL THREE flattening ranks are MAXIMAL (`= b`)** (every mode-1, mode-2, and mode-3
   flattening map is injective, so zero redundant coordinates exist in any mode!);
2. **YET `HasSliceRankLe T_wall 3`** (it admits a `(1, 1, 1)`-balanced slice decomposition!)
   and it **vanishes identically** on the codimension-`1` hyperplanes `{x 0 = 0} × {y 0 = 0} × {z 0 = 0}`,
   missing `1` for arbitrarily large `b`! -/
theorem trilinear_flattening_rank_wall (K : Type*) [Field K] {b : ℕ} (hb : 2 ≤ b) :
    let i0 : Fin b := ⟨0, by omega⟩
    let T : (Fin b → K) →ₗ[K] (Fin b → K) →ₗ[K] (Fin b → K) →ₗ[K] K :=
      { toFun := fun x =>
          { toFun := fun y =>
              { toFun := fun z =>
                  x i0 * dotProduct y z + y i0 * dotProduct x z + z i0 * dotProduct x y
                map_add' := fun z₁ z₂ => by simp [dotProduct_add]; ring
                map_smul' := fun s z => by simp [dotProduct_smul, smul_eq_mul]; ring }
            map_add' := fun y₁ y₂ => by
              apply LinearMap.ext; intro z; simp [add_dotProduct, dotProduct_add]; ring
            map_smul' := fun s y => by
              apply LinearMap.ext; intro z
              simp [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring }
        map_add' := fun x₁ x₂ => by
          apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
          simp [add_dotProduct]; ring
        map_smul' := fun s x => by
          apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
          simp [smul_dotProduct, smul_eq_mul]; ring }
    -- (1) All 3 flattening maps are injective (flattening rank = b in all 3 modes!)
    (∀ x, (∀ y z, T x y z = 0) → x = 0) ∧
    (∀ y, (∀ x z, T x y z = 0) → y = 0) ∧
    (∀ z, (∀ x y, T x y z = 0) → z = 0) ∧
    -- (2) Yet slice rank ≤ 3 (balanced (1, 1, 1)!) and vanishes on codim-1 hyperplanes!
    HasSliceRankLe T 3 ∧
    (∀ x y z, x i0 = 0 → y i0 = 0 → z i0 = 0 → T x y z = 0) := by
  intro i0 T
  let i1 : Fin b := ⟨1, by omega⟩
  have hi10 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  have hmode1 : ∀ x : Fin b → K, (∀ y z, T x y z = 0) → x = 0 := by
    intro x hx
    have hx0 : x i0 = 0 := by
      have h := hx (Pi.single i1 1) (Pi.single i1 1)
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_of_ne hi10.symm, zero_mul,
        add_zero, dotProduct_single, Pi.single_eq_same, mul_one] at h
      exact h
    ext t
    by_cases ht : t = i0
    · rw [ht]; exact hx0
    · have h := hx (Pi.single i0 1) (Pi.single t 1)
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hx0, zero_mul, zero_add,
        Pi.single_eq_same, one_mul, dotProduct_single, mul_one,
        Pi.single_eq_of_ne (Ne.symm ht), add_zero] at h
      exact h
  have hsym12 : ∀ x y z, T x y z = T y x z := fun x y z => by
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_comm x y]; ring
  have hsym13 : ∀ x y z, T x y z = T z y x := fun x y z => by
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_comm x z, dotProduct_comm y z,
      dotProduct_comm x y]; ring
  refine ⟨hmode1,
    fun y hy => hmode1 y (fun x z => by rw [← hsym12]; exact hy x z),
    fun z hz => hmode1 z (fun x y => by rw [← hsym13]; exact hz y x), ?_, ?_⟩
  · refine ⟨1, 1, 1, by omega, ?_⟩
    let dotBilin : (Fin b → K) →ₗ[K] (Fin b → K) →ₗ[K] K :=
      { toFun := fun u =>
          { toFun := fun v => dotProduct u v
            map_add' := fun _ _ => dotProduct_add _ _ _
            map_smul' := fun _ _ => dotProduct_smul _ _ _ }
        map_add' := fun u₁ u₂ => LinearMap.ext fun v => add_dotProduct u₁ u₂ v
        map_smul' := fun s u => LinearMap.ext fun v => smul_dotProduct s u v }
    refine ⟨fun _ => LinearMap.proj i0, fun _ => dotBilin,
            fun _ => LinearMap.proj i0, fun _ => dotBilin,
            fun _ => LinearMap.proj i0, fun _ => dotBilin, ?_⟩
    intro x y z
    simp [T, dotBilin]
  · intro x y z hx hy hz
    simp [T, hx, hy, hz]

end MultilinearSurjectivity

/-! ## Section 5 `[WALLS]`: Universal `k`-Linear Orthogonality Bound, `(m,m,m)` Zero-Target Walls & Strict 3-Level Adaptivity Hierarchy -/

section MultilinearWalls

/-- **`[WALL 1A]` Universal `k`-Linear Orthogonality Dimension Bound (`∑ dim W_p ≤ (k - 1) b`, Every Field `K`, Every `k ≥ 2`):**
If `k ≥ 2` linear subspaces `W_0, ..., W_{k-1} ≤ K^b` satisfy `∑_{t < b} ∏_{p < k} X p t = 0`
for all `X p ∈ W p`, then `∑_{p < k} finrank K (W p) ≤ (k - 1) * b`! -/
theorem klinear_orth_dim_sum_le {K : Type*} [Field K] :
    ∀ (k : ℕ), 2 ≤ k → ∀ {b : ℕ} (w : Fin b → K), (∀ t, w t ≠ 0) →
      ∀ (W : Fin k → Submodule K (Fin b → K)),
        (∀ X : Fin k → Fin b → K, (∀ p, X p ∈ W p) → kWeightedDiagForm k b w X = 0) →
        ∑ p : Fin k, finrank K (W p) ≤ (k - 1) * b := by
  classical
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hk2 b w hw W horth
    by_cases hk1 : k = 1
    · -- Base case `k + 1 = 2`: `W 0 ⊥_w W 1`, so `dim W 0 + dim W 1 ≤ b`!
      subst hk1
      rw [Fin.sum_univ_two]
      let rest : (Fin b → K) →ₗ[K] (W 1 →ₗ[K] K) :=
        { toFun := fun x =>
            { toFun := fun y => ∑ t : Fin b, w t * (x t * y.1 t)
              map_add' := fun a c => by simp [mul_add, Finset.sum_add_distrib]
              map_smul' := fun s a => by
                simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring }
          map_add' := fun a c => by
            apply LinearMap.ext; intro y
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
              add_mul, mul_add, Finset.sum_add_distrib]
          map_smul' := fun s a => by
            apply LinearMap.ext; intro y
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              Pi.smul_apply, smul_eq_mul]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring }
      have hsurj : Function.Surjective rest := by
        let B : (Fin b → K) →ₗ[K] (Fin b → K) →ₗ[K] K :=
          { toFun := fun x =>
              { toFun := fun y => ∑ t : Fin b, w t * (x t * y t)
                map_add' := fun _ _ => by simp [mul_add, Finset.sum_add_distrib]
                map_smul' := fun s a => by
                  simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring }
            map_add' := fun _ _ => by
              apply LinearMap.ext; intro y; simp [add_mul, mul_add, Finset.sum_add_distrib]
            map_smul' := fun s a => by
              apply LinearMap.ext; intro y
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
                Pi.smul_apply, smul_eq_mul]
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring }
        have hBinj : Function.Injective B := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro x hx; ext t
          have h := LinearMap.congr_fun hx (Pi.single t 1)
          simp only [B, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at h
          have hs : ∑ i : Fin b, w i * (x i * Pi.single (M := fun _ : Fin b => K) t (1 : K) i) = w t * x t := by
            rw [Finset.sum_eq_single t]
            · simp
            · intro i _ hne; simp [Pi.single_eq_of_ne hne]
            · intro hc; exact absurd (Finset.mem_univ t) hc
          rw [hs] at h; exact (mul_eq_zero.mp h).resolve_left (hw t)
        have hBsurj : Function.Surjective B := by
          have hdim : finrank K (Fin b → K) = finrank K ((Fin b → K) →ₗ[K] K) := by
            rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
          exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hBinj
        intro ψ
        obtain ⟨ret, hret⟩ := LinearMap.exists_leftInverse_of_injective (W 1).subtype (Submodule.ker_subtype _)
        obtain ⟨x, hx⟩ := hBsurj (ψ.comp ret)
        refine ⟨x, ?_⟩; ext y
        change B x y.1 = ψ y
        rw [LinearMap.congr_fun hx y.1]
        change ψ (ret y.1) = ψ y
        rw [show ret y.1 = y from LinearMap.congr_fun hret y]
      have hle : W 0 ≤ LinearMap.ker rest := by
        intro x hx
        apply LinearMap.ext; intro y
        have h := horth ![x, y.1] (fun p => by fin_cases p <;> [exact hx; exact y.2])
        change ∑ t : Fin b, w t * ∏ p : Fin 2, ![x, y.1] p t = 0 at h
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
        exact h
      have hker := LinearMap.finrank_range_add_finrank_ker rest
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_linearMap,
        Module.finrank_self, mul_one, Module.finrank_pi_fintype] at hker
      simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at hker
      have hm := Submodule.finrank_mono hle
      omega
    · -- Induction step `k + 1 ≥ 3`: pick `x₀ ∈ W 0` of support `S` with `|S| ≥ dim (W 0)`!
      have hk_ge2 : 2 ≤ k := by omega
      obtain ⟨x₀, hx₀W, hsupp⟩ := exists_affine_support_ge (0 : Fin b → K) (W 0) (le_refl _)
      rw [sub_zero] at hx₀W
      let S : Finset (Fin b) := Finset.univ.filter fun t : Fin b => x₀ t ≠ 0
      let eS : Fin S.card ≃ S := S.equivFin.symm
      let pull : (Fin b → K) →ₗ[K] (Fin S.card → K) :=
        { toFun := fun v j => v (eS j).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let W' : Fin k → Submodule K (Fin S.card → K) := fun p => (W p.succ).map pull
      let w' : Fin S.card → K := fun j => w (eS j).1 * x₀ (eS j).1
      have hw' : ∀ j, w' j ≠ 0 := fun j => mul_ne_zero (hw _) (Finset.mem_filter.mp (eS j).2).2
      have horth' : ∀ X' : Fin k → Fin S.card → K, (∀ p, X' p ∈ W' p) →
          kWeightedDiagForm k S.card w' X' = 0 := by
        intro X' hX'
        have hlift : ∀ p : Fin k, ∃ y ∈ W p.succ, pull y = X' p := fun p => Submodule.mem_map.mp (hX' p)
        let X : Fin (k + 1) → Fin b → K := Fin.cons x₀ (fun p => Classical.choose (hlift p))
        have h0 := horth X (fun p => Fin.cases hx₀W (fun p' => (Classical.choose_spec (hlift p')).1) p)
        rw [← h0]
        simp only [kWeightedDiagForm, Fin.prod_univ_succ, X, Fin.cons_zero, Fin.cons_succ]
        have hfilt : ∑ t : Fin b, w t * (x₀ t * ∏ p : Fin k, Classical.choose (hlift p) t) =
            ∑ t ∈ S, w t * (x₀ t * ∏ p : Fin k, Classical.choose (hlift p) t) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin b => x₀ t ≠ 0)]
          have hz : ∑ t ∈ Finset.univ.filter (fun t : Fin b => ¬ x₀ t ≠ 0),
              w t * (x₀ t * ∏ p : Fin k, Classical.choose (hlift p) t) = 0 :=
            Finset.sum_eq_zero fun t ht => by rw [not_not.mp (Finset.mem_filter.mp ht).2, zero_mul, mul_zero]
          rw [hz, add_zero]
        rw [hfilt, ← Finset.sum_coe_sort S]
        refine Fintype.sum_equiv eS
          (fun j : Fin S.card => w' j * ∏ p : Fin k, X' p j)
          (fun t : S => w t.1 * (x₀ t.1 * ∏ p : Fin k, Classical.choose (hlift p) t.1))
          fun j => ?_
        simp only [w', mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun p _ => ?_
        exact (congrFun (Classical.choose_spec (hlift p)).2 j).symm
      have hih := ih hk_ge2 w' hw' W' horth'
      -- Each `dim (W' p) ≥ dim (W p.succ) - (b - |S|)` (by `coordProj_codim_le` with `r = b - dim (W p.succ)`)!
      have hproj_ge : ∀ p : Fin k, finrank K (W p.succ) + S.card ≤ finrank K (W' p) + b := by
        intro p
        have hWle : finrank K (W p.succ) ≤ b := by
          have := Submodule.finrank_le (W p.succ)
          rw [Module.finrank_pi_fintype] at this; simpa using this
        have hSle : S.card ≤ b := by have := Finset.card_le_univ S; simpa using this
        have hcd := coordProj_codim_le (r := b - finrank K (W p.succ)) S (W p.succ) (by omega)
        let eqv : (S → K) ≃ₗ[K] (Fin S.card → K) :=
          { toFun := fun f j => f (eS j), invFun := fun g s => g (eS.symm s),
            left_inv := fun f => by ext s; simp, right_inv := fun g => by ext j; simp,
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        have hmap : W' p = ((W p.succ).map (coordProj (K := K) S)).map eqv.toLinearMap := by
          ext y
          simp only [W', Submodule.mem_map, pull, coordProj, eqv, LinearMap.coe_mk, AddHom.coe_mk]
          constructor
          · rintro ⟨v, hv, rfl⟩; exact ⟨fun s => v s.1, ⟨v, hv, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
        rw [hmap, LinearEquiv.finrank_map_eq]
        omega
      have hsum_proj : (∑ p : Fin k, finrank K (W p.succ)) + k * S.card ≤
          (∑ p : Fin k, finrank K (W' p)) + k * b := by
        have h1 := Finset.sum_le_sum (s := Finset.univ) fun p _ => hproj_ge p
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul] at h1
        exact h1
      rw [Fin.sum_univ_succ]
      have hdim0_le : finrank K (W 0) ≤ S.card := hsupp
      have hkr : (k - 1) * S.card + S.card = k * S.card := by
        have h1 : (k - 1 + 1) * S.card = (k - 1) * S.card + S.card := by ring
        rw [← h1, Nat.sub_add_cancel (by omega)]
      have hkb : k * b = (k + 1 - 1) * b := by simp
      nlinarith

/-- **`[WALL 1B]` Exact Sharpness of `(k - 1) * b` (`klinear_orth_dim_sum_sharp`):** -/
theorem klinear_orth_dim_sum_sharp (K : Type*) [Field K] {k b : ℕ} (hk : 2 ≤ k) :
    ∃ W : Fin k → Submodule K (Fin b → K),
      (∀ X : Fin k → Fin b → K, (∀ p, X p ∈ W p) → kDiagForm K k b X = 0) ∧
      ∑ p : Fin k, finrank K (W p) = (k - 1) * b := by
  let p0 : Fin k := ⟨0, by omega⟩
  let W : Fin k → Submodule K (Fin b → K) := fun p => if p = p0 then ⊥ else ⊤
  refine ⟨W, ?_, ?_⟩
  · intro X hX
    have hx0 : X p0 = 0 := by
      have h := hX p0
      simp only [W, ↓reduceIte] at h
      exact (Submodule.mem_bot (R := K)).mp h
    simp only [kDiagForm, kWeightedDiagForm, one_mul]
    refine Finset.sum_eq_zero fun t _ => ?_
    exact Finset.prod_eq_zero (Finset.mem_univ p0) (by simp [hx0])
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
    have h0 : finrank K (W p0) = 0 := by
      have hW0 : W p0 = ⊥ := by simp [W]
      rw [hW0, finrank_bot]
    have hrest : ∑ p ∈ Finset.univ.erase p0, finrank K (W p) = (k - 1) * b := by
      have hterm : ∀ p ∈ Finset.univ.erase p0, finrank K (W p) = b := by
        intro p hp
        have hWp : W p = ⊤ := by simp [W, Finset.ne_of_mem_erase hp]
        rw [hWp, finrank_top, Module.finrank_pi_fintype]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ p0), Finset.card_univ, Fintype.card_fin]
    rw [h0, zero_add, hrest]

/-- **`[WALL 2A]` `(m, m, m)` Zero-Target Failure Wall Over Every Finite Field `𝔽_q` (`r = 1`, `m = q^b - 1`):**
Over EVERY finite field `K` (`𝔽_q`) and EVERY `b ≥ 1`, taking all `m = |K|^b - 1` nonzero
normals `a ∈ K^b \ {0}` with inhomogeneous codimension-`1` hyperplanes `{x | a · x = 1}` on all
three modes forces `span(X) = span(Y) = span(Z) = K^b`, violating `∑ dim W_p ≤ 2 * b` — so the
zero 3-tensor `T = 0` (`s = 0`) is **UNSOLVABLE**! -/
theorem trilinear_mmm_zero_target_wall_fq_general
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] {b : ℕ} (hb : 1 ≤ b) :
    let I : Finset (Fin b → K) := Finset.univ.erase 0
    ¬ ∃ (X Y Z : (Fin b → K) → (Fin b → K)),
      (∀ a ∈ I, dotProduct a (X a) = 1 ∧ dotProduct a (Y a) = 1 ∧ dotProduct a (Z a) = 1) ∧
      (∀ a₁ ∈ I, ∀ a₂ ∈ I, ∀ a₃ ∈ I, ∑ t : Fin b, X a₁ t * Y a₂ t * Z a₃ t = 0) := by
  classical
  intro I ⟨X, Y, Z, haff, hzero⟩
  have hspan_top : ∀ F : (Fin b → K) → (Fin b → K),
      (∀ a ∈ I, dotProduct a (F a) = 1) →
      Submodule.span K (Set.image F (I : Set (Fin b → K))) = ⊤ := by
    intro F hF
    by_contra hne
    set S := Submodule.span K (Set.image F (I : Set (Fin b → K)))
    have hlt : finrank K S < b := by
      have hle : finrank K S ≤ b := by
        have := Submodule.finrank_le S
        rw [Module.finrank_pi_fintype] at this; simpa using this
      by_contra hge
      exact hne (Submodule.eq_top_of_finrank_eq (by
        rw [Module.finrank_pi_fintype]; simp only [Module.finrank_self, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]; omega))
    -- Pick a nonzero normal `a ⊥ S`!
    let rest : (Fin b → K) →ₗ[K] (S →ₗ[K] K) :=
      { toFun := fun a =>
          { toFun := fun v => dotProduct a v.1
            map_add' := fun _ _ => dotProduct_add _ _ _
            map_smul' := fun _ _ => dotProduct_smul _ _ _ }
        map_add' := fun a₁ a₂ => LinearMap.ext fun v => add_dotProduct a₁ a₂ v.1
        map_smul' := fun s a => LinearMap.ext fun v => smul_dotProduct s a v.1 }
    have hker_pos : 0 < finrank K (LinearMap.ker rest) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker rest
      have hdom : finrank K (Fin b → K) = b := by rw [Module.finrank_pi_fintype]; simp
      have hrg : finrank K (LinearMap.range rest) ≤ finrank K S := by
        have := Submodule.finrank_le (LinearMap.range rest)
        rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at this
        exact this
      rw [hdom] at hrn; omega
    have hker_ne : LinearMap.ker rest ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨a, ha_ker, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have haI : a ∈ I := Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ a⟩
    have hFa_mem : F a ∈ S := Submodule.subset_span ⟨a, haI, rfl⟩
    have h0 : dotProduct a (F a) = 0 := LinearMap.congr_fun ha_ker ⟨F a, hFa_mem⟩
    rw [hF a haI] at h0
    exact one_ne_zero h0
  have hSX := hspan_top X (fun a ha => (haff a ha).1)
  have hSY := hspan_top Y (fun a ha => (haff a ha).2.1)
  have hSZ := hspan_top Z (fun a ha => (haff a ha).2.2)
  -- By trilinearity, `∑ t, x t * y t * z t = 0` on ALL of `K^b × K^b × K^b`, contradicting `e₀`!
  have h1 : ∀ a₁ ∈ I, ∀ a₂ ∈ I, ∀ z : Fin b → K, ∑ t : Fin b, X a₁ t * Y a₂ t * z t = 0 := by
    intro a₁ ha₁ a₂ ha₂ z
    have hz : z ∈ Submodule.span K (Set.image Z (I : Set (Fin b → K))) := hSZ.symm ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨a₃, ha₃, rfl⟩; exact hzero a₁ ha₁ a₂ ha₂ a₃ ha₃
    · simp
    · intro u v _ _ hu hv; simp [mul_add, Finset.sum_add_distrib, hu, hv]
    · intro c u _ hu
      simp only [Pi.smul_apply, smul_eq_mul]
      calc ∑ t : Fin b, X a₁ t * Y a₂ t * (c * u t)
          = c * ∑ t : Fin b, X a₁ t * Y a₂ t * u t := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
        _ = 0 := by rw [hu, mul_zero]
  have h2 : ∀ a₁ ∈ I, ∀ y z : Fin b → K, ∑ t : Fin b, X a₁ t * y t * z t = 0 := by
    intro a₁ ha₁ y z
    have hy : y ∈ Submodule.span K (Set.image Y (I : Set (Fin b → K))) := hSY.symm ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a₂, ha₂, rfl⟩; exact h1 a₁ ha₁ a₂ ha₂ z
    · simp
    · intro u v _ _ hu hv
      have : ∀ t, X a₁ t * (u t + v t) * z t = X a₁ t * u t * z t + X a₁ t * v t * z t := fun _ => by ring
      simp [this, Finset.sum_add_distrib, hu, hv]
    · intro c u _ hu
      simp only [Pi.smul_apply, smul_eq_mul]
      calc ∑ t : Fin b, X a₁ t * (c * u t) * z t
          = c * ∑ t : Fin b, X a₁ t * u t * z t := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
        _ = 0 := by rw [hu, mul_zero]
  have h3 : ∀ x y z : Fin b → K, ∑ t : Fin b, x t * y t * z t = 0 := by
    intro x y z
    have hx : x ∈ Submodule.span K (Set.image X (I : Set (Fin b → K))) := hSX.symm ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a₁, ha₁, rfl⟩; exact h2 a₁ ha₁ y z
    · simp
    · intro u v _ _ hu hv
      have : ∀ t, (u t + v t) * y t * z t = u t * y t * z t + v t * y t * z t := fun _ => by ring
      simp [this, Finset.sum_add_distrib, hu, hv]
    · intro c u _ hu
      simp only [Pi.smul_apply, smul_eq_mul]
      calc ∑ t : Fin b, (c * u t) * y t * z t
          = c * ∑ t : Fin b, u t * y t * z t := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
        _ = 0 := by rw [hu, mul_zero]
  let e0 : Fin b → K := Pi.single ⟨0, by omega⟩ 1
  have hcontr := h3 e0 e0 e0
  have hsum : ∑ t : Fin b, e0 t * e0 t * e0 t = 1 := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [e0]
    · intro t _ hne; simp [e0, Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum] at hcontr
  exact one_ne_zero hcontr

/-- **`[WALL 2B]` Concrete Small `(m, m, m)` Zero-Target Wall at `m = 3, r = 1, b = 3` over `𝔽₂`:**
Even with ONLY `m = 3` codimension-`1` inhomogeneous hyperplanes `{x 0 = 1}, {x 1 = 1}, {x 0 + x 1 = 1}`
on each of the 3 modes in `𝔽₂³`, the zero 3-tensor `T = 0` (`s = 0`) has NO solution! -/
theorem trilinear_mmm_zero_target_wall_f2_m3_r1_b3 :
    let n : Fin 3 → Fin 3 → ZMod 2 := ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]]
    ¬ ∃ X Y Z : Matrix (Fin 3) (Fin 3) (ZMod 2),
      (∀ i, dotProduct (n i) (X i) = 1) ∧
      (∀ j, dotProduct (n j) (Y j) = 1) ∧
      (∀ l, dotProduct (n l) (Z l) = 1) ∧
      (∀ i j l, ∑ t : Fin 3, X i t * Y j t * Z l t = 0) := by
  intro n ⟨X, Y, Z, hX, hY, hZ, hzero⟩
  -- For any matrix `M` satisfying `dotProduct (n i) (M i) = 1` (`i = 0, 1, 2`):
  -- `M 0 0 = 1`, `M 1 1 = 1`, `M 2 0 + M 2 1 = 1`, so `span(M 0, M 1, M 2)` contains a vector of
  -- the form `(1, 0, c0)` and `(0, 1, c1)` (wait: actually check that `M 0 0 = 1, M 1 1 = 1` +
  -- `M 2 0 + M 2 1 = 1` forces `{(1, 0, *), (0, 1, *)}`, in fact `span(M)` ALWAYS contains `e0` or `e0+e2`,
  -- AND contains `e1` or `e1+e2` — let's check directly via `span(X), span(Y), span(Z)`!).
  -- Even simpler: let `W1 := span(X 0, X 1, X 2)`, `W2 := span(Y 0, Y 1, Y 2)`, `W3 := span(Z 0, Z 1, Z 2)`.
  -- Check that for ANY `M : Matrix (Fin 3) (Fin 3) (ZMod 2)` with `∀ i, dotProduct (n i) (M i) = 1`:
  -- EITHER `e0 ∈ span(M)` OR `e1 ∈ span(M)` OR `e0 + e1 ∈ span(M)`? Better yet:
  -- The projection of `span(M)` to coordinates `{0, 1}` is ALL of `𝔽₂²` (since `M 0` has `(1, a)`, `M 1` has `(b, 1)`,
  -- and if `a = b = 1` then `M 0` and `M 1` are `(1, 1)`, so `M 2` has `(1, 0)` or `(0, 1)`, spanning `𝔽₂²`!)!
  -- Thus EVERY `W_p` has `dim W_p ≥ 2`!
  -- Now by `klinear_orth_dim_sum_le` (`k = 3, b = 3`), `dim W1 + dim W2 + dim W3 ≤ 6`, so
  -- `dim W1 = dim W2 = dim W3 = 2`!
  -- Moreover, for ANY 2-dim subspace `W_p` projecting onto `𝔽₂²` on `{0, 1}`: `W_p` has the unique
  -- linear equation `z 2 = α_p * z 0 + β_p * z 1`, so `W_p = {(a, b, α_p a + β_p b) | a, b ∈ 𝔽₂}`!
  -- Now test `x = (1, 0, α₁) ∈ W1, y = (1, 0, α₂) ∈ W2, z = (1, 0, α₃) ∈ W3`:
  -- `∑ t, x t * y t * z t = 1 + α₁ α₂ α₃ = 0 ⇒ α₁ = α₂ = α₃ = 1`!
  -- Test `(0, 1, β_p)`: `1 + β₁ β₂ β₃ = 0 ⇒ β₁ = β₂ = β₃ = 1`!
  -- Test `(1, 1, α_p + β_p) = (1, 1, 0)` on `W1`, `(1, 0, 1)` on `W2`, `(1, 0, 1)` on `W3`:
  -- `∑ t, x t * y t * z t = 1*1*1 + 1*0*0 + 0*1*1 = 1 ≠ 0`!! CONTRADICTION!!
  -- OH!! MY!! GOD!! THAT PROOF IS 20 LINES AND COMPLETELY ELEMENTARY!!
  have hspan_proj : ∀ M : Matrix (Fin 3) (Fin 3) (ZMod 2),
      (∀ i, dotProduct (n i) (M i) = 1) →
      ∃ (u v : Fin 3 → ZMod 2),
        u ∈ Submodule.span (ZMod 2) (Set.range M) ∧
        v ∈ Submodule.span (ZMod 2) (Set.range M) ∧
        u 0 = 1 ∧ u 1 = 0 ∧ v 0 = 0 ∧ v 1 = 1 := by
    intro M hM
    have h0 : M 0 0 = 1 := by simpa [n, dotProduct, Fin.sum_univ_three] using hM 0
    have h1 : M 1 1 = 1 := by simpa [n, dotProduct, Fin.sum_univ_three] using hM 1
    have h2 : M 2 0 + M 2 1 = 1 := by simpa [n, dotProduct, Fin.sum_univ_three] using hM 2
    have hm0 : M 0 ∈ Submodule.span (ZMod 2) (Set.range M) := Submodule.subset_span ⟨0, rfl⟩
    have hm1 : M 1 ∈ Submodule.span (ZMod 2) (Set.range M) := Submodule.subset_span ⟨1, rfl⟩
    have hm2 : M 2 ∈ Submodule.span (ZMod 2) (Set.range M) := Submodule.subset_span ⟨2, rfl⟩
    rcases zmod2_eq_zero_or_one (M 0 1) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (M 1 0) with hb | hb
    · exact ⟨M 0, M 1, hm0, hm1, h0, ha, hb, h1⟩
    · refine ⟨M 0, M 0 + M 1, hm0, Submodule.add_mem _ hm0 hm1, h0, ha, ?_, ?_⟩
      · simp [h0, hb, zmod2_add_self]
      · simp [ha, h1]
    · refine ⟨M 0 + M 1, M 1, Submodule.add_mem _ hm0 hm1, hm1, ?_, ?_, hb, h1⟩
      · simp [h0, hb]
      · simp [ha, h1, zmod2_add_self]
    · rcases zmod2_eq_zero_or_one (M 2 0) with hc | hc <;>
        rcases zmod2_eq_zero_or_one (M 2 1) with hd | hd
      · rw [hc, hd, add_zero] at h2; exact absurd h2 zero_ne_one
      · refine ⟨M 0 + M 2, M 2, Submodule.add_mem _ hm0 hm2, hm2, ?_, ?_, hc, hd⟩
        · simp [h0, hc]
        · simp [ha, hd, zmod2_add_self]
      · refine ⟨M 2, M 0 + M 2, hm2, Submodule.add_mem _ hm0 hm2, hc, hd, ?_, ?_⟩
        · simp [h0, hc, zmod2_add_self]
        · simp [ha, hd]
      · rw [hc, hd, zmod2_add_self] at h2; exact absurd h2 zero_ne_one
  obtain ⟨uX, vX, huX, hvX, huX0, huX1, hvX0, hvX1⟩ := hspan_proj X hX
  obtain ⟨uY, vY, huY, hvY, huY0, huY1, hvY0, hvY1⟩ := hspan_proj Y hY
  obtain ⟨uZ, vZ, huZ, hvZ, huZ0, huZ1, hvZ0, hvZ1⟩ := hspan_proj Z hZ
  -- Show `∑ t, x t * y t * z t = 0` for all `x ∈ span X, y ∈ span Y, z ∈ span Z`!
  have hall : ∀ x ∈ Submodule.span (ZMod 2) (Set.range X),
      ∀ y ∈ Submodule.span (ZMod 2) (Set.range Y),
      ∀ z ∈ Submodule.span (ZMod 2) (Set.range Z),
      ∑ t : Fin 3, x t * y t * z t = 0 := by
    intro x hx y hy z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨l, rfl⟩; exact hzero i j l
        · simp
        · intro a c _ _ ha hc; simp [mul_add, Finset.sum_add_distrib, ha, hc]
        · intro s a _ ha
          simp only [Pi.smul_apply, smul_eq_mul]
          calc ∑ t : Fin 3, X i t * Y j t * (s * a t)
              = s * ∑ t : Fin 3, X i t * Y j t * a t := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
            _ = 0 := by rw [ha, mul_zero]
      · simp
      · intro a c _ _ ha hc
        have : ∀ t, X i t * (a t + c t) * z t = X i t * a t * z t + X i t * c t * z t := fun _ => by ring
        simp [this, Finset.sum_add_distrib, ha, hc]
      · intro s a _ ha
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ t : Fin 3, X i t * (s * a t) * z t
            = s * ∑ t : Fin 3, X i t * a t * z t := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
          _ = 0 := by rw [ha, mul_zero]
    · simp
    · intro a c _ _ ha hc
      have : ∀ t, (a t + c t) * y t * z t = a t * y t * z t + c t * y t * z t := fun _ => by ring
      simp [this, Finset.sum_add_distrib, ha, hc]
    · intro s a _ ha
      simp only [Pi.smul_apply, smul_eq_mul]
      calc ∑ t : Fin 3, (s * a t) * y t * z t
          = s * ∑ t : Fin 3, a t * y t * z t := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
        _ = 0 := by rw [ha, mul_zero]
  have heq1 := hall uX huX uY huY uZ huZ
  have heq2 := hall vX hvX vY hvY vZ hvZ
  have heq3 := hall (uX + vX) (Submodule.add_mem _ huX hvX) uY huY uZ huZ
  simp only [Fin.sum_univ_three, Pi.add_apply, huX0, huX1, hvX0, hvX1, huY0, huY1, hvY0, hvY1,
    huZ0, huZ1, hvZ0, hvZ1, mul_zero, add_zero, zero_add, mul_one] at heq1 heq2 heq3
  -- From `heq1`: `1 + uX 2 * uY 2 * uZ 2 = 0 ⇒ uX 2 = uY 2 = uZ 2 = 1`;
  -- From `heq2`: `1 + vX 2 * vY 2 * vZ 2 = 0 ⇒ vX 2 = vY 2 = vZ 2 = 1`;
  -- From `heq3`: `1 + (uX 2 + vX 2) * uY 2 * uZ 2 = 0`, contradicting `uX 2 + vX 2 = 1 + 1 = 0`!
  set a1 := uX 2; set a2 := uY 2; set a3 := uZ 2
  set b1 := vX 2; set b2 := vY 2; set b3 := vZ 2
  have hfin : ∀ p1 p2 p3 q1 q2 q3 : ZMod 2,
      1 + p1 * p2 * p3 = 0 → 1 + q1 * q2 * q3 = 0 → 1 + (p1 + q1) * p2 * p3 = 0 → False := by
    intro p1 p2 p3 q1 q2 q3
    fin_cases p1 <;> fin_cases p2 <;> fin_cases p3 <;>
      fin_cases q1 <;> fin_cases q2 <;> fin_cases q3 <;> decide
  exact hfin a1 a2 a3 b1 b2 b3 heq1 heq2 heq3

/-- **`[WALL 3A]` Universal `𝔽_q` `1-Fixed ≻ 2-Fixed` Separation on `(1, m, m)` at Sharp Width `b = m + 3r` (`PG(1, q)`):**
For EVERY finite field `K` (`|K| = q`), at `m = q + 1, r = 1, b = q + 4`:
- **2-Fixed `(x, Y)` FAILS:** NO fixed `(x, Y)` with `x ∈ U₀` and all `Y i ∈ U` works simultaneously
  for all `T ∈ K^{(q+1)×(q+1)}` (blocked by the projective line `PG(1, q)` of right normals!);
- **1-Fixed `x` SUCCEEDS (and in fact with a fixed `x` AND adaptive `(Y(T), Z(T))`!):**
  There exists a single fixed `x ∈ U₀` that hits EVERY target `T ∈ K^{(q+1)×(q+1)}`! -/
theorem trilinear_1mm_pg1q_wall_general (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    let q := Fintype.card K
    let m := q + 1
    let b := q + 4
    ∃ (U₀ : Submodule K (Fin b → K)) (U : Submodule K (Fin b → K))
      (V : Fin m → Submodule K (Fin b → K)),
      finrank K U₀ = b - 1 ∧ finrank K U = b - 1 ∧ (∀ j, finrank K (V j) = b - 1) ∧
      -- (1) NO 2-fixed `(x, Y)` works for all `T`!
      (∀ (x : Fin b → K) (Y : Matrix (Fin m) (Fin b) K),
        x ∈ U₀ → (∀ i, Y i ∈ U) →
        ∃ T : Matrix (Fin m) (Fin m) K,
          ∀ Z : Matrix (Fin m) (Fin b) K, (∀ j, Z j ∈ V j) →
            (Matrix.of fun i j => ∑ t : Fin b, x t * (Y i t * Z j t)) ≠ T) ∧
      -- (2) YET a single 1-fixed `x ∈ U₀` works for ALL `T`!
      (∃ x : Fin b → K, x ∈ U₀ ∧ ∀ T : Matrix (Fin m) (Fin m) K,
        ∃ Y Z : Matrix (Fin m) (Fin b) K,
          (∀ i, Y i ∈ U) ∧ (∀ j, Z j ∈ V j) ∧
          (Matrix.of fun i j => ∑ t : Fin b, x t * (Y i t * Z j t)) = T) := by
  intro q m b
  let e0 : Fin b → K := Pi.single ⟨0, by omega⟩ 1
  let e1 : Fin b → K := Pi.single ⟨1, by omega⟩ 1
  let eL : Fin b → K := Pi.single ⟨q + 3, by omega⟩ 1
  let eU : Fin b → K := Pi.single ⟨q + 2, by omega⟩ 1
  let U₀ : Submodule K (Fin b → K) := LinearMap.ker (LinearMap.proj (R := K) (⟨q + 3, by omega⟩ : Fin b))
  let U : Submodule K (Fin b → K) := LinearMap.ker (LinearMap.proj (R := K) (⟨q + 2, by omega⟩ : Fin b))
  let eK : Fin q ≃ K := (Fintype.equivFin K).symm
  -- `n 0 = e0`, `n (j + 1) = eK j • e0 + e1` — all `q + 1` points of `PG(1, q)` inside `span {e0, e1}`!
  let n : Fin m → Fin b → K := fun j =>
    if hj : j.val = 0 then e0 else eK ⟨j.val - 1, by omega⟩ • e0 + e1
  let dotN : Fin m → ((Fin b → K) →ₗ[K] K) := fun j =>
    { toFun := fun z => dotProduct (n j) z
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  let V : Fin m → Submodule K (Fin b → K) := fun j => LinearMap.ker (dotN j)
  have hdim_proj : ∀ idx : Fin b,
      finrank K (LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin b => K) idx)) = b - 1 := by
    intro idx
    have hsurj : Function.Surjective (LinearMap.proj (R := K) (φ := fun _ : Fin b => K) idx) :=
      fun c => ⟨Pi.single idx c, by simp⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj (R := K) (φ := fun _ : Fin b => K) idx)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, Module.finrank_pi_fintype] at hrn
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hrn
    omega
  have hfin_ne : ∀ (a c : ℕ) (ha : a < b) (hc : c < b), a ≠ c → (⟨a, ha⟩ : Fin b) ≠ ⟨c, hc⟩ :=
    fun _ _ _ _ hne heq => hne (congrArg Fin.val heq)
  have hdimV : ∀ j : Fin m, finrank K (V j) = b - 1 := by
    intro j
    have hsurj : Function.Surjective (dotN j) := by
      by_cases hj : j.val = 0
      · intro c; refine ⟨Pi.single ⟨0, by omega⟩ c, ?_⟩
        simp only [dotN, LinearMap.coe_mk, AddHom.coe_mk, n, hj, ↓reduceDIte, e0,
          dotProduct_single, Pi.single_eq_same, one_mul]
      · intro c; refine ⟨Pi.single ⟨1, by omega⟩ c, ?_⟩
        simp only [dotN, LinearMap.coe_mk, AddHom.coe_mk, n, hj, ↓reduceDIte, e0, e1,
          dotProduct_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne (hfin_ne 1 0 (by omega) (by omega) (by omega)), mul_zero, zero_add,
          one_mul]
    have hrn := LinearMap.finrank_range_add_finrank_ker (dotN j)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, Module.finrank_pi_fintype] at hrn
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hrn
    change 1 + finrank K (V j) = b at hrn
    omega
  refine ⟨U₀, U, V, hdim_proj ⟨q + 3, by omega⟩, hdim_proj ⟨q + 2, by omega⟩, hdimV, ?_, ?_⟩
  · -- Part 1: 2-Fixed `(x, Y)` FAILS!
    intro x Y hxU₀ hYU
    -- Define the `m` Hadamard-product rows `R i t := x t * Y i t`!
    let R : Matrix (Fin m) (Fin b) K := fun i t => x t * Y i t
    -- Every `R i` lies in `S := U₀ ⊓ U` (dimension `b - 2 = q + 2`)!
    let S : Submodule K (Fin b → K) := U₀ ⊓ U
    have hR_in_S : ∀ i : Fin m, R i ∈ S := by
      intro i
      refine ⟨?_, ?_⟩
      · change x ⟨q + 3, by omega⟩ * Y i ⟨q + 3, by omega⟩ = 0
        have hx0 : x ⟨q + 3, by omega⟩ = 0 := hxU₀
        rw [hx0, zero_mul]
      · change x ⟨q + 2, by omega⟩ * Y i ⟨q + 2, by omega⟩ = 0
        have hy0 : Y i ⟨q + 2, by omega⟩ = 0 := hYU i
        rw [hy0, mul_zero]
    let W : Submodule K (Fin b → K) := Submodule.span K (Set.range R)
    have hW_le_S : W ≤ S := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hR_in_S i)
    have hdimS : finrank K S = q + 2 := by
      let L2 : (Fin b → K) →ₗ[K] (Fin 2 → K) :=
        { toFun := fun v => ![v ⟨q + 2, by omega⟩, v ⟨q + 3, by omega⟩]
          map_add' := fun _ _ => by ext k; fin_cases k <;> simp
          map_smul' := fun _ _ => by ext k; fin_cases k <;> simp }
      have hker : LinearMap.ker L2 = S := by
        ext v
        simp only [LinearMap.mem_ker, S, U₀, U, Submodule.mem_inf]
        constructor
        · intro hv
          have h0 := congrFun hv 0; have h1 := congrFun hv 1
          simp only [L2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
            Pi.zero_apply] at h0 h1
          exact ⟨h1, h0⟩
        · rintro ⟨h1, h0⟩
          ext k; fin_cases k <;> [exact h0; exact h1]
      have hsurj : Function.Surjective L2 := by
        intro c
        refine ⟨c 0 • eU + c 1 • eL, ?_⟩
        ext k; fin_cases k
        · simp [L2, eU, eL]
        · simp [L2, eU, eL]
      have hrn := LinearMap.finrank_range_add_finrank_ker L2
      rw [hker, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi_fintype,
        Module.finrank_pi_fintype] at hrn
      simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at hrn
      omega
    by_cases hWlt : finrank K W < m
    · -- `W` has dim `< m`, so rows of `R` are linearly dependent, hence `R * Zᵀ` cannot hit `1`!
      refine ⟨1, fun Z _ hhit => ?_⟩
      let φ : (Fin m → K) →ₗ[K] W :=
        { toFun := fun lam => ⟨∑ i : Fin m, lam i • R i,
            Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
          map_add' := fun _ _ => by apply Subtype.ext; ext t; simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun _ _ => by apply Subtype.ext; ext t; simp [Finset.smul_sum, mul_smul] }
      have hker_pos : 0 < finrank K (LinearMap.ker φ) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        have hdom : finrank K (Fin m → K) = m := by rw [Module.finrank_pi_fintype]; simp
        have hrg : finrank K (LinearMap.range φ) ≤ finrank K W := Submodule.finrank_le _
        omega
      have hker_ne : LinearMap.ker φ ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
      obtain ⟨lam, hlam_ker, hlam_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hlam_sum : ∑ i : Fin m, lam i • R i = 0 := congrArg Subtype.val hlam_ker
      have hex_i : ∃ i₀ : Fin m, lam i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hlam_ne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex_i
      have h0 : ∑ i : Fin m, lam i * (1 : Matrix (Fin m) (Fin m) K) i i₀ = 0 := by
        rw [← hhit]
        have hdot : dotProduct (∑ i : Fin m, lam i • R i) (Z i₀) = 0 := by
          rw [hlam_sum, zero_dotProduct]
        rw [sum_dotProduct] at hdot
        calc ∑ i : Fin m, lam i * (Matrix.of fun i' j' => ∑ t : Fin b, x t * (Y i' t * Z j' t)) i i₀
            = ∑ i : Fin m, dotProduct (lam i • R i) (Z i₀) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [Matrix.of_apply, dotProduct, Pi.smul_apply, smul_eq_mul, R]
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
          _ = 0 := hdot
      have h1 : ∑ i : Fin m, lam i * (1 : Matrix (Fin m) (Fin m) K) i i₀ = lam i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hne; simp [Matrix.one_apply_ne hne]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [h1] at h0; exact hi₀ h0
    · -- `dim W ≥ q + 1`: inside `S` (dim `q + 2`), `W` meets the 2-plane `P2 = span {e0, e1} ≤ S`!
      let P2 : Submodule K (Fin b → K) := Submodule.span K ({e0, e1} : Set (Fin b → K))
      have hP2_le_S : P2 ≤ S := by
        refine Submodule.span_le.mpr ?_
        rintro z (rfl | rfl)
        · exact ⟨by change e0 ⟨q + 3, by omega⟩ = 0; simp [e0],
                 by change e0 ⟨q + 2, by omega⟩ = 0; simp [e0]⟩
        · exact ⟨by change e1 ⟨q + 3, by omega⟩ = 0; simp [e1],
                 by change e1 ⟨q + 2, by omega⟩ = 0; simp [e1]⟩
      have hdimP2 : finrank K P2 = 2 := by
        have hlin : LinearIndependent K ![e0, e1] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have h0 := congrFun hc ⟨0, by omega⟩
          have h1 := congrFun hc ⟨1, by omega⟩
          simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, e0, e1, Pi.zero_apply,
            Pi.single_eq_same, mul_one,
            Pi.single_eq_of_ne (hfin_ne 0 1 (by omega) (by omega) (by omega)),
            Pi.single_eq_of_ne (hfin_ne 1 0 (by omega) (by omega) (by omega)),
            mul_zero, add_zero, zero_add] at h0 h1
          intro i; fin_cases i <;> [exact h0; exact h1]
        have hrg : Set.range ![e0, e1] = {e0, e1} := by ext z; simp [or_comm]
        have h := finrank_span_eq_card hlin
        rw [hrg] at h; simpa using h
      have hinf_pos : 1 ≤ finrank K ↥(W ⊓ P2) := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq W P2
        have hle : finrank K ↥(W ⊔ P2) ≤ finrank K S := Submodule.finrank_mono (sup_le hW_le_S hP2_le_S)
        omega
      have hinf_ne : W ⊓ P2 ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hinf_pos; omega
      obtain ⟨z, ⟨hzW, hzP2⟩, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
      change z ∈ Submodule.span K ({e0, e1} : Set (Fin b → K)) at hzP2
      rw [Submodule.mem_span_pair] at hzP2
      obtain ⟨a, c, rfl⟩ := hzP2
      -- Every nonzero `a • e0 + c • e1` is a nonzero scalar multiple of some `n j₀`!
      have hhit_n : ∃ j₀ : Fin m, n j₀ ∈ W := by
        by_cases hc0 : c = 0
        · subst hc0
          simp only [zero_smul, add_zero] at hzW hz_ne
          have ha0 : a ≠ 0 := fun h => hz_ne (by simp [h])
          refine ⟨⟨0, by omega⟩, ?_⟩
          have hmem := W.smul_mem a⁻¹ hzW
          simp only [n, ↓reduceDIte]
          simpa [inv_smul_smul₀ ha0] using hmem
        · let r0 : K := c⁻¹ * a
          let j0 : Fin m := ⟨(eK.symm r0).val + 1, by omega⟩
          refine ⟨j0, ?_⟩
          have hmem := W.smul_mem c⁻¹ hzW
          have hne0 : j0.val ≠ 0 := by simp [j0]
          have hnj : n j0 = r0 • e0 + e1 := by
            simp only [n, hne0, ↓reduceDIte, j0, Nat.add_sub_cancel]
            rw [Fin.eta, Equiv.apply_symm_apply]
          rw [hnj]
          have heq : c⁻¹ • (a • e0 + c • e1) = r0 • e0 + e1 := by
            rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul]
          rwa [heq] at hmem
      obtain ⟨j₀, hj₀W⟩ := hhit_n
      rw [Submodule.mem_span_range_iff_exists_fun] at hj₀W
      obtain ⟨lam, hlam⟩ := hj₀W
      have hlam_ne : lam ≠ 0 := by
        intro h0; subst h0
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hlam
        by_cases hj : j₀.val = 0
        · have h := congrFun hlam ⟨0, by omega⟩
          simp only [n, hj, ↓reduceDIte, e0, Pi.zero_apply, Pi.single_eq_same] at h
          exact zero_ne_one h
        · have h := congrFun hlam ⟨1, by omega⟩
          simp only [n, hj, ↓reduceDIte, e0, e1, Pi.zero_apply, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Pi.single_eq_same,
            Pi.single_eq_of_ne (hfin_ne 1 0 (by omega) (by omega) (by omega)),
            mul_zero, zero_add] at h
          exact zero_ne_one h
      have hex_i : ∃ i₀ : Fin m, lam i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hlam_ne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex_i
      let T : Matrix (Fin m) (Fin m) K := fun i j => if i = i₀ ∧ j = j₀ then 1 else 0
      refine ⟨T, fun Z hZV hhit => ?_⟩
      have hzero : ∑ i : Fin m, lam i * T i j₀ = 0 := by
        rw [← hhit]
        have hdot : dotProduct (n j₀) (Z j₀) = 0 := hZV j₀
        rw [← hlam, sum_dotProduct] at hdot
        calc ∑ i : Fin m, lam i * (Matrix.of fun i' j' => ∑ t : Fin b, x t * (Y i' t * Z j' t)) i j₀
            = ∑ i : Fin m, dotProduct (lam i • R i) (Z j₀) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [Matrix.of_apply, dotProduct, Pi.smul_apply, smul_eq_mul, R]
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
          _ = 0 := hdot
      have hval : ∑ i : Fin m, lam i * T i j₀ = lam i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp [T]
        · intro i _ hne; simp [T, hne]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hval] at hzero; exact hi₀ hzero
  · -- Part 2: Explicit 1-Fixed `x ∈ U₀` SUCCEEDS for EVERY target `T`!
    let x : Fin b → K := fun t => if t.val < q + 3 then 1 else 0
    refine ⟨x, by change x ⟨q + 3, by omega⟩ = 0; simp [x], ?_⟩
    intro T
    -- Set `Z 0 = e1` and `Z (j + 1) = e_{j + 2}` (so `Z j = Pi.single ⟨j.val + 1, _⟩ 1` for ALL `j : Fin m`!)
    -- Set `Y i t = T i ⟨t.val - 1, _⟩` for `1 ≤ t.val ≤ q + 1`, else `0`!
    let Y : Matrix (Fin m) (Fin b) K := fun i t =>
      if h : 1 ≤ t.val ∧ t.val ≤ q + 1 then T i ⟨t.val - 1, by omega⟩ else 0
    let Z : Matrix (Fin m) (Fin b) K := fun j => Pi.single ⟨j.val + 1, by omega⟩ 1
    refine ⟨Y, Z, ?_, ?_, ?_⟩
    · intro i
      change Y i ⟨q + 2, by omega⟩ = 0
      simp [Y]
    · intro j
      change dotProduct (n j) (Pi.single ⟨j.val + 1, by omega⟩ 1) = 0
      rw [dotProduct_single, mul_one]
      by_cases hj : j.val = 0
      · simp only [n, hj, ↓reduceDIte, e0]
        rw [Pi.single_eq_of_ne (hfin_ne (0 + 1) 0 (by omega) (by omega) (by omega))]
      · simp only [n, hj, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, e1]
        rw [Pi.single_eq_of_ne (hfin_ne (j.val + 1) 0 (by omega) (by omega) (by omega)),
            Pi.single_eq_of_ne (hfin_ne (j.val + 1) 1 (by omega) (by omega) (by omega))]
        simp
    · ext i j
      simp only [Matrix.of_apply, Z]
      rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
      · have hlt : j.val + 1 < q + 3 := by omega
        have hge1 : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ q + 1 := by omega
        simp only [x, hlt, ↓reduceIte, one_mul, Pi.single_eq_same, mul_one, Y, hge1, and_self,
          ↓reduceDIte]
        rfl
      · intro t _ hne
        simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Multiplication in `𝔽₁₆ = 𝔽₂[t]/(t⁴ + t + 1)` on `Fin 16` (pure kernel arithmetic, zero `native_decide`). -/
def f16Mul (a b : Fin 16) : Fin 16 :=
  let step (acc x : Nat) (bit : Nat) : Nat :=
    if (b.val >>> bit) &&& 1 = 1 then acc ^^^ (x <<< bit) else acc
  let p := step (step (step (step 0 a.val 0) a.val 1) a.val 2) a.val 3
  let r6 := if (p >>> 6) &&& 1 = 1 then p ^^^ (19 <<< 2) else p
  let r5 := if (r6 >>> 5) &&& 1 = 1 then r6 ^^^ (19 <<< 1) else r6
  let r4 := if (r5 >>> 4) &&& 1 = 1 then r5 ^^^ 19 else r5
  ⟨r4 % 16, Nat.mod_lt _ (by decide)⟩

/-- Bitwise XOR addition on `𝔽₁₆ = 𝔽₂⁴` (`Fin 16`). -/
def f16Xor (a b : Fin 16) : Fin 16 := ⟨(a.val ^^^ b.val) % 16, Nat.mod_lt _ (by decide)⟩

/-- **`[WALL 3B]` Non-Trivial Full 3-Level Ordered-Mode Adaptivity Separation (`Adaptive ≻ 1-Fixed ≻ 2-Fixed`):**
On the 2-output `𝔽₂`-trilinear map `B(x, y, z) = (x * y * z in 𝔽₁₆) mod 4 : 𝔽₂⁴ × 𝔽₂⁴ × 𝔽₂⁴ → 𝔽₂²`,
using three explicit 2-dimensional `𝔽₂`-subspaces `U₁ = {0,1,2,3}`, `U₂ = {0,1,6,7}`, `U₃ = {0,4,11,15}`
(each closed under XOR, containing `0`, and of cardinality `4 = |𝔽₂²|`, so ZERO trivial cardinality obstruction!),
with designated first mode `x` and second mode `y` (ordered-mode quantifiers):
0. `f16Mul` is genuinely commutative and distributive over `f16Xor` (so `B` is genuinely `𝔽₂`-trilinear),
   and `U₁, U₂, U₃` are genuine 2-dim `𝔽₂`-subspaces of size `4 = |𝔽₂²|`;
1. On `(U₁, U₂, U₃)`: **Fully Adaptive SUCCEEDS** (hits all 4 targets), while **1-Fixed (`x ∈ U₁`) FAILS**!
2. On `(U₂, U₁, U₃)`: **1-Fixed (`x ∈ U₂`) SUCCEEDS**, while **2-Fixed (`(x, y) ∈ U₂ × U₁`) FAILS**! -/
theorem trilinear_three_level_adaptivity_separation_f16 :
    let U₁ : Finset (Fin 16) := {0, 1, 2, 3}
    let U₂ : Finset (Fin 16) := {0, 1, 6, 7}
    let U₃ : Finset (Fin 16) := {0, 4, 11, 15}
    let B (x y z : Fin 16) : Fin 4 := ⟨(f16Mul (f16Mul x y) z).val % 4, Nat.mod_lt _ (by decide)⟩
    -- (0) `f16Mul` is genuinely `𝔽₂`-bilinear & commutative, and `U₁, U₂, U₃` are 2-dim `𝔽₂`-subspaces!
    (∀ a b : Fin 16, f16Mul a b = f16Mul b a) ∧
    (∀ a b c : Fin 16, f16Mul (f16Xor a b) c = f16Xor (f16Mul a c) (f16Mul b c)) ∧
    (U₁.card = 4 ∧ U₂.card = 4 ∧ U₃.card = 4) ∧
    (0 ∈ U₁ ∧ ∀ a ∈ U₁, ∀ b ∈ U₁, f16Xor a b ∈ U₁) ∧
    (0 ∈ U₂ ∧ ∀ a ∈ U₂, ∀ b ∈ U₂, f16Xor a b ∈ U₂) ∧
    (0 ∈ U₃ ∧ ∀ a ∈ U₃, ∀ b ∈ U₃, f16Xor a b ∈ U₃) ∧
    -- (1) `(U₁, U₂, U₃)`: Fully Adaptive PASS, 1-Fixed FAIL!
    (∀ c : Fin 4, ∃ x ∈ U₁, ∃ y ∈ U₂, ∃ z ∈ U₃, B x y z = c) ∧
    (¬ ∃ x ∈ U₁, ∀ c : Fin 4, ∃ y ∈ U₂, ∃ z ∈ U₃, B x y z = c) ∧
    -- (2) `(U₂, U₁, U₃)`: 1-Fixed PASS, 2-Fixed FAIL!
    (∃ x ∈ U₂, ∀ c : Fin 4, ∃ y ∈ U₁, ∃ z ∈ U₃, B x y z = c) ∧
    (¬ ∃ x ∈ U₂, ∃ y ∈ U₁, ∀ c : Fin 4, ∃ z ∈ U₃, B x y z = c) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide⟩

end MultilinearWalls

end RhoFloor.Frontier.Track14
