module

public import RhoFloor.Secp256k1
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Int.GCD

/-!
# The `p`-adic Two-Clock Law: Formal-Group Lift & `ℤ/p²ℤ` Phase Obstruction

This module promotes surviving **Sketch 05** (`sketches/05-padic-two-clock-law.md` and
`sketches/padic-eraser-results.md`) into a 100% pure-symbolic Lean 4 formalization explaining
the exact cohomological phase separation between anomalous elliptic curves (`n = p`, one clock)
and prime-order curves with `gcd(p, n) = 1` (two clocks, including Bitcoin's `secp256k1`):

$$\operatorname{Ext}^1(\mathbb{Z}/n\mathbb{Z},\, \mathbb{Z}/p^r\mathbb{Z}) \cong
  \mathbb{Z}/\gcd(p^r, n)\mathbb{Z} =
  \begin{cases}
    \mathbb{Z}/p\mathbb{Z} \ne 0 & \text{if } n = p \text{ (one clock: Smart's attack linearizes!)}, \\
    0 & \text{if } \gcd(p, n) = 1 \text{ (two clocks: splits at every precision } r \text{!)}.
  \end{cases}$$

The development is structured in four self-contained sections:

1. **Section 1 — Abelian Extension Splitting Dichotomy (`Ext¹(ℤ/nℤ, ℤ/p^rℤ) = 0` for `gcd(p, n) = 1`):**
   * Formalizes short exact sequences of abelian groups `AbelianExt K E Q` (`0 → K → E → Q → 0`).
   * Proves the **Schur–Zassenhaus Two-Clock Splitting Theorem** (`two_clock_extension_splits`):
     for any `AbelianExt K E Q` with `m • k = 0` on `K`, `n • q = 0` on `Q`, and `Nat.Coprime m n`,
     Bézout's identity yields an explicit unique splitting section `twoClockSection : Q →+ E`,
     retraction `twoClockRetract : E →+ K`, and exact additive isomorphism
     `twoClockEquiv : E ≃+ K × Q`.
   * Proves **Canonical Order-`n` Uniqueness** (`two_clock_unique_order_n_subgroup`:
     `e ∈ Set.range σ ↔ n • e = 0`), **Zero-Homomorphism Blindness**
     (`two_clock_hom_to_kernel_vanishes_on_canonical_lift`: every homomorphism `φ : E →+ K`
     vanishes identically on the entire canonical order-`n` lift and factors solely through the
     lift-defect retraction), and **Kernel Miss under `m`-Multiplication**
     (`two_clock_mul_m_misses_kernel`: `m • e ∉ Set.range ι` whenever `π e ≠ 0`).
   * Proves the **Arbitrary-Precision Hensel Tower Obstruction** (`padic_hensel_tower_splitting`):
     for every `r : ℕ` and `Nat.Coprime p n`, every `ℤ/p^rℤ` thickening splits cleanly as
     `ZMod (p ^ r) × ZMod n` with zero non-trivial homomorphisms from the canonical order-`n` lift
     into `ZMod (p ^ r)`.

2. **Section 2 — One-Clock Collapse (`n = p`, Smart's Attack Exact Linearization & Canonical-Lift Exception):**
   * Constructs the canonical non-split one-clock extension
     `oneClockNonSplitExt : AbelianExt (ZMod p) (ZMod (p ^ 2)) (ZMod p)` for any prime `p` and
     proves `one_clock_extension_nonsplit` (no group-homomorphism section exists, since every
     `p`-torsion element of `ZMod (p ^ 2)` lies in `ker π`).
   * Constructs **Smart's Exact Formal-Group Linearization** `smartExtract : E →+ ZMod p` and its
     descended base homomorphism `smartDescend : ZMod p →+ ZMod p` for any
     `AbelianExt (ZMod p) E (ZMod p)`.
   * Proves the exact splitting characterization `one_clock_splits_iff_smartExtract_zero`
     (`ext.Splits ↔ ∀ e, smartExtract ext e = 0`), non-vanishing on every non-split extension
     (`one_clock_nonsplit_smartExtract_ne_zero`), and **Smart's 100% Exact Recovery Theorem**
     (`one_clock_smart_exact_recovery`): lift-invariance plus exact field division
     `smartExtract P̃ * (smartExtract G̃)⁻¹ = k` whenever `π P̃ = k • π G̃` and `smartExtract G̃ ≠ 0`.
   * Proves the **Deuring Canonical-Lift Exception** (`one_clock_canonical_lift_gives_zero`):
     on the split extension `ZMod p × ZMod p` (modelling canonical lifts such as the `j = 0`
     CM-preserving `b̃`-lifts observed empirically in `sketches/padic-eraser-results.md`),
     `p • e = 0` identically and Smart's extraction yields `0` everywhere.

3. **Section 3 — Exact Formal-Group Additivity Modulo `p²` & Lift-Perturbation Blindness:**
   * Formalizes the formal-group kernel `FormalKernel p := {t : ZMod (p ^ 2) // (p : ZMod (p ^ 2)) ∣ t}`
     as an `AddCommGroup`, proves `formal_group_product_vanishes_mod_p2` (`t₁ * t₂ = 0`), and
     proves `formal_group_law_exact_additive_mod_p2`: every formal group law
     `F(t₁, t₂) = t₁ + t₂ + t₁ * t₂ * R(t₁, t₂)` collapses identically to ordinary addition
     `t₁ + t₂` on `FormalKernel p`, yielding an explicit additive isomorphism
     `formalKernelAddEquiv : FormalKernel p ≃+ ZMod p` that linearizes `F` (`formal_group_law_linearized`).
   * Proves **Two-Clock Lift-Ambiguity Blindness** (`two_clock_lift_perturbation_bijective`):
     for any `AbelianExt (ZMod p) E (ZMod n)` with `Nat.Coprime p n`, perturbing any lift `P̃` by
     `ι u` (`u : ZMod p`) preserves `π P̃` while shifting `twoClockLiftDefect ext P̃` by `n • u`,
     which sweeps 100% (`p / p`) of `ZMod p` bijectively and independently of `π P̃`.

4. **Section 4 — Bitcoin `secp256k1` Two-Clock Instantiation & Phase-Separation Contrast:**
   * Proves `secp256k1_coprime_p_n` and `secp256k1_coprime_p_pow_n` directly from the
     kernel-verified primality certificates `Secp256k1.p_prime`, `Secp256k1.n_prime`, and
     `Secp256k1.n_ne_p`.
   * Instantiates the Hensel-tower splitting obstruction (`secp256k1_padic_tower_splits`),
     Smart-attack lift obstruction (`secp256k1_padic_smart_obstruction`), and concrete subgroup
     instantiation on Bitcoin's `Secp256k1.Subgroup` (`secp256k1_subgroup_padic_tower_splits`),
     followed by the unified phase-separation dichotomy (`padic_two_clock_dichotomy`).
-/

@[expose] public section

namespace RhoFloor.PadicTwoClockFloor

open RhoFloor.Secp256k1

/-! ## Section 1 — Abelian Extension Splitting Dichotomy (`Ext¹(ℤ/nℤ, ℤ/p^rℤ) = 0` for `gcd(p, n) = 1`) -/

/-- A short exact sequence `0 → K → E → Q → 0` of additive abelian groups:
`ι` is injective, `π` is surjective, and `ker π = range ι`. -/
structure AbelianExt (K E Q : Type*) [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q] where
  /-- Injection of the kernel `K` into the extension `E`. -/
  ι : K →+ E
  /-- Surjection of the extension `E` onto the quotient `Q`. -/
  π : E →+ Q
  /-- Injectivity of `ι`. -/
  ι_injective : Function.Injective ι
  /-- Surjectivity of `π`. -/
  π_surjective : Function.Surjective π
  /-- Exactness at `E`: `π e = 0` if and only if `e` lies in the image of `ι`. -/
  exact : ∀ e : E, π e = 0 ↔ ∃ k : K, ι k = e

/-- Exactness immediately implies `π ∘ ι = 0`. -/
theorem AbelianExt.π_comp_ι {K E Q : Type*} [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) (k : K) : ext.π (ext.ι k) = 0 :=
  (ext.exact (ext.ι k)).mpr ⟨k, rfl⟩

/-- An abelian extension splits if it has a group-homomorphism section `σ : Q →+ E`
satisfying `π (σ q) = q` for all `q : Q`. -/
def AbelianExt.Splits {K E Q : Type*} [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) : Prop :=
  ∃ σ : Q →+ E, ∀ q : Q, ext.π (σ q) = q

/-- Every element `x : ZMod m` is annihilated by `m`-fold addition `m • x = 0`
(for every `m : ℕ`, including `m = 0`). -/
theorem zmod_nsmul_self (m : ℕ) (x : ZMod m) : m • x = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Bézout's identity over `ℤ` for coprime naturals `m, n`:
`Nat.gcdA m n * m + Nat.gcdB m n * n = 1`. -/
private theorem bezout_int {m n : ℕ} (hcop : Nat.Coprime m n) :
    Nat.gcdA m n * (m : ℤ) + Nat.gcdB m n * (n : ℤ) = 1 := by
  have h := Nat.gcd_eq_gcd_ab m n
  rw [hcop.gcd_eq_one, Nat.cast_one] at h
  linarith

/-- In any extension `0 → K → E → Q → 0` with `n • Q = 0`, multiplying any `e : E` by `n`
lands in `range ι`. -/
theorem AbelianExt.nsmul_mem_range_ι {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) {n : ℕ} (hn : ∀ q : Q, n • q = 0) (e : E) :
    n • e ∈ Set.range ext.ι := by
  exact (ext.exact (n • e)).mp (by rw [map_nsmul, hn])

/-- The `Q`-projector `(gcdA m n * m) • _` kills the entire kernel `range ι`. -/
private theorem projectorQ_comp_ι {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) {m n : ℕ} (hm : ∀ k : K, m • k = 0) (k : K) :
    (Nat.gcdA m n * (m : ℤ)) • ext.ι k = 0 := by
  rw [mul_zsmul, natCast_zsmul, ← map_nsmul, hm k, map_zero, zsmul_zero]

/-- The `Q`-projector `(gcdA m n * m) • e` depends solely on `π e`. -/
private theorem projectorQ_eq_of_π_eq {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) {m n : ℕ} (hm : ∀ k : K, m • k = 0)
    {e₁ e₂ : E} (hπ : ext.π e₁ = ext.π e₂) :
    (Nat.gcdA m n * (m : ℤ)) • e₁ = (Nat.gcdA m n * (m : ℤ)) • e₂ := by
  have hsub : ext.π (e₁ - e₂) = 0 := by rw [map_sub, hπ, sub_self]
  rcases (ext.exact (e₁ - e₂)).mp hsub with ⟨k, hk⟩
  have h0 : (Nat.gcdA m n * (m : ℤ)) • (e₁ - e₂) = 0 := by
    rw [← hk]
    exact projectorQ_comp_ι ext hm k
  rw [zsmul_sub] at h0
  exact sub_eq_zero.mp h0

/-- **Canonical Two-Clock Splitting Section (`twoClockSection`):**
Given `0 → K → E → Q → 0` with `m • K = 0`, `n • Q = 0`, and `Nat.Coprime m n`,
the explicit Bézout projector `q ↦ (gcdA m n * m) • lift(q)` is a well-defined group
homomorphism `Q →+ E` (independent of lift choice). -/
noncomputable def twoClockSection {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) {m n : ℕ}
    (hm : ∀ k : K, m • k = 0) (_hn : ∀ q : Q, n • q = 0) (_hcop : Nat.Coprime m n) :
    Q →+ E where
  toFun q := (Nat.gcdA m n * (m : ℤ)) • Classical.choose (ext.π_surjective q)
  map_zero' := by
    have hπ : ext.π (Classical.choose (ext.π_surjective 0)) = ext.π 0 := by
      rw [Classical.choose_spec (ext.π_surjective 0), map_zero]
    rw [projectorQ_eq_of_π_eq ext hm hπ, zsmul_zero]
  map_add' q₁ q₂ := by
    have hπ : ext.π (Classical.choose (ext.π_surjective (q₁ + q₂))) =
        ext.π (Classical.choose (ext.π_surjective q₁) + Classical.choose (ext.π_surjective q₂)) := by
      rw [map_add, Classical.choose_spec (ext.π_surjective (q₁ + q₂)),
        Classical.choose_spec (ext.π_surjective q₁),
        Classical.choose_spec (ext.π_surjective q₂)]
    rw [projectorQ_eq_of_π_eq ext hm hπ, zsmul_add]

/-- Formula for `twoClockSection` on any lift `e : E`: `σ (π e) = (gcdA m n * m) • e`. -/
theorem twoClockSection_apply_π {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) {m n : ℕ}
    (hm : ∀ k : K, m • k = 0) (hn : ∀ q : Q, n • q = 0) (hcop : Nat.Coprime m n) (e : E) :
    twoClockSection ext hm hn hcop (ext.π e) = (Nat.gcdA m n * (m : ℤ)) • e := by
  exact projectorQ_eq_of_π_eq ext hm (Classical.choose_spec (ext.π_surjective (ext.π e)))

/-- `twoClockSection` is a right inverse to `ext.π`: `π (σ q) = q` for every `q : Q`. -/
theorem twoClockSection_right_inv {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) {m n : ℕ}
    (hm : ∀ k : K, m • k = 0) (hn : ∀ q : Q, n • q = 0) (hcop : Nat.Coprime m n) (q : Q) :
    ext.π (twoClockSection ext hm hn hcop q) = q := by
  obtain ⟨e, rfl⟩ := ext.π_surjective q
  rw [twoClockSection_apply_π ext hm hn hcop e, map_zsmul]
  have hbn : (Nat.gcdB m n * (n : ℤ)) • ext.π e = 0 := by
    rw [mul_zsmul, natCast_zsmul, hn, zsmul_zero]
  have hsum :
      (Nat.gcdA m n * (m : ℤ)) • ext.π e + (Nat.gcdB m n * (n : ℤ)) • ext.π e = ext.π e := by
    rw [← add_zsmul, bezout_int hcop, one_zsmul]
  rw [hbn, add_zero] at hsum
  exact hsum

/-- Every element in the image of `twoClockSection` is killed by `n`: `n • σ q = 0`. -/
theorem twoClockSection_nsmul_eq_zero {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) {m n : ℕ}
    (hm : ∀ k : K, m • k = 0) (hn : ∀ q : Q, n • q = 0) (hcop : Nat.Coprime m n) (q : Q) :
    n • twoClockSection ext hm hn hcop q = 0 := by
  rw [← map_nsmul, hn q, map_zero]

/-- **Canonical Two-Clock Retraction (`twoClockRetract`):**
Given `0 → K → E → Q → 0` with `m • K = 0`, `n • Q = 0`, and `Nat.Coprime m n`,
`twoClockRetract e` is the unique `k : K` with `ι k = (gcdB m n * n) • e`. -/
noncomputable def twoClockRetract {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) {m n : ℕ}
    (_hm : ∀ k : K, m • k = 0) (hn : ∀ q : Q, n • q = 0) (_hcop : Nat.Coprime m n) :
    E →+ K where
  toFun e := Classical.choose ((ext.exact ((Nat.gcdB m n * (n : ℤ)) • e)).mp (by
    rw [map_zsmul, mul_zsmul, natCast_zsmul, hn, zsmul_zero]))
  map_zero' := by
    apply ext.ι_injective
    rw [Classical.choose_spec ((ext.exact ((Nat.gcdB m n * (n : ℤ)) • (0 : E))).mp (by
      rw [map_zsmul, mul_zsmul, natCast_zsmul, hn, zsmul_zero])), zsmul_zero, map_zero]
  map_add' e₁ e₂ := by
    apply ext.ι_injective
    have hspec : ∀ x : E,
        ext.ι (Classical.choose ((ext.exact ((Nat.gcdB m n * (n : ℤ)) • x)).mp (by
          rw [map_zsmul, mul_zsmul, natCast_zsmul, hn, zsmul_zero]))) =
          (Nat.gcdB m n * (n : ℤ)) • x :=
      fun x => Classical.choose_spec ((ext.exact ((Nat.gcdB m n * (n : ℤ)) • x)).mp (by
        rw [map_zsmul, mul_zsmul, natCast_zsmul, hn, zsmul_zero]))
    rw [map_add, hspec (e₁ + e₂), hspec e₁, hspec e₂, zsmul_add]

/-- Defining equation of `twoClockRetract`: `ι (ρ e) = (gcdB m n * n) • e`. -/
theorem twoClockRetract_spec {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) {m n : ℕ}
    (hm : ∀ k : K, m • k = 0) (hn : ∀ q : Q, n • q = 0) (hcop : Nat.Coprime m n) (e : E) :
    ext.ι (twoClockRetract ext hm hn hcop e) = (Nat.gcdB m n * (n : ℤ)) • e :=
  Classical.choose_spec ((ext.exact ((Nat.gcdB m n * (n : ℤ)) • e)).mp (by
    rw [map_zsmul, mul_zsmul, natCast_zsmul, hn, zsmul_zero]))

/-- `twoClockRetract` is a left inverse to `ext.ι`: `ρ (ι k) = k` for every `k : K`. -/
theorem twoClockRetract_comp_ι {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) {m n : ℕ}
    (hm : ∀ k : K, m • k = 0) (hn : ∀ q : Q, n • q = 0) (hcop : Nat.Coprime m n) (k : K) :
    twoClockRetract ext hm hn hcop (ext.ι k) = k := by
  apply ext.ι_injective
  rw [twoClockRetract_spec ext hm hn hcop (ext.ι k)]
  have ham : (Nat.gcdA m n * (m : ℤ)) • ext.ι k = 0 := projectorQ_comp_ι ext hm k
  have hsum : (Nat.gcdA m n * (m : ℤ)) • ext.ι k + (Nat.gcdB m n * (n : ℤ)) • ext.ι k = ext.ι k := by
    rw [← add_zsmul, bezout_int hcop, one_zsmul]
  rw [ham, zero_add] at hsum
  exact hsum

/-- `twoClockRetract` annihilates the canonical section: `ρ (σ q) = 0` for every `q : Q`. -/
theorem twoClockRetract_comp_section {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) {m n : ℕ}
    (hm : ∀ k : K, m • k = 0) (hn : ∀ q : Q, n • q = 0) (hcop : Nat.Coprime m n) (q : Q) :
    twoClockRetract ext hm hn hcop (twoClockSection ext hm hn hcop q) = 0 := by
  apply ext.ι_injective
  rw [twoClockRetract_spec ext hm hn hcop, mul_zsmul, natCast_zsmul,
    twoClockSection_nsmul_eq_zero ext hm hn hcop q, zsmul_zero, map_zero]

/-- Exact direct-sum decomposition of every element `e : E`: `ι (ρ e) + σ (π e) = e`. -/
theorem twoClock_decomp {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) {m n : ℕ}
    (hm : ∀ k : K, m • k = 0) (hn : ∀ q : Q, n • q = 0) (hcop : Nat.Coprime m n) (e : E) :
    ext.ι (twoClockRetract ext hm hn hcop e) + twoClockSection ext hm hn hcop (ext.π e) = e := by
  rw [twoClockRetract_spec ext hm hn hcop e, twoClockSection_apply_π ext hm hn hcop e,
    add_comm, ← add_zsmul, bezout_int hcop, one_zsmul]

/-- **Explicit Additive Isomorphism `E ≃+ K × Q`** for any coprime abelian extension. -/
noncomputable def twoClockEquiv {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) {m n : ℕ}
    (hm : ∀ k : K, m • k = 0) (hn : ∀ q : Q, n • q = 0) (hcop : Nat.Coprime m n) :
    E ≃+ K × Q where
  toFun e := (twoClockRetract ext hm hn hcop e, ext.π e)
  invFun p := ext.ι p.1 + twoClockSection ext hm hn hcop p.2
  left_inv e := twoClock_decomp ext hm hn hcop e
  right_inv := by
    rintro ⟨k, q⟩
    ext
    · simp only [map_add, twoClockRetract_comp_ι, twoClockRetract_comp_section, add_zero]
    · simp only [map_add, ext.π_comp_ι, twoClockSection_right_inv, zero_add]
  map_add' e₁ e₂ := by
    ext
    · exact map_add _ e₁ e₂
    · exact map_add _ e₁ e₂

/-- **Schur–Zassenhaus Two-Clock Splitting Theorem (`two_clock_extension_splits`):**
For ANY abelian extension `0 → K → E → Q → 0` with `m • K = 0`, `n • Q = 0`, and
`Nat.Coprime m n`:
1. The extension splits via the explicit section `σ = twoClockSection` (`π (σ q) = q`),
2. The explicit retraction `ρ = twoClockRetract` satisfies `ρ (ι k) = k` and `ρ (σ q) = 0`,
3. Every `e : E` decomposes canonically as `ι (ρ e) + σ (π e) = e`, and
4. `E ≃+ K × Q` as additive abelian groups (witnessed explicitly by `twoClockEquiv`). -/
theorem two_clock_extension_splits {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) {m n : ℕ}
    (hm : ∀ k : K, m • k = 0) (hn : ∀ q : Q, n • q = 0) (hcop : Nat.Coprime m n) :
    ext.Splits ∧
      (∀ q : Q, ext.π (twoClockSection ext hm hn hcop q) = q) ∧
      (∀ k : K, twoClockRetract ext hm hn hcop (ext.ι k) = k) ∧
      (∀ q : Q, twoClockRetract ext hm hn hcop (twoClockSection ext hm hn hcop q) = 0) ∧
      (∀ e : E, ext.ι (twoClockRetract ext hm hn hcop e) +
        twoClockSection ext hm hn hcop (ext.π e) = e) ∧
      Nonempty (E ≃+ K × Q) :=
  ⟨⟨twoClockSection ext hm hn hcop, twoClockSection_right_inv ext hm hn hcop⟩,
    twoClockSection_right_inv ext hm hn hcop,
    twoClockRetract_comp_ι ext hm hn hcop,
    twoClockRetract_comp_section ext hm hn hcop,
    twoClock_decomp ext hm hn hcop,
    ⟨twoClockEquiv ext hm hn hcop⟩⟩

/-- **Canonical Order-`n` Uniqueness (`two_clock_unique_order_n_subgroup`):**
In any coprime abelian extension `0 → K → E → Q → 0`, the image of the canonical splitting
section `σ = twoClockSection` is *precisely* the `n`-torsion subgroup `{e : E | n • e = 0}`:
`e ∈ Set.range σ ↔ n • e = 0`. -/
theorem two_clock_unique_order_n_subgroup {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) {m n : ℕ}
    (hm : ∀ k : K, m • k = 0) (hn : ∀ q : Q, n • q = 0) (hcop : Nat.Coprime m n) (e : E) :
    e ∈ Set.range (twoClockSection ext hm hn hcop) ↔ n • e = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    exact twoClockSection_nsmul_eq_zero ext hm hn hcop q
  · intro hne
    refine ⟨ext.π e, ?_⟩
    have hret : ext.ι (twoClockRetract ext hm hn hcop e) = 0 := by
      rw [twoClockRetract_spec ext hm hn hcop e, mul_zsmul, natCast_zsmul, hne, zsmul_zero]
    have hdec := twoClock_decomp ext hm hn hcop e
    rw [hret, zero_add] at hdec
    exact hdec

/-- **Uniqueness of the Splitting Section (`two_clock_splitting_section_unique`):**
Every group-homomorphism section `σ' : Q →+ E` (`π ∘ σ' = id`) must coincide identically with
`twoClockSection`. -/
theorem two_clock_splitting_section_unique {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) {m n : ℕ}
    (hm : ∀ k : K, m • k = 0) (hn : ∀ q : Q, n • q = 0) (hcop : Nat.Coprime m n)
    (σ' : Q →+ E) (hσ' : ∀ q : Q, ext.π (σ' q) = q) :
    σ' = twoClockSection ext hm hn hcop := by
  ext q
  have htor : n • σ' q = 0 := by
    rw [← map_nsmul, hn q, map_zero]
  rcases (two_clock_unique_order_n_subgroup ext hm hn hcop (σ' q)).mpr htor with ⟨q', hq'⟩
  have hqq' : q' = q := by
    calc q' = ext.π (twoClockSection ext hm hn hcop q') :=
          (twoClockSection_right_inv ext hm hn hcop q').symm
      _ = ext.π (σ' q) := by rw [hq']
      _ = q := hσ' q
  rw [← hq', hqq']

/-- **Coprime Homomorphism Vanishing (`coprime_hom_eq_zero`):**
`Hom(Q, A) = 0` whenever `m • A = 0`, `n • Q = 0`, and `Nat.Coprime m n`. -/
theorem coprime_hom_eq_zero {Q A : Type*} [AddCommGroup Q] [AddCommGroup A]
    {m n : ℕ} (hm : ∀ a : A, m • a = 0) (hn : ∀ q : Q, n • q = 0)
    (hcop : Nat.Coprime m n) (ψ : Q →+ A) (q : Q) :
    ψ q = 0 := by
  have hm0 : (Nat.gcdA m n * (m : ℤ)) • ψ q = 0 := by
    rw [mul_zsmul, natCast_zsmul, hm, zsmul_zero]
  have hn0 : (Nat.gcdB m n * (n : ℤ)) • ψ q = 0 := by
    rw [mul_zsmul, natCast_zsmul, ← map_nsmul, hn, map_zero, zsmul_zero]
  calc ψ q = (1 : ℤ) • ψ q := (one_zsmul _).symm
    _ = (Nat.gcdA m n * (m : ℤ) + Nat.gcdB m n * (n : ℤ)) • ψ q := by rw [bezout_int hcop]
    _ = (Nat.gcdA m n * (m : ℤ)) • ψ q + (Nat.gcdB m n * (n : ℤ)) • ψ q := add_zsmul _ _ _
    _ = 0 := by rw [hm0, hn0, add_zero]

/-- **Zero-Homomorphism Blindness (`two_clock_hom_to_kernel_vanishes_on_canonical_lift`):**
For ANY coprime abelian extension `0 → K → E → Q → 0` and ANY additive group homomorphism
`φ : E →+ K`:
1. `φ` vanishes identically on the entire canonical order-`n` lift (`∀ q, φ (σ q) = 0`),
2. `φ` factors purely through the kernel/lift-defect coordinate `ρ` (`∀ e, φ e = φ (ι (ρ e))`),
3. The multiplication-by-`n` map `e ↦ n • e` vanishes identically on `σ q`. -/
theorem two_clock_hom_to_kernel_vanishes_on_canonical_lift {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) {m n : ℕ}
    (hm : ∀ k : K, m • k = 0) (hn : ∀ q : Q, n • q = 0) (hcop : Nat.Coprime m n)
    (φ : E →+ K) :
    (∀ q : Q, φ (twoClockSection ext hm hn hcop q) = 0) ∧
      (∀ e : E, φ e = φ (ext.ι (twoClockRetract ext hm hn hcop e))) ∧
      (∀ q : Q, n • twoClockSection ext hm hn hcop q = 0) := by
  have hvan : ∀ q : Q, φ (twoClockSection ext hm hn hcop q) = 0 := fun q =>
    coprime_hom_eq_zero hm hn hcop (φ.comp (twoClockSection ext hm hn hcop)) q
  refine ⟨hvan, ?_, twoClockSection_nsmul_eq_zero ext hm hn hcop⟩
  intro e
  conv_lhs => rw [← twoClock_decomp ext hm hn hcop e]
  rw [map_add, hvan (ext.π e), add_zero]

/-- **Two-Clock Kernel Miss under `d`-Multiplication (`two_clock_mul_coprime_misses_kernel`):**
Whenever `Nat.Coprime d n` and `n • Q = 0`, multiplying any lift `e : E` by `d` lands in the
kernel `range ι` if and only if `π e = 0`. In particular, for every non-identity base point
(`π e ≠ 0`), `d • e` misses the formal-group kernel completely (`0%` hit rate!). -/
theorem two_clock_mul_coprime_misses_kernel {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) {d n : ℕ}
    (hn : ∀ q : Q, n • q = 0) (hcop : Nat.Coprime d n) (e : E) :
    d • e ∈ Set.range ext.ι ↔ ext.π e = 0 := by
  rw [Set.mem_range, ← ext.exact (d • e), map_nsmul]
  constructor
  · intro hd0
    have hdZ : (Nat.gcdA d n * (d : ℤ)) • ext.π e = 0 := by
      rw [mul_zsmul, natCast_zsmul, hd0, zsmul_zero]
    have hnZ : (Nat.gcdB d n * (n : ℤ)) • ext.π e = 0 := by
      rw [mul_zsmul, natCast_zsmul, hn, zsmul_zero]
    calc ext.π e = (1 : ℤ) • ext.π e := (one_zsmul _).symm
      _ = (Nat.gcdA d n * (d : ℤ) + Nat.gcdB d n * (n : ℤ)) • ext.π e := by rw [bezout_int hcop]
      _ = (Nat.gcdA d n * (d : ℤ)) • ext.π e + (Nat.gcdB d n * (n : ℤ)) • ext.π e :=
        add_zsmul _ _ _
      _ = 0 := by rw [hdZ, hnZ, add_zero]
  · intro h0
    rw [h0, smul_zero]

/-- Specialization of `two_clock_mul_coprime_misses_kernel`: for any non-identity base point
(`π e ≠ 0`), `m • e ∉ Set.range ι`. -/
theorem two_clock_mul_m_misses_kernel {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ext : AbelianExt K E Q) {m n : ℕ}
    (hn : ∀ q : Q, n • q = 0) (hcop : Nat.Coprime m n) {e : E} (hne : ext.π e ≠ 0) :
    m • e ∉ Set.range ext.ι := by
  rw [two_clock_mul_coprime_misses_kernel ext hn hcop e]
  exact hne

/-- **Arbitrary-Precision Hensel Tower Obstruction (`padic_hensel_tower_splitting`):**
For ANY `p, n : ℕ` with `Nat.Coprime p n`, EVERY precision level `r : ℕ` (in particular every
`r ≥ 1`), and EVERY finite-precision `p`-adic thickening
`0 → ZMod (p ^ r) → E → ZMod n → 0`:
1. `Nat.Coprime (p ^ r) n`,
2. The extension splits uniquely as `E ≃+ ZMod (p ^ r) × ZMod n` via `twoClockEquiv`,
3. The unique order-`n` subgroup equals `Set.range σ`,
4. EVERY group homomorphism `φ : E →+ ZMod (p ^ r)` vanishes identically on the canonical
   order-`n` lift `σ`,
5. `Hom(ZMod n, ZMod (p ^ r)) = 0`, and
6. Multiplication by `p` (as well as `p ^ r`) misses `range ι` on every non-identity base point. -/
theorem padic_hensel_tower_splitting {p n : ℕ} (hcop : Nat.Coprime p n) (r : ℕ)
    {E : Type*} [AddCommGroup E] (ext : AbelianExt (ZMod (p ^ r)) E (ZMod n)) :
    let hcop_r : Nat.Coprime (p ^ r) n := hcop.pow_left r
    let σ := twoClockSection ext (zmod_nsmul_self (p ^ r)) (zmod_nsmul_self n) hcop_r
    Nat.Coprime (p ^ r) n ∧
      ext.Splits ∧
      Nonempty (E ≃+ ZMod (p ^ r) × ZMod n) ∧
      (∀ e : E, e ∈ Set.range σ ↔ n • e = 0) ∧
      (∀ φ : E →+ ZMod (p ^ r), ∀ q : ZMod n, φ (σ q) = 0) ∧
      (∀ ψ : ZMod n →+ ZMod (p ^ r), ∀ q : ZMod n, ψ q = 0) ∧
      (∀ e : E, ext.π e ≠ 0 → p • e ∉ Set.range ext.ι) := by
  have hcop_r : Nat.Coprime (p ^ r) n := hcop.pow_left r
  have hsp := two_clock_extension_splits ext (zmod_nsmul_self (p ^ r)) (zmod_nsmul_self n) hcop_r
  refine ⟨hcop_r, hsp.1, hsp.2.2.2.2.2,
    two_clock_unique_order_n_subgroup ext (zmod_nsmul_self (p ^ r)) (zmod_nsmul_self n) hcop_r,
    fun φ => (two_clock_hom_to_kernel_vanishes_on_canonical_lift ext
      (zmod_nsmul_self (p ^ r)) (zmod_nsmul_self n) hcop_r φ).1,
    fun ψ => coprime_hom_eq_zero (zmod_nsmul_self (p ^ r)) (zmod_nsmul_self n) hcop_r ψ,
    fun e hne => two_clock_mul_m_misses_kernel ext (zmod_nsmul_self n) hcop hne⟩

/-! ## Section 2 — One-Clock Collapse (`n = p`, Smart's Attack Exact Linearization & Canonical-Lift Exception) -/

/-- The canonical injection `k ↦ p * k.val (mod p²)` from `ZMod p` into `ZMod (p ^ 2)`. -/
def mulPIncl {p : ℕ} (hp : 0 < p) : ZMod p →+ ZMod (p ^ 2) where
  toFun k := ((p * k.val : ℕ) : ZMod (p ^ 2))
  map_zero' := by
    have : NeZero p := ⟨hp.ne'⟩
    simp
  map_add' a b := by
    have : NeZero p := ⟨hp.ne'⟩
    have hmod : p * ((a.val + b.val) % p) + p ^ 2 * ((a.val + b.val) / p) = p * (a.val + b.val) := by
      have hdiv := Nat.mod_add_div (a.val + b.val) p
      calc p * ((a.val + b.val) % p) + p ^ 2 * ((a.val + b.val) / p)
          = p * ((a.val + b.val) % p + p * ((a.val + b.val) / p)) := by ring
        _ = p * (a.val + b.val) := by rw [hdiv]
    have hcast :
        ((p * ((a.val + b.val) % p) + p ^ 2 * ((a.val + b.val) / p) : ℕ) : ZMod (p ^ 2)) =
          ((p * (a.val + b.val) : ℕ) : ZMod (p ^ 2)) := congrArg Nat.cast hmod
    rw [Nat.cast_add, Nat.cast_mul (p ^ 2), ZMod.natCast_self, zero_mul, add_zero] at hcast
    rw [ZMod.val_add, hcast, Nat.mul_add, Nat.cast_add]

/-- Injectivity of `mulPIncl : ZMod p →+ ZMod (p ^ 2)`. -/
theorem mulPIncl_injective {p : ℕ} (hp : 0 < p) : Function.Injective (mulPIncl hp) := by
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
  intro a b hab
  have ha : p * a.val < p ^ 2 := by
    rw [sq]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) hp
  have hb : p * b.val < p ^ 2 := by
    rw [sq]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt b) hp
  have hval := congrArg ZMod.val hab
  change ((p * a.val : ℕ) : ZMod (p ^ 2)).val = ((p * b.val : ℕ) : ZMod (p ^ 2)).val at hval
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  have hv : a.val = b.val := Nat.eq_of_mul_eq_mul_left hp hval
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, hv]

/-- **The Canonical Non-Split One-Clock Extension (`0 → ZMod p → ZMod (p ^ 2) → ZMod p → 0`):**
Exact model of a non-canonical `ℤ/p²ℤ` lift of an anomalous elliptic curve (`#E(𝔽_p) = p`). -/
def oneClockNonSplitExt {p : ℕ} (hp : Nat.Prime p) :
    AbelianExt (ZMod p) (ZMod (p ^ 2)) (ZMod p) where
  ι := mulPIncl hp.pos
  π := (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)).toAddMonoidHom
  ι_injective := mulPIncl_injective hp.pos
  π_surjective := by
    have : NeZero p := ⟨hp.ne_zero⟩
    intro q
    refine ⟨(q.val : ZMod (p ^ 2)), ?_⟩
    change ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (q.val : ZMod (p ^ 2)) = q
    rw [map_natCast, ZMod.natCast_zmod_val]
  exact := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    intro e
    constructor
    · intro h0
      have hcast : ((e.val : ℕ) : ZMod p) = 0 := by
        have h1 :
            ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (e.val : ZMod (p ^ 2)) = 0 := by
          rw [ZMod.natCast_zmod_val]; exact h0
        rwa [map_natCast] at h1
      have hdvd : p ∣ e.val := (ZMod.natCast_eq_zero_iff e.val p).mp hcast
      have hq_lt : e.val / p < p := by
        have he : e.val < p * p := by rw [← sq]; exact ZMod.val_lt e
        exact (Nat.div_lt_iff_lt_mul hp.pos).mpr he
      refine ⟨((e.val / p : ℕ) : ZMod p), ?_⟩
      change ((p * ((e.val / p : ℕ) : ZMod p).val : ℕ) : ZMod (p ^ 2)) = e
      rw [ZMod.val_natCast_of_lt hq_lt, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
    · rintro ⟨k, rfl⟩
      change ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
        ((p * k.val : ℕ) : ZMod (p ^ 2)) = 0
      rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]

/-- Every `p`-torsion element of `ZMod (p ^ 2)` lies inside `ker π`. -/
theorem one_clock_torsion_in_kernel {p : ℕ} (hp : Nat.Prime p) (x : ZMod (p ^ 2))
    (hx : p • x = 0) : (oneClockNonSplitExt hp).π x = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hx' : ((p * x.val : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
    exact hx
  have hdvd2 : p * p ∣ p * x.val := by
    rw [← sq]
    exact (ZMod.natCast_eq_zero_iff (p * x.val) (p ^ 2)).mp hx'
  have hdvd : p ∣ x.val := (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd2
  change ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x = 0
  rw [← ZMod.natCast_zmod_val x, map_natCast]
  exact (ZMod.natCast_eq_zero_iff x.val p).mpr hdvd

/-- **Non-Split One-Clock Theorem (`one_clock_extension_nonsplit`):**
For any prime `p`, there exists **NO** group-homomorphism section
`σ : ZMod p →+ ZMod (p ^ 2)` satisfying `π (σ q) = q` for all `q : ZMod p`. -/
theorem one_clock_extension_nonsplit {p : ℕ} (hp : Nat.Prime p) :
    ¬ (oneClockNonSplitExt hp).Splits := by
  rintro ⟨σ, hσ⟩
  have : Fact p.Prime := ⟨hp⟩
  have htor : p • σ 1 = 0 := by
    rw [← map_nsmul, zmod_nsmul_self, map_zero]
  have h0 : (oneClockNonSplitExt hp).π (σ 1) = 0 :=
    one_clock_torsion_in_kernel hp (σ 1) htor
  rw [hσ 1] at h0
  exact one_ne_zero h0

/-- **Smart's Exact Formal-Group Linearization (`smartExtract`):**
For ANY one-clock extension `0 → ZMod p → E → ZMod p → 0`, `p • e` always lands in `range ι`,
so `smartExtract ext e : ZMod p` is the unique kernel element satisfying `ι (smartExtract ext e) = p • e`. -/
noncomputable def smartExtract {p : ℕ} {E : Type*} [AddCommGroup E]
    (ext : AbelianExt (ZMod p) E (ZMod p)) : E →+ ZMod p where
  toFun e := Classical.choose ((ext.exact (p • e)).mp (by
    rw [map_nsmul, zmod_nsmul_self]))
  map_zero' := by
    apply ext.ι_injective
    rw [Classical.choose_spec ((ext.exact (p • (0 : E))).mp (by
      rw [map_nsmul, zmod_nsmul_self])), smul_zero, map_zero]
  map_add' e₁ e₂ := by
    apply ext.ι_injective
    have hspec : ∀ x : E,
        ext.ι (Classical.choose ((ext.exact (p • x)).mp (by
          rw [map_nsmul, zmod_nsmul_self]))) = p • x :=
      fun x => Classical.choose_spec ((ext.exact (p • x)).mp (by
        rw [map_nsmul, zmod_nsmul_self]))
    rw [map_add, hspec (e₁ + e₂), hspec e₁, hspec e₂, smul_add]

/-- Defining equation of `smartExtract`: `ι (smartExtract ext e) = p • e`. -/
theorem smartExtract_spec {p : ℕ} {E : Type*} [AddCommGroup E]
    (ext : AbelianExt (ZMod p) E (ZMod p)) (e : E) :
    ext.ι (smartExtract ext e) = p • e :=
  Classical.choose_spec ((ext.exact (p • e)).mp (by rw [map_nsmul, zmod_nsmul_self]))

/-- **Lift-Invariance of Smart's Extraction (`smartExtract_lift_invariant`):**
Any two lifts `e₁, e₂ : E` of the same base point (`π e₁ = π e₂`) yield the exact same
formal-group extraction `smartExtract ext e₁ = smartExtract ext e₂`. -/
theorem smartExtract_lift_invariant {p : ℕ} {E : Type*} [AddCommGroup E]
    (ext : AbelianExt (ZMod p) E (ZMod p)) {e₁ e₂ : E} (hπ : ext.π e₁ = ext.π e₂) :
    smartExtract ext e₁ = smartExtract ext e₂ := by
  apply ext.ι_injective
  rw [smartExtract_spec ext e₁, smartExtract_spec ext e₂]
  have hsub : ext.π (e₁ - e₂) = 0 := by rw [map_sub, hπ, sub_self]
  rcases (ext.exact (e₁ - e₂)).mp hsub with ⟨u, hu⟩
  have h0 : p • (e₁ - e₂) = 0 := by
    rw [← hu, ← map_nsmul, zmod_nsmul_self, map_zero]
  rw [smul_sub] at h0
  exact sub_eq_zero.mp h0

/-- **Descended Base Homomorphism (`smartDescend`):**
Because `smartExtract` is lift-invariant, it descends to an exact group homomorphism
`ZMod p →+ ZMod p` on the base curve group. -/
noncomputable def smartDescend {p : ℕ} {E : Type*} [AddCommGroup E]
    (ext : AbelianExt (ZMod p) E (ZMod p)) : ZMod p →+ ZMod p where
  toFun q := smartExtract ext (Classical.choose (ext.π_surjective q))
  map_zero' := by
    have hπ : ext.π (Classical.choose (ext.π_surjective 0)) = ext.π 0 := by
      rw [Classical.choose_spec (ext.π_surjective 0), map_zero]
    rw [smartExtract_lift_invariant ext hπ, map_zero]
  map_add' q₁ q₂ := by
    have hπ : ext.π (Classical.choose (ext.π_surjective (q₁ + q₂))) =
        ext.π (Classical.choose (ext.π_surjective q₁) + Classical.choose (ext.π_surjective q₂)) := by
      rw [map_add, Classical.choose_spec (ext.π_surjective (q₁ + q₂)),
        Classical.choose_spec (ext.π_surjective q₁),
        Classical.choose_spec (ext.π_surjective q₂)]
    rw [smartExtract_lift_invariant ext hπ, map_add]

/-- Compatibility of `smartDescend` with `smartExtract`: `smartDescend ext (π e) = smartExtract ext e`. -/
theorem smartDescend_comp_π {p : ℕ} {E : Type*} [AddCommGroup E]
    (ext : AbelianExt (ZMod p) E (ZMod p)) (e : E) :
    smartDescend ext (ext.π e) = smartExtract ext e :=
  smartExtract_lift_invariant ext (Classical.choose_spec (ext.π_surjective (ext.π e)))

/-- On the canonical non-split extension `oneClockNonSplitExt hp` (`E = ZMod (p ^ 2)`),
Smart's extraction equals `π` identically (`smartExtract e = π e`), hence is non-zero for every
lift `gLift` of a generator (`π gLift ≠ 0`). -/
theorem smartExtract_oneClockNonSplitExt {p : ℕ} (hp : Nat.Prime p) (e : ZMod (p ^ 2)) :
    smartExtract (oneClockNonSplitExt hp) e = (oneClockNonSplitExt hp).π e := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  apply (oneClockNonSplitExt hp).ι_injective
  rw [smartExtract_spec]
  have hπval : ((oneClockNonSplitExt hp).π e).val = e.val % p := by
    change (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) e).val = e.val % p
    conv_lhs => rw [← ZMod.natCast_zmod_val e]
    rw [map_natCast, ZMod.val_natCast]
  have hdiv : p * (e.val % p) + p ^ 2 * (e.val / p) = p * e.val := by
    have h := Nat.mod_add_div e.val p
    calc p * (e.val % p) + p ^ 2 * (e.val / p)
        = p * (e.val % p + p * (e.val / p)) := by ring
      _ = p * e.val := by rw [h]
  have hcast : ((p * (e.val % p) + p ^ 2 * (e.val / p) : ℕ) : ZMod (p ^ 2)) =
      ((p * e.val : ℕ) : ZMod (p ^ 2)) := congrArg Nat.cast hdiv
  rw [Nat.cast_add, Nat.cast_mul (p ^ 2), ZMod.natCast_self, zero_mul, add_zero] at hcast
  change p • e = ((p * ((oneClockNonSplitExt hp).π e).val : ℕ) : ZMod (p ^ 2))
  rw [hπval, hcast, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]

/-- **Exact Splitting Criterion for One-Clock Extensions (`one_clock_splits_iff_smartExtract_zero`):**
An extension `0 → ZMod p → E → ZMod p → 0` splits (Deuring canonical lift) if and only if
Smart's formal-group extraction `smartExtract ext` vanishes identically on `E`. -/
theorem one_clock_splits_iff_smartExtract_zero {p : ℕ} (hp : 0 < p) {E : Type*} [AddCommGroup E]
    (ext : AbelianExt (ZMod p) E (ZMod p)) :
    ext.Splits ↔ ∀ e : E, smartExtract ext e = 0 := by
  have : NeZero p := ⟨hp.ne'⟩
  constructor
  · rintro ⟨σ, hσ⟩ e
    have hπ : ext.π e = ext.π (σ (ext.π e)) := (hσ (ext.π e)).symm
    rw [smartExtract_lift_invariant ext hπ]
    apply ext.ι_injective
    rw [smartExtract_spec, ← map_nsmul, zmod_nsmul_self, map_zero, map_zero]
  · intro h0
    have hpe : ∀ e : E, p • e = 0 := fun e => by
      rw [← smartExtract_spec ext e, h0 e, map_zero]
    let e₁ : E := Classical.choose (ext.π_surjective 1)
    have he₁ : ext.π e₁ = 1 := Classical.choose_spec (ext.π_surjective 1)
    have hmod_smul : ∀ t : ℕ, (t % p) • e₁ = t • e₁ := by
      intro t
      conv_rhs => rw [← Nat.mod_add_div t p]
      rw [add_nsmul, mul_nsmul, hpe e₁, smul_zero, add_zero]
    refine ⟨{
      toFun := fun q => q.val • e₁
      map_zero' := by rw [ZMod.val_zero, zero_nsmul]
      map_add' := fun q₁ q₂ => by
        rw [ZMod.val_add, hmod_smul, add_nsmul]
    }, ?_⟩
    intro q
    change ext.π (q.val • e₁) = q
    rw [map_nsmul, he₁, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- Every non-split extension `0 → ZMod p → E → ZMod p → 0` (for prime `p`) gives a non-zero
Smart extraction on **every** lift `gLift` of a non-identity base point (`π gLift ≠ 0`). -/
theorem one_clock_nonsplit_smartExtract_ne_zero {p : ℕ} (hp : Nat.Prime p)
    {E : Type*} [AddCommGroup E] (ext : AbelianExt (ZMod p) E (ZMod p))
    (hns : ¬ ext.Splits) {gLift : E} (hG : ext.π gLift ≠ 0) :
    smartExtract ext gLift ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro hG0
  apply hns
  rw [one_clock_splits_iff_smartExtract_zero hp.pos ext]
  intro e
  set c : ZMod p := ext.π e * (ext.π gLift)⁻¹
  have hπ : ext.π e = ext.π (c.val • gLift) := by
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
    simp only [c, mul_assoc, inv_mul_cancel₀ hG, mul_one]
  rw [smartExtract_lift_invariant ext hπ, map_nsmul, hG0, smul_zero]

/-- **Smart's 100% Exact Discrete-Log Recovery Theorem (`one_clock_smart_exact_recovery`):**
For ANY prime `p` and ANY one-clock extension `0 → ZMod p → E → ZMod p → 0`:
1. `p • e ∈ Set.range ext.ι` for every `e : E` (witnessed by `smartExtract ext e`),
2. `smartExtract ext` is 100% lift-invariant (`π e₁ = π e₂ → smartExtract e₁ = smartExtract e₂`)
   and descends to the group homomorphism `smartDescend ext : ZMod p →+ ZMod p`,
3. Whenever the lift is non-canonical (`smartExtract ext gLift ≠ 0` — which holds automatically for
   every non-split extension such as `ZMod (p ^ 2)` and every generator `π gLift ≠ 0`), **exact
   field division in `ZMod p` recovers `k` with 100% accuracy**:
   `smartExtract ext pLift * (smartExtract ext gLift)⁻¹ = k` for EVERY `pLift` with
   `π pLift = k • π gLift`! -/
theorem one_clock_smart_exact_recovery {p : ℕ} (hp : Nat.Prime p)
    {E : Type*} [AddCommGroup E] (ext : AbelianExt (ZMod p) E (ZMod p)) :
    (∀ e : E, p • e ∈ Set.range ext.ι) ∧
      (∀ e₁ e₂ : E, ext.π e₁ = ext.π e₂ → smartExtract ext e₁ = smartExtract ext e₂) ∧
      (∀ e : E, smartDescend ext (ext.π e) = smartExtract ext e) ∧
      (∀ gLift : E, smartExtract ext gLift ≠ 0 →
        ∀ (k : ZMod p) (pLift : E), ext.π pLift = k • ext.π gLift →
          smartExtract ext pLift * (smartExtract ext gLift)⁻¹ = k) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun e => ⟨smartExtract ext e, smartExtract_spec ext e⟩,
    fun _ _ hπ => smartExtract_lift_invariant ext hπ,
    smartDescend_comp_π ext, ?_⟩
  intro gLift hG k pLift hP
  have hπ : ext.π pLift = ext.π (k.val • gLift) := by
    rw [hP, map_nsmul, smul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]
  rw [smartExtract_lift_invariant ext hπ, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val,
    mul_assoc, mul_inv_cancel₀ hG, mul_one]

/-- The split one-clock extension `0 → ZMod p → ZMod p × ZMod p → ZMod p → 0`, modelling
a Deuring canonical lift (such as the `j = 0` CM-preserving `b̃`-lifts). -/
def oneClockSplitExt (p : ℕ) : AbelianExt (ZMod p) (ZMod p × ZMod p) (ZMod p) where
  ι := AddMonoidHom.inl (ZMod p) (ZMod p)
  π := AddMonoidHom.snd (ZMod p) (ZMod p)
  ι_injective := fun _ _ h => congrArg Prod.fst h
  π_surjective := fun q => ⟨(0, q), rfl⟩
  exact := by
    rintro ⟨k, q⟩
    constructor
    · intro hq
      change q = 0 at hq
      refine ⟨k, ?_⟩
      change (k, (0 : ZMod p)) = (k, q)
      rw [hq]
    · rintro ⟨k', hk'⟩
      exact (congrArg Prod.snd hk').symm

/-- **Split / Deuring Canonical-Lift Exception (`one_clock_canonical_lift_gives_zero`):**
On the split extension `ZMod p × ZMod p`, the sequence splits, `p • e = 0` for every
`e : ZMod p × ZMod p`, and Smart's extraction outputs `0` identically (zero signal). -/
theorem one_clock_canonical_lift_gives_zero (p : ℕ) :
    (oneClockSplitExt p).Splits ∧
      (∀ e : ZMod p × ZMod p, p • e = 0) ∧
      (∀ e : ZMod p × ZMod p, smartExtract (oneClockSplitExt p) e = 0) := by
  have hpe : ∀ e : ZMod p × ZMod p, p • e = 0 := by
    rintro ⟨k, q⟩
    ext
    · exact zmod_nsmul_self p k
    · exact zmod_nsmul_self p q
  refine ⟨⟨AddMonoidHom.inr (ZMod p) (ZMod p), fun _ => rfl⟩, hpe, ?_⟩
  intro e
  apply (oneClockSplitExt p).ι_injective
  rw [smartExtract_spec, hpe e, map_zero]

/-! ## Section 3 — Exact Formal-Group Additivity Modulo `p²` & Lift-Perturbation Blindness -/

/-- The formal-group kernel `pℤ/p²ℤ ⊆ ZMod (p ^ 2)`: elements divisible by `(p : ZMod (p ^ 2))`. -/
def FormalKernel (p : ℕ) : Type :=
  {t : ZMod (p ^ 2) // (p : ZMod (p ^ 2)) ∣ t}

instance instAddCommGroupFormalKernel (p : ℕ) : AddCommGroup (FormalKernel p) where
  add a b := ⟨a.1 + b.1, dvd_add a.2 b.2⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero := ⟨0, dvd_zero _⟩
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  nsmul n a := ⟨n • a.1, by rw [nsmul_eq_mul]; exact dvd_mul_of_dvd_right a.2 _⟩
  nsmul_zero a := Subtype.ext (zero_nsmul a.1)
  nsmul_succ n a := Subtype.ext (succ_nsmul a.1 n)
  neg a := ⟨-a.1, dvd_neg.mpr a.2⟩
  sub a b := ⟨a.1 - b.1, dvd_sub a.2 b.2⟩
  sub_eq_add_neg a b := Subtype.ext (sub_eq_add_neg a.1 b.1)
  zsmul z a := ⟨z • a.1, by rw [zsmul_eq_mul]; exact dvd_mul_of_dvd_right a.2 _⟩
  zsmul_zero' a := Subtype.ext (SubNegMonoid.zsmul_zero' a.1)
  zsmul_succ' n a := Subtype.ext (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := Subtype.ext (SubNegMonoid.zsmul_neg' n a.1)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)

/-- **Nilpotency of the Formal-Group Kernel (`formal_group_product_vanishes_mod_p2`):**
For any `p : ℕ` and any `t₁, t₂ ∈ FormalKernel p`, their product vanishes identically
modulo `p²`: `t₁ * t₂ = 0` in `ZMod (p ^ 2)`. -/
theorem formal_group_product_vanishes_mod_p2 {p : ℕ} (t₁ t₂ : FormalKernel p) :
    t₁.1 * t₂.1 = 0 := by
  rcases t₁.2 with ⟨u₁, hu₁⟩
  rcases t₂.2 with ⟨u₂, hu₂⟩
  rw [hu₁, hu₂]
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
  calc (p : ZMod (p ^ 2)) * u₁ * ((p : ZMod (p ^ 2)) * u₂)
      = ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (u₁ * u₂) := by ring
    _ = 0 := by rw [hp2, zero_mul]

/-- A formal group law over `ZMod (p ^ 2)` written in canonical normalized form
`F(t₁, t₂) = t₁ + t₂ + t₁ * t₂ * R(t₁, t₂)` for an arbitrary higher-order tail `R`. -/
def formalGroupLaw {p : ℕ} (R : ZMod (p ^ 2) → ZMod (p ^ 2) → ZMod (p ^ 2))
    (t₁ t₂ : ZMod (p ^ 2)) : ZMod (p ^ 2) :=
  t₁ + t₂ + t₁ * t₂ * R t₁ t₂

/-- **Exact Formal-Group Additivity Modulo `p²` (`formal_group_law_exact_additive_mod_p2`):**
Every formal group law `F(t₁, t₂) = t₁ + t₂ + t₁ * t₂ * R(t₁, t₂)` collapses identically
to exact addition `t₁ + t₂` on `FormalKernel p`. -/
theorem formal_group_law_exact_additive_mod_p2 {p : ℕ}
    (R : ZMod (p ^ 2) → ZMod (p ^ 2) → ZMod (p ^ 2))
    (t₁ t₂ : FormalKernel p) :
    formalGroupLaw R t₁.1 t₂.1 = t₁.1 + t₂.1 := by
  unfold formalGroupLaw
  rw [formal_group_product_vanishes_mod_p2 t₁ t₂, zero_mul, add_zero]

/-- Closure of `FormalKernel p` under any formal group law `F(t₁, t₂) = t₁ + t₂ + t₁ * t₂ * R(t₁, t₂)`. -/
theorem formal_group_law_mem_kernel {p : ℕ}
    (R : ZMod (p ^ 2) → ZMod (p ^ 2) → ZMod (p ^ 2))
    (t₁ t₂ : FormalKernel p) :
    (p : ZMod (p ^ 2)) ∣ formalGroupLaw R t₁.1 t₂.1 := by
  rw [formal_group_law_exact_additive_mod_p2]
  exact dvd_add t₁.2 t₂.2

/-- Explicit Weierstrass formal-group collapse modulo `p²`:
all quadratic and higher mixed terms `c₁₁ t₁ t₂ + c₂₁ t₁² t₂ + c₁₂ t₁ t₂² + t₁ t₂ R(t₁, t₂)`
vanish identically on `FormalKernel p`. -/
theorem weierstrass_formal_group_exact_additive_mod_p2 {p : ℕ}
    (c₁₁ c₂₁ c₁₂ : ZMod (p ^ 2))
    (R : ZMod (p ^ 2) → ZMod (p ^ 2) → ZMod (p ^ 2))
    (t₁ t₂ : FormalKernel p) :
    t₁.1 + t₂.1 + c₁₁ * t₁.1 * t₂.1 + c₂₁ * t₁.1 ^ 2 * t₂.1 + c₁₂ * t₁.1 * t₂.1 ^ 2 +
      t₁.1 * t₂.1 * R t₁.1 t₂.1 = t₁.1 + t₂.1 := by
  let R' : ZMod (p ^ 2) → ZMod (p ^ 2) → ZMod (p ^ 2) :=
    fun x y => c₁₁ + c₂₁ * x + c₁₂ * y + R x y
  have hrewrite :
      t₁.1 + t₂.1 + c₁₁ * t₁.1 * t₂.1 + c₂₁ * t₁.1 ^ 2 * t₂.1 + c₁₂ * t₁.1 * t₂.1 ^ 2 +
        t₁.1 * t₂.1 * R t₁.1 t₂.1 = formalGroupLaw R' t₁.1 t₂.1 := by
    unfold formalGroupLaw
    dsimp only [R']
    ring
  rw [hrewrite, formal_group_law_exact_additive_mod_p2]

/-- Every element `t ∈ FormalKernel p` has integer representative `t.val.val` divisible by `p`. -/
private theorem formalKernel_val_dvd {p : ℕ} (hp : 0 < p) (t : FormalKernel p) :
    p ∣ t.1.val := by
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
  rcases t.2 with ⟨u, hu⟩
  have hcast : ((t.1.val : ℕ) : ZMod p) = 0 := by
    have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) hu
    rw [← ZMod.natCast_zmod_val t.1, map_natCast, map_mul, map_natCast, ZMod.natCast_self,
      zero_mul] at h1
    exact h1
  exact (ZMod.natCast_eq_zero_iff t.1.val p).mp hcast

/-- **Exact Additive Group Isomorphism `FormalKernel p ≃+ ZMod p` (`formalKernelAddEquiv`):**
Realizes the formal logarithm `t ↦ (t.val / p : ZMod p)` with explicit inverse
`k ↦ (p * k.val : ZMod (p ^ 2))`. -/
def formalKernelAddEquiv {p : ℕ} (hp : 0 < p) : FormalKernel p ≃+ ZMod p :=
  let invHom : ZMod p ≃+ FormalKernel p :=
    { toFun := fun k => ⟨mulPIncl hp k, ⟨(k.val : ZMod (p ^ 2)), by
        change ((p * k.val : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (k.val : ZMod (p ^ 2))
        rw [Nat.cast_mul]⟩⟩
      invFun := fun t => ((t.1.val / p : ℕ) : ZMod p)
      left_inv := fun k => by
        have : NeZero p := ⟨hp.ne'⟩
        have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
        have hlt : p * k.val < p ^ 2 := by
          rw [sq]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt k) hp
        change ((((p * k.val : ℕ) : ZMod (p ^ 2)).val / p : ℕ) : ZMod p) = k
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left k.val hp, ZMod.natCast_zmod_val]
      right_inv := fun t => by
        have : NeZero p := ⟨hp.ne'⟩
        have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
        have hdvd : p ∣ t.1.val := formalKernel_val_dvd hp t
        have hlt : t.1.val / p < p := by
          have ht : t.1.val < p * p := by rw [← sq]; exact ZMod.val_lt t.1
          exact (Nat.div_lt_iff_lt_mul hp).mpr ht
        apply Subtype.ext
        change ((p * ((t.1.val / p : ℕ) : ZMod p).val : ℕ) : ZMod (p ^ 2)) = t.1
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
      map_add' := fun a b => Subtype.ext (map_add (mulPIncl hp) a b) }
  invHom.symm

/-- Explicit formula for the formal-group logarithm `formalKernelAddEquiv`. -/
theorem formalKernelAddEquiv_apply {p : ℕ} (hp : 0 < p) (t : FormalKernel p) :
    formalKernelAddEquiv hp t = ((t.1.val / p : ℕ) : ZMod p) := rfl

/-- **Formal-Group Linearization Theorem (`formal_group_law_linearized`):**
Under `formalKernelAddEquiv` (`t ↦ t / p mod p`), EVERY formal group law
`F(t₁, t₂) = t₁ + t₂ + t₁ * t₂ * R(t₁, t₂)` on `FormalKernel p` maps to exact addition in
`(ZMod p, +)`. -/
theorem formal_group_law_linearized {p : ℕ} (hp : 0 < p)
    (R : ZMod (p ^ 2) → ZMod (p ^ 2) → ZMod (p ^ 2))
    (t₁ t₂ : FormalKernel p) :
    formalKernelAddEquiv hp ⟨formalGroupLaw R t₁.1 t₂.1, formal_group_law_mem_kernel R t₁ t₂⟩ =
      formalKernelAddEquiv hp t₁ + formalKernelAddEquiv hp t₂ := by
  have heq :
      (⟨formalGroupLaw R t₁.1 t₂.1, formal_group_law_mem_kernel R t₁ t₂⟩ : FormalKernel p) =
        t₁ + t₂ := Subtype.ext (formal_group_law_exact_additive_mod_p2 R t₁ t₂)
  rw [heq, map_add]

/-! ### Two-Clock Lift-Ambiguity Defect & Bijective Sweeping -/

/-- **Two-Clock Lift-Defect Map (`twoClockLiftDefect`):**
For any extension `0 → ZMod m → E → ZMod n → 0`, `n • e` lies inside `range ι`, so
`twoClockLiftDefect ext e : ZMod m` is the unique kernel element satisfying
`ι (twoClockLiftDefect ext e) = n • e` (the exact formal model of `ψ_log(n • P̃)`). -/
noncomputable def twoClockLiftDefect {m n : ℕ} {E : Type*} [AddCommGroup E]
    (ext : AbelianExt (ZMod m) E (ZMod n)) : E →+ ZMod m where
  toFun e := Classical.choose ((ext.exact (n • e)).mp (by
    rw [map_nsmul, zmod_nsmul_self]))
  map_zero' := by
    apply ext.ι_injective
    rw [Classical.choose_spec ((ext.exact (n • (0 : E))).mp (by
      rw [map_nsmul, zmod_nsmul_self])), smul_zero, map_zero]
  map_add' e₁ e₂ := by
    apply ext.ι_injective
    have hspec : ∀ x : E,
        ext.ι (Classical.choose ((ext.exact (n • x)).mp (by
          rw [map_nsmul, zmod_nsmul_self]))) = n • x :=
      fun x => Classical.choose_spec ((ext.exact (n • x)).mp (by
        rw [map_nsmul, zmod_nsmul_self]))
    rw [map_add, hspec (e₁ + e₂), hspec e₁, hspec e₂, smul_add]

/-- Defining equation of `twoClockLiftDefect`: `ι (twoClockLiftDefect ext e) = n • e`. -/
theorem twoClockLiftDefect_spec {m n : ℕ} {E : Type*} [AddCommGroup E]
    (ext : AbelianExt (ZMod m) E (ZMod n)) (e : E) :
    ext.ι (twoClockLiftDefect ext e) = n • e :=
  Classical.choose_spec ((ext.exact (n • e)).mp (by rw [map_nsmul, zmod_nsmul_self]))

/-- Perturbing any lift `pLift : E` by a kernel element `ι u` shifts `twoClockLiftDefect` by `n • u`. -/
theorem twoClockLiftDefect_perturb {m n : ℕ} {E : Type*} [AddCommGroup E]
    (ext : AbelianExt (ZMod m) E (ZMod n)) (pLift : E) (u : ZMod m) :
    twoClockLiftDefect ext (pLift + ext.ι u) = twoClockLiftDefect ext pLift + n • u := by
  apply ext.ι_injective
  rw [twoClockLiftDefect_spec, map_add, twoClockLiftDefect_spec, smul_add, map_nsmul]

/-- The lift defect vanishes identically on the unique canonical order-`n` lift `σ q`. -/
theorem twoClockLiftDefect_canonical_eq_zero {m n : ℕ} (hcop : Nat.Coprime m n)
    {E : Type*} [AddCommGroup E] (ext : AbelianExt (ZMod m) E (ZMod n)) (q : ZMod n) :
    twoClockLiftDefect ext
      (twoClockSection ext (zmod_nsmul_self m) (zmod_nsmul_self n) hcop q) = 0 := by
  apply ext.ι_injective
  rw [twoClockLiftDefect_spec, twoClockSection_nsmul_eq_zero, map_zero]

/-- Multiplication by `n` (`u ↦ n • u`) is a bijection on `ZMod m` whenever `Nat.Coprime m n`. -/
theorem zmod_nsmul_bijective_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    Function.Bijective (fun u : ZMod m => n • u) := by
  have hbn : ((Nat.gcdB m n : ZMod m) * (n : ZMod m)) = 1 := by
    have hbez : ((Nat.gcdA m n * (m : ℤ) + Nat.gcdB m n * (n : ℤ) : ℤ) : ZMod m) = (1 : ZMod m) := by
      rw [bezout_int hcop, Int.cast_one]
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_self, mul_zero, zero_add] at hbez
    exact hbez
  refine Function.bijective_iff_has_inverse.mpr ⟨fun v => (Nat.gcdB m n : ZMod m) * v, ?_, ?_⟩
  · intro u
    dsimp only
    rw [nsmul_eq_mul, ← mul_assoc, hbn, one_mul]
  · intro v
    dsimp only
    rw [nsmul_eq_mul, ← mul_assoc, mul_comm (n : ZMod m), hbn, one_mul]

/-- **Two-Clock Lift-Ambiguity Blindness (`two_clock_lift_perturbation_bijective`):**
For ANY `AbelianExt (ZMod p) E (ZMod n)` with `Nat.Coprime p n` and ANY fixed lift `pLift : E`:
1. Every perturbed point `pLift + ι u` (`u : ZMod p`) projects to the exact same base point `π pLift`,
2. Its formal-group defect shifts by `twoClockLiftDefect ext (pLift + ι u) = twoClockLiftDefect ext pLift + n • u`,
3. `u ↦ n • u` is a bijection on `ZMod p`,
4. `u ↦ twoClockLiftDefect ext (pLift + ι u)` is a **bijection** on `ZMod p` (sweeping 100% of
   `ZMod p`, completely independent of `π pLift`)! -/
theorem two_clock_lift_perturbation_bijective {p n : ℕ} (hcop : Nat.Coprime p n)
    {E : Type*} [AddCommGroup E] (ext : AbelianExt (ZMod p) E (ZMod n)) (pLift : E) :
    (∀ u : ZMod p, ext.π (pLift + ext.ι u) = ext.π pLift) ∧
      (∀ u : ZMod p, twoClockLiftDefect ext (pLift + ext.ι u) = twoClockLiftDefect ext pLift + n • u) ∧
      Function.Bijective (fun u : ZMod p => n • u) ∧
      Function.Bijective (fun u : ZMod p => twoClockLiftDefect ext (pLift + ext.ι u)) ∧
      Set.range (fun u : ZMod p => twoClockLiftDefect ext (pLift + ext.ι u)) = Set.univ := by
  have hπ : ∀ u : ZMod p, ext.π (pLift + ext.ι u) = ext.π pLift := fun u => by
    rw [map_add, ext.π_comp_ι, add_zero]
  have hpert : ∀ u : ZMod p,
      twoClockLiftDefect ext (pLift + ext.ι u) = twoClockLiftDefect ext pLift + n • u :=
    twoClockLiftDefect_perturb ext pLift
  have hnbij : Function.Bijective (fun u : ZMod p => n • u) :=
    zmod_nsmul_bijective_of_coprime hcop
  have hbij : Function.Bijective (fun u : ZMod p => twoClockLiftDefect ext (pLift + ext.ι u)) := by
    have hfun : (fun u : ZMod p => twoClockLiftDefect ext (pLift + ext.ι u)) =
        (fun v : ZMod p => twoClockLiftDefect ext pLift + v) ∘ (fun u : ZMod p => n • u) := by
      funext u; exact hpert u
    rw [hfun]
    exact (Equiv.addLeft (twoClockLiftDefect ext pLift)).bijective.comp hnbij
  refine ⟨hπ, hpert, hnbij, hbij, Set.range_eq_univ.mpr hbij.2⟩

/-- Finite-cardinality form of lift-perturbation blindness: for `[NeZero p]` and `Nat.Coprime p n`,
perturbing any lift `pLift` across `u ∈ ZMod p` achieves all `p / p` distinct values of `ZMod p`. -/
theorem two_clock_lift_perturbation_card_eq_p {p n : ℕ} [NeZero p] (hcop : Nat.Coprime p n)
    {E : Type*} [AddCommGroup E] (ext : AbelianExt (ZMod p) E (ZMod n)) (pLift : E) :
    (Finset.univ.image (fun u : ZMod p => twoClockLiftDefect ext (pLift + ext.ι u))).card = p := by
  have hbij := (two_clock_lift_perturbation_bijective hcop ext pLift).2.2.2.1
  rw [Finset.card_image_of_injective _ hbij.1, Finset.card_univ, ZMod.card]

/-! ## Section 4 — Bitcoin `secp256k1` Two-Clock Instantiation & Contrast -/

/-- **Bitcoin `secp256k1` Coprimality (`secp256k1_coprime_p_n`):**
Because `Secp256k1.p` and `Secp256k1.n` are distinct primes (`p_prime`, `n_prime`, `n_ne_p`),
Bitcoin's field clock `p` and group-order clock `n` are coprime (`gcd(p, n) = 1`). -/
theorem secp256k1_coprime_p_n : Nat.Coprime Secp256k1.p Secp256k1.n :=
  (Nat.coprime_primes Secp256k1.p_prime Secp256k1.n_prime).mpr Secp256k1.n_ne_p.symm

/-- **Arbitrary-Precision `secp256k1` Coprimality (`secp256k1_coprime_p_pow_n`):**
For every `r : ℕ`, `gcd(p^r, n) = 1` on Bitcoin's `secp256k1`. -/
theorem secp256k1_coprime_p_pow_n (r : ℕ) : Nat.Coprime (Secp256k1.p ^ r) Secp256k1.n :=
  secp256k1_coprime_p_n.pow_left r

/-- **Bitcoin `secp256k1` Arbitrary-Precision Hensel Tower Splitting (`secp256k1_padic_tower_splits`):**
For EVERY precision level `r : ℕ` (in particular every `r ≥ 1`) and EVERY `ℤ/p^rℤ` elliptic-curve
lift extension `0 → ZMod (p^r) → E → ZMod n → 0` of `secp256k1`:
1. The extension splits unconditionally as `E ≃+ ZMod (p^r) × ZMod n`,
2. The unique order-`n` subgroup equals `Set.range σ`,
3. Every group homomorphism `φ : E →+ ZMod (p^r)` vanishes identically on the canonical
   order-`n` lift `σ`,
4. `Hom(ZMod n, ZMod (p^r)) = 0`, and
5. Multiplying any lift of a non-identity point by `Secp256k1.p` misses the formal-group kernel. -/
theorem secp256k1_padic_tower_splits (r : ℕ) {E : Type*} [AddCommGroup E]
    (ext : AbelianExt (ZMod (Secp256k1.p ^ r)) E (ZMod Secp256k1.n)) :
    let hcop_r : Nat.Coprime (Secp256k1.p ^ r) Secp256k1.n := secp256k1_coprime_p_pow_n r
    let σ := twoClockSection ext
      (zmod_nsmul_self (Secp256k1.p ^ r)) (zmod_nsmul_self Secp256k1.n) hcop_r
    ext.Splits ∧
      Nonempty (E ≃+ ZMod (Secp256k1.p ^ r) × ZMod Secp256k1.n) ∧
      (∀ e : E, e ∈ Set.range σ ↔ Secp256k1.n • e = 0) ∧
      (∀ φ : E →+ ZMod (Secp256k1.p ^ r), ∀ q : ZMod Secp256k1.n, φ (σ q) = 0) ∧
      (∀ ψ : ZMod Secp256k1.n →+ ZMod (Secp256k1.p ^ r), ∀ q : ZMod Secp256k1.n, ψ q = 0) ∧
      (∀ e : E, ext.π e ≠ 0 → Secp256k1.p • e ∉ Set.range ext.ι) := by
  have h := padic_hensel_tower_splitting secp256k1_coprime_p_n r ext
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- **Bitcoin `secp256k1` `p`-adic Smart-Attack Obstruction (`secp256k1_padic_smart_obstruction`):**
For EVERY first-order `ℤ/p²ℤ` formal-group extension `0 → ZMod p → E → ZMod n → 0` of
Bitcoin's `secp256k1`:
1. `E` splits unconditionally as `ZMod p × ZMod n` via the unique order-`n` section `σ`,
2. Every homomorphism `φ : E →+ ZMod p` vanishes identically on `σ`,
3. Multiplication by `Secp256k1.p` misses `range ι` on every non-identity point (`0%` hit rate),
4. On the canonical lift `σ`, `twoClockLiftDefect` vanishes identically (`0` signal), and
5. For ANY lift `pLift : E`, perturbing by `ι u` (`u : ZMod p`) sweeps `twoClockLiftDefect`
   bijectively across 100% (`Secp256k1.p / Secp256k1.p`) of `ZMod Secp256k1.p`! -/
theorem secp256k1_padic_smart_obstruction {E : Type*} [AddCommGroup E]
    (ext : AbelianExt (ZMod Secp256k1.p) E (ZMod Secp256k1.n)) :
    let σ := twoClockSection ext
      (zmod_nsmul_self Secp256k1.p) (zmod_nsmul_self Secp256k1.n) secp256k1_coprime_p_n
    ext.Splits ∧
      Nonempty (E ≃+ ZMod Secp256k1.p × ZMod Secp256k1.n) ∧
      (∀ φ : E →+ ZMod Secp256k1.p, ∀ q : ZMod Secp256k1.n, φ (σ q) = 0) ∧
      (∀ e : E, ext.π e ≠ 0 → Secp256k1.p • e ∉ Set.range ext.ι) ∧
      (∀ q : ZMod Secp256k1.n, twoClockLiftDefect ext (σ q) = 0) ∧
      (∀ pLift : E, Function.Bijective (fun u : ZMod Secp256k1.p =>
          twoClockLiftDefect ext (pLift + ext.ι u)) ∧
        (Finset.univ.image (fun u : ZMod Secp256k1.p =>
          twoClockLiftDefect ext (pLift + ext.ι u))).card = Secp256k1.p) := by
  have hsp := two_clock_extension_splits ext
    (zmod_nsmul_self Secp256k1.p) (zmod_nsmul_self Secp256k1.n) secp256k1_coprime_p_n
  refine ⟨hsp.1, hsp.2.2.2.2.2,
    fun φ => (two_clock_hom_to_kernel_vanishes_on_canonical_lift ext
      (zmod_nsmul_self Secp256k1.p) (zmod_nsmul_self Secp256k1.n) secp256k1_coprime_p_n φ).1,
    fun e hne => two_clock_mul_m_misses_kernel ext (zmod_nsmul_self Secp256k1.n)
      secp256k1_coprime_p_n hne,
    twoClockLiftDefect_canonical_eq_zero secp256k1_coprime_p_n ext,
    fun pLift => ⟨(two_clock_lift_perturbation_bijective secp256k1_coprime_p_n ext pLift).2.2.2.1,
      two_clock_lift_perturbation_card_eq_p secp256k1_coprime_p_n ext pLift⟩⟩

/-- **Direct Concrete-Subgroup Instantiation on Bitcoin's `Secp256k1.Subgroup`
(`secp256k1_subgroup_padic_tower_splits`):**
Because `Secp256k1.n_nsmul_subgroup` certifies `Secp256k1.n • P = 0` for every point `P` of
Bitcoin's actual Weierstrass subgroup `⟨G⟩ ⊆ secp256k1(𝔽_p)`, EVERY finite-precision `p`-adic
extension `0 → ZMod (p^r) → E → Secp256k1.Subgroup → 0` splits uniquely as
`E ≃+ ZMod (p^r) × Secp256k1.Subgroup`, every homomorphism into `ZMod (p^r)` vanishes on the
canonical lift of `⟨G⟩`, and `Secp256k1.p • gLift ∉ Set.range ext.ι` for every lift `gLift` of
Bitcoin's base point `Secp256k1.gen`. -/
theorem secp256k1_subgroup_padic_tower_splits (r : ℕ) {E : Type*} [AddCommGroup E]
    (ext : AbelianExt (ZMod (Secp256k1.p ^ r)) E Secp256k1.Subgroup) :
    let hcop_r : Nat.Coprime (Secp256k1.p ^ r) Secp256k1.n := secp256k1_coprime_p_pow_n r
    let σ := twoClockSection ext
      (zmod_nsmul_self (Secp256k1.p ^ r)) Secp256k1.n_nsmul_subgroup hcop_r
    ext.Splits ∧
      Nonempty (E ≃+ ZMod (Secp256k1.p ^ r) × Secp256k1.Subgroup) ∧
      (∀ e : E, e ∈ Set.range σ ↔ Secp256k1.n • e = 0) ∧
      (∀ φ : E →+ ZMod (Secp256k1.p ^ r), ∀ P : Secp256k1.Subgroup, φ (σ P) = 0) ∧
      (∀ gLift : E, ext.π gLift = Secp256k1.gen → Secp256k1.p • gLift ∉ Set.range ext.ι) := by
  have hcop_r : Nat.Coprime (Secp256k1.p ^ r) Secp256k1.n := secp256k1_coprime_p_pow_n r
  have hsp := two_clock_extension_splits ext
    (zmod_nsmul_self (Secp256k1.p ^ r)) Secp256k1.n_nsmul_subgroup hcop_r
  refine ⟨hsp.1, hsp.2.2.2.2.2,
    two_clock_unique_order_n_subgroup ext
      (zmod_nsmul_self (Secp256k1.p ^ r)) Secp256k1.n_nsmul_subgroup hcop_r,
    fun φ => (two_clock_hom_to_kernel_vanishes_on_canonical_lift ext
      (zmod_nsmul_self (Secp256k1.p ^ r)) Secp256k1.n_nsmul_subgroup hcop_r φ).1,
    fun gLift hG => two_clock_mul_m_misses_kernel ext Secp256k1.n_nsmul_subgroup
      secp256k1_coprime_p_n (by rw [hG]; exact Secp256k1.gen_ne_zero)⟩

/-- **Unified `p`-adic Two-Clock Phase-Separation Dichotomy (`padic_two_clock_dichotomy`):**
Places the one-clock (`n = p`) collapse and two-clock (`Nat.Coprime p n`) obstruction side by side
for any prime `p`:
1. **One-Clock (`n = p`):** There exists a non-split extension (`oneClockNonSplitExt hp` on
   `ZMod (p ^ 2)`) whose lift-invariant Smart extraction recovers `k` with 100% accuracy in one
   field division `smartExtract pLift * (smartExtract gLift)⁻¹ = k` for every generator
   `π gLift ≠ 0`.
2. **Two-Clock (`Nat.Coprime p n`):** For EVERY precision `r : ℕ` and EVERY extension
   `0 → ZMod (p^r) → E → ZMod n → 0`, the extension splits unconditionally as
   `ZMod (p^r) × ZMod n`, every homomorphism `E →+ ZMod (p^r)` vanishes identically on the
   canonical order-`n` lift, and `p • e` misses the formal-group kernel on every non-identity point. -/
theorem padic_two_clock_dichotomy.{u} {p : ℕ} (hp : Nat.Prime p) :
    (¬ (oneClockNonSplitExt hp).Splits ∧
      ∀ (gLift : ZMod (p ^ 2)), (oneClockNonSplitExt hp).π gLift ≠ 0 →
        ∀ (k : ZMod p) (pLift : ZMod (p ^ 2)),
          (oneClockNonSplitExt hp).π pLift = k • (oneClockNonSplitExt hp).π gLift →
            smartExtract (oneClockNonSplitExt hp) pLift *
              (smartExtract (oneClockNonSplitExt hp) gLift)⁻¹ = k) ∧
    (∀ (n r : ℕ) (hcop : Nat.Coprime p n),
      ∀ (E : Type u) [AddCommGroup E] (ext : AbelianExt (ZMod (p ^ r)) E (ZMod n)),
        ext.Splits ∧
          Nonempty (E ≃+ ZMod (p ^ r) × ZMod n) ∧
          (∀ φ : E →+ ZMod (p ^ r), ∀ q : ZMod n,
            φ (twoClockSection ext (zmod_nsmul_self (p ^ r)) (zmod_nsmul_self n)
              (hcop.pow_left r) q) = 0) ∧
          (∀ e : E, ext.π e ≠ 0 → p • e ∉ Set.range ext.ι)) := by
  refine ⟨⟨one_clock_extension_nonsplit hp, ?_⟩, ?_⟩
  · intro gLift hG k pLift hP
    have hne : smartExtract (oneClockNonSplitExt hp) gLift ≠ 0 := by
      rw [smartExtract_oneClockNonSplitExt hp gLift]
      exact hG
    exact (one_clock_smart_exact_recovery hp (oneClockNonSplitExt hp)).2.2.2 gLift hne k pLift hP
  · intro n r hcop E _ ext
    have h := padic_hensel_tower_splitting hcop r ext
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

end RhoFloor.PadicTwoClockFloor
