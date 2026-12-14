module

public import Mathlib
public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.Frontier.Track21
public import RhoFloor.Frontier.Track22

/-!
# Track 27 Frontier Formalization:
## `libsecp256k1` Projective/Jacobian Genus-0 Jacobi Floors, 2-Party Additively Shared BIP-340 Public-Key ECDLP (`E1` Only, Zero `G4`), & Public-Key BIP-32 `xpub` / MuSig2 / FROST / Adaptor Corollaries

Every theorem in this module is **100% UNCONDITIONAL** (zero unproved analytic, primality,
cofactor, `E1`, or `G4` hypotheses; placeholder-free, kernel-verified, zero kernel-bypass or
heartbeat overrides; standard Lean foundations strictly within `[propext, Classical.choice, Quot.sound]`):

1. **Section 1 (Front A) — `libsecp256k1` Projective `(X : Z)` & Jacobian `(X : Y : Z)` Point
   Validation via Elementary Genus-0 Jacobi Sums (ZERO Stepanov, ZERO Weil, ZERO `G4`!):**
   * Vanishing implication (`χ(β) ≠ 1 ⟹ ∑ χ(x) χ₂(x³ + 7) = 0`, covering 2/3 of characters by
     cyclicity of `(ZMod p)ˣ`) and uniform 3-Jacobi-sum ceiling `‖∑ χ(x) χ₂(x³ + 7)‖ ≤ 3 √p`
     for ALL `p - 1` multiplicative characters `χ : MulChar (ZMod p) ℂ` (including `χ = 1` and
     `χ = χ₂`), using ONLY elementary Gauss/Jacobi sums!
   * Multiplicative Parseval operator-norm engine yielding `HasOpNormLe ≤ 3 √p` for projective
     `(X, Z) ↦ isValidSecpX(X / Z)` and `HasOpNormLe ≤ 3 √2 √p` for Jacobian
     `(X, Z) ↦ isValidSecpX(X / Z²)`, with kernel-verified non-cubicity `∀ x, x³ + 7 ≠ 0`
     making BOTH literal unweighted `±1` sign matrices!
   * Unconditional exponential sign-rank / weight / `MAJ` bounds, linear `UPP` bounds, and concrete
     `THR_s ∘ THR` gate floors:
     - **Projective `X / Z`:** `2^126 < signRank`, `127 ≤ UPP` on `(ZMod p)ˣ`; `2^125 < signRank`,
       `126 ≤ UPP`, `2^118 < THR_W ∘ RealLTF`, `2^118 < MAJ_s ∘ evalLTF` (510-bit), **`57 ≤ THR_s ∘ THR`** (`Cube 255`).
     - **Jacobian `X / Z²`:** `2^125 < signRank`, `126 ≤ UPP` on `(ZMod p)ˣ`; `2^124 < signRank`,
       `125 ≤ UPP`, `2^118 < THR_W ∘ RealLTF`, `2^118 < MAJ_s ∘ evalLTF` (510-bit), **`57 ≤ THR_s ∘ THR`** (`Cube 255`).

2. **Section 2 (Front B) — 2-Party Additively Shared BIP-340 Public-Key ECDLP (`x(kG) = u + v mod p`)
   via Track 21's Already-Proved Unconditional `E1` + Track 22's `sineMask` (ZERO `G4`!):**
   * Works for EVERY total Boolean extension `F` that recovers `lsb(k)` or the upper-half predicate
     `msb(k) := decide (n < 2 * k.val)` (distinct from the highest binary bit of a fixed-width
     encoding) of the canonical even-`y` BIP-340 secret key `k` whenever `u + v = x(k • G)` is a
     valid curve abscissa (completely unconstrained on invalid/non-residue pairs `u + v`!).
   * **Literal Bitcoin `secp256k1` (`lsb(k)` AND `2k > n` upper-half `msb(k)`, ZERO hypotheses!):**
     `2^123 < signRank`, `124 ≤ UPP` (`ZMod p`); `2^122 < signRank`, `123 ≤ UPP`,
     `3 * 2^115 < THR_W ∘ RealLTF` (`> 2^116`), `3 * 2^115 < MAJ_s ∘ evalLTF` (510-bit),
     **`57 ≤ THR_s ∘ THR`** (`Cube 255`).
   * **Literal `NIST P-521` (`lsb(k)` AND `2k > n` upper-half `msb(k)`, ZERO hypotheses via ECPP):**
     `2^255 < signRank`, `256 ≤ UPP` (`ZMod p521_p`); `2^254 < signRank`, `255 ≤ UPP`,
     `2^248 < THR_W ∘ RealLTF`, `2^248 < MAJ_s ∘ evalLTF` (1040-bit), **`102 ≤ THR_s ∘ THR`** (`Cube 520`).

3. **Section 3 (Front C) — Universal Bijection-Invariance Transport & 100% Unconditional Public-Key
   BIP-32 `xpub`, MuSig2, FROST, & Schnorr Adaptor Corollaries (ZERO Hypotheses!):**
   * Formalizes exact invariance of `HasOpNormLe`, `signRank`, `UPP` depth, `THR_W ∘ RealLTF`,
     `MAJ_s ∘ RealLTF`, and `THR_s ∘ THR` under arbitrary input bijections `eX : X' ≃ X, eY : Y' ≃ Y`.
   * Instantiates verbatim zero-hypothesis floors on literal public-key group domains `affCurve.Point`
     (including the identity point `0 = 0 • G`, with coordinate projections totalized to `0` at `∞`):
     - **Bitcoin `secp256k1`:** BIP-32 `xpub` `(P₀, t) ↦ P₀ + t • G` AND MuSig2/FROST
       `(P₁, P₂) ↦ c₁ • P₁ + c₂ • P₂ + Q₀` (`∀ c₁ ≠ 0, c₂ ≠ 0, Q₀`): full-domain `2^124 / 2^125`
       sign-rank & `125 / 126` `UPP`, plus restricted `2^117` `THR_W` & **`57 ≤ THR_s ∘ THR`**;
       Schnorr adaptor `R + T` exports full-domain `2^124 / 2^125` & `125 / 126`.
     - **Literal `NIST P-521`:** BIP-32 `xpub` exports full-domain `2^257` & `258` plus restricted
       `2^256`, `2^248` / `9·2^246` `THR_W`, & **`102 / 103 ≤ THR_s ∘ THR`**; fixed-coefficient
       MuSig2/FROST/adaptor exports full-domain `2^257 < signRank` & `258 ≤ UPP` on `E × E`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 65536
set_option linter.concreteInstances false

namespace RhoFloor.Frontier.Track27

open scoped BigOperators Matrix
open Finset
open RhoFloor.Primality
open RhoFloor.CircuitDefs
open RhoFloor.FormulaHittingFloor
open RhoFloor.GoldreichLevin
open RhoFloor.PTFFloor
open RhoFloor.ForsterSignRankFloor
open RhoFloor.WeilCharSumEngine
open RhoFloor.FixedGenWeilTransferFloor
open RhoFloor.Secp256k1

/-! ## Section 1 (Front A): Elementary Genus-0 Jacobi-Sum Engine & `libsecp256k1` Projective / Jacobian Point-Validation Floors (ZERO Stepanov, ZERO Weil, ZERO `G4`) -/

section Section1FrontAProjectiveJacobianJacobi

/-! ### 1A. Elementary Genus-0 Jacobi-Sum Norm Bound & Exact 2/3 Vanishing on `y² = x³ + b` -/

/-- Complex lift of the Legendre quadratic character `χ₂ : MulChar (ZMod p) ℂ`. -/
noncomputable def quadCharC (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

lemma quadCharC_apply {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    quadCharC p x = (quadraticChar (ZMod p) x : ℂ) := rfl

lemma quadCharC_ne_one {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    quadCharC p ≠ 1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  have hne : quadraticChar (ZMod p) ≠ 1 := quadraticChar_ne_one hchar
  exact (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr hne

lemma quadCharC_inv {p : ℕ} [Fact p.Prime] :
    (quadCharC p)⁻¹ = quadCharC p := by
  ext u
  rw [MulChar.inv_apply_eq_inv', quadCharC_apply]
  have hu : (u : ZMod p) ≠ 0 := u.ne_zero
  have hsq : (quadraticChar (ZMod p) (u : ZMod p) : ℤ) ^ 2 = 1 := quadraticChar_sq_one hu
  have hsqC : (quadraticChar (ZMod p) (u : ZMod p) : ℂ) ^ 2 = 1 := by exact_mod_cast hsq
  have hmul : (quadraticChar (ZMod p) (u : ZMod p) : ℂ) *
      (quadraticChar (ZMod p) (u : ZMod p) : ℂ) = 1 := by simpa [sq] using hsqC
  exact inv_eq_of_mul_eq_one_right hmul

lemma norm_mulChar_apply_le_one {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (x : ZMod p) :
    ‖χ x‖ ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; rw [χ.map_zero, norm_zero]; norm_num
  · have hu : IsUnit x := isUnit_iff_ne_zero.mpr hx
    have hmem := χ.apply_mem_rootsOfUnity hu.unit
    have h1 : ‖(MulChar.equivToUnitHom χ hu.unit : ℂ)‖ = 1 :=
      Complex.norm_eq_one_of_mem_rootsOfUnity hmem
    have heq : (MulChar.equivToUnitHom χ hu.unit : ℂ) = χ x := by
      simp [MulChar.coe_equivToUnitHom]
    rw [← heq, h1]

/-- **Universal Elementary Genus-0 Jacobi-Sum Norm Bound (ZERO Weil, ZERO Stepanov!):**
For ANY odd prime `p ≥ 3` and ANY multiplicative character `α : MulChar (ZMod p) ℂ`
(including BOTH degenerate cases `α = 1` and `α = χ₂`!),
`‖jacobiSum α (quadCharC p)‖ ≤ √p`. -/
theorem norm_jacobiSum_quadCharC_le {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (α : MulChar (ZMod p) ℂ) :
    ‖jacobiSum α (quadCharC p)‖ ≤ Real.sqrt (p : ℝ) := by
  have hχ2_ne : quadCharC p ≠ 1 := quadCharC_ne_one hp3
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ p by omega))
  by_cases hα1 : α = 1
  · subst hα1
    rw [jacobiSum_one_nontrivial hχ2_ne, norm_neg, norm_one]
    exact h1_le_sqrt
  · by_cases hprod1 : α * quadCharC p = 1
    · have hα_eq : α = quadCharC p := by
        have h1 : α = (quadCharC p)⁻¹ := eq_inv_of_mul_eq_one_left hprod1
        rwa [quadCharC_inv] at h1
      subst hα_eq
      have hinv : jacobiSum (quadCharC p) (quadCharC p) =
          jacobiSum (quadCharC p) (quadCharC p)⁻¹ := by rw [quadCharC_inv]
      rw [hinv, jacobiSum_nontrivial_inv hχ2_ne, norm_neg]
      exact (norm_mulChar_apply_le_one (quadCharC p) (-1)).trans h1_le_sqrt
    · have hchar_ne : ringChar ℂ ≠ ringChar (ZMod p) := by
        rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]; omega
      have hmul := jacobiSum_mul_jacobiSum_inv hchar_ne hα1 hχ2_ne hprod1
      rw [ZMod.card] at hmul
      have hconj : jacobiSum α⁻¹ (quadCharC p)⁻¹ = starRingEnd ℂ (jacobiSum α (quadCharC p)) := by
        unfold jacobiSum
        rw [map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_mul, ← MulChar.star_apply', ← MulChar.star_apply']
        rfl
      rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hmul
      have hsq : ‖jacobiSum α (quadCharC p)‖ ^ 2 = (p : ℝ) := by
        exact_mod_cast hmul
      have hnorm : ‖jacobiSum α (quadCharC p)‖ = Real.sqrt (p : ℝ) := by
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      exact hnorm.le

/-- **Exact 2/3 Vanishing Theorem for `y² = x³ + b` Multiplicative Character Sums:**
Whenever `ω : ZMod p` satisfies `ω ^ 3 = 1` and `χ ω ≠ 1`, the multiplicative DFT of
`x ↦ χ₂(x³ + b)` vanishes IDENTICALLY! -/
theorem mulChar_cubic_quadChar_sum_eq_zero_of_apply_ne_one
    {p : ℕ} [Fact p.Prime] (b ω : ZMod p) (hω3 : ω ^ 3 = 1)
    (χ : MulChar (ZMod p) ℂ) (hχω : χ ω ≠ 1) :
    (∑ x : ZMod p, χ x * (quadraticChar (ZMod p) (x ^ 3 + b) : ℂ)) = 0 := by
  have hω_ne : ω ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide : 3 ≠ 0)] at hω3; exact zero_ne_one hω3
  have hshift : (∑ x : ZMod p, χ x * (quadraticChar (ZMod p) (x ^ 3 + b) : ℂ)) =
      χ ω * ∑ x : ZMod p, χ x * (quadraticChar (ZMod p) (x ^ 3 + b) : ℂ) := by
    rw [Finset.mul_sum]
    refine (Equiv.sum_comp (Equiv.mulLeft₀ ω hω_ne)
      (fun x => χ x * (quadraticChar (ZMod p) (x ^ 3 + b) : ℂ))).symm.trans ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.mulLeft₀_apply, map_mul, mul_pow, hω3, one_mul, mul_assoc]
  have hfac : (χ ω - 1) * (∑ x : ZMod p, χ x * (quadraticChar (ZMod p) (x ^ 3 + b) : ℂ)) = 0 := by
    linear_combination -hshift
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hχω)

/-- Helper: cyclic generator of `(ZMod p)ˣ` gives an explicit isomorphism `ZMod (p - 1) ≃ (ZMod p)ˣ`. -/
private lemma exists_units_gen_equiv {p : ℕ} [hp : Fact p.Prime] :
    ∃ (g : (ZMod p)ˣ) (e : ZMod (p - 1) ≃ (ZMod p)ˣ),
      orderOf g = p - 1 ∧
      (∀ a : ZMod (p - 1), e a = g ^ a.val) ∧
      (∀ a b : ZMod (p - 1), e (a + b) = e a * e b) ∧
      (∀ a : ZMod (p - 1), e (-a) = (e a)⁻¹) ∧
      e 0 = 1 := by
  have hm_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have : NeZero (p - 1) := ⟨hm_pos.ne'⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard_u : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [Fintype.card_units, ZMod.card]
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_u]
  have hpow_mod : ∀ k : ℕ, g ^ (k % (p - 1)) = g ^ k := fun k => by
    rw [← hord, pow_mod_orderOf]
  have hinj : Function.Injective (fun a : ZMod (p - 1) => g ^ a.val) := by
    intro a b hab
    have h1 : a.val % orderOf g = b.val % orderOf g :=
      (pow_inj_mod (x := g) (n := a.val) (m := b.val)).mp hab
    rw [hord, Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] at h1
    exact ZMod.val_injective (p - 1) h1
  have hbij : Function.Bijective (fun a : ZMod (p - 1) => g ^ a.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [ZMod.card, hcard_u]⟩
  let e : ZMod (p - 1) ≃ (ZMod p)ˣ := Equiv.ofBijective _ hbij
  have hadd : ∀ a b : ZMod (p - 1), e (a + b) = e a * e b := fun a b => by
    change g ^ (a + b).val = g ^ a.val * g ^ b.val
    rw [ZMod.val_add, hpow_mod, pow_add]
  have h0 : e 0 = 1 := by change g ^ (0 : ZMod (p - 1)).val = 1; simp
  have hneg : ∀ a : ZMod (p - 1), e (-a) = (e a)⁻¹ := fun a => by
    apply eq_inv_of_mul_eq_one_left
    rw [← hadd, neg_add_cancel, h0]
  exact ⟨g, e, hord, fun _ => rfl, hadd, hneg, h0⟩

/-- Construct a `MulChar (ZMod p) ℂ` from any frequency `j : ZMod (p - 1)` relative to a cyclic
equivalence `e : ZMod (p - 1) ≃ (ZMod p)ˣ` satisfying `e (a + b) = e a * e b`. -/
private noncomputable def mulCharOfFreq {p : ℕ} [hp : Fact p.Prime]
    (e : ZMod (p - 1) ≃ (ZMod p)ˣ) (hadd : ∀ a b, e (a + b) = e a * e b)
    (j : ZMod (p - 1)) : MulChar (ZMod p) ℂ := by
  have : NeZero (p - 1) := ⟨(Nat.sub_pos_of_lt hp.out.one_lt).ne'⟩
  let φ : (ZMod p)ˣ →* ℂˣ :=
    { toFun := fun u =>
        Units.mk0 (ZMod.stdAddChar (j * e.symm u) : ℂ) (by
          rw [ZMod.stdAddChar_apply]; exact Circle.coe_ne_zero _)
      map_one' := by
        ext
        have h0 : e.symm 1 = 0 := by
          apply e.injective
          have he0 : e 0 = 1 := by
            have := hadd 0 0; rw [add_zero] at this
            exact mul_left_cancel (this.symm.trans (mul_one (e 0)).symm)
          rw [e.apply_symm_apply, he0]
        simp [h0]
      map_mul' := fun u v => by
        ext
        have hsym : e.symm (u * v) = e.symm u + e.symm v := by
          apply e.injective
          rw [e.apply_symm_apply, hadd, e.apply_symm_apply, e.apply_symm_apply]
        simp only [Units.val_mk0, Units.val_mul, hsym, mul_add, AddChar.map_add_eq_mul] }
  exact MulChar.ofUnitHom φ

private lemma mulCharOfFreq_apply_unit {p : ℕ} [hp : Fact p.Prime]
    (e : ZMod (p - 1) ≃ (ZMod p)ˣ) (hadd : ∀ a b, e (a + b) = e a * e b)
    (j a : ZMod (p - 1)) :
    have : NeZero (p - 1) := ⟨(Nat.sub_pos_of_lt hp.out.one_lt).ne'⟩
    mulCharOfFreq e hadd j ((e a : (ZMod p)ˣ) : ZMod p) = (ZMod.stdAddChar (j * a) : ℂ) := by
  have : NeZero (p - 1) := ⟨(Nat.sub_pos_of_lt hp.out.one_lt).ne'⟩
  simp [mulCharOfFreq, MulChar.ofUnitHom_eq]

/-- **Master Elementary Genus-0 3-Jacobi-Sum Bound (`p ≡ 1 (mod 3)`, `b ≠ 0`):**
For EVERY prime `p ≥ 3` with `3 ∣ p - 1`, EVERY `b : ZMod p` with `b ≠ 0`, and EVERY
multiplicative character `χ : MulChar (ZMod p) ℂ` (ALL `p - 1` characters, including `χ = 1`
and `χ = χ₂` — ZERO Weil, ZERO Stepanov, ZERO Hasse!):
`‖∑ x : ZMod p, χ x * χ₂(x³ + b)‖ ≤ 3 √p`! -/
theorem norm_mulChar_cubic_quadChar_sum_le
    {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (hdvd3 : 3 ∣ p - 1)
    {b : ZMod p} (hb : b ≠ 0) (χ : MulChar (ZMod p) ℂ) :
    ‖∑ x : ZMod p, χ x * (quadraticChar (ZMod p) (x ^ 3 + b) : ℂ)‖ ≤ 3 * Real.sqrt (p : ℝ) := by
  have hm_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have : NeZero (p - 1) := ⟨hm_pos.ne'⟩
  obtain ⟨g, e, hord, he_val, hadd, _, _⟩ := exists_units_gen_equiv (p := p)
  let q3 : ℕ := (p - 1) / 3
  have h3q : 3 * q3 = p - 1 := Nat.mul_div_cancel' hdvd3
  let ωu : (ZMod p)ˣ := g ^ q3
  have hωu3 : ωu ^ 3 = 1 := by
    dsimp only [ωu]; rw [← pow_mul, mul_comm, h3q, ← hord, pow_orderOf_eq_one]
  have hω3 : ((ωu : ZMod p)) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hωu3, Units.val_one]
  by_cases hχω : χ (ωu : ZMod p) ≠ 1
  · rw [mulChar_cubic_quadChar_sum_eq_zero_of_apply_ne_one b (ωu : ZMod p) hω3 χ hχω, norm_zero]
    positivity
  · push Not at hχω
    have hg_gen : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g := fun u => by
      have h1 : e (e.symm u) = u := e.apply_symm_apply u
      rw [he_val] at h1
      exact ⟨((e.symm u).val : ℤ), by change g ^ ((e.symm u).val : ℤ) = u; rw [zpow_natCast]; exact h1⟩
    have hg_e1 : g = e (1 : ZMod (p - 1)) := by
      rw [he_val]
      have h1val : (1 : ZMod (p - 1)).val = 1 := ZMod.val_one'' (by omega)
      rw [h1val, pow_one]
    have hχg_pow : (χ (g : ZMod p)) ^ q3 = 1 := by
      have h1 : (χ (g : ZMod p)) ^ q3 = χ ((g ^ q3 : (ZMod p)ˣ) : ZMod p) := by
        rw [Units.val_pow_eq_pow_val, map_pow]
      rw [h1]; exact hχω
    have hprim_m : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((p - 1 : ℕ) : ℂ))) (p - 1) :=
      Complex.isPrimitiveRoot_exp (p - 1) hm_pos.ne'
    have hχg_pow_m : (χ (g : ZMod p)) ^ (p - 1) = 1 := by
      rw [← h3q, mul_comm, pow_mul, hχg_pow, one_pow]
    obtain ⟨k, _, hk_eq⟩ := hprim_m.eq_pow_of_pow_eq_one hχg_pow_m
    have h3_dvd_k : 3 ∣ k := by
      have hpow_q3 : (Complex.exp (2 * Real.pi * Complex.I / ((p - 1 : ℕ) : ℂ))) ^ (k * q3) = 1 := by
        rw [pow_mul, hk_eq, hχg_pow]
      have hdvd_m : (p - 1) ∣ k * q3 := hprim_m.dvd_of_pow_eq_one _ hpow_q3
      rcases hdvd_m with ⟨r, hr⟩
      have hq3_pos : 0 < q3 := by omega
      have hkr : k = 3 * r := by
        have h1 : q3 * k = q3 * (3 * r) := by
          calc q3 * k = k * q3 := mul_comm _ _
            _ = (p - 1) * r := hr
            _ = (3 * q3) * r := by rw [← h3q]
            _ = q3 * (3 * r) := by ring
        exact Nat.eq_of_mul_eq_mul_left hq3_pos h1
      exact ⟨r, hkr⟩
    rcases h3_dvd_k with ⟨k0, rfl⟩
    let ρ : MulChar (ZMod p) ℂ := mulCharOfFreq e hadd (k0 : ZMod (p - 1))
    have hρ3_eq : ρ ^ 3 = χ := by
      rw [MulChar.eq_iff hg_gen, MulChar.pow_apply' ρ (by decide : 3 ≠ 0)]
      have hρg : ρ (g : ZMod p) =
          Complex.exp (2 * Real.pi * Complex.I * (k0 : ℂ) / ((p - 1 : ℕ) : ℂ)) := by
        rw [hg_e1, mulCharOfFreq_apply_unit e hadd (k0 : ZMod (p - 1)) 1, mul_one]
        rw [← Int.cast_natCast k0, ZMod.stdAddChar_coe]
        congr 1
      rw [hρg, ← Complex.exp_nat_mul, ← hk_eq, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    let ψ₃ : MulChar (ZMod p) ℂ := mulCharOfFreq e hadd (q3 : ZMod (p - 1))
    have hψ3_g : ψ₃ (g : ZMod p) =
        Complex.exp (2 * Real.pi * Complex.I / (3 : ℂ)) := by
      rw [hg_e1, mulCharOfFreq_apply_unit e hadd (q3 : ZMod (p - 1)) 1, mul_one]
      rw [← Int.cast_natCast q3, ZMod.stdAddChar_coe]
      congr 1
      have h3qC : (3 : ℂ) * (q3 : ℂ) = ((p - 1 : ℕ) : ℂ) := by exact_mod_cast h3q
      have hm_ne : ((p - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      rw [Int.cast_natCast]
      field_simp [hm_ne]
      exact (mul_comm (q3 : ℂ) 3).trans h3qC
    have hψ3_prim : IsPrimitiveRoot (ψ₃ (g : ZMod p)) 3 := by
      rw [hψ3_g]; exact Complex.isPrimitiveRoot_exp 3 (by decide)
    have hcube_fiber : ∀ a : ZMod (p - 1),
        (((Finset.univ.filter fun x : ZMod (p - 1) => 3 * x = a).card : ℕ) : ℂ) =
          1 + ψ₃ ((e a : (ZMod p)ˣ) : ZMod p) + (ψ₃ ^ 2) ((e a : (ZMod p)ˣ) : ZMod p) := by
      intro a
      have hψa : ψ₃ ((e a : (ZMod p)ˣ) : ZMod p) = (ψ₃ (g : ZMod p)) ^ a.val := by
        rw [he_val a, Units.val_pow_eq_pow_val, map_pow]
      have hψ2a : (ψ₃ ^ 2) ((e a : (ZMod p)ˣ) : ZMod p) = (ψ₃ ((e a : (ZMod p)ˣ) : ZMod p)) ^ 2 := by
        simp [sq]
      rw [hψ2a, hψa]
      by_cases h3a : 3 ∣ a.val
      · rcases h3a with ⟨c, hc⟩
        have hζc : ((ψ₃ (g : ZMod p)) ^ a.val) = 1 := by
          rw [hc, pow_mul, hψ3_prim.pow_eq_one, one_pow]
        rw [hζc, one_pow]
        let c0 : ZMod (p - 1) := (c : ZMod (p - 1))
        let q3z : ZMod (p - 1) := (q3 : ZMod (p - 1))
        have h3c0 : 3 * c0 = a := by
          dsimp only [c0]
          rw [← Nat.cast_ofNat (R := ZMod (p - 1)), ← Nat.cast_mul, ← hc, ZMod.natCast_zmod_val]
        have h3q3z : 3 * q3z = 0 := by
          dsimp only [q3z]
          rw [← Nat.cast_ofNat (R := ZMod (p - 1)), ← Nat.cast_mul, h3q, ZMod.natCast_self]
        have hfilt : (Finset.univ.filter fun x : ZMod (p - 1) => 3 * x = a) =
            {c0, c0 + q3z, c0 + 2 * q3z} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hx
            have hdiff : 3 * (x - c0) = 0 := by linear_combination hx - h3c0
            set dv : ℕ := (x - c0).val
            have hdvd_diff : (p - 1) ∣ 3 * dv := by
              have hcast : ((3 * dv : ℕ) : ZMod (p - 1)) = 0 := by
                rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]; exact hdiff
              exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
            have hdvd_3q : 3 * q3 ∣ 3 * dv := h3q.symm ▸ hdvd_diff
            have hq3_dvd : q3 ∣ dv := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hdvd_3q
            rcases hq3_dvd with ⟨t, ht⟩
            have hlt : dv < 3 * q3 := by rw [h3q]; exact (x - c0).val_lt
            have ht3 : t < 3 := by
              have hq3_pos : 0 < q3 := by omega
              nlinarith
            have hx_eq : x = c0 + ((t * q3 : ℕ) : ZMod (p - 1)) := by
              have h1 : x - c0 = ((t * q3 : ℕ) : ZMod (p - 1)) := by
                rw [mul_comm, ← ht, ZMod.natCast_zmod_val]
              linear_combination h1
            have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
            rcases this with rfl | rfl | rfl
            · left; simp [hx_eq]
            · right; left; simp [hx_eq, q3z]
            · right; right; simp [hx_eq, q3z, Nat.cast_mul]
          · rintro (rfl | rfl | rfl)
            · exact h3c0
            · linear_combination h3c0 + h3q3z
            · linear_combination h3c0 + 2 * h3q3z
        have hq3z_ne : q3z ≠ 0 := by
          intro h0
          have hdvd := (ZMod.natCast_eq_zero_iff q3 (p - 1)).mp h0
          have hq3_pos : 0 < q3 := by omega
          have := Nat.le_of_dvd hq3_pos hdvd; omega
        have h2q3z_ne : 2 * q3z ≠ 0 := by
          intro h0
          have hcast : ((2 * q3 : ℕ) : ZMod (p - 1)) = 0 := by
            rw [Nat.cast_mul, Nat.cast_ofNat]; exact h0
          have hdvd := (ZMod.natCast_eq_zero_iff (2 * q3) (p - 1)).mp hcast
          have hpos : 0 < 2 * q3 := by omega
          have := Nat.le_of_dvd hpos hdvd; omega
        have hne12 : c0 ≠ c0 + q3z := fun h => hq3z_ne (by linear_combination -h)
        have hne13 : c0 ≠ c0 + 2 * q3z := fun h => h2q3z_ne (by linear_combination -h)
        have hne23 : c0 + q3z ≠ c0 + 2 * q3z := fun h => hq3z_ne (by linear_combination -h)
        rw [hfilt, Finset.card_insert_of_notMem (by simp [hne12, hne13]),
          Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
        norm_num
      · have hempty : (Finset.univ.filter fun x : ZMod (p - 1) => 3 * x = a) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x _ hx
          have hcast : ((3 * x.val : ℕ) : ZMod (p - 1)) = (a.val : ZMod (p - 1)) := by
            rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact hx
          have hmod : (3 * x.val) % (p - 1) = a.val % (p - 1) :=
            (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
          rw [Nat.mod_eq_of_lt a.val_lt] at hmod
          have h3_dvd_mod : 3 ∣ (3 * x.val) % (p - 1) := by
            have hdiv := Nat.div_add_mod (3 * x.val) (p - 1)
            have h1 : 3 ∣ 3 * x.val := dvd_mul_right 3 x.val
            have h2 : 3 ∣ (p - 1) * (3 * x.val / (p - 1)) := dvd_mul_of_dvd_left hdvd3 _
            exact (Nat.dvd_add_right h2).mp (hdiv.symm ▸ h1)
          rw [hmod] at h3_dvd_mod
          exact h3a h3_dvd_mod
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        have hne1 : (ψ₃ (g : ZMod p)) ^ a.val ≠ 1 := fun h1 =>
          h3a (hψ3_prim.dvd_of_pow_eq_one a.val h1)
        have hcube1 : ((ψ₃ (g : ZMod p)) ^ a.val) ^ 3 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, hψ3_prim.pow_eq_one, one_pow]
        have hfac : ((ψ₃ (g : ZMod p)) ^ a.val - 1) *
            (1 + (ψ₃ (g : ZMod p)) ^ a.val + ((ψ₃ (g : ZMod p)) ^ a.val) ^ 2) = 0 := by
          linear_combination hcube1
        exact ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)).symm
    have hsum_units : ∀ (F : ZMod p → ℂ), F 0 = 0 →
        ∑ x : ZMod p, F x = ∑ a : ZMod (p - 1), F ((e a : (ZMod p)ˣ) : ZMod p) := fun F hF0 => by
      rw [← Finset.add_sum_erase Finset.univ F (Finset.mem_univ (0 : ZMod p)), hF0, zero_add]
      symm
      refine Finset.sum_nbij (fun a : ZMod (p - 1) => ((e a : (ZMod p)ˣ) : ZMod p))
        (fun a _ => Finset.mem_erase.mpr ⟨(e a).ne_zero, Finset.mem_univ _⟩)
        (fun a₁ _ a₂ _ h => e.injective (Units.ext h))
        (fun x hx => by
          have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_coe.mp hx)).1
          refine ⟨e.symm (Units.mk0 x hx0), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
          simp)
        (fun _ _ => rfl)
    have he_three : ∀ x : ZMod (p - 1), ((e x : (ZMod p)ˣ) : ZMod p) ^ 3 =
        ((e (3 * x) : (ZMod p)ˣ) : ZMod p) := fun x => by
      have h3x : e (3 * x) = (e x) ^ 3 := by
        have h1 : (3 : ZMod (p - 1)) * x = x + x + x := by ring
        rw [h1, hadd, hadd]; simp [pow_succ]
      rw [h3x, Units.val_pow_eq_pow_val]
    have hgroup :
        ∑ x : ZMod p, χ x * (quadraticChar (ZMod p) (x ^ 3 + b) : ℂ) =
          (∑ t : ZMod p, ρ t * (quadraticChar (ZMod p) (t + b) : ℂ)) +
          (∑ t : ZMod p, (ρ * ψ₃) t * (quadraticChar (ZMod p) (t + b) : ℂ)) +
          (∑ t : ZMod p, (ρ * ψ₃ ^ 2) t * (quadraticChar (ZMod p) (t + b) : ℂ)) := by
      rw [hsum_units _ (by rw [χ.map_zero, zero_mul]),
        hsum_units _ (by rw [ρ.map_zero, zero_mul]),
        hsum_units _ (by rw [(ρ * ψ₃).map_zero, zero_mul]),
        hsum_units _ (by rw [(ρ * ψ₃ ^ 2).map_zero, zero_mul]),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hlhs : ∑ x : ZMod (p - 1),
            χ ((e x : (ZMod p)ˣ) : ZMod p) *
              (quadraticChar (ZMod p) (((e x : (ZMod p)ˣ) : ZMod p) ^ 3 + b) : ℂ) =
          ∑ a : ZMod (p - 1),
            (((Finset.univ.filter fun x : ZMod (p - 1) => 3 * x = a).card : ℕ) : ℂ) *
              (ρ ((e a : (ZMod p)ˣ) : ZMod p) *
                (quadraticChar (ZMod p) (((e a : (ZMod p)ˣ) : ZMod p) + b) : ℂ)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ZMod (p - 1) => 3 * x)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hconst : ∀ x ∈ Finset.univ.filter (fun x : ZMod (p - 1) => 3 * x = a),
            χ ((e x : (ZMod p)ˣ) : ZMod p) *
              (quadraticChar (ZMod p) (((e x : (ZMod p)ˣ) : ZMod p) ^ 3 + b) : ℂ) =
            ρ ((e a : (ZMod p)ˣ) : ZMod p) *
              (quadraticChar (ZMod p) (((e a : (ZMod p)ˣ) : ZMod p) + b) : ℂ) := fun x hx => by
          have h3x : 3 * x = a := (Finset.mem_filter.mp hx).2
          rw [← hρ3_eq, MulChar.pow_apply' ρ (by decide : 3 ≠ 0), ← map_pow, he_three x, h3x]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hlhs]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hcube_fiber a]
      simp only [MulChar.mul_apply]
      ring
    have hterm_le : ∀ α : MulChar (ZMod p) ℂ,
        ‖∑ t : ZMod p, α t * (quadraticChar (ZMod p) (t + b) : ℂ)‖ ≤ Real.sqrt (p : ℝ) := by
      intro α
      have hnb : (-b : ZMod p) ≠ 0 := neg_ne_zero.mpr hb
      have hsub : ∑ t : ZMod p, α t * (quadraticChar (ZMod p) (t + b) : ℂ) =
          α (-b) * (quadCharC p b) * jacobiSum α (quadCharC p) := by
        unfold jacobiSum
        rw [Finset.mul_sum]
        refine (Equiv.sum_comp (Equiv.mulLeft₀ (-b) hnb)
          (fun t => α t * (quadraticChar (ZMod p) (t + b) : ℂ))).symm.trans ?_
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [Equiv.mulLeft₀_apply, ← quadCharC_apply]
        have hlin : (-b) * u + b = b * (1 - u) := by ring
        rw [hlin, map_mul, map_mul]; ring
      rw [hsub, norm_mul, norm_mul]
      have h1 : ‖α (-b)‖ ≤ 1 := norm_mulChar_apply_le_one α (-b)
      have h2 : ‖quadCharC p b‖ ≤ 1 := norm_mulChar_apply_le_one (quadCharC p) b
      have h3 : ‖jacobiSum α (quadCharC p)‖ ≤ Real.sqrt (p : ℝ) := norm_jacobiSum_quadCharC_le hp3 α
      have hprod1 : ‖α (-b)‖ * ‖quadCharC p b‖ ≤ 1 := by
        nlinarith [norm_nonneg (α (-b)), norm_nonneg (quadCharC p b)]
      calc ‖α (-b)‖ * ‖quadCharC p b‖ * ‖jacobiSum α (quadCharC p)‖
          ≤ 1 * Real.sqrt (p : ℝ) :=
            mul_le_mul hprod1 h3 (norm_nonneg _) zero_le_one
        _ = Real.sqrt (p : ℝ) := one_mul _
    rw [hgroup]
    have htri1 := norm_add_le
      ((∑ t : ZMod p, ρ t * (quadraticChar (ZMod p) (t + b) : ℂ)) +
        ∑ t : ZMod p, (ρ * ψ₃) t * (quadraticChar (ZMod p) (t + b) : ℂ))
      (∑ t : ZMod p, (ρ * ψ₃ ^ 2) t * (quadraticChar (ZMod p) (t + b) : ℂ))
    have htri2 := norm_add_le
      (∑ t : ZMod p, ρ t * (quadraticChar (ZMod p) (t + b) : ℂ))
      (∑ t : ZMod p, (ρ * ψ₃) t * (quadraticChar (ZMod p) (t + b) : ℂ))
    linarith [hterm_le ρ, hterm_le (ρ * ψ₃), hterm_le (ρ * ψ₃ ^ 2)]

/-! ### 1B. Multiplicative Parseval Spectral Operator-Norm Engine (`X / Z` and `X / Z²`) -/

/-- Projective coordinate quotient matrix `M_proj(X, Z) = f (X * Z⁻¹)` on `(ZMod p)ˣ × (ZMod p)ˣ`. -/
def mulDivMatrix {p : ℕ} (f : (ZMod p)ˣ → ℝ) : Matrix (ZMod p)ˣ (ZMod p)ˣ ℝ :=
  Matrix.of fun X Z => f (X * Z⁻¹)

/-- Jacobian coordinate quotient matrix `M_jac(X, Z) = f (X * (Z ^ 2)⁻¹)` on `(ZMod p)ˣ × (ZMod p)ˣ`. -/
def mulDivSqMatrix {p : ℕ} (f : (ZMod p)ˣ → ℝ) : Matrix (ZMod p)ˣ (ZMod p)ˣ ℝ :=
  Matrix.of fun X Z => f (X * (Z ^ 2)⁻¹)

/-- Helper: general Parseval operator-norm bound on `ZMod m` for `(a, c) ↦ w (a - k * c)` when
every fiber `{j : ZMod m | (k : ZMod m) * j = τ}` has cardinality at most `d`! -/
private theorem zmod_affine_matrix_hasOpNormLe {m k d : ℕ} [NeZero m]
    (w : ZMod m → ℝ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hFour : ∀ j : ZMod m, ‖zmodFourier (fun t : ZMod m => (w t : ℂ)) j‖ ≤ B)
    (hfib : ∀ τ : ZMod m, (Finset.univ.filter fun j : ZMod m => (k : ZMod m) * j = τ).card ≤ d) :
    HasOpNormLe (Matrix.of fun a c : ZMod m => w (a - (k : ZMod m) * c)) (Real.sqrt (d : ℝ) * B) := by
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hB_nn, fun v => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  let u : ZMod m → ℝ := fun a => ∑ c : ZMod m, w (a - (k : ZMod m) * c) * v c
  have hconv : ∀ j : ZMod m,
      zmodFourier (fun a : ZMod m => (u a : ℂ)) j =
        zmodFourier (fun c : ZMod m => (v c : ℂ)) ((k : ZMod m) * j) *
        zmodFourier (fun t : ZMod m => (w t : ℂ)) j := fun j => by
    unfold zmodFourier
    have hu_exp : ∑ a : ZMod m, (u a : ℂ) * (ZMod.stdAddChar (j * a) : ℂ) =
        ∑ c : ZMod m, (v c : ℂ) *
          ∑ a : ZMod m, (w (a - (k : ZMod m) * c) : ℂ) * (ZMod.stdAddChar (j * a) : ℂ) := by
      have h1 : ∀ a : ZMod m, (u a : ℂ) * (ZMod.stdAddChar (j * a) : ℂ) =
          ∑ c : ZMod m, (v c : ℂ) *
            ((w (a - (k : ZMod m) * c) : ℂ) * (ZMod.stdAddChar (j * a) : ℂ)) := fun a => by
        simp only [u, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
    rw [hu_exp]
    have hshift : ∀ c : ZMod m,
        ∑ a : ZMod m, (w (a - (k : ZMod m) * c) : ℂ) * (ZMod.stdAddChar (j * a) : ℂ) =
          (ZMod.stdAddChar (((k : ZMod m) * j) * c) : ℂ) *
            ∑ t : ZMod m, (w t : ℂ) * (ZMod.stdAddChar (j * t) : ℂ) := fun c => by
      rw [Finset.mul_sum]
      refine Finset.sum_equiv (Equiv.subRight ((k : ZMod m) * c)) (fun _ => by simp) fun a _ => ?_
      simp only [Equiv.subRight_apply]
      have hch : (ZMod.stdAddChar (((k : ZMod m) * j) * c) : ℂ) *
          (ZMod.stdAddChar (j * (a - (k : ZMod m) * c)) : ℂ) = (ZMod.stdAddChar (j * a) : ℂ) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      calc (w (a - (k : ZMod m) * c) : ℂ) * (ZMod.stdAddChar (j * a) : ℂ)
          = (w (a - (k : ZMod m) * c) : ℂ) * ((ZMod.stdAddChar (((k : ZMod m) * j) * c) : ℂ) *
              (ZMod.stdAddChar (j * (a - (k : ZMod m) * c)) : ℂ)) := by rw [hch]
        _ = _ := by ring
    simp_rw [hshift, ← mul_assoc, ← Finset.sum_mul]
  have hPu := zmod_parseval_L2 (fun a : ZMod m => (u a : ℂ))
  have hPv := zmod_parseval_L2 (fun c : ZMod m => (v c : ℂ))
  have hnorm_sq : ∀ (f : ZMod m → ℝ),
      ∑ x : ZMod m, ‖(f x : ℂ)‖ ^ 2 = ∑ x : ZMod m, f x ^ 2 := fun f =>
    Finset.sum_congr rfl fun x _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq u] at hPu
  rw [hnorm_sq v] at hPv
  have hfib_sum : ∑ j : ZMod m, ‖zmodFourier (fun c : ZMod m => (v c : ℂ)) ((k : ZMod m) * j)‖ ^ 2 ≤
      (d : ℝ) * ∑ τ : ZMod m, ‖zmodFourier (fun c : ZMod m => (v c : ℂ)) τ‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : ZMod m => (k : ZMod m) * j)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    have hconst : ∑ j ∈ Finset.univ.filter (fun j : ZMod m => (k : ZMod m) * j = τ),
          ‖zmodFourier (fun c : ZMod m => (v c : ℂ)) ((k : ZMod m) * j)‖ ^ 2 =
        ((Finset.univ.filter fun j : ZMod m => (k : ZMod m) * j = τ).card : ℝ) *
          ‖zmodFourier (fun c : ZMod m => (v c : ℂ)) τ‖ ^ 2 := by
      have h1 : ∀ j ∈ Finset.univ.filter (fun j : ZMod m => (k : ZMod m) * j = τ),
          ‖zmodFourier (fun c : ZMod m => (v c : ℂ)) ((k : ZMod m) * j)‖ ^ 2 =
          ‖zmodFourier (fun c : ZMod m => (v c : ℂ)) τ‖ ^ 2 := fun j hj => by
        rw [(Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hfib τ)) (sq_nonneg _)
  have hineq : (m : ℝ) * ∑ a : ZMod m, u a ^ 2 ≤
      (Real.sqrt (d : ℝ) * B) ^ 2 * ((m : ℝ) * ∑ c : ZMod m, v c ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc (m : ℝ) * ∑ a : ZMod m, u a ^ 2
        = ∑ j : ZMod m, ‖zmodFourier (fun a : ZMod m => (u a : ℂ)) j‖ ^ 2 := hPu.symm
      _ = ∑ j : ZMod m,
            ‖zmodFourier (fun c : ZMod m => (v c : ℂ)) ((k : ZMod m) * j)‖ ^ 2 *
            ‖zmodFourier (fun t : ZMod m => (w t : ℂ)) j‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ => by rw [hconv j, norm_mul, mul_pow]
      _ ≤ ∑ j : ZMod m,
            ‖zmodFourier (fun c : ZMod m => (v c : ℂ)) ((k : ZMod m) * j)‖ ^ 2 * B ^ 2 :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hFour j) 2) (sq_nonneg _)
      _ = B ^ 2 * ∑ j : ZMod m, ‖zmodFourier (fun c : ZMod m => (v c : ℂ)) ((k : ZMod m) * j)‖ ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ B ^ 2 * ((d : ℝ) * ∑ τ : ZMod m, ‖zmodFourier (fun c : ZMod m => (v c : ℂ)) τ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hfib_sum (sq_nonneg B)
      _ = (d : ℝ) * B ^ 2 * ((m : ℝ) * ∑ c : ZMod m, v c ^ 2) := by rw [hPv]; ring
  have hmul : (m : ℝ) * ∑ a : ZMod m, (∑ c : ZMod m, (Matrix.of fun a c => w (a - (k : ZMod m) * c)) a c * v c) ^ 2 ≤
      (m : ℝ) * ((Real.sqrt (d : ℝ) * B) ^ 2 * ∑ c : ZMod m, v c ^ 2) := by
    change (m : ℝ) * ∑ a : ZMod m, u a ^ 2 ≤ _
    linarith
  exact le_of_mul_le_mul_left hmul hm_pos

/-- **Multiplicative Parseval Operator-Norm Bounds for Projective (`X / Z`) & Jacobian (`X / Z²`)
Coordinate Matrices on `(ZMod p)ˣ × (ZMod p)ˣ`:**
If `∀ χ : MulChar (ZMod p) ℂ, ‖∑ x : (ZMod p)ˣ, (f x : ℂ) * χ x‖ ≤ B` (`0 ≤ B`), then:
1. Projective `mulDivMatrix f`: `HasOpNormLe (mulDivMatrix f) B`;
2. Jacobian `mulDivSqMatrix f`: `HasOpNormLe (mulDivSqMatrix f) (√2 * B)`! -/
theorem mulDiv_and_mulDivSq_hasOpNormLe {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (f : (ZMod p)ˣ → ℝ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hFour : ∀ χ : MulChar (ZMod p) ℂ, ‖∑ x : (ZMod p)ˣ, (f x : ℂ) * χ (x : ZMod p)‖ ≤ B) :
    HasOpNormLe (mulDivMatrix f) B ∧
    HasOpNormLe (mulDivSqMatrix f) (Real.sqrt 2 * B) := by
  have hm_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have : NeZero (p - 1) := ⟨hm_pos.ne'⟩
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  obtain ⟨_, e, _, _, hadd, hneg, _⟩ := exists_units_gen_equiv (p := p)
  let w : ZMod (p - 1) → ℝ := fun t => f (e t)
  have hw_four : ∀ j : ZMod (p - 1), ‖zmodFourier (fun t : ZMod (p - 1) => (w t : ℂ)) j‖ ≤ B := by
    intro j
    let χ : MulChar (ZMod p) ℂ := mulCharOfFreq e hadd j
    have hsum_eq : zmodFourier (fun t : ZMod (p - 1) => (w t : ℂ)) j =
        ∑ x : (ZMod p)ˣ, (f x : ℂ) * χ (x : ZMod p) := by
      unfold zmodFourier
      have hpt : ∀ t : ZMod (p - 1),
          (w t : ℂ) * (ZMod.stdAddChar (j * t) : ℂ) = (f (e t) : ℂ) * χ ((e t : (ZMod p)ˣ) : ZMod p) :=
        fun t => by dsimp only [w, χ]; rw [mulCharOfFreq_apply_unit e hadd j t]
      rw [Finset.sum_congr rfl fun t _ => hpt t]
      exact Equiv.sum_comp e (fun x : (ZMod p)ˣ => (f x : ℂ) * χ (x : ZMod p))
    rw [hsum_eq]; exact hFour χ
  -- 1. Projective `X / Z` (`k = 1`, `d = 1`)
  have hproj_zmod : HasOpNormLe (Matrix.of fun a c : ZMod (p - 1) => w (a - (1 : ZMod (p - 1)) * c)) B := by
    have h := zmod_affine_matrix_hasOpNormLe (m := p - 1) (k := 1) (d := 1) w hB_nn hw_four fun τ => by
      have hfilt : (Finset.univ.filter fun j : ZMod (p - 1) => ((1 : ℕ) : ZMod (p - 1)) * j = τ) = {τ} := by
        ext j; simp
      rw [hfilt]; simp
    simpa only [Nat.cast_one, Real.sqrt_one, one_mul] using h
  have hproj_eq : mulDivMatrix f = (Matrix.of fun a c : ZMod (p - 1) =>
      w (a - (1 : ZMod (p - 1)) * c)).submatrix e.symm e.symm := by
    ext X Z
    simp only [mulDivMatrix, Matrix.submatrix_apply, Matrix.of_apply, w, one_mul, sub_eq_add_neg,
      hadd, hneg, e.apply_symm_apply]
  -- 2. Jacobian `X / Z²` (`k = 2`, `d = 2`, since `p - 1` is even)
  have hjac_zmod : HasOpNormLe (Matrix.of fun a c : ZMod (p - 1) => w (a - (2 : ZMod (p - 1)) * c))
      (Real.sqrt 2 * B) := by
    have h := zmod_affine_matrix_hasOpNormLe (m := p - 1) (k := 2) (d := 2) w hB_nn hw_four fun τ => by
      rcases hp_odd with ⟨q2, hq2⟩
      have hm_eq : p - 1 = 2 * q2 := by omega
      by_cases hne : (Finset.univ.filter fun j : ZMod (p - 1) => ((2 : ℕ) : ZMod (p - 1)) * j = τ).Nonempty
      · obtain ⟨j₀, hj₀⟩ := hne
        have hj0_eq : (2 : ZMod (p - 1)) * j₀ = τ := by simpa using (Finset.mem_filter.mp hj₀).2
        have hsub : (Finset.univ.filter fun j : ZMod (p - 1) => ((2 : ℕ) : ZMod (p - 1)) * j = τ) ⊆
            {j₀, j₀ + (q2 : ZMod (p - 1))} := by
          intro j hj
          have hj_eq : (2 : ZMod (p - 1)) * j = τ := by simpa using (Finset.mem_filter.mp hj).2
          have hdiff : (2 : ZMod (p - 1)) * (j - j₀) = 0 := by linear_combination hj_eq - hj0_eq
          set dv : ℕ := (j - j₀).val
          have hdvd : (p - 1) ∣ 2 * dv := by
            have hcast : ((2 * dv : ℕ) : ZMod (p - 1)) = 0 := by
              rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]; exact hdiff
            exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
          have hdvd2 : 2 * q2 ∣ 2 * dv := hm_eq ▸ hdvd
          have hq2_dvd : q2 ∣ dv := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd2
          rcases hq2_dvd with ⟨t, ht⟩
          have hlt : dv < 2 * q2 := by rw [← hm_eq]; exact (j - j₀).val_lt
          have hq2_pos : 0 < q2 := by omega
          have ht2 : t < 2 := by nlinarith
          have : t = 0 ∨ t = 1 := by omega
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases this with rfl | rfl
          · left
            have h0 : (j - j₀).val = 0 := by change dv = 0; omega
            have hsub0 : j - j₀ = 0 := by rw [← ZMod.natCast_zmod_val (j - j₀), h0, Nat.cast_zero]
            exact sub_eq_zero.mp hsub0
          · right
            have hq : (j - j₀).val = q2 := by change dv = q2; omega
            have hsubq : j - j₀ = (q2 : ZMod (p - 1)) := by rw [← ZMod.natCast_zmod_val (j - j₀), hq]
            linear_combination hsubq
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
    simpa only [Nat.cast_ofNat] using h
  have hjac_eq : mulDivSqMatrix f = (Matrix.of fun a c : ZMod (p - 1) =>
      w (a - (2 : ZMod (p - 1)) * c)).submatrix e.symm e.symm := by
    ext X Z
    simp only [mulDivSqMatrix, Matrix.submatrix_apply, Matrix.of_apply, w]
    have h2 : e (e.symm X - (2 : ZMod (p - 1)) * e.symm Z) = X * (Z ^ 2)⁻¹ := by
      have hrew : e.symm X - (2 : ZMod (p - 1)) * e.symm Z =
          e.symm X + -(e.symm Z + e.symm Z) := by ring
      rw [hrew, hadd, hneg, hadd, e.apply_symm_apply, e.apply_symm_apply, sq]
    rw [h2]
  exact ⟨hproj_eq ▸ hasOpNormLe_submatrix_equiv hproj_zmod e.symm e.symm,
    hjac_eq ▸ hasOpNormLe_submatrix_equiv hjac_zmod e.symm e.symm⟩

/-- Polymorphic helper proving BOTH projective (`≤ 3 √p`) and Jacobian (`≤ 3 √2 √p`)
operator-norm bounds for `x ↦ -χ₂(x³ + b)` on `(ZMod p)ˣ × (ZMod p)ˣ` directly via
elementary genus-0 Jacobi sums (keeping `p` polymorphic so Lean never reduces `ZMod p`!). -/
theorem cubic_quadChar_proj_and_jac_hasOpNormLe {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hdvd3 : 3 ∣ p - 1) {b : ZMod p} (hb : b ≠ 0) :
    let f : (ZMod p)ˣ → ℝ :=
      fun x => -(quadraticChar (ZMod p) (((x : ZMod p)) ^ 3 + b) : ℝ)
    HasOpNormLe (mulDivMatrix f) (3 * Real.sqrt (p : ℝ)) ∧
    HasOpNormLe (mulDivSqMatrix f) (3 * Real.sqrt 2 * Real.sqrt (p : ℝ)) := by
  intro f
  have hfour : ∀ χ : MulChar (ZMod p) ℂ,
      ‖∑ x : (ZMod p)ˣ, (f x : ℂ) * χ (x : ZMod p)‖ ≤ 3 * Real.sqrt (p : ℝ) := fun χ => by
    have hsum_eq : ∑ x : (ZMod p)ˣ, (f x : ℂ) * χ (x : ZMod p) =
        -(∑ x : ZMod p, χ x * (quadraticChar (ZMod p) (x ^ 3 + b) : ℂ)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
        χ.map_zero, zero_mul, zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_nbij (fun x : (ZMod p)ˣ => (x : ZMod p))
        (fun x _ => Finset.mem_erase.mpr ⟨x.ne_zero, Finset.mem_univ _⟩)
        (fun x₁ _ x₂ _ h => Units.ext h)
        (fun x hx => ⟨Units.mk0 x (Finset.mem_erase.mp (Finset.mem_coe.mp hx)).1,
          Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
        (fun x _ => by simp only [f]; push_cast; ring)
    rw [hsum_eq, norm_neg]
    exact norm_mulChar_cubic_quadChar_sum_le hp3 hdvd3 hb χ
  have h := mulDiv_and_mulDivSq_hasOpNormLe hp3 f (by positivity) hfour
  have h2 := h.2
  have hB_eq : Real.sqrt 2 * (3 * Real.sqrt (p : ℝ)) = 3 * Real.sqrt 2 * Real.sqrt (p : ℝ) := by ring
  rw [hB_eq] at h2
  exact ⟨h.1, h2⟩

/-! ### 1C. Concrete Bitcoin `secp256k1` Projective `(X : Z)` & Jacobian `(X : Y : Z)` Point-Validation Floors -/

/-- Kernel-verified cubic non-residuacity of `7` mod `Secp256k1.p`:
`7 ^ ((p - 1) / 3) ≢ 1 (mod p)`, hence `x³ + 7 ≠ 0` for EVERY `x : ZMod Secp256k1.p`! -/
theorem secp256k1_seven_not_cube :
    (∀ x : ZMod Secp256k1.p, x ^ 3 + 7 ≠ 0) ∧
    (3 ∣ Secp256k1.p - 1) ∧
    ((Secp256k1.beta : ZMod Secp256k1.p) ^ 3 = 1 ∧ (Secp256k1.beta : ZMod Secp256k1.p) ≠ 1) := by
  have hdvd3 : 3 ∣ Secp256k1.p - 1 := by decide
  have h7_euler : (7 : ZMod Secp256k1.p) ^ ((Secp256k1.p - 1) / 3) ≠ 1 := by
    have hpow := powModFuel_cast_zmod (fuel := 256) (a := 7) (e := (Secp256k1.p - 1) / 3)
      (m := Secp256k1.p) (r := Secp256k1.p) (by decide) (dvd_refl _)
    have hval_ne : powModFuel 256 7 ((Secp256k1.p - 1) / 3) Secp256k1.p ≠ 1 := by decide
    have hval_lt : powModFuel 256 7 ((Secp256k1.p - 1) / 3) Secp256k1.p < Secp256k1.p := by decide
    intro h1
    have hcast : ((powModFuel 256 7 ((Secp256k1.p - 1) / 3) Secp256k1.p : ℕ) : ZMod Secp256k1.p) =
        ((1 : ℕ) : ZMod Secp256k1.p) := by
      simpa [Nat.cast_ofNat] using hpow.trans h1
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt hval_lt, ZMod.val_natCast_of_lt Secp256k1.p_prime.one_lt] at hv
    exact hval_ne hv
  have hno_root : ∀ x : ZMod Secp256k1.p, x ^ 3 + 7 ≠ 0 := by
    intro x hx
    have hneg_cube : (-x) ^ 3 = (7 : ZMod Secp256k1.p) := by linear_combination -hx
    have hnx_ne : (-x : ZMod Secp256k1.p) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 3 ≠ 0)] at hneg_cube
      have hdvd : Secp256k1.p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 Secp256k1.p).mp hneg_cube.symm
      have hle := Nat.le_of_dvd (by decide) hdvd
      have hgt : 7 < Secp256k1.p := by decide
      omega
    have h3q : 3 * ((Secp256k1.p - 1) / 3) = Secp256k1.p - 1 := Nat.mul_div_cancel' hdvd3
    have h1 : (7 : ZMod Secp256k1.p) ^ ((Secp256k1.p - 1) / 3) = 1 := by
      rw [← hneg_cube, ← pow_mul, h3q]
      exact ZMod.pow_card_sub_one_eq_one hnx_ne
    exact h7_euler h1
  have hbeta3 : (Secp256k1.beta : ZMod Secp256k1.p) ^ 3 = 1 := by
    have hmod : Secp256k1.beta ^ 3 % Secp256k1.p = 1 % Secp256k1.p := by decide
    have hcast : ((Secp256k1.beta ^ 3 : ℕ) : ZMod Secp256k1.p) = ((1 : ℕ) : ZMod Secp256k1.p) := by
      rw [← ZMod.natCast_mod, ← ZMod.natCast_mod 1, hmod]
    simpa [Nat.cast_pow] using hcast
  have hbeta_ne : (Secp256k1.beta : ZMod Secp256k1.p) ≠ 1 := by
    intro h1
    have hv := congrArg ZMod.val h1
    have hblt : Secp256k1.beta < Secp256k1.p := by decide
    rw [ZMod.val_natCast_of_lt hblt, ZMod.val_one] at hv
    exact (by decide : Secp256k1.beta ≠ 1) hv
  exact ⟨hno_root, hdvd3, hbeta3, hbeta_ne⟩

/-- `[FRONT A — CHARACTER SUM]` **Exact 2/3 Vanishing & Elementary Genus-0 3-Jacobi-Sum Bound on
Bitcoin's `secp256k1` (`y² = x³ + 7`, ZERO Stepanov, ZERO Weil, ZERO Hasse!):**
1. For EVERY `χ : MulChar (ZMod Secp256k1.p) ℂ` with `χ(β) ≠ 1` (2/3 of all characters!),
   `∑ x, χ(x) χ₂(x³ + 7) = 0` identically;
2. For EVERY `χ : MulChar (ZMod Secp256k1.p) ℂ` (ALL `p - 1` characters, including `χ = 1` and `χ = χ₂`),
   `‖∑ x, χ(x) χ₂(x³ + 7)‖ ≤ 3 √p`! -/
theorem secp256k1_mulChar_jacobi_vanishing_and_bound :
    (∀ χ : MulChar (ZMod Secp256k1.p) ℂ,
      χ (Secp256k1.beta : ZMod Secp256k1.p) ≠ 1 →
      (∑ x : ZMod Secp256k1.p, χ x * (quadraticChar (ZMod Secp256k1.p) (x ^ 3 + 7) : ℂ)) = 0) ∧
    (∀ χ : MulChar (ZMod Secp256k1.p) ℂ,
      ‖∑ x : ZMod Secp256k1.p, χ x * (quadraticChar (ZMod Secp256k1.p) (x ^ 3 + 7) : ℂ)‖ ≤
        3 * Real.sqrt (Secp256k1.p : ℝ)) := by
  obtain ⟨_, hdvd3, hbeta3, _⟩ := secp256k1_seven_not_cube
  have h7_ne : (7 : ZMod Secp256k1.p) ≠ 0 := by
    intro h0
    have hdvd : Secp256k1.p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 Secp256k1.p).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hgt : 7 < Secp256k1.p := by decide
    omega
  exact ⟨fun χ hχ => mulChar_cubic_quadChar_sum_eq_zero_of_apply_ne_one 7 _ hbeta3 χ hχ,
    fun χ => norm_mulChar_cubic_quadChar_sum_le (by decide) hdvd3 h7_ne χ⟩

/-- Classical Boolean predicate testing whether an element of a ring is a square
(explicitly using `Classical.propDecidable` so Lean never reduces `Finset.univ` over 256-bit fields). -/
noncomputable def isSquareBool {R : Type*} [Mul R] (a : R) : Bool :=
  @decide (IsSquare a) (Classical.propDecidable _)

lemma isSquareBool_eq_true_iff {R : Type*} [Mul R] (a : R) :
    isSquareBool a = true ↔ IsSquare a := by
  unfold isSquareBool; exact @decide_eq_true_iff (IsSquare a) (Classical.propDecidable _)

/-- `libsecp256k1` projective coordinate curve-membership predicate:
`(X, Z) ↦ isValidSecpX(X / Z)` on `(ZMod Secp256k1.p)ˣ × (ZMod Secp256k1.p)ˣ`. -/
noncomputable def secpProjectiveValid (X Z : (ZMod Secp256k1.p)ˣ) : Bool :=
  isSquareBool ((((X * Z⁻¹ : (ZMod Secp256k1.p)ˣ) : ZMod Secp256k1.p)) ^ 3 + 7)

/-- `libsecp256k1` Jacobian coordinate curve-membership predicate:
`(X, Z) ↦ isValidSecpX(X / Z²)` on `(ZMod Secp256k1.p)ˣ × (ZMod Secp256k1.p)ˣ`. -/
noncomputable def secpJacobianValid (X Z : (ZMod Secp256k1.p)ˣ) : Bool :=
  isSquareBool ((((X * (Z ^ 2)⁻¹ : (ZMod Secp256k1.p)ˣ) : ZMod Secp256k1.p)) ^ 3 + 7)

/-- Injective encoding of `b`-bit Boolean strings `Cube b` into nonzero field elements
`(ZMod p)ˣ` via `u ↦ decodeNat u + 1` whenever `2 ^ b < p`. -/
def cubeToZModUnit {p b : ℕ} [Fact p.Prime] (hbp : 2 ^ b < p) (u : Cube b) : (ZMod p)ˣ :=
  Units.mk0 ((decodeNat u + 1 : ℕ) : ZMod p) (by
    intro h0
    have hdvd : p ∣ decodeNat u + 1 := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hlt : decodeNat u < 2 ^ b := RhoFloor.Frontier.Track22.decodeNat_lt_two_pow u
    have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd
    omega)

lemma cubeToZModUnit_injective {p b : ℕ} [Fact p.Prime] (hbp : 2 ^ b < p) :
    Function.Injective (cubeToZModUnit (p := p) (b := b) hbp) := by
  intro u v h
  have hval := congrArg (fun x : (ZMod p)ˣ => (x : ZMod p).val) h
  dsimp only [cubeToZModUnit, Units.val_mk0] at hval
  have hu : decodeNat u + 1 < p := by
    have := RhoFloor.Frontier.Track22.decodeNat_lt_two_pow u; omega
  have hv : decodeNat v + 1 < p := by
    have := RhoFloor.Frontier.Track22.decodeNat_lt_two_pow v; omega
  rw [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] at hval
  exact RhoFloor.Frontier.Track22.decodeNat_injective b (by omega)

/-- Kernel-verified bound `2 ^ 255 < Secp256k1.p`. -/
lemma secp256k1_two_pow_255_lt_p : 2 ^ 255 < Secp256k1.p := by
  norm_num [Secp256k1.p]

/-- 510-bit Boolean restriction (`Cube 255 × Cube 255`) of projective `libsecp256k1` point validation. -/
noncomputable def secpProjectiveValidBits (u v : Cube 255) : Bool :=
  secpProjectiveValid (cubeToZModUnit secp256k1_two_pow_255_lt_p u)
    (cubeToZModUnit secp256k1_two_pow_255_lt_p v)

/-- 510-bit Boolean restriction (`Cube 255 × Cube 255`) of Jacobian `libsecp256k1` point validation. -/
noncomputable def secpJacobianValidBits (u v : Cube 255) : Bool :=
  secpJacobianValid (cubeToZModUnit secp256k1_two_pow_255_lt_p u)
    (cubeToZModUnit secp256k1_two_pow_255_lt_p v)

private lemma boolSign_isSquareBool_eq_neg_quadChar {p : ℕ} [Fact p.Prime] {b : ZMod p}
    (hno_root : ∀ x : ZMod p, x ^ 3 + b ≠ 0) (x : ZMod p) :
    (boolSign (isSquareBool (x ^ 3 + b)) : ℝ) =
      -(quadraticChar (ZMod p) (x ^ 3 + b) : ℝ) := by
  have hne : x ^ 3 + b ≠ 0 := hno_root x
  unfold isSquareBool
  by_cases hsq : IsSquare (x ^ 3 + b)
  · rw [@decide_eq_true (IsSquare (x ^ 3 + b)) (Classical.propDecidable _) hsq]
    have hq : quadraticChar (ZMod p) (x ^ 3 + b) = 1 :=
      (quadraticChar_one_iff_isSquare hne).mpr hsq
    simp [boolSign, hq]
  · rw [@decide_eq_false (IsSquare (x ^ 3 + b)) (Classical.propDecidable _) hsq]
    have hq : quadraticChar (ZMod p) (x ^ 3 + b) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hsq
    simp [boolSign, hq]

private lemma clog_ge_succ_of_pow_lt_t27 {k d : ℕ} (h : 2 ^ k < d) : k + 1 ≤ Nat.clog 2 d := by
  by_contra hlt
  have hle : Nat.clog 2 d ≤ k := by omega
  have h1 : d ≤ 2 ^ Nat.clog 2 d := Nat.le_pow_clog (by decide) d
  have h2 : 2 ^ Nat.clog 2 d ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hle
  omega

/-- Polymorphic helper (keeps `p` and `b` abstract so Lean NEVER evaluates `2^b` in `Finset`!)
extracting ALL circuit/communication floors from a direct unweighted `±1` operator norm bound
`HasOpNormLe (boolSignMatrix F_full) B` on `(ZMod p)ˣ`! -/
private theorem unweighted_units_opNorm_to_floors
    {p b sr_full sr_cube W_tgt s_thr_tgt : ℕ} [Fact p.Prime]
    (hbp : 2 ^ b < p) (hs_thr1 : 1 ≤ s_thr_tgt)
    {F_full : (ZMod p)ˣ → (ZMod p)ˣ → Bool}
    {B : ℝ} (hB_pos : 0 < B) (hOp : HasOpNormLe (boolSignMatrix F_full) B)
    (hsr_full : ((2 : ℝ) ^ sr_full) * B < ((p - 1 : ℕ) : ℝ))
    (hsr_cube : ((2 : ℝ) ^ sr_cube) * B < (2 : ℝ) ^ b)
    (hW_ineq : (W_tgt : ℝ) * (stairConst (2 ^ b) + 1) * B < (2 : ℝ) ^ b)
    (hmuroga : murogaWeightBound (s_thr_tgt - 1) ≤ W_tgt) :
    let F_bits : Cube b → Cube b → Bool :=
      fun u v => F_full (cubeToZModUnit hbp u) (cubeToZModUnit hbp v)
    (HasOpNormLe (boolSignMatrix F_full) B) ∧
    (2 ^ sr_full < signRank (boolSignMatrix F_full)) ∧
    (∀ P : UPPProtocol (ZMod p)ˣ (ZMod p)ˣ, P.Computes F_full → sr_full + 1 ≤ P.depth) ∧
    (2 ^ sr_cube < signRank (boolSignMatrix F_bits)) ∧
    (∀ P : UPPProtocol (Cube b) (Cube b), P.Computes F_bits → sr_cube + 1 ≤ P.depth) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Cube b) (Cube b)), (∀ u v, C.eval u v = F_bits u v) → W_tgt < C.weightSum) ∧
    (∀ {s : ℕ} (C : MajOfLTF s (Cube b) (Cube b)), (∀ u v, C.eval u v = F_bits u v) → W_tgt < s) ∧
    (∀ {s : ℕ} (w : Fin s → Fin (b + b) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
      (∀ u v : Cube b,
        decide (topThr ≤ ∑ i : Fin s, if evalLTF (w i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
          F_bits u v) →
      W_tgt < s) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Cube b) (Cube b)), (∀ u v, C.eval u v = F_bits u v) → s_thr_tgt ≤ s) := by
  intro F_bits
  have hOp_bits : HasOpNormLe (boolSignMatrix F_bits) B := by
    have hsub : boolSignMatrix F_bits = (boolSignMatrix F_full).submatrix (cubeToZModUnit hbp) (cubeToZModUnit hbp) := rfl
    rw [hsub]
    exact RhoFloor.Frontier.Track22.hasOpNormLe_submatrix_inj hOp
      (cubeToZModUnit_injective hbp) (cubeToZModUnit_injective hbp)
  have hcard_cube_nat : Fintype.card (Cube b) = 2 ^ b := by simp [Cube]
  have hcard_cube_R : (Fintype.card (Cube b) : ℝ) = (2 : ℝ) ^ b := by
    rw [hcard_cube_nat]; push_cast; rfl
  have hsqrt_cube : Real.sqrt ((Fintype.card (Cube b) : ℝ) * (Fintype.card (Cube b) : ℝ)) = (2 : ℝ) ^ b := by
    rw [hcard_cube_R, Real.sqrt_mul_self (by positivity)]
  have hsr_full_nat : 2 ^ sr_full < signRank (boolSignMatrix F_full) := by
    have hF := forster_signRank_lower_bound_signRank (isSignMatrix_boolSignMatrix F_full) hOp
    have hcard : Real.sqrt ((Fintype.card (ZMod p)ˣ : ℝ) * (Fintype.card (ZMod p)ˣ : ℝ)) =
        ((p - 1 : ℕ) : ℝ) := by
      rw [Fintype.card_units, ZMod.card, Real.sqrt_mul_self (Nat.cast_nonneg _)]
    rw [hcard] at hF
    have hlt_r : ((2 ^ sr_full : ℕ) : ℝ) < (signRank (boolSignMatrix F_full) : ℝ) := by
      push_cast; exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hsr_full hF) hB_pos.le
    exact Nat.cast_lt.mp hlt_r
  have hsr_cube_nat : 2 ^ sr_cube < signRank (boolSignMatrix F_bits) := by
    have hF := forster_signRank_lower_bound_signRank (isSignMatrix_boolSignMatrix F_bits) hOp_bits
    rw [hsqrt_cube] at hF
    have hlt_r : ((2 ^ sr_cube : ℕ) : ℝ) < (signRank (boolSignMatrix F_bits) : ℝ) := by
      push_cast; exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hsr_cube hF) hB_pos.le
    exact Nat.cast_lt.mp hlt_r
  have hthr_floor : ∀ {s : ℕ} (C : ThrOfLTF s (Cube b) (Cube b)),
      (∀ u v, C.eval u v = F_bits u v) → W_tgt < C.weightSum := by
    intro s C hC
    have hagree : ∀ u v : Cube b, 0 ≤ boolSignMatrix F_bits u v * (boolSign (C.eval u v) : ℝ) := by
      intro u v; rw [hC u v]
      change 0 ≤ (boolSign (F_bits u v) : ℝ) * (boolSign (F_bits u v) : ℝ)
      exact mul_self_nonneg _
    have hmass : ∑ u : Cube b, ∑ v : Cube b, |boolSignMatrix F_bits u v| = ((2 : ℝ) ^ b) * ((2 : ℝ) ^ b) := by
      have h1 : ∀ u v : Cube b, |boolSignMatrix F_bits u v| = 1 :=
        fun u v => (isSignMatrix_boolSignMatrix F_bits).abs_eq_one u v
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_cube_R]
    have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have hB_lt : B < (2 : ℝ) ^ b := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ sr_cube := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ sr_cube)
      nlinarith
    have hmass_gt : B * Real.sqrt ((Fintype.card (Cube b) : ℝ) * (Fintype.card (Cube b) : ℝ)) <
        ∑ u : Cube b, ∑ v : Cube b, |boolSignMatrix F_bits u v| := by
      rw [hmass, hsqrt_cube]; nlinarith
    have hfl := PrimeWeierstrassFixedGen.weighted_partial_thrOfLTF_weightSum_floor_uncond C hOp_bits hagree hmass_gt
    rw [hmass, hsqrt_cube, hcard_cube_nat] at hfl
    have hdiv : (2 : ℝ) ^ b ≤ (C.weightSum : ℝ) * (stairConst (2 ^ b) + 1) * B :=
      le_of_mul_le_mul_right (by linarith) h2b_pos
    have hst_nn : 0 ≤ stairConst (2 ^ b) := by
      unfold stairConst
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r hr => ?_)
      have hr' : r < 2 ^ b := Finset.mem_range.mp hr
      have hsin : 0 < Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * ((2 ^ b : ℕ) : ℝ))) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · positivity
        · have hr2 : (2 * (r : ℝ) + 1) < 2 * ((2 ^ b : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * r + 1 < 2 * 2 ^ b by omega)
          rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
      exact div_nonneg zero_le_one hsin.le
    have hst_pos : 0 < (stairConst (2 ^ b) + 1) * B := by nlinarith
    have hlt_r : (W_tgt : ℝ) < (C.weightSum : ℝ) := by
      have hprod : (W_tgt : ℝ) * ((stairConst (2 ^ b) + 1) * B) <
          (C.weightSum : ℝ) * ((stairConst (2 ^ b) + 1) * B) := by linarith
      exact lt_of_mul_lt_mul_right hprod hst_pos.le
    exact Nat.cast_lt.mp hlt_r
  have hmaj_floor : ∀ {s : ℕ} (C : MajOfLTF s (Cube b) (Cube b)),
      (∀ u v, C.eval u v = F_bits u v) → W_tgt < s := fun C hC => by
    have h := hthr_floor C.toThrOfLTF (fun u v => by
      unfold ThrOfLTF.eval MajOfLTF.toThrOfLTF; exact hC u v)
    simpa [MajOfLTF.weightSum_toThrOfLTF] using h
  refine ⟨hOp, hsr_full_nat,
    fun P hP => le_trans (clog_ge_succ_of_pow_lt_t27 hsr_full_nat) (upp_ge_log_signRank P F_full hP),
    hsr_cube_nat,
    fun P hP => le_trans (clog_ge_succ_of_pow_lt_t27 hsr_cube_nat) (upp_ge_log_signRank P F_bits hP),
    hthr_floor, hmaj_floor, ?_, ?_⟩
  · intro s w θ topThr hC
    let C : MajOfLTF s (Cube b) (Cube b) :=
      { gates := fun i => SeparableLTF.ofEvalLTF (w i) (θ i), threshold := topThr }
    refine hmaj_floor C fun u v => ?_
    unfold MajOfLTF.eval; simp only [C, SeparableLTF.eval_ofEvalLTF]; exact hC u v
  · intro s C hC
    have hlt := realThrOfLTF_gates_lower_of_weightSum_lower
      (W_min := W_tgt) (P := fun _ _ => True) (f := F_bits)
      (fun T hT => hthr_floor T fun u v => hT u v trivial)
      C (fun u v _ => hC u v)
    have hsucc := succ_le_of_murogaWeightBound_gt (s₀ := s_thr_tgt - 1) (B := W_tgt) hlt hmuroga
    omega

private lemma stairConst_255_le_116 : stairConst (2 ^ 255) + 1 ≤ (116 : ℝ) := by
  have h1 := RhoFloor.Frontier.Track22.stairConst_two_pow_sharp (by decide : 1 ≤ 255)
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h4pi : 4 / Real.pi < 4 / 3.1415 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
  have h254 : (((255 - 1 : ℕ) : ℝ)) = 254 := by norm_num
  have h2 : 1 + (1 / 2 : ℝ) * 254 * Real.log 2 ≤ 1 + (1 / 2 : ℝ) * 254 * 0.6931471808 := by linarith
  have h3 : (4 / Real.pi) * (1 + (1 / 2 : ℝ) * 254 * Real.log 2) ≤
      (4 / 3.1415) * (1 + (1 / 2 : ℝ) * 254 * 0.6931471808) :=
    mul_le_mul h4pi.le h2 (by positivity) (by positivity)
  rw [h254] at h1
  calc stairConst (2 ^ 255) + 1
      ≤ (4 / Real.pi) * (1 + (1 / 2 : ℝ) * 254 * Real.log 2) + Real.pi / 14 + 1 := by linarith [h1]
    _ ≤ (4 / 3.1415) * (1 + (1 / 2 : ℝ) * 254 * 0.6931471808) + 3.1416 / 14 + 1 := by linarith [h3, hpi_lt]
    _ ≤ 116 := by norm_num

/-- `[BREAKTHROUGH — FRONT A1]` **100% Unconditional Elementary Genus-0 Jacobi-Sum Floors for
`libsecp256k1` Projective Coordinate Point Validation `(X, Z) ↦ isValidSecpX(X / Z)`
(ZERO Stepanov, ZERO Weil, ZERO `G4`, ZERO Hypotheses!):**
1. Direct unweighted `±1` operator norm: `HasOpNormLe (boolSignMatrix secpProjectiveValid) (3 √p)`;
2. Full `(ZMod p)ˣ × (ZMod p)ˣ` exponential sign-rank: **`2 ^ 126 < signRank`**;
3. Full `(ZMod p)ˣ × (ZMod p)ˣ` linear `UPP` communication: **`127 ≤ P.depth`** bits;
4. 255-bit share (`Cube 255`) exponential sign-rank: **`2 ^ 125 < signRank`**;
5. 255-bit share linear `UPP` communication: **`126 ≤ P.depth`** bits;
6. Depth-2 `THR_W ∘ RealLTF` exponential weight-sum: **`2 ^ 118 < C.weightSum`**;
7. Depth-2 `MAJ_s ∘ RealLTF` & concrete 510-bit `PTFFloor.evalLTF` exponential gate count: **`2 ^ 118 < s`**;
8. Unrestricted depth-2 `THR_s ∘ THR` concrete gate floor: **`57 ≤ s`** gates! -/
theorem secp256k1_projective_valid_floors :
    (HasOpNormLe (boolSignMatrix secpProjectiveValid) (3 * Real.sqrt (Secp256k1.p : ℝ))) ∧
    (2 ^ 126 < signRank (boolSignMatrix secpProjectiveValid)) ∧
    (∀ P : UPPProtocol (ZMod Secp256k1.p)ˣ (ZMod Secp256k1.p)ˣ,
      P.Computes secpProjectiveValid → 127 ≤ P.depth) ∧
    (2 ^ 125 < signRank (boolSignMatrix secpProjectiveValidBits)) ∧
    (∀ P : UPPProtocol (Cube 255) (Cube 255),
      P.Computes secpProjectiveValidBits → 126 ≤ P.depth) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpProjectiveValidBits u v) → 2 ^ 118 < C.weightSum) ∧
    (∀ {s : ℕ} (C : MajOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpProjectiveValidBits u v) → 2 ^ 118 < s) ∧
    (∀ {s : ℕ} (w : Fin s → Fin (255 + 255) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
      (∀ u v : Cube 255,
        decide (topThr ≤ ∑ i : Fin s, if evalLTF (w i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
          secpProjectiveValidBits u v) →
      2 ^ 118 < s) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpProjectiveValidBits u v) → 57 ≤ s) := by
  have h7_ne : (7 : ZMod Secp256k1.p) ≠ 0 := by
    intro h0
    have hdvd : Secp256k1.p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 Secp256k1.p).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hgt : 7 < Secp256k1.p := by decide
    omega
  have hOp_raw : HasOpNormLe (boolSignMatrix secpProjectiveValid) (3 * Real.sqrt (Secp256k1.p : ℝ)) := by
    have h := (cubic_quadChar_proj_and_jac_hasOpNormLe (p := Secp256k1.p) (by decide)
      secp256k1_seven_not_cube.2.1 h7_ne).1
    have hmat : boolSignMatrix secpProjectiveValid =
        mulDivMatrix (fun x : (ZMod Secp256k1.p)ˣ =>
          -(quadraticChar (ZMod Secp256k1.p) (((x : ZMod Secp256k1.p)) ^ 3 + 7) : ℝ)) := by
      ext X Z
      exact boolSign_isSquareBool_eq_neg_quadChar secp256k1_seven_not_cube.1
        ((X * Z⁻¹ : (ZMod Secp256k1.p)ˣ) : ZMod Secp256k1.p)
    rwa [← hmat] at h
  have hsp_lt : Real.sqrt (Secp256k1.p : ℝ) < (2 : ℝ) ^ 128 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hp_lt : (Secp256k1.p : ℝ) < (2 : ℝ) ^ 256 := by exact_mod_cast Secp256k1.p_bit_bounds.2
    have hpow : ((2 : ℝ) ^ 128) ^ 2 = (2 : ℝ) ^ 256 := by norm_num
    linarith
  have hsp_pos : 0 < Real.sqrt (Secp256k1.p : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Secp256k1.p_prime.pos)
  have hpm1_gt : (1999 / 1000 : ℝ) * (2 : ℝ) ^ 255 < ((Secp256k1.p - 1 : ℕ) : ℝ) := by
    have hnat : 1999 * 2 ^ 255 < 1000 * (Secp256k1.p - 1) := by norm_num [Secp256k1.p]
    have hreal : (1999 : ℝ) * (2 : ℝ) ^ 255 < (1000 : ℝ) * ((Secp256k1.p - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hst := stairConst_255_le_116
  refine unweighted_units_opNorm_to_floors (p := Secp256k1.p) (b := 255)
    (sr_full := 126) (sr_cube := 125) (W_tgt := 2 ^ 118) (s_thr_tgt := 57)
    secp256k1_two_pow_255_lt_p (by decide) (by positivity) hOp_raw ?_ ?_ ?_ ?_
  · have hpow : (2 : ℝ) ^ 255 = (2 : ℝ) ^ 126 * (2 : ℝ) ^ 128 * 2 := by norm_num
    have h1 : (2 : ℝ) ^ 126 * (3 * Real.sqrt (Secp256k1.p : ℝ)) < 3 * ((2 : ℝ) ^ 126 * (2 : ℝ) ^ 128) := by nlinarith
    have h2 : 3 * ((2 : ℝ) ^ 126 * (2 : ℝ) ^ 128) < (1999 / 1000) * (2 : ℝ) ^ 255 := by rw [hpow]; nlinarith
    linarith
  · have hpow : (2 : ℝ) ^ 255 = (2 : ℝ) ^ 125 * (2 : ℝ) ^ 128 * 4 := by norm_num
    have h1 : (2 : ℝ) ^ 125 * (3 * Real.sqrt (Secp256k1.p : ℝ)) < 3 * ((2 : ℝ) ^ 125 * (2 : ℝ) ^ 128) := by nlinarith
    rw [hpow]; nlinarith
  · have hpow : (2 : ℝ) ^ 255 = (2 : ℝ) ^ 118 * (2 : ℝ) ^ 128 * 512 := by norm_num
    have hcast : ((2 ^ 118 : ℕ) : ℝ) = (2 : ℝ) ^ 118 := by rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast]
    have h1 : (2 : ℝ) ^ 118 * (stairConst (2 ^ 255) + 1) * (3 * Real.sqrt (Secp256k1.p : ℝ)) ≤
        (2 : ℝ) ^ 118 * 116 * (3 * Real.sqrt (Secp256k1.p : ℝ)) := by nlinarith
    have h2 : (2 : ℝ) ^ 118 * 116 * (3 * Real.sqrt (Secp256k1.p : ℝ)) < 348 * ((2 : ℝ) ^ 118 * (2 : ℝ) ^ 128) := by nlinarith
    rw [hpow]; nlinarith
  · exact RhoFloor.Frontier.Track22.murogaWeightBound_track22_certs.1.le.trans (by norm_num)

/-- `[BREAKTHROUGH — FRONT A2]` **100% Unconditional Elementary Genus-0 Jacobi-Sum Floors for
`libsecp256k1` Jacobian Coordinate Point Validation `(X, Z) ↦ isValidSecpX(X / Z²)`
(ZERO Stepanov, ZERO Weil, ZERO `G4`, ZERO Hypotheses!):**
1. Direct unweighted `±1` operator norm: `HasOpNormLe (boolSignMatrix secpJacobianValid) (3 √2 √p)`;
2. Full `(ZMod p)ˣ × (ZMod p)ˣ` exponential sign-rank: **`2 ^ 125 < signRank`**;
3. Full `(ZMod p)ˣ × (ZMod p)ˣ` linear `UPP` communication: **`126 ≤ P.depth`** bits;
4. 255-bit share (`Cube 255`) exponential sign-rank: **`2 ^ 124 < signRank`**;
5. 255-bit share linear `UPP` communication: **`125 ≤ P.depth`** bits;
6. Depth-2 `THR_W ∘ RealLTF` exponential weight-sum: **`2 ^ 118 < C.weightSum`**;
7. Depth-2 `MAJ_s ∘ RealLTF` & concrete 510-bit `PTFFloor.evalLTF` exponential gate count: **`2 ^ 118 < s`**;
8. Unrestricted depth-2 `THR_s ∘ THR` concrete gate floor: **`57 ≤ s`** gates! -/
theorem secp256k1_jacobian_valid_floors :
    (HasOpNormLe (boolSignMatrix secpJacobianValid) (3 * Real.sqrt 2 * Real.sqrt (Secp256k1.p : ℝ))) ∧
    (2 ^ 125 < signRank (boolSignMatrix secpJacobianValid)) ∧
    (∀ P : UPPProtocol (ZMod Secp256k1.p)ˣ (ZMod Secp256k1.p)ˣ,
      P.Computes secpJacobianValid → 126 ≤ P.depth) ∧
    (2 ^ 124 < signRank (boolSignMatrix secpJacobianValidBits)) ∧
    (∀ P : UPPProtocol (Cube 255) (Cube 255),
      P.Computes secpJacobianValidBits → 125 ≤ P.depth) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpJacobianValidBits u v) → 2 ^ 118 < C.weightSum) ∧
    (∀ {s : ℕ} (C : MajOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpJacobianValidBits u v) → 2 ^ 118 < s) ∧
    (∀ {s : ℕ} (w : Fin s → Fin (255 + 255) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
      (∀ u v : Cube 255,
        decide (topThr ≤ ∑ i : Fin s, if evalLTF (w i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
          secpJacobianValidBits u v) →
      2 ^ 118 < s) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpJacobianValidBits u v) → 57 ≤ s) := by
  have h7_ne : (7 : ZMod Secp256k1.p) ≠ 0 := by
    intro h0
    have hdvd : Secp256k1.p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 Secp256k1.p).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hgt : 7 < Secp256k1.p := by decide
    omega
  have hOp_raw : HasOpNormLe (boolSignMatrix secpJacobianValid)
      (3 * Real.sqrt 2 * Real.sqrt (Secp256k1.p : ℝ)) := by
    have h := (cubic_quadChar_proj_and_jac_hasOpNormLe (p := Secp256k1.p) (by decide)
      secp256k1_seven_not_cube.2.1 h7_ne).2
    have hmat : boolSignMatrix secpJacobianValid =
        mulDivSqMatrix (fun x : (ZMod Secp256k1.p)ˣ =>
          -(quadraticChar (ZMod Secp256k1.p) (((x : ZMod Secp256k1.p)) ^ 3 + 7) : ℝ)) := by
      ext X Z
      exact boolSign_isSquareBool_eq_neg_quadChar secp256k1_seven_not_cube.1
        ((X * (Z ^ 2)⁻¹ : (ZMod Secp256k1.p)ˣ) : ZMod Secp256k1.p)
    rwa [← hmat] at h
  have hsp_lt : Real.sqrt (Secp256k1.p : ℝ) < (2 : ℝ) ^ 128 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hp_lt : (Secp256k1.p : ℝ) < (2 : ℝ) ^ 256 := by exact_mod_cast Secp256k1.p_bit_bounds.2
    have hpow : ((2 : ℝ) ^ 128) ^ 2 = (2 : ℝ) ^ 256 := by norm_num
    linarith
  have hsp_pos : 0 < Real.sqrt (Secp256k1.p : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Secp256k1.p_prime.pos)
  have hsqrt2_lt : Real.sqrt 2 < (1415 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hB_pos : 0 < 3 * Real.sqrt 2 * Real.sqrt (Secp256k1.p : ℝ) := by positivity
  have h3s2_lt : 3 * Real.sqrt 2 * Real.sqrt (Secp256k1.p : ℝ) < (4245 / 1000 : ℝ) * (2 : ℝ) ^ 128 := by
    have h1 : 3 * Real.sqrt 2 < (4245 / 1000 : ℝ) := by linarith
    nlinarith
  have hpm1_gt : (1999 / 1000 : ℝ) * (2 : ℝ) ^ 255 < ((Secp256k1.p - 1 : ℕ) : ℝ) := by
    have hnat : 1999 * 2 ^ 255 < 1000 * (Secp256k1.p - 1) := by norm_num [Secp256k1.p]
    have hreal : (1999 : ℝ) * (2 : ℝ) ^ 255 < (1000 : ℝ) * ((Secp256k1.p - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hst := stairConst_255_le_116
  refine unweighted_units_opNorm_to_floors (p := Secp256k1.p) (b := 255)
    (sr_full := 125) (sr_cube := 124) (W_tgt := 2 ^ 118) (s_thr_tgt := 57)
    secp256k1_two_pow_255_lt_p (by decide) hB_pos hOp_raw ?_ ?_ ?_ ?_
  · have hpow : (2 : ℝ) ^ 255 = (2 : ℝ) ^ 125 * (2 : ℝ) ^ 128 * 4 := by norm_num
    have h1 : (2 : ℝ) ^ 125 * (3 * Real.sqrt 2 * Real.sqrt (Secp256k1.p : ℝ)) <
        (4245 / 1000 : ℝ) * ((2 : ℝ) ^ 125 * (2 : ℝ) ^ 128) := by nlinarith
    have h2 : (4245 / 1000 : ℝ) * ((2 : ℝ) ^ 125 * (2 : ℝ) ^ 128) < (1999 / 1000) * (2 : ℝ) ^ 255 := by
      rw [hpow]; nlinarith
    linarith
  · have hpow : (2 : ℝ) ^ 255 = (2 : ℝ) ^ 124 * (2 : ℝ) ^ 128 * 8 := by norm_num
    have h1 : (2 : ℝ) ^ 124 * (3 * Real.sqrt 2 * Real.sqrt (Secp256k1.p : ℝ)) <
        (4245 / 1000 : ℝ) * ((2 : ℝ) ^ 124 * (2 : ℝ) ^ 128) := by nlinarith
    rw [hpow]; nlinarith
  · have hpow : (2 : ℝ) ^ 255 = (2 : ℝ) ^ 118 * (2 : ℝ) ^ 128 * 512 := by norm_num
    have hcast : ((2 ^ 118 : ℕ) : ℝ) = (2 : ℝ) ^ 118 := by rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast]
    have h1 : (2 : ℝ) ^ 118 * (stairConst (2 ^ 255) + 1) * (3 * Real.sqrt 2 * Real.sqrt (Secp256k1.p : ℝ)) ≤
        (2 : ℝ) ^ 118 * 116 * (3 * Real.sqrt 2 * Real.sqrt (Secp256k1.p : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst (by positivity)) hB_pos.le
    have h2 : (2 : ℝ) ^ 118 * 116 * (3 * Real.sqrt 2 * Real.sqrt (Secp256k1.p : ℝ)) <
        (4925 / 10 : ℝ) * ((2 : ℝ) ^ 118 * (2 : ℝ) ^ 128) := by nlinarith
    rw [hpow]; nlinarith
  · exact RhoFloor.Frontier.Track22.murogaWeightBound_track22_certs.1.le.trans (by norm_num)

end Section1FrontAProjectiveJacobianJacobi

/-! ## Section 2 (Front B): 100% Unconditional 2-Party Additively Shared BIP-340 Public-Key ECDLP (`x(kG) = u + v mod p`) via Track 21 `E1` + Track 22 `sineMask` (ZERO `G4`!) -/

section Section2FrontBSharedBIP340ECDLP

/-! ### 2A. Smooth Odd `msbSinMask`, Exponential Helpers, & Cofactor-1 BIP-340 Fiber Geometry -/

/-- Smooth odd single-frequency witness `msbSinMask q k = sin(2π k.val / q)` on `ZMod q`
with exact Fourier `L¹` norm `1` and exact sign matching `msb(k) := decide (q < 2 * k.val)`. -/
noncomputable def msbSinMask (q : ℕ) (k : ZMod q) : ℝ :=
  Real.sin (2 * Real.pi * (k.val : ℝ) / (q : ℝ))

private lemma local_stdAddChar_natCast_eq_exp_t27 {m : ℕ} [NeZero m] (a : ℕ) :
    (ZMod.stdAddChar (a : ZMod m) : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.pi * (a : ℝ) / (m : ℝ) : ℝ) : ℂ)) := by
  rw [← Int.cast_natCast a, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

private lemma local_stdAddChar_eq_complex_exp_t27 {m : ℕ} [NeZero m] (a : ZMod m) :
    (ZMod.stdAddChar a : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (m : ℂ)) := by
  have h := local_stdAddChar_natCast_eq_exp_t27 (m := m) a.val
  rw [ZMod.natCast_zmod_val] at h
  rw [h]; congr 1; push_cast; ring

private lemma local_star_stdAddChar_t27 {m : ℕ} [NeZero m] (a : ZMod m) :
    starRingEnd ℂ (ZMod.stdAddChar a : ℂ) = (ZMod.stdAddChar (-a) : ℂ) := by
  have hunit : (ZMod.stdAddChar a : ℂ) * starRingEnd ℂ (ZMod.stdAddChar a : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ZMod.stdAddChar_apply, Circle.norm_coe]
    norm_num
  have hneg : (ZMod.stdAddChar a : ℂ) * (ZMod.stdAddChar (-a) : ℂ) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hne : (ZMod.stdAddChar a : ℂ) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hneg; exact zero_ne_one hneg
  exact mul_left_cancel₀ hne (hunit.trans hneg.symm)

theorem msbSinMask_zero {q : ℕ} [NeZero q] : msbSinMask q 0 = 0 := by
  unfold msbSinMask; simp

/-- Exact 2-exponential decomposition of `msbSinMask q`:
`msbSinMask q k = (-i/2) ψ_q(1 * k) + (i/2) ψ_q((-1) * k)` (`‖msbSinMask q‖_A = 1`, zero DC). -/
theorem msbSinMask_eq_exp {q : ℕ} [NeZero q] (k : ZMod q) :
    ((msbSinMask q k : ℝ) : ℂ) =
      (-(Complex.I / 2)) * (ZMod.stdAddChar ((1 : ZMod q) * k) : ℂ) +
      (Complex.I / 2) * (ZMod.stdAddChar ((-(1 : ZMod q)) * k) : ℂ) := by
  set θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (q : ℝ)
  have hpos : (ZMod.stdAddChar ((1 : ZMod q) * k) : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [one_mul, local_stdAddChar_eq_complex_exp_t27]
    congr 1; dsimp only [θ]; push_cast; ring
  have hneg : (ZMod.stdAddChar ((-(1 : ZMod q)) * k) : ℂ) = Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I) := by
    have hstar : (ZMod.stdAddChar ((-(1 : ZMod q)) * k) : ℂ) =
        starRingEnd ℂ (ZMod.stdAddChar ((1 : ZMod q) * k) : ℂ) := by
      rw [local_star_stdAddChar_t27]; congr 1; ring
    rw [hstar, hpos, ← Complex.exp_conj]; congr 1; simp
  rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.cos_neg, Complex.sin_neg]
  unfold msbSinMask; dsimp only [θ]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hcos : Complex.cos (θ : ℂ) = ((Real.cos θ : ℝ) : ℂ) := (Complex.ofReal_cos θ).symm
  have hsin : Complex.sin (θ : ℂ) = ((Real.sin θ : ℝ) : ℂ) := (Complex.ofReal_sin θ).symm
  rw [hcos, hsin]
  linear_combination (Real.sin θ : ℂ) * hI2

theorem msbSinMask_neg {q : ℕ} [NeZero q] (k : ZMod q) :
    msbSinMask q (-k) = -msbSinMask q k := by
  have hC : ((msbSinMask q (-k) : ℝ) : ℂ) = ((-msbSinMask q k : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, msbSinMask_eq_exp (-k), msbSinMask_eq_exp k]
    have h1 : (1 : ZMod q) * -k = -(1 : ZMod q) * k := by ring
    have h2 : (-(1 : ZMod q)) * -k = (1 : ZMod q) * k := by ring
    rw [h1, h2]; ring
  exact Complex.ofReal_injective hC

/-- Exact sign agreement and absolute value of `msbSinMask q k` with `boolSign (decide (q < 2 * k.val))`
for EVERY odd `q ≥ 3` and EVERY `k : ZMod q`! -/
theorem msbSinMask_sign_and_abs {q : ℕ} [NeZero q] (hq_odd : Odd q) (k : ZMod q) :
    0 ≤ msbSinMask q k * (boolSign (decide (q < 2 * k.val)) : ℝ) ∧
    msbSinMask q k * (boolSign (decide (q < 2 * k.val)) : ℝ) =
      |Real.sin (2 * Real.pi * (k.val : ℝ) / (q : ℝ))| ∧
    |msbSinMask q k| = |Real.sin (2 * Real.pi * (k.val : ℝ) / (q : ℝ))| := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  by_cases hk0 : k = 0
  · subst hk0; simp [msbSinMask_zero]
  · have hpos : 1 ≤ k.val := ZMod.val_pos.mpr hk0
    have hlt : k.val < q := k.val_lt
    rcases hq_odd with ⟨m, hm⟩
    have hne : 2 * k.val ≠ q := by omega
    by_cases hhi : q < 2 * k.val
    · have hgt_pi : Real.pi < 2 * Real.pi * (k.val : ℝ) / (q : ℝ) := by
        rw [lt_div_iff₀ hq_pos]
        have h2k : (q : ℝ) < 2 * (k.val : ℝ) := by exact_mod_cast hhi
        nlinarith [Real.pi_pos]
      have hlt_2pi : 2 * Real.pi * (k.val : ℝ) / (q : ℝ) < 2 * Real.pi := by
        rw [div_lt_iff₀ hq_pos]
        have hklt : (k.val : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hlt
        nlinarith [Real.pi_pos]
      have hsin_neg : Real.sin (2 * Real.pi * (k.val : ℝ) / (q : ℝ)) < 0 := by
        have hpos' : 0 < Real.sin (2 * Real.pi * (k.val : ℝ) / (q : ℝ) - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hsub : Real.sin (2 * Real.pi * (k.val : ℝ) / (q : ℝ)) =
            -Real.sin (2 * Real.pi * (k.val : ℝ) / (q : ℝ) - Real.pi) := by
          have harg : 2 * Real.pi * (k.val : ℝ) / (q : ℝ) =
              (2 * Real.pi * (k.val : ℝ) / (q : ℝ) - Real.pi) + Real.pi := by ring
          conv_lhs => rw [harg]
          rw [Real.sin_add_pi]
        linarith
      have hbs : (boolSign (decide (q < 2 * k.val)) : ℝ) = -1 := by
        rw [decide_eq_true hhi]; simp [boolSign]
      unfold msbSinMask
      rw [hbs, mul_neg_one, abs_of_neg hsin_neg]
      exact ⟨by linarith, rfl, rfl⟩
    · have hlo : 2 * k.val < q := by omega
      have hgt_0 : 0 < 2 * Real.pi * (k.val : ℝ) / (q : ℝ) := by
        have hkpos : (0 : ℝ) < (k.val : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      have hlt_pi : 2 * Real.pi * (k.val : ℝ) / (q : ℝ) < Real.pi := by
        rw [div_lt_iff₀ hq_pos]
        have h2k : 2 * (k.val : ℝ) < (q : ℝ) := by exact_mod_cast hlo
        nlinarith [Real.pi_pos]
      have hsin_pos : 0 < Real.sin (2 * Real.pi * (k.val : ℝ) / (q : ℝ)) :=
        Real.sin_pos_of_pos_of_lt_pi hgt_0 hlt_pi
      have hbs : (boolSign (decide (q < 2 * k.val)) : ℝ) = 1 := by
        rw [decide_eq_false hhi]; simp [boolSign]
      unfold msbSinMask
      rw [hbs, mul_one, abs_of_pos hsin_pos]
      exact ⟨hsin_pos.le, rfl, rfl⟩

/-- Exact telescoping identity `∑_{m=1}^{M₀} 4 / (4 m² - 1) = 2 - 2 / (2 M₀ + 1)`
(self-contained copy of Track 22's private helper). -/
private lemma sum_four_div_four_sq_sub_one_Icc_t27 (M₀ : ℕ) :
    ∑ m ∈ Finset.Icc 1 M₀, (4 : ℝ) / (4 * (m : ℝ) ^ 2 - 1) =
      2 - 2 / (2 * (M₀ : ℝ) + 1) := by
  induction M₀ with
  | zero => simp
  | succ k ih =>
    have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), ih]
    have h1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * ((k : ℝ) + 1) + 1 ≠ 0 := by positivity
    have h3 : 4 * ((k : ℝ) + 1) ^ 2 - 1 ≠ 0 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    push_cast
    field_simp [h1, h2, h3]
    ring

private lemma absSinOsc_coeff_sum_t27 (M₀ : ℕ) :
    (4 / Real.pi) * ∑ m ∈ Finset.Icc 1 M₀, (4 * (m : ℝ) ^ 2 - 1)⁻¹ =
      RhoFloor.Frontier.Track22.absSinMean M₀ := by
  have h1 : (4 / Real.pi) * ∑ m ∈ Finset.Icc 1 M₀, (4 * (m : ℝ) ^ 2 - 1)⁻¹ =
      (1 / Real.pi) * ∑ m ∈ Finset.Icc 1 M₀, (4 : ℝ) / (4 * (m : ℝ) ^ 2 - 1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [h1, sum_four_div_four_sq_sub_one_Icc_t27]
  unfold RhoFloor.Frontier.Track22.absSinMean; ring

private lemma cos_two_pi_nat_mul_eq_exp {q : ℕ} [NeZero q] (r : ℕ) (t : ZMod q) :
    ((Real.cos (2 * Real.pi * (r : ℝ) * (t.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (ZMod.stdAddChar ((r : ZMod q) * t) : ℂ) +
      (1 / 2 : ℂ) * (ZMod.stdAddChar (-(r : ZMod q) * t) : ℂ) := by
  set φ : ℝ := 2 * Real.pi * (r : ℝ) * (t.val : ℝ) / (q : ℝ)
  have hpos : (ZMod.stdAddChar ((r : ZMod q) * t) : ℂ) = Complex.exp ((φ : ℂ) * Complex.I) := by
    have hnat : (r : ZMod q) * t = ((r * t.val : ℕ) : ZMod q) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hnat, local_stdAddChar_natCast_eq_exp_t27]
    congr 1; dsimp only [φ]; push_cast; ring
  have hneg : (ZMod.stdAddChar (-(r : ZMod q) * t) : ℂ) = Complex.exp ((-(φ : ℝ) : ℂ) * Complex.I) := by
    have hstar : (ZMod.stdAddChar (-(r : ZMod q) * t) : ℂ) =
        starRingEnd ℂ (ZMod.stdAddChar ((r : ZMod q) * t) : ℂ) := by
      rw [local_star_stdAddChar_t27]; congr 1; ring
    rw [hstar, hpos, ← Complex.exp_conj]; congr 1; simp
  rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.cos_neg, Complex.sin_neg]
  rw [← Complex.ofReal_cos]; ring

/-- **Universal Cofactor-1 BIP-340 Abscissa-Fiber Geometry Lemma:**
For ANY smooth short Weierstrass curve `E` over `𝔽_p` (`p ≥ 5` prime) with cofactor-1 prime-order
generator `G` of order `n` (`3 ≤ n` prime, satisfying the explicit Hasse margins):
for EVERY `k : ZMod n` with `k ≠ 0`:
1. `affPointX ((-k).val • G) = affPointX (k.val • G)`;
2. `affPointY ((-k).val • G) = -affPointY (k.val • G)`;
3. `affPointY (k.val • G) ≠ 0`;
4. `affPointX (k₁.val • G) = affPointX (k₂.val • G) ↔ k₁ = k₂ ∨ k₁ = -k₂` (exact 2-element fibers `{k_e, -k_e}` with one even `y` and one odd `y`!). -/
theorem cofactor_one_bip340_fiber_geom
    {p n : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p) (hn3 : 3 ≤ n)
    (a b : ZMod p) (hΔ : (RhoFloor.Frontier.Track21.shortWeierstrass a b).Δ ≠ 0)
    (G : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point)
    (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2) :
    (∀ k : ZMod n, k ≠ 0 →
      RhoFloor.Frontier.Track21.affPointX ((-k).val • G) =
        RhoFloor.Frontier.Track21.affPointX (k.val • G) ∧
      RhoFloor.Frontier.Track21.affPointY ((-k).val • G) =
        -RhoFloor.Frontier.Track21.affPointY (k.val • G) ∧
      RhoFloor.Frontier.Track21.affPointY (k.val • G) ≠ 0) ∧
    (∀ k₁ k₂ : ZMod n, k₁ ≠ 0 → k₂ ≠ 0 →
      (RhoFloor.Frontier.Track21.affPointX (k₁.val • G) =
          RhoFloor.Frontier.Track21.affPointX (k₂.val • G) ↔ k₁ = k₂ ∨ k₁ = -k₂)) := by
  have : NeZero n := ⟨hn.out.ne_zero⟩
  obtain ⟨e, he_val, _⟩ := RhoFloor.Frontier.Track21.shortWeierstrass_cofactor_one_addEquiv
    hp5 a b hΔ G hG_ne hnG hle hsq
  have hneg_eq : ∀ k : ZMod n, (-k).val • G = -(k.val • G) := fun k => by
    rw [← he_val (-k), ← he_val k, map_neg]
  have hne0_pt : ∀ k : ZMod n, k ≠ 0 → k.val • G ≠ 0 := fun k hk h0 => by
    rw [← he_val k] at h0
    exact hk (e.injective (h0.trans (map_zero e).symm))
  have hneg_some : ∀ (x y : ZMod p)
      (hns : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Nonsingular x y),
      -(WeierstrassCurve.Affine.Point.some x y hns) =
        WeierstrassCurve.Affine.Point.some x (-y) (by
          have heq : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.negY x y = -y := by
            change -y - 0 * x - 0 = -y; ring
          rw [← heq]; exact (WeierstrassCurve.Affine.nonsingular_neg x y).mpr hns) := by
    intro x y hns
    change WeierstrassCurve.Affine.Point.some x
      ((RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.negY x y) _ = _
    congr 1; change -y - 0 * x - 0 = -y; ring
  have hpart1 : ∀ k : ZMod n, k ≠ 0 →
      RhoFloor.Frontier.Track21.affPointX ((-k).val • G) =
        RhoFloor.Frontier.Track21.affPointX (k.val • G) ∧
      RhoFloor.Frontier.Track21.affPointY ((-k).val • G) =
        -RhoFloor.Frontier.Track21.affPointY (k.val • G) ∧
      RhoFloor.Frontier.Track21.affPointY (k.val • G) ≠ 0 := by
    intro k hk
    cases hP : (k.val • G) with
    | zero => exact absurd hP (hne0_pt k hk)
    | some x y hns =>
      have hy_ne : y ≠ 0 := by
        intro hy0; subst hy0
        have hself : k.val • G = -(k.val • G) := by rw [hP, hneg_some]; simp
        have h2e : e (k + k) = 0 := by
          rw [map_add, he_val k]
          calc k.val • G + k.val • G = k.val • G + -(k.val • G) := by nth_rw 2 [hself]
            _ = 0 := add_neg_cancel _
        have h2k : (2 : ZMod n) * k = 0 := by
          have hk2 : k + k = 0 := e.injective (h2e.trans (map_zero e).symm)
          linear_combination hk2
        have h2ne : (2 : ZMod n) ≠ 0 := by
          intro h0
          have hdvd := (ZMod.natCast_eq_zero_iff 2 n).mp h0
          have hle2 := Nat.le_of_dvd (by decide) hdvd; omega
        exact hk ((mul_eq_zero.mp h2k).resolve_left h2ne)
      rw [hneg_eq k, hP, hneg_some]
      exact ⟨rfl, rfl, hy_ne⟩
  refine ⟨hpart1, ?_⟩
  intro k₁ k₂ hk₁ hk₂
  constructor
  · intro hx_eq
    cases hP₁ : (k₁.val • G) with
    | zero => exact absurd hP₁ (hne0_pt k₁ hk₁)
    | some x₁ y₁ hns₁ =>
      cases hP₂ : (k₂.val • G) with
      | zero => exact absurd hP₂ (hne0_pt k₂ hk₂)
      | some x₂ y₂ hns₂ =>
        rw [hP₁, hP₂] at hx_eq
        change x₁ = x₂ at hx_eq
        subst hx_eq
        have heq₁ := (RhoFloor.Frontier.Track21.shortWeierstrass_equation_iff a b x₁ y₁).mp hns₁.1
        have heq₂ := (RhoFloor.Frontier.Track21.shortWeierstrass_equation_iff a b x₁ y₂).mp hns₂.1
        have hysq : y₁ ^ 2 = y₂ ^ 2 := heq₁.trans heq₂.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with rfl | hyneg
        · left
          apply e.injective
          rw [he_val k₁, he_val k₂, hP₁, hP₂]
        · right
          subst hyneg
          apply e.injective
          rw [he_val k₁, map_neg, he_val k₂, hP₁, hP₂, hneg_some]
  · rintro (rfl | rfl)
    · rfl
    · exact (hpart1 k₂ hk₂).1

/-! ### 2B. Universal Master Theorem for 2-Party Additively Shared BIP-340 Public-Key ECDLP (`E1` Only, ZERO `G4`!) -/

/-- Exact total-completion specification for 2-party additively shared BIP-340 public-key ECDLP
on `ZMod p × ZMod p`: whenever `u + v = x(k • G)` for a canonical even-`y` BIP-340 curve point
`k • G` (`k ≠ 0`), `F u v` must return `tgt k` (`lsb(k)` or `msb(k)`). On non-curve pairs
where `u + v` is not a valid curve abscissa, `F u v` is completely arbitrary! -/
def ComputesSharedBIP340Bit {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (a b : ZMod p) (G : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point)
    (F : ZMod p → ZMod p → Bool) (tgt : ZMod n → Bool) : Prop :=
  ∀ (u v : ZMod p) (k : ZMod n), k ≠ 0 →
    RhoFloor.Frontier.Track21.affPointX (k.val • G) = u + v →
    (RhoFloor.Frontier.Track21.affPointY (k.val • G)).val % 2 = 0 →
    F u v = tgt k

/-- Exact `2w`-bit Boolean total-completion specification on `Cube w × Cube w` (`2 ^ w ≤ p`) for
2-party additively shared BIP-340 public-key ECDLP (`x(k • G) = u + v mod p`). -/
def ComputesSharedBIP340BitBits {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (a b : ZMod p) (G : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point)
    (w : ℕ) (F : Cube w → Cube w → Bool) (tgt : ZMod n → Bool) : Prop :=
  ∀ (u v : Cube w) (k : ZMod n), k ≠ 0 →
    RhoFloor.Frontier.Track21.affPointX (k.val • G) =
      RhoFloor.Frontier.Track22.cubeToZMod p w u + RhoFloor.Frontier.Track22.cubeToZMod p w v →
    (RhoFloor.Frontier.Track21.affPointY (k.val • G)).val % 2 = 0 →
    F u v = tgt k

/-- **Master 100% Unconditional `E1`-Only Theorem for 2-Party Additively Shared BIP-340 Public-Key
ECDLP (`x(k • G) = u + v mod p`, ZERO `G4`, ZERO Hypotheses!):**
Works simultaneously for EVERY cofactor-1 prime-order smooth curve `(p, n, a, b, G)`, BOTH
`lsb(k)` (`t = sineMask n`, `sc = 1`) AND `msb(k)` (`t = msbSinMask n`, `sc = 2`), and EVERY
total Boolean completion `F` (completely unconstrained on invalid/non-residue pairs `u + v`!). -/
theorem shared_bip340_ecdlp_master_floors
    {p n w M₀ sc : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime]
    (hp5 : 5 ≤ p) (hn3 : 3 ≤ n) (_hw1 : 1 ≤ w) (hwp : 2 ^ w ≤ p)
    (hM₀1 : 1 ≤ M₀) (hM₀p : M₀ < p) (hsc_pos : 1 ≤ sc) (hM₀n : sc * M₀ < n)
    (a b : ZMod p) (hΔ : (RhoFloor.Frontier.Track21.shortWeierstrass a b).Δ ≠ 0)
    (G : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point)
    (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (tgt : ZMod n → Bool) (t : ZMod n → ℝ) (freq : ZMod n) (c_pos c_neg : ℂ)
    (ht_neg : ∀ k : ZMod n, t (-k) = -t k)
    (ht_exp : ∀ k : ZMod n,
      (t k : ℂ) = c_pos * (ZMod.stdAddChar (freq * k) : ℂ) +
        c_neg * (ZMod.stdAddChar ((-freq) * k) : ℂ))
    (hc_L1 : ‖c_pos‖ + ‖c_neg‖ ≤ 1)
    (ht_sign : ∀ k : ZMod n, k ≠ 0 →
      0 ≤ t k * (boolSign (tgt k) : ℝ) ∧
      t k * (boolSign (tgt k) : ℝ) = |Real.sin ((sc : ℝ) * Real.pi * (k.val : ℝ) / (n : ℝ))|) :
    let μ : ℝ := RhoFloor.Frontier.Track22.absSinMean M₀
    let μ_tot : ℝ := μ ^ 2 * ((n - 1 : ℕ) : ℝ) / (p : ℝ)
    let B_M : ℝ := 4 * Real.sqrt (p : ℝ)
    let B_E : ℝ := 14 * μ ^ 2 * Real.sqrt (p : ℝ)
    (∀ F : ZMod p → ZMod p → Bool, ComputesSharedBIP340Bit a b G F tgt →
      (μ_tot * (p : ℝ) ≤ (signRank (boolSignMatrix F) : ℝ) * (B_M + B_E)) ∧
      (∀ P : UPPProtocol (ZMod p) (ZMod p), P.Computes F →
        Nat.clog 2 (signRank (boolSignMatrix F)) ≤ P.depth)) ∧
    (∀ F : Cube w → Cube w → Bool, ComputesSharedBIP340BitBits a b G w F tgt →
      (μ_tot * ((2 : ℝ) ^ w) ≤ (signRank (boolSignMatrix F) : ℝ) * (B_M + B_E)) ∧
      (∀ P : UPPProtocol (Cube w) (Cube w), P.Computes F →
        Nat.clog 2 (signRank (boolSignMatrix F)) ≤ P.depth) ∧
      (B_M + B_E < μ_tot * ((2 : ℝ) ^ w) →
        ∀ {s : ℕ} (C : ThrOfLTF s (Cube w) (Cube w)),
          (∀ u v, C.eval u v = F u v) →
          μ_tot * ((2 : ℝ) ^ w) - B_E ≤
            (C.weightSum : ℝ) * (stairConst (2 ^ w) + 1) * B_M)) := by
  intro μ μ_tot B_M B_E
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero n := ⟨hn.out.ne_zero⟩
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hn_odd : Odd n := hn.out.odd_of_ne_two (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hμ_pos : 0 < μ := RhoFloor.Frontier.Track22.absSinMean_pos hM₀1
  have hμ_tot_pos : 0 < μ_tot := by dsimp only [μ_tot]; positivity
  have hBM_nn : 0 ≤ B_M := by dsimp only [B_M]; positivity
  have hBE_nn : 0 ≤ B_E := by dsimp only [B_E]; positivity
  -- Extract Track 21's unconditional full `E1` bound in `stdAddChar` form!
  have hE1_std : ∀ (α : ZMod n) (ξ η : ZMod p), (ξ ≠ 0 ∨ η ≠ 0) →
      ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (ZMod.stdAddChar (α * k) : ℂ) *
          (ZMod.stdAddChar (ξ * RhoFloor.Frontier.Track21.affPointX (k.val • G) +
            η * RhoFloor.Frontier.Track21.affPointY (k.val • G)) : ℂ)‖ ≤
        if η ≠ 0 then 4 * Real.sqrt (p : ℝ) else 3 * Real.sqrt (p : ℝ) := fun α ξ η hξη => by
    have h := RhoFloor.Frontier.Track21.cofactor_one_full_E1_sharp_weil
      hp5 a b hΔ G hG_ne hnG hle hsq α ξ η hξη
    simpa only [← local_stdAddChar_eq_complex_exp_t27] using h
  have hPureLang : ∀ (α : ZMod n), α ≠ 0 →
      (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, (ZMod.stdAddChar (α * k) : ℂ)) = -1 := fun α hα => by
    have h := RhoFloor.Frontier.Track21.cofactor_one_zero_additive_nontriv_eq_neg_one
      hp5 a b hΔ G hG_ne hnG hle hsq hα
    simpa only [← local_stdAddChar_eq_complex_exp_t27] using h
  -- Extract cofactor-1 fiber geometry (`{k_e, -k_e}`).
  obtain ⟨hneg_sym, hfib_eq⟩ := cofactor_one_bip340_fiber_geom hp5 hn3 a b hΔ G hG_ne hnG hle hsq
  let Xpt : ZMod n → ZMod p := fun k => RhoFloor.Frontier.Track21.affPointX (k.val • G)
  let Ypt : ZMod n → ZMod p := fun k => RhoFloor.Frontier.Track21.affPointY (k.val • G)
  -- 1. Build the Hankel witness `W : ZMod p → ℝ` (`W(x) = 0` on non-curve `x`!).
  let W : ZMod p → ℝ := fun x =>
    ∑ k ∈ ((Finset.univ : Finset (ZMod n)).erase 0).filter (fun k => Xpt k = x),
      RhoFloor.Frontier.Track22.sineMask p (Ypt k) * t k
  let M_full : Matrix (ZMod p) (ZMod p) ℝ := RhoFloor.Frontier.Track22.hankelMatrix W
  -- 2. Prove `HasOpNormLe M_full (4 √p)` via Track 21's unconditional `E1`!
  have hM_op : HasOpNormLe M_full B_M := by
    refine RhoFloor.Frontier.Track22.hankelMatrix_hasOpNormLe_of_fourier_le W hBM_nn fun ξ => ?_
    unfold zmodFourier
    -- Collapse `∑ x, (∑_{k : Xpt k = x} ...) e_p(ξ x) = ∑_{k ≠ 0} ... e_p(ξ Xpt k)`!
    have hcoll : ∑ x : ZMod p, (W x : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ) =
        ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (RhoFloor.Frontier.Track22.sineMask p (Ypt k) : ℂ) * (t k : ℂ) *
            (ZMod.stdAddChar (ξ * Xpt k) : ℂ) := by
      have h1 : ∀ x : ZMod p, (W x : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ) =
          ∑ k ∈ ((Finset.univ : Finset (ZMod n)).erase 0).filter (fun k => Xpt k = x),
            (RhoFloor.Frontier.Track22.sineMask p (Ypt k) : ℂ) * (t k : ℂ) *
              (ZMod.stdAddChar (ξ * Xpt k) : ℂ) := fun x => by
        simp only [W, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [(Finset.mem_filter.mp hk).2]
      simp_rw [h1]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hcoll]
    -- Expand `sineMask p (Ypt k)` (2 terms `±halfFreq p ≠ 0`) and `t k` (2 terms `±freq`)!
    set hfp : ZMod p := RhoFloor.Frontier.Track22.halfFreq p
    have hhfp_ne : hfp ≠ 0 := RhoFloor.Frontier.Track22.halfFreq_ne_zero (by omega)
    have hnhfp_ne : -hfp ≠ 0 := neg_ne_zero.mpr hhfp_ne
    let S_term : ZMod n → ZMod p → ℂ := fun α η =>
      ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        (ZMod.stdAddChar (α * k) : ℂ) * (ZMod.stdAddChar (ξ * Xpt k + η * Ypt k) : ℂ)
    have hexpand :
        ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
            (RhoFloor.Frontier.Track22.sineMask p (Ypt k) : ℂ) * (t k : ℂ) *
              (ZMod.stdAddChar (ξ * Xpt k) : ℂ) =
          (Complex.I / 2 * c_pos) * S_term freq hfp +
          (Complex.I / 2 * c_neg) * S_term (-freq) hfp +
          ((-(Complex.I / 2)) * c_pos) * S_term freq (-hfp) +
          ((-(Complex.I / 2)) * c_neg) * S_term (-freq) (-hfp) := by
      simp only [S_term, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [RhoFloor.Frontier.Track22.sineMask_eq_exp, ht_exp]
      have ha1 : (ZMod.stdAddChar (ξ * Xpt k + hfp * Ypt k) : ℂ) =
          (ZMod.stdAddChar (ξ * Xpt k) : ℂ) * (ZMod.stdAddChar (hfp * Ypt k) : ℂ) :=
        AddChar.map_add_eq_mul _ _ _
      have ha2 : (ZMod.stdAddChar (ξ * Xpt k + (-hfp) * Ypt k) : ℂ) =
          (ZMod.stdAddChar (ξ * Xpt k) : ℂ) * (ZMod.stdAddChar ((-hfp) * Ypt k) : ℂ) :=
        AddChar.map_add_eq_mul _ _ _
      rw [ha1, ha2]; ring
    rw [hexpand]
    have hS_le : ∀ α (η : ZMod p), η ≠ 0 → ‖S_term α η‖ ≤ B_M := fun α η hη => by
      have h := hE1_std α ξ η (Or.inr hη)
      rwa [ite_eq_left hη] at h
    have hI2 : ‖Complex.I / 2‖ = 1 / 2 := by rw [norm_div, Complex.norm_I]; norm_num
    have hnI2 : ‖-(Complex.I / 2)‖ = 1 / 2 := by rw [norm_neg, hI2]
    have h1 := norm_add_le
      ((Complex.I / 2 * c_pos) * S_term freq hfp + (Complex.I / 2 * c_neg) * S_term (-freq) hfp +
        ((-(Complex.I / 2)) * c_pos) * S_term freq (-hfp))
      (((-(Complex.I / 2)) * c_neg) * S_term (-freq) (-hfp))
    have h2 := norm_add_le
      ((Complex.I / 2 * c_pos) * S_term freq hfp + (Complex.I / 2 * c_neg) * S_term (-freq) hfp)
      (((-(Complex.I / 2)) * c_pos) * S_term freq (-hfp))
    have h3 := norm_add_le
      ((Complex.I / 2 * c_pos) * S_term freq hfp)
      ((Complex.I / 2 * c_neg) * S_term (-freq) hfp)
    have ht1 : ‖(Complex.I / 2 * c_pos) * S_term freq hfp‖ ≤ (1 / 2) * ‖c_pos‖ * B_M := by
      rw [norm_mul, norm_mul, hI2]
      exact mul_le_mul_of_nonneg_left (hS_le freq hfp hhfp_ne) (by positivity)
    have ht2 : ‖(Complex.I / 2 * c_neg) * S_term (-freq) hfp‖ ≤ (1 / 2) * ‖c_neg‖ * B_M := by
      rw [norm_mul, norm_mul, hI2]
      exact mul_le_mul_of_nonneg_left (hS_le (-freq) hfp hhfp_ne) (by positivity)
    have ht3 : ‖((-(Complex.I / 2)) * c_pos) * S_term freq (-hfp)‖ ≤ (1 / 2) * ‖c_pos‖ * B_M := by
      rw [norm_mul, norm_mul, hnI2]
      exact mul_le_mul_of_nonneg_left (hS_le freq (-hfp) hnhfp_ne) (by positivity)
    have ht4 : ‖((-(Complex.I / 2)) * c_neg) * S_term (-freq) (-hfp)‖ ≤ (1 / 2) * ‖c_neg‖ * B_M := by
      rw [norm_mul, norm_mul, hnI2]
      exact mul_le_mul_of_nonneg_left (hS_le (-freq) (-hfp) hnhfp_ne) (by positivity)
    have hsum_le : (1 / 2) * ‖c_pos‖ * B_M + (1 / 2) * ‖c_neg‖ * B_M +
        (1 / 2) * ‖c_pos‖ * B_M + (1 / 2) * ‖c_neg‖ * B_M ≤ B_M := by
      have : (1 / 2) * ‖c_pos‖ * B_M + (1 / 2) * ‖c_neg‖ * B_M +
          (1 / 2) * ‖c_pos‖ * B_M + (1 / 2) * ‖c_neg‖ * B_M = (‖c_pos‖ + ‖c_neg‖) * B_M := by ring
      rw [this]; nlinarith
    linarith
  -- 3. Build the minorant `m(x)` and oscillatory error matrix `E_full = hankelMatrix (m - μ_tot)`!
  let Ly : ZMod n → ℝ := fun k =>
    RhoFloor.Frontier.Track22.absSinMinorant M₀ (Real.pi * ((Ypt k).val : ℝ) / (p : ℝ))
  let Lk : ZMod n → ℝ := fun k =>
    RhoFloor.Frontier.Track22.absSinMinorant M₀ ((sc : ℝ) * Real.pi * (k.val : ℝ) / (n : ℝ))
  let Ay : ZMod n → ℝ := fun k =>
    RhoFloor.Frontier.Track22.absSinOsc M₀ (Real.pi * ((Ypt k).val : ℝ) / (p : ℝ))
  let Ak : ZMod n → ℝ := fun k =>
    RhoFloor.Frontier.Track22.absSinOsc M₀ ((sc : ℝ) * Real.pi * (k.val : ℝ) / (n : ℝ))
  let m_fn : ZMod p → ℝ := fun x =>
    ∑ k ∈ ((Finset.univ : Finset (ZMod n)).erase 0).filter (fun k => Xpt k = x),
      Ly k * Lk k
  let e_fn : ZMod p → ℝ := fun x => m_fn x - μ_tot
  let E_full : Matrix (ZMod p) (ZMod p) ℝ := RhoFloor.Frontier.Track22.hankelMatrix e_fn
  -- 4. Prove `HasOpNormLe E_full (14 μ² √p)` via Track 21's unconditional `E1`!
  have hE_op : HasOpNormLe E_full B_E := by
    refine RhoFloor.Frontier.Track22.hankelMatrix_hasOpNormLe_of_fourier_le e_fn hBE_nn fun ξ => ?_
    unfold zmodFourier
    have hsplit_e : ∑ x : ZMod p, (e_fn x : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ) =
        (∑ x : ZMod p, (m_fn x : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)) -
        (μ_tot : ℂ) * (∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ)) := by
      simp only [e_fn, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsplit_e]
    have hcoll_m : ∑ x : ZMod p, (m_fn x : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ) =
        ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (Ly k : ℂ) * (Lk k : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ) := by
      have h1 : ∀ x : ZMod p, (m_fn x : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ) =
          ∑ k ∈ ((Finset.univ : Finset (ZMod n)).erase 0).filter (fun k => Xpt k = x),
            (Ly k : ℂ) * (Lk k : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ) := fun x => by
        simp only [m_fn, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [(Finset.mem_filter.mp hk).2]
      simp_rw [h1]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hcoll_m]
    -- Expand `Ly k * Lk k = (μ - Ay k) * (μ - Ak k)` into 4 sums!
    let S00 : ℂ := ((μ ^ 2 : ℝ) : ℂ) *
      ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, (ZMod.stdAddChar (ξ * Xpt k) : ℂ)
    let S01 : ℂ := -((μ : ℂ) *
      ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, (Ak k : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ))
    let S10 : ℂ := -((μ : ℂ) *
      ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, (Ay k : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ))
    let S11 : ℂ :=
      ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        (Ay k : ℂ) * (Ak k : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ)
    have h4split :
        ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
            (Ly k : ℂ) * (Lk k : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ) =
          S00 + S01 + S10 + S11 := by
      simp only [S00, S01, S10, S11, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hLy : (Ly k : ℂ) = (μ : ℂ) - (Ay k : ℂ) := by
        dsimp only [Ly, Ay, μ, RhoFloor.Frontier.Track22.absSinMinorant]; push_cast; ring
      have hLk : (Lk k : ℂ) = (μ : ℂ) - (Ak k : ℂ) := by
        dsimp only [Lk, Ak, μ, RhoFloor.Frontier.Track22.absSinMinorant]; push_cast; ring
      rw [hLy, hLk]; push_cast; ring
    rw [h4split]
    -- Helper: bound `S10` (`≤ 4 μ² √p`) for ALL `ξ` (including `ξ = 0`)!
    have h4pi_norm : ‖(4 / Real.pi : ℂ)‖ = 4 / Real.pi := by
      rw [show (4 / Real.pi : ℂ) = ((4 / Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hhalf_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
    have hcos_y_bound : ∀ (α : ZMod n) (m₁ : ℕ), m₁ ∈ Finset.Icc 1 M₀ →
        ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
            (ZMod.stdAddChar (α * k) : ℂ) *
            ((Real.cos (2 * (m₁ : ℝ) * (Real.pi * ((Ypt k).val : ℝ) / (p : ℝ))) : ℝ) : ℂ) *
            (ZMod.stdAddChar (ξ * Xpt k) : ℂ)‖ ≤ 4 * Real.sqrt (p : ℝ) := by
      intro α m₁ hm₁
      have hm1' := Finset.mem_Icc.mp hm₁
      have hm1_ne : (m₁ : ZMod p) ≠ 0 := by
        intro h0; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff m₁ p).mp h0); omega
      have hnm1_ne : -(m₁ : ZMod p) ≠ 0 := neg_ne_zero.mpr hm1_ne
      have hrew : ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
            (ZMod.stdAddChar (α * k) : ℂ) *
            ((Real.cos (2 * (m₁ : ℝ) * (Real.pi * ((Ypt k).val : ℝ) / (p : ℝ))) : ℝ) : ℂ) *
            (ZMod.stdAddChar (ξ * Xpt k) : ℂ) =
          (1 / 2 : ℂ) * (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
            (ZMod.stdAddChar (α * k) : ℂ) *
            (ZMod.stdAddChar (ξ * Xpt k + (m₁ : ZMod p) * Ypt k) : ℂ)) +
          (1 / 2 : ℂ) * (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
            (ZMod.stdAddChar (α * k) : ℂ) *
            (ZMod.stdAddChar (ξ * Xpt k + (-(m₁ : ZMod p)) * Ypt k) : ℂ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have harg : 2 * (m₁ : ℝ) * (Real.pi * ((Ypt k).val : ℝ) / (p : ℝ)) =
            2 * Real.pi * (m₁ : ℝ) * ((Ypt k).val : ℝ) / (p : ℝ) := by ring
        rw [harg, cos_two_pi_nat_mul_eq_exp, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]; ring
      rw [hrew]
      have hb1 := hE1_std α ξ (m₁ : ZMod p) (Or.inr hm1_ne); rw [ite_eq_left hm1_ne] at hb1
      have hb2 := hE1_std α ξ (-(m₁ : ZMod p)) (Or.inr hnm1_ne); rw [ite_eq_left hnm1_ne] at hb2
      set A₁ : ℂ := ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        (ZMod.stdAddChar (α * k) : ℂ) *
        (ZMod.stdAddChar (ξ * Xpt k + (m₁ : ZMod p) * Ypt k) : ℂ)
      set A₂ : ℂ := ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        (ZMod.stdAddChar (α * k) : ℂ) *
        (ZMod.stdAddChar (ξ * Xpt k + (-(m₁ : ZMod p)) * Ypt k) : ℂ)
      calc ‖(1 / 2 : ℂ) * A₁ + (1 / 2 : ℂ) * A₂‖
          ≤ ‖(1 / 2 : ℂ)‖ * ‖A₁‖ + ‖(1 / 2 : ℂ)‖ * ‖A₂‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ (1 / 2) * (4 * Real.sqrt (p : ℝ)) + (1 / 2) * (4 * Real.sqrt (p : ℝ)) := by
            rw [hhalf_norm]
            exact add_le_add (mul_le_mul_of_nonneg_left hb1 (by norm_num))
              (mul_le_mul_of_nonneg_left hb2 (by norm_num))
        _ = 4 * Real.sqrt (p : ℝ) := by ring
    have hAy_bound : ∀ α : ZMod n,
        ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
            (ZMod.stdAddChar (α * k) : ℂ) * (Ay k : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ)‖ ≤
          μ * (4 * Real.sqrt (p : ℝ)) := by
      intro α
      have hswap : ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
            (ZMod.stdAddChar (α * k) : ℂ) * (Ay k : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ) =
          (4 / Real.pi : ℂ) * ∑ m₁ ∈ Finset.Icc 1 M₀,
            (((4 * (m₁ : ℝ) ^ 2 - 1 : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
                (ZMod.stdAddChar (α * k) : ℂ) *
                ((Real.cos (2 * (m₁ : ℝ) * (Real.pi * ((Ypt k).val : ℝ) / (p : ℝ))) : ℝ) : ℂ) *
                (ZMod.stdAddChar (ξ * Xpt k) : ℂ) := by
        have h1 : ∀ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
            (ZMod.stdAddChar (α * k) : ℂ) * (Ay k : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ) =
            ∑ m₁ ∈ Finset.Icc 1 M₀,
              (4 / Real.pi : ℂ) * (((4 * (m₁ : ℝ) ^ 2 - 1 : ℝ)⁻¹ : ℝ) : ℂ) *
                ((ZMod.stdAddChar (α * k) : ℂ) *
                  ((Real.cos (2 * (m₁ : ℝ) * (Real.pi * ((Ypt k).val : ℝ) / (p : ℝ))) : ℝ) : ℂ) *
                  (ZMod.stdAddChar (ξ * Xpt k) : ℂ)) := fun k _ => by
          dsimp only [Ay, RhoFloor.Frontier.Track22.absSinOsc]
          rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sum,
            Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m₁ _ => by
            rw [Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_inv]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₁ _ => by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      rw [hswap, norm_mul, h4pi_norm]
      let F₁ : ℕ → ℂ := fun m₁ =>
        ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (ZMod.stdAddChar (α * k) : ℂ) *
          ((Real.cos (2 * (m₁ : ℝ) * (Real.pi * ((Ypt k).val : ℝ) / (p : ℝ))) : ℝ) : ℂ) *
          (ZMod.stdAddChar (ξ * Xpt k) : ℂ)
      have hterm : ∀ m₁ ∈ Finset.Icc 1 M₀,
          ‖(((4 * (m₁ : ℝ) ^ 2 - 1 : ℝ)⁻¹ : ℝ) : ℂ) * F₁ m₁‖ ≤
            (4 * (m₁ : ℝ) ^ 2 - 1)⁻¹ * (4 * Real.sqrt (p : ℝ)) := fun m₁ hm₁ => by
        have hm1' : (1 : ℝ) ≤ (m₁ : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm₁).1
        have hden_pos : 0 < 4 * (m₁ : ℝ) ^ 2 - 1 := by nlinarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden_pos)]
        exact mul_le_mul_of_nonneg_left (hcos_y_bound α m₁ hm₁) (inv_nonneg.mpr hden_pos.le)
      calc (4 / Real.pi) * ‖∑ m₁ ∈ Finset.Icc 1 M₀, (((4 * (m₁ : ℝ) ^ 2 - 1 : ℝ)⁻¹ : ℝ) : ℂ) * F₁ m₁‖
          ≤ (4 / Real.pi) * ∑ m₁ ∈ Finset.Icc 1 M₀, ((4 * (m₁ : ℝ) ^ 2 - 1)⁻¹ * (4 * Real.sqrt (p : ℝ))) :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) (by positivity)
        _ = ((4 / Real.pi) * ∑ m₁ ∈ Finset.Icc 1 M₀, (4 * (m₁ : ℝ) ^ 2 - 1)⁻¹) * (4 * Real.sqrt (p : ℝ)) := by
            rw [← Finset.sum_mul, mul_assoc]
        _ = μ * (4 * Real.sqrt (p : ℝ)) := by rw [absSinOsc_coeff_sum_t27]
    -- Bound `‖S10‖ ≤ 4 μ² √p`!
    have hS10_le : ‖S10‖ ≤ 4 * μ ^ 2 * Real.sqrt (p : ℝ) := by
      dsimp only [S10]
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ_pos]
      have h0 := hAy_bound 0
      simp only [zero_mul, AddChar.map_zero_eq_one, one_mul] at h0
      calc μ * ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, (Ay k : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ)‖
          ≤ μ * (μ * (4 * Real.sqrt (p : ℝ))) := mul_le_mul_of_nonneg_left h0 hμ_pos.le
        _ = 4 * μ ^ 2 * Real.sqrt (p : ℝ) := by ring
    -- Bound `‖S11‖ ≤ 4 μ² √p`!
    have hS11_le : ‖S11‖ ≤ 4 * μ ^ 2 * Real.sqrt (p : ℝ) := by
      have hswap : S11 =
          (4 / Real.pi : ℂ) * ∑ m₂ ∈ Finset.Icc 1 M₀,
            (((4 * (m₂ : ℝ) ^ 2 - 1 : ℝ)⁻¹ : ℝ) : ℂ) *
              ((1 / 2 : ℂ) * (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
                  (ZMod.stdAddChar (((sc * m₂ : ℕ) : ZMod n) * k) : ℂ) *
                    (Ay k : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ)) +
               (1 / 2 : ℂ) * (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
                  (ZMod.stdAddChar (-((sc * m₂ : ℕ) : ZMod n) * k) : ℂ) *
                    (Ay k : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ))) := by
        have h1 : ∀ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
            (Ay k : ℂ) * (Ak k : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ) =
            ∑ m₂ ∈ Finset.Icc 1 M₀,
              (4 / Real.pi : ℂ) * (((4 * (m₂ : ℝ) ^ 2 - 1 : ℝ)⁻¹ : ℝ) : ℂ) *
                ((1 / 2 : ℂ) * ((ZMod.stdAddChar (((sc * m₂ : ℕ) : ZMod n) * k) : ℂ) *
                    (Ay k : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ)) +
                 (1 / 2 : ℂ) * ((ZMod.stdAddChar (-((sc * m₂ : ℕ) : ZMod n) * k) : ℂ) *
                    (Ay k : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ))) := fun k _ => by
          dsimp only [Ak, RhoFloor.Frontier.Track22.absSinOsc]
          rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sum,
            Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m₂ _ => ?_
          have harg : 2 * (m₂ : ℝ) * ((sc : ℝ) * Real.pi * (k.val : ℝ) / (n : ℝ)) =
              2 * Real.pi * ((sc * m₂ : ℕ) : ℝ) * (k.val : ℝ) / (n : ℝ) := by push_cast; ring
          rw [Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_inv, harg,
            cos_two_pi_nat_mul_eq_exp]
          ring
        dsimp only [S11]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hswap, norm_mul, h4pi_norm]
      let G₁ : ℕ → ℂ := fun m₂ =>
        (1 / 2 : ℂ) * (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
            (ZMod.stdAddChar (((sc * m₂ : ℕ) : ZMod n) * k) : ℂ) *
              (Ay k : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ)) +
         (1 / 2 : ℂ) * (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
            (ZMod.stdAddChar (-((sc * m₂ : ℕ) : ZMod n) * k) : ℂ) *
              (Ay k : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ))
      have hterm : ∀ m₂ ∈ Finset.Icc 1 M₀,
          ‖(((4 * (m₂ : ℝ) ^ 2 - 1 : ℝ)⁻¹ : ℝ) : ℂ) * G₁ m₂‖ ≤
            (4 * (m₂ : ℝ) ^ 2 - 1)⁻¹ * (μ * (4 * Real.sqrt (p : ℝ))) := fun m₂ hm₂ => by
        have hm2' : (1 : ℝ) ≤ (m₂ : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm₂).1
        have hden_pos : 0 < 4 * (m₂ : ℝ) ^ 2 - 1 := by nlinarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hden_pos.le)
        dsimp only [G₁]
        set B₁ : ℂ := ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (ZMod.stdAddChar (((sc * m₂ : ℕ) : ZMod n) * k) : ℂ) *
            (Ay k : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ)
        set B₂ : ℂ := ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (ZMod.stdAddChar (-((sc * m₂ : ℕ) : ZMod n) * k) : ℂ) *
            (Ay k : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ)
        calc ‖(1 / 2 : ℂ) * B₁ + (1 / 2 : ℂ) * B₂‖
            ≤ ‖(1 / 2 : ℂ)‖ * ‖B₁‖ + ‖(1 / 2 : ℂ)‖ * ‖B₂‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ (1 / 2) * (μ * (4 * Real.sqrt (p : ℝ))) + (1 / 2) * (μ * (4 * Real.sqrt (p : ℝ))) := by
              rw [hhalf_norm]
              exact add_le_add (mul_le_mul_of_nonneg_left (hAy_bound _) (by norm_num))
                (mul_le_mul_of_nonneg_left (hAy_bound _) (by norm_num))
          _ = μ * (4 * Real.sqrt (p : ℝ)) := by ring
      calc (4 / Real.pi) * ‖∑ m₂ ∈ Finset.Icc 1 M₀, (((4 * (m₂ : ℝ) ^ 2 - 1 : ℝ)⁻¹ : ℝ) : ℂ) * G₁ m₂‖
          ≤ (4 / Real.pi) * ∑ m₂ ∈ Finset.Icc 1 M₀,
              ((4 * (m₂ : ℝ) ^ 2 - 1)⁻¹ * (μ * (4 * Real.sqrt (p : ℝ)))) :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) (by positivity)
        _ = ((4 / Real.pi) * ∑ m₂ ∈ Finset.Icc 1 M₀, (4 * (m₂ : ℝ) ^ 2 - 1)⁻¹) *
              (μ * (4 * Real.sqrt (p : ℝ))) := by rw [← Finset.sum_mul, mul_assoc]
        _ = 4 * μ ^ 2 * Real.sqrt (p : ℝ) := by rw [absSinOsc_coeff_sum_t27]; ring
    -- Bound `‖S01‖` (`≤ μ²` when `ξ = 0`, `≤ 3 μ² √p` when `ξ ≠ 0`)!
    have hS01_le : ‖S01‖ ≤ (if ξ = 0 then (1 : ℝ) else 3 * Real.sqrt (p : ℝ)) * μ ^ 2 := by
      set C01 : ℝ := if ξ = 0 then (1 : ℝ) else 3 * Real.sqrt (p : ℝ)
      have hC01_nn : 0 ≤ C01 := by dsimp only [C01]; split_ifs <;> positivity
      have hinner_k : ∀ m₂ ∈ Finset.Icc 1 M₀,
          ‖(1 / 2 : ℂ) * (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
              (ZMod.stdAddChar (((sc * m₂ : ℕ) : ZMod n) * k) : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ)) +
           (1 / 2 : ℂ) * (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
              (ZMod.stdAddChar (-((sc * m₂ : ℕ) : ZMod n) * k) : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ))‖ ≤
            C01 := by
        intro m₂ hm₂
        have hm2' := Finset.mem_Icc.mp hm₂
        have hscm_pos : 0 < sc * m₂ := Nat.mul_pos hsc_pos (by omega)
        have hscm_lt : sc * m₂ < n := lt_of_le_of_lt (Nat.mul_le_mul_left sc hm2'.2) hM₀n
        have hscm_ne : ((sc * m₂ : ℕ) : ZMod n) ≠ 0 := by
          intro h0; have := Nat.le_of_dvd hscm_pos ((ZMod.natCast_eq_zero_iff _ _).mp h0); omega
        have hnscm_ne : -((sc * m₂ : ℕ) : ZMod n) ≠ 0 := neg_ne_zero.mpr hscm_ne
        have hpart : ∀ α : ZMod n, α ≠ 0 →
            ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
                (ZMod.stdAddChar (α * k) : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ)‖ ≤ C01 := by
          intro α hα
          by_cases hξ : ξ = 0
          · subst hξ
            simp only [C01, ↓reduceIte, zero_mul, AddChar.map_zero_eq_one, mul_one]
            rw [hPureLang α hα, norm_neg, norm_one]
          · dsimp only [C01]; rw [ite_eq_right hξ]
            have h := hE1_std α ξ 0 (Or.inl hξ)
            simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, add_zero] at h
            exact h
        set D₁ : ℂ := ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (ZMod.stdAddChar (((sc * m₂ : ℕ) : ZMod n) * k) : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ)
        set D₂ : ℂ := ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (ZMod.stdAddChar (-((sc * m₂ : ℕ) : ZMod n) * k) : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ)
        calc ‖(1 / 2 : ℂ) * D₁ + (1 / 2 : ℂ) * D₂‖
            ≤ ‖(1 / 2 : ℂ)‖ * ‖D₁‖ + ‖(1 / 2 : ℂ)‖ * ‖D₂‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ (1 / 2) * C01 + (1 / 2) * C01 := by
              rw [hhalf_norm]
              exact add_le_add (mul_le_mul_of_nonneg_left (hpart _ hscm_ne) (by norm_num))
                (mul_le_mul_of_nonneg_left (hpart _ hnscm_ne) (by norm_num))
          _ = C01 := by ring
      have hswap : S01 = -((μ : ℂ) * ((4 / Real.pi : ℂ) * ∑ m₂ ∈ Finset.Icc 1 M₀,
          (((4 * (m₂ : ℝ) ^ 2 - 1 : ℝ)⁻¹ : ℝ) : ℂ) *
            ((1 / 2 : ℂ) * (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
                (ZMod.stdAddChar (((sc * m₂ : ℕ) : ZMod n) * k) : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ)) +
             (1 / 2 : ℂ) * (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
                (ZMod.stdAddChar (-((sc * m₂ : ℕ) : ZMod n) * k) : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ))))) := by
        dsimp only [S01]; congr 2
        have h1 : ∀ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
            (Ak k : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ) =
            ∑ m₂ ∈ Finset.Icc 1 M₀,
              (4 / Real.pi : ℂ) * (((4 * (m₂ : ℝ) ^ 2 - 1 : ℝ)⁻¹ : ℝ) : ℂ) *
                ((1 / 2 : ℂ) * ((ZMod.stdAddChar (((sc * m₂ : ℕ) : ZMod n) * k) : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ)) +
                 (1 / 2 : ℂ) * ((ZMod.stdAddChar (-((sc * m₂ : ℕ) : ZMod n) * k) : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ))) :=
          fun k _ => by
            dsimp only [Ak, RhoFloor.Frontier.Track22.absSinOsc]
            rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sum,
              Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m₂ _ => ?_
            have harg : 2 * (m₂ : ℝ) * ((sc : ℝ) * Real.pi * (k.val : ℝ) / (n : ℝ)) =
                2 * Real.pi * ((sc * m₂ : ℕ) : ℝ) * (k.val : ℝ) / (n : ℝ) := by push_cast; ring
            rw [Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_inv, harg,
              cos_two_pi_nat_mul_eq_exp]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hswap, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ_pos,
        norm_mul, h4pi_norm]
      let H₁ : ℕ → ℂ := fun m₂ =>
        (1 / 2 : ℂ) * (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
            (ZMod.stdAddChar (((sc * m₂ : ℕ) : ZMod n) * k) : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ)) +
         (1 / 2 : ℂ) * (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
            (ZMod.stdAddChar (-((sc * m₂ : ℕ) : ZMod n) * k) : ℂ) * (ZMod.stdAddChar (ξ * Xpt k) : ℂ))
      have hterm : ∀ m₂ ∈ Finset.Icc 1 M₀,
          ‖(((4 * (m₂ : ℝ) ^ 2 - 1 : ℝ)⁻¹ : ℝ) : ℂ) * H₁ m₂‖ ≤
            (4 * (m₂ : ℝ) ^ 2 - 1)⁻¹ * C01 := fun m₂ hm₂ => by
        have hm2' : (1 : ℝ) ≤ (m₂ : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm₂).1
        have hden_pos : 0 < 4 * (m₂ : ℝ) ^ 2 - 1 := by nlinarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden_pos)]
        exact mul_le_mul_of_nonneg_left (hinner_k m₂ hm₂) (inv_nonneg.mpr hden_pos.le)
      calc μ * ((4 / Real.pi) * ‖∑ m₂ ∈ Finset.Icc 1 M₀, (((4 * (m₂ : ℝ) ^ 2 - 1 : ℝ)⁻¹ : ℝ) : ℂ) * H₁ m₂‖)
          ≤ μ * ((4 / Real.pi) * ∑ m₂ ∈ Finset.Icc 1 M₀, ((4 * (m₂ : ℝ) ^ 2 - 1)⁻¹ * C01)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) (by positivity))
              hμ_pos.le
        _ = μ * (((4 / Real.pi) * ∑ m₂ ∈ Finset.Icc 1 M₀, (4 * (m₂ : ℝ) ^ 2 - 1)⁻¹) * C01) := by
            rw [← Finset.sum_mul, mul_assoc]
        _ = C01 * μ ^ 2 := by rw [absSinOsc_coeff_sum_t27]; ring
    -- Now combine `S00 - μ_tot * ∑_x e_p(ξ x)` with `S01, S10, S11` in both cases `ξ = 0` and `ξ ≠ 0`!
    by_cases hξ : ξ = 0
    · subst hξ
      have hcancel : S00 - (μ_tot : ℂ) * ∑ x : ZMod p, (ZMod.stdAddChar ((0 : ZMod p) * x) : ℂ) = 0 := by
        have hcard_er : ((Finset.univ : Finset (ZMod n)).erase 0).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
        dsimp only [S00, μ_tot]
        simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, ZMod.card,
          hcard_er, nsmul_eq_mul, mul_one]
        push_cast
        have hp_neC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        field_simp [hp_neC]; ring
      have hrew : S00 + S01 + S10 + S11 - (μ_tot : ℂ) * ∑ x : ZMod p, (ZMod.stdAddChar ((0 : ZMod p) * x) : ℂ) =
          S01 + S10 + S11 := by linear_combination hcancel
      rw [hrew]
      simp only [↓reduceIte, one_mul] at hS01_le
      have htri1 := norm_add_le (S01 + S10) S11
      have htri2 := norm_add_le S01 S10
      have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ p by omega))
      dsimp only [B_E]; nlinarith
    · have hsum_x0 : ∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) = 0 := by
        rw [sum_stdAddChar_mul ξ, ite_eq_right hξ]
      rw [hsum_x0, mul_zero, sub_zero]
      have hS00_le : ‖S00‖ ≤ 3 * μ ^ 2 * Real.sqrt (p : ℝ) := by
        dsimp only [S00]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hμ_pos)]
        have h := hE1_std 0 ξ 0 (Or.inl hξ)
        simp only [zero_mul, AddChar.map_zero_eq_one, one_mul, add_zero, ne_eq, not_true_eq_false,
          ↓reduceIte] at h
        calc μ ^ 2 * ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, (ZMod.stdAddChar (ξ * Xpt k) : ℂ)‖
            ≤ μ ^ 2 * (3 * Real.sqrt (p : ℝ)) := mul_le_mul_of_nonneg_left h (sq_nonneg μ)
          _ = 3 * μ ^ 2 * Real.sqrt (p : ℝ) := by ring
      rw [ite_eq_right hξ] at hS01_le
      have htri1 := norm_add_le (S00 + S01 + S10) S11
      have htri2 := norm_add_le (S00 + S01) S10
      have htri3 := norm_add_le S00 S01
      dsimp only [B_E]; linarith
  -- 5. Pointwise sign agreement & minorant inequality on ANY `(x, b_val)` agreeing with BIP-340!
  have hpointwise : ∀ (x : ZMod p) (b_val : Bool),
      (∀ k : ZMod n, k ≠ 0 → Xpt k = x → (Ypt k).val % 2 = 0 → b_val = tgt k) →
      (0 ≤ W x * (boolSign b_val : ℝ)) ∧
      (W x * (boolSign b_val : ℝ) = |W x|) ∧
      (μ_tot + e_fn x ≤ |W x|) := by
    intro x b_val hagree
    let Sx := ((Finset.univ : Finset (ZMod n)).erase 0).filter (fun k => Xpt k = x)
    by_cases hne : Sx.Nonempty
    · obtain ⟨k₀, hk₀⟩ := hne
      have hk₀_ne : k₀ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hk₀).1).1
      have hk₀_x : Xpt k₀ = x := (Finset.mem_filter.mp hk₀).2
      obtain ⟨hx_neg, hy_neg, hy_ne⟩ := hneg_sym k₀ hk₀_ne
      -- Pick the unique even-`y` representative `k_e ∈ {k₀, -k₀}`!
      have hval_neg_y : (-Ypt k₀).val = p - (Ypt k₀).val := by
        have hy_pos : 0 < (Ypt k₀).val := ZMod.val_pos.mpr hy_ne
        have hy_lt : (Ypt k₀).val < p := (Ypt k₀).val_lt
        rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
      have hke_exists : ∃ k_e : ZMod n, k_e ≠ 0 ∧ Xpt k_e = x ∧ (Ypt k_e).val % 2 = 0 := by
        by_cases hpar : (Ypt k₀).val % 2 = 0
        · exact ⟨k₀, hk₀_ne, hk₀_x, hpar⟩
        · refine ⟨-k₀, neg_ne_zero.mpr hk₀_ne, hx_neg.trans hk₀_x, ?_⟩
          change (RhoFloor.Frontier.Track21.affPointY ((-k₀).val • G)).val % 2 = 0
          rw [hy_neg]
          change (-Ypt k₀).val % 2 = 0
          rw [hval_neg_y]
          rcases hp_odd with ⟨mp, hmp⟩
          have hy_lt : (Ypt k₀).val < p := (Ypt k₀).val_lt
          omega
      obtain ⟨k_e, hke_ne, hke_x, hke_even⟩ := hke_exists
      have hb_eq : b_val = tgt k_e := hagree k_e hke_ne hke_x hke_even
      have hke_ne_neg : k_e ≠ -k_e := by
        intro h
        have h2k : (2 : ZMod n) * k_e = 0 := by linear_combination h
        have h2ne : (2 : ZMod n) ≠ 0 := by
          intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 n).mp h0); omega
        exact hke_ne ((mul_eq_zero.mp h2k).resolve_left h2ne)
      have hSx_pair : Sx = {k_e, -k_e} := by
        ext k
        simp only [Sx, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hk_ne, hkx⟩
          exact (hfib_eq k k_e hk_ne hke_ne).mp (hkx.trans hke_x.symm)
        · rintro (rfl | rfl)
          · exact ⟨hke_ne, hke_x⟩
          · exact ⟨neg_ne_zero.mpr hke_ne, (hneg_sym k_e hke_ne).1.trans hke_x⟩
      have hW_pair : W x = 2 * (RhoFloor.Frontier.Track22.sineMask p (Ypt k_e) * t k_e) := by
        change ∑ k ∈ Sx, RhoFloor.Frontier.Track22.sineMask p (Ypt k) * t k = _
        rw [hSx_pair, Finset.sum_pair hke_ne_neg]
        have hyn : Ypt (-k_e) = -Ypt k_e := (hneg_sym k_e hke_ne).2.1
        rw [hyn, RhoFloor.Frontier.Track22.sineMask_neg, ht_neg]; ring
      -- Check sign of `sineMask p (Ypt k_e)` (strictly `≥ 0` since `Ypt k_e` is even!).
      have hsm_y := RhoFloor.Frontier.Track22.sineMask_sign_and_abs hp_odd (Ypt k_e)
      have hsm_y_eq : RhoFloor.Frontier.Track22.sineMask p (Ypt k_e) =
          |Real.sin (Real.pi * ((Ypt k_e).val : ℝ) / (p : ℝ))| := by
        have hbs_y : (boolSign (decide ((Ypt k_e).val % 2 = 1)) : ℝ) = 1 := by
          have : (Ypt k_e).val % 2 ≠ 1 := by omega
          rw [decide_eq_false this]; simp [boolSign]
        have h1 := hsm_y.2.1; rw [hbs_y, mul_one] at h1; exact h1
      have htk := ht_sign k_e hke_ne
      have hW_prod : W x * (boolSign b_val : ℝ) =
          2 * (|Real.sin (Real.pi * ((Ypt k_e).val : ℝ) / (p : ℝ))| *
            |Real.sin ((sc : ℝ) * Real.pi * (k_e.val : ℝ) / (n : ℝ))|) := by
        rw [hW_pair, hb_eq, hsm_y_eq]
        calc 2 * (|Real.sin (Real.pi * ((Ypt k_e).val : ℝ) / (p : ℝ))| * t k_e) * (boolSign (tgt k_e) : ℝ)
            = 2 * (|Real.sin (Real.pi * ((Ypt k_e).val : ℝ) / (p : ℝ))| * (t k_e * (boolSign (tgt k_e) : ℝ))) := by ring
          _ = _ := by rw [htk.2]
      have hW_nn : 0 ≤ W x * (boolSign b_val : ℝ) := by rw [hW_prod]; positivity
      have hW_abs : W x * (boolSign b_val : ℝ) = |W x| := by
        have h1 := abs_of_nonneg hW_nn
        have hbs_abs : |(boolSign b_val : ℝ)| = 1 := by cases b_val <;> simp [boolSign]
        rw [abs_mul, hbs_abs, mul_one] at h1; exact h1.symm
      -- Compare `μ_tot + e_fn x = m_fn x` against `|W x|` term-by-term on `{k_e, -k_e}`!
      have hsin_neg_y : |Real.sin (Real.pi * ((Ypt (-k_e)).val : ℝ) / (p : ℝ))| =
          |Real.sin (Real.pi * ((Ypt k_e).val : ℝ) / (p : ℝ))| := by
        have hyn : Ypt (-k_e) = -Ypt k_e := (hneg_sym k_e hke_ne).2.1
        have hy_ne' : Ypt k_e ≠ 0 := (hneg_sym k_e hke_ne).2.2
        have hy_pos : 0 < (Ypt k_e).val := ZMod.val_pos.mpr hy_ne'
        have hy_lt : (Ypt k_e).val < p := (Ypt k_e).val_lt
        have hvn : (-Ypt k_e).val = p - (Ypt k_e).val := by
          rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
        rw [hyn, hvn, Nat.cast_sub hy_lt.le]
        have harg : Real.pi * ((p : ℝ) - ((Ypt k_e).val : ℝ)) / (p : ℝ) =
            Real.pi - Real.pi * ((Ypt k_e).val : ℝ) / (p : ℝ) := by
          field_simp [hp_pos.ne']
        rw [harg, Real.sin_pi_sub]
      have hsin_neg_k : |Real.sin ((sc : ℝ) * Real.pi * ((-k_e).val : ℝ) / (n : ℝ))| =
          |Real.sin ((sc : ℝ) * Real.pi * (k_e.val : ℝ) / (n : ℝ))| := by
        have hk_pos : 0 < k_e.val := ZMod.val_pos.mpr hke_ne
        have hk_lt : k_e.val < n := k_e.val_lt
        have hvn : (-k_e).val = n - k_e.val := by
          rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
        rw [hvn, Nat.cast_sub hk_lt.le]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.out.pos
        have harg : (sc : ℝ) * Real.pi * ((n : ℝ) - (k_e.val : ℝ)) / (n : ℝ) =
            (sc : ℝ) * Real.pi - (sc : ℝ) * Real.pi * (k_e.val : ℝ) / (n : ℝ) := by
          field_simp [hn_pos.ne']
        rw [harg, Real.sin_sub]
        have hsc_sin : Real.sin ((sc : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi sc
        have hsc_cos : |Real.cos ((sc : ℝ) * Real.pi)| = 1 := by
          rw [Real.cos_nat_mul_pi, abs_pow, abs_neg, abs_one, one_pow]
        rw [hsc_sin, zero_mul, zero_sub, abs_neg, abs_mul, hsc_cos, one_mul]
      have hm_le : m_fn x ≤ |W x| := by
        have hm_pair : m_fn x = Ly k_e * Lk k_e + Ly (-k_e) * Lk (-k_e) := by
          change ∑ k ∈ Sx, Ly k * Lk k = _
          rw [hSx_pair, Finset.sum_pair hke_ne_neg]
        rw [hm_pair, ← hW_abs, hW_prod]
        have hb1y := RhoFloor.Frontier.Track22.absSinMinorant_bounds M₀ (Real.pi * ((Ypt k_e).val : ℝ) / (p : ℝ))
        have hb1k := RhoFloor.Frontier.Track22.absSinMinorant_bounds M₀ ((sc : ℝ) * Real.pi * (k_e.val : ℝ) / (n : ℝ))
        have hb2y := RhoFloor.Frontier.Track22.absSinMinorant_bounds M₀ (Real.pi * ((Ypt (-k_e)).val : ℝ) / (p : ℝ))
        have hb2k := RhoFloor.Frontier.Track22.absSinMinorant_bounds M₀ ((sc : ℝ) * Real.pi * ((-k_e).val : ℝ) / (n : ℝ))
        rw [hsin_neg_y] at hb2y
        rw [hsin_neg_k] at hb2k
        have hprod1 : Ly k_e * Lk k_e ≤
            |Real.sin (Real.pi * ((Ypt k_e).val : ℝ) / (p : ℝ))| *
            |Real.sin ((sc : ℝ) * Real.pi * (k_e.val : ℝ) / (n : ℝ))| :=
          mul_le_mul hb1y.2 hb1k.2 hb1k.1 (abs_nonneg _)
        have hprod2 : Ly (-k_e) * Lk (-k_e) ≤
            |Real.sin (Real.pi * ((Ypt k_e).val : ℝ) / (p : ℝ))| *
            |Real.sin ((sc : ℝ) * Real.pi * (k_e.val : ℝ) / (n : ℝ))| :=
          mul_le_mul hb2y.2 hb2k.2 hb2k.1 (abs_nonneg _)
        linarith
      have hdec : μ_tot + e_fn x ≤ |W x| := by dsimp only [e_fn]; linarith
      exact ⟨hW_nn, hW_abs, hdec⟩
    · -- Invalid `x` (not on curve!): `Sx = ∅`, so `W x = 0` and `m_fn x = 0`!
      have hempty : Sx = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hW0 : W x = 0 := by change ∑ k ∈ Sx, _ = 0; rw [hempty, Finset.sum_empty]
      have hm0 : m_fn x = 0 := by change ∑ k ∈ Sx, _ = 0; rw [hempty, Finset.sum_empty]
      refine ⟨by rw [hW0, zero_mul], by rw [hW0, zero_mul, abs_zero], ?_⟩
      dsimp only [e_fn]; rw [hm0, hW0, abs_zero]; linarith
  -- 6. Assemble BOTH full `ZMod p` AND `Cube w` lower bounds!
  refine ⟨?_, ?_⟩
  · intro F hF
    have hnn_full : ∀ u v : ZMod p, 0 ≤ M_full u v * boolSignMatrix F u v := fun u v =>
      (hpointwise (u + v) (F u v) (fun k hk hkx hky => hF u v k hk hkx hky)).1
    have hdec_full : ∀ u v : ZMod p, μ_tot + E_full u v ≤ M_full u v * boolSignMatrix F u v := fun u v => by
      have hp := hpointwise (u + v) (F u v) (fun k hk hkx hky => hF u v k hk hkx hky)
      change μ_tot + e_fn (u + v) ≤ W (u + v) * (boolSign (F u v) : ℝ)
      linarith [hp.2.1, hp.2.2]
    have hSR := weighted_partial_to_total_signRank_lower (isSignMatrix_boolSignMatrix F)
      hμ_tot_pos hM_op hE_op hnn_full hdec_full
    have hcard : Real.sqrt ((Fintype.card (ZMod p) : ℝ) * (Fintype.card (ZMod p) : ℝ)) = (p : ℝ) := by
      rw [ZMod.card, Real.sqrt_mul_self (Nat.cast_nonneg p)]
    rw [hcard] at hSR
    exact ⟨hSR, fun P hP => upp_ge_log_signRank P F hP⟩
  · intro F hF
    let ι : Cube w → ZMod p := RhoFloor.Frontier.Track22.cubeToZMod p w
    have hι : Function.Injective ι := RhoFloor.Frontier.Track22.cubeToZMod_injective hwp
    let M_cube : Matrix (Cube w) (Cube w) ℝ := M_full.submatrix ι ι
    let E_cube : Matrix (Cube w) (Cube w) ℝ := E_full.submatrix ι ι
    have hM_cube_op : HasOpNormLe M_cube B_M := RhoFloor.Frontier.Track22.hasOpNormLe_submatrix_inj hM_op hι hι
    have hE_cube_op : HasOpNormLe E_cube B_E := RhoFloor.Frontier.Track22.hasOpNormLe_submatrix_inj hE_op hι hι
    have hcard_cube_nat : Fintype.card (Cube w) = 2 ^ w := by simp [Cube]
    have hcard_cube_R : (Fintype.card (Cube w) : ℝ) = (2 : ℝ) ^ w := by
      rw [hcard_cube_nat]; push_cast; rfl
    have hsqrt_cube : Real.sqrt ((Fintype.card (Cube w) : ℝ) * (Fintype.card (Cube w) : ℝ)) = (2 : ℝ) ^ w := by
      rw [hcard_cube_R, Real.sqrt_mul_self (by positivity)]
    have hnn_cube : ∀ u v : Cube w, 0 ≤ M_cube u v * boolSignMatrix F u v := fun u v =>
      (hpointwise (ι u + ι v) (F u v) (fun k hk hkx hky => hF u v k hk hkx hky)).1
    have hdec_cube : ∀ u v : Cube w, μ_tot + E_cube u v ≤ M_cube u v * boolSignMatrix F u v := fun u v => by
      have hp := hpointwise (ι u + ι v) (F u v) (fun k hk hkx hky => hF u v k hk hkx hky)
      change μ_tot + e_fn (ι u + ι v) ≤ W (ι u + ι v) * (boolSign (F u v) : ℝ)
      linarith [hp.2.1, hp.2.2]
    have hSR := weighted_partial_to_total_signRank_lower (isSignMatrix_boolSignMatrix F)
      hμ_tot_pos hM_cube_op hE_cube_op hnn_cube hdec_cube
    rw [hsqrt_cube] at hSR
    refine ⟨hSR, fun P hP => upp_ge_log_signRank P F hP, ?_⟩
    intro hgap s C hC
    have hagree : ∀ u v : Cube w, 0 ≤ M_cube u v * (boolSign (C.eval u v) : ℝ) := fun u v => by
      rw [hC u v]; exact hnn_cube u v
    have hmass_low : μ_tot * ((2 : ℝ) ^ w) ^ 2 - B_E * ((2 : ℝ) ^ w) ≤
        ∑ u : Cube w, ∑ v : Cube w, |M_cube u v| := by
      have hE_sum : |∑ u : Cube w, ∑ v : Cube w, E_cube u v| ≤ B_E * ((2 : ℝ) ^ w) := by
        have hb := bilinear_abs_le_of_hasOpNormLe hE_cube_op (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
        simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          hcard_cube_R, mul_assoc, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ w),
          Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ w)] at hb
        exact hb
      have hpt : ∀ u v : Cube w, μ_tot + E_cube u v ≤ |M_cube u v| := fun u v =>
        (hpointwise (ι u + ι v) (F u v) (fun k hk hkx hky => hF u v k hk hkx hky)).2.2
      have hsum_pt : μ_tot * ((2 : ℝ) ^ w) ^ 2 + ∑ u : Cube w, ∑ v : Cube w, E_cube u v ≤
          ∑ u : Cube w, ∑ v : Cube w, |M_cube u v| := by
        calc μ_tot * ((2 : ℝ) ^ w) ^ 2 + ∑ u : Cube w, ∑ v : Cube w, E_cube u v
            = ∑ _u : Cube w, ∑ _v : Cube w, μ_tot + ∑ u : Cube w, ∑ v : Cube w, E_cube u v := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_cube_R]; ring
          _ = ∑ u : Cube w, ∑ v : Cube w, (μ_tot + E_cube u v) := by
              simp only [← Finset.sum_add_distrib]
          _ ≤ ∑ u : Cube w, ∑ v : Cube w, |M_cube u v| :=
              Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v
      linarith [(abs_le.mp hE_sum).1]
    have h2w_pos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
    have hmass_gt : B_M * Real.sqrt ((Fintype.card (Cube w) : ℝ) * (Fintype.card (Cube w) : ℝ)) <
        ∑ u : Cube w, ∑ v : Cube w, |M_cube u v| := by
      rw [hsqrt_cube]
      have h1 : (B_M + B_E) * ((2 : ℝ) ^ w) < μ_tot * ((2 : ℝ) ^ w) * ((2 : ℝ) ^ w) :=
        mul_lt_mul_of_pos_right hgap h2w_pos
      nlinarith
    have hfl := PrimeWeierstrassFixedGen.weighted_partial_thrOfLTF_weightSum_floor_uncond
      C hM_cube_op hagree hmass_gt
    rw [hsqrt_cube, hcard_cube_nat] at hfl
    have hcomb : (μ_tot * ((2 : ℝ) ^ w) - B_E) * ((2 : ℝ) ^ w) ≤
        ((C.weightSum : ℝ) * (stairConst (2 ^ w) + 1) * B_M) * ((2 : ℝ) ^ w) := by
      linarith [hmass_low, hfl]
    exact le_of_mul_le_mul_right hcomb h2w_pos

/-- Numeric transfer wrapper converting `shared_bip340_ecdlp_master_floors` into ALL EIGHT
concrete lower bounds (`ZMod p` `signRank`/`UPP`, `Cube w` `signRank`/`UPP`, `THR_W ∘ RealLTF`,
`MAJ_s ∘ RealLTF`, concrete `PTFFloor.evalLTF`, and unrestricted `THR_s ∘ THR` via Muroga!). -/
private theorem shared_bip340_numeric_transfer
    {p n w M₀ sc sr_full sr_cube W_tgt s_thr_tgt : ℕ}
    [hp : Fact p.Prime] [hn : Fact n.Prime]
    (hp5 : 5 ≤ p) (hn3 : 3 ≤ n) (hw1 : 1 ≤ w) (hwp : 2 ^ w ≤ p)
    (hM₀1 : 1 ≤ M₀) (hM₀p : M₀ < p) (hsc_pos : 1 ≤ sc) (hM₀n : sc * M₀ < n)
    (hs_thr1 : 1 ≤ s_thr_tgt)
    (a b : ZMod p) (hΔ : (RhoFloor.Frontier.Track21.shortWeierstrass a b).Δ ≠ 0)
    (G : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point)
    (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (tgt : ZMod n → Bool) (t : ZMod n → ℝ) (freq : ZMod n) (c_pos c_neg : ℂ)
    (ht_neg : ∀ k : ZMod n, t (-k) = -t k)
    (ht_exp : ∀ k : ZMod n,
      (t k : ℂ) = c_pos * (ZMod.stdAddChar (freq * k) : ℂ) +
        c_neg * (ZMod.stdAddChar ((-freq) * k) : ℂ))
    (hc_L1 : ‖c_pos‖ + ‖c_neg‖ ≤ 1)
    (ht_sign : ∀ k : ZMod n, k ≠ 0 →
      0 ≤ t k * (boolSign (tgt k) : ℝ) ∧
      t k * (boolSign (tgt k) : ℝ) = |Real.sin ((sc : ℝ) * Real.pi * (k.val : ℝ) / (n : ℝ))|)
    (hsr_full : ((2 : ℝ) ^ sr_full) *
        (4 * Real.sqrt (p : ℝ) + 14 * (RhoFloor.Frontier.Track22.absSinMean M₀) ^ 2 * Real.sqrt (p : ℝ)) <
      ((RhoFloor.Frontier.Track22.absSinMean M₀) ^ 2 * ((n - 1 : ℕ) : ℝ) / (p : ℝ)) * (p : ℝ))
    (hsr_cube : ((2 : ℝ) ^ sr_cube) *
        (4 * Real.sqrt (p : ℝ) + 14 * (RhoFloor.Frontier.Track22.absSinMean M₀) ^ 2 * Real.sqrt (p : ℝ)) <
      ((RhoFloor.Frontier.Track22.absSinMean M₀) ^ 2 * ((n - 1 : ℕ) : ℝ) / (p : ℝ)) * ((2 : ℝ) ^ w))
    (hW_ineq : (W_tgt : ℝ) * (stairConst (2 ^ w) + 1) * (4 * Real.sqrt (p : ℝ)) +
        14 * (RhoFloor.Frontier.Track22.absSinMean M₀) ^ 2 * Real.sqrt (p : ℝ) <
      ((RhoFloor.Frontier.Track22.absSinMean M₀) ^ 2 * ((n - 1 : ℕ) : ℝ) / (p : ℝ)) * ((2 : ℝ) ^ w))
    (hmuroga : murogaWeightBound (s_thr_tgt - 1) ≤ W_tgt) :
    (∀ F : ZMod p → ZMod p → Bool, ComputesSharedBIP340Bit a b G F tgt →
      (2 ^ sr_full < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (ZMod p) (ZMod p), P.Computes F → sr_full + 1 ≤ P.depth)) ∧
    (∀ F : Cube w → Cube w → Bool, ComputesSharedBIP340BitBits a b G w F tgt →
      (2 ^ sr_cube < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (Cube w) (Cube w), P.Computes F → sr_cube + 1 ≤ P.depth) ∧
      (∀ {s : ℕ} (C : ThrOfLTF s (Cube w) (Cube w)), (∀ u v, C.eval u v = F u v) → W_tgt < C.weightSum) ∧
      (∀ {s : ℕ} (C : MajOfLTF s (Cube w) (Cube w)), (∀ u v, C.eval u v = F u v) → W_tgt < s) ∧
      (∀ {s : ℕ} (wt : Fin s → Fin (w + w) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
        (∀ u v : Cube w,
          decide (topThr ≤ ∑ i : Fin s, if evalLTF (wt i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
            F u v) →
        W_tgt < s) ∧
      (∀ {s : ℕ} (C : RealThrOfLTF s (Cube w) (Cube w)), (∀ u v, C.eval u v = F u v) → s_thr_tgt ≤ s)) := by
  obtain ⟨hfull, hcube⟩ := shared_bip340_ecdlp_master_floors hp5 hn3 hw1 hwp hM₀1 hM₀p hsc_pos hM₀n
    a b hΔ G hG_ne hnG hle hsq tgt t freq c_pos c_neg ht_neg ht_exp hc_L1 ht_sign
  set μ : ℝ := RhoFloor.Frontier.Track22.absSinMean M₀
  set μ_tot : ℝ := μ ^ 2 * ((n - 1 : ℕ) : ℝ) / (p : ℝ)
  set B_M : ℝ := 4 * Real.sqrt (p : ℝ)
  set B_E : ℝ := 14 * μ ^ 2 * Real.sqrt (p : ℝ)
  have hμ_pos : 0 < μ := RhoFloor.Frontier.Track22.absSinMean_pos hM₀1
  have hBM_pos : 0 < B_M := mul_pos (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.out.pos))
  have hBE_pos : 0 < B_E := by dsimp only [B_E]; positivity
  refine ⟨?_, ?_⟩
  · intro F hF
    obtain ⟨h1, h2⟩ := hfull F hF
    have hsr_nat : 2 ^ sr_full < signRank (boolSignMatrix F) := by
      have hlt_r : ((2 ^ sr_full : ℕ) : ℝ) < (signRank (boolSignMatrix F) : ℝ) := by
        push_cast
        exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hsr_full h1) (by linarith)
      exact Nat.cast_lt.mp hlt_r
    exact ⟨hsr_nat, fun P hP => le_trans (clog_ge_succ_of_pow_lt_t27 hsr_nat) (h2 P hP)⟩
  · intro F hF
    obtain ⟨h3, h4, h5⟩ := hcube F hF
    have hsr_nat : 2 ^ sr_cube < signRank (boolSignMatrix F) := by
      have hlt_r : ((2 ^ sr_cube : ℕ) : ℝ) < (signRank (boolSignMatrix F) : ℝ) := by
        push_cast
        exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hsr_cube h3) (by linarith)
      exact Nat.cast_lt.mp hlt_r
    have hgap : B_M + B_E < μ_tot * ((2 : ℝ) ^ w) := by
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ sr_cube := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ sr_cube)
      nlinarith
    have hthr_floor : ∀ {s : ℕ} (C : ThrOfLTF s (Cube w) (Cube w)),
        (∀ u v, C.eval u v = F u v) → W_tgt < C.weightSum := by
      intro s C hC
      have hfl := h5 hgap C hC
      have hst_nn : 0 ≤ stairConst (2 ^ w) := by
        unfold stairConst
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r hr => ?_)
        have hr' : r < 2 ^ w := Finset.mem_range.mp hr
        have hsin : 0 < Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * ((2 ^ w : ℕ) : ℝ))) := by
          apply Real.sin_pos_of_pos_of_lt_pi
          · positivity
          · have hr2 : (2 * (r : ℝ) + 1) < 2 * ((2 ^ w : ℕ) : ℝ) := by
              exact_mod_cast (show 2 * r + 1 < 2 * 2 ^ w by omega)
            rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
        exact div_nonneg zero_le_one hsin.le
      have hst_pos : 0 < (stairConst (2 ^ w) + 1) * B_M := by nlinarith
      have hlt_r : (W_tgt : ℝ) < (C.weightSum : ℝ) := by
        have hprod : (W_tgt : ℝ) * ((stairConst (2 ^ w) + 1) * B_M) <
            (C.weightSum : ℝ) * ((stairConst (2 ^ w) + 1) * B_M) := by linarith
        exact lt_of_mul_lt_mul_right hprod hst_pos.le
      exact Nat.cast_lt.mp hlt_r
    have hmaj_floor : ∀ {s : ℕ} (C : MajOfLTF s (Cube w) (Cube w)),
        (∀ u v, C.eval u v = F u v) → W_tgt < s := fun C hC => by
      have h := hthr_floor C.toThrOfLTF (fun u v => by
        unfold ThrOfLTF.eval MajOfLTF.toThrOfLTF; exact hC u v)
      simpa [MajOfLTF.weightSum_toThrOfLTF] using h
    refine ⟨hsr_nat, fun P hP => le_trans (clog_ge_succ_of_pow_lt_t27 hsr_nat) (h4 P hP),
      hthr_floor, hmaj_floor, ?_, ?_⟩
    · intro s wt θ topThr hC
      let C : MajOfLTF s (Cube w) (Cube w) :=
        { gates := fun i => SeparableLTF.ofEvalLTF (wt i) (θ i), threshold := topThr }
      refine hmaj_floor C fun u v => ?_
      unfold MajOfLTF.eval; simp only [C, SeparableLTF.eval_ofEvalLTF]; exact hC u v
    · intro s C hC
      have hlt := realThrOfLTF_gates_lower_of_weightSum_lower
        (W_min := W_tgt) (P := fun _ _ => True) (f := F)
        (fun T hT => hthr_floor T fun u v => hT u v trivial)
        C (fun u v _ => hC u v)
      have hsucc := succ_le_of_murogaWeightBound_gt (s₀ := s_thr_tgt - 1) (B := W_tgt) hlt hmuroga
      omega

/-! ### 2C. Concrete Numeric Certificates & Zero-Hypothesis Flagships on Literal `secp256k1` & Literal `NIST P-521` -/

private lemma absSinMean_100_bounds_t27 :
    (0.6334 : ℝ) < RhoFloor.Frontier.Track22.absSinMean 100 ∧
    RhoFloor.Frontier.Track22.absSinMean 100 < (0.6335 : ℝ) := by
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have heq : RhoFloor.Frontier.Track22.absSinMean 100 = (400 / 201 : ℝ) / Real.pi := by
    unfold RhoFloor.Frontier.Track22.absSinMean; push_cast; ring
  rw [heq]
  exact ⟨(lt_div_iff₀ hpi_pos).mpr (by nlinarith), (div_lt_iff₀ hpi_pos).mpr (by nlinarith)⟩

private lemma murogaWeightBound_56_lt_three_mul_two_pow_115 :
    murogaWeightBound 56 < 3 * 2 ^ 115 :=
  lt_of_le_of_lt
    (murogaWeightBound_le_of_pow_lt (K := 1530219138803337497677950289376964)
      (B := 85692271772986899869965216205109984) (by norm_num) (by norm_num))
    (by norm_num)

private lemma stairConst_520_le_233 : stairConst (2 ^ 520) + 1 ≤ (233 : ℝ) := by
  have h1 := RhoFloor.Frontier.Track22.stairConst_two_pow_sharp (by decide : 1 ≤ 520)
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h4pi : 4 / Real.pi < 4 / 3.1415 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
  have h519 : (((520 - 1 : ℕ) : ℝ)) = 519 := by norm_num
  have h2 : 1 + (1 / 2 : ℝ) * 519 * Real.log 2 ≤ 1 + (1 / 2 : ℝ) * 519 * 0.6931471808 := by linarith
  have h3 : (4 / Real.pi) * (1 + (1 / 2 : ℝ) * 519 * Real.log 2) ≤
      (4 / 3.1415) * (1 + (1 / 2 : ℝ) * 519 * 0.6931471808) :=
    mul_le_mul h4pi.le h2 (by positivity) (by positivity)
  rw [h519] at h1
  calc stairConst (2 ^ 520) + 1
      ≤ (4 / Real.pi) * (1 + (1 / 2 : ℝ) * 519 * Real.log 2) + Real.pi / 14 + 1 := by linarith [h1]
    _ ≤ (4 / 3.1415) * (1 + (1 / 2 : ℝ) * 519 * 0.6931471808) + 3.1416 / 14 + 1 := by linarith [h3, hpi_lt]
    _ ≤ 233 := by norm_num

private lemma secp256k1_shared_bip340_numeric_certs :
    let μ : ℝ := RhoFloor.Frontier.Track22.absSinMean 100
    let sp : ℝ := Real.sqrt (Secp256k1.p : ℝ)
    (((2 : ℝ) ^ 123) * (4 * sp + 14 * μ ^ 2 * sp) <
      (μ ^ 2 * ((Secp256k1.n - 1 : ℕ) : ℝ) / (Secp256k1.p : ℝ)) * (Secp256k1.p : ℝ)) ∧
    (((2 : ℝ) ^ 122) * (4 * sp + 14 * μ ^ 2 * sp) <
      (μ ^ 2 * ((Secp256k1.n - 1 : ℕ) : ℝ) / (Secp256k1.p : ℝ)) * ((2 : ℝ) ^ 255)) ∧
    (((3 * 2 ^ 115 : ℕ) : ℝ) * (stairConst (2 ^ 255) + 1) * (4 * sp) + 14 * μ ^ 2 * sp <
      (μ ^ 2 * ((Secp256k1.n - 1 : ℕ) : ℝ) / (Secp256k1.p : ℝ)) * ((2 : ℝ) ^ 255)) := by
  intro μ sp
  obtain ⟨hμ_lo, hμ_hi⟩ := absSinMean_100_bounds_t27
  change (0.6334 : ℝ) < μ at hμ_lo
  change μ < (0.6335 : ℝ) at hμ_hi
  have hμ2_lo : (0.4011 : ℝ) < μ ^ 2 := by nlinarith
  have hμ2_hi : μ ^ 2 < (0.4014 : ℝ) := by nlinarith
  have hsp_lt : sp < (2 : ℝ) ^ 128 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hp_lt : (Secp256k1.p : ℝ) < (2 : ℝ) ^ 256 := by exact_mod_cast Secp256k1.p_bit_bounds.2
    have hpow : ((2 : ℝ) ^ 128) ^ 2 = (2 : ℝ) ^ 256 := by norm_num
    linarith
  have hsp_pos : 0 < sp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Secp256k1.p_prime.pos)
  have hp_pos : (0 : ℝ) < (Secp256k1.p : ℝ) := Nat.cast_pos.mpr Secp256k1.p_prime.pos
  have hnm1_gt : (1999 / 1000 : ℝ) * (2 : ℝ) ^ 255 < ((Secp256k1.n - 1 : ℕ) : ℝ) := by
    have hnat : 1999 * 2 ^ 255 < 1000 * (Secp256k1.n - 1) := by norm_num [Secp256k1.n]
    have hreal : (1999 : ℝ) * (2 : ℝ) ^ 255 < (1000 : ℝ) * ((Secp256k1.n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hratio_gt : (1999 / 2000 : ℝ) < ((Secp256k1.n - 1 : ℕ) : ℝ) / (Secp256k1.p : ℝ) := by
    rw [lt_div_iff₀ hp_pos]
    have hnat : 1999 * Secp256k1.p < 2000 * (Secp256k1.n - 1) := by norm_num [Secp256k1.p, Secp256k1.n]
    have hreal : (1999 : ℝ) * (Secp256k1.p : ℝ) < (2000 : ℝ) * ((Secp256k1.n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hμ_tot_lo : (0.4008 : ℝ) < μ ^ 2 * ((Secp256k1.n - 1 : ℕ) : ℝ) / (Secp256k1.p : ℝ) := by
    rw [mul_div_assoc]; nlinarith
  have hBsum_lt : 4 * sp + 14 * μ ^ 2 * sp < (9.62 : ℝ) * (2 : ℝ) ^ 128 := by nlinarith
  have hst := stairConst_255_le_116
  have h2_115_ge : (1 : ℝ) ≤ (2 : ℝ) ^ 115 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨?_, ?_, ?_⟩
  · have hcancel : (μ ^ 2 * ((Secp256k1.n - 1 : ℕ) : ℝ) / (Secp256k1.p : ℝ)) * (Secp256k1.p : ℝ) =
        μ ^ 2 * ((Secp256k1.n - 1 : ℕ) : ℝ) := div_mul_cancel₀ _ hp_pos.ne'
    rw [hcancel]
    have hpow : (2 : ℝ) ^ 255 = (2 : ℝ) ^ 123 * (2 : ℝ) ^ 128 * 16 := by norm_num
    have h1 : (2 : ℝ) ^ 123 * (4 * sp + 14 * μ ^ 2 * sp) < 9.62 * ((2 : ℝ) ^ 123 * (2 : ℝ) ^ 128) := by nlinarith
    have h2 : 9.62 * ((2 : ℝ) ^ 123 * (2 : ℝ) ^ 128) < 0.4011 * (1999 / 1000) * (2 : ℝ) ^ 255 := by
      rw [hpow]; nlinarith
    have h3 : 0.4011 * (1999 / 1000) * (2 : ℝ) ^ 255 < μ ^ 2 * ((Secp256k1.n - 1 : ℕ) : ℝ) := by nlinarith
    linarith
  · have hpow : (2 : ℝ) ^ 255 = (2 : ℝ) ^ 122 * (2 : ℝ) ^ 128 * 32 := by norm_num
    have h1 : (2 : ℝ) ^ 122 * (4 * sp + 14 * μ ^ 2 * sp) < 9.62 * ((2 : ℝ) ^ 122 * (2 : ℝ) ^ 128) := by nlinarith
    have h2 : 9.62 * ((2 : ℝ) ^ 122 * (2 : ℝ) ^ 128) < 0.4008 * (2 : ℝ) ^ 255 := by rw [hpow]; nlinarith
    nlinarith
  · have hpow : (2 : ℝ) ^ 255 = (2 : ℝ) ^ 115 * (2 : ℝ) ^ 128 * 4096 := by norm_num
    have hcast : ((3 * 2 ^ 115 : ℕ) : ℝ) = 3 * (2 : ℝ) ^ 115 := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    rw [hcast]
    have h1 : 3 * (2 : ℝ) ^ 115 * (stairConst (2 ^ 255) + 1) * (4 * sp) ≤
        3 * (2 : ℝ) ^ 115 * 116 * (4 * sp) := by nlinarith
    have h2 : 3 * (2 : ℝ) ^ 115 * 116 * (4 * sp) + 14 * μ ^ 2 * sp <
        1400 * ((2 : ℝ) ^ 115 * (2 : ℝ) ^ 128) := by nlinarith
    have h3 : 1400 * ((2 : ℝ) ^ 115 * (2 : ℝ) ^ 128) < 0.4008 * (2 : ℝ) ^ 255 := by rw [hpow]; nlinarith
    have h4 : 0.4008 * (2 : ℝ) ^ 255 <
        (μ ^ 2 * ((Secp256k1.n - 1 : ℕ) : ℝ) / (Secp256k1.p : ℝ)) * (2 : ℝ) ^ 255 :=
      mul_lt_mul_of_pos_right hμ_tot_lo (by positivity)
    calc 3 * (2 : ℝ) ^ 115 * (stairConst (2 ^ 255) + 1) * (4 * sp) + 14 * μ ^ 2 * sp
        ≤ 3 * (2 : ℝ) ^ 115 * 116 * (4 * sp) + 14 * μ ^ 2 * sp := add_le_add h1 le_rfl
      _ < 1400 * ((2 : ℝ) ^ 115 * (2 : ℝ) ^ 128) := h2
      _ < 0.4008 * (2 : ℝ) ^ 255 := h3
      _ < (μ ^ 2 * ((Secp256k1.n - 1 : ℕ) : ℝ) / (Secp256k1.p : ℝ)) * (2 : ℝ) ^ 255 := h4

private lemma p521_shared_bip340_numeric_certs :
    let μ : ℝ := RhoFloor.Frontier.Track22.absSinMean 100
    let sp : ℝ := Real.sqrt (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ)
    (((2 : ℝ) ^ 255) * (4 * sp + 14 * μ ^ 2 * sp) <
      (μ ^ 2 * ((RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n - 1 : ℕ) : ℝ) /
        (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ)) *
        (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ)) ∧
    (((2 : ℝ) ^ 254) * (4 * sp + 14 * μ ^ 2 * sp) <
      (μ ^ 2 * ((RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n - 1 : ℕ) : ℝ) /
        (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ)) * ((2 : ℝ) ^ 520)) ∧
    (((2 ^ 248 : ℕ) : ℝ) * (stairConst (2 ^ 520) + 1) * (4 * sp) + 14 * μ ^ 2 * sp <
      (μ ^ 2 * ((RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n - 1 : ℕ) : ℝ) /
        (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ)) * ((2 : ℝ) ^ 520)) := by
  intro μ sp
  obtain ⟨hμ_lo, hμ_hi⟩ := absSinMean_100_bounds_t27
  change (0.6334 : ℝ) < μ at hμ_lo
  change μ < (0.6335 : ℝ) at hμ_hi
  have hμ2_lo : (0.4011 : ℝ) < μ ^ 2 := by nlinarith
  have hμ2_hi : μ ^ 2 < (0.4014 : ℝ) := by nlinarith
  have hp_pos : (0 : ℝ) < (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) :=
    Nat.cast_pos.mpr RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p_prime.pos
  have hsp_pos : 0 < sp := Real.sqrt_pos.mpr hp_pos
  have hsp_lt : sp < (141422 / 100000 : ℝ) * (2 : ℝ) ^ 260 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hp_lt : (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) < (2 : ℝ) ^ 521 := by
      have : RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p < 2 ^ 521 := by
        unfold RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p; omega
      exact_mod_cast this
    have hpow : ((141422 / 100000 : ℝ) * (2 : ℝ) ^ 260) ^ 2 =
        (141422 / 100000 : ℝ) ^ 2 / 2 * (2 : ℝ) ^ 521 := by
      rw [mul_pow, ← pow_mul]
      have h521 : (2 : ℝ) ^ (260 * 2) = (2 : ℝ) ^ 521 / 2 := by
        rw [show (521 : ℕ) = 520 + 1 by rfl, pow_succ]; ring
      rw [h521]; ring
    have hcoef : (1 : ℝ) < (141422 / 100000 : ℝ) ^ 2 / 2 := by norm_num
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ 521 := by positivity
    nlinarith
  have hnm1_gt : (1999 / 1000 : ℝ) * (2 : ℝ) ^ 520 <
      ((RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n - 1 : ℕ) : ℝ) := by
    have hnat : 1999 * 2 ^ 520 < 1000 * (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n - 1) := by
      norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n]
    have hreal : (1999 : ℝ) * (2 : ℝ) ^ 520 <
        (1000 : ℝ) * ((RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hratio_gt : (1999 / 2000 : ℝ) <
      ((RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n - 1 : ℕ) : ℝ) /
        (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) := by
    rw [lt_div_iff₀ hp_pos]
    have hnat : 1999 * RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p <
        2000 * (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n - 1) := by
      norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p, RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n]
    have hreal : (1999 : ℝ) * (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) <
        (2000 : ℝ) * ((RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hμ_tot_lo : (0.4008 : ℝ) <
      μ ^ 2 * ((RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n - 1 : ℕ) : ℝ) /
        (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) := by
    rw [mul_div_assoc]; nlinarith
  have hBsum_lt : 4 * sp + 14 * μ ^ 2 * sp < (13.61 : ℝ) * (2 : ℝ) ^ 260 := by nlinarith
  have hst := stairConst_520_le_233
  have h2_248_ge : (1 : ℝ) ≤ (2 : ℝ) ^ 248 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨?_, ?_, ?_⟩
  · have hcancel : (μ ^ 2 * ((RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n - 1 : ℕ) : ℝ) /
        (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ)) *
        (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) =
        μ ^ 2 * ((RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n - 1 : ℕ) : ℝ) :=
      div_mul_cancel₀ _ hp_pos.ne'
    rw [hcancel]
    have hpow : (2 : ℝ) ^ 520 = (2 : ℝ) ^ 255 * (2 : ℝ) ^ 260 * 32 := by
      rw [show (520 : ℕ) = 255 + 260 + 5 by rfl, pow_add, pow_add]; norm_num
    have h1 : (2 : ℝ) ^ 255 * (4 * sp + 14 * μ ^ 2 * sp) <
        13.61 * ((2 : ℝ) ^ 255 * (2 : ℝ) ^ 260) := by nlinarith
    have h2 : 13.61 * ((2 : ℝ) ^ 255 * (2 : ℝ) ^ 260) < 0.4011 * (1999 / 1000) * (2 : ℝ) ^ 520 := by
      rw [hpow]; nlinarith
    have h3 : 0.4011 * (1999 / 1000) * (2 : ℝ) ^ 520 <
        μ ^ 2 * ((RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n - 1 : ℕ) : ℝ) := by nlinarith
    linarith
  · have hpow : (2 : ℝ) ^ 520 = (2 : ℝ) ^ 254 * (2 : ℝ) ^ 260 * 64 := by
      rw [show (520 : ℕ) = 254 + 260 + 6 by rfl, pow_add, pow_add]; norm_num
    have h1 : (2 : ℝ) ^ 254 * (4 * sp + 14 * μ ^ 2 * sp) <
        13.61 * ((2 : ℝ) ^ 254 * (2 : ℝ) ^ 260) := by nlinarith
    have h2 : 13.61 * ((2 : ℝ) ^ 254 * (2 : ℝ) ^ 260) < 0.4008 * (2 : ℝ) ^ 520 := by
      rw [hpow]; nlinarith
    nlinarith
  · have hpow : (2 : ℝ) ^ 520 = (2 : ℝ) ^ 248 * (2 : ℝ) ^ 260 * 4096 := by
      rw [show (520 : ℕ) = 248 + 260 + 12 by rfl, pow_add, pow_add]; norm_num
    have hcast : ((2 ^ 248 : ℕ) : ℝ) = (2 : ℝ) ^ 248 := by rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast]
    have h1 : (2 : ℝ) ^ 248 * (stairConst (2 ^ 520) + 1) * (4 * sp) ≤
        (2 : ℝ) ^ 248 * 233 * (4 * sp) := by nlinarith
    have h2 : (2 : ℝ) ^ 248 * 233 * (4 * sp) + 14 * μ ^ 2 * sp <
        1330 * ((2 : ℝ) ^ 248 * (2 : ℝ) ^ 260) := by nlinarith
    have h3 : 1330 * ((2 : ℝ) ^ 248 * (2 : ℝ) ^ 260) < 0.4008 * (2 : ℝ) ^ 520 := by
      rw [hpow]; nlinarith
    have h4 : 0.4008 * (2 : ℝ) ^ 520 <
        (μ ^ 2 * ((RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n - 1 : ℕ) : ℝ) /
          (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ)) * (2 : ℝ) ^ 520 :=
      mul_lt_mul_of_pos_right hμ_tot_lo (by positivity)
    calc (2 : ℝ) ^ 248 * (stairConst (2 ^ 520) + 1) * (4 * sp) + 14 * μ ^ 2 * sp
        ≤ (2 : ℝ) ^ 248 * 233 * (4 * sp) + 14 * μ ^ 2 * sp := add_le_add h1 le_rfl
      _ < 1330 * ((2 : ℝ) ^ 248 * (2 : ℝ) ^ 260) := h2
      _ < 0.4008 * (2 : ℝ) ^ 520 := h3
      _ < (μ ^ 2 * ((RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n - 1 : ℕ) : ℝ) /
            (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ)) * (2 : ℝ) ^ 520 := h4

/-- `[BREAKTHROUGH — FRONT B1]` **100% Unconditional Zero-Hypothesis Lower Bounds on 2-Party
Additively Shared BIP-340 Public-Key ECDLP `lsb(k)` (`x(k • G) = u + v mod p`) on Literal Bitcoin
`secp256k1` (Track 21 `E1` + Track 22 `sineMask`, ZERO `G4`, ZERO Hypotheses!):**
For EVERY total Boolean extension `F` that outputs `lsb(k)` of the canonical even-`y` BIP-340
private key `k` whenever `u + v = x(k • G)` (completely unconstrained on invalid/non-curve `u + v`!):
- Full `ZMod p`: **`2 ^ 123 < signRank`**, **`124 ≤ UPP`**;
- 255-bit shares (`Cube 255`): **`2 ^ 122 < signRank`**, **`123 ≤ UPP`**,
  **`3 * 2 ^ 115 < THR_W ∘ RealLTF`** (`> 2 ^ 116`), **`3 * 2 ^ 115 < MAJ_s ∘ RealLTF`**,
  **`3 * 2 ^ 115 < MAJ_s ∘ evalLTF`** (510-bit), and **`57 ≤ THR_s ∘ THR`**! -/
theorem secp256k1_shared_bip340_lsb_floors :
    (∀ F : ZMod Secp256k1.p → ZMod Secp256k1.p → Bool,
      ComputesSharedBIP340Bit (0 : ZMod Secp256k1.p) 7 Secp256k1.G F
        (fun k : ZMod Secp256k1.n => decide (k.val % 2 = 1)) →
      (2 ^ 123 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (ZMod Secp256k1.p) (ZMod Secp256k1.p), P.Computes F → 124 ≤ P.depth)) ∧
    (∀ F : Cube 255 → Cube 255 → Bool,
      ComputesSharedBIP340BitBits (0 : ZMod Secp256k1.p) 7 Secp256k1.G 255 F
        (fun k : ZMod Secp256k1.n => decide (k.val % 2 = 1)) →
      (2 ^ 122 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (Cube 255) (Cube 255), P.Computes F → 123 ≤ P.depth) ∧
      (∀ {s : ℕ} (C : ThrOfLTF s (Cube 255) (Cube 255)), (∀ u v, C.eval u v = F u v) → 3 * 2 ^ 115 < C.weightSum) ∧
      (∀ {s : ℕ} (C : MajOfLTF s (Cube 255) (Cube 255)), (∀ u v, C.eval u v = F u v) → 3 * 2 ^ 115 < s) ∧
      (∀ {s : ℕ} (wt : Fin s → Fin (255 + 255) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
        (∀ u v : Cube 255,
          decide (topThr ≤ ∑ i : Fin s, if evalLTF (wt i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
            F u v) →
        3 * 2 ^ 115 < s) ∧
      (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 255) (Cube 255)), (∀ u v, C.eval u v = F u v) → 57 ≤ s)) := by
  obtain ⟨hc1, hc2, hc3⟩ := secp256k1_shared_bip340_numeric_certs
  have hn_odd : Odd Secp256k1.n := Secp256k1.n_prime.odd_of_ne_two (by decide)
  have hL1 : ‖Complex.I / 2‖ + ‖-(Complex.I / 2)‖ ≤ 1 := by
    rw [norm_neg, norm_div, Complex.norm_I]; norm_num
  exact shared_bip340_numeric_transfer
    (p := Secp256k1.p) (n := Secp256k1.n) (w := 255) (M₀ := 100) (sc := 1)
    (sr_full := 123) (sr_cube := 122) (W_tgt := 3 * 2 ^ 115) (s_thr_tgt := 57)
    (by decide) (by decide) (by decide) Secp256k1.p_bit_bounds.1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (0 : ZMod Secp256k1.p) 7 Secp256k1.curve_Δ_ne_zero
    Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
    (by norm_num [Secp256k1.p, Secp256k1.n]) (by norm_num [Secp256k1.p, Secp256k1.n])
    (fun k => decide (k.val % 2 = 1))
    (RhoFloor.Frontier.Track22.sineMask Secp256k1.n)
    (RhoFloor.Frontier.Track22.halfFreq Secp256k1.n)
    (Complex.I / 2) (-(Complex.I / 2))
    RhoFloor.Frontier.Track22.sineMask_neg
    RhoFloor.Frontier.Track22.sineMask_eq_exp
    hL1
    (fun k _ => by
      have h := RhoFloor.Frontier.Track22.sineMask_sign_and_abs hn_odd k
      simpa only [Nat.cast_one, one_mul] using ⟨h.1, h.2.1⟩)
    hc1 hc2 hc3 murogaWeightBound_56_lt_three_mul_two_pow_115.le

/-- `[BREAKTHROUGH — FRONT B2]` **100% Unconditional Zero-Hypothesis Lower Bounds on 2-Party
Additively Shared BIP-340 Public-Key ECDLP `msb(k)` (`x(k • G) = u + v mod p`) on Literal Bitcoin
`secp256k1` (Track 21 `E1` + `msbSinMask`, ZERO `G4`, ZERO Hypotheses!):**
For EVERY total Boolean extension `F` that outputs `msb(k) := decide (n < 2 * k.val)` of the
canonical even-`y` BIP-340 private key `k` whenever `u + v = x(k • G)`:
- Full `ZMod p`: **`2 ^ 123 < signRank`**, **`124 ≤ UPP`**;
- 255-bit shares (`Cube 255`): **`2 ^ 122 < signRank`**, **`123 ≤ UPP`**,
  **`3 * 2 ^ 115 < THR_W ∘ RealLTF`** (`> 2 ^ 116`), **`3 * 2 ^ 115 < MAJ_s ∘ evalLTF`** (510-bit),
  and **`57 ≤ THR_s ∘ THR`**! -/
theorem secp256k1_shared_bip340_msb_floors :
    (∀ F : ZMod Secp256k1.p → ZMod Secp256k1.p → Bool,
      ComputesSharedBIP340Bit (0 : ZMod Secp256k1.p) 7 Secp256k1.G F
        (fun k : ZMod Secp256k1.n => decide (Secp256k1.n < 2 * k.val)) →
      (2 ^ 123 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (ZMod Secp256k1.p) (ZMod Secp256k1.p), P.Computes F → 124 ≤ P.depth)) ∧
    (∀ F : Cube 255 → Cube 255 → Bool,
      ComputesSharedBIP340BitBits (0 : ZMod Secp256k1.p) 7 Secp256k1.G 255 F
        (fun k : ZMod Secp256k1.n => decide (Secp256k1.n < 2 * k.val)) →
      (2 ^ 122 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (Cube 255) (Cube 255), P.Computes F → 123 ≤ P.depth) ∧
      (∀ {s : ℕ} (C : ThrOfLTF s (Cube 255) (Cube 255)), (∀ u v, C.eval u v = F u v) → 3 * 2 ^ 115 < C.weightSum) ∧
      (∀ {s : ℕ} (C : MajOfLTF s (Cube 255) (Cube 255)), (∀ u v, C.eval u v = F u v) → 3 * 2 ^ 115 < s) ∧
      (∀ {s : ℕ} (wt : Fin s → Fin (255 + 255) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
        (∀ u v : Cube 255,
          decide (topThr ≤ ∑ i : Fin s, if evalLTF (wt i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
            F u v) →
        3 * 2 ^ 115 < s) ∧
      (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 255) (Cube 255)), (∀ u v, C.eval u v = F u v) → 57 ≤ s)) := by
  obtain ⟨hc1, hc2, hc3⟩ := secp256k1_shared_bip340_numeric_certs
  have hn_odd : Odd Secp256k1.n := Secp256k1.n_prime.odd_of_ne_two (by decide)
  have hL1 : ‖-(Complex.I / 2)‖ + ‖Complex.I / 2‖ ≤ 1 := by
    rw [norm_neg, norm_div, Complex.norm_I]; norm_num
  exact shared_bip340_numeric_transfer
    (p := Secp256k1.p) (n := Secp256k1.n) (w := 255) (M₀ := 100) (sc := 2)
    (sr_full := 123) (sr_cube := 122) (W_tgt := 3 * 2 ^ 115) (s_thr_tgt := 57)
    (by decide) (by decide) (by decide) Secp256k1.p_bit_bounds.1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (0 : ZMod Secp256k1.p) 7 Secp256k1.curve_Δ_ne_zero
    Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
    (by norm_num [Secp256k1.p, Secp256k1.n]) (by norm_num [Secp256k1.p, Secp256k1.n])
    (fun k => decide (Secp256k1.n < 2 * k.val))
    (msbSinMask Secp256k1.n)
    (1 : ZMod Secp256k1.n)
    (-(Complex.I / 2)) (Complex.I / 2)
    msbSinMask_neg
    msbSinMask_eq_exp
    hL1
    (fun k _ => by
      have h := msbSinMask_sign_and_abs hn_odd k
      simpa only [Nat.cast_ofNat] using ⟨h.1, h.2.1⟩)
    hc1 hc2 hc3 murogaWeightBound_56_lt_three_mul_two_pow_115.le

/-- `Fact` instance for `p521_n.Prime` wired directly from the 27-step ECPP proof. -/
instance p521_n_fact_prime_t27 : Fact RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n.Prime :=
  ⟨RhoFloor.P521UnconditionalECPP.p521_n_prime⟩

/-- **100% Unconditional Full `E1` Sharp Weil Bound on Literal `NIST P-521`**
(wiring `Track21.nist_type_a_neg3_full_E1_sharp_weil` + `P521UnconditionalECPP.p521_n_prime` — ZERO hypotheses!). -/
theorem p521_full_E1_sharp_weil_unconditional
    (α : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)
    {ξ η : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p} (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) /
          (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * RhoFloor.Frontier.Track21.affPointX (k.val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G) +
            η * RhoFloor.Frontier.Track21.affPointY (k.val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G)).val : ℂ) /
          (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ)
      else 3 * Real.sqrt (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) :=
  RhoFloor.Frontier.Track21.nist_type_a_neg3_full_E1_sharp_weil
    (by decide) (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_b : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_curve_Δ_ne_zero
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G_ne_zero
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n_nsmul_G
    (by decide) (by decide) α ξ η hξη

/-- `[BREAKTHROUGH — FRONT B3]` **100% Unconditional Zero-Hypothesis Lower Bounds on 2-Party
Additively Shared Canonical Even-`y` Public-Key ECDLP `lsb(k)` (`x(k • G) = u + v mod p`) on
Literal `NIST P-521` (Track 21 `E1` + ECPP `p521_n_prime`, ZERO `G4`, ZERO Hypotheses!):**
- Full `ZMod p521_p`: **`2 ^ 255 < signRank`**, **`256 ≤ UPP`**;
- 520-bit shares (`Cube 520`): **`2 ^ 254 < signRank`**, **`255 ≤ UPP`**,
  **`2 ^ 248 < THR_W ∘ RealLTF`**, **`2 ^ 248 < MAJ_s ∘ evalLTF`** (1040-bit),
  and **`102 ≤ THR_s ∘ THR`**! -/
theorem p521_shared_bip340_lsb_floors :
    (∀ F : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p →
        ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p → Bool,
      ComputesSharedBIP340Bit (-3 : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
        (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_b : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
        RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G F
        (fun k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n => decide (k.val % 2 = 1)) →
      (2 ^ 255 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
          (ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p), P.Computes F → 256 ≤ P.depth)) ∧
    (∀ F : Cube 520 → Cube 520 → Bool,
      ComputesSharedBIP340BitBits (-3 : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
        (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_b : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
        RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G 520 F
        (fun k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n => decide (k.val % 2 = 1)) →
      (2 ^ 254 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (Cube 520) (Cube 520), P.Computes F → 255 ≤ P.depth) ∧
      (∀ {s : ℕ} (C : ThrOfLTF s (Cube 520) (Cube 520)), (∀ u v, C.eval u v = F u v) → 2 ^ 248 < C.weightSum) ∧
      (∀ {s : ℕ} (C : MajOfLTF s (Cube 520) (Cube 520)), (∀ u v, C.eval u v = F u v) → 2 ^ 248 < s) ∧
      (∀ {s : ℕ} (wt : Fin s → Fin (520 + 520) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
        (∀ u v : Cube 520,
          decide (topThr ≤ ∑ i : Fin s, if evalLTF (wt i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
            F u v) →
        2 ^ 248 < s) ∧
      (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 520) (Cube 520)), (∀ u v, C.eval u v = F u v) → 102 ≤ s)) := by
  obtain ⟨hc1, hc2, hc3⟩ := p521_shared_bip340_numeric_certs
  have hn_odd : Odd RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n :=
    RhoFloor.P521UnconditionalECPP.p521_n_prime.odd_of_ne_two (by decide)
  have hL1 : ‖Complex.I / 2‖ + ‖-(Complex.I / 2)‖ ≤ 1 := by
    rw [norm_neg, norm_div, Complex.norm_I]; norm_num
  exact shared_bip340_numeric_transfer
    (p := RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
    (n := RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)
    (w := 520) (M₀ := 100) (sc := 1)
    (sr_full := 255) (sr_cube := 254) (W_tgt := 2 ^ 248) (s_thr_tgt := 102)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (-3 : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
    (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_b : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_curve_Δ_ne_zero
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G_ne_zero
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n_nsmul_G
    (by decide) (by decide)
    (fun k => decide (k.val % 2 = 1))
    (RhoFloor.Frontier.Track22.sineMask RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)
    (RhoFloor.Frontier.Track22.halfFreq RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)
    (Complex.I / 2) (-(Complex.I / 2))
    RhoFloor.Frontier.Track22.sineMask_neg
    RhoFloor.Frontier.Track22.sineMask_eq_exp
    hL1
    (fun k _ => by
      have h := RhoFloor.Frontier.Track22.sineMask_sign_and_abs hn_odd k
      simpa only [Nat.cast_one, one_mul] using ⟨h.1, h.2.1⟩)
    hc1 hc2 hc3 RhoFloor.Frontier.Track22.murogaWeightBound_track22_certs.2.1.le

/-- `[BREAKTHROUGH — FRONT B4]` **100% Unconditional Zero-Hypothesis Lower Bounds on 2-Party
Additively Shared Canonical Even-`y` Public-Key ECDLP `msb(k)` (`x(k • G) = u + v mod p`) on
Literal `NIST P-521` (Track 21 `E1` + ECPP `p521_n_prime`, ZERO `G4`, ZERO Hypotheses!):**
- Full `ZMod p521_p`: **`2 ^ 255 < signRank`**, **`256 ≤ UPP`**;
- 520-bit shares (`Cube 520`): **`2 ^ 254 < signRank`**, **`255 ≤ UPP`**,
  **`2 ^ 248 < THR_W ∘ RealLTF`**, **`2 ^ 248 < MAJ_s ∘ evalLTF`** (1040-bit),
  and **`102 ≤ THR_s ∘ THR`**! -/
theorem p521_shared_bip340_msb_floors :
    (∀ F : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p →
        ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p → Bool,
      ComputesSharedBIP340Bit (-3 : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
        (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_b : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
        RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G F
        (fun k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n =>
          decide (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n < 2 * k.val)) →
      (2 ^ 255 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
          (ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p), P.Computes F → 256 ≤ P.depth)) ∧
    (∀ F : Cube 520 → Cube 520 → Bool,
      ComputesSharedBIP340BitBits (-3 : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
        (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_b : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
        RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G 520 F
        (fun k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n =>
          decide (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n < 2 * k.val)) →
      (2 ^ 254 < signRank (boolSignMatrix F)) ∧
      (∀ P : UPPProtocol (Cube 520) (Cube 520), P.Computes F → 255 ≤ P.depth) ∧
      (∀ {s : ℕ} (C : ThrOfLTF s (Cube 520) (Cube 520)), (∀ u v, C.eval u v = F u v) → 2 ^ 248 < C.weightSum) ∧
      (∀ {s : ℕ} (C : MajOfLTF s (Cube 520) (Cube 520)), (∀ u v, C.eval u v = F u v) → 2 ^ 248 < s) ∧
      (∀ {s : ℕ} (wt : Fin s → Fin (520 + 520) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
        (∀ u v : Cube 520,
          decide (topThr ≤ ∑ i : Fin s, if evalLTF (wt i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
            F u v) →
        2 ^ 248 < s) ∧
      (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 520) (Cube 520)), (∀ u v, C.eval u v = F u v) → 102 ≤ s)) := by
  obtain ⟨hc1, hc2, hc3⟩ := p521_shared_bip340_numeric_certs
  have hn_odd : Odd RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n :=
    RhoFloor.P521UnconditionalECPP.p521_n_prime.odd_of_ne_two (by decide)
  have hL1 : ‖-(Complex.I / 2)‖ + ‖Complex.I / 2‖ ≤ 1 := by
    rw [norm_neg, norm_div, Complex.norm_I]; norm_num
  exact shared_bip340_numeric_transfer
    (p := RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
    (n := RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)
    (w := 520) (M₀ := 100) (sc := 2)
    (sr_full := 255) (sr_cube := 254) (W_tgt := 2 ^ 248) (s_thr_tgt := 102)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (-3 : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
    (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_b : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_curve_Δ_ne_zero
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G_ne_zero
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n_nsmul_G
    (by decide) (by decide)
    (fun k => decide (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n < 2 * k.val))
    (msbSinMask RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)
    (1 : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)
    (-(Complex.I / 2)) (Complex.I / 2)
    msbSinMask_neg
    msbSinMask_eq_exp
    hL1
    (fun k _ => by
      have h := msbSinMask_sign_and_abs hn_odd k
      simpa only [Nat.cast_ofNat] using ⟨h.1, h.2.1⟩)
    hc1 hc2 hc3 RhoFloor.Frontier.Track22.murogaWeightBound_track22_certs.2.1.le

end Section2FrontBSharedBIP340ECDLP

/-! ## Section 3 (Front C): Universal Bijection-Invariance Transport & 100% Unconditional Public-Key BIP-32 `xpub`, MuSig2, FROST, & Schnorr Adaptor Corollaries (ZERO Hypotheses!) -/

section Section3FrontCPublicKeyBIP32MuSig2FROST

/-! ### 3A. Universal Bijection-Invariance Transport Engine (`HasOpNormLe`, `signRank`, `UPP`, `ThrOfLTF`, `MajOfLTF`, `RealThrOfLTF`) -/

/-- Pullback of a `SeparableLTF` along arbitrary input maps `a : X → X'`, `b : Y → Y'`. -/
def separableLTFComap {X Y X' Y' : Type*} (g : SeparableLTF X' Y') (a : X → X') (b : Y → Y') :
    SeparableLTF X Y where
  a := g.a ∘ a
  b := g.b ∘ b
  θ := g.θ

@[simp] lemma separableLTFComap_eval {X Y X' Y' : Type*} (g : SeparableLTF X' Y')
    (a : X → X') (b : Y → Y') (x : X) (y : Y) :
    (separableLTFComap g a b).eval x y = g.eval (a x) (b y) := rfl

/-- Pullback of a `ThrOfLTF` preserving exact `weightSum`. -/
def thrOfLTFComap {s : ℕ} {X Y X' Y' : Type*} (C : ThrOfLTF s X' Y') (a : X → X') (b : Y → Y') :
    ThrOfLTF s X Y where
  gates := fun i => separableLTFComap (C.gates i) a b
  weights := C.weights
  threshold := C.threshold

@[simp] lemma thrOfLTFComap_eval {s : ℕ} {X Y X' Y' : Type*} (C : ThrOfLTF s X' Y')
    (a : X → X') (b : Y → Y') (x : X) (y : Y) :
    (thrOfLTFComap C a b).eval x y = C.eval (a x) (b y) := rfl

@[simp] lemma thrOfLTFComap_weightSum {s : ℕ} {X Y X' Y' : Type*} (C : ThrOfLTF s X' Y')
    (a : X → X') (b : Y → Y') :
    (thrOfLTFComap C a b).weightSum = C.weightSum := rfl

/-- Pullback of a `MajOfLTF` preserving exact gate count `s`. -/
def majOfLTFComap {s : ℕ} {X Y X' Y' : Type*} (C : MajOfLTF s X' Y') (a : X → X') (b : Y → Y') :
    MajOfLTF s X Y where
  gates := fun i => separableLTFComap (C.gates i) a b
  threshold := C.threshold

@[simp] lemma majOfLTFComap_eval {s : ℕ} {X Y X' Y' : Type*} (C : MajOfLTF s X' Y')
    (a : X → X') (b : Y → Y') (x : X) (y : Y) :
    (majOfLTFComap C a b).eval x y = C.eval (a x) (b y) := rfl

/-- Pullback of an unrestricted real-weight `RealThrOfLTF` preserving exact gate count `s`. -/
def realThrOfLTFComap {s : ℕ} {X Y X' Y' : Type*} (C : RealThrOfLTF s X' Y')
    (a : X → X') (b : Y → Y') : RealThrOfLTF s X Y where
  gates := fun i => separableLTFComap (C.gates i) a b
  top := C.top

@[simp] lemma realThrOfLTFComap_eval {s : ℕ} {X Y X' Y' : Type*} (C : RealThrOfLTF s X' Y')
    (a : X → X') (b : Y → Y') (x : X) (y : Y) :
    (realThrOfLTFComap C a b).eval x y = C.eval (a x) (b y) := rfl

/-- **Universal Bijection-Invariance of Spectral Operator Norm (`HasOpNormLe`):**
For any finite sets `X, Y, X', Y'` and bijections `eX : X' ≃ X`, `eY : Y' ≃ Y`, re-indexing
preserves `HasOpNormLe` identically. -/
theorem bijection_transport_opNorm
    {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (F : X → Y → Bool) (eX : X' ≃ X) (eY : Y' ≃ Y) (B : ℝ) :
    HasOpNormLe (boolSignMatrix F) B ↔ HasOpNormLe (boolSignMatrix (fun x' y' => F (eX x') (eY y'))) B := by
  have hsub : boolSignMatrix (fun x' y' => F (eX x') (eY y')) = (boolSignMatrix F).submatrix eX eY := rfl
  have hsub_inv : boolSignMatrix F =
      (boolSignMatrix (fun x' y' => F (eX x') (eY y'))).submatrix eX.symm eY.symm := by
    ext x y; simp [boolSignMatrix]
  exact ⟨fun h => hsub ▸ hasOpNormLe_submatrix_equiv h eX eY,
    fun h => hsub_inv ▸ hasOpNormLe_submatrix_equiv h eX.symm eY.symm⟩

/-- **Universal Bijection-Invariance Transport Theorem (ZERO `[Fintype]` Needed!):**
For ANY input types `X, Y, X', Y'`, ANY bijections `eX : X' ≃ X` and `eY : Y' ≃ Y`, and
ANY Boolean function `F : X → Y → Bool`, the transported function `F'(x', y') := F (eX x') (eY y')`
preserves EVERY sign-rank, communication, and depth-2 threshold circuit complexity metric IDENTICALLY:
1. Exact sign-rank (`signRank`);
2. Unbounded-error `UPP` communication depth (`UPPProtocol.depth`);
3. Depth-2 `THR_W ∘ RealLTF` weight-sum (`ThrOfLTF.weightSum`);
4. Depth-2 `MAJ_s ∘ RealLTF` gate count (`MajOfLTF`);
5. Unrestricted depth-2 `THR_s ∘ THR` gate count (`RealThrOfLTF`)! -/
theorem bijection_transport_floors
    {X Y X' Y' : Type*}
    (F : X → Y → Bool) (eX : X' ≃ X) (eY : Y' ≃ Y) :
    let F' : X' → Y' → Bool := fun x' y' => F (eX x') (eY y')
    (signRank (boolSignMatrix F') = signRank (boolSignMatrix F)) ∧
    (∀ d : ℕ, (∀ P : UPPProtocol X Y, P.Computes F → d ≤ P.depth) →
      ∀ P' : UPPProtocol X' Y', P'.Computes F' → d ≤ P'.depth) ∧
    (∀ W : ℕ, (∀ {s : ℕ} (C : ThrOfLTF s X Y), (∀ x y, C.eval x y = F x y) → W < C.weightSum) →
      ∀ {s : ℕ} (C' : ThrOfLTF s X' Y'), (∀ x' y', C'.eval x' y' = F' x' y') → W < C'.weightSum) ∧
    (∀ W : ℕ, (∀ {s : ℕ} (C : MajOfLTF s X Y), (∀ x y, C.eval x y = F x y) → W < s) →
      ∀ {s : ℕ} (C' : MajOfLTF s X' Y'), (∀ x' y', C'.eval x' y' = F' x' y') → W < s) ∧
    (∀ s₀ : ℕ, (∀ {s : ℕ} (C : RealThrOfLTF s X Y), (∀ x y, C.eval x y = F x y) → s₀ ≤ s) →
      ∀ {s : ℕ} (C' : RealThrOfLTF s X' Y'), (∀ x' y', C'.eval x' y' = F' x' y') → s₀ ≤ s) := by
  intro F'
  have hsub : boolSignMatrix F' = (boolSignMatrix F).submatrix eX eY := rfl
  refine ⟨hsub ▸ signRank_submatrix_equiv (boolSignMatrix F) eX eY, ?_, ?_, ?_, ?_⟩
  · intro d hd P' hP'
    have hcomp : (P'.comap eX.symm eY.symm).Computes F := by
      intro x y
      have h := UPPProtocol.computes_comap hP' eX.symm eY.symm x y
      simpa [F'] using h
    simpa [UPPProtocol.depth_comap] using hd (P'.comap eX.symm eY.symm) hcomp
  · intro W hW s C' hC'
    have hev : ∀ x y, (thrOfLTFComap C' eX.symm eY.symm).eval x y = F x y := fun x y => by
      simp [hC', F']
    simpa [thrOfLTFComap_weightSum] using hW (thrOfLTFComap C' eX.symm eY.symm) hev
  · intro W hW s C' hC'
    have hev : ∀ x y, (majOfLTFComap C' eX.symm eY.symm).eval x y = F x y := fun x y => by
      simp [hC', F']
    exact hW (majOfLTFComap C' eX.symm eY.symm) hev
  · intro s₀ hs₀ s C' hC'
    have hev : ∀ x y, (realThrOfLTFComap C' eX.symm eY.symm).eval x y = F x y := fun x y => by
      simp [hC', F']
    exact hs₀ (realThrOfLTFComap C' eX.symm eY.symm) hev

/-! ### 3B. Unconditional Discharge of Track 22's `E1` Taproot Floors on BOTH Literal `secp256k1` AND Literal `NIST P-521` -/

/-- **100% Unconditional Discharge of `Track22.HasSecp256k1LangSheafE1`** directly from
Track 21's unconditional Bombieri–Stepanov theorem `secp256k1_full_E1_sharp_weil`! -/
theorem secp256k1_hasLangSheafE1_unconditional :
    RhoFloor.Frontier.Track22.HasSecp256k1LangSheafE1 := by
  intro α ξ η hξη
  have h := RhoFloor.Frontier.Track21.secp256k1_full_E1_sharp_weil α hξη
  have hsum_eq :
      (∑ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
          (ZMod.stdAddChar (ξ * RhoFloor.Frontier.Track22.affPointX (k • Secp256k1.G) +
            η * RhoFloor.Frontier.Track22.affPointY (k • Secp256k1.G)) : ℂ) *
          (ZMod.stdAddChar (α * (k : ZMod Secp256k1.n)) : ℂ)) =
        ∑ k ∈ (Finset.univ : Finset (ZMod Secp256k1.n)).erase 0,
          Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (Secp256k1.n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((ξ * RhoFloor.Frontier.Track21.affPointX (k.val • Secp256k1.G) +
              η * RhoFloor.Frontier.Track21.affPointY (k.val • Secp256k1.G)).val : ℂ) /
            (Secp256k1.p : ℂ)) := by
    simp_rw [← local_stdAddChar_eq_complex_exp_t27]
    symm
    refine Finset.sum_nbij (fun k : ZMod Secp256k1.n => k.val)
      (fun k hk => Finset.mem_Icc.mpr ⟨ZMod.val_pos.mpr (Finset.ne_of_mem_erase hk), by
        have := k.val_lt; omega⟩)
      (fun _ _ _ _ heq => ZMod.val_injective Secp256k1.n heq)
      (fun j hj => by
        have hj' := Finset.mem_Icc.mp hj
        have hpos : 0 < Secp256k1.n := Secp256k1.n_prime.pos
        refine ⟨(j : ZMod Secp256k1.n), Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩),
          ZMod.val_natCast_of_lt (by omega)⟩
        have hv := ZMod.val_natCast_of_lt (by omega : j < Secp256k1.n)
        rw [h0, ZMod.val_zero] at hv; omega)
      (fun k _ => by rw [ZMod.natCast_zmod_val, mul_comm]; rfl)
  rw [hsum_eq]
  have hite : (if η ≠ 0 then 4 * Real.sqrt (Secp256k1.p : ℝ) else 3 * Real.sqrt (Secp256k1.p : ℝ)) =
      (if η ≠ 0 then (4 : ℝ) else 3) * Real.sqrt (Secp256k1.p : ℝ) := by split_ifs <;> rfl
  rwa [hite] at h

/-- Literal `NIST P-521` Taproot key-tweak predicates directly on `p521_G` (zero abstract records!). -/
def p521TaprootYParity (a b : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n) : Bool :=
  decide ((RhoFloor.Frontier.Track21.affPointY
    ((a + b).val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G)).val % 2 = 1)

def p521TaprootXLsb (a b : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n) : Bool :=
  decide ((RhoFloor.Frontier.Track21.affPointX
    ((a + b).val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G)).val % 2 = 1)

def p521TaprootYParityBits (u v : Cube 520) : Bool :=
  p521TaprootYParity (RhoFloor.Frontier.Track22.cubeToZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n 520 u)
    (RhoFloor.Frontier.Track22.cubeToZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n 520 v)

def p521TaprootXLsbBits (u v : Cube 520) : Bool :=
  p521TaprootXLsb (RhoFloor.Frontier.Track22.cubeToZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n 520 u)
    (RhoFloor.Frontier.Track22.cubeToZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n 520 v)

/-- Polymorphic concrete transfer from Track 22's `taproot_keyTweak_master_floors`
(keeps `p, n, b, sr_full, sr_cube, W_tgt` abstract so 521-bit powers never reduce during unification). -/
private theorem taproot_master_to_concrete_floors
    {p n M₀ b sr_full sr_cube W_tgt s_thr_tgt : ℕ} {C_E1 : ℝ}
    [hp : Fact p.Prime] [hn : Fact n.Prime]
    (hp3 : 3 ≤ p) (hn3 : 3 ≤ n)
    (coord : ZMod n → ZMod p) (hcoord0 : coord 0 = 0)
    (hC : 0 < C_E1)
    (hE1 : ∀ (α : ZMod n) (m : ZMod p), m ≠ 0 →
      ‖∑ k ∈ Finset.Icc 1 (n - 1),
          (ZMod.stdAddChar (m * coord (k : ZMod n)) : ℂ) *
          (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)‖ ≤ C_E1 * Real.sqrt (p : ℝ))
    (hM₀1 : 1 ≤ M₀) (hM₀p : M₀ < p) (hb1 : 1 ≤ b) (hbn : 2 ^ b ≤ n)
    (hs_thr1 : 1 ≤ s_thr_tgt)
    (hsr_full : ((2 : ℝ) ^ sr_full) *
        (C_E1 * Real.sqrt (p : ℝ) + RhoFloor.Frontier.Track22.absSinMean M₀ * (C_E1 * Real.sqrt (p : ℝ) + 1)) <
      RhoFloor.Frontier.Track22.absSinMean M₀ * (n : ℝ))
    (hsr_cube : ((2 : ℝ) ^ sr_cube) *
        (C_E1 * Real.sqrt (p : ℝ) + RhoFloor.Frontier.Track22.absSinMean M₀ * (C_E1 * Real.sqrt (p : ℝ) + 1)) <
      RhoFloor.Frontier.Track22.absSinMean M₀ * ((2 : ℝ) ^ b))
    (hW_ineq : (W_tgt : ℝ) * (stairConst (2 ^ b) + 1) * (C_E1 * Real.sqrt (p : ℝ)) +
        RhoFloor.Frontier.Track22.absSinMean M₀ * (C_E1 * Real.sqrt (p : ℝ) + 1) <
      RhoFloor.Frontier.Track22.absSinMean M₀ * ((2 : ℝ) ^ b))
    (hmuroga : murogaWeightBound (s_thr_tgt - 1) ≤ W_tgt) :
    let fFull : ZMod n → ZMod n → Bool := fun a c => decide ((coord (a + c)).val % 2 = 1)
    let fBits : Cube b → Cube b → Bool := fun u v =>
      fFull (RhoFloor.Frontier.Track22.cubeToZMod n b u) (RhoFloor.Frontier.Track22.cubeToZMod n b v)
    (2 ^ sr_full < signRank (boolSignMatrix fFull)) ∧
    (∀ P : UPPProtocol (ZMod n) (ZMod n), P.Computes fFull → sr_full + 1 ≤ P.depth) ∧
    (2 ^ sr_cube < signRank (boolSignMatrix fBits)) ∧
    (∀ P : UPPProtocol (Cube b) (Cube b), P.Computes fBits → sr_cube + 1 ≤ P.depth) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Cube b) (Cube b)), (∀ u v, C.eval u v = fBits u v) → W_tgt < C.weightSum) ∧
    (∀ {s : ℕ} (C : MajOfLTF s (Cube b) (Cube b)), (∀ u v, C.eval u v = fBits u v) → W_tgt < s) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Cube b) (Cube b)), (∀ u v, C.eval u v = fBits u v) → s_thr_tgt ≤ s) := by
  intro fFull fBits
  obtain ⟨h1, h2, h3, h4, h5⟩ := RhoFloor.Frontier.Track22.taproot_keyTweak_master_floors
    (p := p) (n := n) (M₀ := M₀) (b := b) (C_E1 := C_E1)
    hp3 hn3 coord hcoord0 hC.le hE1 hM₀1 hM₀p hb1 hbn
  set μ : ℝ := RhoFloor.Frontier.Track22.absSinMean M₀
  set sp : ℝ := Real.sqrt (p : ℝ)
  have hμ_pos : 0 < μ := RhoFloor.Frontier.Track22.absSinMean_pos hM₀1
  have hsp_pos : 0 < sp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.out.pos)
  have hB_pos : 0 < C_E1 * sp + μ * (C_E1 * sp + 1) := by positivity
  have hsr_full_nat : 2 ^ sr_full < signRank (boolSignMatrix fFull) := by
    have hlt_r : ((2 ^ sr_full : ℕ) : ℝ) < (signRank (boolSignMatrix fFull) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hsr_full h1) hB_pos.le
    exact Nat.cast_lt.mp hlt_r
  have hsr_cube_nat : 2 ^ sr_cube < signRank (boolSignMatrix fBits) := by
    have hlt_r : ((2 ^ sr_cube : ℕ) : ℝ) < (signRank (boolSignMatrix fBits) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hsr_cube h3) hB_pos.le
    exact Nat.cast_lt.mp hlt_r
  have hst_nn : 0 ≤ stairConst (2 ^ b) := by
    unfold stairConst
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r hr => ?_)
    have hr' : r < 2 ^ b := Finset.mem_range.mp hr
    have hsin : 0 < Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * ((2 ^ b : ℕ) : ℝ))) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · have hr2 : (2 * (r : ℝ) + 1) < 2 * ((2 ^ b : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * r + 1 < 2 * 2 ^ b by omega)
        rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    exact div_nonneg zero_le_one hsin.le
  have hgap : C_E1 * sp + μ * (C_E1 * sp + 1) < μ * ((2 : ℝ) ^ b) := by
    have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ sr_cube := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hle1 : C_E1 * sp + μ * (C_E1 * sp + 1) ≤
        ((2 : ℝ) ^ sr_cube) * (C_E1 * sp + μ * (C_E1 * sp + 1)) := by nlinarith
    exact lt_of_le_of_lt hle1 hsr_cube
  have hthr : ∀ {s : ℕ} (C : ThrOfLTF s (Cube b) (Cube b)),
      (∀ u v, C.eval u v = fBits u v) → W_tgt < C.weightSum := by
    intro s C hC_eq
    have hfl := h5 hgap C hC_eq
    have hden_pos : 0 < (stairConst (2 ^ b) + 1) * (C_E1 * sp) :=
      mul_pos (by linarith) (mul_pos hC hsp_pos)
    have hprod : (W_tgt : ℝ) * ((stairConst (2 ^ b) + 1) * (C_E1 * sp)) <
        (C.weightSum : ℝ) * ((stairConst (2 ^ b) + 1) * (C_E1 * sp)) := by
      have h1' : (W_tgt : ℝ) * ((stairConst (2 ^ b) + 1) * (C_E1 * sp)) + μ * (C_E1 * sp + 1) <
          μ * ((2 : ℝ) ^ b) := by
        simpa only [mul_assoc] using hW_ineq
      have h2' : μ * ((2 : ℝ) ^ b) - μ * (C_E1 * sp + 1) ≤
          (C.weightSum : ℝ) * ((stairConst (2 ^ b) + 1) * (C_E1 * sp)) := by
        simpa only [mul_assoc] using hfl
      linarith
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right hprod hden_pos.le)
  refine ⟨hsr_full_nat,
    fun P hP => le_trans (clog_ge_succ_of_pow_lt_t27 hsr_full_nat) (h2 P hP),
    hsr_cube_nat,
    fun P hP => le_trans (clog_ge_succ_of_pow_lt_t27 hsr_cube_nat) (h4 P hP),
    hthr,
    fun C hC_eq => by
      have h := hthr C.toThrOfLTF (fun u v => by unfold ThrOfLTF.eval MajOfLTF.toThrOfLTF; exact hC_eq u v)
      simpa [MajOfLTF.weightSum_toThrOfLTF] using h,
    fun C hC_eq => by
      have hlt := realThrOfLTF_gates_lower_of_weightSum_lower (W_min := W_tgt) (P := fun _ _ => True)
        (f := fBits) (fun T hT => hthr T fun u v => hT u v trivial) C (fun u v _ => hC_eq u v)
      have hge := succ_le_of_murogaWeightBound_gt (s₀ := s_thr_tgt - 1) (B := W_tgt) hlt hmuroga
      omega⟩

/-- Helper: 100% unconditional Taproot key-tweak numeric transfer on literal `NIST P-521`
(zero `E1`, zero primality, zero `PrimeWeierstrassFixedGen` hypotheses!). -/
theorem p521_taproot_unconditional_floors :
    -- `y_parity` (`C_E1 = 4`)
    ((2 ^ 257 < signRank (boolSignMatrix p521TaprootYParity)) ∧
     (∀ P : UPPProtocol (ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)
         (ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n),
       P.Computes p521TaprootYParity → 258 ≤ P.depth) ∧
     (2 ^ 256 < signRank (boolSignMatrix p521TaprootYParityBits)) ∧
     (∀ P : UPPProtocol (Cube 520) (Cube 520), P.Computes p521TaprootYParityBits → 257 ≤ P.depth) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s (Cube 520) (Cube 520)),
       (∀ u v, C.eval u v = p521TaprootYParityBits u v) → 2 ^ 248 < C.weightSum) ∧
     (∀ {s : ℕ} (C : MajOfLTF s (Cube 520) (Cube 520)),
       (∀ u v, C.eval u v = p521TaprootYParityBits u v) → 2 ^ 248 < s) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 520) (Cube 520)),
       (∀ u v, C.eval u v = p521TaprootYParityBits u v) → 102 ≤ s)) ∧
    -- `LSB(x)` (`C_E1 = 3`)
    ((2 ^ 257 < signRank (boolSignMatrix p521TaprootXLsb)) ∧
     (∀ P : UPPProtocol (ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)
         (ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n),
       P.Computes p521TaprootXLsb → 258 ≤ P.depth) ∧
     (2 ^ 256 < signRank (boolSignMatrix p521TaprootXLsbBits)) ∧
     (∀ P : UPPProtocol (Cube 520) (Cube 520), P.Computes p521TaprootXLsbBits → 257 ≤ P.depth) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s (Cube 520) (Cube 520)),
       (∀ u v, C.eval u v = p521TaprootXLsbBits u v) → 9 * 2 ^ 246 < C.weightSum) ∧
     (∀ {s : ℕ} (C : MajOfLTF s (Cube 520) (Cube 520)),
       (∀ u v, C.eval u v = p521TaprootXLsbBits u v) → 9 * 2 ^ 246 < s) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 520) (Cube 520)),
       (∀ u v, C.eval u v = p521TaprootXLsbBits u v) → 103 ≤ s)) := by
  have hE1_y : ∀ (α : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)
      (m : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p), m ≠ 0 →
      ‖∑ k ∈ Finset.Icc 1 (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n - 1),
          (ZMod.stdAddChar (m * RhoFloor.Frontier.Track21.affPointY
            (((k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)).val •
              RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G)) : ℂ) *
          (ZMod.stdAddChar (α * (k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)) : ℂ)‖ ≤
        4 * Real.sqrt (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) := by
    intro α m hm
    have h := p521_full_E1_sharp_weil_unconditional α (ξ := 0) (η := m) (Or.inr hm)
    rw [ite_eq_left hm] at h
    have hsum :
        (∑ k ∈ Finset.Icc 1 (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n - 1),
            (ZMod.stdAddChar (m * RhoFloor.Frontier.Track21.affPointY
              (((k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)).val •
                RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G)) : ℂ) *
            (ZMod.stdAddChar (α * (k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)) : ℂ)) =
          ∑ k ∈ (Finset.univ : Finset (ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)).erase 0,
            Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) /
              (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((0 * RhoFloor.Frontier.Track21.affPointX (k.val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G) +
                m * RhoFloor.Frontier.Track21.affPointY (k.val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G)).val : ℂ) /
              (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℂ)) := by
      simp_rw [← local_stdAddChar_eq_complex_exp_t27, zero_mul, zero_add]
      symm
      refine Finset.sum_nbij (fun k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n => k.val)
        (fun k hk => Finset.mem_Icc.mpr ⟨ZMod.val_pos.mpr (Finset.ne_of_mem_erase hk), by have := k.val_lt; omega⟩)
        (fun _ _ _ _ heq => ZMod.val_injective RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n heq)
        (fun j hj => by
          have hj' := Finset.mem_Icc.mp hj
          have hpos : 0 < RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n :=
            RhoFloor.P521UnconditionalECPP.p521_n_prime.pos
          refine ⟨(j : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n),
            Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩),
            ZMod.val_natCast_of_lt (by omega)⟩
          have hv := ZMod.val_natCast_of_lt (by omega : j < RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)
          rw [h0, ZMod.val_zero] at hv; omega)
        (fun k _ => by rw [ZMod.natCast_zmod_val, mul_comm])
    rwa [hsum]
  have hE1_x : ∀ (α : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)
      (m : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p), m ≠ 0 →
      ‖∑ k ∈ Finset.Icc 1 (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n - 1),
          (ZMod.stdAddChar (m * RhoFloor.Frontier.Track21.affPointX
            (((k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)).val •
              RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G)) : ℂ) *
          (ZMod.stdAddChar (α * (k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)) : ℂ)‖ ≤
        3 * Real.sqrt (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) := by
    intro α m hm
    have h := p521_full_E1_sharp_weil_unconditional α (ξ := m) (η := 0) (Or.inl hm)
    rw [ite_eq_right (not_not.mpr rfl)] at h
    have hsum :
        (∑ k ∈ Finset.Icc 1 (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n - 1),
            (ZMod.stdAddChar (m * RhoFloor.Frontier.Track21.affPointX
              (((k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)).val •
                RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G)) : ℂ) *
            (ZMod.stdAddChar (α * (k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)) : ℂ)) =
          ∑ k ∈ (Finset.univ : Finset (ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)).erase 0,
            Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) /
              (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((m * RhoFloor.Frontier.Track21.affPointX (k.val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G) +
                0 * RhoFloor.Frontier.Track21.affPointY (k.val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G)).val : ℂ) /
              (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℂ)) := by
      simp_rw [← local_stdAddChar_eq_complex_exp_t27, zero_mul, add_zero]
      symm
      refine Finset.sum_nbij (fun k : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n => k.val)
        (fun k hk => Finset.mem_Icc.mpr ⟨ZMod.val_pos.mpr (Finset.ne_of_mem_erase hk), by have := k.val_lt; omega⟩)
        (fun _ _ _ _ heq => ZMod.val_injective RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n heq)
        (fun j hj => by
          have hj' := Finset.mem_Icc.mp hj
          have hpos : 0 < RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n :=
            RhoFloor.P521UnconditionalECPP.p521_n_prime.pos
          refine ⟨(j : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n),
            Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩),
            ZMod.val_natCast_of_lt (by omega)⟩
          have hv := ZMod.val_natCast_of_lt (by omega : j < RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)
          rw [h0, ZMod.val_zero] at hv; omega)
        (fun k _ => by rw [ZMod.natCast_zmod_val, mul_comm])
    rwa [hsum]
  -- Numeric inequalities on `p521_p, p521_n`
  set μ : ℝ := RhoFloor.Frontier.Track22.absSinMean 100
  set sp : ℝ := Real.sqrt (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ)
  obtain ⟨hμ_lo, hμ_hi⟩ := absSinMean_100_bounds_t27
  change (0.6334 : ℝ) < μ at hμ_lo
  change μ < (0.6335 : ℝ) at hμ_hi
  have hp_pos : (0 : ℝ) < (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) :=
    Nat.cast_pos.mpr RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p_prime.pos
  have hsp_pos : 0 < sp := Real.sqrt_pos.mpr hp_pos
  have hsp_lt : sp < (141422 / 100000 : ℝ) * (2 : ℝ) ^ 260 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hp_lt : (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p : ℝ) < (2 : ℝ) ^ 521 := by
      have : RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p < 2 ^ 521 := by
        unfold RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p; omega
      exact_mod_cast this
    have hpow : ((141422 / 100000 : ℝ) * (2 : ℝ) ^ 260) ^ 2 =
        (141422 / 100000 : ℝ) ^ 2 / 2 * (2 : ℝ) ^ 521 := by
      rw [mul_pow, ← pow_mul]
      have h521 : (2 : ℝ) ^ (260 * 2) = (2 : ℝ) ^ 521 / 2 := by
        rw [show (521 : ℕ) = 520 + 1 by rfl, pow_succ]; ring
      rw [h521]; ring
    have hcoef : (1 : ℝ) < (141422 / 100000 : ℝ) ^ 2 / 2 := by norm_num
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ 521 := by positivity
    nlinarith
  have hn_gt : (1999 / 1000 : ℝ) * (2 : ℝ) ^ 520 < (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n : ℝ) := by
    have hnat : 1999 * 2 ^ 520 < 1000 * RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n := by
      norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n]
    have hreal : (1999 : ℝ) * (2 : ℝ) ^ 520 < (1000 : ℝ) * (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hst := stairConst_520_le_233
  have hbig260 : (100000 : ℝ) < (2 : ℝ) ^ 260 := by norm_num
  have h2_248 : (1 : ℝ) ≤ (2 : ℝ) ^ 248 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have h2_246 : (1 : ℝ) ≤ (2 : ℝ) ^ 246 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have h520_1 : (2 : ℝ) ^ 520 = (2 : ℝ) ^ 257 * (2 : ℝ) ^ 260 * 8 := by
    rw [show (520 : ℕ) = 257 + 260 + 3 by rfl, pow_add, pow_add]; norm_num
  have h520_2 : (2 : ℝ) ^ 520 = (2 : ℝ) ^ 256 * (2 : ℝ) ^ 260 * 16 := by
    rw [show (520 : ℕ) = 256 + 260 + 4 by rfl, pow_add, pow_add]; norm_num
  have h520_3 : (2 : ℝ) ^ 520 = (2 : ℝ) ^ 248 * (2 : ℝ) ^ 260 * 4096 := by
    rw [show (520 : ℕ) = 248 + 260 + 12 by rfl, pow_add, pow_add]; norm_num
  have h520_4 : (2 : ℝ) ^ 520 = (2 : ℝ) ^ 246 * (2 : ℝ) ^ 260 * 16384 := by
    rw [show (520 : ℕ) = 246 + 260 + 14 by rfl, pow_add, pow_add]; norm_num
  have hy_i1 : ((2 : ℝ) ^ 257) * (4 * sp + μ * (4 * sp + 1)) <
      μ * (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n : ℝ) := by
    have h1 : 4 * sp + μ * (4 * sp + 1) < (9.25 : ℝ) * (2 : ℝ) ^ 260 := by nlinarith
    have h2 : (2 : ℝ) ^ 257 * (4 * sp + μ * (4 * sp + 1)) < 9.25 * ((2 : ℝ) ^ 257 * (2 : ℝ) ^ 260) := by nlinarith
    have h3 : 9.25 * ((2 : ℝ) ^ 257 * (2 : ℝ) ^ 260) < 0.6334 * (1999 / 1000) * (2 : ℝ) ^ 520 := by
      rw [h520_1]; nlinarith
    have h4 : 0.6334 * (1999 / 1000) * (2 : ℝ) ^ 520 <
        μ * (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n : ℝ) := by nlinarith
    linarith
  have hy_i2 : ((2 : ℝ) ^ 256) * (4 * sp + μ * (4 * sp + 1)) < μ * ((2 : ℝ) ^ 520) := by
    have h1 : 4 * sp + μ * (4 * sp + 1) < (9.25 : ℝ) * (2 : ℝ) ^ 260 := by nlinarith
    have h2 : (2 : ℝ) ^ 256 * (4 * sp + μ * (4 * sp + 1)) < 9.25 * ((2 : ℝ) ^ 256 * (2 : ℝ) ^ 260) := by nlinarith
    have h3 : 9.25 * ((2 : ℝ) ^ 256 * (2 : ℝ) ^ 260) < 0.6334 * (2 : ℝ) ^ 520 := by rw [h520_2]; nlinarith
    have h4 : 0.6334 * (2 : ℝ) ^ 520 < μ * (2 : ℝ) ^ 520 := mul_lt_mul_of_pos_right hμ_lo (by positivity)
    linarith
  have hy_i3 : ((2 ^ 248 : ℕ) : ℝ) * (stairConst (2 ^ 520) + 1) * (4 * sp) + μ * (4 * sp + 1) <
      μ * ((2 : ℝ) ^ 520) := by
    have hcast : ((2 ^ 248 : ℕ) : ℝ) = (2 : ℝ) ^ 248 := by rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast]
    have h1 : (2 : ℝ) ^ 248 * (stairConst (2 ^ 520) + 1) * (4 * sp) ≤
        (2 : ℝ) ^ 248 * 233 * (4 * sp) := by nlinarith
    have h2 : (2 : ℝ) ^ 248 * 233 * (4 * sp) + μ * (4 * sp + 1) <
        1350 * ((2 : ℝ) ^ 248 * (2 : ℝ) ^ 260) := by nlinarith
    have h3 : 1350 * ((2 : ℝ) ^ 248 * (2 : ℝ) ^ 260) < 0.6334 * (2 : ℝ) ^ 520 := by rw [h520_3]; nlinarith
    have h4 : 0.6334 * (2 : ℝ) ^ 520 < μ * (2 : ℝ) ^ 520 := mul_lt_mul_of_pos_right hμ_lo (by positivity)
    calc (2 : ℝ) ^ 248 * (stairConst (2 ^ 520) + 1) * (4 * sp) + μ * (4 * sp + 1)
        ≤ (2 : ℝ) ^ 248 * 233 * (4 * sp) + μ * (4 * sp + 1) := add_le_add h1 le_rfl
      _ < 1350 * ((2 : ℝ) ^ 248 * (2 : ℝ) ^ 260) := h2
      _ < 0.6334 * (2 : ℝ) ^ 520 := h3
      _ < μ * (2 : ℝ) ^ 520 := h4
  have hx_i1 : ((2 : ℝ) ^ 257) * (3 * sp + μ * (3 * sp + 1)) <
      μ * (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n : ℝ) := by
    have h1 : 3 * sp + μ * (3 * sp + 1) < (7.0 : ℝ) * (2 : ℝ) ^ 260 := by nlinarith
    have h2 : (2 : ℝ) ^ 257 * (3 * sp + μ * (3 * sp + 1)) < 7.0 * ((2 : ℝ) ^ 257 * (2 : ℝ) ^ 260) := by nlinarith
    have h3 : 7.0 * ((2 : ℝ) ^ 257 * (2 : ℝ) ^ 260) < 0.6334 * (1999 / 1000) * (2 : ℝ) ^ 520 := by
      rw [h520_1]; nlinarith
    have h4 : 0.6334 * (1999 / 1000) * (2 : ℝ) ^ 520 <
        μ * (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n : ℝ) := by nlinarith
    linarith
  have hx_i2 : ((2 : ℝ) ^ 256) * (3 * sp + μ * (3 * sp + 1)) < μ * ((2 : ℝ) ^ 520) := by
    have h1 : 3 * sp + μ * (3 * sp + 1) < (7.0 : ℝ) * (2 : ℝ) ^ 260 := by nlinarith
    have h2 : (2 : ℝ) ^ 256 * (3 * sp + μ * (3 * sp + 1)) < 7.0 * ((2 : ℝ) ^ 256 * (2 : ℝ) ^ 260) := by nlinarith
    have h3 : 7.0 * ((2 : ℝ) ^ 256 * (2 : ℝ) ^ 260) < 0.6334 * (2 : ℝ) ^ 520 := by rw [h520_2]; nlinarith
    have h4 : 0.6334 * (2 : ℝ) ^ 520 < μ * (2 : ℝ) ^ 520 := mul_lt_mul_of_pos_right hμ_lo (by positivity)
    linarith
  have hx_i3 : ((9 * 2 ^ 246 : ℕ) : ℝ) * (stairConst (2 ^ 520) + 1) * (3 * sp) + μ * (3 * sp + 1) <
      μ * ((2 : ℝ) ^ 520) := by
    have hcast : ((9 * 2 ^ 246 : ℕ) : ℝ) = 9 * (2 : ℝ) ^ 246 := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    rw [hcast]
    have h1 : 9 * (2 : ℝ) ^ 246 * (stairConst (2 ^ 520) + 1) * (3 * sp) ≤
        9 * (2 : ℝ) ^ 246 * 233 * (3 * sp) := by nlinarith
    have h2 : 9 * (2 : ℝ) ^ 246 * 233 * (3 * sp) + μ * (3 * sp + 1) <
        9000 * ((2 : ℝ) ^ 246 * (2 : ℝ) ^ 260) := by nlinarith
    have h3 : 9000 * ((2 : ℝ) ^ 246 * (2 : ℝ) ^ 260) < 0.6334 * (2 : ℝ) ^ 520 := by rw [h520_4]; nlinarith
    have h4 : 0.6334 * (2 : ℝ) ^ 520 < μ * (2 : ℝ) ^ 520 := mul_lt_mul_of_pos_right hμ_lo (by positivity)
    calc 9 * (2 : ℝ) ^ 246 * (stairConst (2 ^ 520) + 1) * (3 * sp) + μ * (3 * sp + 1)
        ≤ 9 * (2 : ℝ) ^ 246 * 233 * (3 * sp) + μ * (3 * sp + 1) := add_le_add h1 le_rfl
      _ < 9000 * ((2 : ℝ) ^ 246 * (2 : ℝ) ^ 260) := h2
      _ < 0.6334 * (2 : ℝ) ^ 520 := h3
      _ < μ * (2 : ℝ) ^ 520 := h4
  have hp3 : 3 ≤ RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p := by
    norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p]
  have hn3 : 3 ≤ RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n := by
    norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n]
  have h100p : 100 < RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p := by
    norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p]
  have h520n : 2 ^ 520 ≤ RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n := by
    norm_num [RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n]
  refine ⟨?_, ?_⟩
  · exact taproot_master_to_concrete_floors (p := RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
      (n := RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n) (M₀ := 100) (b := 520) (C_E1 := 4)
      (sr_full := 257) (sr_cube := 256) (W_tgt := 2 ^ 248) (s_thr_tgt := 102)
      hp3 hn3
      (fun k => RhoFloor.Frontier.Track21.affPointY (k.val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G))
      (by simp [RhoFloor.Frontier.Track21.affPointY])
      (by norm_num) hE1_y (by decide) h100p (by decide) h520n (by decide)
      hy_i1 hy_i2 hy_i3 RhoFloor.Frontier.Track22.murogaWeightBound_track22_certs.2.1.le
  · exact taproot_master_to_concrete_floors (p := RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
      (n := RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n) (M₀ := 100) (b := 520) (C_E1 := 3)
      (sr_full := 257) (sr_cube := 256) (W_tgt := 9 * 2 ^ 246) (s_thr_tgt := 103)
      hp3 hn3
      (fun k => RhoFloor.Frontier.Track21.affPointX (k.val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G))
      (by simp [RhoFloor.Frontier.Track21.affPointX])
      (by norm_num) hE1_x (by decide) h100p (by decide) h520n (by decide)
      hx_i1 hx_i2 hx_i3 RhoFloor.Frontier.Track22.murogaWeightBound_track22_certs.2.2.le

/-! ### 3C. Public-Key BIP-32 `xpub`, MuSig2 (BIP-327), FROST, & Schnorr Adaptor Zero-Hypothesis Corollaries -/

/-- Public-key BIP-32 `xpub` derivation BIP-340 `y_parity(P₀ + t • G)` on Bitcoin `secp256k1`
(`P₀ : Secp256k1.affCurve.Point` is a literal public key, NOT a secret scalar!). -/
def secpBip32XpubYParity (P₀ : Secp256k1.affCurve.Point) (t : ZMod Secp256k1.n) : Bool :=
  decide ((RhoFloor.Frontier.Track22.affPointY (P₀ + t.val • Secp256k1.G)).val % 2 = 1)

/-- Public-key BIP-32 `xpub` derivation `LSB(x(P₀ + t • G))` on Bitcoin `secp256k1`. -/
def secpBip32XpubXLsb (P₀ : Secp256k1.affCurve.Point) (t : ZMod Secp256k1.n) : Bool :=
  decide ((RhoFloor.Frontier.Track22.affPointX (P₀ + t.val • Secp256k1.G)).val % 2 = 1)

/-- Fixed-coefficient MuSig2 / FROST / Schnorr-adaptor public-key aggregation
`(P₁, P₂) ↦ y_parity(c₁ • P₁ + c₂ • P₂ + Q₀)` on Bitcoin `secp256k1`.
* `c₁ = c₂ = 1, Q₀ = 0`: Schnorr adaptor signature / Lightning PTLC `R' = R + T`;
* `c₁, c₂ ≠ 0, Q₀ = ∑_{i ≥ 3} cᵢ Pᵢ`: 2-party bipartition of `m`-of-`m` MuSig2 or `t`-of-`n` FROST! -/
def secpMuSig2YParity (c₁ c₂ : ZMod Secp256k1.n) (Q₀ : Secp256k1.affCurve.Point)
    (P₁ P₂ : Secp256k1.affCurve.Point) : Bool :=
  decide ((RhoFloor.Frontier.Track22.affPointY (c₁.val • P₁ + c₂.val • P₂ + Q₀)).val % 2 = 1)

/-- Fixed-coefficient MuSig2 / FROST / Schnorr-adaptor public-key aggregation
`(P₁, P₂) ↦ LSB(x(c₁ • P₁ + c₂ • P₂ + Q₀))` on Bitcoin `secp256k1`. -/
def secpMuSig2XLsb (c₁ c₂ : ZMod Secp256k1.n) (Q₀ : Secp256k1.affCurve.Point)
    (P₁ P₂ : Secp256k1.affCurve.Point) : Bool :=
  decide ((RhoFloor.Frontier.Track22.affPointX (c₁.val • P₁ + c₂.val • P₂ + Q₀)).val % 2 = 1)

/-- Public-key BIP-32 `xpub` derivation on literal `NIST P-521`: `(P₀, t) ↦ y_parity / LSB(x)(P₀ + t • p521_G)`. -/
def p521Bip32XpubYParity (P₀ : RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point)
    (t : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n) : Bool :=
  decide ((RhoFloor.Frontier.Track21.affPointY
    (P₀ + t.val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G)).val % 2 = 1)

def p521Bip32XpubXLsb (P₀ : RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point)
    (t : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n) : Bool :=
  decide ((RhoFloor.Frontier.Track21.affPointX
    (P₀ + t.val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G)).val % 2 = 1)

/-- Fixed-coefficient MuSig2 / FROST / Schnorr-adaptor public-key aggregation on literal `NIST P-521`. -/
def p521MuSig2YParity (c₁ c₂ : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)
    (Q₀ P₁ P₂ : RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point) : Bool :=
  decide ((RhoFloor.Frontier.Track21.affPointY (c₁.val • P₁ + c₂.val • P₂ + Q₀)).val % 2 = 1)

def p521MuSig2XLsb (c₁ c₂ : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n)
    (Q₀ P₁ P₂ : RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point) : Bool :=
  decide ((RhoFloor.Frontier.Track21.affPointX (c₁.val • P₁ + c₂.val • P₂ + Q₀)).val % 2 = 1)

/-- Explicit 255-bit public-key subset of `Secp256k1.affCurve.Point` (bijective to `Cube 255` via
`u ↦ (cubeToZMod n 255 u).val • G`, for transporting `THR_W ∘ RealLTF`, `MAJ`, and `THR_s ∘ THR`
onto literal public-key inputs!). -/
def SecpPubKey255 : Type :=
  {P : Secp256k1.affCurve.Point //
    ∃ u : Cube 255, P = (RhoFloor.Frontier.Track22.cubeToZMod Secp256k1.n 255 u).val • Secp256k1.G}

/-- Explicit 520-bit public-key subset of `NIST P-521` (`p521_affCurve.Point`). -/
def P521PubKey520 : Type :=
  {P : RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point //
    ∃ u : Cube 520, P = (RhoFloor.Frontier.Track22.cubeToZMod
      RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n 520 u).val • RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G}

/-- Helper: affine scalar re-indexing equivalence `P ↦ c * e.symm P + q` on any cofactor-1 prime-order group. -/
private noncomputable def cofactorOneAffineEquiv
    {n : ℕ} [Fact n.Prime] {A : Type*} [AddCommGroup A]
    (e : ZMod n ≃+ A) {c : ZMod n} (hc : c ≠ 0) (q : ZMod n) : A ≃ ZMod n :=
  e.symm.toEquiv.trans ((Equiv.mulLeft₀ c hc).trans (Equiv.addRight q))

/-- Polymorphic public-key BIP-32 `xpub` transport on any cofactor-1 prime-order curve:
keeps `p, n, w, a, b, G` abstract so the kernel NEVER unfolds 256-bit / 521-bit curves! -/
private theorem cofactor_one_bip32_xpub_transport
    {p n w sr_full sr_cube W_thr W_maj s_thr : ℕ}
    [Fact p.Prime] [Fact n.Prime]
    (hp5 : 5 ≤ p) (hwn : 2 ^ w ≤ n)
    {a b : ZMod p} (hΔ : (RhoFloor.Frontier.Track21.shortWeierstrass a b).Δ ≠ 0)
    (G : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point)
    (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (bit : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point → Bool)
    (hBase_sr_full : 2 ^ sr_full < signRank (boolSignMatrix (fun x y : ZMod n => bit ((x + y).val • G))))
    (hBase_upp_full : ∀ P : UPPProtocol (ZMod n) (ZMod n),
      P.Computes (fun x y : ZMod n => bit ((x + y).val • G)) → sr_full + 1 ≤ P.depth)
    (hBase_sr_cube : 2 ^ sr_cube < signRank (boolSignMatrix
      (fun u v : Cube w => bit ((RhoFloor.Frontier.Track22.cubeToZMod n w u +
        RhoFloor.Frontier.Track22.cubeToZMod n w v).val • G))))
    (hBase_upp_cube : ∀ P : UPPProtocol (Cube w) (Cube w),
      P.Computes (fun u v : Cube w => bit ((RhoFloor.Frontier.Track22.cubeToZMod n w u +
        RhoFloor.Frontier.Track22.cubeToZMod n w v).val • G)) → sr_cube + 1 ≤ P.depth)
    (hBase_thr : ∀ {s : ℕ} (C : ThrOfLTF s (Cube w) (Cube w)),
      (∀ u v, C.eval u v = bit ((RhoFloor.Frontier.Track22.cubeToZMod n w u +
        RhoFloor.Frontier.Track22.cubeToZMod n w v).val • G)) → W_thr < C.weightSum)
    (hBase_maj : ∀ {s : ℕ} (C : MajOfLTF s (Cube w) (Cube w)),
      (∀ u v, C.eval u v = bit ((RhoFloor.Frontier.Track22.cubeToZMod n w u +
        RhoFloor.Frontier.Track22.cubeToZMod n w v).val • G)) → W_maj < s)
    (hBase_real : ∀ {s : ℕ} (C : RealThrOfLTF s (Cube w) (Cube w)),
      (∀ u v, C.eval u v = bit ((RhoFloor.Frontier.Track22.cubeToZMod n w u +
        RhoFloor.Frontier.Track22.cubeToZMod n w v).val • G)) → s_thr ≤ s) :
    let PubSub := {P : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point //
      ∃ u : Cube w, P = (RhoFloor.Frontier.Track22.cubeToZMod n w u).val • G}
    let fFull : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point → ZMod n → Bool :=
      fun P₀ t => bit (P₀ + t.val • G)
    let fSub : PubSub → Cube w → Bool :=
      fun P₀ v => bit (P₀.1 + (RhoFloor.Frontier.Track22.cubeToZMod n w v).val • G)
    (2 ^ sr_full < signRank (boolSignMatrix fFull)) ∧
    (∀ P : UPPProtocol (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point (ZMod n),
      P.Computes fFull → sr_full + 1 ≤ P.depth) ∧
    (2 ^ sr_cube < signRank (boolSignMatrix fSub)) ∧
    (∀ P : UPPProtocol PubSub (Cube w), P.Computes fSub → sr_cube + 1 ≤ P.depth) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s PubSub (Cube w)), (∀ P₀ v, C.eval P₀ v = fSub P₀ v) → W_thr < C.weightSum) ∧
    (∀ {s : ℕ} (C : MajOfLTF s PubSub (Cube w)), (∀ P₀ v, C.eval P₀ v = fSub P₀ v) → W_maj < s) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s PubSub (Cube w)), (∀ P₀ v, C.eval P₀ v = fSub P₀ v) → s_thr ≤ s) := by
  intro PubSub fFull fSub
  obtain ⟨e, he_val, _⟩ := RhoFloor.Frontier.Track21.shortWeierstrass_cofactor_one_addEquiv
    hp5 a b hΔ G hG_ne hnG hle hsq
  let ι : Cube w → (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point :=
    fun u => (RhoFloor.Frontier.Track22.cubeToZMod n w u).val • G
  have hι_inj : Function.Injective ι := by
    intro u v h
    have h1 : e (RhoFloor.Frontier.Track22.cubeToZMod n w u) =
        e (RhoFloor.Frontier.Track22.cubeToZMod n w v) := by
      rw [he_val, he_val]; exact h
    exact RhoFloor.Frontier.Track22.cubeToZMod_injective hwn (e.injective h1)
  let eSub : PubSub ≃ Cube w :=
    (Equiv.ofBijective (fun u : Cube w => (⟨ι u, ⟨u, rfl⟩⟩ : PubSub))
      ⟨fun u v h => hι_inj (congrArg Subtype.val h), fun ⟨P, u, hu⟩ => ⟨u, Subtype.ext hu.symm⟩⟩).symm
  have heSub_val : ∀ P₀ : PubSub, P₀.1 = ι (eSub P₀) := fun P₀ =>
    (congrArg Subtype.val (eSub.symm_apply_apply P₀)).symm
  have hfull_eq : fFull = fun P₀ t => bit ((e.symm P₀ + t).val • G) := by
    funext P₀ t; dsimp only [fFull]
    have hpt : P₀ + t.val • G = (e.symm P₀ + t).val • G := by
      rw [← he_val (e.symm P₀ + t), map_add, e.apply_symm_apply, he_val t]
    rw [hpt]
  have hsub_eq : fSub = fun P₀ v => bit ((RhoFloor.Frontier.Track22.cubeToZMod n w (eSub P₀) +
      RhoFloor.Frontier.Track22.cubeToZMod n w v).val • G) := by
    funext P₀ v; dsimp only [fSub]
    rw [heSub_val P₀]
    have hpt : ι (eSub P₀) + (RhoFloor.Frontier.Track22.cubeToZMod n w v).val • G =
        (RhoFloor.Frontier.Track22.cubeToZMod n w (eSub P₀) +
          RhoFloor.Frontier.Track22.cubeToZMod n w v).val • G := by
      dsimp only [ι]
      rw [← he_val, ← he_val, ← map_add, he_val]
    rw [hpt]
  have tF := bijection_transport_floors (fun x y : ZMod n => bit ((x + y).val • G))
    e.symm.toEquiv (Equiv.refl _)
  have tS := bijection_transport_floors
    (fun u v : Cube w => bit ((RhoFloor.Frontier.Track22.cubeToZMod n w u +
      RhoFloor.Frontier.Track22.cubeToZMod n w v).val • G))
    eSub (Equiv.refl _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfull_eq]; exact tF.1.symm ▸ hBase_sr_full
  · rw [hfull_eq]; exact tF.2.1 (sr_full + 1) hBase_upp_full
  · rw [hsub_eq]; exact tS.1.symm ▸ hBase_sr_cube
  · rw [hsub_eq]; exact tS.2.1 (sr_cube + 1) hBase_upp_cube
  · rw [hsub_eq]; exact tS.2.2.1 W_thr hBase_thr
  · rw [hsub_eq]; exact tS.2.2.2.1 W_maj hBase_maj
  · rw [hsub_eq]; exact tS.2.2.2.2 s_thr hBase_real

/-- Polymorphic public-key MuSig2 / FROST / Schnorr-adaptor transport on any cofactor-1 prime-order curve:
keeps `p, n, w, a, b, G` abstract so the kernel NEVER unfolds 256-bit / 521-bit curves! -/
private theorem cofactor_one_musig2_transport
    {p n w sr_full sr_cube W_thr W_maj s_thr : ℕ}
    [Fact p.Prime] [Fact n.Prime]
    (hp5 : 5 ≤ p) (hwn : 2 ^ w ≤ n)
    {a b : ZMod p} (hΔ : (RhoFloor.Frontier.Track21.shortWeierstrass a b).Δ ≠ 0)
    (G : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point)
    (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (bit : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point → Bool)
    {c₁ c₂ : ZMod n} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (Q₀ : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point)
    (hBase_sr_full : 2 ^ sr_full < signRank (boolSignMatrix (fun x y : ZMod n => bit ((x + y).val • G))))
    (hBase_upp_full : ∀ P : UPPProtocol (ZMod n) (ZMod n),
      P.Computes (fun x y : ZMod n => bit ((x + y).val • G)) → sr_full + 1 ≤ P.depth)
    (hBase_sr_cube : 2 ^ sr_cube < signRank (boolSignMatrix
      (fun u v : Cube w => bit ((RhoFloor.Frontier.Track22.cubeToZMod n w u +
        RhoFloor.Frontier.Track22.cubeToZMod n w v).val • G))))
    (hBase_upp_cube : ∀ P : UPPProtocol (Cube w) (Cube w),
      P.Computes (fun u v : Cube w => bit ((RhoFloor.Frontier.Track22.cubeToZMod n w u +
        RhoFloor.Frontier.Track22.cubeToZMod n w v).val • G)) → sr_cube + 1 ≤ P.depth)
    (hBase_thr : ∀ {s : ℕ} (C : ThrOfLTF s (Cube w) (Cube w)),
      (∀ u v, C.eval u v = bit ((RhoFloor.Frontier.Track22.cubeToZMod n w u +
        RhoFloor.Frontier.Track22.cubeToZMod n w v).val • G)) → W_thr < C.weightSum)
    (hBase_maj : ∀ {s : ℕ} (C : MajOfLTF s (Cube w) (Cube w)),
      (∀ u v, C.eval u v = bit ((RhoFloor.Frontier.Track22.cubeToZMod n w u +
        RhoFloor.Frontier.Track22.cubeToZMod n w v).val • G)) → W_maj < s)
    (hBase_real : ∀ {s : ℕ} (C : RealThrOfLTF s (Cube w) (Cube w)),
      (∀ u v, C.eval u v = bit ((RhoFloor.Frontier.Track22.cubeToZMod n w u +
        RhoFloor.Frontier.Track22.cubeToZMod n w v).val • G)) → s_thr ≤ s) :
    let S₁ := {P₁ : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point //
      ∃ u : Cube w, c₁.val • P₁ + Q₀ = (RhoFloor.Frontier.Track22.cubeToZMod n w u).val • G}
    let S₂ := {P₂ : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point //
      ∃ v : Cube w, c₂.val • P₂ = (RhoFloor.Frontier.Track22.cubeToZMod n w v).val • G}
    let fFull : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point →
        (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point → Bool :=
      fun P₁ P₂ => bit (c₁.val • P₁ + c₂.val • P₂ + Q₀)
    let fSub : S₁ → S₂ → Bool := fun P₁ P₂ => bit (c₁.val • P₁.1 + c₂.val • P₂.1 + Q₀)
    (2 ^ sr_full < signRank (boolSignMatrix fFull)) ∧
    (∀ P : UPPProtocol (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point
        (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point,
      P.Computes fFull → sr_full + 1 ≤ P.depth) ∧
    (2 ^ sr_cube < signRank (boolSignMatrix fSub)) ∧
    (∀ P : UPPProtocol S₁ S₂, P.Computes fSub → sr_cube + 1 ≤ P.depth) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s S₁ S₂), (∀ P₁ P₂, C.eval P₁ P₂ = fSub P₁ P₂) → W_thr < C.weightSum) ∧
    (∀ {s : ℕ} (C : MajOfLTF s S₁ S₂), (∀ P₁ P₂, C.eval P₁ P₂ = fSub P₁ P₂) → W_maj < s) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s S₁ S₂), (∀ P₁ P₂, C.eval P₁ P₂ = fSub P₁ P₂) → s_thr ≤ s) := by
  intro S₁ S₂ fFull fSub
  obtain ⟨e, he_val, _⟩ := RhoFloor.Frontier.Track21.shortWeierstrass_cofactor_one_addEquiv
    hp5 a b hΔ G hG_ne hnG hle hsq
  have hnsmul : ∀ (c : ZMod n) (P : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point),
      c.val • P = e (c * e.symm P) := fun c P => by
    have h1 : c.val • (e.symm P) = c * e.symm P := by rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
    conv_lhs => rw [← e.apply_symm_apply P]
    rw [← map_nsmul, h1]
  let e₁ := cofactorOneAffineEquiv e hc₁ (e.symm Q₀)
  let e₂ := cofactorOneAffineEquiv e hc₂ 0
  have he₁_eq : ∀ P₁ : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point,
      e (e₁ P₁) = c₁.val • P₁ + Q₀ := fun P₁ => by
    rw [hnsmul c₁ P₁, ← e.apply_symm_apply Q₀, ← map_add]; rfl
  have he₂_eq : ∀ P₂ : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point,
      e (e₂ P₂) = c₂.val • P₂ := fun P₂ => by
    rw [hnsmul c₂ P₂]; congr 1; simp [e₂, cofactorOneAffineEquiv]
  have hpt_eq : ∀ P₁ P₂ : (RhoFloor.Frontier.Track21.shortWeierstrass a b).toAffine.Point,
      c₁.val • P₁ + c₂.val • P₂ + Q₀ = (e₁ P₁ + e₂ P₂).val • G := fun P₁ P₂ => by
    rw [← he_val (e₁ P₁ + e₂ P₂), map_add, he₁_eq P₁, he₂_eq P₂]; abel
  have hcube_inj := RhoFloor.Frontier.Track22.cubeToZMod_injective (n := n) (w := w) hwn
  let fwd₁ : Cube w → S₁ := fun u =>
    ⟨e₁.symm (RhoFloor.Frontier.Track22.cubeToZMod n w u),
      ⟨u, by rw [← he₁_eq, e₁.apply_symm_apply, he_val]⟩⟩
  let fwd₂ : Cube w → S₂ := fun v =>
    ⟨e₂.symm (RhoFloor.Frontier.Track22.cubeToZMod n w v),
      ⟨v, by rw [← he₂_eq, e₂.apply_symm_apply, he_val]⟩⟩
  let eS₁ : S₁ ≃ Cube w :=
    (Equiv.ofBijective fwd₁
      ⟨fun u v h => hcube_inj (e₁.symm.injective (congrArg Subtype.val h)),
       fun ⟨P₁, u, hu⟩ => ⟨u, Subtype.ext (by
         apply e₁.injective; rw [e₁.apply_symm_apply]
         exact e.injective (by rw [he₁_eq, hu, ← he_val]))⟩⟩).symm
  let eS₂ : S₂ ≃ Cube w :=
    (Equiv.ofBijective fwd₂
      ⟨fun u v h => hcube_inj (e₂.symm.injective (congrArg Subtype.val h)),
       fun ⟨P₂, v, hv⟩ => ⟨v, Subtype.ext (by
         apply e₂.injective; rw [e₂.apply_symm_apply]
         exact e.injective (by rw [he₂_eq, hv, ← he_val]))⟩⟩).symm
  have heS₁_val : ∀ P₁ : S₁, e₁ P₁.1 = RhoFloor.Frontier.Track22.cubeToZMod n w (eS₁ P₁) := fun P₁ => by
    have h := congrArg (fun q : S₁ => e₁ q.1) (eS₁.symm_apply_apply P₁)
    change e₁ (e₁.symm (RhoFloor.Frontier.Track22.cubeToZMod n w (eS₁ P₁))) = e₁ P₁.1 at h
    rw [e₁.apply_symm_apply] at h; exact h.symm
  have heS₂_val : ∀ P₂ : S₂, e₂ P₂.1 = RhoFloor.Frontier.Track22.cubeToZMod n w (eS₂ P₂) := fun P₂ => by
    have h := congrArg (fun q : S₂ => e₂ q.1) (eS₂.symm_apply_apply P₂)
    change e₂ (e₂.symm (RhoFloor.Frontier.Track22.cubeToZMod n w (eS₂ P₂))) = e₂ P₂.1 at h
    rw [e₂.apply_symm_apply] at h; exact h.symm
  have hfull_eq : fFull = fun P₁ P₂ => bit ((e₁ P₁ + e₂ P₂).val • G) := by
    funext P₁ P₂; dsimp only [fFull]; rw [hpt_eq P₁ P₂]
  have hsub_eq : fSub = fun P₁ P₂ => bit ((RhoFloor.Frontier.Track22.cubeToZMod n w (eS₁ P₁) +
      RhoFloor.Frontier.Track22.cubeToZMod n w (eS₂ P₂)).val • G) := by
    funext P₁ P₂; dsimp only [fSub]; rw [hpt_eq P₁.1 P₂.1, heS₁_val P₁, heS₂_val P₂]
  have tF := bijection_transport_floors (fun x y : ZMod n => bit ((x + y).val • G)) e₁ e₂
  have tS := bijection_transport_floors
    (fun u v : Cube w => bit ((RhoFloor.Frontier.Track22.cubeToZMod n w u +
      RhoFloor.Frontier.Track22.cubeToZMod n w v).val • G))
    eS₁ eS₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfull_eq]; exact tF.1.symm ▸ hBase_sr_full
  · rw [hfull_eq]; exact tF.2.1 (sr_full + 1) hBase_upp_full
  · rw [hsub_eq]; exact tS.1.symm ▸ hBase_sr_cube
  · rw [hsub_eq]; exact tS.2.1 (sr_cube + 1) hBase_upp_cube
  · rw [hsub_eq]; exact tS.2.2.1 W_thr hBase_thr
  · rw [hsub_eq]; exact tS.2.2.2.1 W_maj hBase_maj
  · rw [hsub_eq]; exact tS.2.2.2.2 s_thr hBase_real

/-- `[BREAKTHROUGH — FRONT C1]` **100% Unconditional Zero-Hypothesis Public-Key BIP-32 `xpub`
Derivation Floors on Bitcoin `secp256k1` (`(P₀, t) ↦ y_parity(P₀ + t • G)` and `LSB(x(P₀ + t • G))`):**
Alice receives the literal public key `P₀ ∈ Secp256k1.affCurve.Point` (NOT the secret scalar!) and
Bob receives the tweak `t ∈ ZMod n` (or `Cube 255`). ZERO hypotheses (`E1` discharged unconditionally
via Track 21 + Track 22):
- **`y_parity(P₀ + t • G)`:** `2 ^ 124 < signRank`, `125 ≤ UPP` (full `E(𝔽_p) × ZMod n`);
  on `SecpPubKey255 × Cube 255`: `2 ^ 123 < signRank`, `124 ≤ UPP`, `2 ^ 117 < THR_W ∘ RealLTF`,
  `2 ^ 117 < MAJ_s ∘ RealLTF`, **`57 ≤ THR_s ∘ THR`**!
- **`LSB(x(P₀ + t • G))`:** `2 ^ 125 < signRank`, `126 ≤ UPP` (full `E(𝔽_p) × ZMod n`);
  on `SecpPubKey255 × Cube 255`: `2 ^ 124 < signRank`, `125 ≤ UPP`, `2 ^ 117 < THR_W ∘ RealLTF`,
  `2 ^ 117 < MAJ_s ∘ RealLTF`, **`57 ≤ THR_s ∘ THR`**! -/
theorem secp256k1_bip32_xpub_unconditional_floors :
    -- BIP-340 `y_parity(P₀ + t • G)`
    ((2 ^ 124 < signRank (boolSignMatrix secpBip32XpubYParity)) ∧
     (∀ P : UPPProtocol Secp256k1.affCurve.Point (ZMod Secp256k1.n),
       P.Computes secpBip32XpubYParity → 125 ≤ P.depth) ∧
     (2 ^ 123 < signRank (boolSignMatrix
       (fun (P₀ : SecpPubKey255) (v : Cube 255) =>
         secpBip32XpubYParity P₀.1 (RhoFloor.Frontier.Track22.cubeToZMod Secp256k1.n 255 v)))) ∧
     (∀ P : UPPProtocol SecpPubKey255 (Cube 255),
       P.Computes (fun P₀ v => secpBip32XpubYParity P₀.1 (RhoFloor.Frontier.Track22.cubeToZMod Secp256k1.n 255 v)) →
       124 ≤ P.depth) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s SecpPubKey255 (Cube 255)),
       (∀ P₀ v, C.eval P₀ v = secpBip32XpubYParity P₀.1 (RhoFloor.Frontier.Track22.cubeToZMod Secp256k1.n 255 v)) →
       2 ^ 117 < C.weightSum) ∧
     (∀ {s : ℕ} (C : MajOfLTF s SecpPubKey255 (Cube 255)),
       (∀ P₀ v, C.eval P₀ v = secpBip32XpubYParity P₀.1 (RhoFloor.Frontier.Track22.cubeToZMod Secp256k1.n 255 v)) →
       2 ^ 117 < s) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s SecpPubKey255 (Cube 255)),
       (∀ P₀ v, C.eval P₀ v = secpBip32XpubYParity P₀.1 (RhoFloor.Frontier.Track22.cubeToZMod Secp256k1.n 255 v)) →
       57 ≤ s)) ∧
    -- `LSB(x(P₀ + t • G))`
    ((2 ^ 125 < signRank (boolSignMatrix secpBip32XpubXLsb)) ∧
     (∀ P : UPPProtocol Secp256k1.affCurve.Point (ZMod Secp256k1.n),
       P.Computes secpBip32XpubXLsb → 126 ≤ P.depth) ∧
     (2 ^ 124 < signRank (boolSignMatrix
       (fun (P₀ : SecpPubKey255) (v : Cube 255) =>
         secpBip32XpubXLsb P₀.1 (RhoFloor.Frontier.Track22.cubeToZMod Secp256k1.n 255 v)))) ∧
     (∀ P : UPPProtocol SecpPubKey255 (Cube 255),
       P.Computes (fun P₀ v => secpBip32XpubXLsb P₀.1 (RhoFloor.Frontier.Track22.cubeToZMod Secp256k1.n 255 v)) →
       125 ≤ P.depth) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s SecpPubKey255 (Cube 255)),
       (∀ P₀ v, C.eval P₀ v = secpBip32XpubXLsb P₀.1 (RhoFloor.Frontier.Track22.cubeToZMod Secp256k1.n 255 v)) →
       2 ^ 117 < C.weightSum) ∧
     (∀ {s : ℕ} (C : MajOfLTF s SecpPubKey255 (Cube 255)),
       (∀ P₀ v, C.eval P₀ v = secpBip32XpubXLsb P₀.1 (RhoFloor.Frontier.Track22.cubeToZMod Secp256k1.n 255 v)) →
       2 ^ 117 < s) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s SecpPubKey255 (Cube 255)),
       (∀ P₀ v, C.eval P₀ v = secpBip32XpubXLsb P₀.1 (RhoFloor.Frontier.Track22.cubeToZMod Secp256k1.n 255 v)) →
       57 ≤ s)) := by
  have hY := RhoFloor.Frontier.Track22.secp256k1_taproot_yParity_E1_floors secp256k1_hasLangSheafE1_unconditional
  have hX := RhoFloor.Frontier.Track22.secp256k1_taproot_xLsb_E1_floors secp256k1_hasLangSheafE1_unconditional
  refine ⟨?_, ?_⟩
  · exact cofactor_one_bip32_xpub_transport (p := Secp256k1.p) (n := Secp256k1.n) (w := 255)
      (sr_full := 124) (sr_cube := 123) (W_thr := 2 ^ 117) (W_maj := 2 ^ 117) (s_thr := 57)
      (by decide) Secp256k1.n_bit_bounds.1 (a := 0) (b := 7)
      Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
      (by decide) (by decide)
      (fun P => decide ((RhoFloor.Frontier.Track22.affPointY P).val % 2 = 1))
      hY.1 hY.2.1 hY.2.2.1 hY.2.2.2.1 hY.2.2.2.2.1 hY.2.2.2.2.2.1 hY.2.2.2.2.2.2.2
  · exact cofactor_one_bip32_xpub_transport (p := Secp256k1.p) (n := Secp256k1.n) (w := 255)
      (sr_full := 125) (sr_cube := 124) (W_thr := 2 ^ 117) (W_maj := 2 ^ 117) (s_thr := 57)
      (by decide) Secp256k1.n_bit_bounds.1 (a := 0) (b := 7)
      Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
      (by decide) (by decide)
      (fun P => decide ((RhoFloor.Frontier.Track22.affPointX P).val % 2 = 1))
      hX.1 hX.2.1 hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2.1 hX.2.2.2.2.2.1 hX.2.2.2.2.2.2.2

/-- `[BREAKTHROUGH — FRONT C2]` **100% Unconditional Zero-Hypothesis MuSig2 (BIP-327) / FROST /
Schnorr Adaptor Public-Key Aggregation Floors on Bitcoin `secp256k1`:**
For ANY nonzero fixed aggregation coefficients `c₁, c₂ : ZMod Secp256k1.n` (`c₁ ≠ 0`, `c₂ ≠ 0`)
and ANY fixed offset point `Q₀ : Secp256k1.affCurve.Point`:
predicting BIP-340 `y_parity(c₁ • P₁ + c₂ • P₂ + Q₀)` or `LSB(x(c₁ • P₁ + c₂ • P₂ + Q₀))` from
public-key inputs `(P₁, P₂)` obeys verbatim:
- **`y_parity`:** `2 ^ 124 < signRank`, `125 ≤ UPP` (full `E × E`); `2 ^ 123 < signRank`, `124 ≤ UPP`,
  `2 ^ 117 < THR_W ∘ RealLTF`, `2 ^ 117 < MAJ_s ∘ RealLTF`, **`57 ≤ THR_s ∘ THR`** (on `2^255 × 2^255` public-key subsets);
- **`LSB(x)`:** `2 ^ 125 < signRank`, `126 ≤ UPP` (full `E × E`); `2 ^ 124 < signRank`, `125 ≤ UPP`,
  `2 ^ 117 < THR_W ∘ RealLTF`, `2 ^ 117 < MAJ_s ∘ RealLTF`, **`57 ≤ THR_s ∘ THR`**! -/
theorem secp256k1_musig2_frost_adaptor_floors
    {c₁ c₂ : ZMod Secp256k1.n} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (Q₀ : Secp256k1.affCurve.Point) :
    let S₁ := {P₁ : Secp256k1.affCurve.Point //
      ∃ u : Cube 255, c₁.val • P₁ + Q₀ = (RhoFloor.Frontier.Track22.cubeToZMod Secp256k1.n 255 u).val • Secp256k1.G}
    let S₂ := {P₂ : Secp256k1.affCurve.Point //
      ∃ v : Cube 255, c₂.val • P₂ = (RhoFloor.Frontier.Track22.cubeToZMod Secp256k1.n 255 v).val • Secp256k1.G}
    -- BIP-340 `y_parity(c₁ • P₁ + c₂ • P₂ + Q₀)`
    ((2 ^ 124 < signRank (boolSignMatrix (secpMuSig2YParity c₁ c₂ Q₀))) ∧
     (∀ P : UPPProtocol Secp256k1.affCurve.Point Secp256k1.affCurve.Point,
       P.Computes (secpMuSig2YParity c₁ c₂ Q₀) → 125 ≤ P.depth) ∧
     (2 ^ 123 < signRank (boolSignMatrix (fun (P₁ : S₁) (P₂ : S₂) => secpMuSig2YParity c₁ c₂ Q₀ P₁.1 P₂.1))) ∧
     (∀ P : UPPProtocol S₁ S₂,
       P.Computes (fun P₁ P₂ => secpMuSig2YParity c₁ c₂ Q₀ P₁.1 P₂.1) → 124 ≤ P.depth) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s S₁ S₂),
       (∀ P₁ P₂, C.eval P₁ P₂ = secpMuSig2YParity c₁ c₂ Q₀ P₁.1 P₂.1) → 2 ^ 117 < C.weightSum) ∧
     (∀ {s : ℕ} (C : MajOfLTF s S₁ S₂),
       (∀ P₁ P₂, C.eval P₁ P₂ = secpMuSig2YParity c₁ c₂ Q₀ P₁.1 P₂.1) → 2 ^ 117 < s) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s S₁ S₂),
       (∀ P₁ P₂, C.eval P₁ P₂ = secpMuSig2YParity c₁ c₂ Q₀ P₁.1 P₂.1) → 57 ≤ s)) ∧
    -- `LSB(x(c₁ • P₁ + c₂ • P₂ + Q₀))`
    ((2 ^ 125 < signRank (boolSignMatrix (secpMuSig2XLsb c₁ c₂ Q₀))) ∧
     (∀ P : UPPProtocol Secp256k1.affCurve.Point Secp256k1.affCurve.Point,
       P.Computes (secpMuSig2XLsb c₁ c₂ Q₀) → 126 ≤ P.depth) ∧
     (2 ^ 124 < signRank (boolSignMatrix (fun (P₁ : S₁) (P₂ : S₂) => secpMuSig2XLsb c₁ c₂ Q₀ P₁.1 P₂.1))) ∧
     (∀ P : UPPProtocol S₁ S₂,
       P.Computes (fun P₁ P₂ => secpMuSig2XLsb c₁ c₂ Q₀ P₁.1 P₂.1) → 125 ≤ P.depth) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s S₁ S₂),
       (∀ P₁ P₂, C.eval P₁ P₂ = secpMuSig2XLsb c₁ c₂ Q₀ P₁.1 P₂.1) → 2 ^ 117 < C.weightSum) ∧
     (∀ {s : ℕ} (C : MajOfLTF s S₁ S₂),
       (∀ P₁ P₂, C.eval P₁ P₂ = secpMuSig2XLsb c₁ c₂ Q₀ P₁.1 P₂.1) → 2 ^ 117 < s) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s S₁ S₂),
       (∀ P₁ P₂, C.eval P₁ P₂ = secpMuSig2XLsb c₁ c₂ Q₀ P₁.1 P₂.1) → 57 ≤ s)) := by
  have hY := RhoFloor.Frontier.Track22.secp256k1_taproot_yParity_E1_floors secp256k1_hasLangSheafE1_unconditional
  have hX := RhoFloor.Frontier.Track22.secp256k1_taproot_xLsb_E1_floors secp256k1_hasLangSheafE1_unconditional
  refine ⟨?_, ?_⟩
  · exact cofactor_one_musig2_transport (p := Secp256k1.p) (n := Secp256k1.n) (w := 255)
      (sr_full := 124) (sr_cube := 123) (W_thr := 2 ^ 117) (W_maj := 2 ^ 117) (s_thr := 57)
      (by decide) Secp256k1.n_bit_bounds.1 (a := 0) (b := 7)
      Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
      (by decide) (by decide)
      (fun P => decide ((RhoFloor.Frontier.Track22.affPointY P).val % 2 = 1))
      hc₁ hc₂ Q₀ hY.1 hY.2.1 hY.2.2.1 hY.2.2.2.1 hY.2.2.2.2.1 hY.2.2.2.2.2.1 hY.2.2.2.2.2.2.2
  · exact cofactor_one_musig2_transport (p := Secp256k1.p) (n := Secp256k1.n) (w := 255)
      (sr_full := 125) (sr_cube := 124) (W_thr := 2 ^ 117) (W_maj := 2 ^ 117) (s_thr := 57)
      (by decide) Secp256k1.n_bit_bounds.1 (a := 0) (b := 7)
      Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
      (by decide) (by decide)
      (fun P => decide ((RhoFloor.Frontier.Track22.affPointX P).val % 2 = 1))
      hc₁ hc₂ Q₀ hX.1 hX.2.1 hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2.1 hX.2.2.2.2.2.1 hX.2.2.2.2.2.2.2

/-- `[COROLLARY — FRONT C2b]` **Schnorr Adaptor Signature / Lightning PTLC Nonce-Tweak Specialization
(`R' = R + T` on Bitcoin `secp256k1`, `c₁ = c₂ = 1, Q₀ = 0`, ZERO Hypotheses!):** -/
theorem secp256k1_schnorr_adaptor_floors :
    let fY : Secp256k1.affCurve.Point → Secp256k1.affCurve.Point → Bool :=
      fun R T => decide ((RhoFloor.Frontier.Track22.affPointY (R + T)).val % 2 = 1)
    let fX : Secp256k1.affCurve.Point → Secp256k1.affCurve.Point → Bool :=
      fun R T => decide ((RhoFloor.Frontier.Track22.affPointX (R + T)).val % 2 = 1)
    (2 ^ 124 < signRank (boolSignMatrix fY)) ∧
    (∀ P : UPPProtocol Secp256k1.affCurve.Point Secp256k1.affCurve.Point, P.Computes fY → 125 ≤ P.depth) ∧
    (2 ^ 125 < signRank (boolSignMatrix fX)) ∧
    (∀ P : UPPProtocol Secp256k1.affCurve.Point Secp256k1.affCurve.Point, P.Computes fX → 126 ≤ P.depth) := by
  have h1_ne : (1 : ZMod Secp256k1.n) ≠ 0 := one_ne_zero
  have h1_val : (1 : ZMod Secp256k1.n).val = 1 := ZMod.val_one Secp256k1.n
  have hM := secp256k1_musig2_frost_adaptor_floors h1_ne h1_ne (0 : Secp256k1.affCurve.Point)
  have hY_eq : secpMuSig2YParity 1 1 0 =
      fun R T => decide ((RhoFloor.Frontier.Track22.affPointY (R + T)).val % 2 = 1) := by
    funext R T; unfold secpMuSig2YParity; rw [h1_val, one_nsmul, one_nsmul, add_zero]
  have hX_eq : secpMuSig2XLsb 1 1 0 =
      fun R T => decide ((RhoFloor.Frontier.Track22.affPointX (R + T)).val % 2 = 1) := by
    funext R T; unfold secpMuSig2XLsb; rw [h1_val, one_nsmul, one_nsmul, add_zero]
  rw [hY_eq] at hM; rw [hX_eq] at hM
  exact ⟨hM.1.1, hM.1.2.1, hM.2.1, hM.2.2.1⟩

/-- `[BREAKTHROUGH — FRONT C3]` **100% Unconditional Zero-Hypothesis Public-Key BIP-32 `xpub` AND
MuSig2 / FROST / Adaptor Floors on Literal `NIST P-521` (`p521_affCurve.Point`, including `∞`
totalized to `0` under coordinate projections; ZERO Hypotheses!):**
- Public-key BIP-32 `xpub` `(P₀, t) ↦ y_parity / LSB(x)(P₀ + t • p521_G)`:
  `2 ^ 257 < signRank`, `258 ≤ UPP` (full `E × ZMod n`); `2 ^ 256 < signRank`,
  `2 ^ 248 < THR_W ∘ RealLTF` + **`102 ≤ THR_s ∘ THR`** (`y_parity`), and
  `9 * 2 ^ 246 < THR_W ∘ RealLTF` + **`103 ≤ THR_s ∘ THR`** (`LSB(x)`) on `P521PubKey520 × Cube 520`!
- Fixed-coefficient MuSig2 / FROST / adaptor `(P₁, P₂) ↦ c₁ • P₁ + c₂ • P₂ + Q₀` (`∀ c₁ ≠ 0, c₂ ≠ 0, Q₀`):
  exports full-domain `2 ^ 257 < signRank`, `258 ≤ UPP` (on `E × E`) for BOTH `y_parity` and `LSB(x)`! -/
theorem p521_bip32_xpub_and_musig2_unconditional_floors :
    -- 1. Public-Key BIP-32 `xpub` `y_parity`
    ((2 ^ 257 < signRank (boolSignMatrix p521Bip32XpubYParity)) ∧
     (∀ P : UPPProtocol RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point
         (ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n),
       P.Computes p521Bip32XpubYParity → 258 ≤ P.depth) ∧
     (2 ^ 256 < signRank (boolSignMatrix
       (fun (P₀ : P521PubKey520) (v : Cube 520) =>
         p521Bip32XpubYParity P₀.1
           (RhoFloor.Frontier.Track22.cubeToZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n 520 v)))) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s P521PubKey520 (Cube 520)),
       (∀ P₀ v, C.eval P₀ v = p521Bip32XpubYParity P₀.1
           (RhoFloor.Frontier.Track22.cubeToZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n 520 v)) →
       2 ^ 248 < C.weightSum) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s P521PubKey520 (Cube 520)),
       (∀ P₀ v, C.eval P₀ v = p521Bip32XpubYParity P₀.1
           (RhoFloor.Frontier.Track22.cubeToZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n 520 v)) →
       102 ≤ s)) ∧
    -- 2. Public-Key BIP-32 `xpub` `LSB(x)`
    ((2 ^ 257 < signRank (boolSignMatrix p521Bip32XpubXLsb)) ∧
     (∀ P : UPPProtocol RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point
         (ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n),
       P.Computes p521Bip32XpubXLsb → 258 ≤ P.depth) ∧
     (2 ^ 256 < signRank (boolSignMatrix
       (fun (P₀ : P521PubKey520) (v : Cube 520) =>
         p521Bip32XpubXLsb P₀.1
           (RhoFloor.Frontier.Track22.cubeToZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n 520 v)))) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s P521PubKey520 (Cube 520)),
       (∀ P₀ v, C.eval P₀ v = p521Bip32XpubXLsb P₀.1
           (RhoFloor.Frontier.Track22.cubeToZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n 520 v)) →
       9 * 2 ^ 246 < C.weightSum) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s P521PubKey520 (Cube 520)),
       (∀ P₀ v, C.eval P₀ v = p521Bip32XpubXLsb P₀.1
           (RhoFloor.Frontier.Track22.cubeToZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n 520 v)) →
       103 ≤ s)) ∧
    -- 3. Fixed-Coefficient MuSig2 / FROST / Adaptor Public-Key Aggregation (ALL `c₁ ≠ 0, c₂ ≠ 0, Q₀`)
    (∀ (c₁ c₂ : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n), c₁ ≠ 0 → c₂ ≠ 0 →
      ∀ (Q₀ : RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point),
        (2 ^ 257 < signRank (boolSignMatrix (p521MuSig2YParity c₁ c₂ Q₀))) ∧
        (∀ P : UPPProtocol RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point
            RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point,
          P.Computes (p521MuSig2YParity c₁ c₂ Q₀) → 258 ≤ P.depth) ∧
        (2 ^ 257 < signRank (boolSignMatrix (p521MuSig2XLsb c₁ c₂ Q₀))) ∧
        (∀ P : UPPProtocol RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point
            RhoFloor.BitcoinPQShrincsVsP521Floor.p521_affCurve.Point,
          P.Computes (p521MuSig2XLsb c₁ c₂ Q₀) → 258 ≤ P.depth)) := by
  obtain ⟨hY, hX⟩ := p521_taproot_unconditional_floors
  have hY_bip := cofactor_one_bip32_xpub_transport
    (p := RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
    (n := RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n) (w := 520)
    (sr_full := 257) (sr_cube := 256) (W_thr := 2 ^ 248) (W_maj := 2 ^ 248) (s_thr := 102)
    (by decide) (by decide)
    (a := (-3 : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p))
    (b := (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_b : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p))
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_curve_Δ_ne_zero
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G_ne_zero
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n_nsmul_G
    (by decide) (by decide)
    (fun P => decide ((RhoFloor.Frontier.Track21.affPointY P).val % 2 = 1))
    hY.1 hY.2.1 hY.2.2.1 hY.2.2.2.1 hY.2.2.2.2.1 hY.2.2.2.2.2.1 hY.2.2.2.2.2.2
  have hX_bip := cofactor_one_bip32_xpub_transport
    (p := RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
    (n := RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n) (w := 520)
    (sr_full := 257) (sr_cube := 256) (W_thr := 9 * 2 ^ 246) (W_maj := 9 * 2 ^ 246) (s_thr := 103)
    (by decide) (by decide)
    (a := (-3 : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p))
    (b := (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_b : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p))
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_curve_Δ_ne_zero
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G_ne_zero
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n_nsmul_G
    (by decide) (by decide)
    (fun P => decide ((RhoFloor.Frontier.Track21.affPointX P).val % 2 = 1))
    hX.1 hX.2.1 hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2.1 hX.2.2.2.2.2.1 hX.2.2.2.2.2.2
  refine ⟨⟨hY_bip.1, hY_bip.2.1, hY_bip.2.2.1, hY_bip.2.2.2.2.1, hY_bip.2.2.2.2.2.2⟩,
    ⟨hX_bip.1, hX_bip.2.1, hX_bip.2.2.1, hX_bip.2.2.2.2.1, hX_bip.2.2.2.2.2.2⟩, ?_⟩
  intro c₁ c₂ hc₁ hc₂ Q₀
  have hMY := cofactor_one_musig2_transport
    (p := RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
    (n := RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n) (w := 520)
    (sr_full := 257) (sr_cube := 256) (W_thr := 2 ^ 248) (W_maj := 2 ^ 248) (s_thr := 102)
    (by decide) (by decide)
    (a := (-3 : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p))
    (b := (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_b : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p))
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_curve_Δ_ne_zero
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G_ne_zero
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n_nsmul_G
    (by decide) (by decide)
    (fun P => decide ((RhoFloor.Frontier.Track21.affPointY P).val % 2 = 1))
    hc₁ hc₂ Q₀ hY.1 hY.2.1 hY.2.2.1 hY.2.2.2.1 hY.2.2.2.2.1 hY.2.2.2.2.2.1 hY.2.2.2.2.2.2
  have hMX := cofactor_one_musig2_transport
    (p := RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p)
    (n := RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n) (w := 520)
    (sr_full := 257) (sr_cube := 256) (W_thr := 9 * 2 ^ 246) (W_maj := 9 * 2 ^ 246) (s_thr := 103)
    (by decide) (by decide)
    (a := (-3 : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p))
    (b := (RhoFloor.BitcoinPQShrincsVsP521Floor.p521_b : ZMod RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p))
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_curve_Δ_ne_zero
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_G_ne_zero
    RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n_nsmul_G
    (by decide) (by decide)
    (fun P => decide ((RhoFloor.Frontier.Track21.affPointX P).val % 2 = 1))
    hc₁ hc₂ Q₀ hX.1 hX.2.1 hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2.1 hX.2.2.2.2.2.1 hX.2.2.2.2.2.2
  exact ⟨hMY.1, hMY.2.1, hMX.1, hMX.2.1⟩

end Section3FrontCPublicKeyBIP32MuSig2FROST

end RhoFloor.Frontier.Track27
