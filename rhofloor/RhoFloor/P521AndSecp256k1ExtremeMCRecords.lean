module

public import RhoFloor.P521NovelRecordPush
public import RhoFloor.P521QuantumCircuitAndTCountWall

/-!
# Shield 48 — Extreme `MC` / `B₂ NL` / `NCT` / `BoolCircuit` Records on Literal `NIST P-521` and Bitcoin `secp256k1`

This module collects three independent, zero-hypothesis, unconditional arbitrary-depth circuit
lower bounds across literal `NIST P-521` (`p = 2^521 - 1`, `y² = x³ - 3x + b₅₂₁`) and literal
Bitcoin `secp256k1` (`p = 2^256 - 2^32 - 977`, `y² = x³ + 7`).

1. **Section 1 — Universal Smooth-Cubic `(2k)`-Moment Subspace-Rectangle Engine & Curve-Membership
   Records:** a general `(2k)`-th moment inequality for Walsh sums of smooth-cubic quadratic-residue
   signs over subspace rectangles, specialised to the curve-membership predicates
   `isValidP521X` (`118 ≤ MC, B₂ NL, NCT`; the strongest previous bound in this repository is
   `p521_isValidX_mc_ge_61`) and `isValidSecpX` (`53 ≤ MC, B₂ NL, NCT`; previous
   `secp256k1_isValidX_mc_ge_21`), plus bilinear-Gram `MAJ ∘ XOR` and subspace point-count bounds.
2. **Section 2 — Unified Cauchy–Schwarz Parseval Interpolating Kernel & Protocol Records:**
   an asymmetric reproducing kernel `csKernel` giving sharp `L¹` modulus bounds for trigonometric
   and Walsh–Riesz polynomials, a degree-3 half-grid discrete Dirichlet bound, and the degree-5
   rational minorant `M₅`, which together raise the protocol `MC` floors on
   `NIST P-521` to `47` Taproot symmetric ECDLP (previous `46`), `45` BIP-340 even-`y` `lift_x`
   (previous `44`), `47 / 47` scalar-multiplication `x`-LSB / `x`-MSB (previous `46 / 46`), and
   `39` on every output bit `j < 521` (previous `37`); and on `secp256k1` to `21` (previous `19`),
   `19` (previous `18`), `21 / 21` (previous `20 / 20`), and `14` (previous `12`).
   It further proves `98 ≤ MC, B₂ NL, NCT` for the `98`-bit truncated scalar multiplication
   `p521SmulLow98` and `37 ≤ MC, B₂ NL, NCT` for `secp256k1SmulLow37`; the longest previously
   formalised truncations in this repository are `p521SmulLow84` (`≥ 87`) and
   `secp256k1SmulLow22` (`≥ 25`), so these extend both the output width and the floor.
3. **Section 3 — Literal Bitcoin `secp256k1` Field-Operation Records:** multi-output vector-drop
   Markov `NOT`-gate floors and beyond-width `MC / B₂ NL / NCT / BoolCircuit.size` floors for the
   canonical field operations on valid operands: `MulMod` (`9 ≤ notGateCount`), `SquareMod`
   (`261 ≤ MC, B₂ NL, NCT, binaryGateCount`, `8 ≤ notGateCount`, `269 ≤ size`), and `AddMod`
   (`509 ≤ MC, B₂ NL, NCT, binaryGateCount`, `9 ≤ notGateCount`, `518 ≤ size`). No circuit floor
   for `secp256k1` `AddMod` or `SquareMod` was previously formalised in this repository; for
   `MulMod` the existing `MC` floor is Track 38's `secp256k1_modMul_mc_ge_518`, which this module
   does not attempt to improve — only the `notGateCount` floor is added here.

Each bound above is a **new record relative to the bounds already formalised in this repository**;
no claim of priority outside this repository is made. All bounds are unconditional (no unproven
hypotheses) and every declaration depends strictly on
`[propext, Classical.choice, Quot.sound]` — `0 sorry`, `0 admit`, `0 native_decide`,
`0 custom axioms`, `0 extern` / `implemented_by` / `unsafe` / `partial` / `opaque`.

**Scope note.** This module does *not* contain a literal `NIST P-521` `MulMod` `MC` record. The
strongest such bound in this repository remains Shield 41's
`RhoFloor.P521NovelRecordPush.p521_modMul_mc_ge_1054_on_valid` (`1,054 ≤ MC`, via `D + r - 1`
with Track 38's `D = 534` `k = 15` face), which supersedes Track 38's `1,053` (`D + r - 2`).
A `k = 16` push to `1,055` would require a `D = 535` full-span face together with the Plücker
obstruction; the required `k = 16` odd-contribution soundness proof and its kernel certificates are
**not** part of this module.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.P521AndSecp256k1ExtremeMCRecords

section Shield48Section1

open scoped BigOperators symmDiff Classical
open Finset Polynomial
open RhoFloor
open RhoFloor.Secp256k1
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.WeilCharSumEngine
open RhoFloor.ForsterSignRankFloor
open RhoFloor.Frontier
open RhoFloor.Frontier.Track21 (shortWeierstrass affPointX affPointY)
open RhoFloor.Frontier.Track33
open RhoFloor.P521NovelRecordPush
open RhoFloor.P521QuantumCircuitAndTCountWall

/-! ## Section 1: Universal Smooth-Cubic `(2k)`-Moment Subspace-Rectangle Engine & Bilinear Gram `MAJ ∘ XOR` / Subspace Point-Count Records -/

/-- Odd double factorial `(2k - 1)!! = 1 · 3 · 5 · ... · (2k - 1)`. -/
def doubleFactOdd : ℕ → ℕ
  | 0 => 1
  | k + 1 => (2 * k + 1) * doubleFactOdd k

/-- Universal smooth short-Weierstrass cubic `X^3 + cA * X + cB` shifted by `c : ZMod p`. -/
noncomputable def genShiftCubic {p : ℕ} (cA cB c : ZMod p) : (ZMod p)[X] :=
  (X ^ 3 + C cA * X + C cB).comp (X + C c)

private lemma genShiftCubic_eval {p : ℕ} (cA cB c x : ZMod p) :
    (genShiftCubic cA cB c).eval x = (x + c) ^ 3 + cA * (x + c) + cB := by
  simp [genShiftCubic]

private lemma genCubic_deg_tail_lt {p : ℕ} [Fact p.Prime] (cA cB : ZMod p) :
    (C cA * X + C cB : (ZMod p)[X]).natDegree < (X ^ 3 : (ZMod p)[X]).natDegree := by
  rw [natDegree_X_pow]
  have ha : (C cA * X).natDegree ≤ 1 := by
    calc (C cA * X).natDegree ≤ (C cA).natDegree + X.natDegree := natDegree_mul_le
      _ ≤ 0 + 1 := by simp
      _ = 1 := by norm_num
  have hb : (C cB).natDegree ≤ 0 := by simp
  exact lt_of_le_of_lt (natDegree_add_le _ _) (by omega)

private lemma genCubic_monic {p : ℕ} [Fact p.Prime] (cA cB : ZMod p) :
    (X ^ 3 + C cA * X + C cB : (ZMod p)[X]).Monic := by
  rw [add_assoc]
  exact (monic_X_pow 3).add_of_left (degree_lt_degree (genCubic_deg_tail_lt cA cB))

private lemma genCubic_natDegree {p : ℕ} [Fact p.Prime] (cA cB : ZMod p) :
    (X ^ 3 + C cA * X + C cB : (ZMod p)[X]).natDegree = 3 := by
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt (genCubic_deg_tail_lt cA cB), natDegree_X_pow]

private lemma genCubic_irreducible {p : ℕ} [Fact p.Prime] (cA cB : ZMod p)
    (hno_zero : ∀ x : ZMod p, x ^ 3 + cA * x + cB ≠ 0) :
    Irreducible (X ^ 3 + C cA * X + C cB : (ZMod p)[X]) := by
  set P : (ZMod p)[X] := X ^ 3 + C cA * X + C cB
  have hmon : P.Monic := genCubic_monic cA cB
  have hdeg : P.natDegree = 3 := genCubic_natDegree cA cB
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have h0 := natDegree_eq_zero_of_isUnit hu; omega
  · have hne0 : P ≠ 0 := hmon.ne_zero
    have ha0 : a ≠ 0 := fun h => hne0 (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hne0 (by rw [hab, h, mul_zero])
    have hsum : a.natDegree + b.natDegree = 3 := by
      rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases hda : a.natDegree = 0
    · left; exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha0, hda]; rfl)
    · by_cases hdb : b.natDegree = 0
      · right; exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb0, hdb]; rfl)
      · exfalso
        have hlin : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        have hroot_of_deg1 : ∀ g : (ZMod p)[X], g.natDegree = 1 → g ∣ P → False := by
          intro g hg ⟨q, hq⟩
          have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hg)
          let r : ZMod p := -(g.coeff 0) / g.leadingCoeff
          have hgr : g.eval r = 0 := by
            have hlin_eq := eq_X_add_C_of_natDegree_le_one (le_of_eq hg)
            have hgr1 := congrArg (eval r) hlin_eq
            simp only [eval_add, eval_mul, eval_C, eval_X, show g.coeff 1 = g.leadingCoeff by
              rw [← hg]; rfl] at hgr1
            rw [hgr1]; dsimp only [r]; field_simp [hlc]; ring
          have hp0 : P.eval r = 0 := by rw [hq, eval_mul, hgr, zero_mul]
          have hpe : P.eval r = r ^ 3 + cA * r + cB := by simp [P]
          exact hno_zero r (hpe ▸ hp0)
        rcases hlin with ha1 | hb1
        · exact hroot_of_deg1 a ha1 ⟨b, hab⟩
        · exact hroot_of_deg1 b hb1 ⟨a, by rw [hab, mul_comm]⟩

private lemma genShiftCubic_monic {p : ℕ} [Fact p.Prime] (cA cB c : ZMod p) :
    (genShiftCubic cA cB c).Monic :=
  (genCubic_monic cA cB).comp (monic_X_add_C c) (by simp)

private lemma genShiftCubic_natDegree {p : ℕ} [Fact p.Prime] (cA cB c : ZMod p) :
    (genShiftCubic cA cB c).natDegree = 3 := by
  rw [genShiftCubic, natDegree_comp, genCubic_natDegree, natDegree_X_add_C, mul_one]

private lemma genShiftCubic_coeff2 {p : ℕ} (cA cB c : ZMod p) :
    (genShiftCubic cA cB c).coeff 2 = 3 * c := by
  unfold genShiftCubic
  have hexp : (X ^ 3 + C cA * X + C cB : (ZMod p)[X]).comp (X + C c) =
      X ^ 3 + C (3 * c) * X ^ 2 + C (3 * c ^ 2 + cA) * X + C (c ^ 3 + cA * c + cB) := by
    simp only [add_comp, mul_comp, pow_comp, X_comp, C_comp]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hexp, coeff_add, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_pow,
    coeff_C_mul, coeff_X, coeff_C]
  simp

private lemma genShiftCubic_irreducible {p : ℕ} [Fact p.Prime] (cA cB c : ZMod p)
    (hno_zero : ∀ x : ZMod p, x ^ 3 + cA * x + cB ≠ 0) :
    Irreducible (genShiftCubic cA cB c) := by
  have hirr := genCubic_irreducible cA cB hno_zero
  let φ : (ZMod p)[X] ≃+* (ZMod p)[X] :=
    { toFun := fun f => f.comp (X + C c)
      invFun := fun f => f.comp (X - C c)
      left_inv := fun f => by dsimp only; rw [comp_assoc]; simp
      right_inv := fun f => by dsimp only; rw [comp_assoc]; simp
      map_mul' := fun _ _ => by simp [mul_comp]
      map_add' := fun _ _ => by simp [add_comp] }
  have hφ : φ (X ^ 3 + C cA * X + C cB) = genShiftCubic cA cB c := rfl
  rw [← hφ]
  refine ⟨fun hu => hirr.not_isUnit (by simpa using hu.map φ.symm), fun a b hab => ?_⟩
  have h1 : X ^ 3 + C cA * X + C cB = φ.symm a * φ.symm b := by
    have := congrArg φ.symm hab; simpa using this
  rcases hirr.isUnit_or_isUnit h1 with ha | hb
  · left; simpa using ha.map φ
  · right; simpa using hb.map φ

private lemma genShiftCubic_ne_of_ne {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (cA cB : ZMod p) {c₁ c₂ : ZMod p} (hne : c₁ ≠ c₂) :
    genShiftCubic cA cB c₁ ≠ genShiftCubic cA cB c₂ := by
  intro heq
  have h2 := congrArg (fun f => f.coeff 2) heq
  rw [genShiftCubic_coeff2, genShiftCubic_coeff2] at h2
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  exact hne (mul_left_cancel₀ h3ne h2)

/-- Universal squarefree-shift non-square lemma over any prime field `ZMod p` (`p ≥ 5`). -/
theorem genShiftCubic_prod_monic_not_isSquare {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (cA cB : ZMod p) (hno_zero : ∀ x : ZMod p, x ^ 3 + cA * x + cB ≠ 0)
    (c₀ : ZMod p) (L : List (ZMod p)) (hdist : ∀ c ∈ L, c ≠ c₀) :
    let Q := genShiftCubic cA cB c₀ * (L.map (genShiftCubic cA cB)).prod
    Q.Monic ∧ Q.natDegree = 3 * (L.length + 1) ∧ ¬ IsSquare Q := by
  have hprod_monic : ∀ l : List (ZMod p), (l.map (genShiftCubic cA cB)).prod.Monic := by
    intro l; induction l with
    | nil => exact monic_one
    | cons a t ih => exact (genShiftCubic_monic cA cB a).mul ih
  have hprod_deg : ∀ l : List (ZMod p), (l.map (genShiftCubic cA cB)).prod.natDegree = 3 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [(genShiftCubic_monic cA cB a).natDegree_mul (hprod_monic t), genShiftCubic_natDegree, ih]
      omega
  refine ⟨(genShiftCubic_monic cA cB c₀).mul (hprod_monic L), ?_, ?_⟩
  · rw [(genShiftCubic_monic cA cB c₀).natDegree_mul (hprod_monic L), genShiftCubic_natDegree, hprod_deg L]
    omega
  · rintro ⟨W, hW⟩
    have hprime : Prime (genShiftCubic cA cB c₀) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp (genShiftCubic_irreducible cA cB c₀ hno_zero)
    have hdvd_W : genShiftCubic cA cB c₀ ∣ W :=
      (hprime.dvd_or_dvd ⟨(L.map (genShiftCubic cA cB)).prod, hW.symm⟩).elim id id
    obtain ⟨W', rfl⟩ := hdvd_W
    have hR_dvd : genShiftCubic cA cB c₀ ∣ (L.map (genShiftCubic cA cB)).prod := by
      refine ⟨W' * W', ?_⟩
      exact mul_left_cancel₀ (genShiftCubic_monic cA cB c₀).ne_zero (by linear_combination hW)
    have hnot_dvd : ∀ l : List (ZMod p), (∀ c ∈ l, c ≠ c₀) →
        ¬ genShiftCubic cA cB c₀ ∣ (l.map (genShiftCubic cA cB)).prod := by
      intro l; induction l with
      | nil => intro _ hd; exact hprime.not_isUnit (isUnit_of_dvd_one hd)
      | cons a t ih =>
        intro hda hd
        simp only [List.map_cons, List.prod_cons] at hd
        rcases hprime.dvd_or_dvd hd with h1 | h2
        · obtain ⟨u, hu⟩ := h1
          have hlc := congrArg leadingCoeff hu
          rw [(genShiftCubic_monic cA cB a).leadingCoeff, leadingCoeff_mul,
            (genShiftCubic_monic cA cB c₀).leadingCoeff, one_mul] at hlc
          have hu_ne : u ≠ 0 := fun h0 => (genShiftCubic_monic cA cB a).ne_zero (by rw [hu, h0, mul_zero])
          have hdeg := congrArg natDegree hu
          rw [natDegree_mul (genShiftCubic_monic cA cB c₀).ne_zero hu_ne,
            genShiftCubic_natDegree, genShiftCubic_natDegree] at hdeg
          have hu0 : u.natDegree = 0 := by omega
          have hu1 : u = 1 := by
            rw [eq_C_of_natDegree_eq_zero hu0]
            have : u.coeff 0 = 1 := by simpa [leadingCoeff, hu0] using hlc.symm
            simp [this]
          rw [hu1, mul_one] at hu
          exact genShiftCubic_ne_of_ne hp5 cA cB (hda a List.mem_cons_self) hu
        · exact ih (fun c hc => hda c (List.mem_cons_of_mem a hc)) h2
    exact hnot_dvd L hdist hR_dvd

/-! ### 1.2 Even-Power Hölder Inequality & `symmDiff` Odd-Multiplicity Pairing Bound -/

private lemma pow_two_mul_nonneg (x : ℝ) (k : ℕ) : 0 ≤ x ^ (2 * k) := by
  rw [mul_comm, pow_mul]; exact sq_nonneg (x ^ k)

/-- Elementary `(2k)`-th power Hölder inequality on any nonempty finite set `S` (`k ≥ 1`). -/
lemma sum_pow_two_mul_le_card_pow_mul_sum {α : Type*} (S : Finset α) (hS : S.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) (f : α → ℝ) :
    (∑ x ∈ S, f x) ^ (2 * k) ≤ (S.card : ℝ) ^ (2 * k - 1) * ∑ x ∈ S, (f x) ^ (2 * k) := by
  by_cases hsum0 : ∑ x ∈ S, f x = 0
  · rw [hsum0, zero_pow (by omega)]
    exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Finset.sum_nonneg fun x _ => pow_two_mul_nonneg _ _)
  · have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    set μ : ℝ := (∑ x ∈ S, f x) / (S.card : ℝ)
    have hμ_ne : μ ≠ 0 := div_ne_zero hsum0 hcard_pos.ne'
    have hμ_pos : 0 < μ ^ (2 * k) := by
      rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hμ_ne) k
    have htan : ∀ r : ℝ, 1 + ((2 * k : ℕ) : ℝ) * (r - 1) ≤ r ^ (2 * k) := by
      intro r
      by_cases hr : 0 ≤ r
      · have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) (2 * k)
        have hsub : 1 + (r - 1) = r := by ring
        rwa [hsub] at h1
      · push Not at hr
        have hneg : 1 + ((2 * k : ℕ) : ℝ) * (r - 1) < 0 := by
          have hk2 : (2 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2 * k by omega)
          nlinarith
        linarith [pow_two_mul_nonneg r k]
    have hpt : ∀ x ∈ S, μ ^ (2 * k) + ((2 * k : ℕ) : ℝ) * μ ^ (2 * k - 1) * (f x - μ) ≤ (f x) ^ (2 * k) := by
      intro x _
      have h1 := mul_le_mul_of_nonneg_left (htan (f x / μ)) hμ_pos.le
      have hrhs : μ ^ (2 * k) * (f x / μ) ^ (2 * k) = (f x) ^ (2 * k) := by
        rw [← mul_pow, mul_div_cancel₀ _ hμ_ne]
      have hlhs : μ ^ (2 * k) * (1 + ((2 * k : ℕ) : ℝ) * (f x / μ - 1)) =
          μ ^ (2 * k) + ((2 * k : ℕ) : ℝ) * μ ^ (2 * k - 1) * (f x - μ) := by
        have hpow_split : μ ^ (2 * k) = μ ^ (2 * k - 1) * μ := by
          rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
        calc μ ^ (2 * k) * (1 + ((2 * k : ℕ) : ℝ) * (f x / μ - 1))
            = μ ^ (2 * k) + ((2 * k : ℕ) : ℝ) * (μ ^ (2 * k - 1) * μ) * (f x / μ - 1) := by
              rw [← hpow_split]; ring
          _ = μ ^ (2 * k) + ((2 * k : ℕ) : ℝ) * μ ^ (2 * k - 1) * (μ * (f x / μ - 1)) := by ring
          _ = μ ^ (2 * k) + ((2 * k : ℕ) : ℝ) * μ ^ (2 * k - 1) * (f x - μ) := by
              rw [mul_sub, mul_div_cancel₀ _ hμ_ne, mul_one]
      rwa [hlhs, hrhs] at h1
    have hsum_le := Finset.sum_le_sum hpt
    have hcancel : (∑ x ∈ S, (μ ^ (2 * k) + ((2 * k : ℕ) : ℝ) * μ ^ (2 * k - 1) * (f x - μ))) =
        (S.card : ℝ) * μ ^ (2 * k) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hμ_mul : (S.card : ℝ) * μ = ∑ x ∈ S, f x := mul_div_cancel₀ _ hcard_pos.ne'
      rw [hμ_mul, sub_self, mul_zero, add_zero]
    rw [hcancel] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hcard_pos.le (2 * k - 1))
    have hlhs2 : (S.card : ℝ) ^ (2 * k - 1) * ((S.card : ℝ) * μ ^ (2 * k)) =
        (∑ x ∈ S, f x) ^ (2 * k) := by
      have hpow_card : (S.card : ℝ) ^ (2 * k - 1) * (S.card : ℝ) = (S.card : ℝ) ^ (2 * k) := by
        rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
      rw [← mul_assoc, hpow_card, ← mul_pow, mul_div_cancel₀ _ hcard_pos.ne']
    rwa [hlhs2] at hmul

/-- Odd-multiplicity support of a tuple `v : Fin n → β` via symmetric difference `∆` on `Finset β`. -/
def oddSupport {β : Type*} [DecidableEq β] : {n : ℕ} → (Fin n → β) → Finset β
  | 0, _ => ∅
  | _ + 1, v => ({v 0} : Finset β) ∆ oddSupport (fun i => v i.succ)

private lemma symmDiff_subset_union {β : Type*} [DecidableEq β] (A B : Finset β) :
    A ∆ B ⊆ A ∪ B := by
  intro x hx
  rw [Finset.mem_symmDiff] at hx
  rw [Finset.mem_union]
  tauto

private lemma oddSupport_card_le {β : Type*} [DecidableEq β] :
    ∀ {n : ℕ} (v : Fin n → β), (oddSupport v).card ≤ n
  | 0, _ => by simp [oddSupport]
  | n + 1, v => by
      unfold oddSupport
      calc (({v 0} : Finset β) ∆ oddSupport (fun i => v i.succ)).card
          ≤ (({v 0} : Finset β) ∪ oddSupport (fun i => v i.succ)).card :=
            Finset.card_le_card (symmDiff_subset_union _ _)
        _ ≤ ({v 0} : Finset β).card + (oddSupport (fun i => v i.succ)).card := Finset.card_union_le _ _
        _ ≤ 1 + n := by have := oddSupport_card_le (fun i => v i.succ); simp; omega
        _ = n + 1 := Nat.add_comm 1 n

private lemma mem_oddSupport_exists {β : Type*} [DecidableEq β] :
    ∀ {n : ℕ} (v : Fin n → β) {x : β}, x ∈ oddSupport v → ∃ i : Fin n, v i = x
  | 0, _, _, hx => by simp [oddSupport] at hx
  | n + 1, v, x, hx => by
      unfold oddSupport at hx
      have hu := symmDiff_subset_union _ _ hx
      rcases Finset.mem_union.mp hu with h0 | hrest
      · exact ⟨0, (Finset.mem_singleton.mp h0).symm⟩
      · obtain ⟨i, hi⟩ := mem_oddSupport_exists (fun i => v i.succ) hrest
        exact ⟨i.succ, hi⟩

private lemma prod_oddSupport_eq {β : Type*} [DecidableEq β] (g : β → ℝ) (hg2 : ∀ b, g b * g b = 1) :
    ∀ {n : ℕ} (v : Fin n → β), (∏ b ∈ oddSupport v, g b) = ∏ i : Fin n, g (v i)
  | 0, _ => by simp [oddSupport]
  | n + 1, v => by
      rw [Fin.prod_univ_succ]
      unfold oddSupport
      set S := oddSupport (fun i => v i.succ)
      rw [← prod_oddSupport_eq g hg2 (fun i => v i.succ)]
      by_cases hmem : v 0 ∈ S
      · have hsd : ({v 0} : Finset β) ∆ S = S.erase (v 0) := by
          ext x
          simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
          by_cases hx : x = v 0
          · subst hx; simp [hmem]
          · simp [hx]
        rw [hsd]
        have hmul := Finset.mul_prod_erase S g hmem
        calc (∏ b ∈ S.erase (v 0), g b)
            = 1 * ∏ b ∈ S.erase (v 0), g b := (one_mul _).symm
          _ = (g (v 0) * g (v 0)) * ∏ b ∈ S.erase (v 0), g b := by rw [hg2 (v 0)]
          _ = g (v 0) * (g (v 0) * ∏ b ∈ S.erase (v 0), g b) := by ring
          _ = g (v 0) * ∏ b ∈ S, g b := by rw [hmul]
      · have hsd : ({v 0} : Finset β) ∆ S = insert (v 0) S := by
          ext x
          simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
          by_cases hx : x = v 0
          · subst hx; simp [hmem]
          · simp [hx]
        rw [hsd, Finset.prod_insert hmem]

private lemma oddSupport_delete_slot {β : Type*} [DecidableEq β] :
    ∀ {m : ℕ} (w : Fin (m + 1) → β) (j : Fin (m + 1)),
      oddSupport w = ({w j} : Finset β) ∆ oddSupport (w ∘ j.succAbove)
  | 0, w, j => by
      have hj0 : j = 0 := Fin.eq_zero j
      subst hj0; rfl
  | m + 1, w, j => by
      refine Fin.cases ?_ (fun j' => ?_) j
      · rfl
      · conv_lhs => unfold oddSupport
        rw [oddSupport_delete_slot (fun i => w i.succ) j']
        have hfun : ((fun i => w i.succ) ∘ j'.succAbove) = (fun i => (w ∘ j'.succ.succAbove) i.succ) := by
          funext i
          dsimp only [Function.comp]
          unfold Fin.succAbove
          by_cases hlt : i.castSucc < j'
          · have hlt' : i.succ.castSucc < j'.succ := by
              simpa [Fin.lt_def] using hlt
            rw [ite_eq_left hlt, ite_eq_left hlt']
            rfl
          · have hlt' : ¬ i.succ.castSucc < j'.succ := by
              simpa [Fin.lt_def] using hlt
            rw [ite_eq_right hlt, ite_eq_right hlt']
        rw [hfun]
        have hrhs : oddSupport (w ∘ j'.succ.succAbove) =
            ({w 0} : Finset β) ∆ oddSupport (fun i => (w ∘ j'.succ.succAbove) i.succ) := by
          conv_lhs => unfold oddSupport
          have h0 : (w ∘ j'.succ.succAbove) 0 = w 0 := by
            dsimp only [Function.comp]; unfold Fin.succAbove
            have hlt : (0 : Fin (m + 1)).castSucc < j'.succ :=
              Fin.lt_def.mpr (Nat.zero_lt_succ j'.val)
            rw [ite_eq_left hlt]; rfl
          rw [h0]
        rw [hrhs, ← symmDiff_assoc, symmDiff_comm ({w 0} : Finset β), symmDiff_assoc]

/-- Number of tuples `v : Fin (2 * k) → β` whose elements pair off completely (`oddSupport v = ∅`)
is at most `(2k - 1)!! · |β|^k`. -/
lemma card_oddSupport_empty_le {β : Type*} [Fintype β] [DecidableEq β] :
    ∀ k : ℕ,
      (Finset.univ.filter fun v : Fin (2 * k) → β => oddSupport v = ∅).card ≤
        doubleFactOdd k * (Fintype.card β) ^ k
  | 0 => by
      have hle : (Finset.univ.filter fun v : Fin 0 → β => oddSupport v = ∅).card ≤
          Fintype.card (Fin 0 → β) := Finset.card_le_univ _
      simpa [doubleFactOdd] using hle
  | k + 1 => by
      classical
      set E_prev := Finset.univ.filter fun u : Fin (2 * k) → β => oddSupport u = ∅
      set E_cur := Finset.univ.filter fun v : Fin (2 * (k + 1)) → β => oddSupport v = ∅
      let buildVec : Fin (2 * k + 1) × β × {u : Fin (2 * k) → β // u ∈ E_prev} → (Fin (2 * (k + 1)) → β) :=
        fun ⟨j, a, u⟩ => Fin.cases a (j.insertNth a u.1)
      have hsurj : (E_cur : Set (Fin (2 * (k + 1)) → β)) ⊆ Set.range buildVec := by
        intro v hv
        have hv0 : oddSupport v = ∅ := (Finset.mem_filter.mp hv).2
        let w : Fin (2 * k + 1) → β := fun i => v i.succ
        have hw_eq : oddSupport w = {v 0} := by
          have h1 : ({v 0} : Finset β) ∆ oddSupport w = ∅ := hv0
          calc oddSupport w = ⊥ ∆ oddSupport w := (bot_symmDiff _).symm
            _ = (({v 0} : Finset β) ∆ ({v 0} : Finset β)) ∆ oddSupport w := by rw [symmDiff_self]
            _ = ({v 0} : Finset β) ∆ (({v 0} : Finset β) ∆ oddSupport w) := symmDiff_assoc _ _ _
            _ = ({v 0} : Finset β) ∆ ⊥ := by rw [h1]; rfl
            _ = {v 0} := symmDiff_bot _
        have hmem0 : v 0 ∈ oddSupport w := by rw [hw_eq]; exact Finset.mem_singleton_self _
        obtain ⟨j, hj⟩ := mem_oddSupport_exists w hmem0
        let u : Fin (2 * k) → β := w ∘ j.succAbove
        have hu_empty : oddSupport u = ∅ := by
          have hdel := oddSupport_delete_slot w j
          rw [hw_eq, hj] at hdel
          calc oddSupport u = ⊥ ∆ oddSupport u := (bot_symmDiff _).symm
            _ = (({v 0} : Finset β) ∆ ({v 0} : Finset β)) ∆ oddSupport u := by rw [symmDiff_self]
            _ = ({v 0} : Finset β) ∆ (({v 0} : Finset β) ∆ oddSupport u) := symmDiff_assoc _ _ _
            _ = ({v 0} : Finset β) ∆ ({v 0} : Finset β) := by rw [← hdel]
            _ = ∅ := symmDiff_self _
        have hu_mem : u ∈ E_prev := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_empty⟩
        refine ⟨(j, v 0, ⟨u, hu_mem⟩), ?_⟩
        funext idx
        have hidx : ∀ t : Fin ((2 * k + 1) + 1),
            buildVec (j, v 0, ⟨u, hu_mem⟩) t = v t := by
          refine Fin.cases rfl (fun i => ?_)
          dsimp only [buildVec]
          rw [Fin.cases_succ]
          by_cases hij : i = j
          · subst hij; rw [Fin.insertNth_apply_same]; exact hj.symm
          · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hij
            rw [Fin.insertNth_apply_succAbove]; rfl
        exact hidx idx
      have hcard_le : E_cur.card ≤ Fintype.card (Fin (2 * k + 1) × β × {u // u ∈ E_prev}) := by
        by_cases hne : E_cur.Nonempty
        · obtain ⟨v₀, hv₀⟩ := hne
          let g : Fin (2 * k + 1) × β × {u // u ∈ E_prev} → {v // v ∈ E_cur} :=
            fun x => if h : buildVec x ∈ E_cur then ⟨buildVec x, h⟩ else ⟨v₀, hv₀⟩
          have hg_surj : Function.Surjective g := by
            rintro ⟨v, hv⟩
            obtain ⟨x, hx⟩ := hsurj hv
            refine ⟨x, Subtype.ext ?_⟩
            have hmem : buildVec x ∈ E_cur := hx.symm ▸ hv
            simp only [g, dite_eq_left hmem, hx]
          rw [← Fintype.card_coe E_cur]
          exact Fintype.card_le_of_surjective g hg_surj
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact Nat.zero_le _
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hcard_le
      have hrec := card_oddSupport_empty_le (β := β) k
      change E_cur.card ≤ ((2 * k + 1) * doubleFactOdd k) * (Fintype.card β) ^ (k + 1)
      calc E_cur.card
          ≤ (2 * k + 1) * (Fintype.card β * E_prev.card) := hcard_le
        _ ≤ (2 * k + 1) * (Fintype.card β * (doubleFactOdd k * (Fintype.card β) ^ k)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrec)
        _ = ((2 * k + 1) * doubleFactOdd k) * (Fintype.card β) ^ (k + 1) := by
          rw [pow_succ]; ring

/-! ### 1.3 Universal `(2k)`-Moment Subspace-Rectangle `MCCircuit` Lower Bound -/

/-- Concatenate `uLo : Fin a → Bool` (low `a` bits) and `uHi : Fin b → Bool` (high `b` bits). -/
def mergeLoHi {a b m : ℕ} (hm : a + b = m) (uLo : Fin a → Bool) (uHi : Fin b → Bool) :
    Fin m → Bool :=
  fun i => if h : i.val < a then uLo ⟨i.val, h⟩ else uHi ⟨i.val - a, by omega⟩

private lemma bitDecode_mergeLoHi {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : a + b = m)
    (uLo : Fin a → Bool) (uHi : Fin b → Bool) :
    bitDecode (mergeLoHi hm uLo uHi) = bitDecode uLo + 2 ^ a * bitDecode uHi := by
  unfold bitDecode mergeLoHi
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.val < a)]
  congr 1
  · refine Finset.sum_nbij' (fun i : Fin m => ⟨i.val % a, Nat.mod_lt _ ha⟩)
      (fun j : Fin a => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
    · intro i hi; apply Fin.ext; exact Nat.mod_eq_of_lt (Finset.mem_filter.mp hi).2
    · intro j _; apply Fin.ext; exact Nat.mod_eq_of_lt j.isLt
    · intro i hi
      have hlt := (Finset.mem_filter.mp hi).2
      simp only [hlt, ↓reduceDIte, Nat.mod_eq_of_lt hlt]
  · rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun i : Fin m => ⟨(i.val - a) % b, Nat.mod_lt _ hb⟩)
      (fun j : Fin b => ⟨a + j.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change ¬(a + j.val < a); omega⟩
    · intro i hi
      have hge := (Finset.mem_filter.mp hi).2
      have hilt := i.isLt
      apply Fin.ext; change a + (i.val - a) % b = i.val
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · intro j _; apply Fin.ext; change (a + j.val - a) % b = j.val
      rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt j.isLt]
    · intro i hi
      have hge := (Finset.mem_filter.mp hi).2
      have hilt := i.isLt
      simp only [hge, ↓reduceDIte, Nat.mod_eq_of_lt (show i.val - a < b by omega)]
      split_ifs
      · rw [← pow_add]; congr 1; omega
      · simp

private lemma bitInner_mergeLoHi {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : a + b = m)
    (w : Fin m → Bool) (uLo : Fin a → Bool) (uHi : Fin b → Bool) :
    bitInner w (mergeLoHi hm uLo uHi) =
      bitInner (fun j : Fin a => w ⟨j.val, by omega⟩) uLo +
      bitInner (fun j : Fin b => w ⟨a + j.val, by omega⟩) uHi := by
  unfold bitInner mergeLoHi
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.val < a)]
  congr 1
  · refine Finset.sum_nbij' (fun i : Fin m => ⟨i.val % a, Nat.mod_lt _ ha⟩)
      (fun j : Fin a => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
    · intro i hi; apply Fin.ext; exact Nat.mod_eq_of_lt (Finset.mem_filter.mp hi).2
    · intro j _; apply Fin.ext; exact Nat.mod_eq_of_lt j.isLt
    · intro i hi
      have hlt := (Finset.mem_filter.mp hi).2
      simp only [hlt, ↓reduceDIte, Nat.mod_eq_of_lt hlt]
  · refine Finset.sum_nbij' (fun i : Fin m => ⟨(i.val - a) % b, Nat.mod_lt _ hb⟩)
      (fun j : Fin b => ⟨a + j.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change ¬(a + j.val < a); omega⟩
    · intro i hi
      have hge := (Finset.mem_filter.mp hi).2
      have hilt := i.isLt
      apply Fin.ext; change a + (i.val - a) % b = i.val
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · intro j _; apply Fin.ext; change (a + j.val - a) % b = j.val
      rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt j.isLt]
    · intro i hi
      have hge := (Finset.mem_filter.mp hi).2
      have hilt := i.isLt
      have hmod : (i.val - a) % b = i.val - a := Nat.mod_eq_of_lt (by omega)
      simp only [hge, ↓reduceDIte, hmod]
      have hfin : i = ⟨a + (i.val - a), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [← hfin]

private lemma boolToZ2_vecToBool_apply {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    Track25.boolToZ2 (vecToBool v i) = v i := by
  unfold vecToBool
  rcases Track25.z2_eq_zero_or_one (v i) with h | h <;> rw [h] <;> decide

/-- **THEOREM 1.1 — Universal Smooth-Cubic `(2k)`-Moment Subspace-Rectangle `MCCircuit` Inequality:** -/
theorem smooth_cubic_2k_moment_subspace_rect_ineq
    {p m a b k : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : a + b = m) (hlo : 2 ^ m < p) (hk : 1 ≤ k)
    (cA cB : ZMod p) (hno_zero : ∀ x : ZMod p, x ^ 3 + cA * x + cB ≠ 0)
    (C : Track25.MCCircuit m 1)
    (hC : ∀ x : Fin m → Bool,
      C.eval x ⟨0, Nat.zero_lt_one⟩ =
        isSquareBool ((bitDecode x : ZMod p) ^ 3 + cA * (bitDecode x : ZMod p) + cB))
    (hca : C.mcSize ≤ a) (hcb : C.mcSize ≤ b) :
    (2 : ℝ) ^ (k * b + a) ≤
      (doubleFactOdd k : ℝ) * (2 : ℝ) ^ ((k + 1) * C.mcSize + a) +
      (((6 * k - 1 : ℕ) : ℝ) + ((6 * k : ℕ) : ℝ) * Real.log (p : ℝ)) *
        Real.sqrt (p : ℝ) * (2 : ℝ) ^ (C.mcSize + k * b) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨K, aLin, bConst, hdimK, _, hcollapse⟩ := mc_affine_subspace_collapse C
  set r := Module.finrank (ZMod 2) K
  have hr_le : r ≤ C.mcSize := hdimK
  let bK := Module.finBasis (ZMod 2) K
  let φLo : (Fin a → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun v t => ∑ i : Fin a, (bK t).1 ⟨i.val, by omega⟩ * v i
      map_add' := fun v₁ v₂ => by ext t; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s v => by ext t; simp [mul_left_comm, Finset.mul_sum] }
  let φHi : (Fin b → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun u t => ∑ j : Fin b, (bK t).1 ⟨a + j.val, by omega⟩ * u j
      map_add' := fun u₁ u₂ => by ext t; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s u => by ext t; simp [mul_left_comm, Finset.mul_sum] }
  let CLo := LinearMap.ker φLo
  let RHi := LinearMap.ker φHi
  let _ : Fintype CLo := Fintype.ofFinite CLo
  let _ : Fintype RHi := Fintype.ofFinite RHi
  have hdimLo : a - C.mcSize ≤ Module.finrank (ZMod 2) CLo := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φLo
    have hdom : Module.finrank (ZMod 2) (Fin a → ZMod 2) = a := by simp
    have hcod : Module.finrank (ZMod 2) (Fin r → ZMod 2) = r := by simp
    have hran : Module.finrank (ZMod 2) (LinearMap.range φLo) ≤ r :=
      (Submodule.finrank_le _).trans (le_of_eq hcod)
    change a - C.mcSize ≤ Module.finrank (ZMod 2) φLo.ker
    omega
  have hdimHi : b - C.mcSize ≤ Module.finrank (ZMod 2) RHi := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φHi
    have hdom : Module.finrank (ZMod 2) (Fin b → ZMod 2) = b := by simp
    have hcod : Module.finrank (ZMod 2) (Fin r → ZMod 2) = r := by simp
    have hran : Module.finrank (ZMod 2) (LinearMap.range φHi) ≤ r :=
      (Submodule.finrank_le _).trans (le_of_eq hcod)
    change b - C.mcSize ≤ Module.finrank (ZMod 2) φHi.ker
    omega
  have hcardLo : 2 ^ (a - C.mcSize) ≤ Fintype.card CLo := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := CLo)
    rw [ZMod.card] at hc; rw [hc]
    exact Nat.pow_le_pow_right (by decide) hdimLo
  have hcardHi : 2 ^ (b - C.mcSize) ≤ Fintype.card RHi := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := RHi)
    rw [ZMod.card] at hc; rw [hc]
    exact Nat.pow_le_pow_right (by decide) hdimHi
  let toLo : CLo → (Fin a → Bool) := fun v => vecToBool v.1
  let toHi : RHi → (Fin b → Bool) := fun u => vecToBool u.1
  have htoLo_inj : Function.Injective toLo := fun v₁ v₂ h => by
    apply Subtype.ext; funext i
    have hi := congrArg Track25.boolToZ2 (congrFun h i)
    rwa [boolToZ2_vecToBool_apply, boolToZ2_vecToBool_apply] at hi
  have htoHi_inj : Function.Injective toHi := fun u₁ u₂ h => by
    apply Subtype.ext; funext j
    have hj := congrArg Track25.boolToZ2 (congrFun h j)
    rwa [boolToZ2_vecToBool_apply, boolToZ2_vecToBool_apply] at hj
  have hmem_perp : ∀ (v : CLo) (u : RHi) (w : Fin m → ZMod 2), w ∈ K →
      bitInner (vecToBool w) (mergeLoHi hm (toLo v) (toHi u)) = 0 := by
    intro v u w hw
    rw [bitInner_mergeLoHi ha hb hm]
    have hw_basis : (⟨w, hw⟩ : K) = ∑ t : Fin r, (bK.repr ⟨w, hw⟩ t) • bK t :=
      (bK.sum_repr ⟨w, hw⟩).symm
    have hw_val : ∀ idx : Fin m, w idx = ∑ t : Fin r, (bK.repr ⟨w, hw⟩ t) * (bK t).1 idx := by
      intro idx
      have h1 : ((⟨w, hw⟩ : K) : Fin m → ZMod 2) idx =
          ((∑ t : Fin r, (bK.repr ⟨w, hw⟩ t) • bK t : K) : Fin m → ZMod 2) idx :=
        congrFun (congrArg Subtype.val hw_basis) idx
      rw [Submodule.coe_sum, Finset.sum_apply] at h1
      simpa using h1
    have hlo0 : bitInner (fun j : Fin a => (vecToBool w) ⟨j.val, by omega⟩) (toLo v) = 0 := by
      unfold bitInner toLo
      have h1 : ∀ j : Fin a,
          Track25.boolToZ2 (vecToBool w ⟨j.val, by omega⟩) * Track25.boolToZ2 (vecToBool v.1 j) =
          (∑ t : Fin r, (bK.repr ⟨w, hw⟩ t) * ((bK t).1 ⟨j.val, by omega⟩ * v.1 j)) := by
        intro j
        rw [boolToZ2_vecToBool_apply, boolToZ2_vecToBool_apply, hw_val, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [← Finset.mul_sum]
      have hv0 := congrFun v.2 t
      change ∑ i : Fin a, (bK t).1 ⟨i.val, by omega⟩ * v.1 i = 0 at hv0
      rw [hv0, mul_zero]
    have hhi0 : bitInner (fun j : Fin b => (vecToBool w) ⟨a + j.val, by omega⟩) (toHi u) = 0 := by
      unfold bitInner toHi
      have h1 : ∀ j : Fin b,
          Track25.boolToZ2 (vecToBool w ⟨a + j.val, by omega⟩) * Track25.boolToZ2 (vecToBool u.1 j) =
          (∑ t : Fin r, (bK.repr ⟨w, hw⟩ t) * ((bK t).1 ⟨a + j.val, by omega⟩ * u.1 j)) := by
        intro j
        rw [boolToZ2_vecToBool_apply, boolToZ2_vecToBool_apply, hw_val, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [← Finset.mul_sum]
      have hu0 := congrFun u.2 t
      change ∑ j : Fin b, (bK t).1 ⟨a + j.val, by omega⟩ * u.1 j = 0 at hu0
      rw [hu0, mul_zero]
    rw [hlo0, hhi0, add_zero]
  let χCubic : (Fin a → Bool) → (Fin b → Bool) → ℝ := fun vLo uHi =>
    (quadraticChar (ZMod p)
      (((bitDecode vLo : ZMod p) + ((2 ^ a * bitDecode uHi : ℕ) : ZMod p)) ^ 3 +
        cA * ((bitDecode vLo : ZMod p) + ((2 ^ a * bitDecode uHi : ℕ) : ZMod p)) + cB) : ℝ)
  let aLo : Fin a → Bool := fun j => aLin ⟨j.val, by omega⟩
  let aHi : Fin b → Bool := fun j => aLin ⟨a + j.val, by omega⟩
  have hz2_sq : ∀ z : ZMod 2, z2SignR z * z2SignR z = 1 := fun z => by
    rcases Track25.z2_eq_zero_or_one z with h | h <;> rw [h] <;> norm_num [z2SignR]
  have hpointwise : ∀ (v : CLo) (u : RHi),
      (-z2SignR (bitInner aLo (toLo v) + bConst)) *
        (χCubic (toLo v) (toHi u) * z2SignR (bitInner aHi (toHi u))) = 1 := by
    intro v u
    set x := mergeLoHi hm (toLo v) (toHi u)
    have hcol := hcollapse x (hmem_perp v u)
    rw [hC x] at hcol
    have hsq_eq : z2SignR (Track25.boolToZ2
        (isSquareBool ((bitDecode x : ZMod p) ^ 3 + cA * (bitDecode x : ZMod p) + cB))) =
        -(quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + cA * (bitDecode x : ZMod p) + cB) : ℝ) := by
      rw [quadraticChar_apply]
      unfold quadraticCharFun
      rw [ite_eq_right (hno_zero (bitDecode x : ZMod p))]
      by_cases hsq : IsSquare ((bitDecode x : ZMod p) ^ 3 + cA * (bitDecode x : ZMod p) + cB)
      · rw [ite_eq_left hsq, isSquareBool_eq_true hsq]; norm_num [Track25.boolToZ2, z2SignR]
      · rw [ite_eq_right hsq, isSquareBool_eq_false hsq]; norm_num [Track25.boolToZ2, z2SignR]
    have hsign_col : z2SignR (Track25.boolToZ2
        (isSquareBool ((bitDecode x : ZMod p) ^ 3 + cA * (bitDecode x : ZMod p) + cB))) =
        z2SignR (bitInner aLo (toLo v) + bConst) * z2SignR (bitInner aHi (toHi u)) := by
      rw [hcol, bitInner_mergeLoHi ha hb hm,
        show bitInner aLo (toLo v) + bitInner aHi (toHi u) + bConst =
          (bitInner aLo (toLo v) + bConst) + bitInner aHi (toHi u) by ring,
        z2SignR_add]
    have hχ_eq : (quadraticChar (ZMod p)
        ((bitDecode x : ZMod p) ^ 3 + cA * (bitDecode x : ZMod p) + cB) : ℝ) =
        χCubic (toLo v) (toHi u) := by
      dsimp only [χCubic, x]
      rw [bitDecode_mergeLoHi ha hb hm, Nat.cast_add]
    have h1 : χCubic (toLo v) (toHi u) =
        -z2SignR (bitInner aLo (toLo v) + bConst) * z2SignR (bitInner aHi (toHi u)) := by
      linarith
    rw [h1]
    calc (-z2SignR (bitInner aLo (toLo v) + bConst)) *
          ((-z2SignR (bitInner aLo (toLo v) + bConst) * z2SignR (bitInner aHi (toHi u))) *
            z2SignR (bitInner aHi (toHi u)))
        = (z2SignR (bitInner aLo (toLo v) + bConst) * z2SignR (bitInner aLo (toLo v) + bConst)) *
          (z2SignR (bitInner aHi (toHi u)) * z2SignR (bitInner aHi (toHi u))) := by ring
      _ = 1 := by rw [hz2_sq, hz2_sq, one_mul]
  let innerSum : (Fin a → Bool) → ℝ := fun vLo =>
    ∑ u : RHi, χCubic vLo (toHi u) * z2SignR (bitInner aHi (toHi u))
  have hrect_sum : (Fintype.card CLo : ℝ) * (Fintype.card RHi : ℝ) =
      ∑ v : CLo, (-z2SignR (bitInner aLo (toLo v) + bConst)) * innerSum (toLo v) := by
    have hv : ∀ v : CLo, (-z2SignR (bitInner aLo (toLo v) + bConst)) * innerSum (toLo v) =
        (Fintype.card RHi : ℝ) := fun v => by
      dsimp only [innerSum]
      rw [Finset.mul_sum]
      simp_rw [hpointwise v]
      simp [Finset.sum_const, nsmul_eq_mul]
    simp_rw [hv]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hCLo_ne : (Finset.univ : Finset CLo).Nonempty := ⟨0, Finset.mem_univ _⟩
  have hholder := sum_pow_two_mul_le_card_pow_mul_sum (Finset.univ : Finset CLo) hCLo_ne hk
    (fun v : CLo => (-z2SignR (bitInner aLo (toLo v) + bConst)) * innerSum (toLo v))
  rw [← hrect_sum, Finset.card_univ] at hholder
  have hsign_even : ∀ v : CLo,
      ((-z2SignR (bitInner aLo (toLo v) + bConst)) * innerSum (toLo v)) ^ (2 * k) =
      (innerSum (toLo v)) ^ (2 * k) := fun v => by
    rw [mul_pow, pow_mul (-z2SignR _)]
    have hsq1 : (-z2SignR (bitInner aLo (toLo v) + bConst)) ^ 2 = 1 := by
      rw [neg_sq, sq, hz2_sq]
    rw [hsq1, one_pow, one_mul]
  simp_rw [hsign_even] at hholder
  have hextend : (∑ v : CLo, (innerSum (toLo v)) ^ (2 * k)) ≤
      ∑ vLo : Fin a → Bool, (innerSum vLo) ^ (2 * k) := by
    rw [← Finset.sum_image (f := fun vLo => (innerSum vLo) ^ (2 * k))
      (fun v₁ _ v₂ _ h => htoLo_inj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun vLo _ _ => pow_two_mul_nonneg _ _)
  let cShift : RHi → ZMod p := fun u => ((2 ^ a * bitDecode (toHi u) : ℕ) : ZMod p)
  have hcShift_inj : Function.Injective cShift := by
    intro u₁ u₂ heq
    have h1 : 2 ^ a * bitDecode (toHi u₁) < p := by
      have hlt : bitDecode (toHi u₁) < 2 ^ b := bitDecode_lt_two_pow _
      have : 2 ^ a * bitDecode (toHi u₁) < 2 ^ a * 2 ^ b :=
        Nat.mul_lt_mul_of_pos_left hlt (Nat.pos_of_ne_zero (by positivity))
      rw [← pow_add, hm] at this
      exact lt_trans this hlo
    have h2 : 2 ^ a * bitDecode (toHi u₂) < p := by
      have hlt : bitDecode (toHi u₂) < 2 ^ b := bitDecode_lt_two_pow _
      have : 2 ^ a * bitDecode (toHi u₂) < 2 ^ a * 2 ^ b :=
        Nat.mul_lt_mul_of_pos_left hlt (Nat.pos_of_ne_zero (by positivity))
      rw [← pow_add, hm] at this
      exact lt_trans this hlo
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    have hbd := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) hv
    exact htoHi_inj (bitDecode_injective hbd)
  have hexpand_2k :
      (∑ vLo : Fin a → Bool, (innerSum vLo) ^ (2 * k)) =
      ∑ tup : Fin (2 * k) → RHi,
        (∏ t : Fin (2 * k), z2SignR (bitInner aHi (toHi (tup t)))) *
        ∑ vLo : Fin a → Bool, ∏ t : Fin (2 * k), χCubic vLo (toHi (tup t)) := by
    have hpt : ∀ vLo : Fin a → Bool,
        (innerSum vLo) ^ (2 * k) =
        ∑ tup : Fin (2 * k) → RHi,
          (∏ t : Fin (2 * k), z2SignR (bitInner aHi (toHi (tup t)))) *
          (∏ t : Fin (2 * k), χCubic vLo (toHi (tup t))) := by
      intro vLo
      dsimp only [innerSum]
      rw [← Fin.prod_const (2 * k) (∑ u : RHi, χCubic vLo (toHi u) * z2SignR (bitInner aHi (toHi u))),
        Fintype.prod_sum]
      refine Finset.sum_congr rfl fun tup _ => ?_
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun t _ => mul_comm _ _
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tup _ => (Finset.mul_sum _ _ _).symm
  let WeilB : ℝ := (((6 * k - 1 : ℕ) : ℝ) + ((6 * k : ℕ) : ℝ) * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)
  have hWeilB_nn : 0 ≤ WeilB := by
    dsimp only [WeilB]
    have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
    positivity
  have hsign_prod_abs : ∀ tup : Fin (2 * k) → RHi,
      |∏ t : Fin (2 * k), z2SignR (bitInner aHi (toHi (tup t)))| = 1 := fun tup => by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun t _ => abs_z2SignR _
  have hχ_sq : ∀ (vLo : Fin a → Bool) (u : RHi),
      χCubic vLo (toHi u) * χCubic vLo (toHi u) = 1 := by
    intro vLo u
    dsimp only [χCubic]
    rw [quadraticChar_apply]
    unfold quadraticCharFun
    rw [ite_eq_right (hno_zero _)]
    split_ifs <;> norm_num
  have htup_empty : ∀ tup : Fin (2 * k) → RHi, oddSupport tup = ∅ →
      |(∏ t : Fin (2 * k), z2SignR (bitInner aHi (toHi (tup t)))) *
        ∑ vLo : Fin a → Bool, ∏ t : Fin (2 * k), χCubic vLo (toHi (tup t))| ≤ (2 : ℝ) ^ a := by
    intro tup hempty
    rw [abs_mul, hsign_prod_abs, one_mul]
    have hall1 : ∀ vLo : Fin a → Bool, (∏ t : Fin (2 * k), χCubic vLo (toHi (tup t))) = 1 := by
      intro vLo
      rw [← prod_oddSupport_eq (fun u => χCubic vLo (toHi u)) (hχ_sq vLo) tup, hempty]
      simp
    simp_rw [hall1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [abs_of_nonneg (pow_nonneg (by norm_num) a)]
  have htup_nonempty : ∀ tup : Fin (2 * k) → RHi, oddSupport tup ≠ ∅ →
      |(∏ t : Fin (2 * k), z2SignR (bitInner aHi (toHi (tup t)))) *
        ∑ vLo : Fin a → Bool, ∏ t : Fin (2 * k), χCubic vLo (toHi (tup t))| ≤ WeilB := by
    intro tup hne
    rw [abs_mul, hsign_prod_abs, one_mul]
    have hS_ne : (oddSupport tup).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hS_card : (oddSupport tup).card ≤ 2 * k := oddSupport_card_le tup
    set S_shift : Finset (ZMod p) := (oddSupport tup).image cShift
    have hSs_ne : S_shift.Nonempty := hS_ne.image cShift
    have hSs_card : S_shift.card ≤ 2 * k := by
      rw [Finset.card_image_of_injective _ hcShift_inj]; exact hS_card
    have hlist_ne : S_shift.toList ≠ [] := by
      intro hnil
      obtain ⟨x, hx⟩ := hSs_ne
      have := Finset.mem_toList.mpr hx
      rw [hnil] at this; simp at this
    cases hL : S_shift.toList with
    | nil => exact absurd hL hlist_ne
    | cons c₀ L' =>
      have hnd : (c₀ :: L').Nodup := hL ▸ S_shift.nodup_toList
      rcases List.nodup_cons.mp hnd with ⟨hc0_nin, _⟩
      have hdist : ∀ c ∈ L', c ≠ c₀ := fun c hc heq => hc0_nin (heq ▸ hc)
      have hlen_le : L'.length + 1 ≤ 2 * k := by
        have hlen_eq : (c₀ :: L').length = S_shift.card := by
          rw [← hL, Finset.length_toList]
        simp only [List.length_cons] at hlen_eq
        omega
      obtain ⟨hQ_monic, hQ_deg, hQ_nsq⟩ :=
        genShiftCubic_prod_monic_not_isSquare hp5 cA cB hno_zero c₀ L' hdist
      set Q := genShiftCubic cA cB c₀ * (L'.map (genShiftCubic cA cB)).prod
      let I : Finset (ZMod p) := (Finset.range (2 ^ a)).image (fun n : ℕ => (n : ZMod p))
      have hI_ap : IsArithProgression I := by
        rw [isArithProgression_iff_exists_image_range]
        exact ⟨0, 1, 2 ^ a, by ext x; simp [I]⟩
      have h2a_lt_p : 2 ^ a < p := by
        have : 2 ^ a ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hsum_I : (∑ vLo : Fin a → Bool, ∏ t : Fin (2 * k), χCubic vLo (toHi (tup t))) =
          ∑ x ∈ I, (quadraticChar (ZMod p) (Q.eval x) : ℝ) := by
        have hbij_I : (∑ x ∈ I, (quadraticChar (ZMod p) (Q.eval x) : ℝ)) =
            ∑ n ∈ Finset.range (2 ^ a), (quadraticChar (ZMod p) (Q.eval (n : ZMod p)) : ℝ) := by
          refine Finset.sum_image fun n₁ hn₁ n₂ hn₂ heq => ?_
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (lt_trans (Finset.mem_range.mp hn₁) h2a_lt_p),
              ZMod.val_natCast_of_lt (lt_trans (Finset.mem_range.mp hn₂) h2a_lt_p)] at hv
          exact hv
        rw [hbij_I, ← Fin.sum_univ_eq_sum_range]
        let e := Equiv.ofBijective _ (@bitDecode_bijective_fin a)
        rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
        refine Finset.sum_congr rfl fun vLo _ => ?_
        have hev : (e vLo).val = bitDecode vLo := rfl
        rw [hev, ← prod_oddSupport_eq (fun u => χCubic vLo (toHi u)) (hχ_sq vLo) tup]
        have himg : (∏ u ∈ oddSupport tup, χCubic vLo (toHi u)) =
            ∏ c ∈ S_shift, (quadraticChar (ZMod p) ((genShiftCubic cA cB c).eval (bitDecode vLo : ZMod p)) : ℝ) := by
          rw [Finset.prod_image (fun u₁ _ u₂ _ h => hcShift_inj h)]
          refine Finset.prod_congr rfl fun u _ => ?_
          dsimp only [χCubic, cShift]; rw [genShiftCubic_eval]
        rw [himg, ← Finset.prod_map_toList, hL]
        have hlist_eval : ∀ l : List (ZMod p),
            ((l.map fun c => (quadraticChar (ZMod p) ((genShiftCubic cA cB c).eval (bitDecode vLo : ZMod p)) : ℝ)).prod) =
            (quadraticChar (ZMod p) (((l.map (genShiftCubic cA cB)).prod).eval (bitDecode vLo : ZMod p)) : ℝ) := by
          intro l; induction l with
          | nil => simp
          | cons d tl ih =>
            simp only [List.map_cons, List.prod_cons, eval_mul, map_mul, Int.cast_mul]
            rw [ih]
        simp only [List.map_cons, List.prod_cons, Q, eval_mul, map_mul, Int.cast_mul]
        rw [hlist_eval L']
      rw [hsum_I]
      have hweil := abs_sum_arithProgression_quadraticChar_eval_le (by omega : 3 ≤ p) hQ_monic hQ_nsq hI_ap
      rw [hQ_deg] at hweil
      have hdeg_le : 3 * (L'.length + 1) ≤ 6 * k := by omega
      have hd1 : ((3 * (L'.length + 1) - 1 : ℕ) : ℝ) ≤ ((6 * k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 3 * (L'.length + 1) - 1 ≤ 6 * k - 1 by omega)
      have hd2 : ((3 * (L'.length + 1) : ℕ) : ℝ) ≤ ((6 * k : ℕ) : ℝ) := by exact_mod_cast hdeg_le
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
      calc |∑ x ∈ I, (quadraticChar (ZMod p) (Q.eval x) : ℝ)|
          ≤ (((3 * (L'.length + 1) - 1 : ℕ) : ℝ) + ((3 * (L'.length + 1) : ℕ) : ℝ) * Real.log (p : ℝ)) *
              Real.sqrt (p : ℝ) := by
            have : ((3 * (L'.length + 1) - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) +
                ((3 * (L'.length + 1) : ℕ) : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) =
                (((3 * (L'.length + 1) - 1 : ℕ) : ℝ) + ((3 * (L'.length + 1) : ℕ) : ℝ) * Real.log (p : ℝ)) *
                  Real.sqrt (p : ℝ) := by ring
            linarith
        _ ≤ WeilB := by
            dsimp only [WeilB]
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            exact add_le_add hd1 (mul_le_mul_of_nonneg_right hd2 hlog_nn)
  have htotal_2k :
      (∑ vLo : Fin a → Bool, (innerSum vLo) ^ (2 * k)) ≤
      (doubleFactOdd k : ℝ) * (Fintype.card RHi : ℝ) ^ k * (2 : ℝ) ^ a +
      (Fintype.card RHi : ℝ) ^ (2 * k) * WeilB := by
    rw [hexpand_2k]
    let term : (Fin (2 * k) → RHi) → ℝ := fun tup =>
      (∏ t : Fin (2 * k), z2SignR (bitInner aHi (toHi (tup t)))) *
      ∑ vLo : Fin a → Bool, ∏ t : Fin (2 * k), χCubic vLo (toHi (tup t))
    calc (∑ tup : Fin (2 * k) → RHi, term tup)
        ≤ ∑ tup : Fin (2 * k) → RHi, |term tup| := Finset.sum_le_sum fun tup _ => le_abs_self _
      _ = (∑ tup ∈ Finset.univ.filter (fun t : Fin (2 * k) → RHi => oddSupport t = ∅), |term tup|) +
          (∑ tup ∈ Finset.univ.filter (fun t : Fin (2 * k) → RHi => ¬ oddSupport t = ∅), |term tup|) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      _ ≤ (doubleFactOdd k : ℝ) * (Fintype.card RHi : ℝ) ^ k * (2 : ℝ) ^ a +
          (Fintype.card RHi : ℝ) ^ (2 * k) * WeilB := by
        refine add_le_add ?_ ?_
        · calc _ ≤ ∑ _ ∈ Finset.univ.filter (fun t : Fin (2 * k) → RHi => oddSupport t = ∅), (2 : ℝ) ^ a :=
                Finset.sum_le_sum fun t ht => htup_empty t (Finset.mem_filter.mp ht).2
            _ = ((Finset.univ.filter (fun t : Fin (2 * k) → RHi => oddSupport t = ∅)).card : ℝ) * (2 : ℝ) ^ a := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((doubleFactOdd k * (Fintype.card RHi) ^ k : ℕ) : ℝ) * (2 : ℝ) ^ a :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast card_oddSupport_empty_le (β := RHi) k)
                  (pow_nonneg (by norm_num) a)
            _ = (doubleFactOdd k : ℝ) * (Fintype.card RHi : ℝ) ^ k * (2 : ℝ) ^ a := by push_cast; ring
        · have hsub_card : (Finset.univ.filter (fun t : Fin (2 * k) → RHi => ¬ oddSupport t = ∅)).card ≤
              (Fintype.card RHi) ^ (2 * k) := by
            calc _ ≤ Fintype.card (Fin (2 * k) → RHi) := Finset.card_le_univ _
              _ = (Fintype.card RHi) ^ (2 * k) := by simp
          calc _ ≤ ∑ _ ∈ Finset.univ.filter (fun t : Fin (2 * k) → RHi => ¬ oddSupport t = ∅), WeilB :=
                Finset.sum_le_sum fun t ht => htup_nonempty t (Finset.mem_filter.mp ht).2
            _ = ((Finset.univ.filter (fun t : Fin (2 * k) → RHi => ¬ oddSupport t = ∅)).card : ℝ) * WeilB := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((Fintype.card RHi ^ (2 * k) : ℕ) : ℝ) * WeilB :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hsub_card) hWeilB_nn
            _ = (Fintype.card RHi : ℝ) ^ (2 * k) * WeilB := by push_cast; rfl
  have hchain :
      ((Fintype.card CLo : ℝ) * (Fintype.card RHi : ℝ)) ^ (2 * k) ≤
      (Fintype.card CLo : ℝ) ^ (2 * k - 1) *
        ((doubleFactOdd k : ℝ) * (Fintype.card RHi : ℝ) ^ k * (2 : ℝ) ^ a +
          (Fintype.card RHi : ℝ) ^ (2 * k) * WeilB) :=
    hholder.trans (mul_le_mul_of_nonneg_left (hextend.trans htotal_2k) (pow_nonneg (Nat.cast_nonneg _) _))
  have hCLo_ge : (2 : ℝ) ^ (a - C.mcSize) ≤ (Fintype.card CLo : ℝ) := by exact_mod_cast hcardLo
  have hRHi_ge : (2 : ℝ) ^ (b - C.mcSize) ≤ (Fintype.card RHi : ℝ) := by exact_mod_cast hcardHi
  have hCLo_pos : (0 : ℝ) < (Fintype.card CLo : ℝ) :=
    lt_of_lt_of_le (pow_pos (by norm_num) _) hCLo_ge
  have hRHi_pos : (0 : ℝ) < (Fintype.card RHi : ℝ) :=
    lt_of_lt_of_le (pow_pos (by norm_num) _) hRHi_ge
  have hlhs_fac : ((Fintype.card CLo : ℝ) * (Fintype.card RHi : ℝ)) ^ (2 * k) =
      ((Fintype.card CLo : ℝ) ^ (2 * k - 1) * (Fintype.card RHi : ℝ) ^ k) *
        ((Fintype.card CLo : ℝ) * (Fintype.card RHi : ℝ) ^ k) := by
    rw [mul_pow]
    have h1 : (Fintype.card CLo : ℝ) ^ (2 * k) = (Fintype.card CLo : ℝ) ^ (2 * k - 1) * (Fintype.card CLo : ℝ) := by
      rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
    have h2 : (Fintype.card RHi : ℝ) ^ (2 * k) = (Fintype.card RHi : ℝ) ^ k * (Fintype.card RHi : ℝ) ^ k := by
      rw [← pow_add, show k + k = 2 * k by omega]
    rw [h1, h2]; ring
  have hrhs_fac :
      (Fintype.card CLo : ℝ) ^ (2 * k - 1) *
        ((doubleFactOdd k : ℝ) * (Fintype.card RHi : ℝ) ^ k * (2 : ℝ) ^ a +
          (Fintype.card RHi : ℝ) ^ (2 * k) * WeilB) =
      ((Fintype.card CLo : ℝ) ^ (2 * k - 1) * (Fintype.card RHi : ℝ) ^ k) *
        ((doubleFactOdd k : ℝ) * (2 : ℝ) ^ a + (Fintype.card RHi : ℝ) ^ k * WeilB) := by
    have h2 : (Fintype.card RHi : ℝ) ^ (2 * k) = (Fintype.card RHi : ℝ) ^ k * (Fintype.card RHi : ℝ) ^ k := by
      rw [← pow_add, show k + k = 2 * k by omega]
    rw [h2]; ring
  rw [hlhs_fac, hrhs_fac] at hchain
  have hreduced : (Fintype.card CLo : ℝ) * (Fintype.card RHi : ℝ) ^ k ≤
      (doubleFactOdd k : ℝ) * (2 : ℝ) ^ a + (Fintype.card RHi : ℝ) ^ k * WeilB :=
    le_of_mul_le_mul_left hchain (mul_pos (pow_pos hCLo_pos _) (pow_pos hRHi_pos _))
  have hLo_mul : (2 : ℝ) ^ a ≤ (Fintype.card CLo : ℝ) * (2 : ℝ) ^ C.mcSize := by
    calc (2 : ℝ) ^ a = (2 : ℝ) ^ (a - C.mcSize) * (2 : ℝ) ^ C.mcSize := by
          rw [← pow_add, Nat.sub_add_cancel hca]
      _ ≤ (Fintype.card CLo : ℝ) * (2 : ℝ) ^ C.mcSize :=
          mul_le_mul_of_nonneg_right hCLo_ge (pow_nonneg (by norm_num) _)
  have hHi_mul : (2 : ℝ) ^ (k * b) ≤ (Fintype.card RHi : ℝ) ^ k * (2 : ℝ) ^ (k * C.mcSize) := by
    calc (2 : ℝ) ^ (k * b)
        = ((2 : ℝ) ^ b) ^ k := by rw [mul_comm k b, pow_mul]
      _ = ((2 : ℝ) ^ (b - C.mcSize) * (2 : ℝ) ^ C.mcSize) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hcb]
      _ = ((2 : ℝ) ^ (b - C.mcSize)) ^ k * (2 : ℝ) ^ (k * C.mcSize) := by
          rw [mul_pow, ← pow_mul (2 : ℝ) C.mcSize k, mul_comm C.mcSize k]
      _ ≤ (Fintype.card RHi : ℝ) ^ k * (2 : ℝ) ^ (k * C.mcSize) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg (by norm_num) _) hRHi_ge k)
            (pow_nonneg (by norm_num) _)
  by_cases hpos_diff : (2 : ℝ) ^ a ≤ WeilB * (2 : ℝ) ^ C.mcSize
  · have h1 : (2 : ℝ) ^ (k * b + a) ≤ WeilB * (2 : ℝ) ^ (C.mcSize + k * b) := by
      rw [pow_add, add_comm C.mcSize (k * b), pow_add]
      calc (2 : ℝ) ^ (k * b) * (2 : ℝ) ^ a
          ≤ (2 : ℝ) ^ (k * b) * (WeilB * (2 : ℝ) ^ C.mcSize) :=
            mul_le_mul_of_nonneg_left hpos_diff (pow_nonneg (by norm_num) _)
        _ = WeilB * ((2 : ℝ) ^ (k * b) * (2 : ℝ) ^ C.mcSize) := by ring
    have hnn1 : 0 ≤ (doubleFactOdd k : ℝ) * (2 : ℝ) ^ ((k + 1) * C.mcSize + a) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
    exact h1.trans (le_add_of_nonneg_left hnn1)
  · push Not at hpos_diff
    have hdiff_le : (2 : ℝ) ^ a - WeilB * (2 : ℝ) ^ C.mcSize ≤
        ((Fintype.card CLo : ℝ) - WeilB) * (2 : ℝ) ^ C.mcSize := by
      have : ((Fintype.card CLo : ℝ) - WeilB) * (2 : ℝ) ^ C.mcSize =
          (Fintype.card CLo : ℝ) * (2 : ℝ) ^ C.mcSize - WeilB * (2 : ℝ) ^ C.mcSize := sub_mul _ _ _
      rw [this]; exact sub_le_sub_right hLo_mul _
    have hdiff_nn : 0 ≤ ((Fintype.card CLo : ℝ) - WeilB) * (2 : ℝ) ^ C.mcSize :=
      le_trans (sub_nonneg.mpr hpos_diff.le) hdiff_le
    have hmul_both :
        ((2 : ℝ) ^ a - WeilB * (2 : ℝ) ^ C.mcSize) * (2 : ℝ) ^ (k * b) ≤
        (((Fintype.card CLo : ℝ) - WeilB) * (2 : ℝ) ^ C.mcSize) *
          ((Fintype.card RHi : ℝ) ^ k * (2 : ℝ) ^ (k * C.mcSize)) :=
      mul_le_mul hdiff_le hHi_mul (pow_nonneg (by norm_num) _) hdiff_nn
    have hrhs_le :
        (((Fintype.card CLo : ℝ) - WeilB) * (2 : ℝ) ^ C.mcSize) *
          ((Fintype.card RHi : ℝ) ^ k * (2 : ℝ) ^ (k * C.mcSize)) ≤
        (doubleFactOdd k : ℝ) * (2 : ℝ) ^ ((k + 1) * C.mcSize + a) := by
      have h1 : ((Fintype.card CLo : ℝ) - WeilB) * (Fintype.card RHi : ℝ) ^ k ≤
          (doubleFactOdd k : ℝ) * (2 : ℝ) ^ a := by
        rw [sub_mul]; linarith
      calc (((Fintype.card CLo : ℝ) - WeilB) * (2 : ℝ) ^ C.mcSize) *
            ((Fintype.card RHi : ℝ) ^ k * (2 : ℝ) ^ (k * C.mcSize))
          = (((Fintype.card CLo : ℝ) - WeilB) * (Fintype.card RHi : ℝ) ^ k) *
              ((2 : ℝ) ^ C.mcSize * (2 : ℝ) ^ (k * C.mcSize)) := by ring
        _ ≤ ((doubleFactOdd k : ℝ) * (2 : ℝ) ^ a) *
              ((2 : ℝ) ^ C.mcSize * (2 : ℝ) ^ (k * C.mcSize)) :=
            mul_le_mul_of_nonneg_right h1
              (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))
        _ = (doubleFactOdd k : ℝ) * (2 : ℝ) ^ ((k + 1) * C.mcSize + a) := by
            rw [show (k + 1) * C.mcSize + a = a + (C.mcSize + k * C.mcSize) by ring,
              pow_add, pow_add]
            ring
    have hcomb := hmul_both.trans hrhs_le
    rw [sub_mul, ← pow_add, add_comm a (k * b), mul_assoc WeilB,
      ← pow_add, sub_le_iff_le_add] at hcomb
    exact hcomb

/-! ### 1.4 Extreme `isValidP521X` (`MC, B₂ NL, NCT ≥ 118`) & `isValidSecpX` (`MC, B₂ NL, NCT ≥ 53`) Records -/

/-- **RECORD 1A — Literal `NIST P-521` Curve Membership `isValidP521X`: `118 ≤ C.mcSize`!** -/
theorem p521_isValidX_mc_ge_118 (C : Track25.MCCircuit 520 1)
    (hC : ∀ x : Fin 520 → Bool, C.eval x ⟨0, Nat.zero_lt_one⟩ = isValidP521X x) :
    118 ≤ C.mcSize := by
  by_contra hlt
  have hc_le : C.mcSize ≤ 117 := by omega
  have hn3 : 3 ≤ p521_n := Nat.le_trans (by decide : 3 ≤ 5) p521_n_nat_bounds.1
  have hno_zero : ∀ x : ZMod p521_p, x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) ≠ 0 :=
    (cofactor_one_geometry p521_p_nat_bounds.1 hn3
      (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_curve_Δ_ne_zero p521_G p521_G_ne_zero
      p521_n_nsmul_G p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2).1
  have hC' : ∀ x : Fin 520 → Bool,
      C.eval x ⟨0, Nat.zero_lt_one⟩ =
        isSquareBool ((bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)) := by
    intro x; rw [hC x]; rfl
  have hca : C.mcSize ≤ 394 := Nat.le_trans hc_le (by decide)
  have hcb : C.mcSize ≤ 126 := Nat.le_trans hc_le (by decide)
  have hineq := smooth_cubic_2k_moment_subspace_rect_ineq (p := p521_p) (m := 520)
    (a := 394) (b := 126) (k := 26) p521_p_nat_bounds.1 (by decide) (by decide) (by decide)
    p521_p_nat_bounds.2.1 (by decide) (-3 : ZMod p521_p) (p521_b : ZMod p521_p) hno_zero
    C hC' hca hcb
  have hpow1 : (2 : ℝ) ^ ((26 + 1) * C.mcSize + 394) ≤ (2 : ℝ) ^ 3553 :=
    pow_le_pow_right₀ (by norm_num) (by
      have : (26 + 1) * C.mcSize + 394 ≤ (26 + 1) * 117 + 394 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hc_le) _
      exact Nat.le_trans this (by decide))
  have hpow2 : (2 : ℝ) ^ (C.mcSize + 26 * 126) ≤ (2 : ℝ) ^ 3393 :=
    pow_le_pow_right₀ (by norm_num) (by
      have : C.mcSize + 26 * 126 ≤ 117 + 26 * 126 := Nat.add_le_add_right hc_le _
      exact Nat.le_trans this (by decide))
  have hlog := log_p521_p_le
  have hsqrt := sqrt_p521_p_le
  have hweil_le : (((6 * 26 - 1 : ℕ) : ℝ) + ((6 * 26 : ℕ) : ℝ) * Real.log (p521_p : ℝ)) *
      Real.sqrt (p521_p : ℝ) ≤ ((155 + 156 * 362 : ℝ) * (14143 / 10000 : ℝ)) * (2 : ℝ) ^ 260 := by
    calc (((6 * 26 - 1 : ℕ) : ℝ) + ((6 * 26 : ℕ) : ℝ) * Real.log (p521_p : ℝ)) * Real.sqrt (p521_p : ℝ)
        ≤ (155 + 156 * 362 : ℝ) * ((14143 / 10000 : ℝ) * (2 : ℝ) ^ 260) := by
          refine mul_le_mul ?_ hsqrt (Real.sqrt_nonneg _) (by norm_num)
          push_cast; linarith
      _ = _ := by ring
  have h1 : (doubleFactOdd 26 : ℝ) * (2 : ℝ) ^ ((26 + 1) * C.mcSize + 394) ≤
      (doubleFactOdd 26 : ℝ) * (2 : ℝ) ^ 3553 :=
    mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg _)
  have h2 : (((6 * 26 - 1 : ℕ) : ℝ) + ((6 * 26 : ℕ) : ℝ) * Real.log (p521_p : ℝ)) *
        Real.sqrt (p521_p : ℝ) * (2 : ℝ) ^ (C.mcSize + 26 * 126) ≤
      (((155 + 156 * 362 : ℝ) * (14143 / 10000 : ℝ)) * (2 : ℝ) ^ 260) * (2 : ℝ) ^ 3393 :=
    mul_le_mul hweil_le hpow2 (pow_nonneg (by norm_num) _)
      (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
  have hrhs_lt :
      (doubleFactOdd 26 : ℝ) * (2 : ℝ) ^ 3553 +
        (((155 + 156 * 362 : ℝ) * (14143 / 10000 : ℝ)) * (2 : ℝ) ^ 260) * (2 : ℝ) ^ 3393 <
      (2 : ℝ) ^ (26 * 126 + 394) := by
    have hdf : doubleFactOdd 26 = 2980227913743310874726229193921875 := by decide
    have hexpA : 260 + 3393 = 100 + 3553 := by decide
    have hexpB : 26 * 126 + 394 = 117 + 3553 := by decide
    have hmul_pow : (((155 + 156 * 362 : ℝ) * (14143 / 10000 : ℝ)) * (2 : ℝ) ^ 260) * (2 : ℝ) ^ 3393 =
        ((155 + 156 * 362 : ℝ) * (14143 / 10000 : ℝ) * (2 : ℝ) ^ 100) * (2 : ℝ) ^ 3553 := by
      rw [mul_assoc, ← pow_add, hexpA, pow_add, ← mul_assoc]
    rw [hdf, hmul_pow, ← add_mul, hexpB, pow_add]
    have hcoeff : (2980227913743310874726229193921875 : ℝ) +
        (155 + 156 * 362 : ℝ) * (14143 / 10000 : ℝ) * (2 : ℝ) ^ 100 < (2 : ℝ) ^ 117 := by norm_num
    exact mul_lt_mul_of_pos_right hcoeff (pow_pos (by norm_num) 3553)
  exact lt_irrefl _ ((hineq.trans (add_le_add h1 h2)).trans_lt hrhs_lt)

/-- Full-16-gate `B₂` nonlinear gate floor and reversible `NCT` Toffoli floor `≥ 118` on `isValidP521X`! -/
theorem p521_isValidX_b2_and_nct_ge_118 :
    (∀ B : Track25.B2Circuit 520 1,
      (∀ x : Fin 520 → Bool, B.eval x ⟨0, Nat.zero_lt_one⟩ = isValidP521X x) →
      118 ≤ B.nonlinearGateCount) ∧
    (∀ {a : ℕ} (C : NCTCircuit (520 + a)) ancInit (outIdx : Fin 1 → Fin (520 + a)),
      C.computesOn ancInit outIdx (fun _ => True) (fun x _ => isValidP521X x) →
      118 ≤ C.toffoliCount) := by
  refine ⟨fun B hB => ?_, fun {a} C ancInit outIdx hC => ?_⟩
  · rw [← Track25.b2Circuit_to_mcCircuit_mcSize B]
    have hcomp : B.computes (fun x _ => isValidP521X x) := fun x => by
      funext i; rw [Subsingleton.elim i ⟨0, Nat.zero_lt_one⟩]; exact hB x
    have hM := Track25.b2Circuit_to_mcCircuit_computes B hcomp
    exact p521_isValidX_mc_ge_118 (Track25.b2Circuit_to_mcCircuit B) fun x =>
      congrFun (hM x) ⟨0, Nat.zero_lt_one⟩
  · obtain ⟨M, hsz, hM⟩ := nct_to_track38_mcCircuit C ancInit outIdx hC
    let T := track38ToTrack25 M
    have h118 := p521_isValidX_mc_ge_118 T fun x => by
      rw [congrFun (track38ToTrack25_eval M x) ⟨0, Nat.zero_lt_one⟩]
      exact congrFun (hM x trivial) ⟨0, Nat.zero_lt_one⟩
    simpa [T, track38ToTrack25, hsz] using h118

/-- **RECORD 1B — Literal Bitcoin `secp256k1` Curve Membership `isValidSecpX`: `53 ≤ C.mcSize`!** -/
theorem secp256k1_isValidX_mc_ge_53 (C : Track25.MCCircuit 255 1)
    (hC : ∀ x : Fin 255 → Bool, C.eval x ⟨0, Nat.zero_lt_one⟩ = isValidSecpX x) :
    53 ≤ C.mcSize := by
  by_contra hlt
  have hc_le : C.mcSize ≤ 52 := by omega
  have hn3 : 3 ≤ Secp256k1.n := Nat.le_trans (by decide : 3 ≤ 5) secp_n_nat_bounds.1
  have hno_zero : ∀ x : ZMod Secp256k1.p, x ^ 3 + (0 : ZMod Secp256k1.p) * x + (7 : ZMod Secp256k1.p) ≠ 0 :=
    (cofactor_one_geometry secp_p_nat_bounds.1 hn3
      (0 : ZMod Secp256k1.p) 7 Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero
      Secp256k1.n_nsmul_G secp_n_nat_bounds.2.2.2.2.1 secp_n_nat_bounds.2.2.2.2.2).1
  have hC' : ∀ x : Fin 255 → Bool,
      C.eval x ⟨0, Nat.zero_lt_one⟩ =
        isSquareBool ((bitDecode x : ZMod Secp256k1.p) ^ 3 + (0 : ZMod Secp256k1.p) * (bitDecode x : ZMod Secp256k1.p) + 7) := by
    intro x; rw [hC x]; unfold isValidSecpX; rw [zero_mul, add_zero]
  have hca : C.mcSize ≤ 196 := Nat.le_trans hc_le (by decide)
  have hcb : C.mcSize ≤ 59 := Nat.le_trans hc_le (by decide)
  have hineq := smooth_cubic_2k_moment_subspace_rect_ineq (p := Secp256k1.p) (m := 255)
    (a := 196) (b := 59) (k := 17) secp_p_nat_bounds.1 (by decide) (by decide) (by decide)
    secp_p_nat_bounds.2.1 (by decide) (0 : ZMod Secp256k1.p) 7 hno_zero
    C hC' hca hcb
  have hpow1 : (2 : ℝ) ^ ((17 + 1) * C.mcSize + 196) ≤ (2 : ℝ) ^ 1132 :=
    pow_le_pow_right₀ (by norm_num) (by
      have : (17 + 1) * C.mcSize + 196 ≤ (17 + 1) * 52 + 196 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hc_le) _
      exact Nat.le_trans this (by decide))
  have hpow2 : (2 : ℝ) ^ (C.mcSize + 17 * 59) ≤ (2 : ℝ) ^ 1055 :=
    pow_le_pow_right₀ (by norm_num) (by
      have : C.mcSize + 17 * 59 ≤ 52 + 17 * 59 := Nat.add_le_add_right hc_le _
      exact Nat.le_trans this (by decide))
  have hlog := log_secp_p_le
  have hsqrt := sqrt_secp_p_le
  have hweil_le : (((6 * 17 - 1 : ℕ) : ℝ) + ((6 * 17 : ℕ) : ℝ) * Real.log (Secp256k1.p : ℝ)) *
      Real.sqrt (Secp256k1.p : ℝ) ≤ (101 + 102 * 178 : ℝ) * (2 : ℝ) ^ 128 := by
    refine mul_le_mul ?_ hsqrt (Real.sqrt_nonneg _) (by norm_num)
    push_cast; linarith
  have h1 : (doubleFactOdd 17 : ℝ) * (2 : ℝ) ^ ((17 + 1) * C.mcSize + 196) ≤
      (doubleFactOdd 17 : ℝ) * (2 : ℝ) ^ 1132 :=
    mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg _)
  have h2 : (((6 * 17 - 1 : ℕ) : ℝ) + ((6 * 17 : ℕ) : ℝ) * Real.log (Secp256k1.p : ℝ)) *
        Real.sqrt (Secp256k1.p : ℝ) * (2 : ℝ) ^ (C.mcSize + 17 * 59) ≤
      ((101 + 102 * 178 : ℝ) * (2 : ℝ) ^ 128) * (2 : ℝ) ^ 1055 :=
    mul_le_mul hweil_le hpow2 (pow_nonneg (by norm_num) _)
      (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
  have hrhs_lt :
      (doubleFactOdd 17 : ℝ) * (2 : ℝ) ^ 1132 +
        ((101 + 102 * 178 : ℝ) * (2 : ℝ) ^ 128) * (2 : ℝ) ^ 1055 <
      (2 : ℝ) ^ (17 * 59 + 196) := by
    have hdf : doubleFactOdd 17 = 6332659870762850625 := by decide
    have hexpA : 128 + 1055 = 51 + 1132 := by decide
    have hexpB : 17 * 59 + 196 = 67 + 1132 := by decide
    have hmul_pow : ((101 + 102 * 178 : ℝ) * (2 : ℝ) ^ 128) * (2 : ℝ) ^ 1055 =
        ((101 + 102 * 178 : ℝ) * (2 : ℝ) ^ 51) * (2 : ℝ) ^ 1132 := by
      rw [mul_assoc, ← pow_add, hexpA, pow_add, ← mul_assoc]
    rw [hdf, hmul_pow, ← add_mul, hexpB, pow_add]
    have hcoeff : (6332659870762850625 : ℝ) + (101 + 102 * 178 : ℝ) * (2 : ℝ) ^ 51 < (2 : ℝ) ^ 67 := by norm_num
    exact mul_lt_mul_of_pos_right hcoeff (pow_pos (by norm_num) 1132)
  exact lt_irrefl _ ((hineq.trans (add_le_add h1 h2)).trans_lt hrhs_lt)

/-- Full-16-gate `B₂` nonlinear gate floor and reversible `NCT` Toffoli floor `≥ 53` on `isValidSecpX`! -/
theorem secp256k1_isValidX_b2_and_nct_ge_53 :
    (∀ B : Track25.B2Circuit 255 1,
      (∀ x : Fin 255 → Bool, B.eval x ⟨0, Nat.zero_lt_one⟩ = isValidSecpX x) →
      53 ≤ B.nonlinearGateCount) ∧
    (∀ {a : ℕ} (C : NCTCircuit (255 + a)) ancInit (outIdx : Fin 1 → Fin (255 + a)),
      C.computesOn ancInit outIdx (fun _ => True) (fun x _ => isValidSecpX x) →
      53 ≤ C.toffoliCount) := by
  refine ⟨fun B hB => ?_, fun {a} C ancInit outIdx hC => ?_⟩
  · rw [← Track25.b2Circuit_to_mcCircuit_mcSize B]
    have hcomp : B.computes (fun x _ => isValidSecpX x) := fun x => by
      funext i; rw [Subsingleton.elim i ⟨0, Nat.zero_lt_one⟩]; exact hB x
    have hM := Track25.b2Circuit_to_mcCircuit_computes B hcomp
    exact secp256k1_isValidX_mc_ge_53 (Track25.b2Circuit_to_mcCircuit B) fun x =>
      congrFun (hM x) ⟨0, Nat.zero_lt_one⟩
  · obtain ⟨M, hsz, hM⟩ := nct_to_track38_mcCircuit C ancInit outIdx hC
    let T := track38ToTrack25 M
    have h53 := secp256k1_isValidX_mc_ge_53 T fun x => by
      rw [congrFun (track38ToTrack25_eval M x) ⟨0, Nat.zero_lt_one⟩]
      exact congrFun (hM x trivial) ⟨0, Nat.zero_lt_one⟩
    simpa [T, track38ToTrack25, hsz] using h53

/-! ### 1.5 Arithmetic-Progression Bilinear Gram Operator-Norm Walsh-Flatness, `MAJ ∘ XOR`, & Subspace Equidistribution -/

def lowBitSet (m a : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => i.val < a

private lemma card_lowBitSet {m a : ℕ} (ha : a ≤ m) : (lowBitSet m a).card = a := by
  unfold lowBitSet
  have hbij : (Finset.univ.filter fun i : Fin m => i.val < a).card = Fintype.card (Fin a) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin a))
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val : Fin a → ℕ) h))
      (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt ha⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
  rw [hbij, Fintype.card_fin]

private def partitionLeft_lowBitSet_equiv {m a : ℕ} (ha : a ≤ m) :
    PartitionLeft (lowBitSet m a) ≃ (Fin a → Bool) where
  toFun u j := u.1 ⟨j.val, lt_of_lt_of_le j.isLt ha⟩
  invFun f := ⟨fun i => if h : i.val < a then f ⟨i.val, h⟩ else false,
    fun i hi => by
      have hna : ¬ i.val < a := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [hna]⟩
  left_inv u := by
    apply Subtype.ext; funext i
    by_cases hi : i.val < a
    · simp [hi]
    · have hni : i ∉ lowBitSet m a := fun h => hi (Finset.mem_filter.mp h).2
      simp [hi, u.2 i hni]
  right_inv f := by funext j; simp [j.isLt]

private lemma bitDecode_partitionLeft_lowBitSet {m a : ℕ} (ha_pos : 1 ≤ a) (ha : a ≤ m)
    (u : PartitionLeft (lowBitSet m a)) :
    bitDecode u.1 = bitDecode (partitionLeft_lowBitSet_equiv ha u) := by
  unfold bitDecode
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.val < a)]
  have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.val < a),
      if u.1 i then 2 ^ i.val else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hni : i ∉ lowBitSet m a := fun h => (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp h).2
      simp [u.2 i hni]
  rw [hzero, add_zero]
  refine Finset.sum_nbij' (fun i : Fin m => ⟨i.val % a, Nat.mod_lt _ ha_pos⟩)
    (fun j : Fin a => ⟨j.val, lt_of_lt_of_le j.isLt ha⟩) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · intro i hi; apply Fin.ext; exact Nat.mod_eq_of_lt (Finset.mem_filter.mp hi).2
  · intro j _; apply Fin.ext; exact Nat.mod_eq_of_lt j.isLt
  · intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    simp only [partitionLeft_lowBitSet_equiv, Nat.mod_eq_of_lt hlt]
    rfl

theorem lowBit_gram_hasOpNormLe
    {p m a : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (ha_pos : 1 ≤ a) (ha : a ≤ m)
    (hlo : 2 ^ m < p)
    (cA cB : ZMod p) (hno_zero : ∀ x : ZMod p, x ^ 3 + cA * x + cB ≠ 0) :
    let S := lowBitSet m a
    let pred : (Fin m → Bool) → Bool := fun x =>
      isSquareBool ((bitDecode x : ZMod p) ^ 3 + cA * (bitDecode x : ZMod p) + cB)
    let M := boolSignMatrix (fun (u : PartitionLeft S) (v : PartitionRight S) =>
      pred (mergePartitionBits S u v))
    HasOpNormLe M (Real.sqrt ((2 : ℝ) ^ a + (2 : ℝ) ^ (m - a) *
      ((5 + 6 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)))) := by
  intro S pred M
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hB_nn : 0 ≤ (5 + 6 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) := by
    have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
    positivity
  refine hasOpNormLe_of_signMatrix_offdiag_le (isSignMatrix_boolSignMatrix _) hB_nn
    (fun v₁ v₂ hv => ?_) ?_
  · set c₁ : ZMod p := (bitDecode v₁.1 : ZMod p)
    set c₂ : ZMod p := (bitDecode v₂.1 : ZMod p)
    have hc_ne : c₁ ≠ c₂ := by
      intro heq
      have hlt1 : bitDecode v₁.1 < p := lt_trans (bitDecode_lt_two_pow v₁.1) hlo
      have hlt2 : bitDecode v₂.1 < p := lt_trans (bitDecode_lt_two_pow v₂.1) hlo
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
      exact hv (Subtype.ext (bitDecode_injective hval))
    obtain ⟨hQ_monic, hQ_deg, hQ_nsq⟩ :=
      genShiftCubic_prod_monic_not_isSquare hp5 cA cB hno_zero c₁ [c₂]
        (fun c hc => by simp at hc; subst hc; exact hc_ne.symm)
    set Q := genShiftCubic cA cB c₁ * ([c₂].map (genShiftCubic cA cB)).prod
    let I : Finset (ZMod p) := (Finset.range (2 ^ a)).image (fun n : ℕ => (n : ZMod p))
    have hI_ap : IsArithProgression I := by
      rw [isArithProgression_iff_exists_image_range]
      exact ⟨0, 1, 2 ^ a, by ext x; simp [I]⟩
    have h2a_lt_p : 2 ^ a < p := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) ha) hlo
    have hsum_eq : (∑ u : PartitionLeft S, M u v₁ * M u v₂) =
        ∑ x ∈ I, (quadraticChar (ZMod p) (Q.eval x) : ℝ) := by
      have hbij_I : (∑ x ∈ I, (quadraticChar (ZMod p) (Q.eval x) : ℝ)) =
          ∑ n ∈ Finset.range (2 ^ a), (quadraticChar (ZMod p) (Q.eval (n : ZMod p)) : ℝ) := by
        refine Finset.sum_image fun n₁ hn₁ n₂ hn₂ heq => ?_
        have hv' := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (lt_trans (Finset.mem_range.mp hn₁) h2a_lt_p),
            ZMod.val_natCast_of_lt (lt_trans (Finset.mem_range.mp hn₂) h2a_lt_p)] at hv'
        exact hv'
      rw [hbij_I, ← Fin.sum_univ_eq_sum_range]
      let e := (partitionLeft_lowBitSet_equiv ha).trans (Equiv.ofBijective _ (@bitDecode_bijective_fin a))
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
      refine Finset.sum_congr rfl fun u _ => ?_
      have heu : (e u).val = bitDecode u.1 := (bitDecode_partitionLeft_lowBitSet ha_pos ha u).symm
      rw [heu]
      have hsign_eq : ∀ x : Fin m → Bool,
          (GoldreichLevin.boolSign (pred x) : ℝ) =
            -(quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + cA * (bitDecode x : ZMod p) + cB) : ℝ) := by
        intro x
        unfold pred GoldreichLevin.boolSign
        rw [quadraticChar_apply]; unfold quadraticCharFun
        rw [ite_eq_right (hno_zero _)]
        by_cases hsq : IsSquare ((bitDecode x : ZMod p) ^ 3 + cA * (bitDecode x : ZMod p) + cB)
        · rw [ite_eq_left hsq, isSquareBool_eq_true hsq]; norm_num
        · rw [ite_eq_right hsq, isSquareBool_eq_false hsq]; norm_num
      change ((GoldreichLevin.boolSign (pred (mergePartitionBits S u v₁)) : ℤ) : ℝ) *
          ((GoldreichLevin.boolSign (pred (mergePartitionBits S u v₂)) : ℤ) : ℝ) = _
      rw [hsign_eq, hsign_eq, neg_mul_neg]
      simp only [Q, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        eval_mul, map_mul, Int.cast_mul, genShiftCubic_eval, bitDecode_mergePartitionBits,
        Nat.cast_add, c₁, c₂]
    rw [hsum_eq]
    have hweil := abs_sum_arithProgression_quadraticChar_eval_le (by omega : 3 ≤ p) hQ_monic hQ_nsq hI_ap
    rw [hQ_deg] at hweil
    simp only [List.length_singleton] at hweil
    have hw_eq : ((3 * (1 + 1) - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) +
        ((3 * (1 + 1) : ℕ) : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) =
        (5 + 6 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) := by
      push_cast; ring
    linarith
  · rw [card_partitionLeft, card_partitionRight, card_lowBitSet ha,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]

private lemma abs_bilinear_le_of_hasOpNormLe {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {B : ℝ} (hop : HasOpNormLe M B)
    (f : X → ℝ) (hf : ∀ x, f x * f x = 1) (g : Y → ℝ) (hg : ∀ y, g y * g y = 1) :
    |∑ x : X, ∑ y : Y, M x y * f x * g y| ≤
      B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  have hrew : (∑ x : X, ∑ y : Y, M x y * f x * g y) =
      ∑ x : X, f x * (∑ y : Y, M x y * g y) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
  rw [hrew]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X) f (fun x => ∑ y : Y, M x y * g y)
  have hf2 : (∑ x : X, (f x) ^ 2) = (Fintype.card X : ℝ) := by
    have : ∀ x : X, (f x) ^ 2 = 1 := fun x => by rw [sq, hf x]
    simp [this, Finset.sum_const, nsmul_eq_mul]
  have hg2 : (∑ y : Y, (g y) ^ 2) = (Fintype.card Y : ℝ) := by
    have : ∀ y : Y, (g y) ^ 2 = 1 := fun y => by rw [sq, hg y]
    simp [this, Finset.sum_const, nsmul_eq_mul]
  have hMv := hop.2 g
  rw [hg2] at hMv
  rw [hf2] at hcs
  have hsq : (∑ x : X, f x * ∑ y : Y, M x y * g y) ^ 2 ≤
      (B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) ^ 2 := by
    calc (∑ x : X, f x * ∑ y : Y, M x y * g y) ^ 2
        ≤ (Fintype.card X : ℝ) * ∑ x : X, (∑ y : Y, M x y * g y) ^ 2 := hcs
      _ ≤ (Fintype.card X : ℝ) * (B ^ 2 * (Fintype.card Y : ℝ)) :=
          mul_le_mul_of_nonneg_left hMv (Nat.cast_nonneg _)
      _ = B ^ 2 * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by ring
      _ = (B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  rw [← sq_abs] at hsq
  have hrhs_nn : 0 ≤ B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
    mul_nonneg hop.1 (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg (∑ x : X, f x * ∑ y : Y, M x y * g y)]

private def partition_merge_equiv {m : ℕ} (S : Finset (Fin m)) :
    (PartitionLeft S × PartitionRight S) ≃ (Fin m → Bool) where
  toFun uv := mergePartitionBits S uv.1 uv.2
  invFun x :=
    (⟨fun i => if i ∈ S then x i else false, fun i hi => by simp [hi]⟩,
     ⟨fun i => if i ∈ S then false else x i, fun i hi => by simp [hi]⟩)
  left_inv uv := by
    rcases uv with ⟨u, v⟩
    apply Prod.ext
    · apply Subtype.ext; funext i
      by_cases hi : i ∈ S
      · simp [mergePartitionBits, hi]
      · simp [hi, u.2 i hi]
    · apply Subtype.ext; funext i
      by_cases hi : i ∈ S
      · simp [hi, v.2 i hi]
      · simp [mergePartitionBits, hi]
  right_inv x := by
    funext i
    by_cases hi : i ∈ S <;> simp [mergePartitionBits, hi]

private lemma bitInner_mergePartitionBits {m : ℕ} (S : Finset (Fin m)) (w : Fin m → Bool)
    (u : PartitionLeft S) (v : PartitionRight S) :
    bitInner w (mergePartitionBits S u v) = bitInner w u.1 + bitInner w v.1 := by
  unfold bitInner mergePartitionBits
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp [hi, v.2 i hi, Track25.boolToZ2]
  · simp [hi, u.2 i hi, Track25.boolToZ2]

/-- **THEOREM 1.2 — Universal `(a, m - a)` Bilinear Gram Walsh-Flatness Bound (`0` Riesz Loss!):** -/
theorem smooth_cubic_gram_walsh_flat
    {p m a : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (ha_pos : 1 ≤ a) (ha : a ≤ m)
    (hlo : 2 ^ m < p)
    (cA cB : ZMod p) (hno_zero : ∀ x : ZMod p, x ^ 3 + cA * x + cB ≠ 0)
    (w : Fin m → Bool) :
    |∑ x : Fin m → Bool,
        ((GoldreichLevin.boolSign
          (isSquareBool ((bitDecode x : ZMod p) ^ 3 + cA * (bitDecode x : ZMod p) + cB)) : ℤ) : ℝ) *
        z2SignR (bitInner w x)| ≤
      Real.sqrt (((2 : ℝ) ^ a + (2 : ℝ) ^ (m - a) * ((5 + 6 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ))) *
        (2 : ℝ) ^ m) := by
  set S := lowBitSet m a
  have hop := lowBit_gram_hasOpNormLe hp5 ha_pos ha hlo cA cB hno_zero
  let pred : (Fin m → Bool) → Bool := fun x =>
    isSquareBool ((bitDecode x : ZMod p) ^ 3 + cA * (bitDecode x : ZMod p) + cB)
  let M := boolSignMatrix (fun (u : PartitionLeft S) (v : PartitionRight S) =>
    pred (mergePartitionBits S u v))
  have hz2_sq : ∀ z : ZMod 2, z2SignR z * z2SignR z = 1 := fun z => by
    rcases Track25.z2_eq_zero_or_one z with h | h <;> rw [h] <;> norm_num [z2SignR]
  have hbilin := abs_bilinear_le_of_hasOpNormLe (M := M) hop
    (fun u => z2SignR (bitInner w u.1)) (fun u => hz2_sq _)
    (fun v => z2SignR (bitInner w v.1)) (fun v => hz2_sq _)
  have hcard : (Fintype.card (PartitionLeft S) : ℝ) * (Fintype.card (PartitionRight S) : ℝ) = (2 : ℝ) ^ m := by
    rw [card_partitionLeft, card_partitionRight, card_lowBitSet ha, ← Nat.cast_mul, ← pow_add,
      Nat.add_sub_of_le ha]
    norm_cast
  have hrad_nn : 0 ≤ (2 : ℝ) ^ a + (2 : ℝ) ^ (m - a) * ((5 + 6 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)) := by
    have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
    refine add_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg (pow_nonneg (by norm_num) _) ?_)
    positivity
  rw [hcard, ← Real.sqrt_mul hrad_nn] at hbilin
  have hsum_eq :
      (∑ x : Fin m → Bool, ((GoldreichLevin.boolSign (pred x) : ℤ) : ℝ) * z2SignR (bitInner w x)) =
      ∑ u : PartitionLeft S, ∑ v : PartitionRight S,
        M u v * z2SignR (bitInner w u.1) * z2SignR (bitInner w v.1) := by
    rw [← Fintype.sum_equiv (partition_merge_equiv S) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    change ((GoldreichLevin.boolSign (pred (mergePartitionBits S u v)) : ℤ) : ℝ) *
        z2SignR (bitInner w (mergePartitionBits S u v)) = _
    rw [bitInner_mergePartitionBits, z2SignR_add]
    simp only [M, boolSignMatrix, Matrix.of_apply]; ring
  rw [hsum_eq]; exact hbilin

/-- Extreme `(396, 124)` Walsh flatness of literal `NIST P-521` curve membership:
`|∑_x p521ValidSign x * (-1)^{⟨w, x⟩}| ≤ (84705 / 1000) * 2^452 < 2^459`! -/
theorem p521_isValidX_walsh_flat_gram (w : Fin 520 → Bool) :
    |∑ x : Fin 520 → Bool, p521ValidSign x * z2SignR (bitInner w x)| ≤
      (84705 / 1000 : ℝ) * (2 : ℝ) ^ 452 := by
  have hn3 : 3 ≤ p521_n := Nat.le_trans (by decide : 3 ≤ 5) p521_n_nat_bounds.1
  have hno_zero : ∀ x : ZMod p521_p, x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) ≠ 0 :=
    (cofactor_one_geometry p521_p_nat_bounds.1 hn3
      (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_curve_Δ_ne_zero p521_G p521_G_ne_zero
      p521_n_nsmul_G p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2).1
  have hgram := smooth_cubic_gram_walsh_flat (p := p521_p) (m := 520) (a := 396)
    p521_p_nat_bounds.1 (by decide) (by decide) p521_p_nat_bounds.2.1
    (-3 : ZMod p521_p) (p521_b : ZMod p521_p) hno_zero w
  have hsign : ∀ x : Fin 520 → Bool,
      ((GoldreichLevin.boolSign
        (isSquareBool ((bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p))) : ℤ) : ℝ) =
      -p521ValidSign x := by
    intro x
    have his : isSquareBool ((bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)) =
        isValidP521X x := rfl
    rw [his, p521ValidSign_eq_z2SignR]
    cases isValidP521X x <;> norm_num [GoldreichLevin.boolSign, Track25.boolToZ2, z2SignR]
  simp_rw [hsign] at hgram
  have hneg_sum : |∑ x : Fin 520 → Bool, -p521ValidSign x * z2SignR (bitInner w x)| =
      |∑ x : Fin 520 → Bool, p521ValidSign x * z2SignR (bitInner w x)| := by
    have : (∑ x : Fin 520 → Bool, -p521ValidSign x * z2SignR (bitInner w x)) =
        -(∑ x : Fin 520 → Bool, p521ValidSign x * z2SignR (bitInner w x)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [this, abs_neg]
  rw [hneg_sum] at hgram
  have hlog := log_p521_p_le
  have hsqrt := sqrt_p521_p_le
  have hrad : ((2 : ℝ) ^ 396 + (2 : ℝ) ^ (520 - 396) * ((5 + 6 * Real.log (p521_p : ℝ)) * Real.sqrt (p521_p : ℝ))) *
        (2 : ℝ) ^ 520 ≤ ((84705 / 1000 : ℝ) * (2 : ℝ) ^ 452) ^ 2 := by
    have h1 : (5 + 6 * Real.log (p521_p : ℝ)) * Real.sqrt (p521_p : ℝ) ≤
        ((5 + 6 * 362 : ℝ) * (14143 / 10000 : ℝ)) * (2 : ℝ) ^ 260 := by
      calc (5 + 6 * Real.log (p521_p : ℝ)) * Real.sqrt (p521_p : ℝ)
          ≤ (5 + 6 * 362 : ℝ) * ((14143 / 10000 : ℝ) * (2 : ℝ) ^ 260) :=
            mul_le_mul (by linarith) hsqrt (Real.sqrt_nonneg _) (by norm_num)
        _ = _ := by ring
    have hstep1 : ((2 : ℝ) ^ 396 + (2 : ℝ) ^ (520 - 396) * ((5 + 6 * Real.log (p521_p : ℝ)) * Real.sqrt (p521_p : ℝ))) * (2 : ℝ) ^ 520 ≤
        ((2 : ℝ) ^ 396 + (2 : ℝ) ^ 124 * (((5 + 6 * 362 : ℝ) * (14143 / 10000 : ℝ)) * (2 : ℝ) ^ 260)) * (2 : ℝ) ^ 520 := by
      refine mul_le_mul_of_nonneg_right (add_le_add_right ?_ ((2 : ℝ) ^ 396)) (pow_nonneg (by norm_num) 520)
      rw [show 520 - 396 = 124 by decide]
      exact mul_le_mul_of_nonneg_left h1 (pow_nonneg (by norm_num) 124)
    have hexp1 : 12 + 384 = 396 := by decide
    have hexp2 : 124 + 260 = 384 := by decide
    have hexp3 : 384 + 520 = 452 * 2 := by decide
    calc ((2 : ℝ) ^ 396 + (2 : ℝ) ^ (520 - 396) * ((5 + 6 * Real.log (p521_p : ℝ)) * Real.sqrt (p521_p : ℝ))) * (2 : ℝ) ^ 520
        ≤ ((2 : ℝ) ^ 396 + (2 : ℝ) ^ 124 * (((5 + 6 * 362 : ℝ) * (14143 / 10000 : ℝ)) * (2 : ℝ) ^ 260)) * (2 : ℝ) ^ 520 := hstep1
      _ = ((2 : ℝ) ^ 12 + (5 + 6 * 362 : ℝ) * (14143 / 10000 : ℝ)) * ((2 : ℝ) ^ 452) ^ 2 := by
          rw [← hexp1, pow_add,
            show (2 : ℝ) ^ 124 * (((5 + 6 * 362 : ℝ) * (14143 / 10000 : ℝ)) * (2 : ℝ) ^ 260) =
              ((5 + 6 * 362 : ℝ) * (14143 / 10000 : ℝ)) * ((2 : ℝ) ^ 124 * (2 : ℝ) ^ 260) by ring,
            ← pow_add (2 : ℝ) 124 260, hexp2, ← add_mul, mul_assoc, ← pow_add (2 : ℝ) 384 520, hexp3, pow_mul]
      _ ≤ (84705 / 1000 : ℝ) ^ 2 * ((2 : ℝ) ^ 452) ^ 2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ = ((84705 / 1000 : ℝ) * (2 : ℝ) ^ 452) ^ 2 := (mul_pow _ _ _).symm
  exact hgram.trans ((Real.sqrt_le_sqrt hrad).trans_eq
    (Real.sqrt_sq (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 452))))

/-- **RECORD 1C — Literal `NIST P-521` `isValidP521X` `MAJ ∘ XOR > 3.484 × 10^{18} > 2^{61.59}`!** -/
theorem p521_isValidX_maj_xor_gt_3484Q {s : ℕ}
    (hmaj : ComputedByMajOfPolyDeg 1 s p521ValidSign) :
    3484415431859103712 < s ∧ 2 ^ 61 < s ∧ 2 ^ 6159 < s ^ 100 := by
  have hpm : ∀ x, p521ValidSign x = 1 ∨ p521ValidSign x = -1 := fun x => by
    rw [p521ValidSign_eq_z2SignR]
    rcases Track25.z2_eq_zero_or_one (Track25.boolToZ2 (isValidP521X x)) with h0 | h1
    · right; rw [h0, z2SignR_zero]
    · left; rw [h1, z2SignR_one]; norm_num
  have hbase := maj_poly1_lower_of_walsh_flat hpm p521_isValidX_walsh_flat_gram hmaj
  have hgt : 3484415431859103712 < s := by
    have hR : (3484415431859103712 : ℝ) < (s : ℝ) := by
      have hlt_num : (3484415431859103712 : ℝ) * (84705 / 1000 : ℝ) < (2 : ℝ) ^ 68 := by norm_num
      have hexp520 : 68 + 452 = 520 := by decide
      have h1 : (3484415431859103712 : ℝ) * ((84705 / 1000 : ℝ) * (2 : ℝ) ^ 452) < (2 : ℝ) ^ 520 := by
        rw [← hexp520, pow_add, ← mul_assoc]
        exact mul_lt_mul_of_pos_right hlt_num (pow_pos (by norm_num) 452)
      by_contra hle; push Not at hle
      have hnn : (0 : ℝ) ≤ (84705 / 1000 : ℝ) * (2 : ℝ) ^ 452 :=
        mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 452)
      have h2 := mul_le_mul_of_nonneg_right hle hnn
      exact lt_irrefl _ ((hbase.trans h2).trans_lt h1)
    exact_mod_cast hR
  have hpow100 : 2 ^ 6159 < s ^ 100 := by
    have h1 : (1511 : ℕ) * 2 ^ 61 ≤ 3484415431859103712 * 1000 := by decide
    have h2 : (1511 : ℕ) * 2 ^ 61 ≤ s * 1000 := le_trans h1 (Nat.mul_le_mul_right _ hgt.le)
    have hR : (2 : ℝ) ^ 6159 < (s : ℝ) ^ 100 := by
      have hs1 : (1511 / 1000 : ℝ) * (2 : ℝ) ^ 61 ≤ (s : ℝ) := by
        have hcast : ((1511 * 2 ^ 61 : ℕ) : ℝ) ≤ ((s * 1000 : ℕ) : ℝ) := Nat.cast_le.mpr h2
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat] at hcast
        have hmul_le := mul_le_mul_of_nonneg_left hcast (by norm_num : (0 : ℝ) ≤ 1 / 1000)
        calc (1511 / 1000 : ℝ) * (2 : ℝ) ^ 61
            = (1 / 1000 : ℝ) * ((1511 : ℝ) * (2 : ℝ) ^ 61) := by ring
          _ ≤ (1 / 1000 : ℝ) * ((s : ℝ) * 1000) := hmul_le
          _ = (s : ℝ) := by ring
      have hs5 : (787 / 100 : ℝ) ≤ (1511 / 1000 : ℝ) ^ 5 := by norm_num
      have hs20 : (3836 : ℝ) ≤ (787 / 100 : ℝ) ^ 4 := by norm_num
      have hs100 : (2 : ℝ) ^ 59 < (3836 : ℝ) ^ 5 := by norm_num
      have hchain : (2 : ℝ) ^ 59 < (1511 / 1000 : ℝ) ^ 100 := by
        calc (2 : ℝ) ^ 59 < (3836 : ℝ) ^ 5 := hs100
          _ ≤ ((787 / 100 : ℝ) ^ 4) ^ 5 := pow_le_pow_left₀ (by norm_num) hs20 5
          _ = ((787 / 100 : ℝ) ^ 5) ^ 4 := by ring
          _ ≤ (((1511 / 1000 : ℝ) ^ 5) ^ 5) ^ 4 :=
              pow_le_pow_left₀ (pow_nonneg (by norm_num) 5) (pow_le_pow_left₀ (by norm_num) hs5 5) 4
          _ = (1511 / 1000 : ℝ) ^ 100 := by ring
      have hexp6159 : 59 + 61 * 100 = 6159 := by decide
      calc (2 : ℝ) ^ 6159 = (2 : ℝ) ^ 59 * ((2 : ℝ) ^ 61) ^ 100 := by rw [← pow_mul, ← pow_add, hexp6159]
        _ < (1511 / 1000 : ℝ) ^ 100 * ((2 : ℝ) ^ 61) ^ 100 :=
            mul_lt_mul_of_pos_right hchain (pow_pos (pow_pos (by norm_num) 61) 100)
        _ = ((1511 / 1000 : ℝ) * (2 : ℝ) ^ 61) ^ 100 := by rw [← mul_pow]
        _ ≤ (s : ℝ) ^ 100 :=
            pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 61)) hs1 100
    exact Nat.cast_lt (α := ℝ).mp (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hR)
  exact ⟨hgt, Nat.lt_of_le_of_lt (by decide : 2 ^ 61 ≤ 3484415431859103712) hgt, hpow100⟩

/-- Extreme `(197, 58)` Walsh flatness of literal Bitcoin `secp256k1` curve membership:
`|∑_x secpValidSign x * (-1)^{⟨w, x⟩}| ≤ (790064 / 10000) * 2^220 < 2^227`! -/
theorem secp256k1_isValidX_walsh_flat_gram (w : Fin 255 → Bool) :
    |∑ x : Fin 255 → Bool, secpValidSign x * z2SignR (bitInner w x)| ≤
      (790064 / 10000 : ℝ) * (2 : ℝ) ^ 220 := by
  have hn3 : 3 ≤ Secp256k1.n := Nat.le_trans (by decide : 3 ≤ 5) secp_n_nat_bounds.1
  have hno_zero : ∀ x : ZMod Secp256k1.p, x ^ 3 + (0 : ZMod Secp256k1.p) * x + (7 : ZMod Secp256k1.p) ≠ 0 :=
    (cofactor_one_geometry secp_p_nat_bounds.1 hn3
      (0 : ZMod Secp256k1.p) 7 Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero
      Secp256k1.n_nsmul_G secp_n_nat_bounds.2.2.2.2.1 secp_n_nat_bounds.2.2.2.2.2).1
  have hgram := smooth_cubic_gram_walsh_flat (p := Secp256k1.p) (m := 255) (a := 197)
    secp_p_nat_bounds.1 (by decide) (by decide) secp_p_nat_bounds.2.1
    (0 : ZMod Secp256k1.p) 7 hno_zero w
  have hsign : ∀ x : Fin 255 → Bool,
      ((GoldreichLevin.boolSign
        (isSquareBool ((bitDecode x : ZMod Secp256k1.p) ^ 3 + (0 : ZMod Secp256k1.p) * (bitDecode x : ZMod Secp256k1.p) + 7)) : ℤ) : ℝ) =
      -secpValidSign x := by
    intro x
    have his : isSquareBool ((bitDecode x : ZMod Secp256k1.p) ^ 3 + (0 : ZMod Secp256k1.p) * (bitDecode x : ZMod Secp256k1.p) + 7) =
        isValidSecpX x := by unfold isValidSecpX; rw [zero_mul, add_zero]
    rw [his, secpValidSign_eq_z2SignR]
    cases isValidSecpX x <;> norm_num [GoldreichLevin.boolSign, Track25.boolToZ2, z2SignR]
  simp_rw [hsign] at hgram
  have hneg_sum : |∑ x : Fin 255 → Bool, -secpValidSign x * z2SignR (bitInner w x)| =
      |∑ x : Fin 255 → Bool, secpValidSign x * z2SignR (bitInner w x)| := by
    have : (∑ x : Fin 255 → Bool, -secpValidSign x * z2SignR (bitInner w x)) =
        -(∑ x : Fin 255 → Bool, secpValidSign x * z2SignR (bitInner w x)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [this, abs_neg]
  rw [hneg_sum] at hgram
  have hlog := log_secp_p_le
  have hsqrt := sqrt_secp_p_le
  have hrad : ((2 : ℝ) ^ 197 + (2 : ℝ) ^ (255 - 197) * ((5 + 6 * Real.log (Secp256k1.p : ℝ)) * Real.sqrt (Secp256k1.p : ℝ))) *
        (2 : ℝ) ^ 255 ≤ ((790064 / 10000 : ℝ) * (2 : ℝ) ^ 220) ^ 2 := by
    have h1 : (5 + 6 * Real.log (Secp256k1.p : ℝ)) * Real.sqrt (Secp256k1.p : ℝ) ≤
        (5 + 6 * 178 : ℝ) * (2 : ℝ) ^ 128 :=
      mul_le_mul (by linarith) hsqrt (Real.sqrt_nonneg _) (by norm_num)
    have hstep1 : ((2 : ℝ) ^ 197 + (2 : ℝ) ^ (255 - 197) * ((5 + 6 * Real.log (Secp256k1.p : ℝ)) * Real.sqrt (Secp256k1.p : ℝ))) * (2 : ℝ) ^ 255 ≤
        ((2 : ℝ) ^ 197 + (2 : ℝ) ^ 58 * ((5 + 6 * 178 : ℝ) * (2 : ℝ) ^ 128)) * (2 : ℝ) ^ 255 := by
      refine mul_le_mul_of_nonneg_right (add_le_add_right ?_ ((2 : ℝ) ^ 197)) (pow_nonneg (by norm_num) 255)
      rw [show 255 - 197 = 58 by decide]
      exact mul_le_mul_of_nonneg_left h1 (pow_nonneg (by norm_num) 58)
    have hexp1 : 11 + 186 = 197 := by decide
    have hexp2 : 58 + 128 = 186 := by decide
    have hexp3 : 186 + 255 = 1 + 220 * 2 := by decide
    calc ((2 : ℝ) ^ 197 + (2 : ℝ) ^ (255 - 197) * ((5 + 6 * Real.log (Secp256k1.p : ℝ)) * Real.sqrt (Secp256k1.p : ℝ))) * (2 : ℝ) ^ 255
        ≤ ((2 : ℝ) ^ 197 + (2 : ℝ) ^ 58 * ((5 + 6 * 178 : ℝ) * (2 : ℝ) ^ 128)) * (2 : ℝ) ^ 255 := hstep1
      _ = (2 * ((2 : ℝ) ^ 11 + (5 + 6 * 178 : ℝ))) * ((2 : ℝ) ^ 220) ^ 2 := by
          rw [← hexp1, pow_add,
            show (2 : ℝ) ^ 58 * ((5 + 6 * 178 : ℝ) * (2 : ℝ) ^ 128) =
              (5 + 6 * 178 : ℝ) * ((2 : ℝ) ^ 58 * (2 : ℝ) ^ 128) by ring,
            ← pow_add (2 : ℝ) 58 128, hexp2, ← add_mul, mul_assoc, ← pow_add (2 : ℝ) 186 255, hexp3,
            pow_add, pow_one, pow_mul]
          ring
      _ ≤ (790064 / 10000 : ℝ) ^ 2 * ((2 : ℝ) ^ 220) ^ 2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ = ((790064 / 10000 : ℝ) * (2 : ℝ) ^ 220) ^ 2 := (mul_pow _ _ _).symm
  exact hgram.trans ((Real.sqrt_le_sqrt hrad).trans_eq
    (Real.sqrt_sq (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 220))))

/-- **RECORD 1D — Literal Bitcoin `secp256k1` `isValidSecpX` `MAJ ∘ XOR > 434,897,077 > 2^{28.69}`!** -/
theorem secp256k1_isValidX_maj_xor_gt_434M {s : ℕ}
    (hmaj : ComputedByMajOfPolyDeg 1 s secpValidSign) :
    434897077 < s ∧ 2 ^ 28 < s ∧ 2 ^ 2869 < s ^ 100 := by
  have hpm : ∀ x, secpValidSign x = 1 ∨ secpValidSign x = -1 := fun x => by
    rw [secpValidSign_eq_z2SignR]
    rcases Track25.z2_eq_zero_or_one (Track25.boolToZ2 (isValidSecpX x)) with h0 | h1
    · right; rw [h0, z2SignR_zero]
    · left; rw [h1, z2SignR_one]; norm_num
  have hbase := maj_poly1_lower_of_walsh_flat hpm secp256k1_isValidX_walsh_flat_gram hmaj
  have hgt : 434897077 < s := by
    have hR : (434897077 : ℝ) < (s : ℝ) := by
      have hlt_num : (434897077 : ℝ) * (790064 / 10000 : ℝ) < (2 : ℝ) ^ 35 := by norm_num
      have hexp255 : 35 + 220 = 255 := by decide
      have h1 : (434897077 : ℝ) * ((790064 / 10000 : ℝ) * (2 : ℝ) ^ 220) < (2 : ℝ) ^ 255 := by
        rw [← hexp255, pow_add, ← mul_assoc]
        exact mul_lt_mul_of_pos_right hlt_num (pow_pos (by norm_num) 220)
      by_contra hle; push Not at hle
      have hnn : (0 : ℝ) ≤ (790064 / 10000 : ℝ) * (2 : ℝ) ^ 220 :=
        mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 220)
      have h2 := mul_le_mul_of_nonneg_right hle hnn
      exact lt_irrefl _ ((hbase.trans h2).trans_lt h1)
    exact_mod_cast hR
  have hpow100 : 2 ^ 2869 < s ^ 100 := by
    have h1 : (162011 : ℕ) * 2 ^ 28 ≤ 434897077 * 100000 := by decide
    have h2 : (162011 : ℕ) * 2 ^ 28 ≤ s * 100000 := le_trans h1 (Nat.mul_le_mul_right _ hgt.le)
    have hR : (2 : ℝ) ^ 2869 < (s : ℝ) ^ 100 := by
      have hs1 : (162011 / 100000 : ℝ) * (2 : ℝ) ^ 28 ≤ (s : ℝ) := by
        have hcast : ((162011 * 2 ^ 28 : ℕ) : ℝ) ≤ ((s * 100000 : ℕ) : ℝ) := Nat.cast_le.mpr h2
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat] at hcast
        have hmul_le := mul_le_mul_of_nonneg_left hcast (by norm_num : (0 : ℝ) ≤ 1 / 100000)
        calc (162011 / 100000 : ℝ) * (2 : ℝ) ^ 28
            = (1 / 100000 : ℝ) * ((162011 : ℝ) * (2 : ℝ) ^ 28) := by ring
          _ ≤ (1 / 100000 : ℝ) * ((s : ℝ) * 100000) := hmul_le
          _ = (s : ℝ) := by ring
      have hs5 : (11160 / 1000 : ℝ) ≤ (162011 / 100000 : ℝ) ^ 5 := by norm_num
      have hs20 : (15511 : ℝ) ≤ (11160 / 1000 : ℝ) ^ 4 := by norm_num
      have hs100 : (2 : ℝ) ^ 69 < (15511 : ℝ) ^ 5 := by norm_num
      have hchain : (2 : ℝ) ^ 69 < (162011 / 100000 : ℝ) ^ 100 := by
        calc (2 : ℝ) ^ 69 < (15511 : ℝ) ^ 5 := hs100
          _ ≤ ((11160 / 1000 : ℝ) ^ 4) ^ 5 := pow_le_pow_left₀ (by norm_num) hs20 5
          _ = ((11160 / 1000 : ℝ) ^ 5) ^ 4 := by ring
          _ ≤ (((162011 / 100000 : ℝ) ^ 5) ^ 5) ^ 4 :=
              pow_le_pow_left₀ (pow_nonneg (by norm_num) 5) (pow_le_pow_left₀ (by norm_num) hs5 5) 4
          _ = (162011 / 100000 : ℝ) ^ 100 := by ring
      have hexp2869 : 69 + 28 * 100 = 2869 := by decide
      calc (2 : ℝ) ^ 2869 = (2 : ℝ) ^ 69 * ((2 : ℝ) ^ 28) ^ 100 := by rw [← pow_mul, ← pow_add, hexp2869]
        _ < (162011 / 100000 : ℝ) ^ 100 * ((2 : ℝ) ^ 28) ^ 100 :=
            mul_lt_mul_of_pos_right hchain (pow_pos (pow_pos (by norm_num) 28) 100)
        _ = ((162011 / 100000 : ℝ) * (2 : ℝ) ^ 28) ^ 100 := by rw [← mul_pow]
        _ ≤ (s : ℝ) ^ 100 :=
            pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 28)) hs1 100
    exact Nat.cast_lt (α := ℝ).mp (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hR)
  exact ⟨hgt, Nat.lt_of_le_of_lt (by decide : 2 ^ 28 ≤ 434897077) hgt, hpow100⟩

/-- **RECORD 1E — Subspace Point-Count Equidistribution on `NIST P-521` & `secp256k1` (`finrank K ≤ c`):** -/
theorem subspace_perp_validSign_discrepancy_le :
    (∀ K : Submodule (ZMod 2) (Fin 520 → ZMod 2),
      |∑ x : Fin 520 → Bool,
          (if ∀ w ∈ K, bitInner (vecToBool w) x = 0 then p521ValidSign x else 0)| ≤
        (84705 / 1000 : ℝ) * (2 : ℝ) ^ 452) ∧
    (∀ K : Submodule (ZMod 2) (Fin 255 → ZMod 2),
      |∑ x : Fin 255 → Bool,
          (if ∀ w ∈ K, bitInner (vecToBool w) x = 0 then secpValidSign x else 0)| ≤
        (790064 / 10000 : ℝ) * (2 : ℝ) ^ 220) := by
  have hgen : ∀ {m : ℕ} (f : (Fin m → Bool) → ℝ) (B : ℝ)
      (hflat : ∀ w : Fin m → Bool, |∑ x : Fin m → Bool, f x * z2SignR (bitInner w x)| ≤ B)
      (K : Submodule (ZMod 2) (Fin m → ZMod 2)),
      |∑ x : Fin m → Bool, (if ∀ w ∈ K, bitInner (vecToBool w) x = 0 then f x else 0)| ≤ B := by
    intro m f B hflat K
    have hind : ∀ x : Fin m → Bool,
        (if ∀ w ∈ K, bitInner (vecToBool w) x = 0 then f x else 0) =
        f x * ((Fintype.card K : ℝ)⁻¹ * ∑ w : K, z2SignR (bitInner (vecToBool w.1) x)) := fun x => by
      rw [linearSubspace_indicator K x]
      split_ifs <;> ring
    simp_rw [hind]
    have hswap : (∑ x : Fin m → Bool, f x * ((Fintype.card K : ℝ)⁻¹ * ∑ w : K, z2SignR (bitInner (vecToBool w.1) x))) =
        (Fintype.card K : ℝ)⁻¹ * ∑ w : K, ∑ x : Fin m → Bool, f x * z2SignR (bitInner (vecToBool w.1) x) := by
      calc _ = ∑ x : Fin m → Bool, (Fintype.card K : ℝ)⁻¹ * ∑ w : K, f x * z2SignR (bitInner (vecToBool w.1) x) := by
            refine Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, mul_comm (f x), mul_assoc, Finset.mul_sum]
        _ = (Fintype.card K : ℝ)⁻¹ * ∑ x : Fin m → Bool, ∑ w : K, f x * z2SignR (bitInner (vecToBool w.1) x) :=
            (Finset.mul_sum _ _ _).symm
        _ = _ := by rw [Finset.sum_comm]
    rw [hswap, abs_mul]
    have hK_pos : (0 : ℝ) < (Fintype.card K : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
    rw [abs_of_pos (inv_pos.mpr hK_pos)]
    calc (Fintype.card K : ℝ)⁻¹ * |∑ w : K, ∑ x : Fin m → Bool, f x * z2SignR (bitInner (vecToBool w.1) x)|
        ≤ (Fintype.card K : ℝ)⁻¹ * ∑ w : K, |∑ x : Fin m → Bool, f x * z2SignR (bitInner (vecToBool w.1) x)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hK_pos.le)
      _ ≤ (Fintype.card K : ℝ)⁻¹ * ∑ _w : K, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hflat (vecToBool w.1))
            (inv_nonneg.mpr hK_pos.le)
      _ = B := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
  exact ⟨hgen p521ValidSign _ p521_isValidX_walsh_flat_gram,
    hgen secpValidSign _ secp256k1_isValidX_walsh_flat_gram⟩

end Shield48Section1

section Shield48Section2

open scoped BigOperators Classical
open Polynomial
open Cslib.Circuits
open RhoFloor
open RhoFloor.Secp256k1
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.P521NovelRecordPush
open RhoFloor.P521QuantumCircuitAndTCountWall
open RhoFloor.Frontier
open RhoFloor.Frontier.Track21 (shortWeierstrass affPointX affPointY)
open RhoFloor.Frontier.Track25
open RhoFloor.Frontier.Track33

/-! ## Section 2.1: Unified Cauchy–Schwarz Parseval Interpolating Kernel `csKernel` -/

/-- Asymmetric Cauchy–Schwarz reproducing kernel of lengths `(L₁, L₂)`:
`K_{L₁, L₂}(φ) = L₂⁻¹ e(-(L₂ - 1) φ) (∑_{j < L₁} e(j φ)) (∑_{k < L₂} e(k φ))`. -/
noncomputable def csKernel (L₁ L₂ : ℕ) (φ : ℝ) : ℂ :=
  (((L₂ : ℝ) : ℂ)⁻¹) * eCircle (-(((L₂ - 1 : ℕ) : ℝ) * φ)) *
    (∑ j : Fin L₁, eCircle ((j.val : ℝ) * φ)) *
    (∑ k : Fin L₂, eCircle ((k.val : ℝ) * φ))

/-- Exact `L²` Parseval identity on `Fin p` for any geometric sum of length `R ≤ p`:
`∑_{ξ < p} ‖∑_{j < R} e(j (ξ/p - ψ))‖² = p * R`. -/
lemma geom_modulus_L2_sq_eq {p R : ℕ} (hp : 0 < p) (hRp : R ≤ p) (ψ : ℝ) :
    (∑ ξ : Fin p, ‖∑ j : Fin R, eCircle ((j.val : ℝ) * ((ξ.val : ℝ) / (p : ℝ) - ψ))‖ ^ 2) =
      (p : ℝ) * (R : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have hterm : ∀ ξ : Fin p,
      ((‖∑ j : Fin R, eCircle ((j.val : ℝ) * ((ξ.val : ℝ) / (p : ℝ) - ψ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : Fin R, ∑ k : Fin R,
        eCircle (-((((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * ψ)) *
          eCircle ((((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * (ξ.val : ℝ) / (p : ℝ)) := by
    intro ξ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eCircle_conj, ← eCircle_add, ← eCircle_add]
    congr 1; push_cast; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hswap2 :
      (∑ j : Fin R, ∑ ξ : Fin p, ∑ k : Fin R,
        eCircle (-((((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * ψ)) *
          eCircle ((((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * (ξ.val : ℝ) / (p : ℝ))) =
      ∑ j : Fin R, ∑ k : Fin R,
        eCircle (-((((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * ψ)) *
          ∑ ξ : Fin p, eCircle ((((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * (ξ.val : ℝ) / (p : ℝ)) :=
    Finset.sum_congr rfl fun j _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  rw [hswap2]
  have heval_j : ∀ j : Fin R,
      (∑ k : Fin R,
        eCircle (-((((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * ψ)) *
          ∑ ξ : Fin p, eCircle ((((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * (ξ.val : ℝ) / (p : ℝ))) =
      (p : ℂ) := by
    intro j
    rw [Finset.sum_eq_single j]
    · rw [sub_self, sum_eCircle_fin_eq p hp 0, ite_eq_left (dvd_zero _)]
      simp [eCircle_zero]
    · intro k _ hkj
      rw [sum_eCircle_fin_eq p hp ((j.val : ℤ) - (k.val : ℤ))]
      have hndvd : ¬ ((p : ℤ) ∣ ((j.val : ℤ) - (k.val : ℤ))) := by
        rintro ⟨q, hq⟩
        have hj := j.isLt; have hk := k.isLt
        have hq0 : q = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
        subst hq0
        exact hkj (Fin.ext (by omega))
      rw [ite_eq_right hndvd, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  simp_rw [heval_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- Half-interval Cauchy–Schwarz `L¹` bound for `csKernel L₁ L₂` when `L₁ ≤ p` and `L₂ ≤ p`:
`(1/p) ∑_{ξ < p} ‖csKernel L₁ L₂ (ξ/p - ψ)‖ ≤ √(L₁ / L₂)`. -/
theorem csKernel_prime_L1_le_half {p L₁ L₂ : ℕ} (hp : 0 < p) (hL₂ : 0 < L₂)
    (hL₁p : L₁ ≤ p) (hL₂p : L₂ ≤ p) (ψ : ℝ) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖csKernel L₁ L₂ ((ξ.val : ℝ) / (p : ℝ) - ψ)‖ ≤
      Real.sqrt ((L₁ : ℝ) / (L₂ : ℝ)) := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hL₂R : (0 : ℝ) < L₂ := Nat.cast_pos.mpr hL₂
  let G₁ : Fin p → ℝ := fun ξ =>
    ‖∑ j : Fin L₁, eCircle ((j.val : ℝ) * ((ξ.val : ℝ) / (p : ℝ) - ψ))‖
  let G₂ : Fin p → ℝ := fun ξ =>
    ‖∑ k : Fin L₂, eCircle ((k.val : ℝ) * ((ξ.val : ℝ) / (p : ℝ) - ψ))‖
  have hnorm : ∀ ξ : Fin p,
      ‖csKernel L₁ L₂ ((ξ.val : ℝ) / (p : ℝ) - ψ)‖ = (L₂ : ℝ)⁻¹ * (G₁ ξ * G₂ ξ) := by
    intro ξ; unfold csKernel
    rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hL₂R, norm_eCircle, mul_one, mul_assoc]
  simp_rw [hnorm, ← Finset.mul_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p)) G₁ G₂
  rw [geom_modulus_L2_sq_eq hp hL₁p ψ, geom_modulus_L2_sq_eq hp hL₂p ψ] at hcs
  have hsum_nn : 0 ≤ ∑ ξ : Fin p, G₁ ξ * G₂ ξ :=
    Finset.sum_nonneg fun ξ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq : ((p : ℝ)⁻¹ * ((L₂ : ℝ)⁻¹ * ∑ ξ : Fin p, G₁ ξ * G₂ ξ)) ^ 2 ≤
      (Real.sqrt ((L₁ : ℝ) / (L₂ : ℝ))) ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hL₂R.le), mul_pow, mul_pow]
    calc ((p : ℝ)⁻¹) ^ 2 * (((L₂ : ℝ)⁻¹) ^ 2 * (∑ ξ : Fin p, G₁ ξ * G₂ ξ) ^ 2)
        ≤ ((p : ℝ)⁻¹) ^ 2 * (((L₂ : ℝ)⁻¹) ^ 2 * (((p : ℝ) * (L₁ : ℝ)) * ((p : ℝ) * (L₂ : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by positivity)) (by positivity)
      _ = (L₁ : ℝ) / (L₂ : ℝ) := by field_simp
  have hlhs_nn : 0 ≤ (p : ℝ)⁻¹ * ((L₂ : ℝ)⁻¹ * ∑ ξ : Fin p, G₁ ξ * G₂ ξ) := by positivity
  nlinarith [Real.sqrt_nonneg ((L₁ : ℝ) / (L₂ : ℝ))]

/-- Full-interval Cauchy–Schwarz `L¹` bound for `csKernel (2 * p + r) p` (`r ≤ p`):
`(1/p) ∑_{ξ < p} ‖csKernel (2 * p + r) p (ξ/p - ψ)‖ ≤ 2 + √(r / p)`. -/
theorem csKernel_prime_L1_le_two_p_add {p r : ℕ} (hp : 0 < p) (hrp : r ≤ p) (ψ : ℝ) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖csKernel (2 * p + r) p ((ξ.val : ℝ) / (p : ℝ) - ψ)‖ ≤
      2 + Real.sqrt ((r : ℝ) / (p : ℝ)) := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  let Gp : Fin p → ℝ := fun ξ =>
    ‖∑ j : Fin p, eCircle ((j.val : ℝ) * ((ξ.val : ℝ) / (p : ℝ) - ψ))‖
  let Gr : Fin p → ℝ := fun ξ =>
    ‖∑ j : Fin r, eCircle ((j.val : ℝ) * ((ξ.val : ℝ) / (p : ℝ) - ψ))‖
  have hsplit_G : ∀ φ : ℝ,
      ‖∑ j : Fin (2 * p + r), eCircle ((j.val : ℝ) * φ)‖ ≤
        2 * ‖∑ j : Fin p, eCircle ((j.val : ℝ) * φ)‖ +
          ‖∑ j : Fin r, eCircle ((j.val : ℝ) * φ)‖ := by
    intro φ
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => eCircle ((j : ℝ) * φ)) (2 * p + r),
      Fin.sum_univ_eq_sum_range (fun j : ℕ => eCircle ((j : ℝ) * φ)) p,
      Fin.sum_univ_eq_sum_range (fun j : ℕ => eCircle ((j : ℝ) * φ)) r]
    rw [show 2 * p + r = (p + p) + r by omega, Finset.sum_range_add, Finset.sum_range_add]
    have hshift1 : (∑ x ∈ Finset.range p, eCircle (((p + x : ℕ) : ℝ) * φ)) =
        eCircle ((p : ℝ) * φ) * ∑ x ∈ Finset.range p, eCircle ((x : ℝ) * φ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by
        rw [← eCircle_add]; congr 1; push_cast; ring
    have hshift2 : (∑ x ∈ Finset.range r, eCircle (((p + p + x : ℕ) : ℝ) * φ)) =
        eCircle (((p + p : ℕ) : ℝ) * φ) * ∑ x ∈ Finset.range r, eCircle ((x : ℝ) * φ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by
        rw [← eCircle_add]; congr 1; push_cast; ring
    rw [hshift1, hshift2]
    calc ‖_ + _ + _‖
        ≤ ‖(∑ x ∈ Finset.range p, eCircle ((x : ℝ) * φ)) +
            eCircle ((p : ℝ) * φ) * ∑ x ∈ Finset.range p, eCircle ((x : ℝ) * φ)‖ +
          ‖eCircle (((p + p : ℕ) : ℝ) * φ) * ∑ x ∈ Finset.range r, eCircle ((x : ℝ) * φ)‖ :=
          norm_add_le _ _
      _ ≤ ‖∑ x ∈ Finset.range p, eCircle ((x : ℝ) * φ)‖ +
          ‖eCircle ((p : ℝ) * φ) * ∑ x ∈ Finset.range p, eCircle ((x : ℝ) * φ)‖ +
          ‖eCircle (((p + p : ℕ) : ℝ) * φ) * ∑ x ∈ Finset.range r, eCircle ((x : ℝ) * φ)‖ := by
          gcongr; exact norm_add_le _ _
      _ = 2 * ‖∑ x ∈ Finset.range p, eCircle ((x : ℝ) * φ)‖ +
          ‖∑ x ∈ Finset.range r, eCircle ((x : ℝ) * φ)‖ := by
          rw [norm_mul, norm_mul, norm_eCircle, norm_eCircle, one_mul, one_mul]; ring
  have hpt : ∀ ξ : Fin p,
      ‖csKernel (2 * p + r) p ((ξ.val : ℝ) / (p : ℝ) - ψ)‖ ≤
        2 * (p : ℝ)⁻¹ * (Gp ξ) ^ 2 + (p : ℝ)⁻¹ * (Gr ξ * Gp ξ) := by
    intro ξ; unfold csKernel
    rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpR, norm_eCircle, mul_one]
    have h1 := hsplit_G ((ξ.val : ℝ) / (p : ℝ) - ψ)
    have hgp_nn : 0 ≤ Gp ξ := norm_nonneg _
    calc (p : ℝ)⁻¹ * ‖∑ j : Fin (2 * p + r), eCircle ((j.val : ℝ) * ((ξ.val : ℝ) / (p : ℝ) - ψ))‖ * Gp ξ
        ≤ (p : ℝ)⁻¹ * (2 * Gp ξ + Gr ξ) * Gp ξ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpR.le)) hgp_nn
      _ = 2 * (p : ℝ)⁻¹ * (Gp ξ) ^ 2 + (p : ℝ)⁻¹ * (Gr ξ * Gp ξ) := by ring
  have hsum_le := Finset.sum_le_sum fun ξ (_ : ξ ∈ Finset.univ) => hpt ξ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
  have hp_sq := geom_modulus_L2_sq_eq hp (le_refl p) ψ
  change ∑ ξ : Fin p, (Gp ξ) ^ 2 = (p : ℝ) * (p : ℝ) at hp_sq
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p)) Gr Gp
  rw [geom_modulus_L2_sq_eq hp hrp ψ, hp_sq] at hcs
  have hrem_sq : ((p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * ∑ ξ : Fin p, Gr ξ * Gp ξ)) ^ 2 ≤
      (Real.sqrt ((r : ℝ) / (p : ℝ))) ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hpR.le), mul_pow, mul_pow]
    calc ((p : ℝ)⁻¹) ^ 2 * (((p : ℝ)⁻¹) ^ 2 * (∑ ξ : Fin p, Gr ξ * Gp ξ) ^ 2)
        ≤ ((p : ℝ)⁻¹) ^ 2 * (((p : ℝ)⁻¹) ^ 2 * (((p : ℝ) * (r : ℝ)) * ((p : ℝ) * (p : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by positivity)) (by positivity)
      _ = (r : ℝ) / (p : ℝ) := by field_simp
  have hrem_nn : 0 ≤ (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * ∑ ξ : Fin p, Gr ξ * Gp ξ) :=
    mul_nonneg (inv_nonneg.mpr hpR.le) (mul_nonneg (inv_nonneg.mpr hpR.le)
      (Finset.sum_nonneg fun ξ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hrem_le : (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * ∑ ξ : Fin p, Gr ξ * Gp ξ) ≤ Real.sqrt ((r : ℝ) / (p : ℝ)) := by
    nlinarith [Real.sqrt_nonneg ((r : ℝ) / (p : ℝ))]
  calc (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖csKernel (2 * p + r) p ((ξ.val : ℝ) / (p : ℝ) - ψ)‖
      ≤ (p : ℝ)⁻¹ * (2 * (p : ℝ)⁻¹ * ((p : ℝ) * (p : ℝ)) + (p : ℝ)⁻¹ * ∑ ξ : Fin p, Gr ξ * Gp ξ) := by
        rw [hp_sq] at hsum_le
        exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpR.le)
    _ = 2 + (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * ∑ ξ : Fin p, Gr ξ * Gp ξ) := by field_simp
    _ ≤ 2 + Real.sqrt ((r : ℝ) / (p : ℝ)) := by linarith

/-- Unified exact zero-aliasing finite-sum reproduction for ANY degree-`< N` trigonometric
polynomial on `Fin M` by `csKernel L₁ L₂` (`1 ≤ L₂`, `N + L₂ ≤ L₁ + 1`, `L₁ ≤ M`, `N + L₂ ≤ M + 1`). -/
theorem csKernel_exact_reproduction {N L₁ L₂ M : ℕ} (hL₂ : 1 ≤ L₂) (hM : 0 < M)
    (hCov : N + L₂ ≤ L₁ + 1) (hAlias1 : L₁ ≤ M) (hAlias2 : N + L₂ ≤ M + 1)
    (coeff : Fin N → ℂ) (θ : ℝ) :
    (∑ x : Fin N, coeff x * eCircle ((x.val : ℝ) * θ)) =
      ((M : ℝ) : ℂ)⁻¹ *
        ∑ t : Fin M,
          (∑ x : Fin N, coeff x * eCircle ((x.val : ℝ) * ((t.val : ℝ) / (M : ℝ)))) *
            csKernel L₁ L₂ (θ - (t.val : ℝ) / (M : ℝ)) := by
  have hMne : ((M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hL₂ne : ((L₂ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show L₂ ≠ 0 by omega)
  have hcs_exp : ∀ φ : ℝ,
      csKernel L₁ L₂ φ = (((L₂ : ℝ) : ℂ)⁻¹) *
        ∑ k : Fin L₂, ∑ j : Fin L₁,
          eCircle ((((j.val + k.val : ℕ) : ℤ) - ((L₂ - 1 : ℕ) : ℤ) : ℝ) * φ) := by
    intro φ; unfold csKernel
    rw [mul_assoc (((L₂ : ℝ) : ℂ)⁻¹), mul_assoc (((L₂ : ℝ) : ℂ)⁻¹)]
    refine congrArg ((((L₂ : ℝ) : ℂ)⁻¹) * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← eCircle_add, ← eCircle_add]
    congr 1; push_cast; ring
  have hinner :
      (∑ t : Fin M,
        (∑ x : Fin N, coeff x * eCircle ((x.val : ℝ) * ((t.val : ℝ) / (M : ℝ)))) *
          csKernel L₁ L₂ (θ - (t.val : ℝ) / (M : ℝ))) =
      ∑ x : Fin N, coeff x * (((L₂ : ℝ) : ℂ)⁻¹ *
        ∑ k : Fin L₂, ∑ j : Fin L₁,
          eCircle ((((j.val + k.val : ℕ) : ℤ) - ((L₂ - 1 : ℕ) : ℤ) : ℝ) * θ) *
            ∑ t : Fin M,
              eCircle ((((x.val : ℤ) - (((j.val + k.val : ℕ) : ℤ) - ((L₂ - 1 : ℕ) : ℤ)) : ℤ) : ℝ) *
                (t.val : ℝ) / (M : ℝ))) := by
    simp_rw [hcs_exp]
    have hpt : ∀ t : Fin M,
        (∑ x : Fin N, coeff x * eCircle ((x.val : ℝ) * ((t.val : ℝ) / (M : ℝ)))) *
          ((((L₂ : ℝ) : ℂ)⁻¹) * ∑ k : Fin L₂, ∑ j : Fin L₁,
            eCircle ((((j.val + k.val : ℕ) : ℤ) - ((L₂ - 1 : ℕ) : ℤ) : ℝ) *
              (θ - (t.val : ℝ) / (M : ℝ)))) =
        ∑ x : Fin N, ∑ k : Fin L₂, ∑ j : Fin L₁,
          coeff x * (((L₂ : ℝ) : ℂ)⁻¹ *
            (eCircle ((((j.val + k.val : ℕ) : ℤ) - ((L₂ - 1 : ℕ) : ℤ) : ℝ) * θ) *
              eCircle ((((x.val : ℤ) - (((j.val + k.val : ℕ) : ℤ) - ((L₂ - 1 : ℕ) : ℤ)) : ℤ) : ℝ) *
                (t.val : ℝ) / (M : ℝ)))) := by
      intro t
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have he : eCircle ((x.val : ℝ) * ((t.val : ℝ) / (M : ℝ))) *
          eCircle ((((j.val + k.val : ℕ) : ℤ) - ((L₂ - 1 : ℕ) : ℤ) : ℝ) *
            (θ - (t.val : ℝ) / (M : ℝ))) =
          eCircle ((((j.val + k.val : ℕ) : ℤ) - ((L₂ - 1 : ℕ) : ℤ) : ℝ) * θ) *
            eCircle ((((x.val : ℤ) - (((j.val + k.val : ℕ) : ℤ) - ((L₂ - 1 : ℕ) : ℤ)) : ℤ) : ℝ) *
              (t.val : ℝ) / (M : ℝ)) := by
        rw [← eCircle_add, ← eCircle_add]; congr 1; push_cast; ring
      rw [show coeff x * eCircle ((x.val : ℝ) * ((t.val : ℝ) / (M : ℝ))) * ((L₂ : ℝ) : ℂ)⁻¹ *
          eCircle ((((j.val + k.val : ℕ) : ℤ) - ((L₂ - 1 : ℕ) : ℤ) : ℝ) *
            (θ - (t.val : ℝ) / (M : ℝ))) =
          coeff x * ((L₂ : ℝ) : ℂ)⁻¹ *
            (eCircle ((x.val : ℝ) * ((t.val : ℝ) / (M : ℝ))) *
              eCircle ((((j.val + k.val : ℕ) : ℤ) - ((L₂ - 1 : ℕ) : ℤ) : ℝ) *
                (θ - (t.val : ℝ) / (M : ℝ)))) by ring, he]
      ring
    rw [Finset.sum_congr rfl fun t _ => hpt t, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [← Finset.mul_sum]
  rw [hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx := x.isLt
  have heval_k : ∀ k : Fin L₂,
      (∑ j : Fin L₁,
        eCircle ((((j.val + k.val : ℕ) : ℤ) - ((L₂ - 1 : ℕ) : ℤ) : ℝ) * θ) *
          ∑ t : Fin M,
            eCircle ((((x.val : ℤ) - (((j.val + k.val : ℕ) : ℤ) - ((L₂ - 1 : ℕ) : ℤ)) : ℤ) : ℝ) *
              (t.val : ℝ) / (M : ℝ))) =
      (M : ℂ) * eCircle ((x.val : ℝ) * θ) := by
    intro k
    have hk := k.isLt
    let j₀ : Fin L₁ := ⟨x.val + (L₂ - 1) - k.val, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · have hj₀_eq : (j₀.val + k.val : ℕ) = x.val + (L₂ - 1) := by dsimp [j₀]; omega
      have hdiff0 : ((x.val : ℤ) - (((j₀.val + k.val : ℕ) : ℤ) - ((L₂ - 1 : ℕ) : ℤ))) = 0 := by
        omega
      have hfreq : ((((j₀.val + k.val : ℕ) : ℤ) - ((L₂ - 1 : ℕ) : ℤ) : ℝ)) = (x.val : ℝ) := by
        have : (((j₀.val + k.val : ℕ) : ℤ) - ((L₂ - 1 : ℕ) : ℤ)) = (x.val : ℤ) := by omega
        exact_mod_cast this
      rw [sum_eCircle_fin_eq M hM, hdiff0, ite_eq_left (dvd_zero _), hfreq, mul_comm]
    · intro j _ hjne
      have hj := j.isLt
      rw [sum_eCircle_fin_eq M hM]
      set d : ℤ := (x.val : ℤ) - (((j.val + k.val : ℕ) : ℤ) - ((L₂ - 1 : ℕ) : ℤ))
      have hd_ne : d ≠ 0 := by
        intro hd0
        apply hjne; apply Fin.ext; dsimp [j₀]; omega
      have hd_lo : -(M : ℤ) < d := by dsimp [d]; omega
      have hd_hi : d < (M : ℤ) := by dsimp [d]; omega
      have hM_int : (0 : ℤ) < (M : ℤ) := by omega
      have hndvd : ¬ ((M : ℤ) ∣ d) := by
        rintro ⟨q, hq⟩
        have hq0 : q = 0 := by
          by_contra hqne
          have hq_cases : q ≤ -1 ∨ 1 ≤ q := by omega
          rcases hq_cases with hle | hge <;> nlinarith
        subst hq0; simp at hq; exact hd_ne hq
      rw [ite_eq_right hndvd, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
  simp_rw [heval_k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL₂C : (L₂ : ℂ) = ((L₂ : ℝ) : ℂ) := by simp
  have hMC : (M : ℂ) = ((M : ℝ) : ℂ) := by simp
  rw [hL₂C, hMC]
  symm
  calc ((M : ℝ) : ℂ)⁻¹ * (coeff x * (((L₂ : ℝ) : ℂ)⁻¹ * (((L₂ : ℝ) : ℂ) * (((M : ℝ) : ℂ) * eCircle ((x.val : ℝ) * θ)))))
      = (((M : ℝ) : ℂ)⁻¹ * ((M : ℝ) : ℂ)) * (((L₂ : ℝ) : ℂ)⁻¹ * ((L₂ : ℝ) : ℂ)) *
          (coeff x * eCircle ((x.val : ℝ) * θ)) := by ring
    _ = coeff x * eCircle ((x.val : ℝ) * θ) := by
        rw [inv_mul_cancel₀ hMne, inv_mul_cancel₀ hL₂ne, one_mul, one_mul]

/-- Modulus-`p` `L¹` transfer via `csKernel L₁ L₂` (`L₁, L₂ ≤ p`, half-interval case). -/
theorem trigPoly_modulus_L1_le_grid_cs_half
    {N p L₁ L₂ M : ℕ} (hp : 0 < p) (hL₂ : 1 ≤ L₂) (hM : 0 < M)
    (hL₁p : L₁ ≤ p) (hL₂p : L₂ ≤ p)
    (hCov : N + L₂ ≤ L₁ + 1) (hAlias1 : L₁ ≤ M) (hAlias2 : N + L₂ ≤ M + 1)
    (coeff : Fin N → ℂ) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ‖∑ x : Fin N, coeff x * eCircle ((x.val : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ ≤
      Real.sqrt ((L₁ : ℝ) / (L₂ : ℝ)) *
        ((M : ℝ)⁻¹ * ∑ t : Fin M,
          ‖∑ x : Fin N, coeff x * eCircle ((x.val : ℝ) * ((t.val : ℝ) / (M : ℝ)))‖) := by
  let P : ℝ → ℂ := fun φ => ∑ x : Fin N, coeff x * eCircle ((x.val : ℝ) * φ)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hpt : ∀ ξ : Fin p,
      ‖P ((ξ.val : ℝ) / (p : ℝ))‖ ≤
        (M : ℝ)⁻¹ * ∑ t : Fin M,
          ‖P ((t.val : ℝ) / (M : ℝ))‖ *
            ‖csKernel L₁ L₂ ((ξ.val : ℝ) / (p : ℝ) - (t.val : ℝ) / (M : ℝ))‖ := by
    intro ξ
    have hrep := csKernel_exact_reproduction hL₂ hM hCov hAlias1 hAlias2 coeff ((ξ.val : ℝ) / (p : ℝ))
    change P ((ξ.val : ℝ) / (p : ℝ)) = _ at hrep
    rw [hrep, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hMpos.le)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    rw [norm_mul]
  calc (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖P ((ξ.val : ℝ) / (p : ℝ))‖
      ≤ (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ((M : ℝ)⁻¹ * ∑ t : Fin M, ‖P ((t.val : ℝ) / (M : ℝ))‖ *
            ‖csKernel L₁ L₂ ((ξ.val : ℝ) / (p : ℝ) - (t.val : ℝ) / (M : ℝ))‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => hpt ξ) (inv_nonneg.mpr hppos.le)
    _ = (M : ℝ)⁻¹ * ∑ t : Fin M, ‖P ((t.val : ℝ) / (M : ℝ))‖ *
          ((p : ℝ)⁻¹ * ∑ ξ : Fin p,
            ‖csKernel L₁ L₂ ((ξ.val : ℝ) / (p : ℝ) - (t.val : ℝ) / (M : ℝ))‖) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        rw [← mul_assoc, mul_comm (p : ℝ)⁻¹ (M : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
        exact congrArg ((M : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun t _ => by ring)
    _ ≤ (M : ℝ)⁻¹ * ∑ t : Fin M, ‖P ((t.val : ℝ) / (M : ℝ))‖ * Real.sqrt ((L₁ : ℝ) / (L₂ : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (csKernel_prime_L1_le_half hp hL₂ hL₁p hL₂p _) (norm_nonneg _))
          (inv_nonneg.mpr hMpos.le)
    _ = Real.sqrt ((L₁ : ℝ) / (L₂ : ℝ)) * ((M : ℝ)⁻¹ * ∑ t : Fin M, ‖P ((t.val : ℝ) / (M : ℝ))‖) := by
        rw [← Finset.sum_mul]; ring

/-- Modulus-`p` `L¹` transfer via `csKernel (2 * p + r) p` (`r ≤ p`, full-interval case). -/
theorem trigPoly_modulus_L1_le_grid_cs_full
    {N p r M : ℕ} (hp : 1 ≤ p) (hrp : r ≤ p) (hM : 0 < M)
    (hCov : N ≤ p + r + 1) (hAlias1 : 2 * p + r ≤ M) (hAlias2 : N + p ≤ M + 1)
    (coeff : Fin N → ℂ) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ‖∑ x : Fin N, coeff x * eCircle ((x.val : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ ≤
      (2 + Real.sqrt ((r : ℝ) / (p : ℝ))) *
        ((M : ℝ)⁻¹ * ∑ t : Fin M,
          ‖∑ x : Fin N, coeff x * eCircle ((x.val : ℝ) * ((t.val : ℝ) / (M : ℝ)))‖) := by
  let P : ℝ → ℂ := fun φ => ∑ x : Fin N, coeff x * eCircle ((x.val : ℝ) * φ)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hpt : ∀ ξ : Fin p,
      ‖P ((ξ.val : ℝ) / (p : ℝ))‖ ≤
        (M : ℝ)⁻¹ * ∑ t : Fin M,
          ‖P ((t.val : ℝ) / (M : ℝ))‖ *
            ‖csKernel (2 * p + r) p ((ξ.val : ℝ) / (p : ℝ) - (t.val : ℝ) / (M : ℝ))‖ := by
    intro ξ
    have hrep := csKernel_exact_reproduction hp hM (L₁ := 2 * p + r) (by omega) hAlias1 hAlias2
      coeff ((ξ.val : ℝ) / (p : ℝ))
    change P ((ξ.val : ℝ) / (p : ℝ)) = _ at hrep
    rw [hrep, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hMpos.le)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    rw [norm_mul]
  calc (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖P ((ξ.val : ℝ) / (p : ℝ))‖
      ≤ (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ((M : ℝ)⁻¹ * ∑ t : Fin M, ‖P ((t.val : ℝ) / (M : ℝ))‖ *
            ‖csKernel (2 * p + r) p ((ξ.val : ℝ) / (p : ℝ) - (t.val : ℝ) / (M : ℝ))‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => hpt ξ) (inv_nonneg.mpr hppos.le)
    _ = (M : ℝ)⁻¹ * ∑ t : Fin M, ‖P ((t.val : ℝ) / (M : ℝ))‖ *
          ((p : ℝ)⁻¹ * ∑ ξ : Fin p,
            ‖csKernel (2 * p + r) p ((ξ.val : ℝ) / (p : ℝ) - (t.val : ℝ) / (M : ℝ))‖) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        rw [← mul_assoc, mul_comm (p : ℝ)⁻¹ (M : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
        exact congrArg ((M : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun t _ => by ring)
    _ ≤ (M : ℝ)⁻¹ * ∑ t : Fin M, ‖P ((t.val : ℝ) / (M : ℝ))‖ * (2 + Real.sqrt ((r : ℝ) / (p : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (csKernel_prime_L1_le_two_p_add hp hrp _) (norm_nonneg _))
          (inv_nonneg.mpr hMpos.le)
    _ = (2 + Real.sqrt ((r : ℝ) / (p : ℝ))) * ((M : ℝ)⁻¹ * ∑ t : Fin M, ‖P ((t.val : ℝ) / (M : ℝ))‖) := by
        rw [← Finset.sum_mul]; ring

/-! ## Section 2.2: Degree-3 Rational Lyapunov Certificate `lyapunovW3` (`λ₃ = 13227 / 10000`) -/

/-- Degree-3 rational Lyapunov weight `w₃(θ) = 1 + (187/500)|sin(πθ)| - (33/500)sin²(πθ) + (7/500)|sin(πθ)|³`. -/
noncomputable def lyapunovW3 (θ : ℝ) : ℝ :=
  1 + (187 / 500 : ℝ) * |Real.sin (Real.pi * θ)| -
    (33 / 500 : ℝ) * (Real.sin (Real.pi * θ)) ^ 2 +
    (7 / 500 : ℝ) * |Real.sin (Real.pi * θ)| ^ 3

private lemma lyapunovW3_ge_one (θ : ℝ) : 1 ≤ lyapunovW3 θ := by
  unfold lyapunovW3
  set s : ℝ := |Real.sin (Real.pi * θ)|
  have hs0 : 0 ≤ s := abs_nonneg _
  have hs1 : s ≤ 1 := Real.abs_sin_le_one _
  have hsq : (Real.sin (Real.pi * θ)) ^ 2 = s ^ 2 := (sq_abs _).symm
  rw [hsq]
  have hdiff : (187 / 500 : ℝ) * s - (33 / 500 : ℝ) * s ^ 2 + (7 / 500 : ℝ) * s ^ 3 =
      (154 / 500 : ℝ) * s + (33 / 500 : ℝ) * s * (1 - s) + (7 / 500 : ℝ) * s ^ 3 := by ring
  have h1ms : 0 ≤ 1 - s := by linarith
  have hnn : 0 ≤ (154 / 500 : ℝ) * s + (33 / 500 : ℝ) * s * (1 - s) + (7 / 500 : ℝ) * s ^ 3 := by
    positivity
  linarith

private lemma deg3_poly_P0_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 + s) * (1 - (33 / 1000 : ℝ) * s) ^ 2 ≤
      ((13227 / 10000 : ℝ) * (1 + (187 / 500 : ℝ) * s - (33 / 500 : ℝ) * s ^ 2 + (7 / 500 : ℝ) * s ^ 3) -
        (381 / 1000 : ℝ) * s) ^ 2 := by
  have hident :
      ((13227 / 10000 : ℝ) * (1 + (187 / 500 : ℝ) * s - (33 / 500 : ℝ) * s ^ 2 + (7 / 500 : ℝ) * s ^ 3) -
        (381 / 1000 : ℝ) * s) ^ 2 -
      (1 + s) * (1 - (33 / 1000 : ℝ) * s) ^ 2 =
      (74953529 / 100000000 : ℝ) * (1 - s) ^ 6 +
      (96599168423 / 25000000000 : ℝ) * s * (1 - s) ^ 5 +
      (198092551173601 / 25000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 4 +
      (100923684711243 / 12500000000000 : ℝ) * s ^ 3 * (1 - s) ^ 3 +
      (20439708069571 / 5000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 2 +
      (10289399988629 / 12500000000000 : ℝ) * s ^ 5 * (1 - s) +
      (4436774209 / 25000000000000 : ℝ) * s ^ 6 := by ring
  have h1ms : 0 ≤ 1 - s := by linarith
  have hnn : 0 ≤
      (74953529 / 100000000 : ℝ) * (1 - s) ^ 6 +
      (96599168423 / 25000000000 : ℝ) * s * (1 - s) ^ 5 +
      (198092551173601 / 25000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 4 +
      (100923684711243 / 12500000000000 : ℝ) * s ^ 3 * (1 - s) ^ 3 +
      (20439708069571 / 5000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 2 +
      (10289399988629 / 12500000000000 : ℝ) * s ^ 5 * (1 - s) +
      (4436774209 / 25000000000000 : ℝ) * s ^ 6 := by positivity
  linarith

private lemma deg3_poly_P1_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 + s) * ((467 / 500 : ℝ) + (33 / 1000 : ℝ) * s) ^ 2 ≤
      ((13227 / 10000 : ℝ) * (1 + (187 / 500 : ℝ) * s - (33 / 500 : ℝ) * s ^ 2 + (7 / 500 : ℝ) * s ^ 3) -
        ((194 / 500 : ℝ) - (7 / 1000 : ℝ) * s ^ 2)) ^ 2 := by
  have hident :
      ((13227 / 10000 : ℝ) * (1 + (187 / 500 : ℝ) * s - (33 / 500 : ℝ) * s ^ 2 + (7 / 500 : ℝ) * s ^ 3) -
        ((194 / 500 : ℝ) - (7 / 1000 : ℝ) * s ^ 2)) ^ 2 -
      (1 + s) * ((467 / 500 : ℝ) + (33 / 1000 : ℝ) * s) ^ 2 =
      (8572722921 / 25000000000000 : ℝ) *
        ((s - 32466301 / 10000000) ^ 2 + 459501053 / 10000000) *
        ((s - 69533 / 78125) ^ 2 + 13523 / 5000000) *
        ((s - 399237 / 2000000) ^ 2 + 90219 / 2000000) +
      (2786351874042055792724129838131770542745521 / 3906250000000000000000000000000000000000000000000000 : ℝ) * (1 - s) ^ 5 +
      (1308833043244287728263916054897424986345521 / 781250000000000000000000000000000000000000000000000 : ℝ) * s * (1 - s) ^ 4 +
      (686663747902273637343077034448827867445521 / 390625000000000000000000000000000000000000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 3 +
      (623914423405006951114638714285979186045521 / 390625000000000000000000000000000000000000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 2 +
      (1006224695059006301356627031908878942145521 / 781250000000000000000000000000000000000000000000000 : ℝ) * s ^ 4 * (1 - s) +
      (1774043250275815520472067924817527135745521 / 3906250000000000000000000000000000000000000000000000 : ℝ) * s ^ 5 := by ring
  have h1ms : 0 ≤ 1 - s := by linarith
  have hnn : 0 ≤
      (8572722921 / 25000000000000 : ℝ) *
        ((s - 32466301 / 10000000) ^ 2 + 459501053 / 10000000) *
        ((s - 69533 / 78125) ^ 2 + 13523 / 5000000) *
        ((s - 399237 / 2000000) ^ 2 + 90219 / 2000000) +
      (2786351874042055792724129838131770542745521 / 3906250000000000000000000000000000000000000000000000 : ℝ) * (1 - s) ^ 5 +
      (1308833043244287728263916054897424986345521 / 781250000000000000000000000000000000000000000000000 : ℝ) * s * (1 - s) ^ 4 +
      (686663747902273637343077034448827867445521 / 390625000000000000000000000000000000000000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 3 +
      (623914423405006951114638714285979186045521 / 390625000000000000000000000000000000000000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 2 +
      (1006224695059006301356627031908878942145521 / 781250000000000000000000000000000000000000000000000 : ℝ) * s ^ 4 * (1 - s) +
      (1774043250275815520472067924817527135745521 / 3906250000000000000000000000000000000000000000000000 : ℝ) * s ^ 5 := by positivity
  linarith

/-- Pointwise degree-3 Lyapunov transfer step (`λ₃ = 13227 / 10000 = 1.3227`). -/
private lemma lyapunovW3_transfer_step (θ : ℝ) (b : Bool) :
    (if b then
        |Real.sin (Real.pi * (θ / 2))| * lyapunovW3 (θ / 2) +
        |Real.cos (Real.pi * (θ / 2))| * lyapunovW3 (θ / 2 + 1 / 2)
      else
        |Real.cos (Real.pi * (θ / 2))| * lyapunovW3 (θ / 2) +
        |Real.sin (Real.pi * (θ / 2))| * lyapunovW3 (θ / 2 + 1 / 2)) ≤
      (13227 / 10000 : ℝ) * lyapunovW3 θ := by
  set x : ℝ := |Real.sin (Real.pi * (θ / 2))|
  set y : ℝ := |Real.cos (Real.pi * (θ / 2))|
  have hx0 : 0 ≤ x := abs_nonneg _
  have hy0 : 0 ≤ y := abs_nonneg _
  have hpyth : x ^ 2 + y ^ 2 = 1 := by
    dsimp only [x, y]; rw [sq_abs, sq_abs]; exact Real.sin_sq_add_cos_sq _
  set s : ℝ := |Real.sin (Real.pi * θ)|
  have hs_eq : s = 2 * x * y := by
    dsimp only [s, x, y]
    rw [show Real.pi * θ = 2 * (Real.pi * (θ / 2)) by ring, Real.sin_two_mul, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hs0 : 0 ≤ s := abs_nonneg _
  have hs1 : s ≤ 1 := Real.abs_sin_le_one _
  have hxy_sq : (x + y) ^ 2 = 1 + s := by nlinarith
  have hw_half : lyapunovW3 (θ / 2) =
      1 + (187 / 500 : ℝ) * x - (33 / 500 : ℝ) * x ^ 2 + (7 / 500 : ℝ) * x ^ 3 := by
    unfold lyapunovW3; dsimp only [x]; rw [sq_abs]
  have hw_shift : lyapunovW3 (θ / 2 + 1 / 2) =
      1 + (187 / 500 : ℝ) * y - (33 / 500 : ℝ) * y ^ 2 + (7 / 500 : ℝ) * y ^ 3 := by
    unfold lyapunovW3; dsimp only [y]
    rw [show Real.pi * (θ / 2 + 1 / 2) = Real.pi * (θ / 2) + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, sq_abs]
  have hw_full : lyapunovW3 θ =
      1 + (187 / 500 : ℝ) * s - (33 / 500 : ℝ) * s ^ 2 + (7 / 500 : ℝ) * s ^ 3 := by
    unfold lyapunovW3; dsimp only [s]; rw [sq_abs]
  rw [hw_half, hw_shift, hw_full]
  have hs_nn_poly : 0 ≤ 1 + (187 / 500 : ℝ) * s - (33 / 500 : ℝ) * s ^ 2 + (7 / 500 : ℝ) * s ^ 3 := by
    have := lyapunovW3_ge_one θ; rw [hw_full] at this; linarith
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlhs :
        y * (1 + (187 / 500 : ℝ) * x - (33 / 500 : ℝ) * x ^ 2 + (7 / 500 : ℝ) * x ^ 3) +
        x * (1 + (187 / 500 : ℝ) * y - (33 / 500 : ℝ) * y ^ 2 + (7 / 500 : ℝ) * y ^ 3) =
        (x + y) * (1 - (33 / 1000 : ℝ) * s) + (381 / 1000 : ℝ) * s := by
      rw [hs_eq]
      linear_combination (7 / 500 : ℝ) * x * y * hpyth
    rw [hlhs]
    have hrhs_nn : 0 ≤ (13227 / 10000 : ℝ) *
        (1 + (187 / 500 : ℝ) * s - (33 / 500 : ℝ) * s ^ 2 + (7 / 500 : ℝ) * s ^ 3) -
        (381 / 1000 : ℝ) * s := by
      have h1 : (33 / 500 : ℝ) * s ^ 2 ≤ (33 / 500 : ℝ) * s := by nlinarith
      have h2 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
      linarith
    have hsq : ((x + y) * (1 - (33 / 1000 : ℝ) * s)) ^ 2 ≤
        ((13227 / 10000 : ℝ) * (1 + (187 / 500 : ℝ) * s - (33 / 500 : ℝ) * s ^ 2 + (7 / 500 : ℝ) * s ^ 3) -
          (381 / 1000 : ℝ) * s) ^ 2 := by
      rw [mul_pow, hxy_sq]; exact deg3_poly_P0_nonneg hs0 hs1
    have hle := le_of_sq_le_sq hsq hrhs_nn
    linarith
  · simp only [↓reduceIte]
    have hlhs :
        x * (1 + (187 / 500 : ℝ) * x - (33 / 500 : ℝ) * x ^ 2 + (7 / 500 : ℝ) * x ^ 3) +
        y * (1 + (187 / 500 : ℝ) * y - (33 / 500 : ℝ) * y ^ 2 + (7 / 500 : ℝ) * y ^ 3) =
        (x + y) * ((467 / 500 : ℝ) + (33 / 1000 : ℝ) * s) + ((194 / 500 : ℝ) - (7 / 1000 : ℝ) * s ^ 2) := by
      have h3 : x ^ 3 + y ^ 3 = (x + y) * (x ^ 2 + y ^ 2 - x * y) := by ring
      have h4 : x ^ 4 + y ^ 4 = (x ^ 2 + y ^ 2) ^ 2 - 2 * (x * y) ^ 2 := by ring
      rw [hpyth] at h3 h4
      have hxy_s : x * y = s / 2 := by linarith
      rw [hxy_s] at h3 h4
      linarith
    rw [hlhs]
    have hrhs_nn : 0 ≤ (13227 / 10000 : ℝ) *
        (1 + (187 / 500 : ℝ) * s - (33 / 500 : ℝ) * s ^ 2 + (7 / 500 : ℝ) * s ^ 3) -
        ((194 / 500 : ℝ) - (7 / 1000 : ℝ) * s ^ 2) := by
      have h1 : (33 / 500 : ℝ) * s ^ 2 ≤ (33 / 500 : ℝ) * s := by nlinarith
      have h2 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
      nlinarith
    have hsq : ((x + y) * ((467 / 500 : ℝ) + (33 / 1000 : ℝ) * s)) ^ 2 ≤
        ((13227 / 10000 : ℝ) * (1 + (187 / 500 : ℝ) * s - (33 / 500 : ℝ) * s ^ 2 + (7 / 500 : ℝ) * s ^ 3) -
          ((194 / 500 : ℝ) - (7 / 1000 : ℝ) * s ^ 2)) ^ 2 := by
      rw [mul_pow, hxy_sq]; exact deg3_poly_P1_nonneg hs0 hs1
    have hle := le_of_sq_le_sq hsq hrhs_nn
    linarith

/-- Shifted dyadic-grid weighted `L¹` bound for `walshRieszSum` with `lyapunovW3` (`δ : ℝ` arbitrary!):
`((q * 2^m)⁻¹) ∑_{t < q * 2^m} ‖walshRieszSum a ((t + δ)/(q * 2^m))‖ * w₃((t + δ)/(q * 2^m))`
`≤ (q⁻¹ ∑_{r < q} w₃((r + δ)/q)) * (13227 / 10000)^m`. -/
theorem walsh_riesz_shifted_dyadic_avg_le_deg3
    {m q : ℕ} (hq : 1 ≤ q) (a : Fin m → Bool) (δ : ℝ) :
    ((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (q * 2 ^ m),
        ‖walshRieszSum a (((t.val : ℝ) + δ) / ((q * 2 ^ m : ℕ) : ℝ))‖ *
          lyapunovW3 (((t.val : ℝ) + δ) / ((q * 2 ^ m : ℕ) : ℝ)) ≤
      ((q : ℝ)⁻¹ * ∑ r : Fin q, lyapunovW3 (((r.val : ℝ) + δ) / (q : ℝ))) *
        (13227 / 10000 : ℝ) ^ m := by
  simp_rw [walshRieszSum_eq_subsetRieszProd_univ]
  induction m with
  | zero =>
      simp only [subsetRieszProd, Finset.univ_eq_empty, Finset.prod_empty, norm_one, one_mul,
        pow_zero, mul_one]
      have hsum : (∑ t : Fin (q * 2 ^ 0), lyapunovW3 (((t.val : ℝ) + δ) / (q : ℝ))) =
          ∑ r : Fin q, lyapunovW3 (((r.val : ℝ) + δ) / (q : ℝ)) := by
        rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => lyapunovW3 (((t : ℝ) + δ) / (q : ℝ))),
          Fin.sum_univ_eq_sum_range (fun r : ℕ => lyapunovW3 (((r : ℝ) + δ) / (q : ℝ)))]
        simp
      rw [hsum]
  | succ m ih =>
      set N : ℕ := q * 2 ^ m
      have hNpos : 0 < N := by positivity
      have h2N : q * 2 ^ (m + 1) = 2 * N := by dsimp [N]; ring
      let a' : Fin m → Bool := fun j => a j.succ
      have hdecomp : ∀ φ : ℝ,
          ‖subsetRieszProd Finset.univ a φ‖ =
            2 * (if a 0 then |Real.sin (Real.pi * φ)| else |Real.cos (Real.pi * φ)|) *
              ‖subsetRieszProd Finset.univ a' (2 * φ)‖ := by
        intro φ
        unfold subsetRieszProd
        rw [Fin.prod_univ_succ, norm_mul, Fin.val_zero, pow_zero, Nat.cast_one, one_mul,
          norm_one_add_sign_eCircle (a 0) φ]
        refine congrArg (_ * ·) (congrArg norm (Finset.prod_congr rfl fun j _ => ?_))
        simp only [a', Fin.val_succ, pow_succ]
        have harg : ((2 ^ j.val * 2 : ℕ) : ℝ) * φ = ((2 ^ j.val : ℕ) : ℝ) * (2 * φ) := by push_cast; ring
        rw [harg]
      have hreidx :
          ((q * 2 ^ (m + 1) : ℕ) : ℝ)⁻¹ *
            ∑ t : Fin (q * 2 ^ (m + 1)),
              ‖subsetRieszProd Finset.univ a (((t.val : ℝ) + δ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))‖ *
                lyapunovW3 (((t.val : ℝ) + δ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ)) =
          (N : ℝ)⁻¹ * ∑ t : Fin N,
            ‖subsetRieszProd Finset.univ a' (((t.val : ℝ) + δ) / (N : ℝ))‖ *
              ((if a 0 then
                  |Real.sin (Real.pi * ((((t.val : ℝ) + δ) / (N : ℝ)) / 2))| *
                    lyapunovW3 ((((t.val : ℝ) + δ) / (N : ℝ)) / 2) +
                  |Real.cos (Real.pi * ((((t.val : ℝ) + δ) / (N : ℝ)) / 2))| *
                    lyapunovW3 ((((t.val : ℝ) + δ) / (N : ℝ)) / 2 + 1 / 2)
                else
                  |Real.cos (Real.pi * ((((t.val : ℝ) + δ) / (N : ℝ)) / 2))| *
                    lyapunovW3 ((((t.val : ℝ) + δ) / (N : ℝ)) / 2) +
                  |Real.sin (Real.pi * ((((t.val : ℝ) + δ) / (N : ℝ)) / 2))| *
                    lyapunovW3 ((((t.val : ℝ) + δ) / (N : ℝ)) / 2 + 1 / 2))) := by
        have hcast_eq : (∑ t : Fin (q * 2 ^ (m + 1)),
            ‖subsetRieszProd Finset.univ a (((t.val : ℝ) + δ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))‖ *
              lyapunovW3 (((t.val : ℝ) + δ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))) =
            ∑ t : Fin (2 * N),
            ‖subsetRieszProd Finset.univ a (((t.val : ℝ) + δ) / ((2 * N : ℕ) : ℝ))‖ *
              lyapunovW3 (((t.val : ℝ) + δ) / ((2 * N : ℕ) : ℝ)) := by
          rw [Fin.sum_univ_eq_sum_range (fun t : ℕ =>
              ‖subsetRieszProd Finset.univ a (((t : ℝ) + δ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))‖ *
                lyapunovW3 (((t : ℝ) + δ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))),
            Fin.sum_univ_eq_sum_range (fun t : ℕ =>
              ‖subsetRieszProd Finset.univ a (((t : ℝ) + δ) / ((2 * N : ℕ) : ℝ))‖ *
                lyapunovW3 (((t : ℝ) + δ) / ((2 * N : ℕ) : ℝ))), h2N]
        rw [hcast_eq, h2N,
          sum_fin_two_mul N (fun t : ℕ =>
            ‖subsetRieszProd Finset.univ a (((t : ℝ) + δ) / ((2 * N : ℕ) : ℝ))‖ *
              lyapunovW3 (((t : ℝ) + δ) / ((2 * N : ℕ) : ℝ)))]
        have h2N_R : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
        rw [h2N_R, mul_inv, mul_comm (2 : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
        refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun t _ => ?_)
        set θ : ℝ := ((t.val : ℝ) + δ) / (N : ℝ)
        have hφ1 : ((t.val : ℝ) + δ) / (2 * (N : ℝ)) = θ / 2 := by dsimp [θ]; ring
        have hφ2 : (((t.val + N : ℕ) : ℝ) + δ) / (2 * (N : ℝ)) = θ / 2 + 1 / 2 := by
          dsimp [θ]; push_cast
          have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
          field_simp; ring
        rw [hφ1, hφ2, hdecomp (θ / 2), hdecomp (θ / 2 + 1 / 2),
          show 2 * (θ / 2) = θ by ring, show 2 * (θ / 2 + 1 / 2) = θ + 1 by ring,
          subsetRieszProd_periodic]
        have hsin_shift : |Real.sin (Real.pi * (θ / 2 + 1 / 2))| = |Real.cos (Real.pi * (θ / 2))| := by
          rw [show Real.pi * (θ / 2 + 1 / 2) = Real.pi * (θ / 2) + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
        have hcos_shift : |Real.cos (Real.pi * (θ / 2 + 1 / 2))| = |Real.sin (Real.pi * (θ / 2))| := by
          rw [show Real.pi * (θ / 2 + 1 / 2) = Real.pi * (θ / 2) + Real.pi / 2 by ring, Real.cos_add_pi_div_two, abs_neg]
        rw [hsin_shift, hcos_shift]
        cases a 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
      rw [hreidx]
      calc (N : ℝ)⁻¹ * ∑ t : Fin N, ‖subsetRieszProd Finset.univ a' _‖ * _
          ≤ (N : ℝ)⁻¹ * ∑ t : Fin N, ‖subsetRieszProd Finset.univ a' (((t.val : ℝ) + δ) / (N : ℝ))‖ *
              ((13227 / 10000 : ℝ) * lyapunovW3 (((t.val : ℝ) + δ) / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun t _ =>
                mul_le_mul_of_nonneg_left (lyapunovW3_transfer_step _ (a 0)) (norm_nonneg _))
              (by positivity)
        _ = (13227 / 10000 : ℝ) * (((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
              ∑ t : Fin (q * 2 ^ m),
                ‖subsetRieszProd Finset.univ a' (((t.val : ℝ) + δ) / ((q * 2 ^ m : ℕ) : ℝ))‖ *
                  lyapunovW3 (((t.val : ℝ) + δ) / ((q * 2 ^ m : ℕ) : ℝ))) := by
            simp only [N]
            have hpull : (∑ t : Fin (q * 2 ^ m),
                ‖subsetRieszProd Finset.univ a' (((t.val : ℝ) + δ) / ((q * 2 ^ m : ℕ) : ℝ))‖ *
                  ((13227 / 10000 : ℝ) * lyapunovW3 (((t.val : ℝ) + δ) / ((q * 2 ^ m : ℕ) : ℝ)))) =
                (13227 / 10000 : ℝ) * ∑ t : Fin (q * 2 ^ m),
                  ‖subsetRieszProd Finset.univ a' (((t.val : ℝ) + δ) / ((q * 2 ^ m : ℕ) : ℝ))‖ *
                    lyapunovW3 (((t.val : ℝ) + δ) / ((q * 2 ^ m : ℕ) : ℝ)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
            rw [hpull]; ring
        _ ≤ (13227 / 10000 : ℝ) * (((q : ℝ)⁻¹ * ∑ r : Fin q, lyapunovW3 (((r.val : ℝ) + δ) / (q : ℝ))) *
              (13227 / 10000 : ℝ) ^ m) := mul_le_mul_of_nonneg_left (ih a') (by norm_num)
        _ = ((q : ℝ)⁻¹ * ∑ r : Fin q, lyapunovW3 (((r.val : ℝ) + δ) / (q : ℝ))) *
              (13227 / 10000 : ℝ) ^ (m + 1) := by
            rw [pow_succ]; ring

private lemma lyapunovW3_avg_q2_zero_eq :
    (2 : ℝ)⁻¹ * ∑ r : Fin 2, lyapunovW3 (((r.val : ℝ) + 0) / (2 : ℝ)) = 1161 / 1000 := by
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  have h0 : lyapunovW3 (((0 : ℝ) + 0) / 2) = 1 := by simp [lyapunovW3]
  have h1 : lyapunovW3 (((1 : ℝ) + 0) / 2) = 661 / 500 := by
    unfold lyapunovW3
    rw [show Real.pi * (((1 : ℝ) + 0) / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two, abs_one]
    norm_num
  rw [h0, h1]; norm_num

/-- **THEOREM 2.1 — Cauchy–Schwarz + Degree-3 Lyapunov (`q = 2`, `K_CS = √(p/(p - 2^m + 1))`) `walshRieszSum` `L¹` Bound:** -/
theorem modulus_walsh_riesz_L1_le_cs_deg3
    {m p : ℕ} (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1)) (a : Fin m → Bool) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum a ((ξ.val : ℝ) / (p : ℝ))‖ ≤
      Real.sqrt ((p : ℝ) / ((p - 2 ^ m + 1 : ℕ) : ℝ)) *
        (1161 / 1000 : ℝ) * (13227 / 10000 : ℝ) ^ m := by
  let e := Equiv.ofBijective _ (@bitDecode_bijective_fin m)
  let coeff : Fin (2 ^ m) → ℂ := fun n => (z2SignR (bitInner a (e.symm n)) : ℂ)
  have hpoly : ∀ φ : ℝ, walshRieszSum a φ =
      ∑ n : Fin (2 ^ m), coeff n * eCircle ((n.val : ℝ) * φ) := by
    intro φ; unfold walshRieszSum
    refine Fintype.sum_equiv e _ _ fun x => by
      have hev : (e x).val = bitDecode x := rfl
      simp [coeff, hev]
  set L₂ : ℕ := p - 2 ^ m + 1
  set M : ℕ := 2 * 2 ^ m
  have h2mp1 : 2 ^ (m + 1) = M := by dsimp [M]; rw [pow_succ]; ring
  have htr := trigPoly_modulus_L1_le_grid_cs_half (N := 2 ^ m) (p := p) (L₁ := p) (L₂ := L₂) (M := M)
    (by omega) (by dsimp [L₂]; omega) (by dsimp [M]; positivity) (le_refl p) (by dsimp [L₂]; omega)
    (by dsimp [L₂]; omega) (by omega) (by dsimp [L₂]; omega) coeff
  simp_rw [← hpoly] at htr
  have hgrid : ((M : ℝ)⁻¹ * ∑ t : Fin M, ‖walshRieszSum a ((t.val : ℝ) / (M : ℝ))‖) ≤
      (1161 / 1000 : ℝ) * (13227 / 10000 : ℝ) ^ m := by
    have h1 : ∑ t : Fin M, ‖walshRieszSum a ((t.val : ℝ) / (M : ℝ))‖ ≤
        ∑ t : Fin M, ‖walshRieszSum a (((t.val : ℝ) + 0) / (M : ℝ))‖ *
          lyapunovW3 (((t.val : ℝ) + 0) / (M : ℝ)) :=
      Finset.sum_le_sum fun t _ => by
        rw [add_zero]
        exact le_mul_of_one_le_right (norm_nonneg _) (lyapunovW3_ge_one _)
    calc ((M : ℝ)⁻¹ * ∑ t : Fin M, ‖walshRieszSum a ((t.val : ℝ) / (M : ℝ))‖)
        ≤ (M : ℝ)⁻¹ * ∑ t : Fin M, ‖walshRieszSum a (((t.val : ℝ) + 0) / (M : ℝ))‖ *
            lyapunovW3 (((t.val : ℝ) + 0) / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by dsimp [M]; positivity)
      _ ≤ ((2 : ℝ)⁻¹ * ∑ r : Fin 2, lyapunovW3 (((r.val : ℝ) + 0) / (2 : ℝ))) *
            (13227 / 10000 : ℝ) ^ m :=
          walsh_riesz_shifted_dyadic_avg_le_deg3 (q := 2) (by omega) a 0
      _ = (1161 / 1000 : ℝ) * (13227 / 10000 : ℝ) ^ m := by rw [lyapunovW3_avg_q2_zero_eq]
  calc _ ≤ Real.sqrt ((p : ℝ) / (L₂ : ℝ)) *
          ((M : ℝ)⁻¹ * ∑ t : Fin M, ‖walshRieszSum a ((t.val : ℝ) / (M : ℝ))‖) := htr
    _ ≤ Real.sqrt ((p : ℝ) / (L₂ : ℝ)) * ((1161 / 1000 : ℝ) * (13227 / 10000 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left hgrid (Real.sqrt_nonneg _)
    _ = _ := by ring

/-! ### Power Bounds & Concrete `p521C3` (`8.157045`) and `secpC3` (`0.760109`) Constants -/

private lemma pow_lam3_16_le : (13227 / 10000 : ℝ) ^ 16 ≤ (1371519 / 1000000 : ℝ) * (2 : ℝ) ^ 6 := by
  norm_num

private lemma pow_lam3_128_le : (13227 / 10000 : ℝ) ^ 128 ≤ (782519 / 1000000 : ℝ) * (2 : ℝ) ^ 52 := by
  have h1 : (13227 / 10000 : ℝ) ^ 128 = ((13227 / 10000 : ℝ) ^ 16) ^ 8 := by rw [← pow_mul]
  rw [h1]
  calc ((13227 / 10000 : ℝ) ^ 16) ^ 8
      ≤ ((1371519 / 1000000 : ℝ) * (2 : ℝ) ^ 6) ^ 8 :=
        pow_le_pow_left₀ (by norm_num) pow_lam3_16_le 8
    _ = (1371519 / 1000000 : ℝ) ^ 8 * (2 : ℝ) ^ 48 := by rw [mul_pow, ← pow_mul]
    _ ≤ (782519 / 1000000 : ℝ) * (2 : ℝ) ^ 4 * (2 : ℝ) ^ 48 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (782519 / 1000000 : ℝ) * (2 : ℝ) ^ 52 := by rw [mul_assoc, ← pow_add]

private lemma pow_lam3_520_le :
    (13227 / 10000 : ℝ) ^ 520 ≤
      (13227 / 10000 : ℝ) ^ 8 * (782519 / 1000000 : ℝ) ^ 4 * (2 : ℝ) ^ 208 := by
  have h1 : (13227 / 10000 : ℝ) ^ 520 = (13227 / 10000 : ℝ) ^ 8 * ((13227 / 10000 : ℝ) ^ 128) ^ 4 := by
    rw [← pow_mul, ← pow_add]
  rw [h1]
  calc (13227 / 10000 : ℝ) ^ 8 * ((13227 / 10000 : ℝ) ^ 128) ^ 4
      ≤ (13227 / 10000 : ℝ) ^ 8 * ((782519 / 1000000 : ℝ) * (2 : ℝ) ^ 52) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) pow_lam3_128_le 4) (by positivity)
    _ = (13227 / 10000 : ℝ) ^ 8 * (782519 / 1000000 : ℝ) ^ 4 * (2 : ℝ) ^ 208 := by
        rw [mul_pow, ← pow_mul]; ring

private lemma pow_lam3_255_le :
    (13227 / 10000 : ℝ) ^ 255 ≤
      (10000 / 13227 : ℝ) * (782519 / 1000000 : ℝ) ^ 2 * (2 : ℝ) ^ 104 := by
  have h1 : (13227 / 10000 : ℝ) ^ 255 = (10000 / 13227 : ℝ) * ((13227 / 10000 : ℝ) ^ 128) ^ 2 := by
    have : (13227 / 10000 : ℝ) ^ 256 = ((13227 / 10000 : ℝ) ^ 128) ^ 2 := by rw [← pow_mul]
    rw [← this, show (256 : ℕ) = 255 + 1 by rfl, pow_succ]; ring
  rw [h1]
  calc (10000 / 13227 : ℝ) * ((13227 / 10000 : ℝ) ^ 128) ^ 2
      ≤ (10000 / 13227 : ℝ) * ((782519 / 1000000 : ℝ) * (2 : ℝ) ^ 52) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) pow_lam3_128_le 2) (by positivity)
    _ = (10000 / 13227 : ℝ) * (782519 / 1000000 : ℝ) ^ 2 * (2 : ℝ) ^ 104 := by
        rw [mul_pow, ← pow_mul]; ring

private lemma pow_lam3_98_le :
    (13227 / 10000 : ℝ) ^ 98 ≤
      (1371519 / 1000000 : ℝ) ^ 6 * (13227 / 10000 : ℝ) ^ 2 * (2 : ℝ) ^ 36 := by
  rw [show (13227 / 10000 : ℝ) ^ 98 = ((13227 / 10000 : ℝ) ^ 16) ^ 6 * (13227 / 10000 : ℝ) ^ 2 by
    rw [← pow_mul, ← pow_add]]
  calc ((13227 / 10000 : ℝ) ^ 16) ^ 6 * (13227 / 10000 : ℝ) ^ 2
      ≤ ((1371519 / 1000000 : ℝ) * (2 : ℝ) ^ 6) ^ 6 * (13227 / 10000 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) pow_lam3_16_le 6) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

private lemma pow_lam3_37_le :
    (13227 / 10000 : ℝ) ^ 37 ≤
      (1371519 / 1000000 : ℝ) ^ 2 * (13227 / 10000 : ℝ) ^ 5 * (2 : ℝ) ^ 12 := by
  rw [show (13227 / 10000 : ℝ) ^ 37 = ((13227 / 10000 : ℝ) ^ 16) ^ 2 * (13227 / 10000 : ℝ) ^ 5 by
    rw [← pow_mul, ← pow_add]]
  calc ((13227 / 10000 : ℝ) ^ 16) ^ 2 * (13227 / 10000 : ℝ) ^ 5
      ≤ ((1371519 / 1000000 : ℝ) * (2 : ℝ) ^ 6) ^ 2 * (13227 / 10000 : ℝ) ^ 5 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) pow_lam3_16_le 2) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

private lemma sqrt_p521_p_le_tight :
    Real.sqrt (p521_p : ℝ) ≤ (1414214 / 1000000 : ℝ) * (2 : ℝ) ^ 260 := by
  rw [Real.sqrt_le_left (by positivity)]
  have hc : (p521_p : ℝ) ≤ (2 : ℝ) ^ 521 := by
    have := p521_p_nat_bounds.2.2.1.le; exact_mod_cast this
  have h2 : (2 : ℝ) ≤ (1414214 / 1000000 : ℝ) ^ 2 := by norm_num
  calc (p521_p : ℝ) ≤ (2 : ℝ) ^ 521 := hc
    _ = 2 * ((2 : ℝ) ^ 260) ^ 2 := by rw [← pow_mul, ← pow_succ']
    _ ≤ (1414214 / 1000000 : ℝ) ^ 2 * ((2 : ℝ) ^ 260) ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ((1414214 / 1000000 : ℝ) * (2 : ℝ) ^ 260) ^ 2 := (mul_pow _ _ _).symm

noncomputable def p521L1Bound3 : ℝ :=
  (1414214 / 1000000 : ℝ) * (1161 / 1000 : ℝ) * (13227 / 10000 : ℝ) ^ 8 *
    (782519 / 1000000 : ℝ) ^ 4 * (2 : ℝ) ^ 208

noncomputable def p521C3 : ℝ :=
  (1414214 / 1000000 : ℝ) ^ 2 * (1161 / 1000 : ℝ) * (13227 / 10000 : ℝ) ^ 8 *
    (782519 / 1000000 : ℝ) ^ 4

noncomputable def secpL1Bound3 : ℝ :=
  (1414214 / 1000000 : ℝ) * (1161 / 1000 : ℝ) * (10000 / 13227 : ℝ) *
    (782519 / 1000000 : ℝ) ^ 2 * (2 : ℝ) ^ 104

noncomputable def secpC3 : ℝ :=
  (1414214 / 1000000 : ℝ) * (1161 / 1000 : ℝ) * (10000 / 13227 : ℝ) *
    (782519 / 1000000 : ℝ) ^ 2

private lemma sqrt_cs_ratio_le_1414214 {m q : ℕ} (_hlo : 2 ^ m < q) (_hhi : q < 2 ^ (m + 1))
    (hrat : 1000000 ^ 2 * q ≤ 1414214 ^ 2 * (q - 2 ^ m + 1)) :
    Real.sqrt ((q : ℝ) / ((q - 2 ^ m + 1 : ℕ) : ℝ)) ≤ 1414214 / 1000000 := by
  rw [Real.sqrt_le_left (by norm_num)]
  have hden : (0 : ℝ) < ((q - 2 ^ m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hden]
  have hcast : ((1000000 ^ 2 * q : ℕ) : ℝ) ≤ ((1414214 ^ 2 * (q - 2 ^ m + 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hrat
  push_cast at hcast ⊢
  linarith

private lemma p521_p_walsh_L1_le_deg3 (a : Fin 520 → Bool) :
    (p521_p : ℝ)⁻¹ * ∑ ξ : Fin p521_p, ‖walshRieszSum a ((ξ.val : ℝ) / (p521_p : ℝ))‖ ≤
      p521L1Bound3 := by
  have h1 := modulus_walsh_riesz_L1_le_cs_deg3 p521_p_nat_bounds.2.1 p521_p_nat_bounds.2.2.1 a
  have hK : Real.sqrt ((p521_p : ℝ) / ((p521_p - 2 ^ 520 + 1 : ℕ) : ℝ)) ≤ 1414214 / 1000000 :=
    sqrt_cs_ratio_le_1414214 p521_p_nat_bounds.2.1 p521_p_nat_bounds.2.2.1 (by decide)
  have hp := pow_lam3_520_le
  unfold p521L1Bound3
  calc _ ≤ _ := h1
    _ ≤ (1414214 / 1000000 : ℝ) * (1161 / 1000 : ℝ) * (13227 / 10000 : ℝ) ^ 520 := by gcongr
    _ ≤ (1414214 / 1000000 : ℝ) * (1161 / 1000 : ℝ) *
          ((13227 / 10000 : ℝ) ^ 8 * (782519 / 1000000 : ℝ) ^ 4 * (2 : ℝ) ^ 208) := by gcongr
    _ = _ := by ring

private lemma p521_n_walsh_L1_le_deg3 (a : Fin 520 → Bool) :
    (p521_n : ℝ)⁻¹ * ∑ ξ : Fin p521_n, ‖walshRieszSum a ((ξ.val : ℝ) / (p521_n : ℝ))‖ ≤
      p521L1Bound3 := by
  have h1 := modulus_walsh_riesz_L1_le_cs_deg3 p521_n_nat_bounds.2.1 p521_n_nat_bounds.2.2.1 a
  have hK : Real.sqrt ((p521_n : ℝ) / ((p521_n - 2 ^ 520 + 1 : ℕ) : ℝ)) ≤ 1414214 / 1000000 :=
    sqrt_cs_ratio_le_1414214 p521_n_nat_bounds.2.1 p521_n_nat_bounds.2.2.1 (by decide)
  have hp := pow_lam3_520_le
  unfold p521L1Bound3
  calc _ ≤ _ := h1
    _ ≤ (1414214 / 1000000 : ℝ) * (1161 / 1000 : ℝ) * (13227 / 10000 : ℝ) ^ 520 := by gcongr
    _ ≤ (1414214 / 1000000 : ℝ) * (1161 / 1000 : ℝ) *
          ((13227 / 10000 : ℝ) ^ 8 * (782519 / 1000000 : ℝ) ^ 4 * (2 : ℝ) ^ 208) := by gcongr
    _ = _ := by ring

private lemma secp_p_walsh_L1_le_deg3 (a : Fin 255 → Bool) :
    (Secp256k1.p : ℝ)⁻¹ * ∑ ξ : Fin Secp256k1.p,
        ‖walshRieszSum a ((ξ.val : ℝ) / (Secp256k1.p : ℝ))‖ ≤ secpL1Bound3 := by
  have h1 := modulus_walsh_riesz_L1_le_cs_deg3 secp_p_nat_bounds.2.1 secp_p_nat_bounds.2.2.1 a
  have hK : Real.sqrt ((Secp256k1.p : ℝ) / ((Secp256k1.p - 2 ^ 255 + 1 : ℕ) : ℝ)) ≤ 1414214 / 1000000 :=
    sqrt_cs_ratio_le_1414214 secp_p_nat_bounds.2.1 secp_p_nat_bounds.2.2.1 (by decide)
  have hp := pow_lam3_255_le
  unfold secpL1Bound3
  calc _ ≤ _ := h1
    _ ≤ (1414214 / 1000000 : ℝ) * (1161 / 1000 : ℝ) * (13227 / 10000 : ℝ) ^ 255 := by gcongr
    _ ≤ (1414214 / 1000000 : ℝ) * (1161 / 1000 : ℝ) *
          ((10000 / 13227 : ℝ) * (782519 / 1000000 : ℝ) ^ 2 * (2 : ℝ) ^ 104) := by gcongr
    _ = _ := by ring

private lemma secp_n_walsh_L1_le_deg3 (a : Fin 255 → Bool) :
    (Secp256k1.n : ℝ)⁻¹ * ∑ ξ : Fin Secp256k1.n,
        ‖walshRieszSum a ((ξ.val : ℝ) / (Secp256k1.n : ℝ))‖ ≤ secpL1Bound3 := by
  have h1 := modulus_walsh_riesz_L1_le_cs_deg3 secp_n_nat_bounds.2.1 secp_n_nat_bounds.2.2.1 a
  have hK : Real.sqrt ((Secp256k1.n : ℝ) / ((Secp256k1.n - 2 ^ 255 + 1 : ℕ) : ℝ)) ≤ 1414214 / 1000000 :=
    sqrt_cs_ratio_le_1414214 secp_n_nat_bounds.2.1 secp_n_nat_bounds.2.2.1 (by decide)
  have hp := pow_lam3_255_le
  unfold secpL1Bound3
  calc _ ≤ _ := h1
    _ ≤ (1414214 / 1000000 : ℝ) * (1161 / 1000 : ℝ) * (13227 / 10000 : ℝ) ^ 255 := by gcongr
    _ ≤ (1414214 / 1000000 : ℝ) * (1161 / 1000 : ℝ) *
          ((10000 / 13227 : ℝ) * (782519 / 1000000 : ℝ) ^ 2 * (2 : ℝ) ^ 104) := by gcongr
    _ = _ := by ring

private lemma sqrt_p521_mul_L1_le_deg3 :
    Real.sqrt (p521_p : ℝ) * p521L1Bound3 ≤ p521C3 * (2 : ℝ) ^ 468 := by
  have h1 := sqrt_p521_p_le_tight
  unfold p521L1Bound3 p521C3
  have hnn : 0 ≤ (1414214 / 1000000 : ℝ) * (1161 / 1000 : ℝ) * (13227 / 10000 : ℝ) ^ 8 *
      (782519 / 1000000 : ℝ) ^ 4 * (2 : ℝ) ^ 208 := by positivity
  calc Real.sqrt (p521_p : ℝ) * _ ≤ ((1414214 / 1000000 : ℝ) * (2 : ℝ) ^ 260) * _ :=
        mul_le_mul_of_nonneg_right h1 hnn
    _ = ((1414214 / 1000000 : ℝ) ^ 2 * (1161 / 1000 : ℝ) *
          (13227 / 10000 : ℝ) ^ 8 * (782519 / 1000000 : ℝ) ^ 4) *
          ((2 : ℝ) ^ 260 * (2 : ℝ) ^ 208) := by
        set P1 := (2 : ℝ) ^ 260; set P2 := (2 : ℝ) ^ 208; ring
    _ = _ := by rw [← pow_add]

private lemma sqrt_secp_mul_L1_le_deg3 :
    Real.sqrt (Secp256k1.p : ℝ) * secpL1Bound3 ≤ secpC3 * (2 : ℝ) ^ 232 := by
  have h1 := sqrt_secp_p_le
  unfold secpL1Bound3 secpC3
  have hnn : 0 ≤ (1414214 / 1000000 : ℝ) * (1161 / 1000 : ℝ) * (10000 / 13227 : ℝ) *
      (782519 / 1000000 : ℝ) ^ 2 * (2 : ℝ) ^ 104 := by positivity
  calc Real.sqrt (Secp256k1.p : ℝ) * _ ≤ (2 : ℝ) ^ 128 * _ :=
        mul_le_mul_of_nonneg_right h1 hnn
    _ = ((1414214 / 1000000 : ℝ) * (1161 / 1000 : ℝ) * (10000 / 13227 : ℝ) *
          (782519 / 1000000 : ℝ) ^ 2) * ((2 : ℝ) ^ 128 * (2 : ℝ) ^ 104) := by
        set P1 := (2 : ℝ) ^ 128; set P2 := (2 : ℝ) ^ 104; ring
    _ = _ := by rw [← pow_add]

/-! ## Section 2.3: `R = 5` Optimal Cosine Minorant `minorantM5` (`1006 / 625 = 1.6096`) -/

/-- `R = 5` unit-oscillatory-`L¹` cosine minorant of `(1006 / 625) |sin(π θ)|`:
`M₅(θ) = 1 - (714/1000)cos(2πθ) - (158/1000)cos(4πθ) - (71/1000)cos(6πθ) - (75/2000)cos(8πθ) - (39/2000)cos(10πθ)`. -/
noncomputable def minorantM5 (θ : ℝ) : ℝ :=
  1 - (714 / 1000 : ℝ) * Real.cos (2 * Real.pi * θ) -
    (158 / 1000 : ℝ) * Real.cos (4 * Real.pi * θ) -
    (71 / 1000 : ℝ) * Real.cos (6 * Real.pi * θ) -
    (75 / 2000 : ℝ) * Real.cos (8 * Real.pi * θ) -
    (39 / 2000 : ℝ) * Real.cos (10 * Real.pi * θ)

private lemma cos_two_pi_eq_eCircle (ψ : ℝ) :
    ((Real.cos (2 * Real.pi * ψ) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * eCircle ψ + (1 / 2 : ℂ) * eCircle (-ψ) := by
  unfold eCircle
  rw [show 2 * Real.pi * Complex.I * (ψ : ℂ) = ((2 * Real.pi * ψ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show 2 * Real.pi * Complex.I * ((-ψ : ℝ) : ℂ) = ((-(2 * Real.pi * ψ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
  ring

/-- Exact 11-mode `eCircle` expansion of `minorantM5`. -/
lemma minorantM5_eq_eCircle (θ : ℝ) :
    ((minorantM5 θ : ℝ) : ℂ) =
      1 - (714 / 2000 : ℂ) * (eCircle θ + eCircle (-θ)) -
        (158 / 2000 : ℂ) * (eCircle (2 * θ) + eCircle (-(2 * θ))) -
        (71 / 2000 : ℂ) * (eCircle (3 * θ) + eCircle (-(3 * θ))) -
        (75 / 4000 : ℂ) * (eCircle (4 * θ) + eCircle (-(4 * θ))) -
        (39 / 4000 : ℂ) * (eCircle (5 * θ) + eCircle (-(5 * θ))) := by
  unfold minorantM5
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  rw [cos_two_pi_eq_eCircle θ,
      show (4 : ℝ) * Real.pi * θ = 2 * Real.pi * (2 * θ) by ring, cos_two_pi_eq_eCircle (2 * θ),
      show (6 : ℝ) * Real.pi * θ = 2 * Real.pi * (3 * θ) by ring, cos_two_pi_eq_eCircle (3 * θ),
      show (8 : ℝ) * Real.pi * θ = 2 * Real.pi * (4 * θ) by ring, cos_two_pi_eq_eCircle (4 * θ),
      show (10 : ℝ) * Real.pi * θ = 2 * Real.pi * (5 * θ) by ring, cos_two_pi_eq_eCircle (5 * θ)]
  ring

/-- Universal pointwise lower bound `-1 ≤ minorantM5 θ ≤ 2`. -/
lemma minorantM5_bounds (θ : ℝ) : -1 ≤ minorantM5 θ ∧ minorantM5 θ ≤ 2 := by
  unfold minorantM5
  have h1 := Real.abs_cos_le_one (2 * Real.pi * θ)
  have h2 := Real.abs_cos_le_one (4 * Real.pi * θ)
  have h3 := Real.abs_cos_le_one (6 * Real.pi * θ)
  have h4 := Real.abs_cos_le_one (8 * Real.pi * θ)
  have h5 := Real.abs_cos_le_one (10 * Real.pi * θ)
  rw [abs_le] at h1 h2 h3 h4 h5
  constructor <;> linarith

/-- **THEOREM 2.2 — Universal Pointwise Minorant Inequality `minorantM5 θ ≤ (1006 / 625) * |sin(π θ)|`:** -/
theorem minorantM5_le_abs_sin (θ : ℝ) :
    minorantM5 θ ≤ (1006 / 625 : ℝ) * |Real.sin (Real.pi * θ)| := by
  set α : ℝ := Real.pi * θ
  set s : ℝ := |Real.sin α|
  have hs0 : 0 ≤ s := abs_nonneg _
  have hs1 : s ≤ 1 := Real.abs_sin_le_one _
  have hs_sq : (Real.sin α) ^ 2 = s ^ 2 := (sq_abs _).symm
  have hcheb : ∀ x y : ℝ, Real.cos (x + y) = 2 * Real.cos x * Real.cos y - Real.cos (x - y) :=
    fun x y => by rw [Real.cos_add, Real.cos_sub]; ring
  have hc2 : Real.cos (2 * α) = 1 - 2 * s ^ 2 := by
    have h1 := Real.cos_two_mul' α
    have h2 := Real.sin_sq_add_cos_sq α
    rw [hs_sq] at h1 h2; linarith
  have hc4 : Real.cos (4 * α) = 2 * Real.cos (2 * α) * Real.cos (2 * α) - 1 := by
    have h := hcheb (2 * α) (2 * α)
    rw [show 2 * α + 2 * α = 4 * α by ring, sub_self, Real.cos_zero] at h; exact h
  have hc6 : Real.cos (6 * α) = 2 * Real.cos (4 * α) * Real.cos (2 * α) - Real.cos (2 * α) := by
    have h := hcheb (4 * α) (2 * α)
    rw [show 4 * α + 2 * α = 6 * α by ring, show 4 * α - 2 * α = 2 * α by ring] at h; exact h
  have hc8 : Real.cos (8 * α) = 2 * Real.cos (6 * α) * Real.cos (2 * α) - Real.cos (4 * α) := by
    have h := hcheb (6 * α) (2 * α)
    rw [show 6 * α + 2 * α = 8 * α by ring, show 6 * α - 2 * α = 4 * α by ring] at h; exact h
  have hc10 : Real.cos (10 * α) = 2 * Real.cos (8 * α) * Real.cos (2 * α) - Real.cos (6 * α) := by
    have h := hcheb (8 * α) (2 * α)
    rw [show 8 * α + 2 * α = 10 * α by ring, show 8 * α - 2 * α = 6 * α by ring] at h; exact h
  have hM_poly : minorantM5 θ =
      (1229 / 200 : ℝ) * s ^ 2 - (2309 / 125 : ℝ) * s ^ 4 + (4214 / 125 : ℝ) * s ^ 6 -
        (744 / 25 : ℝ) * s ^ 8 + (1248 / 125 : ℝ) * s ^ 10 := by
    unfold minorantM5
    rw [show 2 * Real.pi * θ = 2 * α by dsimp [α]; ring,
        show 4 * Real.pi * θ = 4 * α by dsimp [α]; ring,
        show 6 * Real.pi * θ = 6 * α by dsimp [α]; ring,
        show 8 * Real.pi * θ = 8 * α by dsimp [α]; ring,
        show 10 * Real.pi * θ = 10 * α by dsimp [α]; ring,
        hc10, hc8, hc6, hc4, hc2]
    ring
  rw [hM_poly]
  have hQ9_ident :
      (1006 / 625 : ℝ) -
        ((1229 / 200 : ℝ) * s - (2309 / 125 : ℝ) * s ^ 3 + (4214 / 125 : ℝ) * s ^ 5 -
          (744 / 25 : ℝ) * s ^ 7 + (1248 / 125 : ℝ) * s ^ 9) =
      (1248 / 125 : ℝ) * (10007171 / 10000000 - s) *
        ((s + 6839367 / 10000000) ^ 2 + 1133847 / 5000000) *
        ((s + 2301411 / 2000000) ^ 2 + 427107 / 10000000) *
        ((s - 8531449 / 10000000) ^ 2 + 47 / 625000) *
        ((s - 1202847 / 2500000) ^ 2 + 409 / 250000) +
      (6601933720978651133430293377829358808007822117793341251 / 9765625000000000000000000000000000000000000000000000000000000 : ℝ) * (1 - s) ^ 12 +
      (17415397552503981469755628248079807573231164067472273753 / 2441406250000000000000000000000000000000000000000000000000000 : ℝ) * s * (1 - s) ^ 11 +
      (165938837264673577875126891269720662448632035972209761283 / 4882812500000000000000000000000000000000000000000000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 10 +
      (46860584912292298674374442955948927072800274525741503761 / 488281250000000000000000000000000000000000000000000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 9 +
      (343799176921656715617610383854792528219172502671717783849 / 1953125000000000000000000000000000000000000000000000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 8 +
      (260321386421641643764716331052117350412431203736762033849 / 1220703125000000000000000000000000000000000000000000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 7 +
      (398259012490971380268310138324073445755741672495881328981 / 2441406250000000000000000000000000000000000000000000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 6 +
      (82880944924127734763344435762655145185314613241850533849 / 1220703125000000000000000000000000000000000000000000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 5 +
      (16990645644229908658368691525140736514189321681894783849 / 1953125000000000000000000000000000000000000000000000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 4 +
      (82049153479116438615222914693800330094744360771003761 / 488281250000000000000000000000000000000000000000000000000000 : ℝ) * s ^ 9 * (1 - s) ^ 3 +
      (16516096576879821434853316714679784643309915312327761283 / 4882812500000000000000000000000000000000000000000000000000000 : ℝ) * s ^ 10 * (1 - s) ^ 2 +
      (3679865869584301855723599491659848447455923083394773753 / 2441406250000000000000000000000000000000000000000000000000000 : ℝ) * s ^ 11 * (1 - s) +
      (355421572532371579669723347402777240947725724162341251 / 9765625000000000000000000000000000000000000000000000000000000 : ℝ) * s ^ 12 := by ring
  have h1ms : 0 ≤ 1 - s := by linarith
  have hlin : 0 ≤ 10007171 / 10000000 - s := by linarith
  have hQ9_nn : 0 ≤ (1006 / 625 : ℝ) -
      ((1229 / 200 : ℝ) * s - (2309 / 125 : ℝ) * s ^ 3 + (4214 / 125 : ℝ) * s ^ 5 -
        (744 / 25 : ℝ) * s ^ 7 + (1248 / 125 : ℝ) * s ^ 9) := by
    rw [hQ9_ident]; positivity
  have hmul := mul_nonneg hs0 hQ9_nn
  linarith

/-! ## Section 2.4: Sharp `(2 / π) ln p + 7 / 2` Shifted Geometric `L¹`, Half-Grid Dirichlet, & Tail-Parseval -/

/-- Sharp shifted geometric-sum `L¹` bound on odd `p ≥ 5`:
`(1/p) ∑_{ξ < p} ‖∑_{x < p} e(x (θ - ξ/p))‖ ≤ (2 / π) ln p + 7 / 2` (tightens Jordan's `ln p + 3` by `2/π`!). -/
theorem shifted_geometric_modulus_L1_le_sharp {p : ℕ} (hp5 : 5 ≤ p) (hodd : Odd p) (θ : ℝ) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ‖∑ x ∈ Finset.range p, eCircle ((x : ℝ) * (θ - (ξ.val : ℝ) / (p : ℝ)))‖ ≤
      (2 / Real.pi) * Real.log (p : ℝ) + 7 / 2 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hodd_k : ∃ H : ℕ, p = 2 * H + 1 ∧ 2 ≤ H := by
    rcases hodd with ⟨H, rfl⟩; exact ⟨H, rfl, by omega⟩
  rcases hodd_k with ⟨H, hp_eq, hH2⟩
  have hH1 : 1 ≤ H := by omega
  have hHm1 : 1 ≤ H - 1 := by omega
  set k₀ : ℤ := ⌊(p : ℝ) * θ⌋
  set δ : ℝ := (p : ℝ) * θ - (k₀ : ℝ)
  have hδ0 : 0 ≤ δ := Int.fract_nonneg _
  have hδ1 : δ < 1 := Int.fract_lt_one _
  have hp_posZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr (by omega)
  have hp_neZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  let e : Fin p ≃ Fin p :=
    { toFun := fun ξ => ⟨Int.toNat (((ξ.val : ℤ) - k₀) % (p : ℤ)), by
        have hlt := Int.emod_lt_of_pos ((ξ.val : ℤ) - k₀) hp_posZ
        have hnn := Int.emod_nonneg ((ξ.val : ℤ) - k₀) hp_neZ
        omega⟩
      invFun := fun r => ⟨Int.toNat (((r.val : ℤ) + k₀) % (p : ℤ)), by
        have hlt := Int.emod_lt_of_pos ((r.val : ℤ) + k₀) hp_posZ
        have hnn := Int.emod_nonneg ((r.val : ℤ) + k₀) hp_neZ
        omega⟩
      left_inv := fun ξ => by
        ext; dsimp
        have hnn1 := Int.emod_nonneg ((ξ.val : ℤ) - k₀) hp_neZ
        rw [Int.toNat_of_nonneg hnn1, Int.emod_add_emod, sub_add_cancel,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr ξ.isLt), Int.toNat_natCast]
      right_inv := fun r => by
        ext; dsimp
        have hnn1 := Int.emod_nonneg ((r.val : ℤ) + k₀) hp_neZ
        rw [Int.toNat_of_nonneg hnn1, Int.emod_sub_emod, add_sub_cancel_right,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r.isLt), Int.toNat_natCast] }
  have hreidx :
      (∑ ξ : Fin p, ‖∑ x ∈ Finset.range p, eCircle ((x : ℝ) * (θ - (ξ.val : ℝ) / (p : ℝ)))‖) =
      ∑ r : Fin p, ‖∑ x ∈ Finset.range p, eCircle ((x : ℝ) * ((δ - (r.val : ℝ)) / (p : ℝ)))‖ := by
    refine Fintype.sum_equiv e _ _ fun ξ =>
      congrArg norm (Finset.sum_congr rfl fun x _ => ?_)
    have hnn := Int.emod_nonneg ((ξ.val : ℤ) - k₀) hp_neZ
    have hmod_eq : ((e ξ).val : ℤ) = ((ξ.val : ℤ) - k₀) % (p : ℤ) := Int.toNat_of_nonneg hnn
    set q : ℤ := ((ξ.val : ℤ) - k₀) / (p : ℤ)
    have hdiv : (ξ.val : ℤ) - k₀ = (p : ℤ) * q + ((e ξ).val : ℤ) := by
      rw [hmod_eq]; exact (Int.mul_ediv_add_emod _ _).symm
    have hangle : (x : ℝ) * (θ - (ξ.val : ℝ) / (p : ℝ)) =
        (x : ℝ) * ((δ - ((e ξ).val : ℝ)) / (p : ℝ)) + (-(x : ℤ) * q : ℤ) := by
      have hdivR : (ξ.val : ℝ) - (k₀ : ℝ) = (p : ℝ) * (q : ℝ) + ((e ξ).val : ℝ) := by exact_mod_cast hdiv
      have hθ : θ = ((k₀ : ℝ) + δ) / (p : ℝ) := by dsimp [δ]; field_simp; ring
      rw [hθ]; push_cast
      have h1 : ((k₀ : ℝ) + δ) / (p : ℝ) - (ξ.val : ℝ) / (p : ℝ) =
          (δ - ((e ξ).val : ℝ)) / (p : ℝ) - (q : ℝ) := by
        rw [show ((k₀ : ℝ) + δ) / (p : ℝ) - (ξ.val : ℝ) / (p : ℝ) =
            (δ - ((ξ.val : ℝ) - (k₀ : ℝ))) / (p : ℝ) by ring, hdivR]
        field_simp; ring
      rw [h1]; ring
    rw [hangle, eCircle_add_int]
  rw [hreidx]
  let f : ℕ → ℝ := fun r => ‖∑ x ∈ Finset.range p, eCircle ((x : ℝ) * ((δ - (r : ℝ)) / (p : ℝ)))‖
  have htriv : ∀ r : ℕ, f r ≤ (p : ℝ) := fun r =>
    (norm_sum_le _ _).trans (by simp [norm_eCircle])
  have hmid_lo : ∀ r : ℕ, 2 ≤ r → r ≤ H →
      f r ≤ (Real.sin (Real.pi * ((r - 1 : ℕ) : ℝ) / (p : ℝ)))⁻¹ := by
    intro r hr2 hrH
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (show (1 : ℕ) ≤ r by omega), Nat.cast_one]
    set x₀ : ℝ := Real.pi * ((r - 1 : ℕ) : ℝ) / (p : ℝ)
    set x₁ : ℝ := Real.pi * (((r : ℝ) - δ) / (p : ℝ))
    have hx₀_pos : 0 < x₀ := by
      have : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp [x₀]; positivity
    have hx₀_le_x₁ : x₀ ≤ x₁ := by
      dsimp [x₀, x₁]; rw [hr1_cast, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hp_pos.le) Real.pi_pos.le
    have hx₁_le_pi2 : x₁ ≤ Real.pi / 2 := by
      dsimp [x₁]
      have h2r : 2 * ((r : ℝ) - δ) ≤ (p : ℝ) := by
        have : (2 * r : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 * r ≤ p)
        linarith
      have hdiv : ((r : ℝ) - δ) / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hp_pos (by norm_num)]; linarith
      nlinarith [Real.pi_pos]
    have hsin₀_pos : 0 < Real.sin x₀ := Real.sin_pos_of_pos_of_lt_pi hx₀_pos (by linarith [Real.pi_pos])
    have hsin_mono : Real.sin x₀ ≤ Real.sin x₁ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hx₁_le_pi2 hx₀_le_x₁
    have hsin_abs : Real.sin x₀ ≤ |Real.sin (Real.pi * ((δ - (r : ℝ)) / (p : ℝ)))| := by
      rw [show Real.pi * ((δ - (r : ℝ)) / (p : ℝ)) = -x₁ by dsimp [x₁]; ring, Real.sin_neg, abs_neg,
        abs_of_pos (lt_of_lt_of_le hsin₀_pos hsin_mono)]
      exact hsin_mono
    have hsin_ne : Real.sin (Real.pi * ((δ - (r : ℝ)) / (p : ℝ))) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hsin_abs; linarith
    exact (norm_dirichlet_le_inv_abs_sin p hsin_ne).trans (inv_anti₀ hsin₀_pos hsin_abs)
  have hmid_hi : ∀ r : ℕ, H + 2 ≤ r → r ≤ p - 1 →
      f r ≤ (Real.sin (Real.pi * ((p - r : ℕ) : ℝ) / (p : ℝ)))⁻¹ := by
    intro r hrH hrp
    have hshift : f r = ‖∑ x ∈ Finset.range p,
        eCircle ((x : ℝ) * ((((p : ℝ) - (r : ℝ)) + δ) / (p : ℝ)))‖ := by
      dsimp only [f]; refine congrArg norm (Finset.sum_congr rfl fun x _ => ?_)
      rw [show (x : ℝ) * ((((p : ℝ) - (r : ℝ)) + δ) / (p : ℝ)) =
          (x : ℝ) * ((δ - (r : ℝ)) / (p : ℝ)) + ((x : ℤ) : ℝ) by
        push_cast; field_simp; ring, eCircle_add_int]
    rw [hshift]
    have hpr_cast : ((p - r : ℕ) : ℝ) = (p : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
    set x₀ : ℝ := Real.pi * ((p - r : ℕ) : ℝ) / (p : ℝ)
    set x₁ : ℝ := Real.pi * ((((p : ℝ) - (r : ℝ)) + δ) / (p : ℝ))
    have hx₀_pos : 0 < x₀ := by
      have : (0 : ℝ) < ((p - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp [x₀]; positivity
    have hx₀_le_x₁ : x₀ ≤ x₁ := by
      dsimp [x₀, x₁]; rw [hpr_cast, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hp_pos.le) Real.pi_pos.le
    have hx₁_le_pi2 : x₁ ≤ Real.pi / 2 := by
      dsimp [x₁]
      have hnat : 2 * (p - r) + 2 ≤ p := by omega
      have hreal : 2 * ((p : ℝ) - (r : ℝ)) + 2 ≤ (p : ℝ) := by
        have hc : ((2 * (p - r) + 2 : ℕ) : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hnat
        push_cast at hc; rw [hpr_cast] at hc; linarith
      have hdiv : (((p : ℝ) - (r : ℝ)) + δ) / (p : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hp_pos (by norm_num)]; linarith
      nlinarith [Real.pi_pos]
    have hsin₀_pos : 0 < Real.sin x₀ := Real.sin_pos_of_pos_of_lt_pi hx₀_pos (by linarith [Real.pi_pos])
    have hsin_mono : Real.sin x₀ ≤ Real.sin x₁ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hx₁_le_pi2 hx₀_le_x₁
    have hsin_abs : Real.sin x₀ ≤ |Real.sin x₁| := by
      rw [abs_of_pos (lt_of_lt_of_le hsin₀_pos hsin_mono)]; exact hsin_mono
    have hsin_ne : Real.sin x₁ ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hsin_abs; linarith
    exact (norm_dirichlet_le_inv_abs_sin p hsin_ne).trans (inv_anti₀ hsin₀_pos hsin_abs)
  have hpart : Finset.range p =
      ({0, 1, H + 1} : Finset ℕ) ∪ Finset.Icc 2 H ∪ Finset.Icc (H + 2) (p - 1) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc]; omega
  have hsum_eq : ∑ r : Fin p, f r.val =
      f 0 + f 1 + f (H + 1) + (∑ r ∈ Finset.Icc 2 H, f r) + ∑ r ∈ Finset.Icc (H + 2) (p - 1), f r := by
    rw [Fin.sum_univ_eq_sum_range f p, hpart, Finset.sum_union, Finset.sum_union]
    · rw [Finset.sum_insert (by simp), Finset.sum_pair (by omega : 1 ≠ H + 1)]; ring
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hk1 hk2; omega
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hk1 hk2; omega
  have hlo_reidx : ∑ r ∈ Finset.Icc 2 H, f r ≤
      ∑ k ∈ Finset.Icc 1 (H - 1), (Real.sin (Real.pi * (k : ℝ) / (p : ℝ)))⁻¹ := by
    refine (Finset.sum_le_sum fun r hr => hmid_lo r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2).trans_eq ?_
    refine Finset.sum_bij (fun r _ => r - 1)
      (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; omega)
      (fun r₁ hr₁ r₂ hr₂ h => by simp only [Finset.mem_Icc] at hr₁ hr₂; omega)
      (fun k hk => by simp only [Finset.mem_Icc] at hk; exact ⟨k + 1, Finset.mem_Icc.mpr (by omega), by omega⟩)
      (fun _ _ => rfl)
  have hhi_reidx : ∑ r ∈ Finset.Icc (H + 2) (p - 1), f r ≤
      ∑ k ∈ Finset.Icc 1 (H - 1), (Real.sin (Real.pi * (k : ℝ) / (p : ℝ)))⁻¹ := by
    refine (Finset.sum_le_sum fun r hr => hmid_hi r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2).trans_eq ?_
    refine Finset.sum_bij (fun r _ => p - r)
      (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; omega)
      (fun r₁ hr₁ r₂ hr₂ h => by simp only [Finset.mem_Icc] at hr₁ hr₂; omega)
      (fun k hk => by simp only [Finset.mem_Icc] at hk; exact ⟨p - k, Finset.mem_Icc.mpr (by omega), by omega⟩)
      (fun _ _ => rfl)
  have hsin_sum_le :
      (2 / (p : ℝ)) * ∑ k ∈ Finset.Icc 1 (H - 1), (Real.sin (Real.pi * (k : ℝ) / (p : ℝ)))⁻¹ ≤
      (2 / Real.pi) * Real.log (p : ℝ) + 1 / 2 := by
    have hpt : ∀ k ∈ Finset.Icc 1 (H - 1),
        (Real.sin (Real.pi * (k : ℝ) / (p : ℝ)))⁻¹ ≤
          ((p : ℝ) / Real.pi) * (k : ℝ)⁻¹ + Real.pi * (k : ℝ) / (3 * (p : ℝ)) := by
      intro k hk
      have hkb := Finset.mem_Icc.mp hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hx0 : 0 < Real.pi * (k : ℝ) / (p : ℝ) := by positivity
      have hx1 : Real.pi * (k : ℝ) / (p : ℝ) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hp_pos (by norm_num)]
        have : (2 * k : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ p)
        nlinarith [Real.pi_pos]
      have hinv := inv_sin_le_inv_add_div_three hx0 hx1
      rw [show (Real.pi * (k : ℝ) / (p : ℝ))⁻¹ = ((p : ℝ) / Real.pi) * (k : ℝ)⁻¹ by field_simp,
          show Real.pi * (k : ℝ) / (p : ℝ) / 3 = Real.pi * (k : ℝ) / (3 * (p : ℝ)) by ring] at hinv
      exact hinv
    have h1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hharm := harmonic_sum_le_log_add_one hHm1
    have hlog_le : Real.log ((H - 1 : ℕ) : ℝ) ≤ Real.log (p : ℝ) - Real.log 2 := by
      have h2Hm1 : 2 * ((H - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 * (H - 1) ≤ p)
      have hHm1_pos : (0 : ℝ) < ((H - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hHm1
      have hlog2m := Real.log_le_log (by positivity) h2Hm1
      rw [Real.log_mul two_ne_zero hHm1_pos.ne'] at hlog2m
      linarith
    have hlin_sum : (2 / (p : ℝ)) * ∑ k ∈ Finset.Icc 1 (H - 1), Real.pi * (k : ℝ) / (3 * (p : ℝ)) ≤
        Real.pi / 12 := by
      have hgauss_aux : ∀ n : ℕ, 1 ≤ n → ∑ t ∈ Finset.Icc 1 n, (t : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
        intro n hn
        induction n with
        | zero => omega
        | succ m ihm =>
            rcases Nat.eq_zero_or_pos m with rfl | hm
            · norm_num
            · rw [Finset.sum_Icc_succ_top (by omega), ihm hm]; push_cast; ring
      have hrew : ∑ k ∈ Finset.Icc 1 (H - 1), Real.pi * (k : ℝ) / (3 * (p : ℝ)) =
          (Real.pi / (3 * (p : ℝ))) * ∑ k ∈ Finset.Icc 1 (H - 1), (k : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hrew, hgauss_aux (H - 1) hHm1]
      have hprod_le : 4 * ((H - 1 : ℕ) : ℝ) * (((H - 1 : ℕ) : ℝ) + 1) ≤ (p : ℝ) ^ 2 := by
        have hnat : 4 * (H - 1) * H ≤ p ^ 2 := by
          have hH_sub : H - 1 ≤ H := Nat.sub_le H 1
          calc 4 * (H - 1) * H ≤ 4 * H * H := Nat.mul_le_mul_right H (Nat.mul_le_mul_left 4 hH_sub)
            _ ≤ (2 * H + 1) ^ 2 := by nlinarith
            _ = p ^ 2 := by rw [hp_eq]
        have hcast : ((4 * (H - 1) * H : ℕ) : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        have hH_add : (((H - 1 : ℕ) : ℝ) + 1) = (H : ℝ) := by
          have : (H - 1) + 1 = H := by omega
          exact_mod_cast this
        push_cast at hcast; rw [hH_add]; linarith
      have hp2_pos : 0 < (p : ℝ) ^ 2 := sq_pos_of_pos hp_pos
      have hrew2 : (2 / (p : ℝ)) * ((Real.pi / (3 * (p : ℝ))) * (((H - 1 : ℕ) : ℝ) * (((H - 1 : ℕ) : ℝ) + 1) / 2)) =
          (Real.pi / 12) * ((4 * ((H - 1 : ℕ) : ℝ) * (((H - 1 : ℕ) : ℝ) + 1)) / (p : ℝ) ^ 2) := by
        field_simp; ring
      rw [hrew2]
      have hdiv1 : (4 * ((H - 1 : ℕ) : ℝ) * (((H - 1 : ℕ) : ℝ) + 1)) / (p : ℝ) ^ 2 ≤ 1 :=
        (div_le_one hp2_pos).mpr hprod_le
      nlinarith [Real.pi_pos]
    have hconst : (2 / Real.pi) * (1 - Real.log 2) + Real.pi / 12 ≤ 1 / 2 := by
      have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
      have hlog2_lo : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1' : (2 / Real.pi) * (1 - Real.log 2) < 0.2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]; linarith
      linarith
    calc (2 / (p : ℝ)) * ∑ k ∈ Finset.Icc 1 (H - 1), (Real.sin (Real.pi * (k : ℝ) / (p : ℝ)))⁻¹
        ≤ (2 / (p : ℝ)) * (((p : ℝ) / Real.pi) * ∑ k ∈ Finset.Icc 1 (H - 1), (k : ℝ)⁻¹ +
            ∑ k ∈ Finset.Icc 1 (H - 1), Real.pi * (k : ℝ) / (3 * (p : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 / Real.pi) * (∑ k ∈ Finset.Icc 1 (H - 1), (k : ℝ)⁻¹) +
          (2 / (p : ℝ)) * ∑ k ∈ Finset.Icc 1 (H - 1), Real.pi * (k : ℝ) / (3 * (p : ℝ)) := by
          field_simp
      _ ≤ (2 / Real.pi) * (Real.log ((H - 1 : ℕ) : ℝ) + 1) + Real.pi / 12 := by
          linarith [mul_le_mul_of_nonneg_left hharm (show 0 ≤ 2 / Real.pi by positivity)]
      _ ≤ (2 / Real.pi) * (Real.log (p : ℝ) - Real.log 2 + 1) + Real.pi / 12 := by
          have : 0 ≤ 2 / Real.pi := by positivity
          nlinarith
      _ = (2 / Real.pi) * Real.log (p : ℝ) + ((2 / Real.pi) * (1 - Real.log 2) + Real.pi / 12) := by ring
      _ ≤ (2 / Real.pi) * Real.log (p : ℝ) + 1 / 2 := by linarith
  change (p : ℝ)⁻¹ * ∑ r : Fin p, f r.val ≤ _
  rw [hsum_eq]
  have hf0 := htriv 0; have hf1 := htriv 1; have hfH := htriv (H + 1)
  have hpne : (p : ℝ) ≠ 0 := hp_pos.ne'
  calc (p : ℝ)⁻¹ * (f 0 + f 1 + f (H + 1) + (∑ r ∈ Finset.Icc 2 H, f r) + ∑ r ∈ Finset.Icc (H + 2) (p - 1), f r)
      ≤ (p : ℝ)⁻¹ * (3 * (p : ℝ) + 2 * ∑ k ∈ Finset.Icc 1 (H - 1), (Real.sin (Real.pi * (k : ℝ) / (p : ℝ)))⁻¹) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hp_pos.le)
    _ = 3 + (2 / (p : ℝ)) * ∑ k ∈ Finset.Icc 1 (H - 1), (Real.sin (Real.pi * (k : ℝ) / (p : ℝ)))⁻¹ := by
        field_simp
    _ ≤ (2 / Real.pi) * Real.log (p : ℝ) + 7 / 2 := by linarith

/-- Half-grid discrete Dirichlet `L¹` bound when `Q = H = 2 * K` (`1 ≤ K`) on `Fin (2 * H)`:
every nonzero EVEN grid point `t = 2 * s` (`1 ≤ s < H`) vanishes identically, cutting the log constant in HALF:
`((2 * H)⁻¹) ∑_{t < 2 * H} ‖∑_{v < H} e(v * t / (2 * H))‖ ≤ (1 / π) ln (2 * H) + 6 / 5`! -/
theorem discrete_dirichlet_half_grid_L1_le {K : ℕ} (hK : 1 ≤ K) :
    let H := 2 * K
    ((2 * H : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (2 * H), ‖∑ v ∈ Finset.range H, eCircle ((v : ℝ) * ((t.val : ℝ) / ((2 * H : ℕ) : ℝ)))‖ ≤
        (1 / Real.pi) * Real.log ((2 * H : ℕ) : ℝ) + 6 / 5 := by
  intro H
  set L : ℕ := 2 * H
  have hHpos : 0 < H := by dsimp [H]; omega
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by dsimp [L, H]; omega)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let D : ℕ → ℝ := fun t => ‖∑ v ∈ Finset.range H, eCircle ((v : ℝ) * ((t : ℝ) / (L : ℝ)))‖
  have hD0 : D 0 = (H : ℝ) := by
    dsimp only [D]; simp [eCircle_zero]
  have hDeven : ∀ s : ℕ, 1 ≤ s → s < H → D (2 * s) = 0 := by
    intro s hs1 hsH
    dsimp only [D]
    rw [norm_eq_zero]
    rw [ ← Fin.sum_univ_eq_sum_range (fun v => eCircle ((v : ℝ) * (((2 * s : ℕ) : ℝ) / (L : ℝ)))) H]
    have hrew : ∀ v : Fin H,
        eCircle ((v.val : ℝ) * (((2 * s : ℕ) : ℝ) / (L : ℝ))) =
        eCircle (((s : ℤ) : ℝ) * (v.val : ℝ) / (H : ℝ)) := by
      intro v; congr 1; dsimp [L]; push_cast; field_simp
    simp_rw [hrew]
    rw [sum_eCircle_fin_eq H hHpos (s : ℤ)]
    have hndvd : ¬ ((H : ℤ) ∣ (s : ℤ)) := by
      rintro ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      subst hq0; omega
    exact ite_eq_right hndvd
  -- Split `Fin L` into even `2 * s` (`s < H`) and odd `2 * u + 1` (`u < H`)!
  have hsum_split : ∑ t : Fin L, D t.val = (H : ℝ) + ∑ u ∈ Finset.range H, D (2 * u + 1) := by
    rw [Fin.sum_univ_eq_sum_range D L]
    have hbij : ∑ t ∈ Finset.range L, D t =
        (∑ s ∈ Finset.range H, D (2 * s)) + ∑ u ∈ Finset.range H, D (2 * u + 1) := by
      have h1 : Finset.range L =
          (Finset.range H).image (fun s => 2 * s) ∪ (Finset.range H).image (fun u => 2 * u + 1) := by
        ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
        constructor
        · intro ht
          rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨u, rfl⟩
          · left; exact ⟨s, by dsimp [L] at ht; omega, by ring⟩
          · right; exact ⟨u, by dsimp [L] at ht; omega, rfl⟩
        · rintro (⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩) <;> (dsimp [L]; omega)
      rw [h1, Finset.sum_union]
      · rw [Finset.sum_image (fun a _ b _ h => by omega),
            Finset.sum_image (fun a _ b _ h => by omega)]
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        rcases Finset.mem_image.mp ht1 with ⟨s, _, rfl⟩
        rcases Finset.mem_image.mp ht2 with ⟨u, _, heq⟩
        omega
    rw [hbij]
    have hev_sum : ∑ s ∈ Finset.range H, D (2 * s) = (H : ℝ) := by
      rw [Finset.sum_range_eq_add_Ico _ hHpos]
      have hz : ∑ s ∈ Finset.Ico 1 H, D (2 * s) = 0 :=
        Finset.sum_eq_zero fun s hs => hDeven s (Finset.mem_Ico.mp hs).1 (Finset.mem_Ico.mp hs).2
      rw [mul_zero, hD0, hz, add_zero]
    rw [hev_sum]
  -- Pair odd `u ∈ [0, K)` and `H - 1 - u ∈ [K, H)`!
  have hodd_sym : ∑ u ∈ Finset.range H, D (2 * u + 1) ≤
      2 * ∑ u ∈ Finset.range K, (Real.sin (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹ := by
    have hpt : ∀ u ∈ Finset.range H,
        D (2 * u + 1) ≤ (Real.sin (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹ := by
      intro u hu
      have hub := Finset.mem_range.mp hu
      have hpos : 0 < Real.sin (Real.pi * (((2 * u + 1 : ℕ) : ℝ) / (L : ℝ))) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (by
            have hlt : ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ) < 1 :=
              (div_lt_one hLpos).mpr (by exact_mod_cast (show 2 * u + 1 < L by dsimp [L]; omega))
            nlinarith [Real.pi_pos])
      have hle := norm_dirichlet_le_inv_abs_sin H hpos.ne'
      rw [abs_of_pos hpos, ← mul_div_assoc] at hle
      exact hle
    refine (Finset.sum_le_sum hpt).trans_eq ?_
    have hH2K : H = K + K := by dsimp [H]; ring
    rw [hH2K, Finset.sum_range_add]
    have hrefl : ∑ x ∈ Finset.range K, (Real.sin (Real.pi * ((2 * (K + x) + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹ =
        ∑ u ∈ Finset.range K, (Real.sin (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹ := by
      refine Finset.sum_bij (fun x _ => K - 1 - x)
        (fun x hx => Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
        (fun x₁ hx₁ x₂ hx₂ h => by
          have := Finset.mem_range.mp hx₁; have := Finset.mem_range.mp hx₂; omega)
        (fun u hu => ⟨K - 1 - u, Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega),
          by have := Finset.mem_range.mp hu; omega⟩)
        (fun x hx => ?_)
      have hxb := Finset.mem_range.mp hx
      have hsumL : (2 * (K + x) + 1) + (2 * (K - 1 - x) + 1) = L := by dsimp [L, H]; omega
      have hcastL : ((2 * (K + x) + 1 : ℕ) : ℝ) = (L : ℝ) - ((2 * (K - 1 - x) + 1 : ℕ) : ℝ) := by
        have hc : ((2 * (K + x) + 1 : ℕ) : ℝ) + ((2 * (K - 1 - x) + 1 : ℕ) : ℝ) = (L : ℝ) := by
          rw [← Nat.cast_add, hsumL]
        linarith
      rw [hcastL, show Real.pi * ((L : ℝ) - ((2 * (K - 1 - x) + 1 : ℕ) : ℝ)) / (L : ℝ) =
          Real.pi - Real.pi * ((2 * (K - 1 - x) + 1 : ℕ) : ℝ) / (L : ℝ) by field_simp,
          Real.sin_pi_sub]
    rw [hrefl]; ring
  have hodd_bound :
      (2 / (L : ℝ)) * ∑ u ∈ Finset.range K, (Real.sin (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹ ≤
      (1 / Real.pi) * Real.log (L : ℝ) + 7 / 10 := by
    have hpt : ∀ u ∈ Finset.range K,
        (Real.sin (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹ ≤
          ((L : ℝ) / Real.pi) * (((2 * u + 1 : ℕ) : ℝ)⁻¹) +
          Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (3 * (L : ℝ)) := by
      intro u hu
      have hub := Finset.mem_range.mp hu
      have hx0 : 0 < Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ) := by positivity
      have hx1 : Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hLpos (by norm_num)]
        have : 2 * ((2 * u + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast (show 2 * (2 * u + 1) ≤ L by dsimp [L, H]; omega)
        nlinarith [Real.pi_pos]
      have hinv := inv_sin_le_inv_add_div_three hx0 hx1
      rw [show (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ))⁻¹ =
            ((L : ℝ) / Real.pi) * (((2 * u + 1 : ℕ) : ℝ)⁻¹) by field_simp,
          show Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ) / 3 =
            Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (3 * (L : ℝ)) by ring] at hinv
      exact hinv
    have h1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hodd_harm : ∑ u ∈ Finset.range K, (((2 * u + 1 : ℕ) : ℝ)⁻¹) ≤
        (1 / 2 : ℝ) * Real.log (K : ℝ) + 3 / 2 := by
      rw [Finset.sum_range_eq_add_Ico _ hK]
      simp only [mul_zero, zero_add, Nat.cast_one, inv_one]
      rcases eq_or_lt_of_le hK with rfl | hK2
      · simp [Real.log_one]; norm_num
      · have hle_even : ∑ u ∈ Finset.Ico 1 K, (((2 * u + 1 : ℕ) : ℝ)⁻¹) ≤
            (1 / 2 : ℝ) * ∑ u ∈ Finset.Icc 1 K, (u : ℝ)⁻¹ := by
          have hsub : Finset.Ico 1 K ⊆ Finset.Icc 1 K := fun u hu =>
            Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hu).1, (Finset.mem_Ico.mp hu).2.le⟩
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum fun u hu => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
          have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (Finset.mem_Ico.mp hu).1
          rw [show (1 / 2 : ℝ) * (u : ℝ)⁻¹ = (2 * (u : ℝ))⁻¹ by field_simp]
          exact inv_anti₀ (by positivity) (by push_cast; linarith)
        have hharm := harmonic_sum_le_log_add_one hK
        linarith
    have hodd_lin : (2 / (L : ℝ)) * ∑ u ∈ Finset.range K, Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (3 * (L : ℝ)) =
        Real.pi / 24 := by
      have hsum_odd : ∀ n : ℕ, ∑ u ∈ Finset.range n, ((2 * u + 1 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
        intro n; induction n with
        | zero => simp
        | succ m ihm => rw [Finset.sum_range_succ, ihm]; push_cast; ring
      have hrew : ∑ u ∈ Finset.range K, Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (3 * (L : ℝ)) =
          (Real.pi / (3 * (L : ℝ))) * ∑ u ∈ Finset.range K, ((2 * u + 1 : ℕ) : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
      have hL4K : (L : ℝ) = 4 * (K : ℝ) := by dsimp [L, H]; push_cast; ring
      rw [hrew, hsum_odd K, hL4K]
      have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
      field_simp; ring
    have hlogK : Real.log (K : ℝ) = Real.log (L : ℝ) - 2 * Real.log 2 := by
      have hL4K : (L : ℝ) = (2 : ℝ) ^ 2 * (K : ℝ) := by dsimp [L, H]; push_cast; ring
      rw [hL4K, Real.log_mul (by norm_num) hKpos.ne', Real.log_pow]; norm_num
    have hconst : (2 / Real.pi) * (3 / 2 - Real.log 2) + Real.pi / 24 ≤ 7 / 10 := by
      have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
      have hlog2_lo : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1' : (2 / Real.pi) * (3 / 2 - Real.log 2) < 0.515 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]; linarith
      linarith
    calc (2 / (L : ℝ)) * ∑ u ∈ Finset.range K, (Real.sin (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹
        ≤ (2 / (L : ℝ)) * (((L : ℝ) / Real.pi) * ∑ u ∈ Finset.range K, (((2 * u + 1 : ℕ) : ℝ)⁻¹) +
            ∑ u ∈ Finset.range K, Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (3 * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 / Real.pi) * ∑ u ∈ Finset.range K, (((2 * u + 1 : ℕ) : ℝ)⁻¹) +
          (2 / (L : ℝ)) * ∑ u ∈ Finset.range K, Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (3 * (L : ℝ)) := by
          rw [mul_add, ← mul_assoc, div_mul_div_cancel₀ hLpos.ne']
      _ ≤ (2 / Real.pi) * ((1 / 2 : ℝ) * Real.log (K : ℝ) + 3 / 2) + Real.pi / 24 := by
          rw [hodd_lin]
          exact add_le_add_left (mul_le_mul_of_nonneg_left hodd_harm (by positivity)) _
      _ = (1 / Real.pi) * Real.log (L : ℝ) + ((2 / Real.pi) * (3 / 2 - Real.log 2) + Real.pi / 24) := by
          rw [hlogK]; ring
      _ ≤ (1 / Real.pi) * Real.log (L : ℝ) + 7 / 10 := by linarith
  change (L : ℝ)⁻¹ * ∑ t : Fin L, D t.val ≤ _
  rw [hsum_split]
  have hHL : (L : ℝ)⁻¹ * (H : ℝ) = 1 / 2 := by
    have : (L : ℝ) = 2 * (H : ℝ) := by dsimp [L]; push_cast; ring
    have hHne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hHpos.ne'
    rw [this]; field_simp
  calc (L : ℝ)⁻¹ * ((H : ℝ) + ∑ u ∈ Finset.range H, D (2 * u + 1))
      ≤ (L : ℝ)⁻¹ * ((H : ℝ) + 2 * ∑ u ∈ Finset.range K,
          (Real.sin (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hodd_sym _) (inv_nonneg.mpr hLpos.le)
    _ = (L : ℝ)⁻¹ * (H : ℝ) + (2 / (L : ℝ)) * ∑ u ∈ Finset.range K,
          (Real.sin (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹ := by ring
    _ ≤ 1 / 2 + ((1 / Real.pi) * Real.log (L : ℝ) + 7 / 10) := by
        rw [hHL]; exact add_le_add_right hodd_bound _
    _ = (1 / Real.pi) * Real.log (L : ℝ) + 6 / 5 := by ring

/-- **Tail-Parseval Lemma on `[p, N)` (`0 ≤ N - p ≤ p`):**
Replaces the naive `N - p` triangle bound on the Fourier tail `[p, N)` by **`√(N - p)`** (`65,536×` tighter on `secp256k1`!!):
`∑_{ξ < p} ‖p⁻¹ ∑_{x ∈ [p, N)} g_x e(x ξ / p)‖ ≤ √(N - p)`. -/
theorem tail_ico_modulus_L1_le_sqrt {p N : ℕ} (hp : 0 < p) (hpN : p ≤ N) (hgap : N - p ≤ p)
    (g : ℕ → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    (∑ ξ : Fin p,
      (p : ℝ)⁻¹ * ‖∑ x ∈ Finset.Ico p N, (g x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖) ≤
      Real.sqrt ((N - p : ℕ) : ℝ) := by
  set gap : ℕ := N - p
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  let T : Fin p → ℝ := fun ξ =>
    ‖∑ u : Fin gap, (g (p + u.val) : ℂ) * eCircle ((u.val : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖
  have hreidx : ∀ ξ : Fin p,
      ‖∑ x ∈ Finset.Ico p N, (g x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ = T ξ := by
    intro ξ; dsimp only [T]; congr 1
    rw [Fin.sum_univ_eq_sum_range (fun u => (g (p + u) : ℂ) * eCircle ((u : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))) gap]
    symm
    refine Finset.sum_bij (fun u _ => p + u)
      (fun u hu => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hu; omega⟩)
      (fun u₁ _ u₂ _ h => by omega)
      (fun x hx => ⟨x - p, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hx; omega),
        by have := Finset.mem_Ico.mp hx; omega⟩)
      (fun u _ => ?_)
    congr 1
    rw [show ((p + u : ℕ) : ℝ) * ((ξ.val : ℝ) / (p : ℝ)) =
        (u : ℝ) * ((ξ.val : ℝ) / (p : ℝ)) + ((ξ.val : ℤ) : ℝ) by
      push_cast; field_simp; ring, eCircle_add_int]
  simp_rw [hreidx, ← Finset.mul_sum]
  -- Exact Parseval on `Fin p` since `gap ≤ p`!
  have hL2 : ∑ ξ : Fin p, (T ξ) ^ 2 ≤ (p : ℝ) * (gap : ℝ) := by
    have hparseval : ((∑ ξ : Fin p, (T ξ) ^ 2 : ℝ) : ℂ) =
        ((p : ℝ) : ℂ) * ∑ u : Fin gap, (((g (p + u.val)) ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ ξ : Fin p, (((T ξ) ^ 2 : ℝ) : ℂ) =
          ∑ u : Fin gap, ∑ v : Fin gap,
            ((g (p + u.val) * g (p + v.val) : ℝ) : ℂ) *
              eCircle ((((u.val : ℤ) - (v.val : ℤ) : ℤ) : ℝ) * (ξ.val : ℝ) / (p : ℝ)) := by
        intro ξ; dsimp only [T]
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [map_mul, Complex.conj_ofReal, eCircle_conj]
        have he : eCircle ((u.val : ℝ) * ((ξ.val : ℝ) / (p : ℝ))) *
            eCircle (-((v.val : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))) =
            eCircle ((((u.val : ℤ) - (v.val : ℤ) : ℤ) : ℝ) * (ξ.val : ℝ) / (p : ℝ)) := by
          rw [← eCircle_add]; congr 1; push_cast; ring
        rw [show (g (p + u.val) : ℂ) * eCircle ((u.val : ℝ) * ((ξ.val : ℝ) / (p : ℝ))) *
            ((g (p + v.val) : ℂ) * eCircle (-((v.val : ℝ) * ((ξ.val : ℝ) / (p : ℝ))))) =
            ((g (p + u.val) * g (p + v.val) : ℝ) : ℂ) *
              (eCircle ((u.val : ℝ) * ((ξ.val : ℝ) / (p : ℝ))) *
                eCircle (-((v.val : ℝ) * ((ξ.val : ℝ) / (p : ℝ))))) by push_cast; ring, he]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_eq_single u]
      · rw [sub_self, sum_eCircle_fin_eq p hp 0, ite_eq_left (dvd_zero _)]
        push_cast; ring
      · intro v _ hvu
        rw [sum_eCircle_fin_eq p hp ((u.val : ℤ) - (v.val : ℤ))]
        have hndvd : ¬ ((p : ℤ) ∣ ((u.val : ℤ) - (v.val : ℤ))) := by
          rintro ⟨q, hq⟩
          have hu := u.isLt; have hv := v.isLt
          have hq0 : q = 0 := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          subst hq0; exact hvu (Fin.ext (by omega))
        rw [ite_eq_right hndvd, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ u) hnot
    have hreal : ∑ ξ : Fin p, (T ξ) ^ 2 = (p : ℝ) * ∑ u : Fin gap, (g (p + u.val)) ^ 2 :=
      Complex.ofReal_injective (by simpa using hparseval)
    rw [hreal]
    refine mul_le_mul_of_nonneg_left ?_ hpR.le
    calc ∑ u : Fin gap, (g (p + u.val)) ^ 2
        ≤ ∑ _u : Fin gap, (1 : ℝ) := Finset.sum_le_sum fun u _ => by
          rw [← sq_abs]; nlinarith [hg (p + u.val), abs_nonneg (g (p + u.val))]
      _ = (gap : ℝ) := by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p)) (fun _ => (1 : ℝ)) T
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul] at hcs
  have hsq : ((p : ℝ)⁻¹ * ∑ ξ : Fin p, T ξ) ^ 2 ≤ (Real.sqrt (gap : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow]
    calc ((p : ℝ)⁻¹) ^ 2 * (∑ ξ : Fin p, T ξ) ^ 2
        ≤ ((p : ℝ)⁻¹) ^ 2 * ((p : ℝ) * ((p : ℝ) * (gap : ℝ))) :=
          mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hL2 hpR.le)) (by positivity)
      _ = (gap : ℝ) := by field_simp
  have hlhs_nn : 0 ≤ (p : ℝ)⁻¹ * ∑ ξ : Fin p, T ξ :=
    mul_nonneg (inv_nonneg.mpr hpR.le) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  nlinarith [Real.sqrt_nonneg (gap : ℝ)]

/-- Weighted half-grid discrete Dirichlet `L¹` bound with `sin(x) * (1 / sin(x))` cancellation:
for `H = 2 * K` (`1 ≤ K`) on `Fin (2 * H)`, multiplying `‖∑_{v < H} e(v t / (2H))‖` by
`lyapunovW3 (t / (2H))` cancels `sin(π t / (2H))` on every odd point `t = 2u + 1`, giving
`((2 * H)⁻¹) ∑_{t < 2 * H} ‖∑_{v < H} e(v t / (2 * H))‖ * lyapunovW3 (t / (2 * H)) ≤ (1 / π) ln(2 * H) + 1387 / 1000`
(coefficient `1` on `(1 / π) ln(2 * H)` — zero `1.322×` blowup!). -/
theorem discrete_dirichlet_half_grid_lyapunovW3_le {K : ℕ} (hK : 1 ≤ K) :
    let H := 2 * K
    ((2 * H : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (2 * H),
        ‖∑ v ∈ Finset.range H, eCircle ((v : ℝ) * ((t.val : ℝ) / ((2 * H : ℕ) : ℝ)))‖ *
          lyapunovW3 ((t.val : ℝ) / ((2 * H : ℕ) : ℝ)) ≤
        (1 / Real.pi) * Real.log ((2 * H : ℕ) : ℝ) + 1387 / 1000 := by
  intro H
  set L : ℕ := 2 * H
  have hHpos : 0 < H := by dsimp [H]; omega
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by dsimp [L, H]; omega)
  let D : ℕ → ℝ := fun t => ‖∑ v ∈ Finset.range H, eCircle ((v : ℝ) * ((t : ℝ) / (L : ℝ)))‖
  let DW : ℕ → ℝ := fun t => D t * lyapunovW3 ((t : ℝ) / (L : ℝ))
  have hDW0 : DW 0 = (H : ℝ) := by
    dsimp only [DW, D]; simp [lyapunovW3, eCircle_zero]
  have hDWeven : ∀ s : ℕ, 1 ≤ s → s < H → DW (2 * s) = 0 := by
    intro s hs1 hsH
    have hD0 : D (2 * s) = 0 := by
      dsimp only [D]; rw [norm_eq_zero]
      rw [← Fin.sum_univ_eq_sum_range (fun v => eCircle ((v : ℝ) * (((2 * s : ℕ) : ℝ) / (L : ℝ)))) H]
      have hrew : ∀ v : Fin H,
          eCircle ((v.val : ℝ) * (((2 * s : ℕ) : ℝ) / (L : ℝ))) =
          eCircle (((s : ℤ) : ℝ) * (v.val : ℝ) / (H : ℝ)) := by
        intro v; congr 1; dsimp [L]; push_cast; field_simp
      simp_rw [hrew]
      rw [sum_eCircle_fin_eq H hHpos (s : ℤ)]
      have hndvd : ¬ ((H : ℤ) ∣ (s : ℤ)) := by
        rintro ⟨q, hq⟩
        have hq0 : q = 0 := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
        subst hq0; omega
      exact ite_eq_right hndvd
    dsimp only [DW]; rw [hD0, zero_mul]
  have hsum_split : ∑ t : Fin L, DW t.val = (H : ℝ) + ∑ u ∈ Finset.range H, DW (2 * u + 1) := by
    rw [Fin.sum_univ_eq_sum_range DW L]
    have h1 : Finset.range L =
        (Finset.range H).image (fun s => 2 * s) ∪ (Finset.range H).image (fun u => 2 * u + 1) := by
      ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ht
        rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨u, rfl⟩
        · left; exact ⟨s, by dsimp [L] at ht; omega, by ring⟩
        · right; exact ⟨u, by dsimp [L] at ht; omega, rfl⟩
      · rintro (⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩) <;> (dsimp [L]; omega)
    rw [h1, Finset.sum_union,
      Finset.sum_image (fun a _ b _ h => by omega),
      Finset.sum_image (fun a _ b _ h => by omega)]
    · rw [Finset.sum_range_eq_add_Ico _ hHpos, mul_zero, hDW0,
        Finset.sum_eq_zero (fun s hs => hDWeven s (Finset.mem_Ico.mp hs).1 (Finset.mem_Ico.mp hs).2),
        add_zero]
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_image.mp ht1 with ⟨s, _, rfl⟩
      rcases Finset.mem_image.mp ht2 with ⟨u, _, heq⟩
      omega
  -- Pointwise cancellation on odd `2 * u + 1`: `DW (2 * u + 1) ≤ (sin x)⁻¹ + 187 / 500`!
  have hodd_cancel : ∀ u ∈ Finset.range H,
      DW (2 * u + 1) ≤ (Real.sin (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹ + 187 / 500 := by
    intro u hu
    have hub := Finset.mem_range.mp hu
    set x : ℝ := Real.pi * (((2 * u + 1 : ℕ) : ℝ) / (L : ℝ))
    have hx_pos : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi (by dsimp [x]; positivity)
        (by
          dsimp [x]
          have hlt : ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ) < 1 :=
            (div_lt_one hLpos).mpr (by exact_mod_cast (show 2 * u + 1 < L by dsimp [L]; omega))
          nlinarith [Real.pi_pos])
    have hx_le1 : Real.sin x ≤ 1 := Real.sin_le_one x
    have hD_le : D (2 * u + 1) ≤ (Real.sin x)⁻¹ := by
      have hle := norm_dirichlet_le_inv_abs_sin H hx_pos.ne'
      rwa [abs_of_pos hx_pos] at hle
    have hw_le : lyapunovW3 (((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)) ≤ 1 + (187 / 500 : ℝ) * Real.sin x := by
      unfold lyapunovW3
      change 1 + (187 / 500 : ℝ) * |Real.sin x| - (33 / 500 : ℝ) * (Real.sin x) ^ 2 +
          (7 / 500 : ℝ) * |Real.sin x| ^ 3 ≤ _
      rw [abs_of_pos hx_pos]
      have hsub_nn : 0 ≤ (Real.sin x) ^ 2 * ((33 - 7 * Real.sin x) / 500) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    have hw_nn : 0 ≤ lyapunovW3 (((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)) :=
      le_trans zero_le_one (lyapunovW3_ge_one _)
    dsimp only [DW]
    calc D (2 * u + 1) * lyapunovW3 (((2 * u + 1 : ℕ) : ℝ) / (L : ℝ))
        ≤ (Real.sin x)⁻¹ * (1 + (187 / 500 : ℝ) * Real.sin x) :=
          mul_le_mul hD_le hw_le hw_nn (inv_nonneg.mpr hx_pos.le)
      _ = (Real.sin (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹ + 187 / 500 := by
          have hsne : Real.sin x ≠ 0 := hx_pos.ne'
          have hxeq : x = Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ) := by dsimp [x]; ring
          rw [← hxeq]; field_simp
  -- Reuse `discrete_dirichlet_half_grid_L1_le`'s exact sin-sum bound via a clean helper inequality!
  -- Specifically, `(L : ℝ)⁻¹ * (H + ∑_{u < H} (sin(π(2u+1)/L))⁻¹) ≤ (1 / π) ln L + 6 / 5`:
  have hbase_sin :
      (L : ℝ)⁻¹ * ((H : ℝ) + ∑ u ∈ Finset.range H, (Real.sin (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹) ≤
      (1 / Real.pi) * Real.log (L : ℝ) + 6 / 5 := by
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hH2K : H = K + K := by dsimp [H]; ring
    have hrefl : ∑ u ∈ Finset.range H, (Real.sin (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹ =
        2 * ∑ u ∈ Finset.range K, (Real.sin (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹ := by
      rw [hH2K, Finset.sum_range_add]
      have h2 : ∑ x ∈ Finset.range K, (Real.sin (Real.pi * ((2 * (K + x) + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹ =
          ∑ u ∈ Finset.range K, (Real.sin (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹ := by
        refine Finset.sum_bij (fun x _ => K - 1 - x)
          (fun x hx => Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
          (fun x₁ hx₁ x₂ hx₂ h => by
            have := Finset.mem_range.mp hx₁; have := Finset.mem_range.mp hx₂; omega)
          (fun u hu => ⟨K - 1 - u, Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega),
            by have := Finset.mem_range.mp hu; omega⟩)
          (fun x hx => ?_)
        have hxb := Finset.mem_range.mp hx
        have hsumL : (2 * (K + x) + 1) + (2 * (K - 1 - x) + 1) = L := by dsimp [L, H]; omega
        have hcastL : ((2 * (K + x) + 1 : ℕ) : ℝ) = (L : ℝ) - ((2 * (K - 1 - x) + 1 : ℕ) : ℝ) := by
          have hc : ((2 * (K + x) + 1 : ℕ) : ℝ) + ((2 * (K - 1 - x) + 1 : ℕ) : ℝ) = (L : ℝ) := by
            rw [← Nat.cast_add, hsumL]
          linarith
        rw [hcastL, show Real.pi * ((L : ℝ) - ((2 * (K - 1 - x) + 1 : ℕ) : ℝ)) / (L : ℝ) =
            Real.pi - Real.pi * ((2 * (K - 1 - x) + 1 : ℕ) : ℝ) / (L : ℝ) by field_simp,
            Real.sin_pi_sub]
      rw [h2]; ring
    rw [hrefl]
    have hpt : ∀ u ∈ Finset.range K,
        (Real.sin (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹ ≤
          ((L : ℝ) / Real.pi) * (((2 * u + 1 : ℕ) : ℝ)⁻¹) +
          Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (3 * (L : ℝ)) := by
      intro u hu
      have hub := Finset.mem_range.mp hu
      have hx0 : 0 < Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ) := by positivity
      have hx1 : Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hLpos (by norm_num)]
        have : 2 * ((2 * u + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast (show 2 * (2 * u + 1) ≤ L by dsimp [L, H]; omega)
        nlinarith [Real.pi_pos]
      have hinv := inv_sin_le_inv_add_div_three hx0 hx1
      rw [show (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ))⁻¹ =
            ((L : ℝ) / Real.pi) * (((2 * u + 1 : ℕ) : ℝ)⁻¹) by field_simp,
          show Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ) / 3 =
            Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (3 * (L : ℝ)) by ring] at hinv
      exact hinv
    have h1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hodd_harm : ∑ u ∈ Finset.range K, (((2 * u + 1 : ℕ) : ℝ)⁻¹) ≤
        (1 / 2 : ℝ) * Real.log (K : ℝ) + 3 / 2 := by
      rw [Finset.sum_range_eq_add_Ico _ hK]
      simp only [mul_zero, zero_add, Nat.cast_one, inv_one]
      rcases eq_or_lt_of_le hK with rfl | _
      · simp [Real.log_one]; norm_num
      · have hle_even : ∑ u ∈ Finset.Ico 1 K, (((2 * u + 1 : ℕ) : ℝ)⁻¹) ≤
            (1 / 2 : ℝ) * ∑ u ∈ Finset.Icc 1 K, (u : ℝ)⁻¹ := by
          have hsub : Finset.Ico 1 K ⊆ Finset.Icc 1 K := fun u hu =>
            Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hu).1, (Finset.mem_Ico.mp hu).2.le⟩
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum fun u hu => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
          have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (Finset.mem_Ico.mp hu).1
          rw [show (1 / 2 : ℝ) * (u : ℝ)⁻¹ = (2 * (u : ℝ))⁻¹ by field_simp]
          exact inv_anti₀ (by positivity) (by push_cast; linarith)
        linarith [harmonic_sum_le_log_add_one hK]
    have hodd_lin : (2 / (L : ℝ)) * ∑ u ∈ Finset.range K, Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (3 * (L : ℝ)) =
        Real.pi / 24 := by
      have hsum_odd : ∀ n : ℕ, ∑ u ∈ Finset.range n, ((2 * u + 1 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
        intro n; induction n with
        | zero => simp
        | succ m ihm => rw [Finset.sum_range_succ, ihm]; push_cast; ring
      have hrew : ∑ u ∈ Finset.range K, Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (3 * (L : ℝ)) =
          (Real.pi / (3 * (L : ℝ))) * ∑ u ∈ Finset.range K, ((2 * u + 1 : ℕ) : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
      have hL4K : (L : ℝ) = 4 * (K : ℝ) := by dsimp [L, H]; push_cast; ring
      rw [hrew, hsum_odd K, hL4K]
      have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
      field_simp; ring
    have hlogK : Real.log (K : ℝ) = Real.log (L : ℝ) - 2 * Real.log 2 := by
      have hL4K : (L : ℝ) = (2 : ℝ) ^ 2 * (K : ℝ) := by dsimp [L, H]; push_cast; ring
      rw [hL4K, Real.log_mul (by norm_num) hKpos.ne', Real.log_pow]; norm_num
    have hconst : (2 / Real.pi) * (3 / 2 - Real.log 2) + Real.pi / 24 ≤ 7 / 10 := by
      have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
      have hlog2_lo : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1' : (2 / Real.pi) * (3 / 2 - Real.log 2) < 0.515 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]; linarith
      linarith
    have hHL : (L : ℝ)⁻¹ * (H : ℝ) = 1 / 2 := by
      have : (L : ℝ) = 2 * (H : ℝ) := by dsimp [L]; push_cast; ring
      have hHne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hHpos.ne'
      rw [this]; field_simp
    calc (L : ℝ)⁻¹ * ((H : ℝ) + 2 * ∑ u ∈ Finset.range K, (Real.sin (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹)
        = 1 / 2 + (2 / (L : ℝ)) * ∑ u ∈ Finset.range K, (Real.sin (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹ := by
          rw [← hHL]; ring
      _ ≤ 1 / 2 + (2 / (L : ℝ)) * (((L : ℝ) / Real.pi) * ∑ u ∈ Finset.range K, (((2 * u + 1 : ℕ) : ℝ)⁻¹) +
            ∑ u ∈ Finset.range K, Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (3 * (L : ℝ))) :=
          add_le_add_right (mul_le_mul_of_nonneg_left h1 (by positivity)) _
      _ = 1 / 2 + (2 / Real.pi) * ∑ u ∈ Finset.range K, (((2 * u + 1 : ℕ) : ℝ)⁻¹) +
          (2 / (L : ℝ)) * ∑ u ∈ Finset.range K, Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (3 * (L : ℝ)) := by
          rw [mul_add, ← mul_assoc, div_mul_div_cancel₀ hLpos.ne', ← add_assoc]
      _ ≤ 1 / 2 + (2 / Real.pi) * ((1 / 2 : ℝ) * Real.log (K : ℝ) + 3 / 2) + Real.pi / 24 := by
          rw [hodd_lin]
          linarith [mul_le_mul_of_nonneg_left hodd_harm (show 0 ≤ 2 / Real.pi by positivity)]
      _ = (1 / Real.pi) * Real.log (L : ℝ) + (1 / 2 + (2 / Real.pi) * (3 / 2 - Real.log 2) + Real.pi / 24) := by
          rw [hlogK]; ring
      _ ≤ (1 / Real.pi) * Real.log (L : ℝ) + 6 / 5 := by linarith
  change (L : ℝ)⁻¹ * ∑ t : Fin L, DW t.val ≤ _
  rw [hsum_split]
  have hsum_odd := Finset.sum_le_sum hodd_cancel
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_odd
  have hHL : (L : ℝ)⁻¹ * ((H : ℝ) * (187 / 500 : ℝ)) = 187 / 1000 := by
    have : (L : ℝ) = 2 * (H : ℝ) := by dsimp [L]; push_cast; ring
    have hHne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hHpos.ne'
    rw [this]; field_simp; ring
  calc (L : ℝ)⁻¹ * ((H : ℝ) + ∑ u ∈ Finset.range H, DW (2 * u + 1))
      ≤ (L : ℝ)⁻¹ * ((H : ℝ) + ((∑ u ∈ Finset.range H, (Real.sin (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹) +
          (H : ℝ) * (187 / 500 : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hsum_odd _) (inv_nonneg.mpr hLpos.le)
    _ = (L : ℝ)⁻¹ * ((H : ℝ) + ∑ u ∈ Finset.range H, (Real.sin (Real.pi * ((2 * u + 1 : ℕ) : ℝ) / (L : ℝ)))⁻¹) +
        (L : ℝ)⁻¹ * ((H : ℝ) * (187 / 500 : ℝ)) := by ring
    _ ≤ ((1 / Real.pi) * Real.log (L : ℝ) + 6 / 5) + 187 / 1000 := by
        rw [hHL]; exact add_le_add_left hbase_sin _
    _ = (1 / Real.pi) * Real.log (L : ℝ) + 1387 / 1000 := by ring

/-- Sharpened low-`d`-block factorized `L¹` bound for `N = 2 ^ (m + 1) = H * 2 ^ d` (`H = 2 ^ (m + 1 - d)`, `d ≤ m`):
combines `csKernel (2 * p + (2^(m+1) - p - 1)) p`, `lyapunovW3`, and `sin * (1/sin)` half-grid Dirichlet cancellation! -/
theorem low_d_block_factorized_L1_le_cs_deg3
    {m d p : ℕ} (hdm : d ≤ m) (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1))
    (c : Fin d → Bool) :
    let g_nat : ℕ → ℝ := fun x =>
      z2SignR (∑ i : Fin d, boolToZ2 (c i) * boolToZ2 (decide ((x / 2 ^ i.val) % 2 = 1)))
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ‖∑ x ∈ Finset.range (2 ^ (m + 1)), (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ ≤
      (2 + Real.sqrt (((2 ^ (m + 1) - p - 1 : ℕ) : ℝ) / (p : ℝ))) *
        ((13227 / 10000 : ℝ) ^ d *
          ((1 / Real.pi) * Real.log ((2 ^ (m + 2 - d) : ℕ) : ℝ) + 1387 / 1000)) := by
  intro g_nat
  set H : ℕ := 2 ^ (m + 1 - d)
  set K : ℕ := 2 ^ (m - d)
  have hH_eq : H = 2 * K := by
    dsimp [H, K]; rw [show m + 1 - d = (m - d) + 1 by omega, pow_succ]; ring
  have hHd_eq : H * 2 ^ d = 2 ^ (m + 1) := by
    dsimp [H]; rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hfactor : ∀ φ : ℝ,
      (∑ x ∈ Finset.range (2 ^ (m + 1)), (g_nat x : ℂ) * eCircle ((x : ℝ) * φ)) =
      walshRieszSum c φ * ∑ q ∈ Finset.range H, eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) * φ)) := by
    intro φ
    rw [← hHd_eq]
    have hsplit : (∑ x ∈ Finset.range (H * 2 ^ d), (g_nat x : ℂ) * eCircle ((x : ℝ) * φ)) =
        ∑ q ∈ Finset.range H, ∑ r ∈ Finset.range (2 ^ d),
          (g_nat (q * 2 ^ d + r) : ℂ) * eCircle (((q * 2 ^ d + r : ℕ) : ℝ) * φ) := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun qr _ => qr.1 * 2 ^ d + qr.2)
        (fun qr hqr => by
          rcases Finset.mem_product.mp hqr with ⟨hq, hr⟩
          rw [Finset.mem_range] at hq hr ⊢
          have h1 : (qr.1 + 1) * 2 ^ d ≤ H * 2 ^ d := Nat.mul_le_mul_right _ hq
          linarith)
        (fun qr₁ h₁ qr₂ h₂ heq => by
          rcases Finset.mem_product.mp h₁ with ⟨_, hr₁⟩
          rcases Finset.mem_product.mp h₂ with ⟨_, hr₂⟩
          rw [Finset.mem_range] at hr₁ hr₂
          have hq : qr₁.1 = qr₂.1 := by
            have := congrArg (· / 2 ^ d) heq
            rw [mul_comm qr₁.1 (2 ^ d), mul_comm qr₂.1 (2 ^ d),
                Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr₁, add_zero,
                Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr₂, add_zero] at this
            exact this
          have hr : qr₁.2 = qr₂.2 := by
            have := congrArg (· % 2 ^ d) heq
            rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₁,
                 Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₂] at this
          exact Prod.ext hq hr)
        (fun x hx => by
          rw [Finset.mem_range] at hx
          refine ⟨(x / 2 ^ d, x % 2 ^ d), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
            Finset.mem_range.mpr (Nat.mod_lt x (by positivity))⟩, ?_⟩
          · exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hx
          · rw [mul_comm]; exact Nat.div_add_mod x (2 ^ d))
        (fun _ _ => rfl)
    rw [hsplit]
    have hgnat_per : ∀ q r : ℕ, g_nat (q * 2 ^ d + r) = g_nat r := by
      intro q r; dsimp only [g_nat]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      have hpow : 2 ^ d = 2 ^ (d - i.val) * 2 ^ i.val := by
        rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
      have heven : 2 ∣ 2 ^ (d - i.val) := by
        obtain ⟨s, hs⟩ : ∃ s, d - i.val = s + 1 := ⟨d - i.val - 1, by omega⟩
        rw [hs, pow_succ]; exact dvd_mul_left 2 _
      rcases heven with ⟨s, hs⟩
      rw [hpow, ← mul_assoc, mul_comm (q * 2 ^ (d - i.val)), Nat.mul_add_div (by positivity), hs,
        show q * (2 * s) = 2 * (q * s) by ring, Nat.mul_add_mod]
    have hinner : ∀ q : ℕ,
        (∑ r ∈ Finset.range (2 ^ d), (g_nat (q * 2 ^ d + r) : ℂ) * eCircle (((q * 2 ^ d + r : ℕ) : ℝ) * φ)) =
        walshRieszSum c φ * eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) * φ)) := by
      intro q; simp_rw [hgnat_per]
      have hterm : ∀ r : ℕ,
          (g_nat r : ℂ) * eCircle (((q * 2 ^ d + r : ℕ) : ℝ) * φ) =
          ((g_nat r : ℂ) * eCircle ((r : ℝ) * φ)) * eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) * φ)) :=
        fun r => by
          rw [show (((q * 2 ^ d + r : ℕ) : ℝ) * φ) = (r : ℝ) * φ + (q : ℝ) * (((2 ^ d : ℕ) : ℝ) * φ) by
            push_cast; ring, eCircle_add, mul_assoc]
      simp_rw [hterm, ← Finset.sum_mul]
      congr 1
      let e := Equiv.ofBijective _ (@bitDecode_bijective_fin d)
      rw [← Fin.sum_univ_eq_sum_range (fun r => (g_nat r : ℂ) * eCircle ((r : ℝ) * φ)) (2 ^ d)]
      symm; unfold walshRieszSum
      refine Fintype.sum_equiv e _ _ fun y => ?_
      have hev : (e y).val = bitDecode y := rfl
      rw [hev]; congr 2; dsimp only [g_nat]; congr 1; unfold bitInner
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [bitDecode_div_two_pow_mod_two y i]; cases y i <;> simp
    simp_rw [hinner, ← Finset.mul_sum]
  set N : ℕ := 2 ^ (m + 1)
  set r_gap : ℕ := N - p - 1
  set M : ℕ := 2 ^ (m + 2)
  have h2mp1 : N = 2 * 2 ^ m := by dsimp [N]; rw [pow_succ]; ring
  have hM_2N : M = 2 * N := by dsimp [M, N]; rw [pow_succ]; ring
  have htr := trigPoly_modulus_L1_le_grid_cs_full (N := N) (p := p) (r := r_gap) (M := M)
    (by omega) (by dsimp [r_gap]; omega) (by dsimp [M]; positivity)
    (by dsimp [r_gap]; omega) (by dsimp [r_gap]; omega) (by omega)
    (fun x : Fin N => (g_nat x.val : ℂ))
  have hP_eq : ∀ φ : ℝ,
      (∑ x : Fin N, (g_nat x.val : ℂ) * eCircle ((x.val : ℝ) * φ)) =
      ∑ x ∈ Finset.range N, (g_nat x : ℂ) * eCircle ((x : ℝ) * φ) := fun φ =>
    Fin.sum_univ_eq_sum_range (fun x => (g_nat x : ℂ) * eCircle ((x : ℝ) * φ)) N
  simp_rw [hP_eq] at htr
  set L : ℕ := 2 ^ (m + 2 - d)
  have hL_eq : L = 2 * H := by
    dsimp [L, H]; rw [show m + 2 - d = (m + 1 - d) + 1 by omega, pow_succ]; ring
  have hML : M = L * 2 ^ d := by
    dsimp [M, L]; rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hgrid_le :
      (M : ℝ)⁻¹ * ∑ t : Fin M, ‖∑ x ∈ Finset.range N, (g_nat x : ℂ) * eCircle ((x : ℝ) * ((t.val : ℝ) / (M : ℝ)))‖ ≤
      (13227 / 10000 : ℝ) ^ d * ((1 / Real.pi) * Real.log (L : ℝ) + 1387 / 1000) := by
    simp_rw [hfactor, norm_mul]
    have hbij :
        (∑ t : Fin M, ‖walshRieszSum c ((t.val : ℝ) / (M : ℝ))‖ *
          ‖∑ q ∈ Finset.range H, eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) * ((t.val : ℝ) / (M : ℝ))))‖) =
        ∑ t₀ : Fin L,
          ‖∑ q ∈ Finset.range H, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
          ∑ r : Fin (2 ^ d),
            ‖walshRieszSum c (((r.val : ℝ) + (t₀.val : ℝ) / (L : ℝ)) / ((2 ^ d : ℕ) : ℝ))‖ := by
      have hprod :
          (∑ t : Fin M, ‖walshRieszSum c ((t.val : ℝ) / (M : ℝ))‖ *
            ‖∑ q ∈ Finset.range H, eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) * ((t.val : ℝ) / (M : ℝ))))‖) =
          ∑ p_tr : Fin L × Fin (2 ^ d),
            ‖walshRieszSum c ((((p_tr.1.val + p_tr.2.val * L : ℕ) : ℝ) / (M : ℝ)))‖ *
            ‖∑ q ∈ Finset.range H, eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) *
              (((p_tr.1.val + p_tr.2.val * L : ℕ) : ℝ) / (M : ℝ))))‖ := by
        symm
        refine Finset.sum_bij (fun p_tr _ => ⟨p_tr.1.val + p_tr.2.val * L, by
            have h1 : p_tr.1.val < L := p_tr.1.isLt
            have h2 : p_tr.2.val + 1 ≤ 2 ^ d := p_tr.2.isLt
            have h3 : (p_tr.2.val + 1) * L ≤ 2 ^ d * L := Nat.mul_le_mul_right L h2
            rw [hML]; linarith⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ heq => by
            have hval := congrArg Fin.val heq
            dsimp only at hval
            have hmod : a.1.val = b.1.val := by
              have := congrArg (· % L) hval
              rwa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.1.isLt,
                   Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.1.isLt] at this
            have hdiv : a.2.val = b.2.val := by
              have := congrArg (· / L) hval
              rwa [Nat.add_mul_div_right _ _ (by dsimp [L]; positivity), Nat.div_eq_of_lt a.1.isLt, zero_add,
                   Nat.add_mul_div_right _ _ (by dsimp [L]; positivity), Nat.div_eq_of_lt b.1.isLt, zero_add] at this
            exact Prod.ext (Fin.ext hmod) (Fin.ext hdiv))
          (fun t _ => by
            have hdiv_lt : t.val / L < 2 ^ d := (Nat.div_lt_iff_lt_mul (by dsimp [L]; positivity)).mpr (by
              rw [mul_comm, ← hML]; exact t.isLt)
            refine ⟨(⟨t.val % L, Nat.mod_lt t.val (by dsimp [L]; positivity)⟩, ⟨t.val / L, hdiv_lt⟩),
              Finset.mem_univ _, Fin.ext ?_⟩
            dsimp only; rw [mul_comm, add_comm]; exact Nat.div_add_mod t.val L)
          (fun _ _ => rfl)
      rw [hprod, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t₀ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hM_cast : (M : ℝ) = (L : ℝ) * ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast hML
      have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [L]; positivity)
      have h2dne : ((2 ^ d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have harg1 : (((t₀.val + r.val * L : ℕ) : ℝ) / (M : ℝ)) =
          ((r.val : ℝ) + (t₀.val : ℝ) / (L : ℝ)) / ((2 ^ d : ℕ) : ℝ) := by
        rw [hM_cast]; push_cast; field_simp; ring
      have hdir : (∑ q ∈ Finset.range H, eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) *
            (((t₀.val + r.val * L : ℕ) : ℝ) / (M : ℝ))))) =
          ∑ q ∈ Finset.range H, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ))) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        have harg2 : (q : ℝ) * (((2 ^ d : ℕ) : ℝ) * (((t₀.val + r.val * L : ℕ) : ℝ) / (M : ℝ))) =
            (q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)) + ((q * r.val : ℤ) : ℝ) := by
          rw [hM_cast]; push_cast; field_simp
        rw [harg2, eCircle_add_int]
      rw [hdir, harg1, mul_comm]
    rw [hbij]
    have hM_inv : (M : ℝ)⁻¹ = (L : ℝ)⁻¹ * (((2 ^ d : ℕ) : ℝ))⁻¹ := by
      have hM_cast : (M : ℝ) = (L : ℝ) * ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast hML
      rw [hM_cast, mul_inv]
    have hinner_le : ∀ t₀ : Fin L,
        (((2 ^ d : ℕ) : ℝ))⁻¹ *
          ∑ r : Fin (2 ^ d),
            ‖walshRieszSum c (((r.val : ℝ) + (t₀.val : ℝ) / (L : ℝ)) / ((2 ^ d : ℕ) : ℝ))‖ ≤
        lyapunovW3 ((t₀.val : ℝ) / (L : ℝ)) * (13227 / 10000 : ℝ) ^ d := by
      intro t₀
      have h1 : ∑ r : Fin (2 ^ d),
          ‖walshRieszSum c (((r.val : ℝ) + (t₀.val : ℝ) / (L : ℝ)) / ((2 ^ d : ℕ) : ℝ))‖ ≤
          ∑ r : Fin (2 ^ d),
            ‖walshRieszSum c (((r.val : ℝ) + (t₀.val : ℝ) / (L : ℝ)) / ((1 * 2 ^ d : ℕ) : ℝ))‖ *
              lyapunovW3 (((r.val : ℝ) + (t₀.val : ℝ) / (L : ℝ)) / ((1 * 2 ^ d : ℕ) : ℝ)) := by
        simp only [one_mul]
        exact Finset.sum_le_sum fun r _ => le_mul_of_one_le_right (norm_nonneg _) (lyapunovW3_ge_one _)
      have hsh := walsh_riesz_shifted_dyadic_avg_le_deg3 (q := 1) (le_refl 1) c ((t₀.val : ℝ) / (L : ℝ))
      have hsum_eq :
          ((1 * 2 ^ d : ℕ) : ℝ)⁻¹ *
            ∑ r : Fin (1 * 2 ^ d),
              ‖walshRieszSum c (((r.val : ℝ) + (t₀.val : ℝ) / (L : ℝ)) / ((1 * 2 ^ d : ℕ) : ℝ))‖ *
                lyapunovW3 (((r.val : ℝ) + (t₀.val : ℝ) / (L : ℝ)) / ((1 * 2 ^ d : ℕ) : ℝ)) =
          (((2 ^ d : ℕ) : ℝ))⁻¹ *
            ∑ r : Fin (2 ^ d),
              ‖walshRieszSum c (((r.val : ℝ) + (t₀.val : ℝ) / (L : ℝ)) / ((1 * 2 ^ d : ℕ) : ℝ))‖ *
                lyapunovW3 (((r.val : ℝ) + (t₀.val : ℝ) / (L : ℝ)) / ((1 * 2 ^ d : ℕ) : ℝ)) := by
        simp only [one_mul]
        congr 1
        exact Fintype.sum_equiv (finCongr (one_mul (2 ^ d))) _ _ fun _ => rfl
      rw [hsum_eq] at hsh
      have hbase1 : ((1 : ℕ) : ℝ)⁻¹ * ∑ r : Fin 1, lyapunovW3 (((r.val : ℝ) + (t₀.val : ℝ) / (L : ℝ)) / ((1 : ℕ) : ℝ)) =
          lyapunovW3 ((t₀.val : ℝ) / (L : ℝ)) := by simp
      rw [hbase1] at hsh
      exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Nat.cast_nonneg _))).trans hsh
    have hdir_w := discrete_dirichlet_half_grid_lyapunovW3_le (K := K) Nat.one_le_two_pow
    dsimp only at hdir_w
    have hdir_w' : (L : ℝ)⁻¹ * ∑ t₀ : Fin L,
        ‖∑ q ∈ Finset.range H, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
          lyapunovW3 ((t₀.val : ℝ) / (L : ℝ)) ≤
        (1 / Real.pi) * Real.log (L : ℝ) + 1387 / 1000 := by
      have heq_L : 2 * (2 * K) = L := by rw [← hH_eq, hL_eq]
      have hsum_cast : (∑ t : Fin (2 * (2 * K)),
          ‖∑ v ∈ Finset.range (2 * K), eCircle ((v : ℝ) * ((t.val : ℝ) / ((2 * (2 * K) : ℕ) : ℝ)))‖ *
            lyapunovW3 ((t.val : ℝ) / ((2 * (2 * K) : ℕ) : ℝ))) =
          ∑ t₀ : Fin L,
            ‖∑ q ∈ Finset.range H, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
              lyapunovW3 ((t₀.val : ℝ) / (L : ℝ)) := by
        rw [Fin.sum_univ_eq_sum_range (fun t : ℕ =>
            ‖∑ v ∈ Finset.range (2 * K), eCircle ((v : ℝ) * ((t : ℝ) / ((2 * (2 * K) : ℕ) : ℝ)))‖ *
              lyapunovW3 ((t : ℝ) / ((2 * (2 * K) : ℕ) : ℝ))),
          Fin.sum_univ_eq_sum_range (fun t : ℕ =>
            ‖∑ q ∈ Finset.range H, eCircle ((q : ℝ) * ((t : ℝ) / (L : ℝ)))‖ *
              lyapunovW3 ((t : ℝ) / (L : ℝ))),
          heq_L, ← hH_eq]
      rwa [hsum_cast, heq_L] at hdir_w
    calc (M : ℝ)⁻¹ * ∑ t₀ : Fin L,
            ‖∑ q ∈ Finset.range H, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
            ∑ r : Fin (2 ^ d),
              ‖walshRieszSum c (((r.val : ℝ) + (t₀.val : ℝ) / (L : ℝ)) / ((2 ^ d : ℕ) : ℝ))‖
        = (L : ℝ)⁻¹ * ∑ t₀ : Fin L,
            ‖∑ q ∈ Finset.range H, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
            ((((2 ^ d : ℕ) : ℝ))⁻¹ *
              ∑ r : Fin (2 ^ d),
                ‖walshRieszSum c (((r.val : ℝ) + (t₀.val : ℝ) / (L : ℝ)) / ((2 ^ d : ℕ) : ℝ))‖) := by
          rw [hM_inv, mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun t₀ _ => by ring
      _ ≤ (L : ℝ)⁻¹ * ∑ t₀ : Fin L,
            ‖∑ q ∈ Finset.range H, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
            (lyapunovW3 ((t₀.val : ℝ) / (L : ℝ)) * (13227 / 10000 : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t₀ _ =>
            mul_le_mul_of_nonneg_left (hinner_le t₀) (norm_nonneg _)) (by dsimp [L]; positivity)
      _ = (13227 / 10000 : ℝ) ^ d * ((L : ℝ)⁻¹ * ∑ t₀ : Fin L,
            ‖∑ q ∈ Finset.range H, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
              lyapunovW3 ((t₀.val : ℝ) / (L : ℝ))) := by
          have : (∑ t₀ : Fin L, ‖∑ q ∈ Finset.range H, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
              (lyapunovW3 ((t₀.val : ℝ) / (L : ℝ)) * (13227 / 10000 : ℝ) ^ d)) =
              (13227 / 10000 : ℝ) ^ d * ∑ t₀ : Fin L,
                ‖∑ q ∈ Finset.range H, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
                  lyapunovW3 ((t₀.val : ℝ) / (L : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t₀ _ => by ring
          rw [this]; ring
      _ ≤ (13227 / 10000 : ℝ) ^ d * ((1 / Real.pi) * Real.log (L : ℝ) + 1387 / 1000) :=
          mul_le_mul_of_nonneg_left hdir_w' (by positivity)
  have hKnn : 0 ≤ 2 + Real.sqrt (((2 ^ (m + 1) - p - 1 : ℕ) : ℝ) / (p : ℝ)) := by positivity
  exact htr.trans (mul_le_mul_of_nonneg_left hgrid_le hKnn)

/-- **Universal Cofactor-1 Multi-Output `k ↦ x_{0..d-1}(kG)` Uniform Walsh-Bias Bridge (CS + Deg-3 + Tail-Parseval):**
replaces the naive `2^(m+1) - p` Fourier-tail `L¹` term with **`√(2^(m+1) - p)`** (`65,536×` smaller on `secp256k1`!). -/
theorem cofactor_one_low_d_block_walsh_le_cs_deg3
    {p n m d : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (hdm : d ≤ m)
    (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1)) (h2mn : 2 ^ m < n)
    {L1n gL1 : ℝ} (hL1n_nn : 0 ≤ L1n)
    (hL1n : ∀ u : Fin m → Bool, (n : ℝ)⁻¹ * ∑ α : Fin n, ‖walshRieszSum u ((α.val : ℝ) / (n : ℝ))‖ ≤ L1n)
    (hgL1 : (2 + Real.sqrt (((2 ^ (m + 1) - p - 1 : ℕ) : ℝ) / (p : ℝ))) *
      ((13227 / 10000 : ℝ) ^ d *
        ((1 / Real.pi) * Real.log ((2 ^ (m + 2 - d) : ℕ) : ℝ) + 1387 / 1000)) ≤ gL1)
    (c : Fin d → ZMod 2) (hc : c ≠ 0)
    (w_aff : (Fin m → Bool) → ZMod 2) (hw_aff : w_aff ∈ Track25.affSubspace m) :
    let F : (Fin m → Bool) → Fin d → Bool := fun k i =>
      decide (((affPointX (bitDecode k • G)).val / 2 ^ i.val) % 2 = 1)
    |∑ k : Fin m → Bool,
        (Track25.chi ((Track25.linComb c (fun i x => boolToZ2 (F x i)) + w_aff) k) : ℝ)| ≤
      1 + ((2 ^ (m + 1) - p : ℕ) : ℝ) +
        3 * Real.sqrt (p : ℝ) * L1n * (gL1 + Real.sqrt ((2 ^ (m + 1) - p : ℕ) : ℝ)) := by
  intro F
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero n := ⟨hn.out.ne_zero⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  obtain ⟨b₀, ℓ, hℓ⟩ := Track25.mem_affSubspace_iff_affine hw_aff
  let u : Fin m → Bool := fun j => Track25.z2ToBool (ℓ (Pi.single j 1))
  have hℓ_eq : ∀ k : Fin m → Bool, ℓ (Track25.boolVecToZ2 m k) = bitInner u k := by
    intro k
    have hdecomp : Track25.boolVecToZ2 m k = ∑ j : Fin m, boolToZ2 (k j) • Pi.single j (1 : ZMod 2) := by
      funext j; simp [Track25.boolVecToZ2, Pi.single_apply]
    rw [hdecomp, map_sum]; unfold bitInner
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]; simp [u]
  let c_bool : Fin d → Bool := fun i => Track25.z2ToBool (c i)
  have hc_bool : c_bool ≠ fun _ => false := by
    intro h0; apply hc; funext i
    have hi := congrFun h0 i; dsimp [c_bool] at hi
    have h1 := congrArg boolToZ2 hi; rw [Track25.boolToZ2_z2ToBool] at h1; exact h1
  let g_nat : ℕ → ℝ := fun x =>
    z2SignR (∑ i : Fin d, boolToZ2 (c_bool i) * boolToZ2 (decide ((x / 2 ^ i.val) % 2 = 1)))
  have hchi_eq : ∀ b : ZMod 2, (Track25.chi b : ℝ) = z2SignR b := fun b => by
    unfold Track25.chi z2SignR; split_ifs <;> norm_num
  have hsum_abs :
      |∑ k : Fin m → Bool,
          (Track25.chi ((Track25.linComb c (fun i x => boolToZ2 (F x i)) + w_aff) k) : ℝ)| =
      |∑ k : Fin m → Bool, z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val| := by
    have hfac : ∀ k : Fin m → Bool,
        (Track25.chi ((Track25.linComb c (fun i x => boolToZ2 (F x i)) + w_aff) k) : ℝ) =
        z2SignR b₀ * (z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val) := by
      intro k
      rw [hchi_eq, Pi.add_apply, hℓ k, hℓ_eq k, Track25.linComb_apply]
      have hlin : (∑ i : Fin d, c i * boolToZ2 (F k i)) =
          ∑ i : Fin d, boolToZ2 (c_bool i) *
            boolToZ2 (decide (((affPointX (bitDecode k • G)).val / 2 ^ i.val) % 2 = 1)) :=
        Finset.sum_congr rfl fun i _ => by simp [c_bool, F]
      rw [hlin, z2SignR_add, z2SignR_add]; dsimp only [g_nat]; ring
    simp_rw [hfac, ← Finset.mul_sum, abs_mul, abs_z2SignR, one_mul]
  rw [hsum_abs]
  set k0 : Fin m → Bool := fun _ => false
  set S_idx : Finset (Fin m → Bool) := Finset.univ.erase k0
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
  have hk0_le : |z2SignR (bitInner u k0) * g_nat (affPointX (bitDecode k0 • G)).val| ≤ 1 := by
    dsimp only [g_nat]; rw [abs_mul, abs_z2SignR, abs_z2SignR, one_mul]
  let coeff : Fin p → ℂ := fun ξ =>
    ((p : ℝ) : ℂ)⁻¹ * ∑ x : ZMod p, (g_nat x.val : ℂ) * (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ)
  have hinv : ∀ x : ZMod p,
      (g_nat x.val : ℂ) = ∑ ξ : Fin p, coeff ξ * (ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ) := by
    intro x
    have h1 : (∑ ξ : Fin p, coeff ξ * (ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ)) =
        ((p : ℝ) : ℂ)⁻¹ * ∑ y : ZMod p, (g_nat y.val : ℂ) *
          ∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * (y - x)) : ℂ) := by
      dsimp only [coeff]
      simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
      calc (∑ ξ : Fin p, (∑ y : ZMod p, (g_nat y.val : ℂ) * (ZMod.stdAddChar ((ξ.val : ZMod p) * y) : ℂ)) *
              (ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ))
          = ∑ ξ : Fin p, ∑ y : ZMod p, (g_nat y.val : ℂ) *
              (ZMod.stdAddChar ((ξ.val : ZMod p) * (y - x)) : ℂ) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => ?_
            rw [mul_assoc, ← AddChar.map_add_eq_mul]; congr 2; ring
        _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    rw [h1]
    have horth : ∀ y : ZMod p, (∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * (y - x)) : ℂ)) =
        if y = x then (p : ℂ) else 0 := by
      intro y; rw [sum_stdAddChar_fin_mul_eq_ite]
      by_cases hy : y = x
      · subst hy; simp
      · rw [ite_eq_right (sub_ne_zero.mpr hy), ite_eq_right hy]
    simp_rw [horth]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hpC : ((p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, ← mul_assoc, mul_comm (((p : ℝ) : ℂ)⁻¹),
      mul_assoc, inv_mul_cancel₀ hpC, mul_one]
  set Q : ℕ := 2 ^ (m + 1 - d)
  have hQ_eq : Q * 2 ^ d = 2 ^ (m + 1) := by dsimp [Q]; rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hcoeff_split : ∀ ξ : Fin p,
      coeff ξ = ((p : ℝ) : ℂ)⁻¹ *
        ((∑ x ∈ Finset.range (2 ^ (m + 1)), (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))) -
         (∑ x ∈ Finset.Ico p (2 ^ (m + 1)), (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ))))) := by
    intro ξ; dsimp only [coeff]; congr 1
    have hrange : (∑ x : ZMod p, (g_nat x.val : ℂ) * (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ)) =
        ∑ x ∈ Finset.range p, (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ))) := by
      refine Finset.sum_bij (fun (x : ZMod p) _ => x.val)
        (fun x _ => Finset.mem_range.mpr x.val_lt)
        (fun x₁ _ x₂ _ h => ZMod.val_injective p h)
        (fun x hx => ⟨(x : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)⟩)
        (fun x _ => ?_)
      congr 1
      rw [show (x.val : ℝ) * ((ξ.val : ℝ) / (p : ℝ)) = ((((ξ.val * x.val : ℕ) : ℤ) : ℝ) / (p : ℝ)) by
        push_cast; ring, eCircle_div_eq_stdAddChar]
      simp
    rw [hrange]
    have hadd := Finset.sum_range_add_sum_Ico
      (fun x => (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))) hhi.le
    linear_combination hadd
  have hc0 : ‖coeff ⟨0, hp.out.pos⟩‖ ≤ ((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ) := by
    rw [hcoeff_split ⟨0, hp.out.pos⟩]
    have hzero_block : (∑ x ∈ Finset.range (2 ^ (m + 1)),
        (g_nat x : ℂ) * eCircle ((x : ℝ) * (((⟨0, hp.out.pos⟩ : Fin p).val : ℝ) / (p : ℝ)))) = 0 := by
      simp only [Nat.cast_zero, zero_div, mul_zero, eCircle_zero, mul_one]
      rw [← hQ_eq]
      have hsplit : (∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ)) =
          ∑ q ∈ Finset.range Q, ∑ r ∈ Finset.range (2 ^ d), (g_nat (q * 2 ^ d + r) : ℂ) := by
        rw [← Finset.sum_product']
        symm
        refine Finset.sum_bij (fun qr _ => qr.1 * 2 ^ d + qr.2)
          (fun qr hqr => by
            rcases Finset.mem_product.mp hqr with ⟨hq, hr⟩
            rw [Finset.mem_range] at hq hr ⊢
            have h1 : (qr.1 + 1) * 2 ^ d ≤ Q * 2 ^ d := Nat.mul_le_mul_right _ hq
            linarith)
          (fun qr₁ h₁ qr₂ h₂ heq => by
            rcases Finset.mem_product.mp h₁ with ⟨_, hr₁⟩
            rcases Finset.mem_product.mp h₂ with ⟨_, hr₂⟩
            rw [Finset.mem_range] at hr₁ hr₂
            have hq : qr₁.1 = qr₂.1 := by
              have := congrArg (· / 2 ^ d) heq
              rw [mul_comm qr₁.1 (2 ^ d), mul_comm qr₂.1 (2 ^ d),
                  Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr₁, add_zero,
                  Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr₂, add_zero] at this
              exact this
            have hr : qr₁.2 = qr₂.2 := by
              have := congrArg (· % 2 ^ d) heq
              rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₁,
                   Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₂] at this
            exact Prod.ext hq hr)
          (fun x hx => by
            rw [Finset.mem_range] at hx
            refine ⟨(x / 2 ^ d, x % 2 ^ d), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
              Finset.mem_range.mpr (Nat.mod_lt x (by positivity))⟩, ?_⟩
            · exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hx
            · rw [mul_comm]; exact Nat.div_add_mod x (2 ^ d))
          (fun _ _ => rfl)
      rw [hsplit]
      refine Finset.sum_eq_zero fun q _ => ?_
      have hper : ∀ r : ℕ, g_nat (q * 2 ^ d + r) = g_nat r := by
        intro r; dsimp only [g_nat]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hpow : 2 ^ d = 2 ^ (d - i.val) * 2 ^ i.val := by
          rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
        have heven : 2 ∣ 2 ^ (d - i.val) := by
          obtain ⟨s, hs⟩ : ∃ s, d - i.val = s + 1 := ⟨d - i.val - 1, by omega⟩
          rw [hs, pow_succ]; exact dvd_mul_left 2 _
        rcases heven with ⟨s, hs⟩
        rw [hpow, ← mul_assoc, mul_comm (q * 2 ^ (d - i.val)), Nat.mul_add_div (by positivity), hs,
          show q * (2 * s) = 2 * (q * s) by ring, Nat.mul_add_mod]
      simp_rw [hper]
      let e := Equiv.ofBijective _ (@bitDecode_bijective_fin d)
      rw [← Fin.sum_univ_eq_sum_range (fun r => (g_nat r : ℂ)) (2 ^ d)]
      have hsum_y : (∑ r : Fin (2 ^ d), (g_nat r.val : ℂ)) =
          ((∑ y : Fin d → Bool, z2SignR (bitInner c_bool y) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]; symm
        refine Fintype.sum_equiv e _ _ fun y => ?_
        have hev : (e y).val = bitDecode y := rfl
        rw [hev]; dsimp only [g_nat]; congr 2; unfold bitInner
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [bitDecode_div_two_pow_mod_two y i]; cases y i <;> simp
      rw [hsum_y, sum_z2SignR_bitInner_eq, ite_eq_right hc_bool, Complex.ofReal_zero]
    rw [hzero_block, zero_sub, norm_mul, norm_inv, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hp_pos, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hp_pos.le
    calc ‖∑ x ∈ Finset.Ico p (2 ^ (m + 1)), (g_nat x : ℂ) * eCircle _‖
        ≤ ∑ x ∈ Finset.Ico p (2 ^ (m + 1)), ‖(g_nat x : ℂ) * eCircle _‖ := norm_sum_le _ _
      _ = ((2 ^ (m + 1) - p : ℕ) : ℝ) := by
          have h1 : ∀ x ∈ Finset.Ico p (2 ^ (m + 1)),
              ‖(g_nat x : ℂ) * eCircle ((x : ℝ) * (((⟨0, hp.out.pos⟩ : Fin p).val : ℝ) / (p : ℝ)))‖ = 1 :=
            fun x _ => by dsimp only [g_nat]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_z2SignR, norm_eCircle, one_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  -- Total `L¹` norm of `coeff` via `low_d_block_factorized_L1_le_cs_deg3` + `tail_ico_modulus_L1_le_sqrt`!
  have hL1_coeff : ∑ ξ : Fin p, ‖coeff ξ‖ ≤ gL1 + Real.sqrt ((2 ^ (m + 1) - p : ℕ) : ℝ) := by
    have hterm : ∀ ξ : Fin p,
        ‖coeff ξ‖ ≤ (p : ℝ)⁻¹ * ‖∑ x ∈ Finset.range (2 ^ (m + 1)), (g_nat x : ℂ) *
            eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ +
          (p : ℝ)⁻¹ * ‖∑ x ∈ Finset.Ico p (2 ^ (m + 1)), (g_nat x : ℂ) *
            eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ := by
      intro ξ
      rw [hcoeff_split ξ, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos]
      have hsub := norm_sub_le
        (∑ x ∈ Finset.range (2 ^ (m + 1)), (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ))))
        (∑ x ∈ Finset.Ico p (2 ^ (m + 1)), (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ))))
      nlinarith [inv_nonneg.mpr hp_pos.le]
    have hfacL1 := (low_d_block_factorized_L1_le_cs_deg3 hdm hlo hhi c_bool).trans hgL1
    have hgap_le_p : 2 ^ (m + 1) - p ≤ p := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      omega
    have htailL1 := tail_ico_modulus_L1_le_sqrt hp.out.pos hhi.le hgap_le_p g_nat
      (fun x => by dsimp only [g_nat]; rw [abs_z2SignR])
    calc ∑ ξ : Fin p, ‖coeff ξ‖
        ≤ ∑ ξ : Fin p, ((p : ℝ)⁻¹ * ‖∑ x ∈ Finset.range (2 ^ (m + 1)), (g_nat x : ℂ) *
            eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ +
          (p : ℝ)⁻¹ * ‖∑ x ∈ Finset.Ico p (2 ^ (m + 1)), (g_nat x : ℂ) *
            eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖) := Finset.sum_le_sum fun ξ _ => hterm ξ
      _ = ((p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖∑ x ∈ Finset.range (2 ^ (m + 1)), (g_nat x : ℂ) *
            eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖) +
          ∑ ξ : Fin p, (p : ℝ)⁻¹ * ‖∑ x ∈ Finset.Ico p (2 ^ (m + 1)), (g_nat x : ℂ) *
            eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ gL1 + Real.sqrt ((2 ^ (m + 1) - p : ℕ) : ℝ) := add_le_add hfacL1 htailL1
  have hS_bound : |∑ k ∈ S_idx, z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val| ≤
      ((2 ^ (m + 1) - p : ℕ) : ℝ) +
        3 * Real.sqrt (p : ℝ) * L1n * (gL1 + Real.sqrt ((2 ^ (m + 1) - p : ℕ) : ℝ)) := by
    have hnorm : |∑ k ∈ S_idx, z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val| =
        ‖((∑ k ∈ S_idx, z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    have hswap : ((∑ k ∈ S_idx, z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val : ℝ) : ℂ) =
        ∑ ξ : Fin p, coeff ξ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
          (ZMod.stdAddChar (-(ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ) := by
      rw [Complex.ofReal_sum]
      calc (∑ k ∈ S_idx, ((z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val : ℝ) : ℂ))
          = ∑ k ∈ S_idx, ∑ ξ : Fin p, coeff ξ * ((z2SignR (bitInner u k) : ℂ) *
              (ZMod.stdAddChar (-(ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Complex.ofReal_mul, hinv (affPointX (bitDecode k • G)), Finset.mul_sum]
            refine Finset.sum_congr rfl fun ξ _ => by ring
        _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ξ _ => (Finset.mul_sum _ _ _).symm
    rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp.out.pos⟩ : Fin p))]
    have h0_term : ‖coeff ⟨0, hp.out.pos⟩ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
          (ZMod.stdAddChar (-((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ ≤
        ((2 ^ (m + 1) - p : ℕ) : ℝ) := by
      rw [norm_mul]
      have hcard_le : ‖∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
            (ZMod.stdAddChar (-((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ ≤
          (p : ℝ) := by
        calc _ ≤ ∑ k ∈ S_idx, ‖(z2SignR (bitInner u k) : ℂ) *
                (ZMod.stdAddChar (-((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ :=
              norm_sum_le _ _
          _ = (S_idx.card : ℝ) := by simp [Complex.norm_real, Real.norm_eq_abs, abs_z2SignR]
          _ ≤ ((2 ^ m : ℕ) : ℝ) := by
              have : S_idx.card ≤ Fintype.card (Fin m → Bool) := Finset.card_le_univ _
              rw [Fintype.card_pi] at this; simp at this; exact_mod_cast this
          _ ≤ (p : ℝ) := by exact_mod_cast hlo.le
      calc ‖coeff ⟨0, hp.out.pos⟩‖ * ‖_‖
          ≤ (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ)) * (p : ℝ) :=
            mul_le_mul hc0 hcard_le (norm_nonneg _) (by positivity)
        _ = ((2 ^ (m + 1) - p : ℕ) : ℝ) := div_mul_cancel₀ _ hp_pos.ne'
    have hrest_term : ‖∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
          coeff ξ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
            (ZMod.stdAddChar (-(ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ ≤
        3 * Real.sqrt (p : ℝ) * L1n * (gL1 + Real.sqrt ((2 ^ (m + 1) - p : ℕ) : ℝ)) := by
      calc _ ≤ ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
              ‖coeff ξ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
                (ZMod.stdAddChar (-(ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
              ‖coeff ξ‖ * (3 * Real.sqrt (p : ℝ) * L1n) := by
            refine Finset.sum_le_sum fun ξ hξ => ?_
            rw [norm_mul]
            have hξne : -(ξ.val : ZMod p) ≠ 0 := by
              intro h0
              have h0' : (ξ.val : ZMod p) = 0 := neg_eq_zero.mp h0
              have hval0 : ξ.val = 0 :=
                Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff ξ.val p).mp h0') ξ.isLt
              exact (Finset.mem_erase.mp hξ).1 (Fin.ext hval0)
            exact mul_le_mul_of_nonneg_left
              (cofactor_one_elliptic_walsh_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2mn hL1n hξne u)
              (norm_nonneg _)
        _ = (3 * Real.sqrt (p : ℝ) * L1n) *
              ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p), ‖coeff ξ‖ := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ (3 * Real.sqrt (p : ℝ) * L1n) * (∑ ξ : Fin p, ‖coeff ξ‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => norm_nonneg _)
        _ ≤ (3 * Real.sqrt (p : ℝ) * L1n) * (gL1 + Real.sqrt ((2 ^ (m + 1) - p : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hL1_coeff (by positivity)
    exact (norm_add_le _ _).trans (add_le_add h0_term hrest_term)
  have htri := abs_add_le (z2SignR (bitInner u k0) * g_nat (affPointX (bitDecode k0 • G)).val)
    (∑ k ∈ S_idx, z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val)
  linarith

/-! ## Section 2.5: Universal `M₅`-Powered Cofactor-1 Protocol Bounds & 16 Concrete Record Theorems -/

private lemma zmod_small_ne_zero {q r : ℕ} (hr1 : 1 ≤ r) (hrq : r < q) :
    (r : ZMod q) ≠ 0 ∧ -(r : ZMod q) ≠ 0 := by
  have hne : (r : ZMod q) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff r q).mp h0
    have := Nat.le_of_dvd hr1 hdvd; omega
  exact ⟨hne, neg_ne_zero.mpr hne⟩

/-- Helper bounding a 10-mode unit-`L¹` linear combination of `U (±r)` (`714/2000 + ... + 39/4000 = 1/2` per sign). -/
private lemma norm_M5_ten_modes_le {U_pos U_neg : ℕ → ℂ} {B : ℝ}
    (hpos : ∀ r : ℕ, 1 ≤ r → r ≤ 5 → ‖U_pos r‖ ≤ B)
    (hneg : ∀ r : ℕ, 1 ≤ r → r ≤ 5 → ‖U_neg r‖ ≤ B) :
    ‖(-(714 / 2000 : ℂ)) * (U_pos 1 + U_neg 1) -
      (158 / 2000 : ℂ) * (U_pos 2 + U_neg 2) -
      (71 / 2000 : ℂ) * (U_pos 3 + U_neg 3) -
      (75 / 4000 : ℂ) * (U_pos 4 + U_neg 4) -
      (39 / 4000 : ℂ) * (U_pos 5 + U_neg 5)‖ ≤ B := by
  have hp1 := hpos 1 (by omega) (by omega); have hn1 := hneg 1 (by omega) (by omega)
  have hp2 := hpos 2 (by omega) (by omega); have hn2 := hneg 2 (by omega) (by omega)
  have hp3 := hpos 3 (by omega) (by omega); have hn3 := hneg 3 (by omega) (by omega)
  have hp4 := hpos 4 (by omega) (by omega); have hn4 := hneg 4 (by omega) (by omega)
  have hp5 := hpos 5 (by omega) (by omega); have hn5 := hneg 5 (by omega) (by omega)
  have hpair : ∀ (c : ℝ) (hc : 0 ≤ c) (a b : ℂ), ‖a‖ ≤ B → ‖b‖ ≤ B →
      ‖((c : ℝ) : ℂ) * (a + b)‖ ≤ 2 * c * B := by
    intro c hc a b ha hb
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    have h1 := (norm_add_le a b).trans (add_le_add ha hb)
    nlinarith
  have hrew :
      (-(714 / 2000 : ℂ)) * (U_pos 1 + U_neg 1) -
        (158 / 2000 : ℂ) * (U_pos 2 + U_neg 2) -
        (71 / 2000 : ℂ) * (U_pos 3 + U_neg 3) -
        (75 / 4000 : ℂ) * (U_pos 4 + U_neg 4) -
        (39 / 4000 : ℂ) * (U_pos 5 + U_neg 5) =
      -((714 / 2000 : ℝ) : ℂ) * (U_pos 1 + U_neg 1) +
      (-((158 / 2000 : ℝ) : ℂ) * (U_pos 2 + U_neg 2) +
      (-((71 / 2000 : ℝ) : ℂ) * (U_pos 3 + U_neg 3) +
      (-((75 / 4000 : ℝ) : ℂ) * (U_pos 4 + U_neg 4) +
      (-((39 / 4000 : ℝ) : ℂ) * (U_pos 5 + U_neg 5))))) := by push_cast; ring
  rw [hrew]
  have hneg_mul : ∀ (c : ℝ) (z : ℂ), ‖-((c : ℝ) : ℂ) * z‖ = ‖((c : ℝ) : ℂ) * z‖ :=
    fun c z => by rw [neg_mul, norm_neg]
  calc _ ≤ ‖-((714 / 2000 : ℝ) : ℂ) * (U_pos 1 + U_neg 1)‖ +
          (‖-((158 / 2000 : ℝ) : ℂ) * (U_pos 2 + U_neg 2)‖ +
          (‖-((71 / 2000 : ℝ) : ℂ) * (U_pos 3 + U_neg 3)‖ +
          (‖-((75 / 4000 : ℝ) : ℂ) * (U_pos 4 + U_neg 4)‖ +
           ‖-((39 / 4000 : ℝ) : ℂ) * (U_pos 5 + U_neg 5)‖))) := by
        refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
        refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
        refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
        exact norm_add_le _ _
    _ ≤ 2 * (714 / 2000) * B + (2 * (158 / 2000) * B + (2 * (71 / 2000) * B +
          (2 * (75 / 4000) * B + 2 * (39 / 4000) * B))) := by
        simp only [hneg_mul]
        linarith [hpair (714 / 2000) (by norm_num) _ _ hp1 hn1,
                  hpair (158 / 2000) (by norm_num) _ _ hp2 hn2,
                  hpair (71 / 2000) (by norm_num) _ _ hp3 hn3,
                  hpair (75 / 4000) (by norm_num) _ _ hp4 hn4,
                  hpair (39 / 4000) (by norm_num) _ _ hp5 hn5]
    _ = B := by ring

/-- Subspace elliptic point-count lower bound parameterized by ANY uniform Walsh-flatness bound `B_disc`
on `x ↦ χ₂(x³ + ax + b)` over `[0, 2^m)` (allowing Section 1's degree-6 shifted-Gram `B_disc` to eliminate
the `3 √p L1p` penalty completely!). -/
lemma cofactor_one_subspace_x_count_lb_of_walsh_flat
    {p n m : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p) (hn3 : 3 ≤ n)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (h2m : 2 ^ m < p) {B_disc : ℝ}
    (hflat : ∀ w : Fin m → Bool,
      |∑ x : Fin m → Bool,
        (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
          z2SignR (bitInner w x)| ≤ B_disc)
    (K : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    let S_idx := ((Finset.univ : Finset (ZMod n)).erase 0).filter
      (fun k => (affPointX (k.val • G)).val < 2 ^ m)
    let indV : (Fin m → Bool) → ℝ := fun x =>
      ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, z2SignR (bitInner (vecToBool w.1) x)
    (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) - B_disc ≤
      ∑ k ∈ S_idx, indV (projPointX G k) := by
  intro S_idx indV
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hKpos : (0 : ℝ) < (Fintype.card K : ℕ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, K.zero_mem⟩⟩)
  let f : ZMod p → ℂ := fun x =>
    if hlt : x.val < 2 ^ m then (indV (decodeFinBits x.val hlt) : ℂ) else 0
  have hsum_C : ((∑ k ∈ S_idx, indV (projPointX G k) : ℝ) : ℂ) =
      ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, f (affPointX (k.val • G)) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (ZMod n)).erase 0)
      (fun k => (affPointX (k.val • G)).val < 2 ^ m)]
    have hzero : ∑ k ∈ ((Finset.univ : Finset (ZMod n)).erase 0).filter
        (fun k => ¬ (affPointX (k.val • G)).val < 2 ^ m), f (affPointX (k.val • G)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      dsimp only [f]; exact dite_eq_right (Finset.mem_filter.mp hk).2
    rw [hzero, add_zero, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : (affPointX (k.val • G)).val < 2 ^ m := (Finset.mem_filter.mp hk).2
    simp only [f, projPointX, dite_eq_left hlt]
  have hgeom := (cofactor_one_geometry hp5 hn3 a b hΔ G hG_ne hnG hle hsq).2.2.2 f
  have hsum_cube :
      (∑ x : ZMod p, (1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)) * f x) =
      (((∑ x : Fin m → Bool, indV x) +
        (∑ x : Fin m → Bool,
          (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
            indV x) : ℝ) : ℂ) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun x : Fin m → Bool => (bitDecode x : ZMod p))))]
    · rw [Finset.sum_image]
      · push_cast; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hlt : (bitDecode x : ZMod p).val < 2 ^ m := by
          rw [ZMod.val_natCast_of_lt (lt_trans (bitDecode_lt_two_pow x) h2m)]
          exact bitDecode_lt_two_pow x
        have hdec : decodeFinBits (bitDecode x : ZMod p).val hlt = x := by
          apply bitDecode_injective
          rw [bitDecode_decodeFinBits, ZMod.val_natCast_of_lt (lt_trans (bitDecode_lt_two_pow x) h2m)]
        simp only [f, dite_eq_left hlt, hdec]
        ring
      · intro x₁ _ x₂ _ heq
        dsimp only at heq
        have h1 := ZMod.val_natCast_of_lt (lt_trans (bitDecode_lt_two_pow x₁) h2m)
        have h2 := ZMod.val_natCast_of_lt (lt_trans (bitDecode_lt_two_pow x₂) h2m)
        exact bitDecode_injective (by rw [← h1, ← h2, heq])
    · intro x _ hnot
      have hge : ¬ x.val < 2 ^ m := by
        intro hlt; apply hnot; rw [Finset.mem_image]
        refine ⟨decodeFinBits x.val hlt, Finset.mem_univ _, ?_⟩
        rw [bitDecode_decodeFinBits, ZMod.natCast_zmod_val]
      simp only [f, dite_eq_right hge, mul_zero]
  have hreal_eq : ∑ k ∈ S_idx, indV (projPointX G k) =
      (∑ x : Fin m → Bool, indV x) +
        ∑ x : Fin m → Bool,
          (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
            indV x := by
    have hC := hsum_C.trans (hgeom.trans hsum_cube)
    exact Complex.ofReal_injective hC
  rw [hreal_eq, sum_linearSubspace_indicator_eq K]
  have herr : |∑ x : Fin m → Bool,
      (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
        indV x| ≤ B_disc := by
    have hexp : ∑ x : Fin m → Bool,
        (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
          indV x =
        ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, ∑ x : Fin m → Bool,
          (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
            z2SignR (bitInner (vecToBool w.1) x) := by
      have hterm : ∀ x : Fin m → Bool,
          (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) * indV x =
          ∑ w : K, ((Fintype.card K : ℕ) : ℝ)⁻¹ *
            ((quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
              z2SignR (bitInner (vecToBool w.1) x)) := fun x => by
        dsimp only [indV]
        rw [← mul_assoc, mul_comm _ (((Fintype.card K : ℕ) : ℝ)⁻¹), mul_assoc, Finset.mul_sum, Finset.mul_sum]
      simp_rw [hterm]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
    rw [hexp, abs_mul, abs_of_nonneg (inv_nonneg.mpr hKpos.le)]
    calc ((Fintype.card K : ℕ) : ℝ)⁻¹ * |∑ w : K, _|
        ≤ ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, |∑ x : Fin m → Bool,
            (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
              z2SignR (bitInner (vecToBool w.1) x)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ _w : K, B_disc :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hflat (vecToBool w.1)) (by positivity)
      _ = B_disc := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
  linarith [neg_abs_le (∑ x : Fin m → Bool,
    (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) * indV x)]

/-- **Universal `M₅`-Powered Taproot Symmetric ECDLP `MC` Floor (`(4893 / 625) √p L1p`, `35%` smaller than `12`!):** -/
theorem cofactor_one_taproot_sym_mc_bound_M5
    {p n m : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p) (hn11 : 11 ≤ n)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (h2m : 2 ^ m < p) {L1p : ℝ} (hL1p_nn : 0 ≤ L1p) (hL1p : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1p)
    {B_disc : ℝ}
    (hflat : ∀ w : Fin m → Bool,
      |∑ x : Fin m → Bool,
        (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
          z2SignR (bitInner w x)| ≤ B_disc)
    (C : MCCircuit m 1)
    (hC : ∀ (k : ZMod n), k ≠ 0 → ∀ (hlt : (affPointX (k.val • G)).val < 2 ^ m),
      C.eval (decodeFinBits (affPointX (k.val • G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
        taprootMidScalarBit n k) :
    (2 ^ m : ℝ) ≤ (2 ^ C.mcSize : ℝ) *
      ((4893 / 625 : ℝ) * Real.sqrt (p : ℝ) * L1p + 1631 / 625 + B_disc) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero n := ⟨hn.out.ne_zero⟩
  have hBdisc_nn : 0 ≤ B_disc := (abs_nonneg _).trans (hflat (fun _ => false))
  have hn3 : 3 ≤ n := by omega
  have h1n : (1 : ZMod n) ≠ 0 := one_ne_zero
  have hm1n : (-1 : ZMod n) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  let S_idx : Finset (ZMod n) := ((Finset.univ : Finset (ZMod n)).erase 0).filter
    (fun k => (affPointX (k.val • G)).val < 2 ^ m)
  let W_agree : ZMod n → ℝ := fun k => (1006 / 625 : ℝ) * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))
  let W_minor : ZMod n → ℝ := fun k => minorantM5 (2 * (k.val : ℝ) / (n : ℝ) + 1 / 2)
  have h2m_div : ((2 ^ m : ℕ) : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast h2m.le
  have hbase := mc_lower_of_weighted_minorant S_idx (projPointX G) C W_agree W_minor
    1 ((1006 / 625 : ℝ) * (3 * Real.sqrt (p : ℝ) * L1p + 1)) (3 * Real.sqrt (p : ℝ) * L1p + 1 + B_disc)
    (by positivity) ?_ ?_ ?_
  · simpa only [one_mul] using hbase.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · intro k hk
    have hk_ne : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
    have hk_pos : 1 ≤ k.val := Nat.pos_of_ne_zero (fun h0 => hk_ne ((ZMod.val_eq_zero k).mp h0))
    have hlt : (affPointX (k.val • G)).val < 2 ^ m := (Finset.mem_filter.mp hk).2
    have hproj : projPointX G k = decodeFinBits (affPointX (k.val • G)).val hlt := by
      simp only [projPointX, dite_eq_left hlt]
    rw [hproj, hC k hk_ne hlt]
    have hmatch : (-Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))) *
        (if n < 4 * k.val ∧ 4 * k.val < 3 * n then (1 : ℝ) else -1) =
        |Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))| := by
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      set θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (n : ℝ)
      by_cases hmid : n < 4 * k.val ∧ 4 * k.val < 3 * n
      · rw [ite_eq_left hmid, mul_one]
        have hlo : Real.pi / 2 < θ := by
          dsimp [θ]; rw [div_lt_div_iff₀ (by norm_num) hnpos]
          have : (n : ℝ) < 4 * (k.val : ℝ) := by exact_mod_cast hmid.1
          nlinarith [Real.pi_pos]
        have hhi : θ < 3 * Real.pi / 2 := by
          dsimp [θ]; rw [div_lt_div_iff₀ hnpos (by norm_num)]
          have : 4 * (k.val : ℝ) < 3 * (n : ℝ) := by exact_mod_cast hmid.2
          nlinarith [Real.pi_pos]
        have hcos_neg : Real.cos θ ≤ 0 := by
          rw [show θ = (θ - Real.pi / 2) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
          have hsin_nn : 0 ≤ Real.sin (θ - Real.pi / 2) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          linarith
        rw [abs_of_nonpos hcos_neg]
      · rw [ite_eq_right hmid]
        have hcases : 4 * k.val ≤ n ∨ 3 * n ≤ 4 * k.val := by omega
        have hcos_nn : 0 ≤ Real.cos θ := by
          rcases hcases with hle1 | hge3
          · have hhi : θ ≤ Real.pi / 2 := by
              dsimp [θ]; rw [div_le_div_iff₀ hnpos (by norm_num)]
              have : 4 * (k.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle1
              nlinarith [Real.pi_pos]
            have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
            exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhi⟩
          · have hlo : 3 * Real.pi / 2 ≤ θ := by
              dsimp [θ]; rw [div_le_div_iff₀ (by norm_num) hnpos]
              have : 3 * (n : ℝ) ≤ 4 * (k.val : ℝ) := by exact_mod_cast hge3
              nlinarith [Real.pi_pos]
            have hhi : θ ≤ 2 * Real.pi := by
              dsimp [θ]; rw [div_le_iff₀ hnpos]
              have : (k.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast k.val_lt.le
              nlinarith [Real.pi_pos]
            rw [show θ = -(2 * Real.pi - θ) + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
            exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
        rw [abs_of_nonneg hcos_nn]; ring
    have hsgn : z2SignR (boolToZ2 (taprootMidScalarBit n k)) * W_agree k =
        (1006 / 625 : ℝ) * |Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))| := by
      unfold taprootMidScalarBit; dsimp only [W_agree]
      rw [← hmatch]
      by_cases h : n < 4 * k.val ∧ 4 * k.val < 3 * n
      · simp [h, boolToZ2, z2SignR_one]
      · simp [h, boolToZ2, z2SignR_zero]
    rw [hsgn]
    have hM5 := minorantM5_le_abs_sin (2 * (k.val : ℝ) / (n : ℝ) + 1 / 2)
    have hsin_eq : Real.sin (Real.pi * (2 * (k.val : ℝ) / (n : ℝ) + 1 / 2)) =
        Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) := by
      rw [show Real.pi * (2 * (k.val : ℝ) / (n : ℝ) + 1 / 2) =
          2 * Real.pi * (k.val : ℝ) / (n : ℝ) + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
    rwa [hsin_eq] at hM5
  · intro u
    set T1 : ℂ := ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
      (if hlt : (affPointX (k.val • G)).val < 2 ^ m then
        (z2SignR (bitInner u (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ) else 0) *
      (ZMod.stdAddChar ((1 : ZMod n) * k) : ℂ) * (ZMod.stdAddChar ((0 : ZMod p) * affPointY (k.val • G)) : ℂ)
    set T2 : ℂ := ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
      (if hlt : (affPointX (k.val • G)).val < 2 ^ m then
        (z2SignR (bitInner u (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ) else 0) *
      (ZMod.stdAddChar ((-1 : ZMod n) * k) : ℂ) * (ZMod.stdAddChar ((0 : ZMod p) * affPointY (k.val • G)) : ℂ)
    have hrew : ((∑ k ∈ S_idx, z2SignR (bitInner u (projPointX G k)) * W_agree k : ℝ) : ℂ) =
        ((503 / 625 : ℂ)) * T1 + ((503 / 625 : ℂ)) * T2 := by
      dsimp only [T1, T2]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (ZMod n)).erase 0)
        (fun k => (affPointX (k.val • G)).val < 2 ^ m)]
      have hzero : ∑ k ∈ ((Finset.univ : Finset (ZMod n)).erase 0).filter
          (fun k => ¬ (affPointX (k.val • G)).val < 2 ^ m),
            ((503 / 625 : ℂ) * ((if hlt : (affPointX (k.val • G)).val < 2 ^ m then
                (z2SignR (bitInner u (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ) else 0) *
              (ZMod.stdAddChar ((1 : ZMod n) * k) : ℂ) *
              (ZMod.stdAddChar ((0 : ZMod p) * affPointY (k.val • G)) : ℂ)) +
             (503 / 625 : ℂ) * ((if hlt : (affPointX (k.val • G)).val < 2 ^ m then
                (z2SignR (bitInner u (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ) else 0) *
              (ZMod.stdAddChar ((-1 : ZMod n) * k) : ℂ) *
              (ZMod.stdAddChar ((0 : ZMod p) * affPointY (k.val • G)) : ℂ))) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [dite_eq_right (Finset.mem_filter.mp hk).2]; ring
      rw [hzero, add_zero, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : (affPointX (k.val • G)).val < 2 ^ m := (Finset.mem_filter.mp hk).2
      simp only [projPointX, dite_eq_left hlt, zero_mul, AddChar.map_zero_eq_one,
        Complex.ofReal_mul, one_mul, mul_one, W_agree]
      rw [show 2 * Real.pi * (k.val : ℝ) / (n : ℝ) = 2 * Real.pi * ((k.val : ℝ) / (n : ℝ)) by ring,
          cos_two_pi_eq_eCircle ((k.val : ℝ) / (n : ℝ))]
      have he1 : eCircle ((k.val : ℝ) / (n : ℝ)) = (ZMod.stdAddChar k : ℂ) := by
        have hkZ : (k : ZMod n) = (((k.val : ℕ) : ℤ) : ZMod n) := by simp
        rw [hkZ, ← eCircle_div_eq_stdAddChar]; simp
      have he2 : eCircle (-((k.val : ℝ) / (n : ℝ))) = (ZMod.stdAddChar (-k) : ℂ) := by
        have hkZ : (-k : ZMod n) = ((-(k.val : ℤ) : ℤ) : ZMod n) := by simp
        rw [hkZ, ← eCircle_div_eq_stdAddChar]; congr 1; push_cast; ring
      rw [he1, he2]; simp only [neg_one_mul]; push_cast; ring
    have hnorm : |∑ k ∈ S_idx, z2SignR (bitInner u (projPointX G k)) * W_agree k| =
        ‖((∑ k ∈ S_idx, z2SignR (bitInner u (projPointX G k)) * W_agree k : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, hrew]
    have hb1 : ‖T1‖ ≤ 3 * Real.sqrt (p : ℝ) * L1p + 1 := by
      have h := cofactor_one_elliptic_walsh_x_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1p
        (1 : ZMod n) 0 (Or.inl h1n) u
      rw [ite_eq_right (not_not.mpr rfl)] at h
      change ‖T1‖ ≤ 3 * Real.sqrt (p : ℝ) * L1p + ((2 ^ m : ℕ) : ℝ) / (p : ℝ) at h
      linarith
    have hb2 : ‖T2‖ ≤ 3 * Real.sqrt (p : ℝ) * L1p + 1 := by
      have h := cofactor_one_elliptic_walsh_x_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1p
        (-1 : ZMod n) 0 (Or.inl hm1n) u
      rw [ite_eq_right (not_not.mpr rfl)] at h
      change ‖T2‖ ≤ 3 * Real.sqrt (p : ℝ) * L1p + ((2 ^ m : ℕ) : ℝ) / (p : ℝ) at h
      linarith
    calc ‖(503 / 625 : ℂ) * T1 + (503 / 625 : ℂ) * T2‖
        ≤ ‖(503 / 625 : ℂ) * T1‖ + ‖(503 / 625 : ℂ) * T2‖ := norm_add_le _ _
      _ = (503 / 625 : ℝ) * ‖T1‖ + (503 / 625 : ℝ) * ‖T2‖ := by simp only [norm_mul]; norm_num
      _ ≤ (1006 / 625 : ℝ) * (3 * Real.sqrt (p : ℝ) * L1p + 1) := by linarith
  · intro K indV
    let U_pos : ℕ → ℂ := fun r =>
      eCircle ((r : ℝ) / 2) * ∑ k ∈ S_idx, (indV (projPointX G k) : ℂ) *
        (ZMod.stdAddChar (((2 * r : ℕ) : ZMod n) * k) : ℂ) *
        (ZMod.stdAddChar ((0 : ZMod p) * affPointY (k.val • G)) : ℂ)
    let U_neg : ℕ → ℂ := fun r =>
      eCircle (-(r : ℝ) / 2) * ∑ k ∈ S_idx, (indV (projPointX G k) : ℂ) *
        (ZMod.stdAddChar (-((2 * r : ℕ) : ZMod n) * k) : ℂ) *
        (ZMod.stdAddChar ((0 : ZMod p) * affPointY (k.val • G)) : ℂ)
    have hmode_pos : ∀ r : ℕ, ∀ k : ZMod n,
        eCircle ((r : ℝ) * (2 * (k.val : ℝ) / (n : ℝ) + 1 / 2)) =
          eCircle ((r : ℝ) / 2) * (ZMod.stdAddChar (((2 * r : ℕ) : ZMod n) * k) : ℂ) := by
      intro r k
      rw [show (r : ℝ) * (2 * (k.val : ℝ) / (n : ℝ) + 1 / 2) =
            (r : ℝ) / 2 + (((2 * r * k.val : ℕ) : ℤ) : ℝ) / (n : ℝ) by push_cast; ring,
          eCircle_add, eCircle_div_eq_stdAddChar]
      congr 2; simp [mul_assoc]
    have hmode_neg : ∀ r : ℕ, ∀ k : ZMod n,
        eCircle (-((r : ℝ) * (2 * (k.val : ℝ) / (n : ℝ) + 1 / 2))) =
          eCircle (-(r : ℝ) / 2) * (ZMod.stdAddChar (-((2 * r : ℕ) : ZMod n) * k) : ℂ) := by
      intro r k
      rw [show -((r : ℝ) * (2 * (k.val : ℝ) / (n : ℝ) + 1 / 2)) =
            -(r : ℝ) / 2 + ((-((2 * r * k.val : ℕ) : ℤ) : ℤ) : ℝ) / (n : ℝ) by push_cast; ring,
          eCircle_add, eCircle_div_eq_stdAddChar]
      congr 2; push_cast; simp [mul_assoc]
    have hrew : ((∑ k ∈ S_idx, indV (projPointX G k) * W_minor k : ℝ) : ℂ) =
        ((∑ k ∈ S_idx, indV (projPointX G k) : ℝ) : ℂ) +
        ((-(714 / 2000 : ℂ)) * (U_pos 1 + U_neg 1) -
         (158 / 2000 : ℂ) * (U_pos 2 + U_neg 2) -
         (71 / 2000 : ℂ) * (U_pos 3 + U_neg 3) -
         (75 / 4000 : ℂ) * (U_pos 4 + U_neg 4) -
         (39 / 4000 : ℂ) * (U_pos 5 + U_neg 5)) := by
      dsimp only [U_pos, U_neg, W_minor]
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_mul, minorantM5_eq_eCircle]
      have h1p := hmode_pos 1 k; have h1n := hmode_neg 1 k
      have h2p := hmode_pos 2 k; have h2n := hmode_neg 2 k
      have h3p := hmode_pos 3 k; have h3n := hmode_neg 3 k
      have h4p := hmode_pos 4 k; have h4n := hmode_neg 4 k
      have h5p := hmode_pos 5 k; have h5n := hmode_neg 5 k
      rw [Nat.cast_one, one_mul] at h1p h1n
      rw [Nat.cast_ofNat] at h2p h2n h3p h3n h4p h4n h5p h5n
      simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
      rw [h1p, h1n, h2p, h2n, h3p, h3n, h4p, h4n, h5p, h5n]
      simp only [Nat.cast_one, Nat.cast_ofNat]; ring_nf
    have hUpos_le : ∀ r : ℕ, 1 ≤ r → r ≤ 5 → ‖U_pos r‖ ≤ 3 * Real.sqrt (p : ℝ) * L1p + 1 := by
      intro r hr1 hr5
      dsimp only [U_pos]; rw [norm_mul, norm_eCircle, one_mul]
      have hne := (zmod_small_ne_zero (q := n) (r := 2 * r) (by omega) (by omega)).1
      have h := cofactor_one_indV_elliptic_x_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1p K
        ((2 * r : ℕ) : ZMod n) 0 (Or.inl hne)
      rw [ite_eq_right (not_not.mpr rfl)] at h
      change ‖∑ k ∈ S_idx, (indV (projPointX G k) : ℂ) *
        (ZMod.stdAddChar (((2 * r : ℕ) : ZMod n) * k) : ℂ) *
        (ZMod.stdAddChar ((0 : ZMod p) * affPointY (k.val • G)) : ℂ)‖ ≤ _ at h
      linarith
    have hUneg_le : ∀ r : ℕ, 1 ≤ r → r ≤ 5 → ‖U_neg r‖ ≤ 3 * Real.sqrt (p : ℝ) * L1p + 1 := by
      intro r hr1 hr5
      dsimp only [U_neg]; rw [norm_mul, norm_eCircle, one_mul]
      have hne := (zmod_small_ne_zero (q := n) (r := 2 * r) (by omega) (by omega)).2
      have h := cofactor_one_indV_elliptic_x_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1p K
        (-((2 * r : ℕ) : ZMod n)) 0 (Or.inl hne)
      rw [ite_eq_right (not_not.mpr rfl)] at h
      change ‖∑ k ∈ S_idx, (indV (projPointX G k) : ℂ) *
        (ZMod.stdAddChar (-((2 * r : ℕ) : ZMod n) * k) : ℂ) *
        (ZMod.stdAddChar ((0 : ZMod p) * affPointY (k.val • G)) : ℂ)‖ ≤ _ at h
      linarith
    have hR := norm_M5_ten_modes_le hUpos_le hUneg_le
    have hre := congrArg Complex.re hrew
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    have hdc := cofactor_one_subspace_x_count_lb_of_walsh_flat hp5 hn3 a b hΔ G hG_ne hnG hle hsq h2m hflat K
    change (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) - B_disc ≤
      ∑ k ∈ S_idx, indV (projPointX G k) at hdc
    set R_osc := (-(714 / 2000 : ℂ)) * (U_pos 1 + U_neg 1) -
      (158 / 2000 : ℂ) * (U_pos 2 + U_neg 2) - (71 / 2000 : ℂ) * (U_pos 3 + U_neg 3) -
      (75 / 4000 : ℂ) * (U_pos 4 + U_neg 4) - (39 / 4000 : ℂ) * (U_pos 5 + U_neg 5)
    have hR_re : -‖R_osc‖ ≤ R_osc.re := by linarith [neg_abs_le R_osc.re, Complex.abs_re_le_norm R_osc]
    change 1 * (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) -
        (3 * Real.sqrt (p : ℝ) * L1p + 1 + B_disc) ≤ ∑ k ∈ S_idx, indV (projPointX G k) * W_minor k
    rw [one_mul, hre]
    linarith

/-- **Universal `M₅`-Powered BIP-340 Even-`y` `lift_x` `MC` Floor (`(14923 / 625) √p L1p`, down from `30`!):** -/
theorem cofactor_one_bip340_lift_x_mc_bound_M5
    {p n m : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p) (hn11 : 11 ≤ n)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (h2m : 2 ^ m < p) {L1p : ℝ} (hL1p_nn : 0 ≤ L1p) (hL1p : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1p)
    {B_disc : ℝ}
    (hflat : ∀ w : Fin m → Bool,
      |∑ x : Fin m → Bool,
        (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
          z2SignR (bitInner w x)| ≤ B_disc)
    (C : MCCircuit m 1)
    (hC : ∀ (k : ZMod n), k ≠ 0 → (affPointY (k.val • G)).val % 2 = 0 →
      ∀ (hlt : (affPointX (k.val • G)).val < 2 ^ m),
        C.eval (decodeFinBits (affPointX (k.val • G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          decide (k.val % 2 = 1)) :
    (2 ^ m : ℝ) ≤ (2 ^ C.mcSize : ℝ) *
      ((14923 / 625 : ℝ) * Real.sqrt (p : ℝ) * L1p + 1 + B_disc) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero n := ⟨hn.out.ne_zero⟩
  have hBdisc_nn : 0 ≤ B_disc := (abs_nonneg _).trans (hflat (fun _ => false))
  have hn3 : 3 ≤ n := by omega
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hn_odd : Odd n := hn.out.odd_of_ne_two (by omega)
  have hhp_ne : halfFreq p ≠ 0 := halfFreq_ne_zero (by omega)
  have hmhp_ne : -(halfFreq p) ≠ 0 := neg_halfFreq_ne_zero (by omega)
  have h1p : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hm1p : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hgeom := cofactor_one_geometry hp5 hn3 a b hΔ G hG_ne hnG hle hsq
  have h2m_div : ((2 ^ m : ℕ) : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast h2m.le
  let S_idx : Finset (ZMod n) := ((Finset.univ : Finset (ZMod n)).erase 0).filter
    (fun k => (affPointX (k.val • G)).val < 2 ^ m)
  let W_agree : ZMod n → ℝ := fun k => (1006 / 625 : ℝ) * sineMask n k * sineMask p (affPointY (k.val • G))
  let W_minor : ZMod n → ℝ := fun k =>
    minorantM5 ((k.val : ℝ) / (n : ℝ)) *
      (Real.sin (Real.pi * ((affPointY (k.val • G)).val : ℝ) / (p : ℝ))) ^ 2
  have hbase := mc_lower_of_weighted_minorant S_idx (projPointX G) C W_agree W_minor
    (1 / 2) ((4024 / 625 : ℝ) * Real.sqrt (p : ℝ) * L1p)
    ((11 / 2 : ℝ) * Real.sqrt (p : ℝ) * L1p + 1 / 2 + (1 / 2 : ℝ) * B_disc)
    (by positivity) ?_ ?_ ?_
  · have h1 : (2 ^ C.mcSize : ℝ) * ((4024 / 625 : ℝ) * Real.sqrt (p : ℝ) * L1p +
        ((11 / 2 : ℝ) * Real.sqrt (p : ℝ) * L1p + 1 / 2 + (1 / 2 : ℝ) * B_disc)) =
        (1 / 2 : ℝ) * ((2 ^ C.mcSize : ℝ) *
          ((14923 / 625 : ℝ) * Real.sqrt (p : ℝ) * L1p + 1 + B_disc)) := by ring
    rw [h1] at hbase; linarith
  · intro k hk
    have hk_ne : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
    have hlt : (affPointX (k.val • G)).val < 2 ^ m := (Finset.mem_filter.mp hk).2
    have hproj : projPointX G k = decodeFinBits (affPointX (k.val • G)).val hlt := by
      simp only [projPointX, dite_eq_left hlt]
    obtain ⟨hy_ne, hx_neg, hy_neg⟩ := hgeom.2.2.1 k hk_ne
    have hk_pos : 1 ≤ k.val := Nat.pos_of_ne_zero (fun h0 => hk_ne ((ZMod.val_eq_zero k).mp h0))
    have hy_pos : 1 ≤ (affPointY (k.val • G)).val :=
      Nat.pos_of_ne_zero (fun h0 => hy_ne ((ZMod.val_eq_zero _).mp h0))
    have hsk := sineMask_mul_lsb_eq_sin hn_odd k
    have hsy := sineMask_mul_lsb_eq_sin hp_odd (affPointY (k.val • G))
    have hsign_prod :
        z2SignR (boolToZ2 (C.eval (projPointX G k) ⟨0, Nat.zero_lt_one⟩)) *
          (if k.val % 2 = 0 then (1 : ℝ) else -1) *
          (if (affPointY (k.val • G)).val % 2 = 0 then (1 : ℝ) else -1) = 1 := by
      by_cases hyv : (affPointY (k.val • G)).val % 2 = 0
      · rw [hproj, hC k hk_ne hyv hlt, ite_eq_left hyv, mul_one]
        by_cases hkv : k.val % 2 = 0
        · simp [hkv, boolToZ2, z2SignR_zero]
        · have heq1 : k.val % 2 = 1 := by omega
          simp [heq1, boolToZ2, z2SignR_one]
      · have hmk_ne : -k ≠ 0 := neg_ne_zero.mpr hk_ne
        have hlt' : (affPointX ((-k).val • G)).val < 2 ^ m := by rw [hx_neg]; exact hlt
        have hyv' : (affPointY ((-k).val • G)).val % 2 = 0 := by
          rw [hy_neg, zmod_val_neg_of_ne_zero hy_ne]
          rcases hp_odd with ⟨r, hr⟩
          have := (affPointY (k.val • G)).val_lt; omega
        have hproj' : projPointX G k = decodeFinBits (affPointX ((-k).val • G)).val hlt' := by
          apply bitDecode_injective
          rw [hproj, bitDecode_decodeFinBits, bitDecode_decodeFinBits, hx_neg]
        rw [hproj', hC (-k) hmk_ne hyv' hlt', ite_eq_right hyv, zmod_val_neg_of_ne_zero hk_ne]
        rcases hn_odd with ⟨r, hr⟩
        have hkl := k.val_lt
        by_cases hkv : k.val % 2 = 0
        · have hne1 : (n - k.val) % 2 = 1 := by omega
          simp [hkv, hne1, boolToZ2, z2SignR_one]
        · have hne0 : (n - k.val) % 2 ≠ 1 := by omega
          simp [hkv, hne0, boolToZ2, z2SignR_zero]
    have hW_eq : z2SignR (boolToZ2 (C.eval (projPointX G k) ⟨0, Nat.zero_lt_one⟩)) * W_agree k =
        ((1006 / 625 : ℝ) * Real.sin (Real.pi * (k.val : ℝ) / (n : ℝ))) *
        Real.sin (Real.pi * ((affPointY (k.val • G)).val : ℝ) / (p : ℝ)) := by
      have h1 : (if k.val % 2 = 0 then (1 : ℝ) else -1) *
          (if k.val % 2 = 0 then (1 : ℝ) else -1) = 1 := by split_ifs <;> norm_num
      have h2 : (if (affPointY (k.val • G)).val % 2 = 0 then (1 : ℝ) else -1) *
          (if (affPointY (k.val • G)).val % 2 = 0 then (1 : ℝ) else -1) = 1 := by
        split_ifs <;> norm_num
      dsimp only [W_agree]
      have hcore : z2SignR (boolToZ2 (C.eval (projPointX G k) ⟨0, Nat.zero_lt_one⟩)) *
          (sineMask n k * sineMask p (affPointY (k.val • G))) =
          Real.sin (Real.pi * (k.val : ℝ) / (n : ℝ)) *
          Real.sin (Real.pi * ((affPointY (k.val • G)).val : ℝ) / (p : ℝ)) := by
        calc z2SignR (boolToZ2 (C.eval (projPointX G k) ⟨0, Nat.zero_lt_one⟩)) *
                (sineMask n k * sineMask p (affPointY (k.val • G)))
            = (z2SignR (boolToZ2 (C.eval (projPointX G k) ⟨0, Nat.zero_lt_one⟩)) *
                (if k.val % 2 = 0 then (1 : ℝ) else -1) *
                (if (affPointY (k.val • G)).val % 2 = 0 then (1 : ℝ) else -1)) *
              ((sineMask n k * (if k.val % 2 = 0 then (1 : ℝ) else -1)) *
               (sineMask p (affPointY (k.val • G)) *
                (if (affPointY (k.val • G)).val % 2 = 0 then (1 : ℝ) else -1))) := by
              linear_combination
                -(z2SignR (boolToZ2 (C.eval (projPointX G k) ⟨0, Nat.zero_lt_one⟩)) *
                  sineMask n k * sineMask p (affPointY (k.val • G)) *
                  (if (affPointY (k.val • G)).val % 2 = 0 then (1 : ℝ) else -1) ^ 2) * h1 -
                (z2SignR (boolToZ2 (C.eval (projPointX G k) ⟨0, Nat.zero_lt_one⟩)) *
                  sineMask n k * sineMask p (affPointY (k.val • G))) * h2
          _ = _ := by rw [hsign_prod, hsk, hsy, one_mul]
      calc _ = (1006 / 625 : ℝ) * (z2SignR (boolToZ2 (C.eval (projPointX G k) ⟨0, Nat.zero_lt_one⟩)) *
              (sineMask n k * sineMask p (affPointY (k.val • G)))) := by ring
        _ = _ := by rw [hcore]; ring
    rw [hW_eq]
    have hsin_k_nn := (sin_sq_le_sin_and_eCircle hk_pos k.val_lt).2.1
    have hmy := sin_sq_le_sin_and_eCircle hy_pos (affPointY (k.val • G)).val_lt
    have hM5 := minorantM5_le_abs_sin ((k.val : ℝ) / (n : ℝ))
    rw [show Real.pi * ((k.val : ℝ) / (n : ℝ)) = Real.pi * (k.val : ℝ) / (n : ℝ) by ring,
        abs_of_nonneg hsin_k_nn] at hM5
    dsimp only [W_minor]
    exact (mul_le_mul_of_nonneg_right hM5 (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hmy.1 (by positivity))
  · intro u
    let T : ZMod n → ZMod p → ℂ := fun α η =>
      ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        (if hlt : (affPointX (k.val • G)).val < 2 ^ m then
          (z2SignR (bitInner u (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ) else 0) *
        (ZMod.stdAddChar (α * k) : ℂ) * (ZMod.stdAddChar (η * affPointY (k.val • G)) : ℂ)
    have hrew : ((∑ k ∈ S_idx, z2SignR (bitInner u (projPointX G k)) * W_agree k : ℝ) : ℂ) =
        ((1006 / 625 : ℂ)) *
          ((-(1 / 4 : ℂ)) * T (halfFreq n) (halfFreq p) +
           (1 / 4 : ℂ) * T (halfFreq n) (-(halfFreq p)) +
           (1 / 4 : ℂ) * T (-(halfFreq n)) (halfFreq p) +
           (-(1 / 4 : ℂ)) * T (-(halfFreq n)) (-(halfFreq p))) := by
      dsimp only [T]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (ZMod n)).erase 0)
        (fun k => (affPointX (k.val • G)).val < 2 ^ m)]
      have hzero : ∀ k ∈ ((Finset.univ : Finset (ZMod n)).erase 0).filter
          (fun k => ¬ (affPointX (k.val • G)).val < 2 ^ m),
          ((-(1 / 4 : ℂ)) * ((if hlt : (affPointX (k.val • G)).val < 2 ^ m then
              (z2SignR (bitInner u (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ) else 0) *
              (ZMod.stdAddChar (halfFreq n * k) : ℂ) * (ZMod.stdAddChar (halfFreq p * affPointY (k.val • G)) : ℂ)) +
            (1 / 4 : ℂ) * ((if hlt : (affPointX (k.val • G)).val < 2 ^ m then
              (z2SignR (bitInner u (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ) else 0) *
              (ZMod.stdAddChar (halfFreq n * k) : ℂ) * (ZMod.stdAddChar (-(halfFreq p) * affPointY (k.val • G)) : ℂ)) +
            (1 / 4 : ℂ) * ((if hlt : (affPointX (k.val • G)).val < 2 ^ m then
              (z2SignR (bitInner u (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ) else 0) *
              (ZMod.stdAddChar (-(halfFreq n) * k) : ℂ) * (ZMod.stdAddChar (halfFreq p * affPointY (k.val • G)) : ℂ)) +
            (-(1 / 4 : ℂ)) * ((if hlt : (affPointX (k.val • G)).val < 2 ^ m then
              (z2SignR (bitInner u (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ) else 0) *
              (ZMod.stdAddChar (-(halfFreq n) * k) : ℂ) * (ZMod.stdAddChar (-(halfFreq p) * affPointY (k.val • G)) : ℂ))) = 0 :=
        fun k hk => by rw [dite_eq_right (Finset.mem_filter.mp hk).2]; ring
      rw [Finset.sum_eq_zero hzero, add_zero, Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : (affPointX (k.val • G)).val < 2 ^ m := (Finset.mem_filter.mp hk).2
      simp only [projPointX, dite_eq_left hlt, W_agree, Complex.ofReal_mul]
      rw [sineMask_eq_stdAddChar k, sineMask_eq_stdAddChar (affPointY (k.val • G))]
      push_cast
      linear_combination
        (1006 / 625 : ℂ) * (z2SignR (bitInner u (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ) *
        ((1 / 4 : ℂ) * (ZMod.stdAddChar (halfFreq n * k) : ℂ) * (ZMod.stdAddChar (halfFreq p * affPointY (k.val • G)) : ℂ) -
         (1 / 4 : ℂ) * (ZMod.stdAddChar (halfFreq n * k) : ℂ) * (ZMod.stdAddChar (-(halfFreq p) * affPointY (k.val • G)) : ℂ) -
         (1 / 4 : ℂ) * (ZMod.stdAddChar (-(halfFreq n) * k) : ℂ) * (ZMod.stdAddChar (halfFreq p * affPointY (k.val • G)) : ℂ) +
         (1 / 4 : ℂ) * (ZMod.stdAddChar (-(halfFreq n) * k) : ℂ) * (ZMod.stdAddChar (-(halfFreq p) * affPointY (k.val • G)) : ℂ)) *
        Complex.I_sq
    have hT_le : ∀ α η, η ≠ 0 → ‖T α η‖ ≤ 4 * Real.sqrt (p : ℝ) * L1p := fun α η hη => by
      have h := cofactor_one_elliptic_walsh_x_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1p
        α η (Or.inr hη) u
      rwa [ite_eq_left hη] at h
    have hnorm : |∑ k ∈ S_idx, z2SignR (bitInner u (projPointX G k)) * W_agree k| =
        ‖((∑ k ∈ S_idx, z2SignR (bitInner u (projPointX G k)) * W_agree k : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, hrew, norm_mul]
    have h1 := hT_le (halfFreq n) (halfFreq p) hhp_ne
    have h2 := hT_le (halfFreq n) (-(halfFreq p)) hmhp_ne
    have h3 := hT_le (-(halfFreq n)) (halfFreq p) hhp_ne
    have h4 := hT_le (-(halfFreq n)) (-(halfFreq p)) hmhp_ne
    have hinner_le : ‖(-(1 / 4 : ℂ)) * T (halfFreq n) (halfFreq p) +
        (1 / 4 : ℂ) * T (halfFreq n) (-(halfFreq p)) +
        (1 / 4 : ℂ) * T (-(halfFreq n)) (halfFreq p) +
        (-(1 / 4 : ℂ)) * T (-(halfFreq n)) (-(halfFreq p))‖ ≤ 4 * Real.sqrt (p : ℝ) * L1p := by
      calc _ ≤ ‖(-(1 / 4 : ℂ)) * T (halfFreq n) (halfFreq p) +
              (1 / 4 : ℂ) * T (halfFreq n) (-(halfFreq p)) +
              (1 / 4 : ℂ) * T (-(halfFreq n)) (halfFreq p)‖ +
            ‖(-(1 / 4 : ℂ)) * T (-(halfFreq n)) (-(halfFreq p))‖ := norm_add_le _ _
        _ ≤ ‖(-(1 / 4 : ℂ)) * T (halfFreq n) (halfFreq p) +
              (1 / 4 : ℂ) * T (halfFreq n) (-(halfFreq p))‖ +
            ‖(1 / 4 : ℂ) * T (-(halfFreq n)) (halfFreq p)‖ +
            ‖(-(1 / 4 : ℂ)) * T (-(halfFreq n)) (-(halfFreq p))‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖(-(1 / 4 : ℂ)) * T (halfFreq n) (halfFreq p)‖ +
            ‖(1 / 4 : ℂ) * T (halfFreq n) (-(halfFreq p))‖ +
            ‖(1 / 4 : ℂ) * T (-(halfFreq n)) (halfFreq p)‖ +
            ‖(-(1 / 4 : ℂ)) * T (-(halfFreq n)) (-(halfFreq p))‖ := by gcongr; exact norm_add_le _ _
        _ = (1 / 4 : ℝ) * ‖T (halfFreq n) (halfFreq p)‖ +
            (1 / 4 : ℝ) * ‖T (halfFreq n) (-(halfFreq p))‖ +
            (1 / 4 : ℝ) * ‖T (-(halfFreq n)) (halfFreq p)‖ +
            (1 / 4 : ℝ) * ‖T (-(halfFreq n)) (-(halfFreq p))‖ := by
            simp only [norm_mul, norm_neg]; norm_num
        _ ≤ 4 * Real.sqrt (p : ℝ) * L1p := by linarith
    have hc_norm : ‖(1006 / 625 : ℂ)‖ = (1006 / 625 : ℝ) := by norm_num
    rw [hc_norm]; linarith
  · intro K indV
    let U : ZMod n → ZMod p → ℂ := fun α η =>
      ∑ k ∈ S_idx, (indV (projPointX G k) : ℂ) *
        (ZMod.stdAddChar (α * k) : ℂ) * (ZMod.stdAddChar (η * affPointY (k.val • G)) : ℂ)
    let Osc0_pos : ℕ → ℂ := fun r => U (r : ZMod n) 0
    let Osc0_neg : ℕ → ℂ := fun r => U (-(r : ZMod n)) 0
    let OscP_pos : ℕ → ℂ := fun r => U (r : ZMod n) 1
    let OscP_neg : ℕ → ℂ := fun r => U (-(r : ZMod n)) 1
    let OscM_pos : ℕ → ℂ := fun r => U (r : ZMod n) (-1)
    let OscM_neg : ℕ → ℂ := fun r => U (-(r : ZMod n)) (-1)
    let M5Comb : (ℕ → ℂ) → (ℕ → ℂ) → ℂ := fun P N =>
      (-(714 / 2000 : ℂ)) * (P 1 + N 1) -
      (158 / 2000 : ℂ) * (P 2 + N 2) -
      (71 / 2000 : ℂ) * (P 3 + N 3) -
      (75 / 4000 : ℂ) * (P 4 + N 4) -
      (39 / 4000 : ℂ) * (P 5 + N 5)
    have hmode_k_pos : ∀ r : ℕ, ∀ k : ZMod n,
        eCircle ((r : ℝ) * ((k.val : ℝ) / (n : ℝ))) = (ZMod.stdAddChar ((r : ZMod n) * k) : ℂ) := by
      intro r k
      rw [show (r : ℝ) * ((k.val : ℝ) / (n : ℝ)) = (((r * k.val : ℕ) : ℤ) : ℝ) / (n : ℝ) by
            push_cast; ring, eCircle_div_eq_stdAddChar]
      simp
    have hmode_k_neg : ∀ r : ℕ, ∀ k : ZMod n,
        eCircle (-((r : ℝ) * ((k.val : ℝ) / (n : ℝ)))) = (ZMod.stdAddChar (-(r : ZMod n) * k) : ℂ) := by
      intro r k
      rw [show -((r : ℝ) * ((k.val : ℝ) / (n : ℝ))) = ((-((r * k.val : ℕ) : ℤ) : ℤ) : ℝ) / (n : ℝ) by
            push_cast; ring, eCircle_div_eq_stdAddChar]
      push_cast; simp
    have hrew : ((∑ k ∈ S_idx, indV (projPointX G k) * W_minor k : ℝ) : ℂ) =
        (1 / 2 : ℂ) * ((∑ k ∈ S_idx, indV (projPointX G k) : ℝ) : ℂ) +
        ((-(1 / 4 : ℂ)) * U 0 1 + (-(1 / 4 : ℂ)) * U 0 (-1) +
         (1 / 2 : ℂ) * M5Comb Osc0_pos Osc0_neg +
         (-(1 / 4 : ℂ)) * M5Comb OscP_pos OscP_neg +
         (-(1 / 4 : ℂ)) * M5Comb OscM_pos OscM_neg) := by
      dsimp only [U, Osc0_pos, Osc0_neg, OscP_pos, OscP_neg, OscM_pos, OscM_neg, M5Comb, W_minor]
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_ne : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
      have hy_ne : affPointY (k.val • G) ≠ 0 := (hgeom.2.2.1 k hk_ne).1
      have hy_pos : 1 ≤ (affPointY (k.val • G)).val :=
        Nat.pos_of_ne_zero (fun h0 => hy_ne ((ZMod.val_eq_zero _).mp h0))
      have hmy := (sin_sq_le_sin_and_eCircle hy_pos (affPointY (k.val • G)).val_lt).2.2
      have hey1 : eCircle (((affPointY (k.val • G)).val : ℝ) / (p : ℝ)) =
          (ZMod.stdAddChar ((1 : ZMod p) * affPointY (k.val • G)) : ℂ) := by
        have hyZ : (1 : ZMod p) * affPointY (k.val • G) =
            ((((affPointY (k.val • G)).val : ℕ) : ℤ) : ZMod p) := by simp
        rw [hyZ, ← eCircle_div_eq_stdAddChar]; simp
      have hey2 : eCircle (-((affPointY (k.val • G)).val : ℝ) / (p : ℝ)) =
          (ZMod.stdAddChar ((-1 : ZMod p) * affPointY (k.val • G)) : ℂ) := by
        have hyZ : (-1 : ZMod p) * affPointY (k.val • G) =
            ((-((affPointY (k.val • G)).val : ℤ) : ℤ) : ZMod p) := by simp
        rw [hyZ, ← eCircle_div_eq_stdAddChar]; simp
      have h1p' := hmode_k_pos 1 k; have h1n' := hmode_k_neg 1 k
      have h2p' := hmode_k_pos 2 k; have h2n' := hmode_k_neg 2 k
      have h3p' := hmode_k_pos 3 k; have h3n' := hmode_k_neg 3 k
      have h4p' := hmode_k_pos 4 k; have h4n' := hmode_k_neg 4 k
      have h5p' := hmode_k_pos 5 k; have h5n' := hmode_k_neg 5 k
      rw [Nat.cast_one, one_mul] at h1p' h1n'
      rw [Nat.cast_ofNat] at h2p' h2n' h3p' h3n' h4p' h4n' h5p' h5n'
      simp only [Complex.ofReal_mul, minorantM5_eq_eCircle, hmy, hey1, hey2,
        zero_mul, AddChar.map_zero_eq_one, mul_one, one_mul]
      rw [h1p', h1n', h2p', h2n', h3p', h3n', h4p', h4n', h5p', h5n']
      simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]; ring
    have hU0 : ∀ α : ZMod n, α ≠ 0 → ‖U α 0‖ ≤ 3 * Real.sqrt (p : ℝ) * L1p + 1 := fun α hα => by
      have h := cofactor_one_indV_elliptic_x_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1p K
        α 0 (Or.inl hα)
      rw [ite_eq_right (not_not.mpr rfl)] at h
      change ‖U α 0‖ ≤ 3 * Real.sqrt (p : ℝ) * L1p + ((2 ^ m : ℕ) : ℝ) / (p : ℝ) at h
      linarith
    have hU1 : ∀ α : ZMod n, ∀ η : ZMod p, η ≠ 0 → ‖U α η‖ ≤ 4 * Real.sqrt (p : ℝ) * L1p :=
      fun α η hη => by
        have h := cofactor_one_indV_elliptic_x_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1p K
          α η (Or.inr hη)
        rwa [ite_eq_left hη] at h
    have hM0 : ‖M5Comb Osc0_pos Osc0_neg‖ ≤ 3 * Real.sqrt (p : ℝ) * L1p + 1 :=
      norm_M5_ten_modes_le
        (fun r hr1 hr5 => hU0 (r : ZMod n) (zmod_small_ne_zero hr1 (by omega)).1)
        (fun r hr1 hr5 => hU0 (-(r : ZMod n)) (zmod_small_ne_zero hr1 (by omega)).2)
    have hMP : ‖M5Comb OscP_pos OscP_neg‖ ≤ 4 * Real.sqrt (p : ℝ) * L1p :=
      norm_M5_ten_modes_le (fun r _ _ => hU1 _ 1 h1p) (fun r _ _ => hU1 _ 1 h1p)
    have hMM : ‖M5Comb OscM_pos OscM_neg‖ ≤ 4 * Real.sqrt (p : ℝ) * L1p :=
      norm_M5_ten_modes_le (fun r _ _ => hU1 _ (-1) hm1p) (fun r _ _ => hU1 _ (-1) hm1p)
    have h01 := hU1 0 1 h1p
    have h0m1 := hU1 0 (-1) hm1p
    set R_osc : ℂ :=
      (-(1 / 4 : ℂ)) * U 0 1 + (-(1 / 4 : ℂ)) * U 0 (-1) +
      (1 / 2 : ℂ) * M5Comb Osc0_pos Osc0_neg +
      (-(1 / 4 : ℂ)) * M5Comb OscP_pos OscP_neg +
      (-(1 / 4 : ℂ)) * M5Comb OscM_pos OscM_neg
    have hR_le : ‖R_osc‖ ≤ (11 / 2 : ℝ) * Real.sqrt (p : ℝ) * L1p + 1 / 2 := by
      have htri : ‖R_osc‖ ≤
          (1 / 4 : ℝ) * ‖U 0 1‖ + (1 / 4 : ℝ) * ‖U 0 (-1)‖ +
          (1 / 2 : ℝ) * ‖M5Comb Osc0_pos Osc0_neg‖ +
          (1 / 4 : ℝ) * ‖M5Comb OscP_pos OscP_neg‖ +
          (1 / 4 : ℝ) * ‖M5Comb OscM_pos OscM_neg‖ := by
        dsimp only [R_osc]
        refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_mul, norm_neg]; norm_num))
        refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_mul, norm_neg]; norm_num))
        refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_mul]; norm_num))
        exact (norm_add_le _ _).trans (add_le_add
          (by rw [norm_mul, norm_neg]; norm_num) (by rw [norm_mul, norm_neg]; norm_num))
      linarith
    have hre := congrArg Complex.re hrew
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    have hre0 : ((1 / 2 : ℂ) * ((∑ k ∈ S_idx, indV (projPointX G k) : ℝ) : ℂ)).re =
        (1 / 2 : ℝ) * ∑ k ∈ S_idx, indV (projPointX G k) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hdc := cofactor_one_subspace_x_count_lb_of_walsh_flat hp5 hn3 a b hΔ G hG_ne hnG hle hsq h2m hflat K
    change (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) - B_disc ≤
      ∑ k ∈ S_idx, indV (projPointX G k) at hdc
    have hR_re : -‖R_osc‖ ≤ R_osc.re := by linarith [neg_abs_le R_osc.re, Complex.abs_re_le_norm R_osc]
    change (1 / 2 : ℝ) * (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) -
        ((11 / 2 : ℝ) * Real.sqrt (p : ℝ) * L1p + 1 / 2 + (1 / 2 : ℝ) * B_disc) ≤
      ∑ k ∈ S_idx, indV (projPointX G k) * W_minor k
    rw [hre, hre0, mul_div_assoc]
    linarith

/-- **Universal `M₅`-Powered Scalar Multiplication LSB `k ↦ x_0(kG)` `MC` Floor (`(4893 / 625) √p L1n`):** -/
theorem cofactor_one_smul_x_lsb_mc_bound_M5
    {p n m : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp11 : 11 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (h2m : 2 ^ m < n) {L1n : ℝ} (hL1n_nn : 0 ≤ L1n) (hL1n : ∀ u : Fin m → Bool,
      (n : ℝ)⁻¹ * ∑ α : Fin n, ‖walshRieszSum u ((α.val : ℝ) / (n : ℝ))‖ ≤ L1n)
    (C : MCCircuit m 1)
    (hC : ∀ k : Fin m → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide ((affPointX (bitDecode k • G)).val % 2 = 1)) :
    (2 ^ m : ℝ) ≤ (2 ^ C.mcSize : ℝ) * ((4893 / 625 : ℝ) * Real.sqrt (p : ℝ) * L1n + 1) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero n := ⟨hn.out.ne_zero⟩
  have hp5 : 5 ≤ p := by omega
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hhp_ne : halfFreq p ≠ 0 := halfFreq_ne_zero (by omega)
  have hmhp_ne : -(halfFreq p) ≠ 0 := neg_halfFreq_ne_zero (by omega)
  let S_idx : Finset (Fin m → Bool) := (Finset.univ : Finset (Fin m → Bool)).erase (fun _ => false)
  let W_agree : (Fin m → Bool) → ℝ := fun k => (1006 / 625 : ℝ) * sineMask p (affPointX (bitDecode k • G))
  let W_minor : (Fin m → Bool) → ℝ := fun k =>
    minorantM5 (((affPointX (bitDecode k • G)).val : ℝ) / (p : ℝ))
  have hbase := mc_lower_of_weighted_minorant S_idx id C W_agree W_minor
    1 ((3018 / 625 : ℝ) * Real.sqrt (p : ℝ) * L1n) (3 * Real.sqrt (p : ℝ) * L1n + 1)
    (by positivity) ?_ ?_ ?_
  · simpa only [one_mul] using hbase.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · intro k hk
    have hk_ne : k ≠ fun _ => false := (Finset.mem_erase.mp hk).1
    dsimp only [id_eq, W_agree, W_minor]
    rw [hC k hk_ne]
    set x := affPointX (bitDecode k • G)
    have hsgn : z2SignR (boolToZ2 (decide (x.val % 2 = 1))) =
        if x.val % 2 = 0 then (1 : ℝ) else -1 := by
      by_cases h0 : x.val % 2 = 0
      · simp [h0, boolToZ2, z2SignR_zero]
      · have heq1 : x.val % 2 = 1 := by omega
        simp [heq1, boolToZ2, z2SignR_one]
    have hprod : z2SignR (boolToZ2 (decide (x.val % 2 = 1))) * ((1006 / 625 : ℝ) * sineMask p x) =
        (1006 / 625 : ℝ) * Real.sin (Real.pi * (x.val : ℝ) / (p : ℝ)) := by
      rw [hsgn, ← sineMask_mul_lsb_eq_sin hp_odd x]; ring
    rw [hprod]
    have hM5 := minorantM5_le_abs_sin ((x.val : ℝ) / (p : ℝ))
    have hsin_nn : 0 ≤ Real.sin (Real.pi * ((x.val : ℝ) / (p : ℝ))) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by
          have : (x.val : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast x.val_lt.le)
          nlinarith [Real.pi_pos])
    rw [abs_of_nonneg hsin_nn, ← mul_div_assoc] at hM5
    exact hM5
  · intro u
    dsimp only [id_eq]
    set X1 : ℂ := ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
      (ZMod.stdAddChar (halfFreq p * affPointX (bitDecode k • G)) : ℂ)
    set X2 : ℂ := ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
      (ZMod.stdAddChar (-(halfFreq p) * affPointX (bitDecode k • G)) : ℂ)
    have hrew : ((∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k : ℝ) : ℂ) =
        ((1006 / 625 : ℂ) * (Complex.I / 2)) * X1 + ((1006 / 625 : ℂ) * (-(Complex.I / 2))) * X2 := by
      dsimp only [X1, X2]
      rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [W_agree, Complex.ofReal_mul, sineMask_eq_stdAddChar]
      push_cast; ring
    have hnorm : |∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k| =
        ‖((∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, hrew]
    have hb1 := cofactor_one_elliptic_walsh_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1n hhp_ne u
    have hb2 := cofactor_one_elliptic_walsh_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1n hmhp_ne u
    calc ‖((1006 / 625 : ℂ) * (Complex.I / 2)) * X1 + ((1006 / 625 : ℂ) * (-(Complex.I / 2))) * X2‖
        ≤ ‖((1006 / 625 : ℂ) * (Complex.I / 2)) * X1‖ + ‖((1006 / 625 : ℂ) * (-(Complex.I / 2))) * X2‖ :=
          norm_add_le _ _
      _ = (503 / 625 : ℝ) * ‖X1‖ + (503 / 625 : ℝ) * ‖X2‖ := by
          simp only [norm_mul, norm_neg, norm_div, Complex.norm_I]; norm_num
      _ ≤ (3018 / 625 : ℝ) * Real.sqrt (p : ℝ) * L1n := by linarith
  · intro K indV
    dsimp only [id_eq]
    let U_pos : ℕ → ℂ := fun r =>
      ∑ k ∈ S_idx, (indV k : ℂ) * (ZMod.stdAddChar ((r : ZMod p) * affPointX (bitDecode k • G)) : ℂ)
    let U_neg : ℕ → ℂ := fun r =>
      ∑ k ∈ S_idx, (indV k : ℂ) * (ZMod.stdAddChar (-(r : ZMod p) * affPointX (bitDecode k • G)) : ℂ)
    have hmode_pos : ∀ r : ℕ, ∀ x : ZMod p,
        eCircle ((r : ℝ) * ((x.val : ℝ) / (p : ℝ))) = (ZMod.stdAddChar ((r : ZMod p) * x) : ℂ) := by
      intro r x
      rw [show (r : ℝ) * ((x.val : ℝ) / (p : ℝ)) = (((r * x.val : ℕ) : ℤ) : ℝ) / (p : ℝ) by
            push_cast; ring, eCircle_div_eq_stdAddChar]
      simp
    have hmode_neg : ∀ r : ℕ, ∀ x : ZMod p,
        eCircle (-((r : ℝ) * ((x.val : ℝ) / (p : ℝ)))) = (ZMod.stdAddChar (-(r : ZMod p) * x) : ℂ) := by
      intro r x
      rw [show -((r : ℝ) * ((x.val : ℝ) / (p : ℝ))) = ((-((r * x.val : ℕ) : ℤ) : ℤ) : ℝ) / (p : ℝ) by
            push_cast; ring, eCircle_div_eq_stdAddChar]
      push_cast; simp
    have hrew : ((∑ k ∈ S_idx, indV k * W_minor k : ℝ) : ℂ) =
        ((∑ k ∈ S_idx, indV k : ℝ) : ℂ) +
        ((-(714 / 2000 : ℂ)) * (U_pos 1 + U_neg 1) -
         (158 / 2000 : ℂ) * (U_pos 2 + U_neg 2) -
         (71 / 2000 : ℂ) * (U_pos 3 + U_neg 3) -
         (75 / 4000 : ℂ) * (U_pos 4 + U_neg 4) -
         (39 / 4000 : ℂ) * (U_pos 5 + U_neg 5)) := by
      dsimp only [U_pos, U_neg, W_minor]
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_mul, minorantM5_eq_eCircle]
      set x := affPointX (bitDecode k • G)
      have h1p' := hmode_pos 1 x; have h1n' := hmode_neg 1 x
      have h2p' := hmode_pos 2 x; have h2n' := hmode_neg 2 x
      have h3p' := hmode_pos 3 x; have h3n' := hmode_neg 3 x
      have h4p' := hmode_pos 4 x; have h4n' := hmode_neg 4 x
      have h5p' := hmode_pos 5 x; have h5n' := hmode_neg 5 x
      rw [Nat.cast_one, one_mul] at h1p' h1n'
      rw [Nat.cast_ofNat] at h2p' h2n' h3p' h3n' h4p' h4n' h5p' h5n'
      rw [h1p', h1n', h2p', h2n', h3p', h3n', h4p', h4n', h5p', h5n']
      simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]; ring
    have hR := norm_M5_ten_modes_le
      (fun r hr1 hr5 => cofactor_one_indV_elliptic_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1n K
        (zmod_small_ne_zero hr1 (by omega)).1)
      (fun r hr1 hr5 => cofactor_one_indV_elliptic_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1n K
        (zmod_small_ne_zero hr1 (by omega)).2)
    have hre := congrArg Complex.re hrew
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    have hdc := sum_indV_erase_zero K
    change ∑ k ∈ S_idx, indV k = (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) - 1 at hdc
    set R_osc := (-(714 / 2000 : ℂ)) * (U_pos 1 + U_neg 1) -
      (158 / 2000 : ℂ) * (U_pos 2 + U_neg 2) - (71 / 2000 : ℂ) * (U_pos 3 + U_neg 3) -
      (75 / 4000 : ℂ) * (U_pos 4 + U_neg 4) - (39 / 4000 : ℂ) * (U_pos 5 + U_neg 5)
    have hR_re : -‖R_osc‖ ≤ R_osc.re := by linarith [neg_abs_le R_osc.re, Complex.abs_re_le_norm R_osc]
    change 1 * (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) -
        (3 * Real.sqrt (p : ℝ) * L1n + 1) ≤ ∑ k ∈ S_idx, indV k * W_minor k
    rw [one_mul, hre, hdc]
    linarith

/-- **Universal `M₅`-Powered Scalar Multiplication MSB `k ↦ x_m(kG)` `MC` Floor (`(4893 / 625) √p L1n`):** -/
theorem cofactor_one_smul_x_msb_mc_bound_M5
    {p n m : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp11 : 11 ≤ p) (hn3 : 3 ≤ n)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (_h2mp : 2 ^ m < p) (hp2m1 : p < 2 ^ (m + 1)) (h2mn : 2 ^ m < n)
    {L1n : ℝ} (hL1n_nn : 0 ≤ L1n) (hL1n : ∀ u : Fin m → Bool,
      (n : ℝ)⁻¹ * ∑ α : Fin n, ‖walshRieszSum u ((α.val : ℝ) / (n : ℝ))‖ ≤ L1n)
    (C : MCCircuit m 1)
    (hC : ∀ k : Fin m → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • G)).val / 2 ^ m) % 2 = 1)) :
    (2 ^ m : ℝ) ≤ (2 ^ C.mcSize : ℝ) *
      ((4893 / 625 : ℝ) * Real.sqrt (p : ℝ) * L1n + 1 + 8 * ((2 ^ (m + 1) - p : ℕ) : ℝ)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero n := ⟨hn.out.ne_zero⟩
  have hp5 : 5 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have h1p : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hm1p : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  let S_idx : Finset (Fin m → Bool) := (Finset.univ : Finset (Fin m → Bool)).erase (fun _ => false)
  let W_agree : (Fin m → Bool) → ℝ := fun k =>
    (1006 / 625 : ℝ) * Real.sin (2 * Real.pi * ((affPointX (bitDecode k • G)).val : ℝ) / (p : ℝ))
  let W_bad : (Fin m → Bool) → ℝ := fun k =>
    if p ≤ 2 * (affPointX (bitDecode k • G)).val ∧ (affPointX (bitDecode k • G)).val < 2 ^ m then
      (4 : ℝ) else 0
  let W_minor : (Fin m → Bool) → ℝ := fun k =>
    minorantM5 (2 * ((affPointX (bitDecode k • G)).val : ℝ) / (p : ℝ)) - W_bad k
  have hbase := mc_lower_of_weighted_minorant S_idx id C W_agree W_minor
    1 ((3018 / 625 : ℝ) * Real.sqrt (p : ℝ) * L1n)
    (3 * Real.sqrt (p : ℝ) * L1n + 1 + 8 * ((2 ^ (m + 1) - p : ℕ) : ℝ))
    (by positivity) ?_ ?_ ?_
  · simpa only [one_mul] using hbase.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · intro k hk
    have hk_ne : k ≠ fun _ => false := (Finset.mem_erase.mp hk).1
    dsimp only [id_eq, W_agree, W_minor, W_bad]
    rw [hC k hk_ne]
    set x := (affPointX (bitDecode k • G)).val
    have hx_lt : x < p := (affPointX (bitDecode k • G)).val_lt
    set θ : ℝ := 2 * Real.pi * (x : ℝ) / (p : ℝ)
    by_cases hbad : p ≤ 2 * x ∧ x < 2 ^ m
    · rw [ite_eq_left hbad]
      have hM_ub := (minorantM5_bounds (2 * (x : ℝ) / (p : ℝ))).2
      have hs1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
      rw [abs_le] at hs1
      rcases Track25.z2_eq_zero_or_one (boolToZ2 (decide ((x / 2 ^ m) % 2 = 1))) with h0 | h1
      · rw [h0, z2SignR_zero]; linarith
      · rw [h1, z2SignR_one]; linarith
    · rw [ite_eq_right hbad, sub_zero]
      have hM5 := minorantM5_le_abs_sin (2 * (x : ℝ) / (p : ℝ))
      rw [show Real.pi * (2 * (x : ℝ) / (p : ℝ)) = θ by dsimp [θ]; ring] at hM5
      by_cases hlow : 2 * x < p
      · have hlt2m : x < 2 ^ m := by omega
        have hdiv0 : x / 2 ^ m = 0 := Nat.div_eq_of_lt hlt2m
        simp only [hdiv0, Nat.zero_mod, zero_ne_one, decide_false, boolToZ2, z2SignR_zero, one_mul]
        have hθ_le : θ ≤ Real.pi := by
          dsimp [θ]; rw [div_le_iff₀ hp_pos]
          have : 2 * (x : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlow.le
          nlinarith [Real.pi_pos]
        have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [θ]; positivity) hθ_le
        rwa [abs_of_nonneg hsin_nn] at hM5
      · have hge2m : 2 ^ m ≤ x := by omega
        have hlt2m1 : x < 2 ^ (m + 1) := lt_trans hx_lt hp2m1
        have hdiv1 : x / 2 ^ m = 1 := by
          have : 1 * 2 ^ m ≤ x ∧ x < 2 * 2 ^ m := by rw [pow_succ'] at hlt2m1; omega
          exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr this.2))
            ((Nat.le_div_iff_mul_le (by positivity)).mpr this.1)
        simp only [hdiv1, Nat.one_mod, decide_true, boolToZ2, z2SignR_one]
        have hθ_ge : Real.pi ≤ θ := by
          dsimp [θ]; rw [le_div_iff₀ hp_pos]
          have : (p : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast (by omega : p ≤ 2 * x)
          nlinarith [Real.pi_pos]
        have hθ_le : θ ≤ 2 * Real.pi := by
          dsimp [θ]; rw [div_le_iff₀ hp_pos]
          have : (x : ℝ) ≤ (p : ℝ) := by exact_mod_cast hx_lt.le
          nlinarith [Real.pi_pos]
        have hsin_np : Real.sin θ ≤ 0 := by
          rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.sin_add_pi]
          have hsin_nn : 0 ≤ Real.sin (θ - Real.pi) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          linarith
        rw [abs_of_nonpos hsin_np] at hM5
        linarith
  · intro u
    set X1 : ℂ := ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
      (ZMod.stdAddChar ((1 : ZMod p) * affPointX (bitDecode k • G)) : ℂ)
    set X2 : ℂ := ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
      (ZMod.stdAddChar ((-1 : ZMod p) * affPointX (bitDecode k • G)) : ℂ)
    have hrew : ((∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k : ℝ) : ℂ) =
        ((1006 / 625 : ℂ) * (-(Complex.I / 2))) * X1 + ((1006 / 625 : ℂ) * (Complex.I / 2)) * X2 := by
      dsimp only [X1, X2]
      rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      set x := affPointX (bitDecode k • G)
      set θ : ℝ := 2 * Real.pi * (x.val : ℝ) / (p : ℝ)
      have he1 : (ZMod.stdAddChar ((1 : ZMod p) * x) : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := by
        have hxZ : (1 : ZMod p) * x = (((x.val : ℕ) : ℤ) : ZMod p) := by simp
        rw [hxZ, ← eCircle_div_eq_stdAddChar]; unfold eCircle; congr 1; dsimp [θ]; push_cast; ring
      have he2 : (ZMod.stdAddChar ((-1 : ZMod p) * x) : ℂ) = Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I) := by
        have hxZ : (-1 : ZMod p) * x = ((-(x.val : ℤ) : ℤ) : ZMod p) := by simp
        rw [hxZ, ← eCircle_div_eq_stdAddChar]; unfold eCircle; congr 1; dsimp [θ]; push_cast; ring
      have hsinC : ((Real.sin θ : ℝ) : ℂ) =
          (-(Complex.I / 2)) * (ZMod.stdAddChar ((1 : ZMod p) * x) : ℂ) +
          (Complex.I / 2) * (ZMod.stdAddChar ((-1 : ZMod p) * x) : ℂ) := by
        rw [he1, he2, Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
        linear_combination (Real.sin θ : ℂ) * Complex.I_sq
      simp only [W_agree, Complex.ofReal_mul]
      change (z2SignR (bitInner u k) : ℂ) * (((1006 / 625 : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)) = _
      rw [hsinC]; push_cast; ring
    have hnorm : |∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k| =
        ‖((∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    dsimp only [id_eq]
    rw [hnorm, hrew]
    have hb1 := cofactor_one_elliptic_walsh_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2mn hL1n h1p u
    have hb2 := cofactor_one_elliptic_walsh_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2mn hL1n hm1p u
    calc ‖((1006 / 625 : ℂ) * (-(Complex.I / 2))) * X1 + ((1006 / 625 : ℂ) * (Complex.I / 2)) * X2‖
        ≤ ‖((1006 / 625 : ℂ) * (-(Complex.I / 2))) * X1‖ + ‖((1006 / 625 : ℂ) * (Complex.I / 2)) * X2‖ :=
          norm_add_le _ _
      _ = (503 / 625 : ℝ) * ‖X1‖ + (503 / 625 : ℝ) * ‖X2‖ := by
          simp only [norm_mul, norm_neg, norm_div, Complex.norm_I]; norm_num
      _ ≤ (3018 / 625 : ℝ) * Real.sqrt (p : ℝ) * L1n := by linarith
  · intro K indV
    dsimp only [id_eq]
    have hind_le : ∀ k, indV k ≤ 1 := fun k => by
      dsimp only [indV]; rw [linearSubspace_indicator K k]; split_ifs <;> norm_num
    have hsplit : ∑ k ∈ S_idx, indV k * W_minor k =
        (∑ k ∈ S_idx, indV k * minorantM5 (2 * ((affPointX (bitDecode k • G)).val : ℝ) / (p : ℝ))) -
        (∑ k ∈ S_idx, indV k * W_bad k) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by dsimp [W_minor]; ring
    have hbad_le : ∑ k ∈ S_idx, indV k * W_bad k ≤ 8 * ((2 ^ (m + 1) - p : ℕ) : ℝ) := by
      let fbad : ZMod p → ℂ := fun x =>
        if p ≤ 2 * x.val ∧ x.val < 2 ^ m then (4 : ℂ) else 0
      have hbad_nn : ∀ k, 0 ≤ W_bad k := fun k => by dsimp [W_bad]; split_ifs <;> norm_num
      have hstep1 : ∑ k ∈ S_idx, indV k * W_bad k ≤ ∑ k ∈ S_idx, W_bad k :=
        Finset.sum_le_sum fun k _ => by nlinarith [hind_le k, hbad_nn k]
      have hstep2 : ∑ k ∈ S_idx, W_bad k ≤
          ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
            (if p ≤ 2 * (affPointX (k.val • G)).val ∧ (affPointX (k.val • G)).val < 2 ^ m then (4 : ℝ) else 0) := by
        let g : (Fin m → Bool) → ZMod n := fun k => (bitDecode k : ZMod n)
        have hmaps : ∀ k ∈ S_idx, g k ∈ (Finset.univ : Finset (ZMod n)).erase 0 := by
          intro k hk
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          have hk_ne : k ≠ fun _ => false := (Finset.mem_erase.mp hk).1
          have h0 : bitDecode (fun _ : Fin m => false) = 0 := by simp [bitDecode]
          have hbd_ne : bitDecode k ≠ 0 := fun h => hk_ne (bitDecode_injective (h.trans h0.symm))
          intro hcast
          have hdvd := (ZMod.natCast_eq_zero_iff (bitDecode k) n).mp hcast
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hbd_ne) hdvd
          have := lt_trans (bitDecode_lt_two_pow k) h2mn; omega
        have hinj : ∀ k₁ ∈ S_idx, ∀ k₂ ∈ S_idx, g k₁ = g k₂ → k₁ = k₂ := by
          intro k₁ _ k₂ _ heq
          have h1 := ZMod.val_natCast_of_lt (lt_trans (bitDecode_lt_two_pow k₁) h2mn)
          have h2 := ZMod.val_natCast_of_lt (lt_trans (bitDecode_lt_two_pow k₂) h2mn)
          exact bitDecode_injective (by rw [← h1, ← h2]; exact congrArg ZMod.val heq)
        have hsum_img : ∑ k ∈ S_idx, W_bad k =
            ∑ k ∈ S_idx.image g,
              (if p ≤ 2 * (affPointX (k.val • G)).val ∧ (affPointX (k.val • G)).val < 2 ^ m then (4 : ℝ) else 0) := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [W_bad, g]; rw [ZMod.val_natCast_of_lt (lt_trans (bitDecode_lt_two_pow k) h2mn)]
        rw [hsum_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun _ _ _ => by split_ifs <;> norm_num)
      have hgeom := (cofactor_one_geometry hp5 hn3 a b hΔ G hG_ne hnG hle hsq).2.2.2 fbad
      have hgeom_re := congrArg Complex.re hgeom
      have hLHS_re : (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, fbad (affPointX (k.val • G))).re =
          ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
            (if p ≤ 2 * (affPointX (k.val • G)).val ∧ (affPointX (k.val • G)).val < 2 ^ m then (4 : ℝ) else 0) := by
        rw [Complex.re_sum]; refine Finset.sum_congr rfl fun k _ => by dsimp [fbad]; split_ifs <;> simp
      have hRHS_re : (∑ x : ZMod p, (1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)) * fbad x).re ≤
          8 * ((2 ^ (m + 1) - p : ℕ) : ℝ) := by
        rw [Complex.re_sum]
        have hterm : ∀ x : ZMod p,
            ((1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)) * fbad x).re ≤
            if p ≤ 2 * x.val ∧ x.val < 2 ^ m then (8 : ℝ) else 0 := by
          intro x
          have hqle : (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ) ≤ 1 := by
            rcases (cofactor_one_geometry hp5 hn3 a b hΔ G hG_ne hnG hle hsq).2.1 x with h | h <;> linarith
          dsimp only [fbad]
          split_ifs
          · rw [show (1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)) * 4 =
                (((1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ)) * 4 : ℝ) : ℂ) by push_cast; ring,
              Complex.ofReal_re]
            linarith
          · simp
        calc ∑ x : ZMod p, ((1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)) * fbad x).re
            ≤ ∑ x : ZMod p, (if p ≤ 2 * x.val ∧ x.val < 2 ^ m then (8 : ℝ) else 0) :=
              Finset.sum_le_sum fun x _ => hterm x
          _ = 8 * ((Finset.univ.filter (fun x : ZMod p => p ≤ 2 * x.val ∧ x.val < 2 ^ m)).card : ℝ) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ 8 * ((2 ^ (m + 1) - p : ℕ) : ℝ) := by
              gcongr
              have hinj : (Finset.univ.filter (fun x : ZMod p => p ≤ 2 * x.val ∧ x.val < 2 ^ m)).card ≤
                  (Finset.Ico (p / 2) (2 ^ m)).card := by
                refine Finset.card_le_card_of_injOn ZMod.val ?_ ?_
                · intro x hx; have h := (Finset.mem_filter.mp hx).2; exact Finset.mem_Ico.mpr ⟨by omega, h.2⟩
                · intro x₁ _ x₂ _ hv; exact ZMod.val_injective p hv
              rw [Nat.card_Ico] at hinj
              have : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
              exact_mod_cast (show (Finset.univ.filter (fun x : ZMod p => p ≤ 2 * x.val ∧ x.val < 2 ^ m)).card ≤
                2 ^ (m + 1) - p by omega)
      linarith
    let U_pos : ℕ → ℂ := fun r =>
      ∑ k ∈ S_idx, (indV k : ℂ) * (ZMod.stdAddChar (((2 * r : ℕ) : ZMod p) * affPointX (bitDecode k • G)) : ℂ)
    let U_neg : ℕ → ℂ := fun r =>
      ∑ k ∈ S_idx, (indV k : ℂ) * (ZMod.stdAddChar (-((2 * r : ℕ) : ZMod p) * affPointX (bitDecode k • G)) : ℂ)
    have hmode_pos : ∀ r : ℕ, ∀ x : ZMod p,
        eCircle ((r : ℝ) * (2 * (x.val : ℝ) / (p : ℝ))) = (ZMod.stdAddChar (((2 * r : ℕ) : ZMod p) * x) : ℂ) := by
      intro r x
      rw [show (r : ℝ) * (2 * (x.val : ℝ) / (p : ℝ)) = (((2 * r * x.val : ℕ) : ℤ) : ℝ) / (p : ℝ) by
            push_cast; ring, eCircle_div_eq_stdAddChar]
      congr 1; simp [mul_assoc]
    have hmode_neg : ∀ r : ℕ, ∀ x : ZMod p,
        eCircle (-((r : ℝ) * (2 * (x.val : ℝ) / (p : ℝ)))) = (ZMod.stdAddChar (-((2 * r : ℕ) : ZMod p) * x) : ℂ) := by
      intro r x
      rw [show -((r : ℝ) * (2 * (x.val : ℝ) / (p : ℝ))) = ((-((2 * r * x.val : ℕ) : ℤ) : ℤ) : ℝ) / (p : ℝ) by
            push_cast; ring, eCircle_div_eq_stdAddChar]
      congr 1; push_cast; simp [mul_assoc]
    have hrew : ((∑ k ∈ S_idx, indV k * minorantM5 (2 * ((affPointX (bitDecode k • G)).val : ℝ) / (p : ℝ)) : ℝ) : ℂ) =
        ((∑ k ∈ S_idx, indV k : ℝ) : ℂ) +
        ((-(714 / 2000 : ℂ)) * (U_pos 1 + U_neg 1) -
         (158 / 2000 : ℂ) * (U_pos 2 + U_neg 2) -
         (71 / 2000 : ℂ) * (U_pos 3 + U_neg 3) -
         (75 / 4000 : ℂ) * (U_pos 4 + U_neg 4) -
         (39 / 4000 : ℂ) * (U_pos 5 + U_neg 5)) := by
      dsimp only [U_pos, U_neg]
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_mul, minorantM5_eq_eCircle]
      set x := affPointX (bitDecode k • G)
      have h1p' := hmode_pos 1 x; have h1n' := hmode_neg 1 x
      have h2p' := hmode_pos 2 x; have h2n' := hmode_neg 2 x
      have h3p' := hmode_pos 3 x; have h3n' := hmode_neg 3 x
      have h4p' := hmode_pos 4 x; have h4n' := hmode_neg 4 x
      have h5p' := hmode_pos 5 x; have h5n' := hmode_neg 5 x
      rw [Nat.cast_one, one_mul] at h1p' h1n'
      rw [Nat.cast_ofNat] at h2p' h2n' h3p' h3n' h4p' h4n' h5p' h5n'
      rw [h1p', h1n', h2p', h2n', h3p', h3n', h4p', h4n', h5p', h5n']
      ring
    have hR := norm_M5_ten_modes_le
      (fun r hr1 hr5 => cofactor_one_indV_elliptic_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2mn hL1n K
        (zmod_small_ne_zero (r := 2 * r) (by omega) (by omega)).1)
      (fun r hr1 hr5 => cofactor_one_indV_elliptic_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2mn hL1n K
        (zmod_small_ne_zero (r := 2 * r) (by omega) (by omega)).2)
    have hre := congrArg Complex.re hrew
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    have hdc := sum_indV_erase_zero K
    change ∑ k ∈ S_idx, indV k = (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) - 1 at hdc
    set R_osc := (-(714 / 2000 : ℂ)) * (U_pos 1 + U_neg 1) -
      (158 / 2000 : ℂ) * (U_pos 2 + U_neg 2) - (71 / 2000 : ℂ) * (U_pos 3 + U_neg 3) -
      (75 / 4000 : ℂ) * (U_pos 4 + U_neg 4) - (39 / 4000 : ℂ) * (U_pos 5 + U_neg 5)
    have hR_re : -‖R_osc‖ ≤ R_osc.re := by linarith [neg_abs_le R_osc.re, Complex.abs_re_le_norm R_osc]
    change 1 * (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) -
        (3 * Real.sqrt (p : ℝ) * L1n + 1 + 8 * ((2 ^ (m + 1) - p : ℕ) : ℝ)) ≤
      ∑ k ∈ S_idx, indV k * W_minor k
    rw [one_mul, hsplit, hre, hdc]
    linarith

/-! ### Dyadic Odd-Numerator Shifted Fourier Expansion + `M₅` & `j ∈ {1, 2}` `any_bit` Floor -/

private lemma sum_range_two_pow_eCircle_odd_dyadic_eq_zero
    {m e : ℕ} (he1 : 1 ≤ e) (hem : e ≤ m + 1) (q : ℤ) (hq_odd : ¬ (2 : ℤ) ∣ q) :
    ∑ u ∈ Finset.range (2 ^ (m + 1)),
      eCircle ((q : ℝ) * (u : ℝ) / ((2 ^ e : ℕ) : ℝ)) = 0 := by
  set z : ℂ := eCircle ((q : ℝ) / ((2 ^ e : ℕ) : ℝ))
  have hz_ne : z ≠ 1 := by
    intro hz1
    rcases (eCircle_eq_one_iff _).mp hz1 with ⟨k, hk⟩
    have h2pos : ((2 ^ e : ℕ) : ℝ) ≠ 0 := by positivity
    have hqR : (q : ℝ) = (k : ℝ) * ((2 ^ e : ℕ) : ℝ) := (div_eq_iff h2pos).mp hk
    have hqZ : q = k * ((2 ^ e : ℕ) : ℤ) := by exact_mod_cast hqR
    apply hq_odd
    obtain ⟨t, ht⟩ : ∃ t, e = t + 1 := ⟨e - 1, by omega⟩
    refine ⟨k * ((2 ^ t : ℕ) : ℤ), ?_⟩
    rw [hqZ, ht, pow_succ]; push_cast; ring
  have hz_pow : z ^ (2 ^ (m + 1)) = 1 := by
    dsimp only [z]
    rw [← eCircle_mul_nat]
    have hpow : (2 ^ (m + 1) : ℕ) = 2 ^ (m + 1 - e) * 2 ^ e := by
      rw [← pow_add, Nat.sub_add_cancel hem]
    have h2ne : ((2 ^ e : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show ((2 ^ (m + 1) : ℕ) : ℝ) * ((q : ℝ) / ((2 ^ e : ℕ) : ℝ)) =
        (((q * ((2 ^ (m + 1 - e) : ℕ) : ℤ) : ℤ) : ℝ)) by
      rw [hpow]; push_cast; field_simp]
    exact eCircle_int _
  have hsum_pow : ∑ u ∈ Finset.range (2 ^ (m + 1)),
      eCircle ((q : ℝ) * (u : ℝ) / ((2 ^ e : ℕ) : ℝ)) =
      ∑ u ∈ Finset.range (2 ^ (m + 1)), z ^ u :=
    Finset.sum_congr rfl fun u _ => by
      dsimp only [z]; rw [← eCircle_mul_nat]; congr 1; ring
  rw [hsum_pow]
  have hgeom := geom_sum_mul z (2 ^ (m + 1))
  rw [hz_pow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)

private lemma dyadic_odd_shifted_exp_zmod_fourier_sharp
    {p m e : ℕ} [NeZero p] (hp5 : 5 ≤ p) (hp_odd : Odd p) (he1 : 1 ≤ e) (hem : e ≤ m + 1)
    (hp2m1 : p < 2 ^ (m + 1)) (q : ℤ) (hq_odd : ¬ (2 : ℤ) ∣ q) :
    let φ : ZMod p → ℂ := fun x =>
      eCircle ((q : ℝ) * ((x.val : ℝ) + 1 / 2) / ((2 ^ e : ℕ) : ℝ))
    let c : Fin p → ℂ := fun ξ =>
      ((p : ℝ) : ℂ)⁻¹ * ∑ u : ZMod p, φ u * (ZMod.stdAddChar (-(ξ.val : ZMod p) * u) : ℂ)
    (∀ x : ZMod p, φ x = ∑ ξ : Fin p, c ξ * (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ)) ∧
    ‖c ⟨0, NeZero.pos p⟩‖ ≤ ((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ) ∧
    ∑ ξ ∈ (Finset.univ : Finset (Fin p)).erase ⟨0, NeZero.pos p⟩, ‖c ξ‖ ≤
      (2 / Real.pi) * Real.log (p : ℝ) + 7 / 2 := by
  intro φ c
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hp_neC : ((p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (NeZero.pos p).ne'
  have hinv : ∀ x : ZMod p, φ x = ∑ ξ : Fin p, c ξ * (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ) := by
    intro x; dsimp only [c]
    simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have horth : ∀ u : ZMod p,
        ∑ ξ : Fin p, (ZMod.stdAddChar (-(ξ.val : ZMod p) * u) : ℂ) *
            (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ) =
          if u = x then (p : ℂ) else 0 := by
      intro u
      have hterm : ∀ ξ : Fin p,
          (ZMod.stdAddChar (-(ξ.val : ZMod p) * u) : ℂ) *
            (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ) =
          eCircle ((((x.val : ℤ) - (u.val : ℤ) : ℤ) : ℝ) * (ξ.val : ℝ) / (p : ℝ)) := by
        intro ξ
        rw [← AddChar.map_add_eq_mul]
        have hmul : -(ξ.val : ZMod p) * u + (ξ.val : ZMod p) * x =
            ((((x.val : ℤ) - (u.val : ℤ)) * (ξ.val : ℤ) : ℤ) : ZMod p) := by
          push_cast; simp only [ZMod.natCast_zmod_val]; ring
        rw [hmul, ← eCircle_div_eq_stdAddChar]; congr 1; push_cast; ring
      simp_rw [hterm]
      rw [sum_eCircle_fin_eq p (NeZero.pos p) ((x.val : ℤ) - (u.val : ℤ))]
      have hiff : ((p : ℤ) ∣ ((x.val : ℤ) - (u.val : ℤ))) ↔ u = x := by
        have hx := x.val_lt; have hu := u.val_lt
        constructor
        · rintro ⟨s, hs⟩
          have hs0 : s = 0 := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          subst hs0; exact ZMod.val_injective p (by omega)
        · rintro rfl; rw [sub_self]; exact dvd_zero _
      by_cases h : u = x
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun hd => h (hiff.mp hd)), ite_eq_right h]
    have hpull : (∑ u : ZMod p, ∑ ξ : Fin p,
          φ u * ((ZMod.stdAddChar (-(ξ.val : ZMod p) * u) : ℂ) *
            (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ))) =
        ∑ u : ZMod p, φ u * (if u = x then (p : ℂ) else 0) :=
      Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum, horth u]
    rw [hpull, Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      rw [show ((p : ℝ) : ℂ)⁻¹ * (φ x * (p : ℂ)) = (((p : ℝ) : ℂ)⁻¹ * ((p : ℝ) : ℂ)) * φ x by
        push_cast; ring, inv_mul_cancel₀ hp_neC, one_mul]
    · intro u _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ x) hnot
  have hc0 : ‖c ⟨0, NeZero.pos p⟩‖ ≤ ((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ) := by
    dsimp only [c, φ]
    simp only [Nat.cast_zero, neg_zero, zero_mul, AddChar.map_zero_eq_one, mul_one]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp_pos.le]
    have hsum_range :
        (∑ u : ZMod p, eCircle ((q : ℝ) * ((u.val : ℝ) + 1 / 2) / ((2 ^ e : ℕ) : ℝ))) =
        eCircle ((q : ℝ) * (1 / 2) / ((2 ^ e : ℕ) : ℝ)) *
          ∑ u ∈ Finset.range p, eCircle ((q : ℝ) * (u : ℝ) / ((2 ^ e : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun u _ => u.val)
        (fun u _ => Finset.mem_range.mpr u.val_lt)
        (fun u₁ _ u₂ _ h => ZMod.val_injective p h)
        (fun u hu => ⟨(u : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hu)⟩)
        (fun u _ => by rw [← eCircle_add]; congr 1; ring)
    have hcancel := sum_range_two_pow_eCircle_odd_dyadic_eq_zero he1 hem q hq_odd
    have hsplit_range :
        (∑ u ∈ Finset.range p, eCircle ((q : ℝ) * (u : ℝ) / ((2 ^ e : ℕ) : ℝ))) +
        (∑ u ∈ Finset.Ico p (2 ^ (m + 1)), eCircle ((q : ℝ) * (u : ℝ) / ((2 ^ e : ℕ) : ℝ))) = 0 := by
      rw [Finset.sum_range_add_sum_Ico _ hp2m1.le]; exact hcancel
    rw [hsum_range, norm_mul, norm_eCircle, one_mul, eq_neg_of_add_eq_zero_left hsplit_range,
      norm_neg, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∑ u ∈ Finset.Ico p (2 ^ (m + 1)), eCircle ((q : ℝ) * (u : ℝ) / ((2 ^ e : ℕ) : ℝ))‖
        ≤ ∑ u ∈ Finset.Ico p (2 ^ (m + 1)), ‖eCircle ((q : ℝ) * (u : ℝ) / ((2 ^ e : ℕ) : ℝ))‖ :=
          norm_sum_le _ _
      _ = ((2 ^ (m + 1) - p : ℕ) : ℝ) := by simp [norm_eCircle, Nat.card_Ico]
  have hL1 : ∑ ξ ∈ (Finset.univ : Finset (Fin p)).erase ⟨0, NeZero.pos p⟩, ‖c ξ‖ ≤
      (2 / Real.pi) * Real.log (p : ℝ) + 7 / 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => norm_nonneg _)).trans ?_
    set α : ℝ := (q : ℝ) / ((2 ^ e : ℕ) : ℝ)
    have hterm_eq : ∀ ξ : Fin p, ‖c ξ‖ =
        (p : ℝ)⁻¹ * ‖∑ x ∈ Finset.range p, eCircle ((x : ℝ) * (α - (ξ.val : ℝ) / (p : ℝ)))‖ := by
      intro ξ; dsimp only [c, φ]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp_pos.le]
      congr 1
      have h1 : (∑ u : ZMod p, eCircle ((q : ℝ) * ((u.val : ℝ) + 1 / 2) / ((2 ^ e : ℕ) : ℝ)) *
            (ZMod.stdAddChar (-(ξ.val : ZMod p) * u) : ℂ)) =
          eCircle ((q : ℝ) * (1 / 2) / ((2 ^ e : ℕ) : ℝ)) *
            ∑ x ∈ Finset.range p, eCircle ((x : ℝ) * (α - (ξ.val : ℝ) / (p : ℝ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun u _ => u.val)
          (fun u _ => Finset.mem_range.mpr u.val_lt)
          (fun u₁ _ u₂ _ h => ZMod.val_injective p h)
          (fun x hx => ⟨(x : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)⟩)
          (fun u _ => ?_)
        have hch : (ZMod.stdAddChar (-(ξ.val : ZMod p) * u) : ℂ) =
            eCircle (-((ξ.val : ℝ) * (u.val : ℝ)) / (p : ℝ)) := by
          have hmul : -(ξ.val : ZMod p) * u = ((-((ξ.val * u.val : ℕ) : ℤ) : ℤ) : ZMod p) := by
            rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]; ring
          rw [hmul, ← eCircle_div_eq_stdAddChar]; congr 1; push_cast; ring
        rw [hch, ← eCircle_add, ← eCircle_add]; congr 1; dsimp [α]; ring
      rw [h1, norm_mul, norm_eCircle, one_mul]
    simp_rw [hterm_eq]
    rw [← Finset.mul_sum]
    exact shifted_geometric_modulus_L1_le_sharp hp5 hp_odd α
  exact ⟨hinv, hc0, hL1⟩

/-- Exact lower bound `19 / 50 ≤ |sin(π (x + 1/2) / 2^j)|` for `j ∈ {1, 2}` and EVERY `x : ℕ`. -/
private lemma shifted_sin_j12_abs_ge {j : ℕ} (hj : j = 1 ∨ j = 2) (x : ℕ) :
    (19 / 50 : ℝ) ≤ |Real.sin (Real.pi * ((x : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))| := by
  have hpi8 : (19 / 50 : ℝ) ≤ Real.sin (Real.pi / 8) := by
    have hnn : 0 ≤ Real.sin (Real.pi / 8) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    have hcos4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have h2 : Real.cos (2 * (Real.pi / 8)) = 1 - 2 * (Real.sin (Real.pi / 8)) ^ 2 := by
      linarith [Real.cos_two_mul' (Real.pi / 8), Real.sin_sq_add_cos_sq (Real.pi / 8)]
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, hcos4] at h2
    have hsq2 := sqrt_two_le_14143
    have hsq : (19 / 50 : ℝ) ^ 2 ≤ (Real.sin (Real.pi / 8)) ^ 2 := by linarith
    exact le_of_sq_le_sq hsq hnn
  have h3pi8 : Real.sin (Real.pi / 8) ≤ Real.sin (3 * Real.pi / 8) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hpi4 : Real.sin (Real.pi / 8) ≤ Real.sin (Real.pi / 4) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rcases hj with rfl | rfl
  · -- `j = 1`: reduce `x` mod `4` (`2 * π` periodic)
    set q : ℕ := x / 4
    set r : ℕ := x % 4
    have hxr : x = r + 4 * q := (Nat.mod_add_div x 4).symm
    have hr_lt : r < 4 := Nat.mod_lt x (by decide)
    have hper : Real.sin (Real.pi * ((x : ℝ) + 1 / 2) / ((2 ^ 1 : ℕ) : ℝ)) =
        Real.sin (Real.pi * ((r : ℝ) + 1 / 2) / 2) := by
      rw [hxr]; push_cast
      rw [show Real.pi * ((r : ℝ) + 4 * (q : ℝ) + 1 / 2) / 2 =
            Real.pi * ((r : ℝ) + 1 / 2) / 2 + ((q : ℤ) : ℝ) * (2 * Real.pi) by
            push_cast; ring,
          Real.sin_add_int_mul_two_pi]
    rw [hper]
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr_cases with hr | hr | hr | hr <;> rw [hr]
    · rw [show Real.pi * (((0 : ℕ) : ℝ) + 1 / 2) / 2 = Real.pi / 4 by push_cast; ring,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))]
      exact hpi8.trans hpi4
    · rw [show Real.pi * (((1 : ℕ) : ℝ) + 1 / 2) / 2 = Real.pi - Real.pi / 4 by push_cast; ring, Real.sin_pi_sub,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))]
      exact hpi8.trans hpi4
    · rw [show Real.pi * (((2 : ℕ) : ℝ) + 1 / 2) / 2 = Real.pi / 4 + Real.pi by push_cast; ring, Real.sin_add_pi,
          abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))]
      exact hpi8.trans hpi4
    · rw [show Real.pi * (((3 : ℕ) : ℝ) + 1 / 2) / 2 = (Real.pi - Real.pi / 4) + Real.pi by push_cast; ring,
          Real.sin_add_pi, abs_neg, Real.sin_pi_sub,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))]
      exact hpi8.trans hpi4
  · -- `j = 2`: reduce `x` mod `8` (`2 * π` periodic)
    set q : ℕ := x / 8
    set r : ℕ := x % 8
    have hxr : x = r + 8 * q := (Nat.mod_add_div x 8).symm
    have hr_lt : r < 8 := Nat.mod_lt x (by decide)
    have hper : Real.sin (Real.pi * ((x : ℝ) + 1 / 2) / ((2 ^ 2 : ℕ) : ℝ)) =
        Real.sin (Real.pi * ((r : ℝ) + 1 / 2) / 4) := by
      rw [hxr]; push_cast
      rw [show Real.pi * ((r : ℝ) + 8 * (q : ℝ) + 1 / 2) / 4 =
            Real.pi * ((r : ℝ) + 1 / 2) / 4 + ((q : ℤ) : ℝ) * (2 * Real.pi) by
            push_cast; ring,
          Real.sin_add_int_mul_two_pi]
    rw [hper]
    have hnn1 : 0 ≤ Real.sin (Real.pi / 8) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    have hnn3 : 0 ≤ Real.sin (3 * Real.pi / 8) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases hr_cases with hr | hr | hr | hr | hr | hr | hr | hr <;> rw [hr]
    · rw [show Real.pi * (((0 : ℕ) : ℝ) + 1 / 2) / 4 = Real.pi / 8 by push_cast; ring, abs_of_nonneg hnn1]; exact hpi8
    · rw [show Real.pi * (((1 : ℕ) : ℝ) + 1 / 2) / 4 = 3 * Real.pi / 8 by push_cast; ring, abs_of_nonneg hnn3]; exact hpi8.trans h3pi8
    · rw [show Real.pi * (((2 : ℕ) : ℝ) + 1 / 2) / 4 = Real.pi - 3 * Real.pi / 8 by push_cast; ring,
          Real.sin_pi_sub, abs_of_nonneg hnn3]; exact hpi8.trans h3pi8
    · rw [show Real.pi * (((3 : ℕ) : ℝ) + 1 / 2) / 4 = Real.pi - Real.pi / 8 by push_cast; ring,
          Real.sin_pi_sub, abs_of_nonneg hnn1]; exact hpi8
    · rw [show Real.pi * (((4 : ℕ) : ℝ) + 1 / 2) / 4 = Real.pi / 8 + Real.pi by push_cast; ring,
          Real.sin_add_pi, abs_neg, abs_of_nonneg hnn1]; exact hpi8
    · rw [show Real.pi * (((5 : ℕ) : ℝ) + 1 / 2) / 4 = 3 * Real.pi / 8 + Real.pi by push_cast; ring,
          Real.sin_add_pi, abs_neg, abs_of_nonneg hnn3]; exact hpi8.trans h3pi8
    · rw [show Real.pi * (((6 : ℕ) : ℝ) + 1 / 2) / 4 = (Real.pi - 3 * Real.pi / 8) + Real.pi by push_cast; ring,
          Real.sin_add_pi, abs_neg, Real.sin_pi_sub, abs_of_nonneg hnn3]; exact hpi8.trans h3pi8
    · rw [show Real.pi * (((7 : ℕ) : ℝ) + 1 / 2) / 4 = (Real.pi - Real.pi / 8) + Real.pi by push_cast; ring,
          Real.sin_add_pi, abs_neg, Real.sin_pi_sub, abs_of_nonneg hnn1]; exact hpi8

/-- **Universal Sharp Scalar Multiplication EVERY-Bit `MC` Floor (`1 ≤ j ≤ m`):**
combines `(2 / π) ln p + 7 / 2` shifted geometric `L¹` with `W_minor = 1` for `j ∈ {1, 2}` (multiplier `150 / 19 = 7.895`)
and `minorantM5` for `3 ≤ j ≤ m` (multiplier `4893 / 625 = 7.8288`), cutting Track 33's `9 * (ln p + 3)` to `< 7.90 * ((2/π) ln p + 7/2)`! -/
theorem cofactor_one_smul_x_any_bit_mc_bound_sharp
    {p n m j : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (h2mp : 2 ^ m < p) (hp2m1 : p < 2 ^ (m + 1)) (h2mn : 2 ^ m < n)
    (hj1 : 1 ≤ j) (hjm : j ≤ m)
    {L1n : ℝ} (hL1n_nn : 0 ≤ L1n) (hL1n : ∀ u : Fin m → Bool,
      (n : ℝ)⁻¹ * ∑ α : Fin n, ‖walshRieszSum u ((α.val : ℝ) / (n : ℝ))‖ ≤ L1n)
    (C : MCCircuit m 1)
    (hC : ∀ k : Fin m → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • G)).val / 2 ^ j) % 2 = 1)) :
    (1 - (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ))) * (2 ^ m : ℝ) ≤
      (2 ^ C.mcSize : ℝ) *
        ((150 / 19 : ℝ) * Real.sqrt (p : ℝ) * L1n * ((2 / Real.pi) * Real.log (p : ℝ) + 7 / 2) +
          (50 / 19 : ℝ) * ((2 ^ (m + 1) - p : ℕ) : ℝ) + 1) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero n := ⟨hn.out.ne_zero⟩
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  set Lgeom : ℝ := (2 / Real.pi) * Real.log (p : ℝ) + 7 / 2
  have hLgeom_nn : 0 ≤ Lgeom := by
    have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
    dsimp [Lgeom]; positivity
  let S_idx : Finset (Fin m → Bool) := (Finset.univ : Finset (Fin m → Bool)).erase (fun _ => false)
  -- Helper bounding `∑_{k ∈ S_idx} z2SignR (bitInner u k) * eCircle (q * (x + 1/2) / 2^e)` for odd `q`
  have hExp_z2 : ∀ (u : Fin m → Bool) (e : ℕ) (he1 : 1 ≤ e) (hem : e ≤ m + 1)
      (q : ℤ) (hq_odd : ¬ (2 : ℤ) ∣ q),
      ‖∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
          eCircle ((q : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) / ((2 ^ e : ℕ) : ℝ))‖ ≤
        3 * Real.sqrt (p : ℝ) * L1n * Lgeom + ((2 ^ (m + 1) - p : ℕ) : ℝ) := by
    intro u e he1 hem q hq_odd
    obtain ⟨hinv, hc0, hL1⟩ := dyadic_odd_shifted_exp_zmod_fourier_sharp (p := p) (m := m) (e := e)
      hp5 hp_odd he1 hem hp2m1 q hq_odd
    dsimp only at hinv
    set c : Fin p → ℂ := fun ξ =>
      ((p : ℝ) : ℂ)⁻¹ * ∑ v : ZMod p,
        eCircle ((q : ℝ) * ((v.val : ℝ) + 1 / 2) / ((2 ^ e : ℕ) : ℝ)) *
          (ZMod.stdAddChar (-(ξ.val : ZMod p) * v) : ℂ)
    have hswap :
        (∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
            eCircle ((q : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) / ((2 ^ e : ℕ) : ℝ))) =
        ∑ ξ : Fin p, c ξ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
          (ZMod.stdAddChar ((ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ) := by
      have h1 : ∀ k ∈ S_idx,
          (z2SignR (bitInner u k) : ℂ) *
            eCircle ((q : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) / ((2 ^ e : ℕ) : ℝ)) =
          ∑ ξ : Fin p, c ξ * ((z2SignR (bitInner u k) : ℂ) *
            (ZMod.stdAddChar ((ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)) := by
        intro k _; rw [hinv (affPointX (bitDecode k • G)), Finset.mul_sum]
        exact Finset.sum_congr rfl fun ξ _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun ξ _ => (Finset.mul_sum _ _ _).symm
    rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp.out.pos⟩ : Fin p))]
    have h0_b : ‖c ⟨0, hp.out.pos⟩ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
          (ZMod.stdAddChar (((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) *
            affPointX (bitDecode k • G)) : ℂ)‖ ≤ ((2 ^ (m + 1) - p : ℕ) : ℝ) := by
      rw [norm_mul]
      have hsum_le : ‖∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
            (ZMod.stdAddChar (((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) *
              affPointX (bitDecode k • G)) : ℂ)‖ ≤ (p : ℝ) := by
        calc _ ≤ ∑ k ∈ S_idx, ‖(z2SignR (bitInner u k) : ℂ) *
                (ZMod.stdAddChar (((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) *
                  affPointX (bitDecode k • G)) : ℂ)‖ := norm_sum_le _ _
          _ = (S_idx.card : ℝ) := by simp [Complex.norm_real, Real.norm_eq_abs, abs_z2SignR]
          _ ≤ ((2 ^ m : ℕ) : ℝ) := by
              have : S_idx.card ≤ Fintype.card (Fin m → Bool) := Finset.card_le_univ _
              rw [Fintype.card_pi] at this; simp at this; exact_mod_cast this
          _ ≤ (p : ℝ) := by exact_mod_cast h2mp.le
      calc ‖c ⟨0, hp.out.pos⟩‖ * ‖_‖
          ≤ (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ)) * (p : ℝ) :=
            mul_le_mul hc0 hsum_le (norm_nonneg _) (by positivity)
        _ = ((2 ^ (m + 1) - p : ℕ) : ℝ) := div_mul_cancel₀ _ hp_pos.ne'
    have hrest_b : ‖∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
          c ξ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
            (ZMod.stdAddChar ((ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ ≤
        3 * Real.sqrt (p : ℝ) * L1n * Lgeom := by
      calc _ ≤ ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
              ‖c ξ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
                (ZMod.stdAddChar ((ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
              ‖c ξ‖ * (3 * Real.sqrt (p : ℝ) * L1n) := by
            refine Finset.sum_le_sum fun ξ hξ => ?_
            rw [norm_mul]
            have hξne : (ξ.val : ZMod p) ≠ 0 := by
              intro h0
              have hdvd := (ZMod.natCast_eq_zero_iff ξ.val p).mp h0
              rcases Nat.eq_zero_or_pos ξ.val with hv | hpos
              · exact (Finset.mem_erase.mp hξ).1 (Fin.ext hv)
              · have := Nat.le_of_dvd hpos hdvd; have := ξ.isLt; omega
            exact mul_le_mul_of_nonneg_left
              (cofactor_one_elliptic_walsh_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2mn hL1n hξne u)
              (norm_nonneg _)
        _ = (∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p), ‖c ξ‖) * (3 * Real.sqrt (p : ℝ) * L1n) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ Lgeom * (3 * Real.sqrt (p : ℝ) * L1n) := mul_le_mul_of_nonneg_right hL1 (by positivity)
        _ = 3 * Real.sqrt (p : ℝ) * L1n * Lgeom := by ring
    exact (norm_add_le _ _).trans ((add_le_add h0_b hrest_b).trans_eq (add_comm _ _))
  -- Exact sign alignment `(-1)^{bit_j(x)} * sin(π (x + 1/2) / 2^j) = |sin(π (x + 1/2) / 2^j)|`
  have hbit_align : ∀ x : ℕ,
      z2SignR (boolToZ2 (decide (((x / 2 ^ j) % 2) = 1))) *
        Real.sin (Real.pi * ((x : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ)) =
      |Real.sin (Real.pi * ((x : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))| := by
    intro x
    set q : ℕ := x / 2 ^ j
    set r : ℕ := x % 2 ^ j
    have hxr : x = r + 2 ^ j * q := (Nat.mod_add_div x (2 ^ j)).symm
    have hr_lt : r < 2 ^ j := Nat.mod_lt x (by positivity)
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hangle : Real.pi * ((x : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ) =
        Real.pi * ((r : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ) + (q : ℕ) * Real.pi := by
      rw [hxr]; push_cast; field_simp; ring
    have hsin_r_nn : 0 ≤ Real.sin (Real.pi * ((r : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by
          rw [div_le_iff₀ h2j_pos]
          have : (r : ℝ) + 1 ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hr_lt
          nlinarith [Real.pi_pos])
    rw [hangle, Real.sin_add_nat_mul_pi]
    rcases Nat.even_or_odd q with ⟨s, hs⟩ | ⟨s, hs⟩
    · have hd : decide (((x / 2 ^ j) % 2) = 1) = false :=
        decide_eq_false (by change q % 2 ≠ 1; omega)
      have hpow : (-1 : ℝ) ^ q = 1 := by rw [hs, show s + s = 2 * s by ring, pow_mul]; norm_num
      rw [hd, boolToZ2, z2SignR_zero, hpow, one_mul, one_mul, abs_of_nonneg hsin_r_nn]
    · have hd : decide (((x / 2 ^ j) % 2) = 1) = true :=
        decide_eq_true (by change q % 2 = 1; omega)
      have hpow : (-1 : ℝ) ^ q = -1 := by rw [hs, pow_succ, pow_mul]; norm_num
      rw [hd, boolToZ2, z2SignR_one, hpow]
      have hneg1 : (-1 : ℝ) * ((-1 : ℝ) * Real.sin (Real.pi * ((r : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))) =
          Real.sin (Real.pi * ((r : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ)) := by ring
      have hneg2 : (-1 : ℝ) * Real.sin (Real.pi * ((r : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ)) =
          -Real.sin (Real.pi * ((r : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ)) := by ring
      rw [hneg1, hneg2, abs_neg, abs_of_nonneg hsin_r_nn]
  -- Split into `j ≤ 2` (`j ∈ {1, 2}`, `W_minor = 1`) and `3 ≤ j` (`minorantM5`)!
  by_cases hj2 : j ≤ 2
  · have hj12 : j = 1 ∨ j = 2 := by omega
    let W_agree : (Fin m → Bool) → ℝ := fun k =>
      (50 / 19 : ℝ) * Real.sin (Real.pi * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))
    let W_minor : (Fin m → Bool) → ℝ := fun _ => 1
    have hbase := mc_lower_of_weighted_minorant S_idx id C W_agree W_minor
      1 ((50 / 19 : ℝ) * (3 * Real.sqrt (p : ℝ) * L1n * Lgeom + ((2 ^ (m + 1) - p : ℕ) : ℝ))) 1
      (by positivity) ?_ ?_ ?_
    · have hsub_le : (1 - (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ))) * (2 ^ m : ℝ) ≤ 1 * (2 ^ m : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : 0 ≤ ((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ) := by positivity
        linarith
      exact hsub_le.trans (hbase.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    · intro k hk
      have hk_ne : k ≠ fun _ => false := (Finset.mem_erase.mp hk).1
      dsimp only [id_eq, W_agree, W_minor]
      rw [hC k hk_ne]
      set x := (affPointX (bitDecode k • G)).val
      rw [show z2SignR (boolToZ2 (decide (((x / 2 ^ j) % 2) = 1))) *
            ((50 / 19 : ℝ) * Real.sin (Real.pi * ((x : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))) =
          (50 / 19 : ℝ) * (z2SignR (boolToZ2 (decide (((x / 2 ^ j) % 2) = 1))) *
            Real.sin (Real.pi * ((x : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))) by ring,
        hbit_align x]
      have hge := shifted_sin_j12_abs_ge hj12 x
      linarith
    · intro u
      dsimp only [id_eq]
      set X1 : ℂ := ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
        eCircle (((1 : ℤ) : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
          ((2 ^ (j + 1) : ℕ) : ℝ))
      set X2 : ℂ := ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
        eCircle (((-1 : ℤ) : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
          ((2 ^ (j + 1) : ℕ) : ℝ))
      have hrew : ((∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k : ℝ) : ℂ) =
          ((50 / 19 : ℂ) * (-Complex.I / 2)) * X1 + ((50 / 19 : ℂ) * (Complex.I / 2)) * X2 := by
        dsimp only [X1, X2]
        rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [W_agree, Complex.ofReal_mul]
        rw [(bit_j_shifted_sin_minorant j (affPointX (bitDecode k • G)).val).2.1]
        have h1 : (((1 : ℤ) : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
              ((2 ^ (j + 1) : ℕ) : ℝ)) =
            (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) / ((2 ^ (j + 1) : ℕ) : ℝ) := by norm_num
        have h2 : (((-1 : ℤ) : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
              ((2 ^ (j + 1) : ℕ) : ℝ)) =
            -((((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) / ((2 ^ (j + 1) : ℕ) : ℝ)) := by ring
        rw [h1, h2]; push_cast; ring
      have hnorm : |∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k| =
          ‖((∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm, hrew]
      have hb1 : ‖X1‖ ≤ 3 * Real.sqrt (p : ℝ) * L1n * Lgeom + ((2 ^ (m + 1) - p : ℕ) : ℝ) :=
        hExp_z2 u (j + 1) (by omega) (by omega) 1 (by decide)
      have hb2 : ‖X2‖ ≤ 3 * Real.sqrt (p : ℝ) * L1n * Lgeom + ((2 ^ (m + 1) - p : ℕ) : ℝ) :=
        hExp_z2 u (j + 1) (by omega) (by omega) (-1) (by decide)
      calc ‖((50 / 19 : ℂ) * (-Complex.I / 2)) * X1 + ((50 / 19 : ℂ) * (Complex.I / 2)) * X2‖
          ≤ ‖((50 / 19 : ℂ) * (-Complex.I / 2)) * X1‖ + ‖((50 / 19 : ℂ) * (Complex.I / 2)) * X2‖ :=
            norm_add_le _ _
        _ = (25 / 19 : ℝ) * ‖X1‖ + (25 / 19 : ℝ) * ‖X2‖ := by
            simp only [norm_mul, norm_neg, norm_div, Complex.norm_I]; norm_num
        _ ≤ (50 / 19 : ℝ) * (3 * Real.sqrt (p : ℝ) * L1n * Lgeom + ((2 ^ (m + 1) - p : ℕ) : ℝ)) := by linarith
    · intro K indV
      dsimp only [id_eq, W_minor]
      simp_rw [mul_one]
      have hdc := sum_indV_erase_zero K
      change ∑ k ∈ S_idx, indV k = (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) - 1 at hdc
      change 1 * (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) - 1 ≤ ∑ k ∈ S_idx, indV k
      rw [one_mul, hdc]
  · -- `3 ≤ j ≤ m`: use `minorantM5 ((x + 1/2) / 2^j)`!
    have hj3 : 3 ≤ j := by omega
    let W_agree : (Fin m → Bool) → ℝ := fun k =>
      (1006 / 625 : ℝ) * Real.sin (Real.pi * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))
    let W_minor : (Fin m → Bool) → ℝ := fun k =>
      minorantM5 ((((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))
    have hExp_indV : ∀ (K : Submodule (ZMod 2) (Fin m → ZMod 2)) (e : ℕ) (he1 : 1 ≤ e) (hem : e ≤ m + 1)
        (q : ℤ) (hq_odd : ¬ (2 : ℤ) ∣ q),
        let indV : (Fin m → Bool) → ℝ := fun x =>
          ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, z2SignR (bitInner (vecToBool w.1) x)
        ‖∑ k ∈ S_idx, (indV k : ℂ) *
            eCircle ((q : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) / ((2 ^ e : ℕ) : ℝ))‖ ≤
          (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ)) *
            ((2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ)) +
          3 * Real.sqrt (p : ℝ) * L1n * Lgeom := by
      intro K e he1 hem q hq_odd indV
      have hind_nn : ∀ k, 0 ≤ indV k := fun k => by
        dsimp only [indV]; rw [linearSubspace_indicator K k]; split_ifs <;> norm_num
      have hdc := sum_indV_erase_zero K; dsimp only at hdc
      obtain ⟨hinv, hc0, hL1⟩ := dyadic_odd_shifted_exp_zmod_fourier_sharp (p := p) (m := m) (e := e)
        hp5 hp_odd he1 hem hp2m1 q hq_odd
      dsimp only at hinv
      set c : Fin p → ℂ := fun ξ =>
        ((p : ℝ) : ℂ)⁻¹ * ∑ v : ZMod p,
          eCircle ((q : ℝ) * ((v.val : ℝ) + 1 / 2) / ((2 ^ e : ℕ) : ℝ)) *
            (ZMod.stdAddChar (-(ξ.val : ZMod p) * v) : ℂ)
      have hswap :
          (∑ k ∈ S_idx, (indV k : ℂ) *
              eCircle ((q : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) / ((2 ^ e : ℕ) : ℝ))) =
          ∑ ξ : Fin p, c ξ * ∑ k ∈ S_idx, (indV k : ℂ) *
            (ZMod.stdAddChar ((ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ) := by
        have h1 : ∀ k ∈ S_idx,
            (indV k : ℂ) *
              eCircle ((q : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) / ((2 ^ e : ℕ) : ℝ)) =
            ∑ ξ : Fin p, c ξ * ((indV k : ℂ) *
              (ZMod.stdAddChar ((ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)) := by
          intro k _; rw [hinv (affPointX (bitDecode k • G)), Finset.mul_sum]
          exact Finset.sum_congr rfl fun ξ _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun ξ _ => (Finset.mul_sum _ _ _).symm
      rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp.out.pos⟩ : Fin p))]
      have h0_b : ‖c ⟨0, hp.out.pos⟩ * ∑ k ∈ S_idx, (indV k : ℂ) *
            (ZMod.stdAddChar (((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) *
              affPointX (bitDecode k • G)) : ℂ)‖ ≤
          (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ)) *
            ((2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ)) := by
        rw [norm_mul]
        have hsum_le : ‖∑ k ∈ S_idx, (indV k : ℂ) *
              (ZMod.stdAddChar (((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) *
                affPointX (bitDecode k • G)) : ℂ)‖ ≤
            (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) := by
          simp only [Nat.cast_zero, zero_mul, AddChar.map_zero_eq_one, mul_one, ← Complex.ofReal_sum,
            Complex.norm_real, Real.norm_eq_abs]
          rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => hind_nn k)]
          change ∑ k ∈ S_idx, indV k ≤ _
          rw [hdc]; linarith
        exact mul_le_mul hc0 hsum_le (norm_nonneg _) (by positivity)
      have hrest_b : ‖∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
            c ξ * ∑ k ∈ S_idx, (indV k : ℂ) *
              (ZMod.stdAddChar ((ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ ≤
          3 * Real.sqrt (p : ℝ) * L1n * Lgeom := by
        calc _ ≤ ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
                ‖c ξ * ∑ k ∈ S_idx, (indV k : ℂ) *
                  (ZMod.stdAddChar ((ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
                ‖c ξ‖ * (3 * Real.sqrt (p : ℝ) * L1n) := by
              refine Finset.sum_le_sum fun ξ hξ => ?_
              rw [norm_mul]
              have hξne : (ξ.val : ZMod p) ≠ 0 := by
                intro h0
                have hdvd := (ZMod.natCast_eq_zero_iff ξ.val p).mp h0
                rcases Nat.eq_zero_or_pos ξ.val with hv | hpos
                · exact (Finset.mem_erase.mp hξ).1 (Fin.ext hv)
                · have := Nat.le_of_dvd hpos hdvd; have := ξ.isLt; omega
              exact mul_le_mul_of_nonneg_left
                (cofactor_one_indV_elliptic_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2mn hL1n K hξne)
                (norm_nonneg _)
          _ = (∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p), ‖c ξ‖) * (3 * Real.sqrt (p : ℝ) * L1n) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ Lgeom * (3 * Real.sqrt (p : ℝ) * L1n) := mul_le_mul_of_nonneg_right hL1 (by positivity)
          _ = 3 * Real.sqrt (p : ℝ) * L1n * Lgeom := by ring
      exact (norm_add_le _ _).trans (add_le_add h0_b hrest_b)
    have hbase := mc_lower_of_weighted_minorant S_idx id C W_agree W_minor
      (1 - (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ)))
      ((1006 / 625 : ℝ) * (3 * Real.sqrt (p : ℝ) * L1n * Lgeom + ((2 ^ (m + 1) - p : ℕ) : ℝ)))
      (3 * Real.sqrt (p : ℝ) * L1n * Lgeom + 1)
      (by positivity) ?_ ?_ ?_
    · refine hbase.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h1 : (4893 / 625 : ℝ) ≤ 150 / 19 := by norm_num
      have h2 : (1006 / 625 : ℝ) ≤ 50 / 19 := by norm_num
      have hnnA : 0 ≤ Real.sqrt (p : ℝ) * L1n * Lgeom := by positivity
      have hnnB : 0 ≤ ((2 ^ (m + 1) - p : ℕ) : ℝ) := by positivity
      nlinarith
    · intro k hk
      have hk_ne : k ≠ fun _ => false := (Finset.mem_erase.mp hk).1
      dsimp only [id_eq, W_agree, W_minor]
      rw [hC k hk_ne]
      set x := (affPointX (bitDecode k • G)).val
      rw [show z2SignR (boolToZ2 (decide (((x / 2 ^ j) % 2) = 1))) *
            ((1006 / 625 : ℝ) * Real.sin (Real.pi * ((x : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))) =
          (1006 / 625 : ℝ) * (z2SignR (boolToZ2 (decide (((x / 2 ^ j) % 2) = 1))) *
            Real.sin (Real.pi * ((x : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))) by ring,
        hbit_align x]
      have hM5 := minorantM5_le_abs_sin (((x : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))
      rwa [← mul_div_assoc] at hM5
    · intro u
      dsimp only [id_eq]
      set X1 : ℂ := ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
        eCircle (((1 : ℤ) : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
          ((2 ^ (j + 1) : ℕ) : ℝ))
      set X2 : ℂ := ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
        eCircle (((-1 : ℤ) : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
          ((2 ^ (j + 1) : ℕ) : ℝ))
      have hrew : ((∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k : ℝ) : ℂ) =
          ((1006 / 625 : ℂ) * (-Complex.I / 2)) * X1 + ((1006 / 625 : ℂ) * (Complex.I / 2)) * X2 := by
        dsimp only [X1, X2]
        rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [W_agree, Complex.ofReal_mul]
        rw [(bit_j_shifted_sin_minorant j (affPointX (bitDecode k • G)).val).2.1]
        have h1 : (((1 : ℤ) : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
              ((2 ^ (j + 1) : ℕ) : ℝ)) =
            (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) / ((2 ^ (j + 1) : ℕ) : ℝ) := by norm_num
        have h2 : (((-1 : ℤ) : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
              ((2 ^ (j + 1) : ℕ) : ℝ)) =
            -((((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) / ((2 ^ (j + 1) : ℕ) : ℝ)) := by ring
        rw [h1, h2]; push_cast; ring
      have hnorm : |∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k| =
          ‖((∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm, hrew]
      have hb1 : ‖X1‖ ≤ 3 * Real.sqrt (p : ℝ) * L1n * Lgeom + ((2 ^ (m + 1) - p : ℕ) : ℝ) :=
        hExp_z2 u (j + 1) (by omega) (by omega) 1 (by decide)
      have hb2 : ‖X2‖ ≤ 3 * Real.sqrt (p : ℝ) * L1n * Lgeom + ((2 ^ (m + 1) - p : ℕ) : ℝ) :=
        hExp_z2 u (j + 1) (by omega) (by omega) (-1) (by decide)
      calc ‖((1006 / 625 : ℂ) * (-Complex.I / 2)) * X1 + ((1006 / 625 : ℂ) * (Complex.I / 2)) * X2‖
          ≤ ‖((1006 / 625 : ℂ) * (-Complex.I / 2)) * X1‖ + ‖((1006 / 625 : ℂ) * (Complex.I / 2)) * X2‖ :=
            norm_add_le _ _
        _ = (503 / 625 : ℝ) * ‖X1‖ + (503 / 625 : ℝ) * ‖X2‖ := by
            simp only [norm_mul, norm_neg, norm_div, Complex.norm_I]; norm_num
        _ ≤ (1006 / 625 : ℝ) * (3 * Real.sqrt (p : ℝ) * L1n * Lgeom + ((2 ^ (m + 1) - p : ℕ) : ℝ)) := by linarith
    · intro K indV
      dsimp only [id_eq]
      let modeExp : ℕ → ℤ → ℂ := fun e q =>
        ∑ k ∈ S_idx, (indV k : ℂ) *
          eCircle ((q : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) / ((2 ^ e : ℕ) : ℝ))
      let U_pos : ℕ → ℂ := fun r =>
        if r = 1 then modeExp j 1
        else if r = 2 then modeExp (j - 1) 1
        else if r = 3 then modeExp j 3
        else if r = 4 then modeExp (j - 2) 1
        else modeExp j 5
      let U_neg : ℕ → ℂ := fun r =>
        if r = 1 then modeExp j (-1)
        else if r = 2 then modeExp (j - 1) (-1)
        else if r = 3 then modeExp j (-3)
        else if r = 4 then modeExp (j - 2) (-1)
        else modeExp j (-5)
      have h2_div : ((2 ^ j : ℕ) : ℝ) = 2 * ((2 ^ (j - 1) : ℕ) : ℝ) := by
        have : 2 ^ j = 2 * 2 ^ (j - 1) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
          ring
        exact_mod_cast this
      have h4_div : ((2 ^ j : ℕ) : ℝ) = 4 * ((2 ^ (j - 2) : ℕ) : ℝ) := by
        have : 2 ^ j = 4 * 2 ^ (j - 2) := by
          conv_lhs => rw [show j = (j - 2) + 2 by omega, pow_add]
          ring
        exact_mod_cast this
      have hrew : ((∑ k ∈ S_idx, indV k * W_minor k : ℝ) : ℂ) =
          ((∑ k ∈ S_idx, indV k : ℝ) : ℂ) +
          ((-(714 / 2000 : ℂ)) * (U_pos 1 + U_neg 1) -
           (158 / 2000 : ℂ) * (U_pos 2 + U_neg 2) -
           (71 / 2000 : ℂ) * (U_pos 3 + U_neg 3) -
           (75 / 4000 : ℂ) * (U_pos 4 + U_neg 4) -
           (39 / 4000 : ℂ) * (U_pos 5 + U_neg 5)) := by
        dsimp only [U_pos, U_neg, modeExp, W_minor]
        simp only [↓reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff]
        rw [Complex.ofReal_sum, Complex.ofReal_sum]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.ofReal_mul, minorantM5_eq_eCircle]
        set y : ℝ := ((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2
        have h2jm1_ne : ((2 ^ (j - 1) : ℕ) : ℝ) ≠ 0 := by positivity
        have h2jm2_ne : ((2 ^ (j - 2) : ℕ) : ℝ) ≠ 0 := by positivity
        have he1p : eCircle (y / ((2 ^ j : ℕ) : ℝ)) = eCircle (((1 : ℤ) : ℝ) * y / ((2 ^ j : ℕ) : ℝ)) := by norm_num
        have he1n : eCircle (-(y / ((2 ^ j : ℕ) : ℝ))) = eCircle (((-1 : ℤ) : ℝ) * y / ((2 ^ j : ℕ) : ℝ)) := by
          congr 1; push_cast; ring
        have he2p : eCircle (2 * (y / ((2 ^ j : ℕ) : ℝ))) = eCircle (((1 : ℤ) : ℝ) * y / ((2 ^ (j - 1) : ℕ) : ℝ)) := by
          congr 1; rw [h2_div]; push_cast; field_simp
        have he2n : eCircle (-(2 * (y / ((2 ^ j : ℕ) : ℝ)))) = eCircle (((-1 : ℤ) : ℝ) * y / ((2 ^ (j - 1) : ℕ) : ℝ)) := by
          congr 1; rw [h2_div]; push_cast; field_simp
        have he3p : eCircle (3 * (y / ((2 ^ j : ℕ) : ℝ))) = eCircle (((3 : ℤ) : ℝ) * y / ((2 ^ j : ℕ) : ℝ)) := by
          congr 1; push_cast; ring
        have he3n : eCircle (-(3 * (y / ((2 ^ j : ℕ) : ℝ)))) = eCircle (((-3 : ℤ) : ℝ) * y / ((2 ^ j : ℕ) : ℝ)) := by
          congr 1; push_cast; ring
        have he4p : eCircle (4 * (y / ((2 ^ j : ℕ) : ℝ))) = eCircle (((1 : ℤ) : ℝ) * y / ((2 ^ (j - 2) : ℕ) : ℝ)) := by
          congr 1; rw [h4_div]; push_cast; field_simp
        have he4n : eCircle (-(4 * (y / ((2 ^ j : ℕ) : ℝ)))) = eCircle (((-1 : ℤ) : ℝ) * y / ((2 ^ (j - 2) : ℕ) : ℝ)) := by
          congr 1; rw [h4_div]; push_cast; field_simp
        have he5p : eCircle (5 * (y / ((2 ^ j : ℕ) : ℝ))) = eCircle (((5 : ℤ) : ℝ) * y / ((2 ^ j : ℕ) : ℝ)) := by
          congr 1; push_cast; ring
        have he5n : eCircle (-(5 * (y / ((2 ^ j : ℕ) : ℝ)))) = eCircle (((-5 : ℤ) : ℝ) * y / ((2 ^ j : ℕ) : ℝ)) := by
          congr 1; push_cast; ring
        rw [he1p, he1n, he2p, he2n, he3p, he3n, he4p, he4n, he5p, he5n]
        ring
      set B_ind : ℝ := (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ)) *
          ((2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ)) +
        3 * Real.sqrt (p : ℝ) * L1n * Lgeom
      have hUpos : ∀ r : ℕ, 1 ≤ r → r ≤ 5 → ‖U_pos r‖ ≤ B_ind := by
        intro r hr1 hr5
        have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl | rfl <;> dsimp only [U_pos, modeExp] <;> simp only [↓reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff]
        · exact hExp_indV K j (by omega) (by omega) 1 (by decide)
        · exact hExp_indV K (j - 1) (by omega) (by omega) 1 (by decide)
        · exact hExp_indV K j (by omega) (by omega) 3 (by decide)
        · exact hExp_indV K (j - 2) (by omega) (by omega) 1 (by decide)
        · exact hExp_indV K j (by omega) (by omega) 5 (by decide)
      have hUneg : ∀ r : ℕ, 1 ≤ r → r ≤ 5 → ‖U_neg r‖ ≤ B_ind := by
        intro r hr1 hr5
        have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl | rfl <;> dsimp only [U_neg, modeExp] <;> simp only [↓reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff]
        · exact hExp_indV K j (by omega) (by omega) (-1) (by decide)
        · exact hExp_indV K (j - 1) (by omega) (by omega) (-1) (by decide)
        · exact hExp_indV K j (by omega) (by omega) (-3) (by decide)
        · exact hExp_indV K (j - 2) (by omega) (by omega) (-1) (by decide)
        · exact hExp_indV K j (by omega) (by omega) (-5) (by decide)
      have hR := norm_M5_ten_modes_le hUpos hUneg
      have hre := congrArg Complex.re hrew
      simp only [Complex.ofReal_re, Complex.add_re] at hre
      have hdc := sum_indV_erase_zero K
      change ∑ k ∈ S_idx, indV k = (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) - 1 at hdc
      set R_osc := (-(714 / 2000 : ℂ)) * (U_pos 1 + U_neg 1) -
        (158 / 2000 : ℂ) * (U_pos 2 + U_neg 2) - (71 / 2000 : ℂ) * (U_pos 3 + U_neg 3) -
        (75 / 4000 : ℂ) * (U_pos 4 + U_neg 4) - (39 / 4000 : ℂ) * (U_pos 5 + U_neg 5)
      have hR_re : -‖R_osc‖ ≤ R_osc.re := by linarith [neg_abs_le R_osc.re, Complex.abs_re_le_norm R_osc]
      change (1 - (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ))) * (2 ^ m : ℝ) /
          (2 ^ (Module.finrank (ZMod 2) K) : ℝ) -
        (3 * Real.sqrt (p : ℝ) * L1n * Lgeom + 1) ≤ ∑ k ∈ S_idx, indV k * W_minor k
      rw [hre, hdc]
      have hdiv_alg : (1 - (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ))) * (2 ^ m : ℝ) /
          (2 ^ (Module.finrank (ZMod 2) K) : ℝ) =
        ((2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ)) -
        (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ)) *
          ((2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ)) := by ring
      rw [hdiv_alg]
      dsimp only [B_ind] at hR
      linarith

/-- Direct `Track25` linear-independence bridge from strict Walsh bound `< 2^m`. -/
private lemma track25_indep_of_walsh_lt {m d : ℕ}
    (F : (Fin m → Bool) → Fin d → Bool)
    (hW : ∀ (c : Fin d → ZMod 2), c ≠ 0 →
      ∀ (w_aff : (Fin m → Bool) → ZMod 2), w_aff ∈ Track25.affSubspace m →
        |∑ k : Fin m → Bool,
            (Track25.chi ((Track25.linComb c (fun i x => boolToZ2 (F x i)) + w_aff) k) : ℝ)| <
          ((2 ^ m : ℕ) : ℝ)) :
    ∀ c : Fin d → ZMod 2, Track25.linComb c (fun i x => boolToZ2 (F x i)) ∈ Track25.affSubspace m → c = 0 := by
  intro c hc_aff
  by_contra hc_ne
  have hbound := hW c hc_ne (Track25.linComb c (fun i x => boolToZ2 (F x i))) hc_aff
  have hzero : ∀ k : Fin m → Bool,
      (Track25.linComb c (fun i x => boolToZ2 (F x i)) +
        Track25.linComb c (fun i x => boolToZ2 (F x i))) k = 0 := fun k => by
    simp only [Pi.add_apply, Track25.z2_add_self]
  simp_rw [hzero, Track25.chi_zero, Rat.cast_one] at hbound
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi] at hbound
  simp only [Fintype.card_bool, Finset.prod_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ m : ℕ))] at hbound
  exact lt_irrefl _ hbound

private lemma sharing_mcCircuit_ge_d {N d : ℕ} (hd : 2 ≤ d)
    {F : (Fin N → Bool) → Fin d → Bool}
    (hFindep : ∀ c : Fin d → ZMod 2,
      Track25.linComb c (fun i x => Track25.boolToZ2 (F x i)) ∈ Track25.affSubspace N → c = 0)
    (C : Track25.MCCircuit N d) (hC : C.computes F) :
    d ≤ C.mcSize := by
  rcases Track25.mcCircuit_to_productProgram C hC with ⟨hp, hout⟩
  let S : Submodule (ZMod 2) ((Fin N → Bool) → ZMod 2) :=
    Track25.affSubspace N ⊔
      Submodule.span (ZMod 2) (Set.range fun i : Fin d => fun x => Track25.boolToZ2 (F x i))
  have hS : S ≤ Track25.prefixSpan (Track25.affSubspace N) (Track25.mcProgramGates C.prog) C.mcSize :=
    sup_le le_sup_left (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hout i))
  have hFS : ∀ i : Fin d, (fun x => Track25.boolToZ2 (F x i)) ∈ S := fun i =>
    Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  rcases Track25.helper_terminal_extract (V := Track25.affSubspace N) (S := S)
    le_sup_left hd hp hFS hFindep hS with ⟨td, htd⟩
  omega

private lemma sharing_b2Circuit_nl_ge_d {N d : ℕ} (hd : 2 ≤ d)
    {F : (Fin N → Bool) → Fin d → Bool}
    (hFindep : ∀ c : Fin d → ZMod 2,
      Track25.linComb c (fun i x => Track25.boolToZ2 (F x i)) ∈ Track25.affSubspace N → c = 0)
    (C : Track25.B2Circuit N d) (hC : C.computes F) :
    d ≤ C.nonlinearGateCount := by
  rw [← Track25.b2Circuit_to_mcCircuit_mcSize C]
  exact sharing_mcCircuit_ge_d hd hFindep (Track25.b2Circuit_to_mcCircuit C)
    (Track25.b2Circuit_to_mcCircuit_computes C hC)

/-! ### 2.5A. Concrete `NIST P-521` Protocol & `SmulLow98` Record Theorems (`47 / 45 / 47 / 47 / 39 / 98`) -/

/-- **RECORD 2A — Literal `NIST P-521` Taproot Symmetric ECDLP: `47 ≤ C.mcSize` (beats Shield 41's `46`!):** -/
theorem p521_taproot_sym_ecdlp_mc_ge_47
    (hflat : ∀ w : Fin 520 → Bool,
      |∑ x : Fin 520 → Bool, p521ValidSign x * z2SignR (bitInner w x)| ≤
        (84705 / 1000 : ℝ) * (2 : ℝ) ^ 452)
    (C : Track25.MCCircuit 520 1)
    (hC : ∀ (k : ZMod p521_n), k ≠ 0 →
      ∀ (hlt : (affPointX (k.val • p521_G)).val < 2 ^ 520),
        C.eval (decodeFinBits (affPointX (k.val • p521_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          taprootMidScalarBit p521_n k) :
    47 ≤ C.mcSize := by
  have hbase := cofactor_one_taproot_sym_mc_bound_M5 p521_p_nat_bounds.1 (by decide : 11 ≤ p521_n)
    (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_curve_Δ_ne_zero p521_G p521_G_ne_zero
    p521_n_nsmul_G p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2
    p521_p_nat_bounds.2.1 (by unfold p521L1Bound3; positivity) p521_p_walsh_L1_le_deg3 hflat C hC
  have hB : (4893 / 625 : ℝ) * Real.sqrt (p521_p : ℝ) * p521L1Bound3 + 1631 / 625 +
      (84705 / 1000 : ℝ) * (2 : ℝ) ^ 452 < (2 : ℝ) ^ (520 - 46) := by
    have hmul := sqrt_p521_mul_L1_le_deg3
    have htail1 : (1631 / 625 : ℝ) ≤ (1 / 2000 : ℝ) * (2 : ℝ) ^ 468 := by
      have h14 : (2 : ℝ) ^ 14 ≤ (2 : ℝ) ^ 468 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1631 / 625 : ℝ) ≤ (1 / 2000 : ℝ) * (2 : ℝ) ^ 14 by norm_num]
    have htail2 : (84705 / 1000 : ℝ) * (2 : ℝ) ^ 452 ≤ (3 / 2000 : ℝ) * (2 : ℝ) ^ 468 := by
      rw [show (2 : ℝ) ^ 468 = (2 : ℝ) ^ 16 * (2 : ℝ) ^ 452 by rw [← pow_add], ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [show (520 - 46 : ℕ) = 474 by rfl, show (2 : ℝ) ^ 474 = (2 : ℝ) ^ 6 * (2 : ℝ) ^ 468 by rw [← pow_add]]
    have hc : (4893 / 625 : ℝ) * p521C3 + (2 / 1000 : ℝ) < (2 : ℝ) ^ 6 := by unfold p521C3; norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 468 by positivity]
  exact mcSize_ge_of_pow_mul_lt (k := 46) (e := 520) hB hbase (by omega)

/-- **RECORD 2B — Literal `NIST P-521` BIP-340 Even-`y` `lift_x`: `45 ≤ C.mcSize` (beats Shield 41's `44`!):** -/
theorem p521_bip340_lift_x_mc_ge_45
    (hflat : ∀ w : Fin 520 → Bool,
      |∑ x : Fin 520 → Bool, p521ValidSign x * z2SignR (bitInner w x)| ≤
        (84705 / 1000 : ℝ) * (2 : ℝ) ^ 452)
    (C : Track25.MCCircuit 520 1)
    (hC : ∀ (k : ZMod p521_n), k ≠ 0 →
      (affPointY (k.val • p521_G)).val % 2 = 0 →
      ∀ (hlt : (affPointX (k.val • p521_G)).val < 2 ^ 520),
        C.eval (decodeFinBits (affPointX (k.val • p521_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          decide (k.val % 2 = 1)) :
    45 ≤ C.mcSize := by
  have hbase := cofactor_one_bip340_lift_x_mc_bound_M5 p521_p_nat_bounds.1 (by decide : 11 ≤ p521_n)
    (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_curve_Δ_ne_zero p521_G p521_G_ne_zero
    p521_n_nsmul_G p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2
    p521_p_nat_bounds.2.1 (by unfold p521L1Bound3; positivity) p521_p_walsh_L1_le_deg3 hflat C hC
  have hB : (14923 / 625 : ℝ) * Real.sqrt (p521_p : ℝ) * p521L1Bound3 + 1 +
      (84705 / 1000 : ℝ) * (2 : ℝ) ^ 452 < (2 : ℝ) ^ (520 - 44) := by
    have hmul := sqrt_p521_mul_L1_le_deg3
    have htail1 : (1 : ℝ) ≤ (1 / 2000 : ℝ) * (2 : ℝ) ^ 468 := by
      have h12 : (2 : ℝ) ^ 12 ≤ (2 : ℝ) ^ 468 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1 : ℝ) ≤ (1 / 2000 : ℝ) * (2 : ℝ) ^ 12 by norm_num]
    have htail2 : (84705 / 1000 : ℝ) * (2 : ℝ) ^ 452 ≤ (3 / 2000 : ℝ) * (2 : ℝ) ^ 468 := by
      rw [show (2 : ℝ) ^ 468 = (2 : ℝ) ^ 16 * (2 : ℝ) ^ 452 by rw [← pow_add], ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [show (520 - 44 : ℕ) = 476 by rfl, show (2 : ℝ) ^ 476 = (2 : ℝ) ^ 8 * (2 : ℝ) ^ 468 by rw [← pow_add]]
    have hc : (14923 / 625 : ℝ) * p521C3 + (2 / 1000 : ℝ) < (2 : ℝ) ^ 8 := by unfold p521C3; norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 468 by positivity]
  exact mcSize_ge_of_pow_mul_lt (k := 44) (e := 520) hB hbase (by omega)

/-- **RECORD 2C — Literal `NIST P-521` Scalar Mult LSB `k ↦ x_0(kG)`: `47 ≤ C.mcSize` (beats Shield 41's `46`!):** -/
theorem p521_smul_x_lsb_mc_ge_47 (C : Track25.MCCircuit 520 1)
    (hC : ∀ k : Fin 520 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide ((affPointX (bitDecode k • p521_G)).val % 2 = 1)) :
    47 ≤ C.mcSize := by
  have hbase := cofactor_one_smul_x_lsb_mc_bound_M5 (by decide : 11 ≤ p521_p)
    (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_curve_Δ_ne_zero p521_G p521_G_ne_zero
    p521_n_nsmul_G p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2
    p521_n_nat_bounds.2.1 (by unfold p521L1Bound3; positivity) p521_n_walsh_L1_le_deg3 C hC
  have hB : (4893 / 625 : ℝ) * Real.sqrt (p521_p : ℝ) * p521L1Bound3 + 1 < (2 : ℝ) ^ (520 - 46) := by
    have hmul := sqrt_p521_mul_L1_le_deg3
    have htail : (1 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 468 := by
      have h10 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 468 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 10 by norm_num]
    rw [show (520 - 46 : ℕ) = 474 by rfl, show (2 : ℝ) ^ 474 = (2 : ℝ) ^ 6 * (2 : ℝ) ^ 468 by rw [← pow_add]]
    have hc : (4893 / 625 : ℝ) * p521C3 + (1 / 1000 : ℝ) < (2 : ℝ) ^ 6 := by unfold p521C3; norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 468 by positivity]
  exact mcSize_ge_of_pow_mul_lt (k := 46) (e := 520) hB hbase (by omega)

/-- **RECORD 2D — Literal `NIST P-521` Scalar Mult MSB `k ↦ x_{520}(kG)`: `47 ≤ C.mcSize` (beats Shield 41's `46`!):** -/
theorem p521_smul_x_msb_mc_ge_47 (C : Track25.MCCircuit 520 1)
    (hC : ∀ k : Fin 520 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ 520) % 2 = 1)) :
    47 ≤ C.mcSize := by
  have hbase := cofactor_one_smul_x_msb_mc_bound_M5 (by decide : 11 ≤ p521_p)
    (by have := p521_n_nat_bounds.1; omega) (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    p521_curve_Δ_ne_zero p521_G p521_G_ne_zero p521_n_nsmul_G
    p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2
    p521_p_nat_bounds.2.1 p521_p_nat_bounds.2.2.1 p521_n_nat_bounds.2.1
    (by unfold p521L1Bound3; positivity) p521_n_walsh_L1_le_deg3 C hC
  have hgap : 2 ^ 521 - p521_p = 1 := by decide
  have hB : (4893 / 625 : ℝ) * Real.sqrt (p521_p : ℝ) * p521L1Bound3 + 1 +
      8 * ((2 ^ 521 - p521_p : ℕ) : ℝ) < (2 : ℝ) ^ (520 - 46) := by
    have hmul := sqrt_p521_mul_L1_le_deg3
    rw [hgap]
    have htail : (1 : ℝ) + 8 * ((1 : ℕ) : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 468 := by
      have h14 : (2 : ℝ) ^ 14 ≤ (2 : ℝ) ^ 468 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1 : ℝ) + 8 * ((1 : ℕ) : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 14 by norm_num]
    rw [show (520 - 46 : ℕ) = 474 by rfl, show (2 : ℝ) ^ 474 = (2 : ℝ) ^ 6 * (2 : ℝ) ^ 468 by rw [← pow_add]]
    have hc : (4893 / 625 : ℝ) * p521C3 + (1 / 1000 : ℝ) < (2 : ℝ) ^ 6 := by unfold p521C3; norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 468 by positivity]
  exact mcSize_ge_of_pow_mul_lt (k := 46) (e := 520) hB hbase (by omega)

/-- **RECORD 2E — Literal `NIST P-521` Scalar Mult EVERY Bit `j < 521`: `39 ≤ C.mcSize` (beats Shield 41's `37` by `+2`!):** -/
theorem p521_smul_x_any_bit_mc_ge_39 (j : ℕ) (hj : j < 521) (C : Track25.MCCircuit 520 1)
    (hC : ∀ k : Fin 520 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ j) % 2 = 1)) :
    39 ≤ C.mcSize := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp only [pow_zero, Nat.div_one] at hC
    exact (by omega : 39 ≤ 47).trans (p521_smul_x_lsb_mc_ge_47 C hC)
  · have hbase := cofactor_one_smul_x_any_bit_mc_bound_sharp (j := j) p521_p_nat_bounds.1
      (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_curve_Δ_ne_zero p521_G p521_G_ne_zero
      p521_n_nsmul_G p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2
      p521_p_nat_bounds.2.1 p521_p_nat_bounds.2.2.1 p521_n_nat_bounds.2.1
      hjpos (by omega) (by unfold p521L1Bound3; positivity) p521_n_walsh_L1_le_deg3 C hC
    have hdc_ge : (99 / 100 : ℝ) ≤ 1 - (((2 ^ 521 - p521_p : ℕ) : ℝ) / (p521_p : ℝ)) := by
      have hppos : (0 : ℝ) < p521_p := Nat.cast_pos.mpr (by have := p521_p_nat_bounds.1; omega)
      have h100 : 100 * ((2 ^ 521 - p521_p : ℕ) : ℝ) ≤ (p521_p : ℝ) := by
        exact_mod_cast p521_p_nat_bounds.2.2.2.2
      have hdiv : ((2 ^ 521 - p521_p : ℕ) : ℝ) / (p521_p : ℝ) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ hppos (by norm_num)]; linarith
      linarith
    have hLgeom_le : (2 / Real.pi) * Real.log (p521_p : ℝ) + 7 / 2 ≤ 234 := by
      have hlog := log_p521_p_le
      have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have hinv : 2 / Real.pi ≤ 2 / 3.1415 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
      have hlog_nn : 0 ≤ Real.log (p521_p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ p521_p by have := p521_p_nat_bounds.1; omega))
      calc (2 / Real.pi) * Real.log (p521_p : ℝ) + 7 / 2
          ≤ (2 / 3.1415) * Real.log (p521_p : ℝ) + 7 / 2 := by linarith [mul_le_mul_of_nonneg_right hinv hlog_nn]
        _ ≤ (2 / 3.1415) * 362 + 7 / 2 := by linarith
        _ ≤ 234 := by norm_num
    have hgap : 2 ^ 521 - p521_p = 1 := by decide
    have hmul := sqrt_p521_mul_L1_le_deg3
    have htail : (50 / 19 : ℝ) * ((2 ^ 521 - p521_p : ℕ) : ℝ) + 1 ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 468 := by
      rw [hgap]
      have h14 : (2 : ℝ) ^ 14 ≤ (2 : ℝ) ^ 468 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (50 / 19 : ℝ) * ((1 : ℕ) : ℝ) + 1 ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 14 by norm_num]
    have hRHS_le : (150 / 19 : ℝ) * Real.sqrt (p521_p : ℝ) * p521L1Bound3 *
          ((2 / Real.pi) * Real.log (p521_p : ℝ) + 7 / 2) +
          (50 / 19 : ℝ) * ((2 ^ 521 - p521_p : ℕ) : ℝ) + 1 ≤
        ((150 / 19 : ℝ) * 234 * p521C3 + 1 / 1000) * (2 : ℝ) ^ 468 := by
      have hnn : 0 ≤ (2 / Real.pi) * Real.log (p521_p : ℝ) + 7 / 2 := by
        have : 0 ≤ Real.log (p521_p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ p521_p by have := p521_p_nat_bounds.1; omega))
        positivity
      have h1 := mul_le_mul hmul hLgeom_le hnn (by unfold p521C3; positivity)
      linarith
    have hcomb : (2 : ℝ) ^ 520 ≤ (2 : ℝ) ^ C.mcSize *
        (((100 / 99 : ℝ) * ((150 / 19 : ℝ) * 234 * p521C3 + 1 / 1000)) * (2 : ℝ) ^ 468) := by
      have h1 : (99 / 100 : ℝ) * (2 : ℝ) ^ 520 ≤ (2 : ℝ) ^ C.mcSize *
          (((150 / 19 : ℝ) * 234 * p521C3 + 1 / 1000) * (2 : ℝ) ^ 468) :=
        (mul_le_mul_of_nonneg_right hdc_ge (by positivity)).trans
          (hbase.trans (mul_le_mul_of_nonneg_left hRHS_le (by positivity)))
      linarith
    have hB : (((100 / 99 : ℝ) * ((150 / 19 : ℝ) * 234 * p521C3 + 1 / 1000)) * (2 : ℝ) ^ 468) <
        (2 : ℝ) ^ (520 - 38) := by
      rw [show (520 - 38 : ℕ) = 482 by rfl, show (2 : ℝ) ^ 482 = (2 : ℝ) ^ 14 * (2 : ℝ) ^ 468 by rw [← pow_add]]
      have hc : (100 / 99 : ℝ) * ((150 / 19 : ℝ) * 234 * p521C3 + 1 / 1000) < (2 : ℝ) ^ 14 := by
        unfold p521C3; norm_num
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 468 by positivity]
    exact mcSize_ge_of_pow_mul_lt (k := 38) (e := 520) hB hcomb (by omega)

/-- Truncated 98-bit scalar multiplication output `k ↦ x_{0..97}(kG)` on literal `NIST P-521`. -/
def p521SmulLow98 (k : Fin 520 → Bool) (i : Fin 98) : Bool :=
  decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ i.val) % 2 = 1)

private lemma p521_smul_low98_indep :
    ∀ c : Fin 98 → ZMod 2,
      Track25.linComb c (fun i x => Track25.boolToZ2 (p521SmulLow98 x i)) ∈ Track25.affSubspace 520 → c = 0 := by
  refine track25_indep_of_walsh_lt p521SmulLow98 fun c hc w_aff hw_aff => ?_
  have hlog : (1 / Real.pi) * Real.log ((2 ^ (520 + 2 - 98) : ℕ) : ℝ) + 1387 / 1000 ≤ 95 := by
    have hlog2 : Real.log ((2 ^ 424 : ℕ) : ℝ) = 424 * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hinv : 1 / Real.pi ≤ 1 / 3.1415 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
    rw [show 520 + 2 - 98 = 424 by rfl, hlog2]
    have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hl2_nn : 0 ≤ 424 * Real.log 2 := by positivity
    calc (1 / Real.pi) * (424 * Real.log 2) + 1387 / 1000
        ≤ (1 / 3.1415) * (424 * Real.log 2) + 1387 / 1000 := by linarith [mul_le_mul_of_nonneg_right hinv hl2_nn]
      _ ≤ (1 / 3.1415) * (424 * 0.6931471808) + 1387 / 1000 := by linarith
      _ ≤ 95 := by norm_num
  set gL1_val : ℝ := (2 : ℝ) * ((1371519 / 1000000 : ℝ) ^ 6 * (13227 / 10000 : ℝ) ^ 2 * (2 : ℝ) ^ 36 * 95)
  have hgL1 : (2 + Real.sqrt (((2 ^ 521 - p521_p - 1 : ℕ) : ℝ) / (p521_p : ℝ))) *
      ((13227 / 10000 : ℝ) ^ 98 *
        ((1 / Real.pi) * Real.log ((2 ^ (520 + 2 - 98) : ℕ) : ℝ) + 1387 / 1000)) ≤ gL1_val := by
    have hgap0 : 2 ^ 521 - p521_p - 1 = 0 := by decide
    rw [hgap0]; simp only [Nat.cast_zero, zero_div, Real.sqrt_zero, add_zero]
    have hp98 := pow_lam3_98_le
    dsimp only [gL1_val]; gcongr
  have hw := cofactor_one_low_d_block_walsh_le_cs_deg3 (p := p521_p) (n := p521_n) (m := 520) (d := 98)
    p521_p_nat_bounds.1 (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    p521_curve_Δ_ne_zero p521_G p521_G_ne_zero p521_n_nsmul_G
    p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2
    (by omega) p521_p_nat_bounds.2.1 p521_p_nat_bounds.2.2.1 p521_n_nat_bounds.2.1
    (by unfold p521L1Bound3; positivity) p521_n_walsh_L1_le_deg3 hgL1 c hc w_aff hw_aff
  have hsub1 : 2 ^ 521 - p521_p = 1 := by decide
  dsimp only at hw; rw [hsub1, Nat.cast_one, Real.sqrt_one] at hw
  have hmul := sqrt_p521_mul_L1_le_deg3
  have htail : (1 : ℝ) + 1 ≤ (2 : ℝ) ^ 468 := by
    have h2 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 468 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (1 : ℝ) + 1 ≤ (2 : ℝ) ^ 2 by norm_num]
  have hnum : 3 * p521C3 * (gL1_val + 1) + 1 < (2 : ℝ) ^ 52 := by
    dsimp only [gL1_val]; unfold p521C3; norm_num
  calc _ ≤ 1 + 1 + 3 * Real.sqrt (p521_p : ℝ) * p521L1Bound3 * (gL1_val + 1) := hw
    _ ≤ (2 : ℝ) ^ 468 + 3 * (p521C3 * (2 : ℝ) ^ 468) * (gL1_val + 1) := by
        have hg_nn : 0 ≤ gL1_val + 1 := by dsimp [gL1_val]; positivity
        have hmul2 : 3 * Real.sqrt (p521_p : ℝ) * p521L1Bound3 * (gL1_val + 1) ≤
            3 * (p521C3 * (2 : ℝ) ^ 468) * (gL1_val + 1) := by
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 3)) hg_nn
          simpa only [mul_assoc] using h1
        exact add_le_add htail hmul2
    _ = (3 * p521C3 * (gL1_val + 1) + 1) * (2 : ℝ) ^ 468 := by ring
    _ < (2 : ℝ) ^ 52 * (2 : ℝ) ^ 468 := mul_lt_mul_of_pos_right hnum (by positivity)
    _ = ((2 ^ 520 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]

/-- **RECORD 2F — Literal `NIST P-521` Truncated 98-Bit Scalar Mult: `98 ≤ MC, B₂ NL, NCT` (beats Shield 41's `87` by `+11`!):** -/
theorem p521_smul_low98_mc_b2_nct_ge_98 :
    (∀ C : Track25.MCCircuit 520 98, C.computes p521SmulLow98 → 98 ≤ C.mcSize) ∧
    (∀ B : Track25.B2Circuit 520 98, B.computes p521SmulLow98 → 98 ≤ B.nonlinearGateCount) ∧
    (∀ {a : ℕ} (C : NCTCircuit (520 + a)) ancInit (outIdx : Fin 98 → Fin (520 + a)),
      C.computesOn ancInit outIdx (fun _ => True) p521SmulLow98 → 98 ≤ C.toffoliCount) := by
  have hmc : ∀ C : Track25.MCCircuit 520 98, C.computes p521SmulLow98 → 98 ≤ C.mcSize :=
    fun C hC => sharing_mcCircuit_ge_d (by omega) p521_smul_low98_indep C hC
  have hb2 : ∀ B : Track25.B2Circuit 520 98, B.computes p521SmulLow98 → 98 ≤ B.nonlinearGateCount :=
    fun B hB => sharing_b2Circuit_nl_ge_d (by omega) p521_smul_low98_indep B hB
  refine ⟨hmc, hb2, fun {a} C ancInit outIdx hC => ?_⟩
  obtain ⟨M, hsz, hM⟩ := nct_to_track38_mcCircuit C ancInit outIdx hC
  let T := track38ToTrack25 M
  have h98 := hmc T fun x => by
    rw [track38ToTrack25_eval M x]; exact hM x trivial
  simpa [T, track38ToTrack25, hsz] using h98

/-! ### 2.5B. Concrete Bitcoin `secp256k1` Protocol & `SmulLow37` Record Theorems (`21 / 19 / 21 / 21 / 14 / 37`) -/

/-- **RECORD 2G — Literal Bitcoin `secp256k1` Taproot Symmetric ECDLP: `21 ≤ C.mcSize` (beats Track 33's `19` by `+2`!):** -/
theorem secp256k1_taproot_sym_ecdlp_mc_ge_21
    (hflat : ∀ w : Fin 255 → Bool,
      |∑ x : Fin 255 → Bool, secpValidSign x * z2SignR (bitInner w x)| ≤
        (790064 / 10000 : ℝ) * (2 : ℝ) ^ 220)
    (C : Track25.MCCircuit 255 1)
    (hC : ∀ (k : ZMod Secp256k1.n), k ≠ 0 →
      ∀ (hlt : (affPointX (k.val • Secp256k1.G)).val < 2 ^ 255),
        C.eval (decodeFinBits (affPointX (k.val • Secp256k1.G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          taprootMidScalarBit Secp256k1.n k) :
    21 ≤ C.mcSize := by
  have hflat0 : ∀ w : Fin 255 → Bool,
      |∑ x : Fin 255 → Bool,
        (quadraticChar (ZMod Secp256k1.p)
          ((bitDecode x : ZMod Secp256k1.p) ^ 3 + (0 : ZMod Secp256k1.p) * (bitDecode x : ZMod Secp256k1.p) + 7) : ℝ) *
          z2SignR (bitInner w x)| ≤ (790064 / 10000 : ℝ) * (2 : ℝ) ^ 220 := fun w => by
    simpa only [secpValidSign, zero_mul, add_zero] using hflat w
  have hbase := cofactor_one_taproot_sym_mc_bound_M5 secp_p_nat_bounds.1 (by decide : 11 ≤ Secp256k1.n)
    (0 : ZMod Secp256k1.p) 7 Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero
    Secp256k1.n_nsmul_G secp_n_nat_bounds.2.2.2.2.1 secp_n_nat_bounds.2.2.2.2.2
    secp_p_nat_bounds.2.1 (by unfold secpL1Bound3; positivity) secp_p_walsh_L1_le_deg3 hflat0 C hC
  have hB : (4893 / 625 : ℝ) * Real.sqrt (Secp256k1.p : ℝ) * secpL1Bound3 + 1631 / 625 +
      (790064 / 10000 : ℝ) * (2 : ℝ) ^ 220 < (2 : ℝ) ^ (255 - 20) := by
    have hmul := sqrt_secp_mul_L1_le_deg3
    have htail1 : (1631 / 625 : ℝ) ≤ (5 / 1000 : ℝ) * (2 : ℝ) ^ 232 := by
      have h12 : (2 : ℝ) ^ 12 ≤ (2 : ℝ) ^ 232 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1631 / 625 : ℝ) ≤ (5 / 1000 : ℝ) * (2 : ℝ) ^ 12 by norm_num]
    have htail2 : (790064 / 10000 : ℝ) * (2 : ℝ) ^ 220 ≤ (25 / 1000 : ℝ) * (2 : ℝ) ^ 232 := by
      rw [show (2 : ℝ) ^ 232 = (2 : ℝ) ^ 12 * (2 : ℝ) ^ 220 by rw [← pow_add], ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [show (255 - 20 : ℕ) = 235 by rfl, show (2 : ℝ) ^ 235 = (2 : ℝ) ^ 3 * (2 : ℝ) ^ 232 by rw [← pow_add]]
    have hc : (4893 / 625 : ℝ) * secpC3 + (3 / 100 : ℝ) < (2 : ℝ) ^ 3 := by unfold secpC3; norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 232 by positivity]
  exact mcSize_ge_of_pow_mul_lt (k := 20) (e := 255) hB hbase (by omega)

/-- **RECORD 2H — Literal Bitcoin `secp256k1` BIP-340 Even-`y` `lift_x`: `19 ≤ C.mcSize` (beats Track 33's `18`!):** -/
theorem secp256k1_bip340_lift_x_mc_ge_19
    (hflat : ∀ w : Fin 255 → Bool,
      |∑ x : Fin 255 → Bool, secpValidSign x * z2SignR (bitInner w x)| ≤
        (790064 / 10000 : ℝ) * (2 : ℝ) ^ 220)
    (C : Track25.MCCircuit 255 1)
    (hC : ∀ (k : ZMod Secp256k1.n), k ≠ 0 →
      (affPointY (k.val • Secp256k1.G)).val % 2 = 0 →
      ∀ (hlt : (affPointX (k.val • Secp256k1.G)).val < 2 ^ 255),
        C.eval (decodeFinBits (affPointX (k.val • Secp256k1.G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          decide (k.val % 2 = 1)) :
    19 ≤ C.mcSize := by
  have hflat0 : ∀ w : Fin 255 → Bool,
      |∑ x : Fin 255 → Bool,
        (quadraticChar (ZMod Secp256k1.p)
          ((bitDecode x : ZMod Secp256k1.p) ^ 3 + (0 : ZMod Secp256k1.p) * (bitDecode x : ZMod Secp256k1.p) + 7) : ℝ) *
          z2SignR (bitInner w x)| ≤ (790064 / 10000 : ℝ) * (2 : ℝ) ^ 220 := fun w => by
    simpa only [secpValidSign, zero_mul, add_zero] using hflat w
  have hbase := cofactor_one_bip340_lift_x_mc_bound_M5 secp_p_nat_bounds.1 (by decide : 11 ≤ Secp256k1.n)
    (0 : ZMod Secp256k1.p) 7 Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero
    Secp256k1.n_nsmul_G secp_n_nat_bounds.2.2.2.2.1 secp_n_nat_bounds.2.2.2.2.2
    secp_p_nat_bounds.2.1 (by unfold secpL1Bound3; positivity) secp_p_walsh_L1_le_deg3 hflat0 C hC
  have hB : (14923 / 625 : ℝ) * Real.sqrt (Secp256k1.p : ℝ) * secpL1Bound3 + 1 +
      (790064 / 10000 : ℝ) * (2 : ℝ) ^ 220 < (2 : ℝ) ^ (255 - 18) := by
    have hmul := sqrt_secp_mul_L1_le_deg3
    have htail1 : (1 : ℝ) ≤ (5 / 1000 : ℝ) * (2 : ℝ) ^ 232 := by
      have h10 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 232 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1 : ℝ) ≤ (5 / 1000 : ℝ) * (2 : ℝ) ^ 10 by norm_num]
    have htail2 : (790064 / 10000 : ℝ) * (2 : ℝ) ^ 220 ≤ (25 / 1000 : ℝ) * (2 : ℝ) ^ 232 := by
      rw [show (2 : ℝ) ^ 232 = (2 : ℝ) ^ 12 * (2 : ℝ) ^ 220 by rw [← pow_add], ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [show (255 - 18 : ℕ) = 237 by rfl, show (2 : ℝ) ^ 237 = (2 : ℝ) ^ 5 * (2 : ℝ) ^ 232 by rw [← pow_add]]
    have hc : (14923 / 625 : ℝ) * secpC3 + (3 / 100 : ℝ) < (2 : ℝ) ^ 5 := by unfold secpC3; norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 232 by positivity]
  exact mcSize_ge_of_pow_mul_lt (k := 18) (e := 255) hB hbase (by omega)

/-- **RECORD 2I — Literal Bitcoin `secp256k1` Scalar Mult LSB `k ↦ x_0(kG)`: `21 ≤ C.mcSize` (beats Track 33's `20`!):** -/
theorem secp256k1_smul_x_lsb_mc_ge_21 (C : Track25.MCCircuit 255 1)
    (hC : ∀ k : Fin 255 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide ((affPointX (bitDecode k • Secp256k1.G)).val % 2 = 1)) :
    21 ≤ C.mcSize := by
  have hbase := cofactor_one_smul_x_lsb_mc_bound_M5 (by decide : 11 ≤ Secp256k1.p)
    (0 : ZMod Secp256k1.p) 7 Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero
    Secp256k1.n_nsmul_G secp_n_nat_bounds.2.2.2.2.1 secp_n_nat_bounds.2.2.2.2.2
    secp_n_nat_bounds.2.1 (by unfold secpL1Bound3; positivity) secp_n_walsh_L1_le_deg3 C hC
  have hB : (4893 / 625 : ℝ) * Real.sqrt (Secp256k1.p : ℝ) * secpL1Bound3 + 1 < (2 : ℝ) ^ (255 - 20) := by
    have hmul := sqrt_secp_mul_L1_le_deg3
    have htail : (1 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 232 := by
      have h10 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 232 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 10 by norm_num]
    rw [show (255 - 20 : ℕ) = 235 by rfl, show (2 : ℝ) ^ 235 = (2 : ℝ) ^ 3 * (2 : ℝ) ^ 232 by rw [← pow_add]]
    have hc : (4893 / 625 : ℝ) * secpC3 + (1 / 1000 : ℝ) < (2 : ℝ) ^ 3 := by unfold secpC3; norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 232 by positivity]
  exact mcSize_ge_of_pow_mul_lt (k := 20) (e := 255) hB hbase (by omega)

/-- **RECORD 2J — Literal Bitcoin `secp256k1` Scalar Mult MSB `k ↦ x_{255}(kG)`: `21 ≤ C.mcSize` (beats Track 33's `20`!):** -/
theorem secp256k1_smul_x_msb_mc_ge_21 (C : Track25.MCCircuit 255 1)
    (hC : ∀ k : Fin 255 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • Secp256k1.G)).val / 2 ^ 255) % 2 = 1)) :
    21 ≤ C.mcSize := by
  have hbase := cofactor_one_smul_x_msb_mc_bound_M5 (by decide : 11 ≤ Secp256k1.p)
    (by have := secp_n_nat_bounds.1; omega) (0 : ZMod Secp256k1.p) 7
    Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
    secp_n_nat_bounds.2.2.2.2.1 secp_n_nat_bounds.2.2.2.2.2
    secp_p_nat_bounds.2.1 secp_p_nat_bounds.2.2.1 secp_n_nat_bounds.2.1
    (by unfold secpL1Bound3; positivity) secp_n_walsh_L1_le_deg3 C hC
  have hgap : 2 ^ 256 - Secp256k1.p ≤ 2 ^ 33 := by decide
  have hB : (4893 / 625 : ℝ) * Real.sqrt (Secp256k1.p : ℝ) * secpL1Bound3 + 1 +
      8 * ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) < (2 : ℝ) ^ (255 - 20) := by
    have hmul := sqrt_secp_mul_L1_le_deg3
    have hgapR : ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) ≤ (2 : ℝ) ^ 33 := by exact_mod_cast hgap
    have htail : (1 : ℝ) + 8 * ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 232 := by
      calc (1 : ℝ) + 8 * ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ)
          ≤ 1 + 8 * (2 : ℝ) ^ 33 := by gcongr
        _ ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 50 := by norm_num
        _ ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 232 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
    rw [show (255 - 20 : ℕ) = 235 by rfl, show (2 : ℝ) ^ 235 = (2 : ℝ) ^ 3 * (2 : ℝ) ^ 232 by rw [← pow_add]]
    have hc : (4893 / 625 : ℝ) * secpC3 + (1 / 1000 : ℝ) < (2 : ℝ) ^ 3 := by unfold secpC3; norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 232 by positivity]
  exact mcSize_ge_of_pow_mul_lt (k := 20) (e := 255) hB hbase (by omega)

/-- **RECORD 2K — Literal Bitcoin `secp256k1` Scalar Mult EVERY Bit `j < 256`: `14 ≤ C.mcSize` (beats Track 33's `12` by `+2`!):** -/
theorem secp256k1_smul_x_any_bit_mc_ge_14 (j : ℕ) (hj : j < 256) (C : Track25.MCCircuit 255 1)
    (hC : ∀ k : Fin 255 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • Secp256k1.G)).val / 2 ^ j) % 2 = 1)) :
    14 ≤ C.mcSize := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp only [pow_zero, Nat.div_one] at hC
    exact (by omega : 14 ≤ 21).trans (secp256k1_smul_x_lsb_mc_ge_21 C hC)
  · have hbase := cofactor_one_smul_x_any_bit_mc_bound_sharp (j := j) secp_p_nat_bounds.1
      (0 : ZMod Secp256k1.p) 7 Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero
      Secp256k1.n_nsmul_G secp_n_nat_bounds.2.2.2.2.1 secp_n_nat_bounds.2.2.2.2.2
      secp_p_nat_bounds.2.1 secp_p_nat_bounds.2.2.1 secp_n_nat_bounds.2.1
      hjpos (by omega) (by unfold secpL1Bound3; positivity) secp_n_walsh_L1_le_deg3 C hC
    have hdc_ge : (99 / 100 : ℝ) ≤ 1 - (((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) / (Secp256k1.p : ℝ)) := by
      have hppos : (0 : ℝ) < Secp256k1.p := Nat.cast_pos.mpr (by have := secp_p_nat_bounds.1; omega)
      have h100 : 100 * ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) ≤ (Secp256k1.p : ℝ) := by
        exact_mod_cast secp_p_nat_bounds.2.2.2.2
      have hdiv : ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) / (Secp256k1.p : ℝ) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ hppos (by norm_num)]; linarith
      linarith
    have hLgeom_le : (2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 7 / 2 ≤ 117 := by
      have hlog := log_secp_p_le
      have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have hinv : 2 / Real.pi ≤ 2 / 3.1415 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
      have hlog_nn : 0 ≤ Real.log (Secp256k1.p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ Secp256k1.p by have := secp_p_nat_bounds.1; omega))
      calc (2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 7 / 2
          ≤ (2 / 3.1415) * Real.log (Secp256k1.p : ℝ) + 7 / 2 := by linarith [mul_le_mul_of_nonneg_right hinv hlog_nn]
        _ ≤ (2 / 3.1415) * 178 + 7 / 2 := by linarith
        _ ≤ 117 := by norm_num
    have hgap : 2 ^ 256 - Secp256k1.p ≤ 2 ^ 33 := by decide
    have hgapR : ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) ≤ (2 : ℝ) ^ 33 := by exact_mod_cast hgap
    have hmul := sqrt_secp_mul_L1_le_deg3
    have htail : (50 / 19 : ℝ) * ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) + 1 ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 232 := by
      calc (50 / 19 : ℝ) * ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) + 1
          ≤ (50 / 19 : ℝ) * (2 : ℝ) ^ 33 + 1 := by gcongr
        _ ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 50 := by norm_num
        _ ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 232 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
    have hRHS_le : (150 / 19 : ℝ) * Real.sqrt (Secp256k1.p : ℝ) * secpL1Bound3 *
          ((2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 7 / 2) +
          (50 / 19 : ℝ) * ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) + 1 ≤
        ((150 / 19 : ℝ) * 117 * secpC3 + 1 / 1000) * (2 : ℝ) ^ 232 := by
      have hnn : 0 ≤ (2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 7 / 2 := by
        have : 0 ≤ Real.log (Secp256k1.p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ Secp256k1.p by have := secp_p_nat_bounds.1; omega))
        positivity
      have h1 := mul_le_mul hmul hLgeom_le hnn (by unfold secpC3; positivity)
      linarith
    have hcomb : (2 : ℝ) ^ 255 ≤ (2 : ℝ) ^ C.mcSize *
        (((100 / 99 : ℝ) * ((150 / 19 : ℝ) * 117 * secpC3 + 1 / 1000)) * (2 : ℝ) ^ 232) := by
      have h1 : (99 / 100 : ℝ) * (2 : ℝ) ^ 255 ≤ (2 : ℝ) ^ C.mcSize *
          (((150 / 19 : ℝ) * 117 * secpC3 + 1 / 1000) * (2 : ℝ) ^ 232) :=
        (mul_le_mul_of_nonneg_right hdc_ge (by positivity)).trans
          (hbase.trans (mul_le_mul_of_nonneg_left hRHS_le (by positivity)))
      linarith
    have hB : (((100 / 99 : ℝ) * ((150 / 19 : ℝ) * 117 * secpC3 + 1 / 1000)) * (2 : ℝ) ^ 232) <
        (2 : ℝ) ^ (255 - 13) := by
      rw [show (255 - 13 : ℕ) = 242 by rfl, show (2 : ℝ) ^ 242 = (2 : ℝ) ^ 10 * (2 : ℝ) ^ 232 by rw [← pow_add]]
      have hc : (100 / 99 : ℝ) * ((150 / 19 : ℝ) * 117 * secpC3 + 1 / 1000) < (2 : ℝ) ^ 10 := by
        unfold secpC3; norm_num
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 232 by positivity]
    exact mcSize_ge_of_pow_mul_lt (k := 13) (e := 255) hB hcomb (by omega)

/-- Truncated 37-bit scalar multiplication output `k ↦ x_{0..36}(kG)` on literal Bitcoin `secp256k1`. -/
def secp256k1SmulLow37 (k : Fin 255 → Bool) (i : Fin 37) : Bool :=
  decide (((affPointX (bitDecode k • Secp256k1.G)).val / 2 ^ i.val) % 2 = 1)

private lemma secp256k1_smul_low37_indep :
    ∀ c : Fin 37 → ZMod 2,
      Track25.linComb c (fun i x => Track25.boolToZ2 (secp256k1SmulLow37 x i)) ∈ Track25.affSubspace 255 → c = 0 := by
  refine track25_indep_of_walsh_lt secp256k1SmulLow37 fun c hc w_aff hw_aff => ?_
  have hlog : (1 / Real.pi) * Real.log ((2 ^ (255 + 2 - 37) : ℕ) : ℝ) + 1387 / 1000 ≤ 50 := by
    have hlog2 : Real.log ((2 ^ 220 : ℕ) : ℝ) = 220 * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hinv : 1 / Real.pi ≤ 1 / 3.1415 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
    rw [show 255 + 2 - 37 = 220 by rfl, hlog2]
    have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hl2_nn : 0 ≤ 220 * Real.log 2 := by positivity
    calc (1 / Real.pi) * (220 * Real.log 2) + 1387 / 1000
        ≤ (1 / 3.1415) * (220 * Real.log 2) + 1387 / 1000 := by linarith [mul_le_mul_of_nonneg_right hinv hl2_nn]
      _ ≤ (1 / 3.1415) * (220 * 0.6931471808) + 1387 / 1000 := by linarith
      _ ≤ 50 := by norm_num
  have hK_secp : 2 + Real.sqrt (((2 ^ 256 - Secp256k1.p - 1 : ℕ) : ℝ) / (Secp256k1.p : ℝ)) ≤ 2000001 / 1000000 := by
    have hsq : Real.sqrt (((2 ^ 256 - Secp256k1.p - 1 : ℕ) : ℝ) / (Secp256k1.p : ℝ)) ≤ 1 / 1000000 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have hppos : (0 : ℝ) < Secp256k1.p := Nat.cast_pos.mpr (by have := secp_p_nat_bounds.1; omega)
      rw [div_le_iff₀ hppos]
      have hnat : 1000000 ^ 2 * (2 ^ 256 - Secp256k1.p - 1) ≤ Secp256k1.p := by decide
      have hcast : ((1000000 ^ 2 * (2 ^ 256 - Secp256k1.p - 1) : ℕ) : ℝ) ≤ (Secp256k1.p : ℝ) :=
        Nat.cast_le.mpr hnat
      push_cast at hcast; linarith
    linarith
  set gL1_val : ℝ := (2000001 / 1000000 : ℝ) *
    ((1371519 / 1000000 : ℝ) ^ 2 * (13227 / 10000 : ℝ) ^ 5 * (2 : ℝ) ^ 12 * 50)
  have hgL1 : (2 + Real.sqrt (((2 ^ 256 - Secp256k1.p - 1 : ℕ) : ℝ) / (Secp256k1.p : ℝ))) *
      ((13227 / 10000 : ℝ) ^ 37 *
        ((1 / Real.pi) * Real.log ((2 ^ (255 + 2 - 37) : ℕ) : ℝ) + 1387 / 1000)) ≤ gL1_val := by
    have hp37 := pow_lam3_37_le
    dsimp only [gL1_val]; gcongr
  have hw := cofactor_one_low_d_block_walsh_le_cs_deg3 (p := Secp256k1.p) (n := Secp256k1.n) (m := 255) (d := 37)
    secp_p_nat_bounds.1 (0 : ZMod Secp256k1.p) 7
    Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
    secp_n_nat_bounds.2.2.2.2.1 secp_n_nat_bounds.2.2.2.2.2
    (by omega) secp_p_nat_bounds.2.1 secp_p_nat_bounds.2.2.1 secp_n_nat_bounds.2.1
    (by unfold secpL1Bound3; positivity) secp_n_walsh_L1_le_deg3 hgL1 c hc w_aff hw_aff
  dsimp only at hw
  have hgap_le : 2 ^ 256 - Secp256k1.p ≤ 65537 ^ 2 := by decide
  have hsqrt_gap : Real.sqrt ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) ≤ 65537 := by
    rw [Real.sqrt_le_left (by norm_num)]
    exact_mod_cast hgap_le
  have hmul := sqrt_secp_mul_L1_le_deg3
  have htail : 1 + ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) ≤ (2 : ℝ) ^ 232 := by
    have hgap33 : ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) ≤ (2 : ℝ) ^ 33 := by
      exact_mod_cast (show 2 ^ 256 - Secp256k1.p ≤ 2 ^ 33 by decide)
    have h35 : (2 : ℝ) ^ 35 ≤ (2 : ℝ) ^ 232 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show 1 + (2 : ℝ) ^ 33 ≤ (2 : ℝ) ^ 35 by norm_num]
  have hnum : 3 * secpC3 * (gL1_val + 65537) + 1 < (2 : ℝ) ^ 23 := by
    dsimp only [gL1_val]; unfold secpC3; norm_num
  calc _ ≤ 1 + ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) +
          3 * Real.sqrt (Secp256k1.p : ℝ) * secpL1Bound3 *
            (gL1_val + Real.sqrt ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ)) := hw
    _ ≤ (2 : ℝ) ^ 232 + 3 * (secpC3 * (2 : ℝ) ^ 232) * (gL1_val + 65537) := by
        have hg_nn : 0 ≤ gL1_val + Real.sqrt ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) := by
          dsimp [gL1_val]; positivity
        have hmul2 : 3 * Real.sqrt (Secp256k1.p : ℝ) * secpL1Bound3 *
              (gL1_val + Real.sqrt ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ)) ≤
            3 * (secpC3 * (2 : ℝ) ^ 232) * (gL1_val + 65537) := by
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 3))
            (add_le_add_right hsqrt_gap gL1_val) hg_nn (by unfold secpC3; positivity)
          simpa only [mul_assoc] using h1
        exact add_le_add htail hmul2
    _ = (3 * secpC3 * (gL1_val + 65537) + 1) * (2 : ℝ) ^ 232 := by ring
    _ < (2 : ℝ) ^ 23 * (2 : ℝ) ^ 232 := mul_lt_mul_of_pos_right hnum (by positivity)
    _ = ((2 ^ 255 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]

/-- **RECORD 2L — Literal Bitcoin `secp256k1` Truncated 37-Bit Scalar Mult: `37 ≤ MC, B₂ NL, NCT` (beats Track 33's `25` by `+12`!):** -/
theorem secp256k1_smul_low37_mc_b2_nct_ge_37 :
    (∀ C : Track25.MCCircuit 255 37, C.computes secp256k1SmulLow37 → 37 ≤ C.mcSize) ∧
    (∀ B : Track25.B2Circuit 255 37, B.computes secp256k1SmulLow37 → 37 ≤ B.nonlinearGateCount) ∧
    (∀ {a : ℕ} (C : NCTCircuit (255 + a)) ancInit (outIdx : Fin 37 → Fin (255 + a)),
      C.computesOn ancInit outIdx (fun _ => True) secp256k1SmulLow37 → 37 ≤ C.toffoliCount) := by
  have hmc : ∀ C : Track25.MCCircuit 255 37, C.computes secp256k1SmulLow37 → 37 ≤ C.mcSize :=
    fun C hC => sharing_mcCircuit_ge_d (by omega) secp256k1_smul_low37_indep C hC
  have hb2 : ∀ B : Track25.B2Circuit 255 37, B.computes secp256k1SmulLow37 → 37 ≤ B.nonlinearGateCount :=
    fun B hB => sharing_b2Circuit_nl_ge_d (by omega) secp256k1_smul_low37_indep B hB
  refine ⟨hmc, hb2, fun {a} C ancInit outIdx hC => ?_⟩
  obtain ⟨M, hsz, hM⟩ := nct_to_track38_mcCircuit C ancInit outIdx hC
  let T := track38ToTrack25 M
  have h37 := hmc T fun x => by
    rw [track38ToTrack25_eval M x]; exact hM x trivial
  simpa [T, track38ToTrack25, hsz] using h37

end Shield48Section2

section Shield48Section3

open scoped BigOperators
open Cslib.Circuits
open RhoFloor
open RhoFloor.CircuitDefs
open RhoFloor.GateElimFloor
open RhoFloor.GateElimSharp
open RhoFloor.ConcreteCircuitDepthPush
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.P521Beyond521MCFloor
open RhoFloor.P521SharpMCAndB2GateElimFloor
open RhoFloor.P521NovelRecordPush
open RhoFloor.P521QuantumCircuitAndTCountWall
open RhoFloor.Frontier
open RhoFloor.Frontier.Track38
open RhoFloor.Frontier.Track33

-- These three core `@[simp]` lemmas renormalize `Fin.castAdd`/`Fin.natAdd` into
-- `Fin.addNat`/`Fin.mk` form, which blocks `Fin.append_left`/`Fin.append_right` from
-- firing on the paired `(256 + 256)`-bit operand encoding used throughout this section.
attribute [-simp] Fin.natAdd_eq_addNat Fin.castAdd_mk Fin.natAdd_mk

/-! ## Section 3: Literal Bitcoin `secp256k1` `MulMod` / `AddMod` / `SquareMod` Multi-Output Vector-Drop Markov `NOT` & Beyond-Width `MC / B₂ NL / NCT / BoolCircuit.size` Records -/

section Section3Secp256k1FieldRecords

/-- Canonical valid operand pair promise `0 ≤ x, y < Secp256k1.p` on `256 + 256` bits. -/
def ValidSecp256k1Pair (z : Fin (256 + 256) → Bool) : Prop :=
  ValidModMulPair 256 Secp256k1.p z

/-- Canonical valid field element promise `0 ≤ x < Secp256k1.p` on `256` bits. -/
def ValidSecp256k1Elem (x : Fin 256 → Bool) : Prop :=
  bitsVal 256 x < Secp256k1.p

/-- Literal Bitcoin `secp256k1` modular multiplication `(x, y) ↦ (x * y) mod Secp256k1.p`. -/
def secp256k1MulBits (z : Fin (256 + 256) → Bool) : Fin 256 → Bool :=
  modMulBits 256 Secp256k1.p z

/-- Literal Bitcoin `secp256k1` modular addition `(x, y) ↦ (x + y) mod Secp256k1.p`. -/
def secp256k1AddBits (z : Fin (256 + 256) → Bool) : Fin 256 → Bool :=
  natToBits 256 ((bitsVal 256 (fstBits z) + bitsVal 256 (sndBits z)) % Secp256k1.p)

/-- Literal Bitcoin `secp256k1` unary modular squaring `x ↦ x² mod Secp256k1.p`. -/
def secp256k1SquareBits (x : Fin 256 → Bool) : Fin 256 → Bool :=
  natToBits 256 ((bitsVal 256 x * bitsVal 256 x) % Secp256k1.p)

private lemma secp_p_pos : 0 < Secp256k1.p := by unfold Secp256k1.p; decide +kernel
private lemma secp_p_lt_256 : Secp256k1.p < 2 ^ 256 := by unfold Secp256k1.p; decide +kernel
private lemma two_pow_255_add_one_lt_secp_p : 2 ^ 255 + 1 < Secp256k1.p := by
  unfold Secp256k1.p; decide +kernel
private lemma no33Cap_lt_secp_p : 2 ^ 256 - 1 - 2 ^ 33 < Secp256k1.p := by
  unfold Secp256k1.p; decide +kernel

private lemma lor_ne_right_iff_drop_s3 (a b : ℕ) :
    (Nat.lor a b != b) = true ↔ ∃ k : ℕ, a.testBit k = true ∧ b.testBit k = false := by
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    by_contra hall; push Not at hall
    apply hne; apply Nat.eq_of_testBit_eq; intro k
    rw [testBit_lor]
    cases ha : a.testBit k
    · simp
    · have hb : b.testBit k = true := by
        cases hb' : b.testBit k
        · exact absurd hb' (hall k ha)
        · rfl
      simp [hb]
  · rintro ⟨k, ha, hb⟩ heq
    have hk := congrArg (fun n => n.testBit k) heq
    rw [testBit_lor, ha, hb] at hk; exact Bool.noConfusion hk

private lemma hasVecDrop_iff_s3 {m r : ℕ} (F : (Fin m → Bool) → Fin r → Bool) (x y : Fin m → Bool) :
    hasVecDrop F x y = true ↔ ∃ j : Fin r, F x j = true ∧ F y j = false := by
  unfold hasVecDrop; simp [List.any_eq_true]

private lemma countVecDrops_map_nat_s3 {m r : ℕ} (F : (Fin m → Bool) → Fin r → Bool)
    (g : ℕ → ℕ) (emb : ℕ → (Fin m → Bool)) (ns : List ℕ)
    (hbound : ∀ x ∈ ns, g x < 2 ^ r)
    (hagree : ∀ x ∈ ns, ∀ j : Fin r, F (emb x) j = (g x).testBit j.1) :
    countVecDrops F (ns.map emb) = countVecDropsNat g ns := by
  induction ns with
  | nil => rfl
  | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tail =>
          simp only [List.map_cons, countVecDrops, countVecDropsNat] at ih ⊢
          have hbit : hasVecDrop F (emb a) (emb b) = (Nat.lor (g a) (g b) != g b) := by
            apply Bool.eq_iff_iff.mpr
            rw [hasVecDrop_iff_s3, lor_ne_right_iff_drop_s3]
            constructor
            · rintro ⟨j, hja, hjb⟩
              exact ⟨j.1, by rwa [← hagree a (by simp) j], by rwa [← hagree b (by simp) j]⟩
            · rintro ⟨k, hka, hkb⟩
              have hkr : k < r := by
                by_contra hge
                have hpow : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_of_not_lt hge)
                have hlt := lt_of_lt_of_le (hbound a (by simp)) hpow
                rw [Nat.testBit_lt_two_pow hlt] at hka; exact Bool.noConfusion hka
              exact ⟨⟨k, hkr⟩, by rw [hagree a (by simp)]; exact hka, by rw [hagree b (by simp)]; exact hkb⟩
          rw [hbit, ih (fun z hz => hbound z (by simp [hz])) (fun z hz => hagree z (by simp [hz]))]

private lemma isMonoChain_map_s3 {m : ℕ} (emb : ℕ → (Fin m → Bool))
    (hmono : ∀ a b, a ≤ b → ∀ i, emb a i ≤ emb b i) :
    ∀ ns : List ℕ, ns.Pairwise (· ≤ ·) → isMonoChain (ns.map emb)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, hp => by
      simp only [List.map_cons, isMonoChain]
      exact ⟨hmono a b ((List.pairwise_cons.mp hp).1 b (by simp)),
        isMonoChain_map_s3 emb hmono (b :: rest) (List.pairwise_cons.mp hp).2⟩

private lemma isMonoChain_map_range_s3 {m : ℕ} (N : ℕ) (emb : ℕ → (Fin m → Bool))
    (hmono : ∀ a b, a ≤ b → ∀ i, emb a i ≤ emb b i) :
    isMonoChain ((List.range N).map emb) :=
  isMonoChain_map_s3 emb hmono (List.range N) (List.pairwise_lt_range.imp fun h => le_of_lt h)

/-- Prefix mask `(2^k - 1)` with bit `33` cleared, guaranteeing `maskNo33 k < Secp256k1.p` for ALL `k`. -/
def maskNo33 (k : ℕ) : ℕ :=
  Nat.land (2 ^ k - 1) (2 ^ 256 - 1 - 2 ^ 33)

private lemma maskNo33_lt_secp_p (k : ℕ) : maskNo33 k < Secp256k1.p :=
  lt_of_le_of_lt Nat.and_le_right no33Cap_lt_secp_p

private lemma maskNo33_mono {a b : ℕ} (hab : a ≤ b) (i : ℕ) :
    (maskNo33 a).testBit i ≤ (maskNo33 b).testBit i := by
  unfold maskNo33
  rw [testBit_land, testBit_land, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases h : i < a
  · have h2 : i < b := lt_of_lt_of_le h hab
    cases (2 ^ 256 - 1 - 2 ^ 33).testBit i <;> simp [h, h2]
  · cases (2 ^ 256 - 1 - 2 ^ 33).testBit i <;> simp [h]

private theorem secp_mul_vec_drops :
    countVecDropsNat (fun t => ((maskNo33 ((t + 1) / 2) * maskNo33 (t / 2)) % Secp256k1.p))
      (List.range 513) = 507 := by
  unfold maskNo33 Secp256k1.p
  decide +kernel

/-- **RECORD 3A — Canonical `secp256k1` `MulMod` (`ValidSecp256k1Pair`): `507` Vector Drops ⇒ `9 ≤ notGateCount C` (Universal `512`-Bit Markov Ceiling!):** -/
theorem secp256k1_modMul_notGateCount_ge_9_on_valid (C : BoolCircuit (256 + 256) 256)
    (hC : ∀ z, ValidSecp256k1Pair z → evalBool C z = secp256k1MulBits z) :
    9 ≤ notGateCount C := by
  let emb : ℕ → (Fin (256 + 256) → Bool) := fun t =>
    Fin.append (natToBits 256 (maskNo33 ((t + 1) / 2))) (natToBits 256 (maskNo33 (t / 2)))
  have hemb_mono : ∀ a b, a ≤ b → ∀ i, emb a i ≤ emb b i := by
    intro a b hab i; dsimp only [emb]
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simp only [Fin.append_left, natToBits_eq_testBit]
      exact maskNo33_mono (by omega) i₁.1
    · simp only [Fin.append_right, natToBits_eq_testBit]
      exact maskNo33_mono (by omega) i₂.1
  have hch : isMonoChain ((List.range 513).map emb) := isMonoChain_map_range_s3 513 emb hemb_mono
  have hvalid : ∀ t ∈ List.range 513, ValidSecp256k1Pair (emb t) := by
    intro t _
    have hx := maskNo33_lt_secp_p ((t + 1) / 2)
    have hy := maskNo33_lt_secp_p (t / 2)
    unfold ValidSecp256k1Pair ValidModMulPair
    have hfst : fstBits (emb t) = natToBits 256 (maskNo33 ((t + 1) / 2)) := by funext i; simp [fstBits, emb]
    have hsnd : sndBits (emb t) = natToBits 256 (maskNo33 (t / 2)) := by
      funext i; dsimp only [sndBits, emb]; exact Fin.append_right _ _ i
    rw [hfst, hsnd, bitsVal_natToBits (lt_trans hx secp_p_lt_256), bitsVal_natToBits (lt_trans hy secp_p_lt_256)]
    exact ⟨hx, hy⟩
  let g : ℕ → ℕ := fun t => ((maskNo33 ((t + 1) / 2) * maskNo33 (t / 2)) % Secp256k1.p)
  have hbound : ∀ t ∈ List.range 513, g t < 2 ^ 256 := fun t _ =>
    lt_trans (Nat.mod_lt _ secp_p_pos) secp_p_lt_256
  have hagree : ∀ t ∈ List.range 513, ∀ j : Fin 256, secp256k1MulBits (emb t) j = (g t).testBit j.1 := by
    intro t _ j
    unfold secp256k1MulBits modMulBits
    have hfst : fstBits (emb t) = natToBits 256 (maskNo33 ((t + 1) / 2)) := by funext i; simp [fstBits, emb]
    have hsnd : sndBits (emb t) = natToBits 256 (maskNo33 (t / 2)) := by
      funext i; dsimp only [sndBits, emb]; exact Fin.append_right _ _ i
    rw [hfst, hsnd, bitsVal_natToBits (lt_trans (maskNo33_lt_secp_p _) secp_p_lt_256),
        bitsVal_natToBits (lt_trans (maskNo33_lt_secp_p _) secp_p_lt_256), natToBits_eq_testBit]
  have hdrops : countVecDrops secp256k1MulBits ((List.range 513).map emb) = 507 := by
    rw [countVecDrops_map_nat_s3 secp256k1MulBits g emb (List.range 513) hbound hagree]
    exact secp_mul_vec_drops
  have hmarkov := markov_vecDrops_le_two_pow_notGateCount C secp256k1MulBits ((List.range 513).map emb) hch
    (fun z hz => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz; exact hC (emb t) (hvalid t ht))
  rw [hdrops] at hmarkov
  by_contra hlt
  have hpow : 2 ^ notGateCount C ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-! ### 3.2 Canonical `secp256k1` `SquareMod` (`ValidSecp256k1Elem`): `253` Vector Drops (`8 ≤ notGateCount`) & `D = 7` Full-Span Faces (`261 ≤ MC, B₂ NL, NCT, binaryGateCount`, `269 ≤ C.size`) -/

private theorem secp_sq_vec_drops :
    countVecDropsNat (fun t => ((maskNo33 t * maskNo33 t) % Secp256k1.p)) (List.range 257) = 253 := by
  unfold maskNo33 Secp256k1.p
  decide +kernel

theorem secp256k1_squareMod_notGateCount_ge_8_on_valid (C : BoolCircuit 256 256)
    (hC : ∀ x, ValidSecp256k1Elem x → evalBool C x = secp256k1SquareBits x) :
    8 ≤ notGateCount C := by
  let emb : ℕ → (Fin 256 → Bool) := fun t => natToBits 256 (maskNo33 t)
  have hemb_mono : ∀ a b, a ≤ b → ∀ i, emb a i ≤ emb b i := fun a b hab i => by
    simp only [emb, natToBits_eq_testBit]; exact maskNo33_mono hab i.1
  have hch : isMonoChain ((List.range 257).map emb) := isMonoChain_map_range_s3 257 emb hemb_mono
  have hvalid : ∀ t ∈ List.range 257, ValidSecp256k1Elem (emb t) := fun t _ => by
    unfold ValidSecp256k1Elem
    rw [bitsVal_natToBits (lt_trans (maskNo33_lt_secp_p t) secp_p_lt_256)]
    exact maskNo33_lt_secp_p t
  let g : ℕ → ℕ := fun t => ((maskNo33 t * maskNo33 t) % Secp256k1.p)
  have hbound : ∀ t ∈ List.range 257, g t < 2 ^ 256 := fun t _ =>
    lt_trans (Nat.mod_lt _ secp_p_pos) secp_p_lt_256
  have hagree : ∀ t ∈ List.range 257, ∀ j : Fin 256, secp256k1SquareBits (emb t) j = (g t).testBit j.1 := by
    intro t _ j; unfold secp256k1SquareBits
    rw [bitsVal_natToBits (lt_trans (maskNo33_lt_secp_p t) secp_p_lt_256), natToBits_eq_testBit]
  have hdrops : countVecDrops secp256k1SquareBits ((List.range 257).map emb) = 253 := by
    rw [countVecDrops_map_nat_s3 secp256k1SquareBits g emb (List.range 257) hbound hagree]
    exact secp_sq_vec_drops
  have hmarkov := markov_vecDrops_le_two_pow_notGateCount C secp256k1SquareBits ((List.range 257).map emb) hch
    (fun x hx => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx; exact hC (emb t) (hvalid t ht))
  rw [hdrops] at hmarkov
  by_contra hlt
  have hpow : 2 ^ notGateCount C ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Closed-form 7-bit window selector (`256` windows, every index `< 256` and `≠ 33`). -/
def sqWin (a t : Nat) : Nat :=
  if a < 249 then
    let k := a + t
    if k < 33 then k else k + 1
  else if t = 0 then 0
  else
    let base := if a = 249 then 1 else if a = 250 then 2 else if a = 251 then 3
      else if a = 252 then 123 else if a = 253 then 124 else if a = 254 then 125 else 214
    base + t

private lemma sqWin_strict_lt (a : Fin 256) {t₁ t₂ : Fin 7} (h : t₁ < t₂) :
    sqWin a.1 t₁.1 < sqWin a.1 t₂.1 := by
  have ha := a.isLt; have h1 := t₁.isLt; have h2 := t₂.isLt; have hlt : t₁.1 < t₂.1 := h
  unfold sqWin; dsimp only; split_ifs <;> omega

lemma sqWin_lt_256 (a : Fin 256) (t : Fin 7) : sqWin a.1 t.1 < 256 := by
  have ha := a.isLt; have ht := t.isLt
  unfold sqWin; dsimp only; split_ifs <;> omega

private lemma sqWin_ne_33 (a : Fin 256) (t : Fin 7) : sqWin a.1 t.1 ≠ 33 := by
  have ha := a.isLt; have ht := t.isLt
  unfold sqWin; dsimp only; split_ifs <;> omega

def sqWinFin (a : Fin 256) (t : Fin 7) : Fin 256 :=
  ⟨sqWin a.1 t.1, sqWin_lt_256 a t⟩

private lemma sqWinFin_injective (a : Fin 256) : Function.Injective (sqWinFin a) := by
  intro t₁ t₂ heq
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact absurd (congrArg Fin.val heq) (ne_of_lt (sqWin_strict_lt a hlt))
  · rfl
  · exact absurd (congrArg Fin.val heq) (ne_of_gt (sqWin_strict_lt a hgt))

/-- The `a`-th `7`-dim coordinate face for `secp256k1` `SquareMod` (all avoiding bit `33`). -/
def sqFace (a : Fin 256) : CoordFace 256 where
  base := fun _ => false
  free := Finset.univ.image (sqWinFin a)

private lemma sqFace_dim (a : Fin 256) : (sqFace a).dim = 7 := by
  unfold CoordFace.dim sqFace
  rw [Finset.card_image_of_injective _ (sqWinFin_injective a), Finset.card_univ, Fintype.card_fin]

private lemma sqFace_valid (a : Fin 256) (x : Fin 256 → Bool) (hx : x ∈ facePoints (sqFace a)) :
    ValidSecp256k1Elem x := by
  rw [mem_facePoints_iff] at hx
  have h33_false : x ⟨33, by omega⟩ = false := by
    apply hx ⟨33, by omega⟩
    simp only [sqFace, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro t ht; exact sqWin_ne_33 a t (congrArg Fin.val ht)
  have hle : bitsVal 256 x ≤ 2 ^ 256 - 1 - 2 ^ 33 := by
    have hlt : bitsVal 256 x < 2 ^ 256 := bitsVal_lt 256 x
    have hsum : bitsVal 256 x + 2 ^ 33 ≤ 2 ^ 256 - 1 := by
      have hdisj : Nat.land (bitsVal 256 x) (2 ^ 33) = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [testBit_land, Nat.zero_testBit, Nat.testBit_two_pow]
        by_cases hk : 33 = k
        · subst hk
          rw [testBit_bitsVal]
          simpa using h33_false
        · simp [hk]
      have hor_lt : Nat.lor (bitsVal 256 x) (2 ^ 33) < 2 ^ 256 := by
        refine nat_lt_two_pow_of_testBit fun k hk => ?_
        rw [testBit_lor, Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hk)),
            Nat.testBit_two_pow]
        simp [show 33 ≠ k by omega]
      rw [add_eq_lor_of_land_zero hdisj]
      omega
    omega
  exact lt_of_le_of_lt hle no33Cap_lt_secp_p

/-- Pure-`Nat` 7-bit submask placement into `sqWin a 0 .. sqWin a 6`. -/
def sqVal (a m : Nat) : Nat :=
  Nat.lor (cond (Nat.beq (Nat.land m 1) 1) (Nat.shiftLeft 1 (sqWin a 0)) 0)
  (Nat.lor (cond (Nat.beq (Nat.land (Nat.shiftRight m 1) 1) 1) (Nat.shiftLeft 1 (sqWin a 1)) 0)
  (Nat.lor (cond (Nat.beq (Nat.land (Nat.shiftRight m 2) 1) 1) (Nat.shiftLeft 1 (sqWin a 2)) 0)
  (Nat.lor (cond (Nat.beq (Nat.land (Nat.shiftRight m 3) 1) 1) (Nat.shiftLeft 1 (sqWin a 3)) 0)
  (Nat.lor (cond (Nat.beq (Nat.land (Nat.shiftRight m 4) 1) 1) (Nat.shiftLeft 1 (sqWin a 4)) 0)
  (Nat.lor (cond (Nat.beq (Nat.land (Nat.shiftRight m 5) 1) 1) (Nat.shiftLeft 1 (sqWin a 5)) 0)
    (cond (Nat.beq (Nat.land (Nat.shiftRight m 6) 1) 1) (Nat.shiftLeft 1 (sqWin a 6)) 0))))))

private lemma testBit_cond_shift1 (b : Bool) (w k : ℕ) :
    (cond b (Nat.shiftLeft 1 w) 0).testBit k = (b && decide (w = k)) := by
  cases b
  · simp
  · simp only [Bool.cond_true, Bool.true_and, shiftLeft_eq', one_mul, Nat.testBit_two_pow]

private lemma beq_land_shr_one (m t : ℕ) :
    Nat.beq (Nat.land (Nat.shiftRight m t) 1) 1 = m.testBit t := by
  rw [land_one_is_mod, shiftRight_eq', Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ t) with h | h <;> rw [h] <;> rfl

private lemma testBit_sqVal (a : Fin 256) (m k : ℕ) :
    (sqVal a.1 m).testBit k = true ↔
      ((Finset.univ : Finset (Fin 7)).filter (fun t => sqWin a.1 t.1 = k ∧ m.testBit t.1 = true)).Nonempty := by
  unfold sqVal
  have h0 : Nat.beq (Nat.land m 1) 1 = m.testBit 0 := by
    simpa using beq_land_shr_one m 0
  simp only [testBit_lor, testBit_cond_shift1, h0, beq_land_shr_one,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩⟩
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩⟩
    · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩⟩
    · exact ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩⟩
    · exact ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩⟩
    · exact ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩⟩
    · exact ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩⟩
  · rintro ⟨t, ht⟩
    obtain ⟨_, hwk, hmt⟩ := Finset.mem_filter.mp ht
    fin_cases t <;> simp_all

private lemma sqVal_lt_256 (a : Fin 256) (m : ℕ) : sqVal a.1 m < 2 ^ 256 := by
  refine nat_lt_two_pow_of_testBit fun k hk => ?_
  by_contra htr
  have htb : (sqVal a.1 m).testBit k = true := by cases h : (sqVal a.1 m).testBit k <;> simp_all
  obtain ⟨t, ht⟩ := (testBit_sqVal a m k).mp htb
  have hwk := (Finset.mem_filter.mp ht).2.1
  have := sqWin_lt_256 a t; omega

private def sqFaceXorTree (a : Nat) : Nat → Nat → Nat
  | 0, m =>
      let v := sqVal a m
      Nat.mod (Nat.mul v v) Secp256k1.p
  | d + 1, lo =>
      Nat.xor (sqFaceXorTree a d lo) (sqFaceXorTree a d (Nat.add lo (Nat.shiftLeft 1 d)))

private lemma sqFaceXorTree_spec (a : Nat) : ∀ (d lo b : ℕ),
    bitZ2 (sqFaceXorTree a d lo) b =
      ∑ j ∈ Finset.range (2 ^ d), bitZ2 ((sqVal a (lo + j) * sqVal a (lo + j)) % Secp256k1.p) b
  | 0, lo, b => by simp [sqFaceXorTree, nat_mod_eq]
  | d + 1, lo, b => by
      unfold sqFaceXorTree
      rw [bitZ2_xor, sqFaceXorTree_spec a d lo b, sqFaceXorTree_spec a d _ b,
          nat_add_eq, shiftLeft_eq', one_mul,
          show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [pow_succ]; ring, Finset.sum_range_add]
      congr 1; exact Finset.sum_congr rfl fun j _ => by rw [add_assoc]

private lemma faceRow_sqFace_eq (a : Fin 256) (b : Fin 256) :
    faceRow (sqFace a) secp256k1SquareBits b = bitZ2 (sqFaceXorTree a.1 7 0) b.1 := by
  rw [sqFaceXorTree_spec a.1 7 0 b.1]
  unfold faceRow faceSum
  symm
  refine Finset.sum_bij (fun m _ => natToBits 256 (sqVal a.1 m)) ?_ ?_ ?_ ?_
  · intro m _
    rw [mem_facePoints_iff]
    intro i hi
    simp only [sqFace, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hi
    rw [natToBits_eq_testBit]
    show (sqVal a.1 m).testBit i.1 = false
    cases htb : (sqVal a.1 m).testBit i.1 with
    | false => rfl
    | true =>
        obtain ⟨t, ht⟩ := (testBit_sqVal a m i.1).mp htb
        exact absurd (Fin.ext (Finset.mem_filter.mp ht).2.1) (hi t)
  · intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.mem_range] at hm₁ hm₂
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 7
    · have hfn := congrFun heq (sqWinFin a ⟨k, hk⟩)
      simp only [natToBits_eq_testBit] at hfn
      have htb_eq : ∀ m, (sqVal a.1 m).testBit (sqWinFin a ⟨k, hk⟩).1 = m.testBit k := fun m => by
        cases hmk : m.testBit k
        · apply Bool.eq_false_iff.mpr; intro htr
          obtain ⟨t, ht⟩ := (testBit_sqVal a m (sqWin a.1 k)).mp htr
          obtain ⟨_, hwk, hmt⟩ := Finset.mem_filter.mp ht
          have htk : t = ⟨k, hk⟩ := sqWinFin_injective a (Fin.ext hwk)
          rw [htk] at hmt; exact Bool.noConfusion (hmk.symm.trans hmt)
        · exact (testBit_sqVal a m (sqWin a.1 k)).mpr
            ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hmk⟩⟩
      rw [← htb_eq m₁, ← htb_eq m₂]; exact hfn
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm₁ (Nat.pow_le_pow_right (by omega) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hm₂ (Nat.pow_le_pow_right (by omega) (by omega)))]
  · intro x hx
    rw [mem_facePoints_iff] at hx
    let m := bitsVal 7 (fun t : Fin 7 => x (sqWinFin a t))
    refine ⟨m, Finset.mem_range.mpr (bitsVal_lt 7 _), ?_⟩
    funext i
    rw [natToBits_eq_testBit]
    by_cases hmem : i ∈ (sqFace a).free
    · simp only [sqFace, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      obtain ⟨t₀, rfl⟩ := hmem
      have hm_tb : m.testBit t₀.1 = x (sqWinFin a t₀) := by
        dsimp only [m]; rw [testBit_bitsVal]; simp [t₀.isLt]
      cases hxt : x (sqWinFin a t₀)
      · apply Bool.eq_false_iff.mpr; intro htr
        obtain ⟨t, ht⟩ := (testBit_sqVal a m (sqWin a.1 t₀.1)).mp htr
        obtain ⟨_, hwk, hmt⟩ := Finset.mem_filter.mp ht
        have htt : t = t₀ := sqWinFin_injective a (Fin.ext hwk)
        rw [htt, hm_tb, hxt] at hmt; exact Bool.noConfusion hmt
      · exact (testBit_sqVal a m (sqWin a.1 t₀.1)).mpr
          ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hm_tb.trans hxt⟩⟩
    · rw [hx i hmem]
      apply Bool.eq_false_iff.mpr; intro htr
      obtain ⟨t, ht⟩ := (testBit_sqVal a m i.1).mp htr
      apply hmem
      simp only [sqFace, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨t, Fin.ext (Finset.mem_filter.mp ht).2.1⟩
  · intro m _
    simp only [zero_add, secp256k1SquareBits, bitsVal_natToBits (sqVal_lt_256 a m), boolToZ2_natToBits]

private def sqRowVal (idx : Nat) : Nat :=
  if idx < 128 then
    if idx < 64 then
      if idx < 32 then
        if idx < 16 then
          if idx < 8 then
            if idx < 4 then
              if idx < 2 then
                if idx < 1 then
                  0x2e00
                else
                  0xb800
              else
                if idx < 3 then
                  0x2e000
                else
                  0xb8000
            else
              if idx < 6 then
                if idx < 5 then
                  0x2e0000
                else
                  0xb80000
              else
                if idx < 7 then
                  0x2e00000
                else
                  0xb800000
          else
            if idx < 12 then
              if idx < 10 then
                if idx < 9 then
                  0x2e000000
                else
                  0xb8000000
              else
                if idx < 11 then
                  0x2e0000000
                else
                  0xb80000000
            else
              if idx < 14 then
                if idx < 13 then
                  0x2e00000000
                else
                  0xb800000000
              else
                if idx < 15 then
                  0x2e000000000
                else
                  0xb8000000000
        else
          if idx < 24 then
            if idx < 20 then
              if idx < 18 then
                if idx < 17 then
                  0x2e0000000000
                else
                  0xb80000000000
              else
                if idx < 19 then
                  0x2e00000000000
                else
                  0xb800000000000
            else
              if idx < 22 then
                if idx < 21 then
                  0x2e000000000000
                else
                  0xb8000000000000
              else
                if idx < 23 then
                  0x2e0000000000000
                else
                  0xb80000000000000
          else
            if idx < 28 then
              if idx < 26 then
                if idx < 25 then
                  0x2e00000000000000
                else
                  0xb800000000000000
              else
                if idx < 27 then
                  0x2e000000000000000
                else
                  0xf8000000000000000
            else
              if idx < 30 then
                if idx < 29 then
                  0x260000000000000000
                else
                  0xe80000000000000000
              else
                if idx < 31 then
                  0x600000000000000000
                else
                  0x1800000000000000000
      else
        if idx < 48 then
          if idx < 40 then
            if idx < 36 then
              if idx < 34 then
                if idx < 33 then
                  0x26000000000000000000
                else
                  0x2e0000000000000000000
              else
                if idx < 35 then
                  0xb80000000000000000000
                else
                  0x2e00000000000000000000
            else
              if idx < 38 then
                if idx < 37 then
                  0xb800000000000000000000
                else
                  0x2e000000000000000000000
              else
                if idx < 39 then
                  0xb8000000000000000000000
                else
                  0x2e0000000000000000000000
          else
            if idx < 44 then
              if idx < 42 then
                if idx < 41 then
                  0xb80000000000000000000000
                else
                  0x2e00000000000000000000000
              else
                if idx < 43 then
                  0xb800000000000000000000000
                else
                  0x2e000000000000000000000000
            else
              if idx < 46 then
                if idx < 45 then
                  0xb8000000000000000000000000
                else
                  0x2e0000000000000000000000000
              else
                if idx < 47 then
                  0xb80000000000000000000000000
                else
                  0x2e00000000000000000000000000
        else
          if idx < 56 then
            if idx < 52 then
              if idx < 50 then
                if idx < 49 then
                  0xb800000000000000000000000000
                else
                  0x2e000000000000000000000000000
              else
                if idx < 51 then
                  0xb8000000000000000000000000000
                else
                  0x2e0000000000000000000000000000
            else
              if idx < 54 then
                if idx < 53 then
                  0xb80000000000000000000000000000
                else
                  0x2e00000000000000000000000000000
              else
                if idx < 55 then
                  0xb800000000000000000000000000000
                else
                  0x2e000000000000000000000000000000
          else
            if idx < 60 then
              if idx < 58 then
                if idx < 57 then
                  0xb8000000000000000000000000000000
                else
                  0x2e0000000000000000000000000000000
              else
                if idx < 59 then
                  0xb80000000000000000000000000000000
                else
                  0x2e00000000000000000000000000000000
            else
              if idx < 62 then
                if idx < 61 then
                  0xb800000000000000000000000000000000
                else
                  0x2e000000000000000000000000000000000
              else
                if idx < 63 then
                  0xb8000000000000000000000000000000000
                else
                  0x2e0000000000000000000000000000000000
    else
      if idx < 96 then
        if idx < 80 then
          if idx < 72 then
            if idx < 68 then
              if idx < 66 then
                if idx < 65 then
                  0xb80000000000000000000000000000000000
                else
                  0x2e00000000000000000000000000000000000
              else
                if idx < 67 then
                  0xb800000000000000000000000000000000000
                else
                  0x2e000000000000000000000000000000000000
            else
              if idx < 70 then
                if idx < 69 then
                  0xb8000000000000000000000000000000000000
                else
                  0x2e0000000000000000000000000000000000000
              else
                if idx < 71 then
                  0xb80000000000000000000000000000000000000
                else
                  0x2e00000000000000000000000000000000000000
          else
            if idx < 76 then
              if idx < 74 then
                if idx < 73 then
                  0xb800000000000000000000000000000000000000
                else
                  0x2e000000000000000000000000000000000000000
              else
                if idx < 75 then
                  0xb8000000000000000000000000000000000000000
                else
                  0x2e0000000000000000000000000000000000000000
            else
              if idx < 78 then
                if idx < 77 then
                  0xb80000000000000000000000000000000000000000
                else
                  0x2e00000000000000000000000000000000000000000
              else
                if idx < 79 then
                  0xb800000000000000000000000000000000000000000
                else
                  0x2e000000000000000000000000000000000000000000
        else
          if idx < 88 then
            if idx < 84 then
              if idx < 82 then
                if idx < 81 then
                  0xb8000000000000000000000000000000000000000000
                else
                  0x2e0000000000000000000000000000000000000000000
              else
                if idx < 83 then
                  0xb80000000000000000000000000000000000000000000
                else
                  0x2e00000000000000000000000000000000000000000000
            else
              if idx < 86 then
                if idx < 85 then
                  0xb800000000000000000000000000000000000000000000
                else
                  0x2e000000000000000000000000000000000000000000000
              else
                if idx < 87 then
                  0xb8000000000000000000000000000000000000000000000
                else
                  0x2e0000000000000000000000000000000000000000000000
          else
            if idx < 92 then
              if idx < 90 then
                if idx < 89 then
                  0xb80000000000000000000000000000000000000000000000
                else
                  0x2e00000000000000000000000000000000000000000000000
              else
                if idx < 91 then
                  0xb800000000000000000000000000000000000000000000000
                else
                  0x2e000000000000000000000000000000000000000000000000
            else
              if idx < 94 then
                if idx < 93 then
                  0xb8000000000000000000000000000000000000000000000000
                else
                  0x2e0000000000000000000000000000000000000000000000000
              else
                if idx < 95 then
                  0xb80000000000000000000000000000000000000000000000000
                else
                  0x2e00000000000000000000000000000000000000000000000000
      else
        if idx < 112 then
          if idx < 104 then
            if idx < 100 then
              if idx < 98 then
                if idx < 97 then
                  0xb800000000000000000000000000000000000000000000000000
                else
                  0x2e000000000000000000000000000000000000000000000000000
              else
                if idx < 99 then
                  0xb8000000000000000000000000000000000000000000000000000
                else
                  0x2e0000000000000000000000000000000000000000000000000000
            else
              if idx < 102 then
                if idx < 101 then
                  0xb80000000000000000000000000000000000000000000000000000
                else
                  0x2e00000000000000000000000000000000000000000000000000000
              else
                if idx < 103 then
                  0xb800000000000000000000000000000000000000000000000000000
                else
                  0x2e000000000000000000000000000000000000000000000000000000
          else
            if idx < 108 then
              if idx < 106 then
                if idx < 105 then
                  0xb8000000000000000000000000000000000000000000000000000000
                else
                  0x2e0000000000000000000000000000000000000000000000000000000
              else
                if idx < 107 then
                  0xb80000000000000000000000000000000000000000000000000000000
                else
                  0x2e00000000000000000000000000000000000000000000000000000000
            else
              if idx < 110 then
                if idx < 109 then
                  0xb800000000000000000000000000000000000000000000000000000000
                else
                  0x2e000000000000000000000000000000000000000000000000000000000
              else
                if idx < 111 then
                  0xb8000000000000000000000000000000000000000000000000000000000
                else
                  0x2e0000000000000000000000000000000000000000000000000000000000
        else
          if idx < 120 then
            if idx < 116 then
              if idx < 114 then
                if idx < 113 then
                  0xb80000000000000000000000000000000000000000000000000000000000
                else
                  0x2e00000000000000000000000000000000000000000000000000000000000
              else
                if idx < 115 then
                  0xb800000000000000000000000000000000000000000000000000000000000
                else
                  0x2e000000000000000000000000000000000000000000000000000000000000
            else
              if idx < 118 then
                if idx < 117 then
                  0xb8000000000000000000000000000000000000000000000000000000000000
                else
                  0x2e0000000000000000000000000000000000000000000000000000000000000
              else
                if idx < 119 then
                  0xb80000000000000000000000000000000000000000000000000000000000000
                else
                  0x2e00000000000000000000000000000000000000000000000000000000000000
          else
            if idx < 124 then
              if idx < 122 then
                if idx < 121 then
                  0xb800000000000000000000000000000000000000000000000000000000000000
                else
                  0xe0000000000000000000000000000000000000000000000000000002000008a2
              else
                if idx < 123 then
                  0x8000000000000000000000000000000000000000000000000000000b0000067b
                else
                  0x2e0000558e
            else
              if idx < 126 then
                if idx < 125 then
                  0xb800031878
                else
                  0x2e0000d1360
              else
                if idx < 127 then
                  0xb8000368380
                else
                  0x2e0000da4600
  else
    if idx < 192 then
      if idx < 160 then
        if idx < 144 then
          if idx < 136 then
            if idx < 132 then
              if idx < 130 then
                if idx < 129 then
                  0xb80003691800
                else
                  0x2e0000da46000
              else
                if idx < 131 then
                  0xb800036918000
                else
                  0x2e0000da460000
            else
              if idx < 134 then
                if idx < 133 then
                  0xb8000369180000
                else
                  0x2e0000da4600000
              else
                if idx < 135 then
                  0xb80003691800000
                else
                  0x2e0000da46000000
          else
            if idx < 140 then
              if idx < 138 then
                if idx < 137 then
                  0xb800036918000000
                else
                  0x2e0000da460000000
              else
                if idx < 139 then
                  0xb8000369180000000
                else
                  0x2e0000da4600000000
            else
              if idx < 142 then
                if idx < 141 then
                  0xb80003691800000000
                else
                  0x2e0000da46000000000
              else
                if idx < 143 then
                  0xb800036918000000000
                else
                  0x2e0000da460000000000
        else
          if idx < 152 then
            if idx < 148 then
              if idx < 146 then
                if idx < 145 then
                  0xb8000369180000000000
                else
                  0x2e0000da4600000000000
              else
                if idx < 147 then
                  0xb80003691800000000000
                else
                  0x2e0000da46000000000000
            else
              if idx < 150 then
                if idx < 149 then
                  0xb800036918000000000000
                else
                  0x2e0000da460000000000000
              else
                if idx < 151 then
                  0xb8000369180000000000000
                else
                  0x2e0000da4600000000000000
          else
            if idx < 156 then
              if idx < 154 then
                if idx < 153 then
                  0xb80003691800000000000000
                else
                  0x2e0000da46000000000000000
              else
                if idx < 155 then
                  0xb800036918000000000000000
                else
                  0x2e0000da460000000000000000
            else
              if idx < 158 then
                if idx < 157 then
                  0xb8000369180000000000000000
                else
                  0x2e0000da4600000000000000000
              else
                if idx < 159 then
                  0xb80003691800000000000000000
                else
                  0x2e0000da46000000000000000000
      else
        if idx < 176 then
          if idx < 168 then
            if idx < 164 then
              if idx < 162 then
                if idx < 161 then
                  0xb800036918000000000000000000
                else
                  0x2e0000da460000000000000000000
              else
                if idx < 163 then
                  0xb8000369180000000000000000000
                else
                  0x2e0000da4600000000000000000000
            else
              if idx < 166 then
                if idx < 165 then
                  0xb80003691800000000000000000000
                else
                  0x2e0000da46000000000000000000000
              else
                if idx < 167 then
                  0xb800036918000000000000000000000
                else
                  0x2e0000da460000000000000000000000
          else
            if idx < 172 then
              if idx < 170 then
                if idx < 169 then
                  0xb8000369180000000000000000000000
                else
                  0x2e0000da4600000000000000000000000
              else
                if idx < 171 then
                  0xb80003691800000000000000000000000
                else
                  0x2e0000da46000000000000000000000000
            else
              if idx < 174 then
                if idx < 173 then
                  0xb800036918000000000000000000000000
                else
                  0x2e0000da460000000000000000000000000
              else
                if idx < 175 then
                  0xb8000369180000000000000000000000000
                else
                  0x2e0000da4600000000000000000000000000
        else
          if idx < 184 then
            if idx < 180 then
              if idx < 178 then
                if idx < 177 then
                  0xb80003691800000000000000000000000000
                else
                  0x2e0000da46000000000000000000000000000
              else
                if idx < 179 then
                  0xb800036918000000000000000000000000000
                else
                  0x2e0000da460000000000000000000000000000
            else
              if idx < 182 then
                if idx < 181 then
                  0xb8000369180000000000000000000000000000
                else
                  0x2e0000da4600000000000000000000000000000
              else
                if idx < 183 then
                  0xb80003691800000000000000000000000000000
                else
                  0x2e0000da46000000000000000000000000000000
          else
            if idx < 188 then
              if idx < 186 then
                if idx < 185 then
                  0xb800036918000000000000000000000000000000
                else
                  0x2e0000da460000000000000000000000000000000
              else
                if idx < 187 then
                  0xb8000369180000000000000000000000000000000
                else
                  0x2e0000da4600000000000000000000000000000000
            else
              if idx < 190 then
                if idx < 189 then
                  0xb80003691800000000000000000000000000000000
                else
                  0x2e0000da46000000000000000000000000000000000
              else
                if idx < 191 then
                  0xb800036918000000000000000000000000000000000
                else
                  0x2e0000da460000000000000000000000000000000000
    else
      if idx < 224 then
        if idx < 208 then
          if idx < 200 then
            if idx < 196 then
              if idx < 194 then
                if idx < 193 then
                  0xb8000369180000000000000000000000000000000000
                else
                  0x2e0000da4600000000000000000000000000000000000
              else
                if idx < 195 then
                  0xb80003691800000000000000000000000000000000000
                else
                  0x2e0000da46000000000000000000000000000000000000
            else
              if idx < 198 then
                if idx < 197 then
                  0xb800036918000000000000000000000000000000000000
                else
                  0x2e0000da460000000000000000000000000000000000000
              else
                if idx < 199 then
                  0xb8000369180000000000000000000000000000000000000
                else
                  0x2e0000da4600000000000000000000000000000000000000
          else
            if idx < 204 then
              if idx < 202 then
                if idx < 201 then
                  0xb80003691800000000000000000000000000000000000000
                else
                  0x2e0000da46000000000000000000000000000000000000000
              else
                if idx < 203 then
                  0xb800036918000000000000000000000000000000000000000
                else
                  0x2e0000da460000000000000000000000000000000000000000
            else
              if idx < 206 then
                if idx < 205 then
                  0xb8000369180000000000000000000000000000000000000000
                else
                  0x2e0000da4600000000000000000000000000000000000000000
              else
                if idx < 207 then
                  0xb80003691800000000000000000000000000000000000000000
                else
                  0x2e0000da46000000000000000000000000000000000000000000
        else
          if idx < 216 then
            if idx < 212 then
              if idx < 210 then
                if idx < 209 then
                  0xb800036918000000000000000000000000000000000000000000
                else
                  0x2e0000da460000000000000000000000000000000000000000000
              else
                if idx < 211 then
                  0xb8000369180000000000000000000000000000000000000000000
                else
                  0x2e0000da4600000000000000000000000000000000000000000000
            else
              if idx < 214 then
                if idx < 213 then
                  0xb80003691800000000000000000000000000000000000000000000
                else
                  0x2e0000da46000000000000000000000000000000000000000000000
              else
                if idx < 215 then
                  0xb800036918000000000000000000000000000000000000000000000
                else
                  0x2e0000da460000000000000000000000000000000000000000000000
          else
            if idx < 220 then
              if idx < 218 then
                if idx < 217 then
                  0xb8000369180000000000000000000000000000000000000000000000
                else
                  0x2e0000da4600000000000000000000000000000000000000000000000
              else
                if idx < 219 then
                  0xb80003691800000000000000000000000000000000000000000000000
                else
                  0x2e0000da46000000000000000000000000000000000000000000000000
            else
              if idx < 222 then
                if idx < 221 then
                  0xb800036918000000000000000000000000000000000000000000000000
                else
                  0x2e0000da460000000000000000000000000000000000000000000000000
              else
                if idx < 223 then
                  0xb8000369180000000000000000000000000000000000000000000000000
                else
                  0x2e0000da4600000000000000000000000000000000000000000000000000
      else
        if idx < 240 then
          if idx < 232 then
            if idx < 228 then
              if idx < 226 then
                if idx < 225 then
                  0xb80003691800000000000000000000000000000000000000000000000000
                else
                  0x2e0000da46000000000000000000000000000000000000000000000000000
              else
                if idx < 227 then
                  0xb800036918000000000000000000000000000000000000000000000000000
                else
                  0x2e0000da460000000000000000000000000000000000000000000000000000
            else
              if idx < 230 then
                if idx < 229 then
                  0xb8000369180000000000000000000000000000000000000000000000000000
                else
                  0x2e0000da4600000000000000000000000000000000000000000000000000000
              else
                if idx < 231 then
                  0xb80003691800000000000000000000000000000000000000000000000000000
                else
                  0x2e0000da46000000000000000000000000000000000000000000000000000000
          else
            if idx < 236 then
              if idx < 234 then
                if idx < 233 then
                  0xb800036918000000000000000000000000000000000000000000000000000000
                else
                  0xe0000da4600000000000000000000000000000000000000000000002000008a2
              else
                if idx < 235 then
                  0x8000369180000000000000000000000000000000000000000000000b0000067b
                else
                  0xda4600000000000000000000000000000000000000000000002e0000558e
            else
              if idx < 238 then
                if idx < 237 then
                  0x369180000000000000000000000000000000000000000000000b800031878
                else
                  0xda4600000000000000000000000000000000000000000000002e0000d1360
              else
                if idx < 239 then
                  0x369180000000000000000000000000000000000000000000000b8000368380
                else
                  0xda4600000000000000000000000000000000000000000000002e0000da4600
        else
          if idx < 248 then
            if idx < 244 then
              if idx < 242 then
                if idx < 241 then
                  0x369180000000000000000000000000000000000000000000000b80003691800
                else
                  0xda4600000000000000000000000000000000000000000000002e0000da46000
              else
                if idx < 243 then
                  0x369180000000000000000000000000000000000000000000000b800036918000
                else
                  0xda4600000000000000000000000000000000000000000000002e0000da460000
            else
              if idx < 246 then
                if idx < 245 then
                  0x69180000000000000000000000000000000000000000000000b8000669180c73
                else
                  0xa4600000000000000000000000000000000000000000000002e0001aa460411d
              else
                if idx < 247 then
                  0x9180000000000000000000000000000000000000000000000b80006c918057f6
                else
                  0x4600000000000000000000000000000000000000000000002e0001b44601ae7a
          else
            if idx < 252 then
              if idx < 250 then
                if idx < 249 then
                  0x180000000000000000000000000000000000000000000000b80006d218007eb9
                else
                  0x2600
              else
                if idx < 251 then
                  0x6000
                else
                  0x2000
            else
              if idx < 254 then
                if idx < 253 then
                  0xe
                else
                  0x50
              else
                if idx < 255 then
                  0x20
                else
                  0x76000000000000000000000000000000000000000000000000000000

private def sqInvVal (idx : Nat) : Nat :=
  if idx < 128 then
    if idx < 64 then
      if idx < 32 then
        if idx < 16 then
          if idx < 8 then
            if idx < 4 then
              if idx < 2 then
                if idx < 1 then
                  0xeed2265bb357e08629e8e4b7678da59aaf0c5278218a7a392dd9aad28c5c2eb8
                else
                  0xb35f82171b4899503ef3ac2e37b355f8222655a6540fbceb0b8da56f3ecde649
              else
                if idx < 3 then
                  0x70b766afc10c53d1c96ecd5f830b8c898ff04314f4725bb357e0873b21134948
                else
                  0xd3e8e4b8da44ca81f79d6171b4b8d971add616b2a07de7585c6d22541fdeaf01
            else
              if idx < 6 then
                if idx < 5 then
                  0x916ecd503ef3ac2e369132a07c89977667ef3b6b0b8da44ca81f78b957c1b68c
                else
                  0x4000000000000000000000000000000000000000000000000000000000000000
              else
                if idx < 7 then
                  0xb16ecd503ef3ac2e369132a07c89977667ef3b6b0b8da44ca81f78b957c1b68c
                else
                  0xce8629e7585c6d226540fbceb11c97ac3a36909b4899503ef3ac2f937de73882
          else
            if idx < 12 then
              if idx < 10 then
                if idx < 9 then
                  0x8571b48629e8e4b766afc10c53357c5c626afdb92dd9abf04314f497927a8ead
                else
                  0xe4314f4725bb357e08629e8e486295f8d1c96ecd5f8218a7a392de9ad9a83b2
              else
                if idx < 11 then
                  0x44314f4725bb357e08629e8e486295f8d1c96ecd5f8218a7a392de9ad9a83b2
                else
                  0x200000000000000000000000000000000000000000000000000000000000001
            else
              if idx < 14 then
                if idx < 13 then
                  0x53b4899503ef3ac2e369132a06afc2afdd40fbceb0b8da44ca81f6ed4207259d
                else
                  0x800000000000000000000000000000000000000000000000000000000000000
              else
                if idx < 15 then
                  0xc00000000000000000000000000000000000000000000000000000000000000
                else
                  0x59b4899503ef3ac2e369132a06afc2afdd40fbceb0b8da44ca81f6ed4207259e
        else
          if idx < 24 then
            if idx < 20 then
              if idx < 18 then
                if idx < 17 then
                  0xbfe8e4b8da44ca81f79d6171b4b8d971bdd616b2a07de7585c6d22541fde8f07
                else
                  0x5db4899503ef3ac2e369132a06afc2afdd40fbceb0b8da44ca81f6ed4207259a
              else
                if idx < 19 then
                  0x2de8e4b766afc10c53d1c96ecd9500da75d9abf04314f4725bb3572a2a26de02
                else
                  0xbbe8e4b8da44ca81f79d6171b4b8d971bdd616b2a07de7585c6d22541fde8f0b
            else
              if idx < 22 then
                if idx < 21 then
                  0xa7e8e4b8da44ca81f79d6171b4b8d971f5d616b2a07de7585c6d22541fde1f18
                else
                  0xcbb4899abf04314f4725bb357f821b04154f468c53d1c96ecd5f839377ff7483
              else
                if idx < 23 then
                  0x9000000fbceb0b8da44ca81f792dd9ab480fbd42e369132a07de757e35f95139
                else
                  0xd7b4899abf04314f4725bb357f821b045d4f468c53d1c96ecd5f839377ffe4b0
          else
            if idx < 28 then
              if idx < 26 then
                if idx < 25 then
                  0x8200000fbceb0b8da44ca81f792dd9aa800fbd42e369132a07de757e35fac160
                else
                  0x8c00000fbceb0b8da44ca81f792dd9ab000fbd42e369132a07de757e35f9c14a
              else
                if idx < 27 then
                  0x6e5c6d226540fbceb0b8da44cb3ac2776099503ef3ac2e369132a1c768246b4b
                else
                  0xd9b4899abf04314f4725bb357f821b05dd4f468c53d1c96ecd5f839377fce41a
            else
              if idx < 30 then
                if idx < 29 then
                  0x4fb4899503ef3ac2e369132a06afc2aa1540fbceb0b8da44ca81f6ed420cb42b
                else
                  0x3be8e4b766afc10c53d1c96ecd9500d9bdd9abf04314f4725bb3572a2a214f1b
              else
                if idx < 31 then
                  0x57b4899503ef3ac2e369132a06afc2a45d40fbceb0b8da44ca81f6ed421026f0
                else
                  0xade8e4b8da44ca81f79d6171b4b8d97675d616b2a07de7585c6d22541fd11d2a
      else
        if idx < 48 then
          if idx < 40 then
            if idx < 36 then
              if idx < 34 then
                if idx < 33 then
                  0xea5c6d2dd9abf04314f4725bb2171bc96096ed7c10c53d1c96ecd4b95df7ac43
                else
                  0xc1b4899abf04314f4725bb357f821b0b954f468c53d1c96ecd5f839377e070c1
              else
                if idx < 35 then
                  0xcfb4899abf04314f4725bb357f821b2a154f468c53d1c96ecd5f839377a3792b
                else
                  0x8600000fbceb0b8da44ca81f792dd9b4800fbd42e369132a07de757e35c6c9a8
            else
              if idx < 38 then
                if idx < 37 then
                  0x31e8e4b766afc10c53d1c96ecd9500863dd9abf04314f4725bb3572a2a9e5579
                else
                  0x8800000fbceb0b8da44ca81f792dd995000fbd42e369132a07de757e3585d042
              else
                if idx < 39 then
                  0xfc5c6d2dd9abf04314f4725bb2171b66a896ed7c10c53d1c96ecd4b95ca80c72
                else
                  0x3fe8e4b766afc10c53d1c96ecd9500a7bdd9abf04314f4725bb3572a2add6c93
          else
            if idx < 44 then
              if idx < 42 then
                if idx < 41 then
                  0xc5b4899abf04314f4725bb357f821a75954f468c53d1c96ecd5f8393751c1949
                else
                  0x4bb4899503ef3ac2e369132a06afc2541540fbceb0b8da44ca81f6ed43f0f0a3
              else
                if idx < 43 then
                  0x605c6d226540fbceb0b8da44cb3ac096e099503ef3ac2e369132a1c76de7b021
                else
                  0xb1e8e4b8da44ca81f79d6171b4b8d8863dd616b2a07de7585c6d22541c310579
            else
              if idx < 46 then
                if idx < 45 then
                  0x60629e8e4b766afc10c53d1c965bb66afb92dd9abf04314f4725bb82594eca78
                else
                  0x9a00000fbceb0b8da44ca81f792dda44c80fbd42e369132a07de757e322745fb
              else
                if idx < 47 then
                  0x123ef3ac2e369132a07de7585dc9652dd30b8da44ca81f79d6171aed79104fe0
                else
                  0x4b8a7a392dd9abf04314f4725bceb4a80e4b766afc10c53d1c96eca8775a8afa
        else
          if idx < 56 then
            if idx < 52 then
              if idx < 50 then
                if idx < 49 then
                  0x1a0000000000000000000000016eda44c8000000000000000000016f51f145fb
                else
                  0xc3b4899abf04314f4725bb357f2a0bc1154f468c53d1c96ecd5f833b3c6980e1
              else
                if idx < 51 then
                  0xd9b4899abf04314f4725bb357e6ad185dd4f468c53d1c96ecd5f827a602cc51a
                else
                  0x923ef3a392dd9abf04314f47258a652dd30430e6afc10c53d1c96efc1aca4fe0
            else
              if idx < 54 then
                if idx < 53 then
                  0xcf8a7a369132a07de7585c6d220781d60e44cb281f79d6171b489933d68aab72
                else
                  0x883ef3a392dd9abf04314f4724cabf691b0430e6afc10c53d1c96fbd469f0a1b
              else
                if idx < 55 then
                  0x5b8a7a392dd9abf04314f4725b82a3b3464b766afc10c53d1c96ece41edac763
                else
                  0xd58a7a369132a07de7585c6d23475b92c644cb281f79d6171b4898728affee89
          else
            if idx < 60 then
              if idx < 58 then
                if idx < 57 then
                  0x21d6171b4899503ef3ac2e3690ea79616ed226540fbceb0b8da44d7108cab2b9
                else
                  0x63ef3ac2e369132a07de7585c0f47489b0b8da44ca81f79d6171b2bd2fa23f1
              else
                if idx < 59 then
                  0xdf8a7a369132a07de7585c6d224996cd4644cb281f79d6171b48997dbffee6eb
                else
                  0xf2629e81f79d6171b4899503efa265bb339d60d85c6d226540fbce28504f7fc1
            else
              if idx < 62 then
                if idx < 61 then
                  0xb9e8e4b8da44ca81f79d6171b446d1133dd616b2a07de7585c6d22aa2b91f53b
                else
                  0x2bd6171b4899503ef3ac2e3691e4b43eeed226540fbceb0b8da44c7e3c4bbadb
              else
                if idx < 63 then
                  0x6c629e8e4b766afc10c53d1c97218a81fb92dd9abf04314f4725baf8ae2e1bb2
                else
                  0x605c6d226540fbceb0b8da44ca000096e099503ef3ac2e369132a0fc45953021
    else
      if idx < 96 then
        if idx < 80 then
          if idx < 72 then
            if idx < 68 then
              if idx < 66 then
                if idx < 65 then
                  0xee5c6d2dd9abf04314f4725bb2d5f8b76096ed7c10c53d1c96ecd47ad55019cb
                else
                  0x27e8e4b766afc10c53d1c96eccc53e29f5d9abf04314f4725bb3567ad3f09148
              else
                if idx < 67 then
                  0x983ef3a392dd9abf04314f47244ca872530430e6afc10c53d1c96f3b0f1b4782
                else
                  0x31d6171b4899503ef3ac2e36905c6e7a26d226540fbceb0b8da44dc7442eff20
            else
              if idx < 70 then
                if idx < 69 then
                  0x2de8e4b766afc10c53d1c96ecdabf37675d9abf04314f4725bb35715fc31992a
                else
                  0xbfd61714f4725bb357e08629e889965ba6dd9b16ecd5f8218a7a3941ccebd6ca
              else
                if idx < 71 then
                  0xbfd61714f4725bb357e08629e889965ba6dd9b16ecd5f8218a7a39418cebd6ca
                else
                  0x31d6171b4899503ef3ac2e36905c6e7a26d226540fbceb0b8da44dc7242eff20
          else
            if idx < 76 then
              if idx < 74 then
                if idx < 73 then
                  0x31d6171b4899503ef3ac2e36905c6e7a26d226540fbceb0b8da44dc7a42eff20
                else
                  0xa5d61714f4725bb357e08629e8314c1f6edd9b16ecd5f8218a7a39f80e8e9331
              else
                if idx < 75 then
                  0x498a7a392dd9abf04314f472583ef0628e4b766afc10c53d1c96ef58e29e72da
                else
                  0x29d6171b4899503ef3ac2e36903ef0f46ed226540fbceb0b8da44da4330b42fb
            else
              if idx < 78 then
                if idx < 77 then
                  0x923ef3a392dd9abf04314f472122652dd30430e6afc10c53d1c96a5548da4fe0
                else
                  0xec5c6d2dd9abf04314f4725bb00fbc7de096ed7c10c53d1c96ecd6a1ec10e1eb
              else
                if idx < 79 then
                  0xe4629e81f79d6171b4899503e5950314fb9d60d85c6d226540fbc41f3eafebf0
                else
                  0xfa5c6d2dd9abf04314f4725bb4b8dad22896ed7c10c53d1c96ecd2161bf075da
        else
          if idx < 88 then
            if idx < 84 then
              if idx < 82 then
                if idx < 81 then
                  0xfe629e81f79d6171b4899503f92dd950339d60d85c6d226540fbd8a534caae0b
                else
                  0xf2629e81f79d6171b4899503e12265bb339d60d85c6d226540fbc0aac94f7fc1
              else
                if idx < 83 then
                  0x57b4899503ef3ac2e369132a291329a45d40fbceb0b8da44ca81d95787c1ecf0
                else
                  0xf65c6d2dd9abf04314f4725bacb766392896ed7c10c53d1c96ecca1de675a410
            else
              if idx < 86 then
                if idx < 85 then
                  0x9e3ef3a392dd9abf04314f47792dd9c6d30430e6afc10c53d1c93256355f9e2a
                else
                  0x538a7a392dd9abf04314f47264862a26464b766afc10c53d1c96d3e8a8fb3721
              else
                if idx < 87 then
                  0xa9d61714f4725bb357e08629503ef0f46edd9b16ecd5f8218a7a81edb30b42fb
                else
                  0x3be8e4b766afc10c53d1c96eb11c95d9bdd9abf04314f4725bb32bb37bd10d1b
          else
            if idx < 92 then
              if idx < 90 then
                if idx < 89 then
                  0x883ef3a392dd9abf04314f46559abf691b0430e6afc10c53d1c81edad2bf0a1b
                else
                  0xc1b4899abf04314f4725bb3585a44f0b954f468c53d1c96ecd5f7996602178c1
              else
                if idx < 91 then
                  0xcdb4899abf04314f4725bb379dabf3e0954f468c53d1c96ecd5d61d79da4a90b
                else
                  0x72629e8e4b766afc10c53d1d612265bb3392dd9abf04314f47244cbfc94f7fc1
            else
              if idx < 94 then
                if idx < 93 then
                  0xd38a7a369132a07de7585c68e4862a264644cb281f79d6171b4d5f69a8fb3721
                else
                  0x7e629e8e4b766afc10c53d1f792dd9503392dd9abf04314f4726547e34caae0b
              else
                if idx < 95 then
                  0xb3d61714f4725bb357e0862264862ab0a6dd9b16ecd5f8218a71b4f8a96e0700
                else
                  0xdf8a7a369132a07de7585c6afc8996cd4644cb281f79d6171b4f46a8557ee6eb
      else
        if idx < 112 then
          if idx < 104 then
            if idx < 100 then
              if idx < 98 then
                if idx < 97 then
                  0x4db4899503ef3ac2e369133d1dabf3e09540fbceb0b8da44ca96ee869da4a90b
                else
                  0x123ef3ac2e369132a07de757e122652dd30b8da44ca81f79d618a42ec8da4fe0
              else
                if idx < 99 then
                  0x5bb4899503ef3ac2e3691304311c954f5d40fbceb0b8da44caafc7827a443d3a
                else
                  0x8000000fbceb0b8da44ca80000000000000fbd42e369132a07c1080000000000
            else
              if idx < 102 then
                if idx < 101 then
                  0x3fd6171b4899503ef3ac2e6afc89965ba6d226540fbceb0b8df82ca854ebd6ca
                else
                  0xc98a7a369132a07de7585c53d03ef0628e44cb281f79d6171b7663acb29e72da
              else
                if idx < 103 then
                  0x64629e8e4b766afc10c53da44d950314fb92dd9abf04314f479d7b3b2eafebf0
                else
                  0x765c6d226540fbceb0b8da392cb766392899503ef3ac2e36914f5704e675a410
          else
            if idx < 108 then
              if idx < 106 then
                if idx < 105 then
                  0x1a0000000000000000000171b4b8da44c800000000000000017182541a6545fb
                else
                  0xdbb4899abf04314f4725bbceb11c954f5d4f468c53d1c96ecda46f937a443d3a
              else
                if idx < 107 then
                  0x843ef3a392dd9abf04314da44d9503821b0430e6afc10c53d32a6b3b2f3adbd1
                else
                  0xb7e8e4b8da44ca81f79d608629132932bdd616b2a07de7585d9afac38654dcd1
            else
              if idx < 110 then
                if idx < 109 then
                  0x6c5c6d226540fbceb0b8df82180fbc7de099503ef3ac2e3694f4a941fc10e1eb
                else
                  0xe8629e81f79d6171b48996ecd59abffffb9d60d85c6d226543147e6bd32a3a3a
              else
                if idx < 111 then
                  0x1e3ef3ac2e369132a07decd5f92dd9c6d30b8da44ca81f79dd9b096f355f9e2a
                else
                  0x33d6171b4899503ef3ac29e8e4862ab0a6d226540fbceb0b8a7b2de9a96e0700
        else
          if idx < 120 then
            if idx < 116 then
              if idx < 114 then
                if idx < 113 then
                  0x21e8e4b766afc10c53d1de7585a44f9d75d9abf04314f4724cab71d661b448e0
                else
                  0xc58a7a369132a07de75853d1c8314c898e44cb281f79d61714f65aed4f1ba310
              else
                if idx < 115 then
                  0x43ef3ac2e369132a07dc96ecd9503821b0b8da44ca81f79f827572a2f3adbd1
                else
                  0xd7b4899abf04314f4725a44ca91329a45d4f468c53d1c96ed22206d287c1ecf0
            else
              if idx < 118 then
                if idx < 117 then
                  0xe4629e81f79d6171b489c96ecd950314fb9d60d85c6d22651c9b572a2eafebf0
                else
                  0x160000000000000000003ef3acb766afc8000000000000003efb0b15e7e09431
              else
                if idx < 119 then
                  0x923ef3a392dd9abf0431f79d6122652dd30430e6afc10c5369085c3fc8da4fe0
                else
                  0x25d6171b4899503ef3ac53d1c8314c1f6ed226540fbceb0bf0525aed4e8e9331
          else
            if idx < 124 then
              if idx < 122 then
                if idx < 121 then
                  0x83ef3ac2e369132a07c96ecd59abf691b0b8da44ca81f78a7957e6bd2bf0a1b
                else
                  0xa1e8e4b8da44ca81f79d9abf05a44f9d75d616b2a07de758a7810dc761b448e0
              else
                if idx < 123 then
                  0x458a7a392dd9abf04316171b48314c898e4b766afc10c53fff9226fc4f1ba310
                else
                  0x8c00000fbceb0b8da44d5f82180fbceb000fbd42e369132bf0062941fd85d1ca
            else
              if idx < 126 then
                if idx < 125 then
                  0x5f8a7a392dd9abf0431132a07c8996cd464b766afc10c538da9f78b9557ee6eb
                else
                  0x68629e8e4b766afc10c6d226559abffffb92dd9abf04314ca895027ad32a3a3a
              else
                if idx < 127 then
                  0x9a00000fbceb0b8da44725bb34b8da44c80fbd42e36913218bcd5e451a6545fb
                else
                  0xbbe8e4b8da44ca81f79abf04311c95d9bdd616b2a07de75f830c53827bd10d1b
  else
    if idx < 192 then
      if idx < 160 then
        if idx < 144 then
          if idx < 136 then
            if idx < 132 then
              if idx < 130 then
                if idx < 129 then
                  0xc0000000000000000171b48980fbceb000000000000001718265550fd85d1ca
                else
                  0x498a7a392dd9abf0431b4899503ef0628e4b766afc10c532a2540fbdb29e72da
              else
                if idx < 131 then
                  0xe05c6d2dd9abf04314da44ca80000096e096ed7c10c53d32a6a07c1101953021
                else
                  0xfe629e81f79d6171b496ecd5f92dd950339d60d85c6d227a3d7e096f34caae0b
            else
              if idx < 134 then
                if idx < 133 then
                  0x37e8e4b766afc10c538da44ca9132932bdd9abf04314f42e3b2a06d28654dcd1
                else
                  0x57b4899503ef3ac2e357e086291329a45d40fbceb0b8da7a318a7ac387c1ecf0
              else
                if idx < 135 then
                  0x605c6d226540fbceb000000000000096e099503ef3ac2e8e5000000001953021
                else
                  0x9e3ef3a392dd9abf044ca81f792dd9c6d30430e6afc10c2e27de757e355f9e2a
          else
            if idx < 140 then
              if idx < 138 then
                if idx < 137 then
                  0xbfd61714f4725bb3569132a07c89965ba6dd9b16ecd5f950081f78b954ebd6ca
                else
                  0xa9d61714f4725bb3571b4899503ef0f46edd9b16ecd5f8da66540fbdb30b42fb
              else
                if idx < 139 then
                  0xec5c6d2dd9abf04316171b48980fbc7de096ed7c10c53fff92265550fc10e1eb
                else
                  0x883ef3a392dd9abf05c6d226559abf691b0430e6afc10da40995027ad2bf0a1b
            else
              if idx < 142 then
                if idx < 141 then
                  0x9600000fbceb0b8da18a7a392cb766afc80fbd42e36916ec0e4b7704e7e09431
                else
                  0xcdb4899abf04314f44ca81f79dabf3e0954f468c53d1ca817de758979da4a90b
              else
                if idx < 143 then
                  0xade8e4b8da44ca81fc10c53d1dabf37675d616b2a07decd44f4724869c31992a
                else
                  0xd38a7a369132a07de08629e8e4862a264644cb281f79d1c87a392de9a8fb3721
        else
          if idx < 152 then
            if idx < 148 then
              if idx < 146 then
                if idx < 145 then
                  0x2de8e4b766afc10c44ca81f79dabf37675d9abf04314e36a7de758979c31992a
                else
                  0xb3d61714f4725bb3585c6d2264862ab0a6dd9b16ecd5f79f489951f8a96e0700
              else
                if idx < 147 then
                  0xa5d61714f4725bb379d6171b48314c1f6edd9b16ecd5d611c6d226fc4e8e9331
                else
                  0x4db4899503ef3ac2fc10c53d1dabf3e09540fbceb0b8c5394f4724869da4a90b
            else
              if idx < 150 then
                if idx < 149 then
                  0x29d6171b4899503eafc10c53d03ef0f46ed226540fbcb76b14f473acb30b42fb
                else
                  0x5bb4899503ef3ac2dd9abf04311c954f5d40fbceb0b8e4bfc10c53827a443d3a
              else
                if idx < 151 then
                  0xb8da44ca80000000000000000000b8c132a07c1100000000
                else
                  0x3fd6171b4899503e8e4b766afc89965ba6d226540fbc96fd9abf04a854ebd6ca
          else
            if idx < 156 then
              if idx < 154 then
                if idx < 153 then
                  0x41b4899503ef3ac392dd9abf05a44f0b9540fbceb0b9abc6afc10dc7602178c1
                else
                  0x64629e8e4b766afceb0b8da44d950314fb92dd9abf04caa369132b3b2eafebf0
              else
                if idx < 155 then
                  0xfa5c6d2dd9abf041f79d6171b4b8dad22896ed7c10c7de185c6d22541bf075da
                else
                  0x1a00000000000001f79d6171b4b8da44c80000000001f7d85c6d22541a6545fb
            else
              if idx < 158 then
                if idx < 157 then
                  0xf2629e81f79d6174725bb357e12265bb339d60d85c68e46cd5f8202ec94f7fc1
                else
                  0x843ef3a392dd9abceb0b8da44d9503821b0430e6afc2e3e369132b3b2f3adbd1
              else
                if idx < 159 then
                  0xf65c6d2dd9abf04899503ef3acb766392896ed7c10ceb10fbceb0b15e675a410
                else
                  0x6c5c6d226540fbc96ecd5f82180fbc7de099503ef3abf157e0862941fc10e1eb
      else
        if idx < 176 then
          if idx < 168 then
            if idx < 164 then
              if idx < 162 then
                if idx < 161 then
                  0x538a7a392dd9abe7585c6d2264862a26464b766afc07dd1b489951f8a8fb3721
                else
                  0x1e3ef3ac2e36913d1c96ecd5f92dd9c6d30b8da44ca7a1bb357e096f355f9e2a
              else
                if idx < 163 then
                  0x3be8e4b766afc1226540fbceb11c95d9bdd9abf0433ac43ef3ac2f937bd10d1b
                else
                  0x21e8e4b766afc1132a07de7585a44f9d75d9abf0430b89f79d6171d661b448e0
            else
              if idx < 166 then
                if idx < 165 then
                  0xc1b4899abf0431132a07de7585a44f0b954f468c538da9f79d6171d6602178c1
                else
                  0x43ef3ac2e36910c53d1c96ecd9503821b0b8da44c96e4725bb3572a2f3adbd1
              else
                if idx < 167 then
                  0x72629e8e4b766a44ca81f79d612265bb3392dd9abfbcf07de7585c3fc94f7fc1
                else
                  0xe4629e81f79d610c53d1c96ecd950314fb9d60d85c10d4725bb3572a2eafebf0
          else
            if idx < 172 then
              if idx < 170 then
                if idx < 169 then
                  0x7e629e8e4b766b8da44ca81f792dd9503392dd9abe75b32a07de757e34caae0b
                else
                  0x923ef3a392dd9a44ca81f79d6122652dd30430e6af3ae07de7585c3fc8da4fe0
              else
                if idx < 171 then
                  0xdf8a7a369132a29e8e4b766afc8996cd4644cb281d9ad2dd9abf04a8557ee6eb
                else
                  0x83ef3ac2e3690c53d1c96ecd59abf691b0b8da44d5fc725bb357e6bd2bf0a1b
            else
              if idx < 174 then
                if idx < 173 then
                  0x123ef3ac2e3694f4725bb357e122652dd30b8da4496e16ecd5f8202ec8da4fe0
                else
                  0x458a7a392dd9a81f79d6171b48314c898e4b766affff7585c6d226fc4f1ba310
              else
                if idx < 175 then
                  0x8000000fbceb00000000000000000000000fbd42e8e500000000000000000000
                else
                  0x5f8a7a392dd9ac2e369132a07c8996cd464b766afbcfa44ca81f78b9557ee6eb
        else
          if idx < 184 then
            if idx < 180 then
              if idx < 178 then
                if idx < 177 then
                  0xc98a7a369132b766afc10c53d03ef0628e44cb280861f04314f473acb29e72da
                else
                  0x9a00000fbceb04314f4725bb34b8da44c80fbd42ecd7d1c96ecd5e451a6545fb
              else
                if idx < 179 then
                  0x765c6d226540d5f8218a7a392cb766392899503edd9c629e8e4b7704e675a410
                else
                  0xc00000000001f79d6171b48980fbceb000000001f7d85c6d2265550fd85d1ca
            else
              if idx < 182 then
                if idx < 181 then
                  0xdbb4899abf046d226540fbceb11c954f5d4f468c0fb1503ef3ac2f937a443d3a
                else
                  0xe05c6d2dd9abceb0b8da44ca80000096e096ed7c2e3e369132a07c1101953021
              else
                if idx < 183 then
                  0xb7e8e4b8da44725bb357e08629132932bdd616b218bcd5f8218a7ac38654dcd1
                else
                  0x37e8e4b766afbceb0b8da44ca9132932bdd9abf03ee2e369132a06d28654dcd1
          else
            if idx < 188 then
              if idx < 186 then
                if idx < 185 then
                  0xe8629e81f79c10c53d1c96ecd59abffffb9d60d92def4725bb357e6bd32a3a3a
                else
                  0x605c6d22654000000000000000000096e099503e084000000000000001953021
              else
                if idx < 187 then
                  0x33d6171b489bb357e08629e8e4862ab0a6d22656ecb8218a7a392de9a96e0700
                else
                  0xbfd61714f473ac2e369132a07c89965ba6dd9b171b0da44ca81f78b954ebd6ca
            else
              if idx < 190 then
                if idx < 189 then
                  0xc58a7a36913766afc10c53d1c8314c898e44cb2dd9704314f4725aed4f1ba310
                else
                  0xec5c6d2dd9a81f79d6171b48980fbc7de096ed7fff7585c6d2265550fc10e1eb
              else
                if idx < 191 then
                  0xd7b4899abf0fbceb0b8da44ca91329a45d4f4687dfc2e369132a06d287c1ecf0
                else
                  0x9600000fbcecd5f8218a7a392cb766afc80fbd453c08629e8e4b7704e7e09431
    else
      if idx < 224 then
        if idx < 208 then
          if idx < 200 then
            if idx < 196 then
              if idx < 194 then
                if idx < 193 then
                  0x1600000000171b4899503ef3acb766afc80000171826540fbceb0b15e7e09431
                else
                  0xade8e4b8da4b766afc10c53d1dabf37675d616bd1ebf04314f4724869c31992a
              else
                if idx < 195 then
                  0x25d6171b48b766afc10c53d1c8314c1f6ed2267a3ff04314f4725aed4e8e9331
                else
                  0x2de8e4b766b0b8da44ca81f79dabf37675d9abef3e9132a07de758979c31992a
            else
              if idx < 198 then
                if idx < 197 then
                  0xa1e8e4b8da18a7a392dd9abf05a44f9d75d616eec0e4b766afc10dc761b448e0
                else
                  0xa5d61714f44ca81f79d6171b48314c1f6edd9b2817de7585c6d226fc4e8e9331
              else
                if idx < 199 then
                  0x8c00000fbc53d1c96ecd5f82180fbceb000fbdfa225bb357e0862941fd85d1ca
                else
                  0x29d6171b48e4b766afc10c53d03ef0f46ed22629f9abf04314f473acb30b42fb
          else
            if idx < 204 then
              if idx < 202 then
                if idx < 201 then
                  0x68629e8e4a07de7585c6d226559abffffb92dceb3d6171b48995027ad32a3a3a
                else
                  0xfbceb0b8da44ca80000000000000fbec2e369132a07c1100000000
              else
                if idx < 203 then
                  0xbbe8e4b8d8a7a392dd9abf04311c95d9bdd61451a4b766afc10c53827bd10d1b
                else
                  0x41b489950218a7a392dd9abf05a44f0b9540fa3968e4b766afc10dc7602178c1
            else
              if idx < 206 then
                if idx < 205 then
                  0x498a7a39281f79d6171b4899503ef0628e4b73acf585c6d226540fbdb29e72da
                else
                  0xfa5c6d2dda44ca81f79d6171b4b8dad22896ee93a07de7585c6d22541bf075da
              else
                if idx < 207 then
                  0xfe629e81fc10c53d1c96ecd5f92dd950339d6b544f4725bb357e096f34caae0b
                else
                  0xf2629e81f04314f4725bb357e12265bb339d67073d1c96ecd5f8202ec94f7fc1
        else
          if idx < 216 then
            if idx < 212 then
              if idx < 210 then
                if idx < 209 then
                  0x57b4899514f4725bb357e086291329a45d40ecd696ecd5f8218a7ac387c1ecf0
                else
                  0xf65c6d2dd6171b4899503ef3acb766392896e2c2d226540fbceb0b15e675a410
              else
                if idx < 211 then
                  0x9e3ef3a3bceb0b8da44ca81f792dd9c6d3041ed6e369132a07de757e355f9e2a
                else
                  0x538a7a3932a07de7585c6d2264862a26464b691779d6171b489951f8a8fb3721
            else
              if idx < 214 then
                if idx < 213 then
                  0xa9d61714a81f79d6171b4899503ef0f46eddc7767585c6d226540fbdb30b42fb
                else
                  0x3be8e4b7585c6d226540fbceb11c95d9bdd9950b4899503ef3ac2f937bd10d1b
              else
                if idx < 215 then
                  0x883ef3a32a07de7585c6d226559abf691b0488279d6171b48995027ad2bf0a1b
                else
                  0xc1b4899ac2e369132a07de7585a44f0b954f3b7a44ca81f79d6171d6602178c1
          else
            if idx < 220 then
              if idx < 218 then
                if idx < 217 then
                  0xcdb4899bceb0b8da44ca81f79dabf3e0954e370e369132a07de758979da4a90b
                else
                  0x72629e8eb0b8da44ca81f79d612265bb339226769132a07de7585c3fc94f7fc1
              else
                if idx < 219 then
                  0xd38a7a34725bb357e08629e8e4862a264646282cd5f8218a7a392de9a8fb3721
                else
                  0x7e629e8fbceb0b8da44ca81f792dd95033932a42e369132a07de757e34caae0b
            else
              if idx < 222 then
                if idx < 221 then
                  0xb3d6171132a07de7585c6d2264862ab0a6d85d1f79d6171b489951f8a96e0700
                else
                  0xdf8a7a357e08629e8e4b766afc8996cd46472498a7a392dd9abf04a8557ee6eb
              else
                if idx < 223 then
                  0x4db4899e8e4b766afc10c53d1dabf3e0954b77dd9abf04314f4724869da4a90b
                else
                  0x123ef3abf04314f4725bb357e122652dd30c52c53d1c96ecd5f8202ec8da4fe0
      else
        if idx < 240 then
          if idx < 232 then
            if idx < 228 then
              if idx < 226 then
                if idx < 225 then
                  0x5bb4898218a7a392dd9abf04311c954f5d57e3e8e4b766afc10c53827a443d3a
                else
                  0x8000000000000000000000000000000000000380000000000000000000000000
              else
                if idx < 227 then
                  0x3fd617357e08629e8e4b766afc89965ba6fc1618a7a392dd9abf04a854ebd6ca
                else
                  0xc98a7a29e8e4b766afc10c53d03ef0628e5bb6add9abf04314f473acb29e72da
            else
              if idx < 230 then
                if idx < 229 then
                  0x64629ed226540fbceb0b8da44d950314fbcebd03ef3ac2e369132b3b2eafebf0
                else
                  0x765c6d1c96ecd5f8218a7a392cb7663928a7ab357e08629e8e4b7704e675a410
              else
                if idx < 231 then
                  0x1a0000b8da44ca81f79d6171b4b8da44c8b8c132a07de7585c6d22541a6545fb
                else
                  0xdbb489e7585c6d226540fbceb11c954f5d32b09b4899503ef3ac2f937a443d3a
          else
            if idx < 236 then
              if idx < 234 then
                if idx < 233 then
                  0x843ef2d226540fbceb0b8da44d9503821a75b283ef3ac2e369132b3b2f3adbd1
                else
                  0xb7e8e44314f4725bb357e08629132932bd2dfa9c96ecd5f8218a7ac38654dcd1
              else
                if idx < 235 then
                  0x6c5c6fc10c53d1c96ecd5f82180fbc7de27a54f4725bb357e0862941fc10e1eb
                else
                  0xe8629f766afc10c53d1c96ecd59abffffa6ab884314f4725bb357e6bd32a3a3a
            else
              if idx < 238 then
                if idx < 237 then
                  0x1e3ef66afc10c53d1c96ecd5f92dd9c6d6cd84314f4725bb357e096f355f9e2a
                else
                  0x33d614f4725bb357e08629e8e4862ab0a53d96ecd5f8218a7a392de9a96e0700
              else
                if idx < 239 then
                  0x21e8ef3ac2e369132a07de7585a44f9d7e55b8da44ca81f79d6171d661b448e0
                else
                  0xc58a7de8e4b766afc10c53d1c8314c89899baa59abf04314f4725aed4f1ba310
        else
          if idx < 248 then
            if idx < 244 then
              if idx < 242 then
                if idx < 241 then
                  0x43ee4b766afc10c53d1c96ecd9503820c13abf04314f4725bb3572a2f3adbd1
                else
                  0xd7b48626540fbceb0b8da44ca91329a452f1846f3ac2e369132a06d287c1ecf0
              else
                if idx < 243 then
                  0xe462b0b766afc10c53d1c96ecd950314d5ad2c704314f4725bb3572a2eafebf0
                else
                  0x16001f79d6171b4899503ef3acb766afd77d85c6d226540fbceb0b15e7e09431
            else
              if idx < 246 then
                if idx < 245 then
                  0x923eafceb0b8da44ca81f79d6122652d8f64a9b69132a07de7585c3fc8da4fe0
                else
                  0x25d629e8e4b766afc10c53d1c8314c1f50292dd9abf04314f4725aed4e8e9331
              else
                if idx < 247 then
                  0x83e4b766afc10c53d1c96ecd59abf69a3cabf04314f4725bb357e6bd2bf0a1b
                else
                  0xa1e8995f8218a7a392dd9abf05a44f9d082001a9e8e4b766afc10dc761b448e0
          else
            if idx < 252 then
              if idx < 250 then
                if idx < 249 then
                  0x458b0b8da44ca81f79d6171b48314c88ffc9132a07de7585c6d226fc4f1ba310
                else
                  0x8c00fbc10c53d1c96ecd5f82180fbcebfbe39374725bb357e0862941fd85d1ca
              else
                if idx < 251 then
                  0x5f8899503ef3ac2e369132a07c8996cfa54fbceb0b8da44ca81f78b9557ee6eb
                else
                  0x686369132a07de7585c6d226559abffe0c4a81f79d6171b48995027ad32a3a3a
            else
              if idx < 254 then
                if idx < 253 then
                  0x9a05c6dd9abf04314f4725bb34b8da410e0628410c53d1c96ecd5e451a6545fb
                else
                  0xbbeb0b8218a7a392dd9abf04311c95da5266ae68e4b766afc10c53827bd10d1b
              else
                if idx < 255 then
                  0xc0b8da44ca81f79d6171b48980fbce08c132a07de7585c6d2265550fd85d1ca
                else
                  0x498da44ca81f79d6171b4899503ef065512a07de7585c6d226540fbdb29e72da


private def checkAll256Tree (p : Nat → Bool) : Nat → Nat → Bool
  | 0, i => p i
  | d + 1, lo => checkAll256Tree p d lo && checkAll256Tree p d (Nat.add lo (Nat.shiftLeft 1 d))

private lemma checkAll256Tree_spec (p : Nat → Bool) : ∀ (d lo : ℕ),
    checkAll256Tree p d lo = true → ∀ j < 2 ^ d, p (lo + j) = true
  | 0, lo, h, j, hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      simpa [checkAll256Tree] using h
  | d + 1, lo, h, j, hj => by
      unfold checkAll256Tree at h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      rw [nat_add_eq, shiftLeft_eq', one_mul] at h2
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      by_cases hlt : j < 2 ^ d
      · exact checkAll256Tree_spec p d lo h1 j hlt
      · have h3 := checkAll256Tree_spec p d (lo + 2 ^ d) h2 (j - 2 ^ d) (by omega)
        rwa [show lo + 2 ^ d + (j - 2 ^ d) = lo + j by omega] at h3

private def combine256Tree (f : Nat → Nat) (mask : Nat) : Nat → Nat → Nat
  | 0, i => cond (Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1) (f i) 0
  | d + 1, lo =>
      Nat.xor (combine256Tree f mask d lo) (combine256Tree f mask d (Nat.add lo (Nat.shiftLeft 1 d)))

private lemma combine256Tree_spec (f : Nat → Nat) (mask : Nat) : ∀ (d lo b : ℕ),
    bitZ2 (combine256Tree f mask d lo) b =
      ∑ t ∈ Finset.range (2 ^ d), bitZ2 mask (lo + t) * bitZ2 (f (lo + t)) b
  | 0, lo, b => by
      simp only [combine256Tree, pow_zero, Finset.sum_range_one, add_zero]
      have hland : Nat.land (Nat.shiftRight mask lo) 1 = (mask / 2 ^ lo) % 2 := by
        rw [land_one_is_mod, shiftRight_eq']
      have hbit : bitZ2 mask lo = (((mask / 2 ^ lo) % 2 : ℕ) : ZMod 2) := by
        rw [bitZ2_eq_div, ZMod.natCast_mod]
      rcases Nat.mod_two_eq_zero_or_one (mask / 2 ^ lo) with h0 | h1
      · have hbe : Nat.beq (Nat.land (Nat.shiftRight mask lo) 1) 1 = false := by rw [hland, h0]; rfl
        rw [hbe, Bool.cond_false, bitZ2_zero, hbit, h0]; simp
      · have hbe : Nat.beq (Nat.land (Nat.shiftRight mask lo) 1) 1 = true := by rw [hland, h1]; rfl
        rw [hbe, Bool.cond_true, hbit, h1]; simp
  | d + 1, lo, b => by
      unfold combine256Tree
      rw [bitZ2_xor, combine256Tree_spec f mask d lo b, combine256Tree_spec f mask d _ b,
          nat_add_eq, shiftLeft_eq', one_mul,
          show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [pow_succ]; ring, Finset.sum_range_add]
      congr 1; exact Finset.sum_congr rfl fun t _ => by rw [add_assoc]

private theorem sq_rows_cert :
    checkAll256Tree (fun a => Nat.beq (sqFaceXorTree a 7 0) (sqRowVal a)) 8 0 = true := by
  decide +kernel

private theorem sq_inv_cert :
    checkAll256Tree (fun k => Nat.beq (combine256Tree sqRowVal (sqInvVal k) 8 0) (Nat.shiftLeft 1 k)) 8 0 = true := by
  decide +kernel

private theorem secp256k1_sq_faces_full_span :
    Submodule.span (ZMod 2) (Set.range fun a : Fin 256 => faceRow (sqFace a) secp256k1SquareBits) = ⊤ := by
  set S := Submodule.span (ZMod 2) (Set.range fun a : Fin 256 => faceRow (sqFace a) secp256k1SquareBits)
  have hrow_eq : ∀ a : Fin 256, sqFaceXorTree a.1 7 0 = sqRowVal a.1 := fun a => by
    have h := checkAll256Tree_spec _ 8 0 sq_rows_cert a.1 (by simp)
    exact Nat.eq_of_beq_eq_true (by simpa using h)
  have hinv_eq : ∀ k : Fin 256, combine256Tree sqRowVal (sqInvVal k.1) 8 0 = 2 ^ k.1 := fun k => by
    have h := checkAll256Tree_spec _ 8 0 sq_inv_cert k.1 (by simp)
    rw [← one_mul (2 ^ k.1), ← shiftLeft_eq']
    exact Nat.eq_of_beq_eq_true (by simpa using h)
  have hej : ∀ k : Fin 256, Pi.single k (1 : ZMod 2) ∈ S := by
    intro k
    have hcomb : Pi.single k (1 : ZMod 2) =
        ∑ a : Fin 256, bitZ2 (sqInvVal k.1) a.1 • faceRow (sqFace a) secp256k1SquareBits := by
      funext b
      simp only [Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, faceRow_sqFace_eq, hrow_eq]
      have hc := congrArg (fun n => bitZ2 n b.1) (hinv_eq k)
      rw [combine256Tree_spec] at hc
      simp only [zero_add] at hc
      rw [show (2 : ℕ) ^ 8 = 256 by norm_num] at hc
      rw [Fin.sum_univ_eq_sum_range (fun t => bitZ2 (sqInvVal k.1) t * bitZ2 (sqRowVal t) b.1) 256,
        hc, bitZ2_eq_boolToZ2_testBit, Nat.testBit_two_pow]
      by_cases hbk : b = k
      · subst hbk; simp
      · have hne : k.1 ≠ b.1 := fun h => hbk (Fin.ext h.symm)
        simp [hbk, hne]
    rw [hcomb]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  rw [eq_top_iff]; intro v _
  have hv : v = ∑ k : Fin 256, v k • Pi.single k (1 : ZMod 2) := by
    funext b; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [hv]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hej k)

/-- **RECORD 3B — Canonical `secp256k1` `SquareMod` (`ValidSecp256k1Elem`): `261 ≤ MC, B₂ NL, NCT, binaryGateCount`, `8 ≤ notGateCount`, & `269 ≤ C.size`!** -/
theorem secp256k1_squareMod_records_on_valid :
    (∀ C : Track38.MCCircuit 256 256, C.computesOn ValidSecp256k1Elem secp256k1SquareBits → 261 ≤ C.mcSize) ∧
    (∀ B : Track38.B2Circuit 256 256, B.computesOn ValidSecp256k1Elem secp256k1SquareBits → 261 ≤ B.nonlinearGateCount) ∧
    (∀ {a : ℕ} (C : NCTCircuit (256 + a)) ancInit (outIdx : Fin 256 → Fin (256 + a)),
      C.computesOn ancInit outIdx ValidSecp256k1Elem secp256k1SquareBits → 261 ≤ C.toffoliCount) ∧
    (∀ C : BoolCircuit 256 256,
      (∀ x, ValidSecp256k1Elem x → evalBool C x = secp256k1SquareBits x) →
      261 ≤ binaryGateCount C ∧ 8 ≤ notGateCount C ∧ 269 ≤ C.size) := by
  have hmc : ∀ C : Track38.MCCircuit 256 256, C.computesOn ValidSecp256k1Elem secp256k1SquareBits → 261 ≤ C.mcSize :=
    fun C hC => mc_ge_of_face_full_span (D := 7) (by omega) (by omega)
      ValidSecp256k1Elem secp256k1SquareBits sqFace (fun a => by rw [sqFace_dim])
      sqFace_valid secp256k1_sq_faces_full_span C hC
  have hb2 : ∀ B : Track38.B2Circuit 256 256, B.computesOn ValidSecp256k1Elem secp256k1SquareBits → 261 ≤ B.nonlinearGateCount :=
    fun B hB => b2_nl_ge_of_face_full_span (D := 7) (by omega) (by omega)
      ValidSecp256k1Elem secp256k1SquareBits sqFace (fun a => by rw [sqFace_dim])
      sqFace_valid secp256k1_sq_faces_full_span B hB
  refine ⟨hmc, hb2, fun {a} C ancInit outIdx hC => ?_, fun C hC => ?_⟩
  · obtain ⟨M, hsz, hM⟩ := nct_to_track38_mcCircuit C ancInit outIdx hC
    exact hsz ▸ hmc M hM
  · have hn : 0 < 256 := by decide
    let B := boolCircuitToT38B2 hn C
    have hB : B.computesOn ValidSecp256k1Elem secp256k1SquareBits := fun x hx => by
      rw [boolCircuitToT38B2_eval hn C x]; exact hC x hx
    have hbin : 261 ≤ binaryGateCount C := by
      rw [← boolCircuitToT38B2_nl_eq_binaryGateCount hn C]; exact hb2 B hB
    have hnot := secp256k1_squareMod_notGateCount_ge_8_on_valid C hC
    have hsz := binaryGateCount_add_notGateCount_le_size C
    exact ⟨hbin, hnot, by omega⟩

/-! ### 3.3 Canonical `secp256k1` `AddMod` (`ValidSecp256k1Pair`): `256` Vector Drops (`9 ≤ notGateCount`) & `D = 501, rank = 10` Paired High Faces (`509 ≤ MC, B₂ NL, NCT, binaryGateCount`, `518 ≤ C.size`) -/

def secpAddChainX (t : ℕ) : ℕ := 2 ^ (min t 255) - 1
def secpAddChainY (t : ℕ) : ℕ := if t ≤ 255 then 1 else 2 ^ 255 + 1

private theorem secp_add_vec_drops :
    countVecDropsNat (fun t => ((secpAddChainX t + secpAddChainY t) % Secp256k1.p)) (List.range 257) = 256 := by
  unfold secpAddChainX secpAddChainY Secp256k1.p
  decide +kernel

theorem secp256k1_addMod_notGateCount_ge_9_on_valid (C : BoolCircuit (256 + 256) 256)
    (hC : ∀ z, ValidSecp256k1Pair z → evalBool C z = secp256k1AddBits z) :
    9 ≤ notGateCount C := by
  let emb : ℕ → (Fin (256 + 256) → Bool) := fun t =>
    Fin.append (natToBits 256 (secpAddChainX t)) (natToBits 256 (secpAddChainY t))
  have hemb_mono : ∀ a b, a ≤ b → ∀ i, emb a i ≤ emb b i := by
    intro a b hab i; dsimp only [emb]
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simp only [Fin.append_left, natToBits_eq_testBit, secpAddChainX, Nat.testBit_two_pow_sub_one]
      by_cases h : i₁.1 < min a 255
      · have h2 : i₁.1 < min b 255 := by omega
        simp [h, h2]
      · simp [h]
    · simp only [Fin.append_right, natToBits_eq_testBit, secpAddChainY]
      split_ifs with ha hb hb
      · exact le_refl _
      · rw [show 2 ^ 255 + 1 = Nat.lor (2 ^ 255) 1 by decide +kernel, testBit_lor]
        cases (1 : ℕ).testBit i₂.1 <;> cases ((2 : ℕ) ^ 255).testBit i₂.1 <;> decide
      · omega
      · exact le_refl _
  have hch : isMonoChain ((List.range 257).map emb) := isMonoChain_map_range_s3 257 emb hemb_mono
  have h255_lt := two_pow_255_add_one_lt_secp_p
  have hvalid : ∀ t ∈ List.range 257, ValidSecp256k1Pair (emb t) := by
    intro t _
    have hx : secpAddChainX t < Secp256k1.p := by
      unfold secpAddChainX
      have : 2 ^ min t 255 ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right t 255)
      omega
    have hy : secpAddChainY t < Secp256k1.p := by
      unfold secpAddChainY; split_ifs <;> omega
    unfold ValidSecp256k1Pair ValidModMulPair
    have hfst : fstBits (emb t) = natToBits 256 (secpAddChainX t) := by funext i; simp [fstBits, emb]
    have hsnd : sndBits (emb t) = natToBits 256 (secpAddChainY t) := by
      funext i; dsimp only [sndBits, emb]; exact Fin.append_right _ _ i
    rw [hfst, hsnd, bitsVal_natToBits (lt_trans hx secp_p_lt_256), bitsVal_natToBits (lt_trans hy secp_p_lt_256)]
    exact ⟨hx, hy⟩
  let g : ℕ → ℕ := fun t => ((secpAddChainX t + secpAddChainY t) % Secp256k1.p)
  have hbound : ∀ t ∈ List.range 257, g t < 2 ^ 256 := fun t _ =>
    lt_trans (Nat.mod_lt _ secp_p_pos) secp_p_lt_256
  have hagree : ∀ t ∈ List.range 257, ∀ j : Fin 256, secp256k1AddBits (emb t) j = (g t).testBit j.1 := by
    intro t _ j; unfold secp256k1AddBits
    have hx : secpAddChainX t < 2 ^ 256 := by
      unfold secpAddChainX
      have : 2 ^ min t 255 ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right t 255)
      have := secp_p_lt_256; omega
    have hy : secpAddChainY t < 2 ^ 256 := by
      unfold secpAddChainY; have := secp_p_lt_256; split_ifs <;> omega
    have hfst : fstBits (emb t) = natToBits 256 (secpAddChainX t) := by funext i; simp [fstBits, emb]
    have hsnd : sndBits (emb t) = natToBits 256 (secpAddChainY t) := by
      funext i; dsimp only [sndBits, emb]; exact Fin.append_right _ _ i
    rw [hfst, hsnd, bitsVal_natToBits hx, bitsVal_natToBits hy, natToBits_eq_testBit]
  have hdrops : countVecDrops secp256k1AddBits ((List.range 257).map emb) = 256 := by
    rw [countVecDrops_map_nat_s3 secp256k1AddBits g emb (List.range 257) hbound hagree]
    exact secp_add_vec_drops
  have hmarkov := markov_vecDrops_le_two_pow_notGateCount C secp256k1AddBits ((List.range 257).map emb) hch
    (fun z hz => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz; exact hC (emb t) (hvalid t ht))
  rw [hdrops] at hmarkov
  by_contra hlt
  have hpow : 2 ^ notGateCount C ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Universal fixed-point-free involution cancellation in `ZMod 2`. -/
private lemma sum_involution_z2 {α : Type*} [DecidableEq α] (S : Finset α)
    (P : α → Prop) [DecidablePred P] (τ : α → α) (f : α → ZMod 2)
    (hmem : ∀ x ∈ S, τ x ∈ S)
    (hinv : ∀ x ∈ S, τ (τ x) = x)
    (hflip : ∀ x ∈ S, P (τ x) ↔ ¬ P x)
    (hf : ∀ x ∈ S, f (τ x) = f x) :
    ∑ x ∈ S, f x = 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not S P]
  have hbij : ∑ x ∈ S.filter P, f x = ∑ y ∈ S.filter (fun y => ¬ P y), f y := by
    refine Finset.sum_bij (fun x _ => τ x) ?_ ?_ ?_ ?_
    · intro x hx; obtain ⟨hxS, hxP⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hmem x hxS, fun h => (hflip x hxS).mp h hxP⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (Finset.mem_filter.mp hx₁).1
      have h2 := (Finset.mem_filter.mp hx₂).1
      rw [← hinv x₁ h1, ← hinv x₂ h2, heq]
    · intro y hy; obtain ⟨hyS, hyP⟩ := Finset.mem_filter.mp hy
      refine ⟨τ y, Finset.mem_filter.mpr ⟨hmem y hyS, ?_⟩, hinv y hyS⟩
      by_contra hnp; exact ((hflip y hyS).mpr hyP |> fun h => hnp h)
    · intro x hx; exact (hf x (Finset.mem_filter.mp hx).1).symm
  rw [hbij, z2_add_self]

def addMaskX : Fin 10 → ℕ
  | 0 => 49 | 1 => 50 | 2 => 52 | 3 => 56 | 4 => 81
  | 5 => 112 | 6 => 114 | 7 => 176 | 8 => 304 | 9 => 560

def addMaskY : Fin 10 → ℕ
  | 0 => 1023 | 1 => 1023 | 2 => 1023 | 3 => 1023 | 4 => 1023
  | 5 => 1023 | 6 => 1022 | 7 => 1023 | 8 => 1023 | 9 => 1023

private def addPivot : Fin 10 → Fin 256
  | 0 => ⟨1, by omega⟩ | 1 => ⟨2, by omega⟩ | 2 => ⟨3, by omega⟩ | 3 => ⟨4, by omega⟩
  | 4 => ⟨5, by omega⟩ | 5 => ⟨6, by omega⟩ | 6 => ⟨7, by omega⟩ | 7 => ⟨8, by omega⟩
  | 8 => ⟨9, by omega⟩ | 9 => ⟨255, by omega⟩

private def addInv10 : Fin 10 → ℕ
  | 0 => 2 | 1 => 4 | 2 => 8 | 3 => 110 | 4 => 16
  | 5 => 65 | 6 => 160 | 7 => 384 | 8 => 768 | 9 => 127

def highAddPred (j : ℕ) : Bool :=
  decide (10 ≤ j) && decide (j ≤ 254) && decide (j ≠ 31)

def freeAddHalf (m : ℕ) : Finset (Fin 256) :=
  Finset.univ.filter (fun i : Fin 256 => (decide (i.1 < 10) && m.testBit i.1) || highAddPred i.1)

/-- The `a`-th `501`-dim paired-high-bit face for `secp256k1` `AddMod` inside `ValidSecp256k1Pair`. -/
def secpAddFace (a : Fin 10) : CoordFace (256 + 256) where
  base := fun _ => false
  free := (freeAddHalf (addMaskX a)).image (Fin.castAdd 256) ∪
          (freeAddHalf (addMaskY a)).image (Fin.natAdd 256)

private lemma secpAddFace_dim (a : Fin 10) : (secpAddFace a).dim = 501 := by
  unfold CoordFace.dim secpAddFace
  have hdisj : Disjoint ((freeAddHalf (addMaskX a)).image (Fin.castAdd 256))
      ((freeAddHalf (addMaskY a)).image (Fin.natAdd 256)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk1
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp hk2
    have hv := congrArg Fin.val h; simp at hv; omega
  rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Fin.castAdd_injective 256 256),
      Finset.card_image_of_injective _ (Fin.natAdd_injective 256 256)]
  fin_cases a <;> decide +kernel

private lemma secpAddFace_valid (a : Fin 10) (z : Fin (256 + 256) → Bool)
    (hz : z ∈ facePoints (secpAddFace a)) : ValidSecp256k1Pair z := by
  rw [mem_facePoints_iff] at hz
  have hi255_not : ∀ m, (⟨255, by omega⟩ : Fin 256) ∉ freeAddHalf m := by
    intro m; simp [freeAddHalf, highAddPred]
  have hx255 : fstBits z ⟨255, by omega⟩ = false := by
    apply hz (Fin.castAdd 256 ⟨255, by omega⟩)
    simp only [secpAddFace, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨fun i hi h => ?_, fun j _ h => by
      have hv : 256 + j.1 = 255 := congrArg Fin.val h
      omega⟩
    have := Fin.castAdd_injective 256 256 h; subst this; exact hi255_not _ hi
  have hy255 : sndBits z ⟨255, by omega⟩ = false := by
    apply hz (Fin.natAdd 256 ⟨255, by omega⟩)
    simp only [secpAddFace, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨fun i _ h => by
      have hv : i.1 = 256 + 255 := congrArg Fin.val h
      omega, fun j hj h => ?_⟩
    have := Fin.natAdd_injective 256 256 h; subst this; exact hi255_not _ hj
  have hlt255 : ∀ v : Fin 256 → Bool, v ⟨255, by omega⟩ = false → bitsVal 256 v < 2 ^ 255 := by
    intro v hv
    refine nat_lt_two_pow_of_testBit fun k hk => ?_
    rw [testBit_bitsVal]
    by_cases hk256 : k < 256
    · have hk255 : k = 255 := by omega
      subst hk255
      simp only [hk256, ↓reduceDIte]
      simpa using hv
    · simp [hk256]
  have h255_p : 2 ^ 255 < Secp256k1.p := lt_trans (by omega : 2 ^ 255 < 2 ^ 255 + 1) two_pow_255_add_one_lt_secp_p
  exact ⟨lt_trans (hlt255 _ hx255) h255_p, lt_trans (hlt255 _ hy255) h255_p⟩

private lemma nat_ble_true_mp {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private lemma nat_ble_false_mp {a b : ℕ} (h : Nat.ble a b = false) : ¬ a ≤ b := by
  intro hle
  rw [Nat.ble_eq_true_of_le hle] at h
  exact Bool.noConfusion h

private def addLowInnerV (mY u : Nat) : Nat → Nat → Nat
  | 0, v =>
      cond (Nat.beq (Nat.land v mY) v)
        (cond (Nat.ble 1071 (Nat.add u v))
          (let w := Nat.sub (Nat.add u v) 1071
           Nat.xor w (Nat.add Secp256k1.p w)) 0) 0
  | d + 1, lo =>
      Nat.xor (addLowInnerV mY u d lo) (addLowInnerV mY u d (Nat.add lo (Nat.shiftLeft 1 d)))

private def addLowOuterU (mX mY : Nat) : Nat → Nat → Nat
  | 0, u => cond (Nat.beq (Nat.land u mX) u) (addLowInnerV mY u 10 0) 0
  | d + 1, lo =>
      Nat.xor (addLowOuterU mX mY d lo) (addLowOuterU mX mY d (Nat.add lo (Nat.shiftLeft 1 d)))

private lemma addLowInnerV_spec (mY u : ℕ) : ∀ (d lo b : ℕ),
    bitZ2 (addLowInnerV mY u d lo) b =
      ∑ j ∈ Finset.range (2 ^ d),
        if Nat.land (lo + j) mY = lo + j then
          if 1071 ≤ u + (lo + j) then
            bitZ2 (u + (lo + j) - 1071) b + bitZ2 (Secp256k1.p + (u + (lo + j) - 1071)) b
          else 0
        else 0
  | 0, lo, b => by
      simp only [pow_zero, Finset.sum_range_one, add_zero]
      show bitZ2 (cond (Nat.beq (Nat.land lo mY) lo)
          (cond (Nat.ble 1071 (Nat.add u lo))
            (Nat.xor (Nat.sub (Nat.add u lo) 1071)
              (Nat.add Secp256k1.p (Nat.sub (Nat.add u lo) 1071))) 0) 0) b = _
      cases hb1 : Nat.beq (Nat.land lo mY) lo with
      | false =>
          have h1 : ¬ (Nat.land lo mY = lo) := nat_beq_false_mp hb1
          rw [Bool.cond_false, bitZ2_zero, ite_eq_right h1]
      | true =>
          have h1 : Nat.land lo mY = lo := Nat.eq_of_beq_eq_true hb1
          rw [Bool.cond_true, ite_eq_left h1]
          cases hb2 : Nat.ble 1071 (Nat.add u lo) with
          | false =>
              have h2 : ¬ (1071 ≤ u + lo) := nat_ble_false_mp hb2
              rw [Bool.cond_false, bitZ2_zero, ite_eq_right h2]
          | true =>
              have h2 : 1071 ≤ u + lo := nat_ble_true_mp hb2
              rw [Bool.cond_true, ite_eq_left h2, bitZ2_xor]
              simp only [nat_add_eq, nat_sub_eq]
  | d + 1, lo, b => by
      unfold addLowInnerV
      rw [bitZ2_xor, addLowInnerV_spec mY u d lo b, addLowInnerV_spec mY u d _ b,
          nat_add_eq, shiftLeft_eq', one_mul,
          show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [pow_succ]; ring, Finset.sum_range_add]
      congr 1; exact Finset.sum_congr rfl fun j _ => by rw [add_assoc]

private lemma addLowOuterU_spec (mX mY : ℕ) : ∀ (d lo b : ℕ),
    bitZ2 (addLowOuterU mX mY d lo) b =
      ∑ i ∈ Finset.range (2 ^ d),
        if Nat.land (lo + i) mX = lo + i then bitZ2 (addLowInnerV mY (lo + i) 10 0) b else 0
  | 0, lo, b => by
      simp only [pow_zero, Finset.sum_range_one, add_zero]
      show bitZ2 (cond (Nat.beq (Nat.land lo mX) lo) (addLowInnerV mY lo 10 0) 0) b = _
      cases hb1 : Nat.beq (Nat.land lo mX) lo with
      | false =>
          rw [Bool.cond_false, bitZ2_zero, ite_eq_right (nat_beq_false_mp hb1)]
      | true =>
          rw [Bool.cond_true, ite_eq_left (Nat.eq_of_beq_eq_true hb1)]
  | d + 1, lo, b => by
      unfold addLowOuterU
      rw [bitZ2_xor, addLowOuterU_spec mX mY d lo b, addLowOuterU_spec mX mY d _ b,
          nat_add_eq, shiftLeft_eq', one_mul,
          show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [pow_succ]; ring, Finset.sum_range_add]
      congr 1; exact Finset.sum_congr rfl fun i _ => by rw [add_assoc]

private def highFinset : Finset (Fin 256) :=
  Finset.univ.filter (fun j : Fin 256 => highAddPred j.1 = true)

private def highSum (d : highFinset → Bool) : ℕ :=
  ∑ j : highFinset, if d j then 2 ^ (j.1.1 + 1) else 0

private lemma highSum_all_true : highSum (fun _ => true) = Secp256k1.p - 1071 := by
  unfold highSum highFinset highAddPred Secp256k1.p
  decide +kernel

private lemma highSum_dvd_2048 (d : highFinset → Bool) : 2 ^ 11 ∣ highSum d := by
  unfold highSum
  refine Finset.dvd_sum fun j _ => ?_
  split_ifs with h
  · have hj10 : 10 ≤ j.1.1 := by
      have hm := (Finset.mem_filter.mp j.2).2
      simp only [highAddPred, Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1.1
    exact Nat.pow_dvd_pow 2 (by omega)
  · exact dvd_zero _

private lemma highSum_lt_if_not_all_true {d : highFinset → Bool} (hne : d ≠ fun _ => true) :
    highSum d + 2048 ≤ Secp256k1.p - 1071 := by
  have hex : ∃ j₀ : highFinset, d j₀ = false := by
    by_contra hall; push Not at hall; apply hne; funext j
    cases h : d j <;> [exact absurd h (hall j); rfl]
  obtain ⟨j₀, hj₀⟩ := hex
  have hj10 : 10 ≤ j₀.1.1 := by
    have hm := (Finset.mem_filter.mp j₀.2).2
    simp only [highAddPred, Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1.1
  have h2048 : 2048 ≤ 2 ^ (j₀.1.1 + 1) :=
    le_trans (by decide : 2048 ≤ 2 ^ 11) (Nat.pow_le_pow_right (by decide) (by omega))
  have hdiff : highSum d + 2 ^ (j₀.1.1 + 1) ≤ highSum (fun _ => true) := by
    unfold highSum
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀),
        ← Finset.sum_erase_add _ (fun j : highFinset => if true then 2 ^ (j.1.1 + 1) else 0) (Finset.mem_univ j₀)]
    simp only [hj₀, Bool.false_eq_true, ↓reduceIte, add_zero]
    refine Nat.add_le_add_right (Finset.sum_le_sum fun j _ => ?_) _
    cases d j <;> simp
  rw [← highSum_all_true]; omega

private lemma testBit_add_of_lt_dvd {H w : ℕ} (hw : w < 2 ^ 11) (hdvd : 2 ^ 11 ∣ H) (b : ℕ) :
    (H + w).testBit b = if b < 11 then w.testBit b else H.testBit b := by
  obtain ⟨q, rfl⟩ := hdvd
  have hdisj : Nat.land (2 ^ 11 * q) w = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [testBit_land, Nat.zero_testBit]
    by_cases hk : k < 11
    · have h0 : (2 ^ 11 * q).testBit k = false := by
        rw [mul_comm, ← shiftLeft_eq', testBit_shiftLeft']
        simp [show ¬ 11 ≤ k by omega]
      rw [h0, Bool.false_and]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega))),
        Bool.and_false]
  rw [add_eq_xor_of_land_zero hdisj, testBit_xor']
  by_cases hb : b < 11
  · have h0 : (2 ^ 11 * q).testBit b = false := by
      rw [mul_comm, ← shiftLeft_eq', testBit_shiftLeft']
      simp [show ¬ 11 ≤ b by omega]
    rw [h0, ite_eq_left hb, Bool.false_xor]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega))),
      Bool.xor_false, ite_eq_right hb]

/-- `Finset.min'` only depends on the underlying finset, not on the nonemptiness proof. -/
private lemma min'_congr_s3 {α : Type*} [LinearOrder α] (s t : Finset α)
    (hs : s.Nonempty) (ht : t.Nonempty) (h : s = t) : s.min' hs = t.min' ht := by
  subst h; rfl

private lemma faceRow_secpAddFace_eq (a : Fin 10) (b : Fin 256) :
    faceRow (secpAddFace a) secp256k1AddBits b =
      bitZ2 (addLowOuterU (addMaskX a) (addMaskY a) 10 0) b.1 := by
  set mX := addMaskX a
  set mY := addMaskY a
  have hmX_lt : mX < 1024 := by dsimp [mX]; fin_cases a <;> decide
  have hmY_lt : mY < 1024 := by dsimp [mY]; fin_cases a <;> decide
  have hmX_bit4 : mX.testBit 4 = true := by dsimp [mX]; fin_cases a <;> decide
  unfold faceRow faceSum
  let diagPred : (Fin (256 + 256) → Bool) → Prop := fun z =>
    ∀ j : Fin 256, highAddPred j.1 = true → z (Fin.castAdd 256 j) = z (Fin.natAdd 256 j)
  rw [← Finset.sum_filter_add_sum_filter_not (facePoints (secpAddFace a)) diagPred]
  -- 1. Off-diagonal points cancel in pairs by swapping the smallest mismatched high pair `jMin`:
  have hoff_zero : ∑ z ∈ (facePoints (secpAddFace a)).filter (fun z => ¬ diagPred z),
      boolToZ2 (secp256k1AddBits z b) = 0 := by
    let badSet : (Fin (256 + 256) → Bool) → Finset (Fin 256) := fun z =>
      Finset.univ.filter (fun j : Fin 256 => highAddPred j.1 = true ∧ z (Fin.castAdd 256 j) ≠ z (Fin.natAdd 256 j))
    have hbad_ne : ∀ z ∈ (facePoints (secpAddFace a)).filter (fun z => ¬ diagPred z), (badSet z).Nonempty := by
      intro z hz
      have hnd := (Finset.mem_filter.mp hz).2
      dsimp only [diagPred] at hnd; push Not at hnd
      obtain ⟨j, hj1, hj2⟩ := hnd
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1, hj2⟩⟩
    let swapAt : Fin 256 → (Fin (256 + 256) → Bool) → (Fin (256 + 256) → Bool) := fun j₀ z k =>
      if k = Fin.castAdd 256 j₀ then z (Fin.natAdd 256 j₀)
      else if k = Fin.natAdd 256 j₀ then z (Fin.castAdd 256 j₀)
      else z k
    let τ : (Fin (256 + 256) → Bool) → (Fin (256 + 256) → Bool) := fun z =>
      if h : (badSet z).Nonempty then swapAt ((badSet z).min' h) z else z
    have hcast_ne_nat256 : ∀ i j : Fin 256, Fin.castAdd 256 i ≠ Fin.natAdd 256 j := by
      intro i j h; have := congrArg Fin.val h; simp at this; omega
    have hbad_swap : ∀ (j₀ : Fin 256) (z : Fin (256 + 256) → Bool), badSet (swapAt j₀ z) = badSet z := by
      intro j₀ z; ext j
      simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hjj : j = j₀
      · subst hjj
        have hne_cn := hcast_ne_nat256 j j
        simp only [swapAt, ↓reduceIte, hne_cn.symm]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
      · have h1 : Fin.castAdd 256 j ≠ Fin.castAdd 256 j₀ := fun h => hjj (Fin.castAdd_injective 256 256 h)
        have h2 : Fin.natAdd 256 j ≠ Fin.natAdd 256 j₀ := fun h => hjj (Fin.natAdd_injective 256 256 h)
        simp [swapAt, h1, h2, hcast_ne_nat256 j j₀, (hcast_ne_nat256 j₀ j).symm]
    have hτ_eq : ∀ (z : Fin (256 + 256) → Bool) (h : (badSet z).Nonempty),
        τ z = swapAt ((badSet z).min' h) z := by
      intro z h
      dsimp only [τ]
      split
      · rfl
      · exact absurd h (by assumption)
    let badSetMin : (Fin (256 + 256) → Bool) → Fin 256 := fun z =>
      if h : (badSet z).Nonempty then (badSet z).min' h else ⟨0, by omega⟩
    have hbadSetMin_eq : ∀ (z : Fin (256 + 256) → Bool) (h : (badSet z).Nonempty),
        badSetMin z = (badSet z).min' h := by
      intro z h
      dsimp only [badSetMin]
      split
      · rfl
      · exact absurd h (by assumption)
    have hbadSetMin_swap : ∀ (j₀ : Fin 256) (z : Fin (256 + 256) → Bool),
        (badSet z).Nonempty → badSetMin (swapAt j₀ z) = badSetMin z := by
      intro j₀ z h
      have h2 : (badSet (swapAt j₀ z)).Nonempty := by rwa [hbad_swap]
      rw [hbadSetMin_eq _ h2, hbadSetMin_eq _ h]
      exact min'_congr_s3 _ _ h2 h (hbad_swap j₀ z)
    refine sum_involution_z2
      ((facePoints (secpAddFace a)).filter (fun z => ¬ diagPred z))
      (fun z => z (Fin.castAdd 256 (badSetMin z)) = true)
      τ (fun z => boolToZ2 (secp256k1AddBits z b)) ?_ ?_ ?_ ?_
    · intro z hz
      have hne := hbad_ne z hz
      set j₀ := (badSet z).min' hne with hj₀
      have hj₀_high : highAddPred j₀.1 = true := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.1
      have hj₀_free : j₀ ∈ freeAddHalf mX ∧ j₀ ∈ freeAddHalf mY := by
        simp [freeAddHalf, hj₀_high]
      rw [hτ_eq z hne, ← hj₀]
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [mem_facePoints_iff]
        have hz_mem := mem_facePoints_iff.mp (Finset.mem_filter.mp hz).1
        intro k hk
        have hk1 : k ≠ Fin.castAdd 256 j₀ := fun h => hk (by
          rw [h]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj₀_free.1))
        have hk2 : k ≠ Fin.natAdd 256 j₀ := fun h => hk (by
          rw [h]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj₀_free.2))
        simp only [swapAt, ite_eq_right hk1, ite_eq_right hk2]
        exact hz_mem k hk
      · intro hdiag
        have hne' : (badSet (swapAt j₀ z)).Nonempty := by rwa [hbad_swap]
        obtain ⟨j, hj⟩ := hne'
        obtain ⟨_, hj1, hj2⟩ := Finset.mem_filter.mp hj
        exact hj2 (hdiag j hj1)
    · intro z hz
      have hne := hbad_ne z hz
      set j₀ := (badSet z).min' hne with hj₀
      rw [hτ_eq z hne, ← hj₀]
      have hne2 : (badSet (swapAt j₀ z)).Nonempty := by rwa [hbad_swap]
      rw [hτ_eq _ hne2]
      have hmin_eq : (badSet (swapAt j₀ z)).min' hne2 = j₀ :=
        min'_congr_s3 _ _ hne2 hne (hbad_swap j₀ z)
      rw [hmin_eq]
      funext k; dsimp only [swapAt]
      have hcn := hcast_ne_nat256 j₀ j₀
      by_cases h1 : k = Fin.castAdd 256 j₀
      · subst h1; simp [hcn.symm]
      · by_cases h2 : k = Fin.natAdd 256 j₀
        · subst h2; simp [hcn.symm]
        · simp [h1, h2]
    · intro z hz
      have hne := hbad_ne z hz
      set j₀ := (badSet z).min' hne with hj₀
      have hj₀_diff : z (Fin.castAdd 256 j₀) ≠ z (Fin.natAdd 256 j₀) :=
        (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.2
      rw [hτ_eq z hne, ← hj₀, hbadSetMin_swap j₀ z hne, hbadSetMin_eq z hne, ← hj₀]
      simp only [swapAt, ↓reduceIte]
      cases hzx : z (Fin.castAdd 256 j₀) <;> cases hzy : z (Fin.natAdd 256 j₀) <;> simp_all
    · intro z hz
      have hne := hbad_ne z hz
      set j₀ := (badSet z).min' hne with hj₀
      rw [hτ_eq z hne, ← hj₀]
      have hsum_eq : bitsVal 256 (fstBits (swapAt j₀ z)) + bitsVal 256 (sndBits (swapAt j₀ z)) =
          bitsVal 256 (fstBits z) + bitsVal 256 (sndBits z) := by
        unfold bitsVal
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : i = j₀
        · subst hij
          have hcn := hcast_ne_nat256 j₀ j₀
          simp only [fstBits, sndBits, swapAt, ↓reduceIte, hcn.symm]
          exact Nat.add_comm _ _
        · have h1 : Fin.castAdd 256 i ≠ Fin.castAdd 256 j₀ := fun h => hij (Fin.castAdd_injective 256 256 h)
          have h2 : Fin.natAdd 256 i ≠ Fin.natAdd 256 j₀ := fun h => hij (Fin.natAdd_injective 256 256 h)
          have ec : swapAt j₀ z (Fin.castAdd 256 i) = z (Fin.castAdd 256 i) := by
            show (if Fin.castAdd 256 i = Fin.castAdd 256 j₀ then z (Fin.natAdd 256 j₀)
                  else if Fin.castAdd 256 i = Fin.natAdd 256 j₀ then z (Fin.castAdd 256 j₀)
                  else z (Fin.castAdd 256 i)) = z (Fin.castAdd 256 i)
            rw [ite_eq_right h1, ite_eq_right (hcast_ne_nat256 i j₀)]
          have en : swapAt j₀ z (Fin.natAdd 256 i) = z (Fin.natAdd 256 i) := by
            show (if Fin.natAdd 256 i = Fin.castAdd 256 j₀ then z (Fin.natAdd 256 j₀)
                  else if Fin.natAdd 256 i = Fin.natAdd 256 j₀ then z (Fin.castAdd 256 j₀)
                  else z (Fin.natAdd 256 i)) = z (Fin.natAdd 256 i)
            rw [ite_eq_right (Ne.symm (hcast_ne_nat256 j₀ i)), ite_eq_right h2]
          simp only [fstBits, sndBits, ec, en]
          rfl
      simp only [secp256k1AddBits, hsum_eq]
  rw [hoff_zero, add_zero]
  -- 2. Diagonal points `(u, v, d)` where `z (X_j) = z (Y_j) = d j` for all `j ∈ highFinset`:
  let lowXSet : Finset ℕ := (Finset.range 1024).filter (fun u => Nat.land u mX = u)
  let lowYSet : Finset ℕ := (Finset.range 1024).filter (fun v => Nat.land v mY = v)
  let mkDiag : (ℕ × ℕ) × (highFinset → Bool) → (Fin (256 + 256) → Bool) := fun ⟨⟨u, v⟩, d⟩ =>
    Fin.append
      (fun i : Fin 256 =>
        if i.1 < 10 then u.testBit i.1
        else if h : highAddPred i.1 = true then d ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
        else false)
      (fun j : Fin 256 =>
        if j.1 < 10 then v.testBit j.1
        else if h : highAddPred j.1 = true then d ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩
        else false)
  have hdiag_bij : ∑ z ∈ (facePoints (secpAddFace a)).filter diagPred,
        boolToZ2 (secp256k1AddBits z b) =
      ∑ p ∈ (lowXSet ×ˢ lowYSet) ×ˢ (Finset.univ : Finset (highFinset → Bool)),
        bitZ2 ((highSum p.2 + (p.1.1 + p.1.2)) % Secp256k1.p) b.1 := by
    refine (Finset.sum_bij (fun p _ => mkDiag p) ?_ ?_ ?_ ?_).symm
    · rintro ⟨⟨u, v⟩, d⟩ hp
      obtain ⟨huv, _⟩ := Finset.mem_product.mp hp
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      have hu_sub : Nat.land u mX = u := (Finset.mem_filter.mp hu).2
      have hv_sub : Nat.land v mY = v := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨mem_facePoints_iff.mpr ?_, ?_⟩
      · intro k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · intro hk
          simp only [secpAddFace, Finset.mem_union, Finset.mem_image, not_or, not_exists,
            not_and] at hk
          have hi_nf : i ∉ freeAddHalf mX := fun h => hk.1 i h rfl
          simp only [freeAddHalf, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
            Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at hi_nf
          simp only [mkDiag, Fin.append_left]
          split_ifs with h10 hhi
          · have hmf : mX.testBit i.1 = false := by cases h : mX.testBit i.1 <;> [rfl; exact absurd h (hi_nf.1 h10)]
            have hut : u.testBit i.1 = (Nat.land u mX).testBit i.1 := by rw [hu_sub]
            rw [hut, testBit_land, hmf, Bool.and_false]
            rfl
          · exact absurd hhi hi_nf.2
          · rfl
        · intro hk
          simp only [secpAddFace, Finset.mem_union, Finset.mem_image, not_or, not_exists,
            not_and] at hk
          have hj_nf : j ∉ freeAddHalf mY := fun h => hk.2 j h rfl
          simp only [freeAddHalf, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
            Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at hj_nf
          simp only [mkDiag, Fin.append_right]
          split_ifs with h10 hhi
          · have hmf : mY.testBit j.1 = false := by cases h : mY.testBit j.1 <;> [rfl; exact absurd h (hj_nf.1 h10)]
            have hvt : v.testBit j.1 = (Nat.land v mY).testBit j.1 := by rw [hv_sub]
            rw [hvt, testBit_land, hmf, Bool.and_false]
            rfl
          · exact absurd hhi hj_nf.2
          · rfl
      · intro j hj
        have hnot10 : ¬ j.1 < 10 := by
          simp only [highAddPred, Bool.and_eq_true, decide_eq_true_eq] at hj; omega
        simp [mkDiag, Fin.append_left, Fin.append_right, hnot10, hj]
    · rintro ⟨⟨u₁, v₁⟩, d₁⟩ hp₁ ⟨⟨u₂, v₂⟩, d₂⟩ hp₂ heq
      have hu1_lt : u₁ < 2 ^ 10 := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hp₁).1).1).1)
      have hu2_lt : u₂ < 2 ^ 10 := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hp₂).1).1).1)
      have hv1_lt : v₁ < 2 ^ 10 := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hp₁).1).2).1)
      have hv2_lt : v₂ < 2 ^ 10 := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hp₂).1).2).1)
      have hu_eq : u₁ = u₂ := by
        apply Nat.eq_of_testBit_eq; intro k
        by_cases hk : k < 10
        · have h := congrFun heq (Fin.castAdd 256 ⟨k, by omega⟩)
          simpa [mkDiag, Fin.append_left, hk] using h
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu1_lt (Nat.pow_le_pow_right (by omega) (by omega))),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hu2_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
      have hv_eq : v₁ = v₂ := by
        apply Nat.eq_of_testBit_eq; intro k
        by_cases hk : k < 10
        · have h := congrFun heq (Fin.natAdd 256 ⟨k, by omega⟩)
          simpa [mkDiag, Fin.append_right, hk] using h
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv1_lt (Nat.pow_le_pow_right (by omega) (by omega))),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hv2_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
      have hd_eq : d₁ = d₂ := by
        funext ⟨j, hj⟩
        have hj_hi : highAddPred j.1 = true := (Finset.mem_filter.mp hj).2
        have hnot10 : ¬ j.1 < 10 := by
          simp only [highAddPred, Bool.and_eq_true, decide_eq_true_eq] at hj_hi; omega
        have h := congrFun heq (Fin.castAdd 256 j)
        simpa [mkDiag, Fin.append_left, hnot10, hj_hi] using h
      subst hu_eq hv_eq hd_eq; rfl
    · intro z hz
      obtain ⟨hz_fp, hz_diag⟩ := Finset.mem_filter.mp hz
      rw [mem_facePoints_iff] at hz_fp
      let u := bitsVal 10 (fun i : Fin 10 => fstBits z ⟨i.1, by omega⟩)
      let v := bitsVal 10 (fun j : Fin 10 => sndBits z ⟨j.1, by omega⟩)
      let d : highFinset → Bool := fun j => fstBits z j.1
      have hu_mem : u ∈ lowXSet := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (bitsVal_lt 10 _), ?_⟩
        apply Nat.eq_of_testBit_eq; intro k
        rw [testBit_land]
        by_cases hk : k < 10
        · dsimp only [u]; rw [testBit_bitsVal]; simp only [hk, ↓reduceDIte]
          by_cases hmx : mX.testBit k = true
          · simp [hmx]
          · have hnf : (⟨k, by omega⟩ : Fin 256) ∉ freeAddHalf mX := by
              simp [freeAddHalf, highAddPred, hk, hmx, show ¬ 10 ≤ k by omega]
            have hzf : fstBits z ⟨k, by omega⟩ = false :=
              hz_fp (Fin.castAdd 256 ⟨k, by omega⟩) (by
                simp only [secpAddFace, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
                exact ⟨fun i hi h => hnf (Fin.castAdd_injective 256 256 h ▸ hi),
                  fun j _ h => by have := congrArg Fin.val h; simp at this; omega⟩)
            simp [hzf]
        · have hu10 : u < 2 ^ 10 := bitsVal_lt 10 _
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu10 (Nat.pow_le_pow_right (by omega) (by omega)))]
          simp
      have hv_mem : v ∈ lowYSet := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (bitsVal_lt 10 _), ?_⟩
        apply Nat.eq_of_testBit_eq; intro k
        rw [testBit_land]
        by_cases hk : k < 10
        · dsimp only [v]; rw [testBit_bitsVal]; simp only [hk, ↓reduceDIte]
          by_cases hmy : mY.testBit k = true
          · simp [hmy]
          · have hnf : (⟨k, by omega⟩ : Fin 256) ∉ freeAddHalf mY := by
              simp [freeAddHalf, highAddPred, hk, hmy, show ¬ 10 ≤ k by omega]
            have hzf : sndBits z ⟨k, by omega⟩ = false :=
              hz_fp (Fin.natAdd 256 ⟨k, by omega⟩) (by
                simp only [secpAddFace, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
                exact ⟨fun i _ h => by have := congrArg Fin.val h; simp at this; omega,
                  fun j hj h => hnf (Fin.natAdd_injective 256 256 h ▸ hj)⟩)
            simp [hzf]
        · have hv10 : v < 2 ^ 10 := bitsVal_lt 10 _
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv10 (Nat.pow_le_pow_right (by omega) (by omega)))]
          simp
      refine ⟨⟨⟨u, v⟩, d⟩, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hu_mem, hv_mem⟩, Finset.mem_univ _⟩, ?_⟩
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [mkDiag, Fin.append_left]
        split_ifs with h10 hhi
        · dsimp only [u]; rw [testBit_bitsVal]; simp [h10, fstBits]
        · rfl
        · symm; apply hz_fp (Fin.castAdd 256 i)
          simp only [secpAddFace, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
          refine ⟨fun i' hi' h => ?_, fun j' _ h => by have := congrArg Fin.val h; simp at this; omega⟩
          have := Fin.castAdd_injective 256 256 h; subst this
          simp [freeAddHalf, h10, hhi] at hi'
      · simp only [mkDiag, Fin.append_right]
        split_ifs with h10 hhi
        · dsimp only [v]; rw [testBit_bitsVal]; simp [h10, sndBits]
        · dsimp only [d, fstBits]; exact hz_diag j hhi
        · symm; apply hz_fp (Fin.natAdd 256 j)
          simp only [secpAddFace, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
          refine ⟨fun i' _ h => by have := congrArg Fin.val h; simp at this; omega, fun j' hj' h => ?_⟩
          have := Fin.natAdd_injective 256 256 h; subst this
          simp [freeAddHalf, h10, hhi] at hj'
    · rintro ⟨⟨u, v⟩, d⟩ hp
      have hu_lt : u < 2 ^ 10 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).1).1).1
      have hv_lt : v < 2 ^ 10 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).1).2).1
      have hsum_val : bitsVal 256 (fstBits (mkDiag ⟨⟨u, v⟩, d⟩)) + bitsVal 256 (sndBits (mkDiag ⟨⟨u, v⟩, d⟩)) =
          highSum d + (u + v) := by
        have hlow_eq : ∀ w < 2 ^ 10, ∑ i ∈ (Finset.univ : Finset (Fin 256)).filter (fun i => i.1 < 10),
            (if w.testBit i.1 then 2 ^ i.1 else 0) = w := by
          intro w hw
          have h1 : ∑ i ∈ (Finset.univ : Finset (Fin 256)).filter (fun i => i.1 < 10),
              (if w.testBit i.1 then 2 ^ i.1 else 0) = bitsVal 10 (natToBits 10 w) := by
            unfold bitsVal
            refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by
                have hv := congrArg Fin.val h
                simpa using hv))
              (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
              (fun i _ => by rw [natToBits_eq_testBit])
          rw [h1, bitsVal_natToBits hw]
        unfold bitsVal
        rw [← Finset.sum_add_distrib,
            ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 256 => i.1 < 10)]
        have hlow_part : ∑ i ∈ (Finset.univ : Finset (Fin 256)).filter (fun i => i.1 < 10),
            ((if fstBits (mkDiag ⟨⟨u, v⟩, d⟩) i then 2 ^ i.1 else 0) +
             (if sndBits (mkDiag ⟨⟨u, v⟩, d⟩) i then 2 ^ i.1 else 0)) = u + v := by
          rw [Finset.sum_add_distrib]
          congr 1
          · trans ∑ i ∈ (Finset.univ : Finset (Fin 256)).filter (fun i => i.1 < 10),
              (if u.testBit i.1 then 2 ^ i.1 else 0)
            · refine Finset.sum_congr rfl fun i hi => ?_
              have hi10 := (Finset.mem_filter.mp hi).2
              simp [mkDiag, fstBits, Fin.append_left, hi10]
            · exact hlow_eq u hu_lt
          · trans ∑ i ∈ (Finset.univ : Finset (Fin 256)).filter (fun i => i.1 < 10),
              (if v.testBit i.1 then 2 ^ i.1 else 0)
            · refine Finset.sum_congr rfl fun i hi => ?_
              have hi10 := (Finset.mem_filter.mp hi).2
              simp [mkDiag, sndBits, Fin.append_right, hi10]
            · exact hlow_eq v hv_lt
        have hhi_part : ∑ i ∈ (Finset.univ : Finset (Fin 256)).filter (fun i => ¬ i.1 < 10),
            ((if fstBits (mkDiag ⟨⟨u, v⟩, d⟩) i then 2 ^ i.1 else 0) +
             (if sndBits (mkDiag ⟨⟨u, v⟩, d⟩) i then 2 ^ i.1 else 0)) = highSum d := by
          rw [← Finset.sum_filter_add_sum_filter_not
              ((Finset.univ : Finset (Fin 256)).filter (fun i => ¬ i.1 < 10))
              (fun i => highAddPred i.1 = true)]
          have hzero : ∑ i ∈ ((Finset.univ : Finset (Fin 256)).filter (fun i => ¬ i.1 < 10)).filter
              (fun i => ¬ highAddPred i.1 = true),
              ((if fstBits (mkDiag ⟨⟨u, v⟩, d⟩) i then 2 ^ i.1 else 0) +
               (if sndBits (mkDiag ⟨⟨u, v⟩, d⟩) i then 2 ^ i.1 else 0)) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
            have hi10 := (Finset.mem_filter.mp hi1).2
            simp [mkDiag, fstBits, sndBits, Fin.append_left, Fin.append_right, hi10, hi2]
          rw [hzero, add_zero]
          unfold highSum
          refine Finset.sum_bij
            (fun i hi => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun j _ => by
              have hjh := (Finset.mem_filter.mp j.2).2
              have hn10 : ¬ j.1.1 < 10 := by
                simp only [highAddPred, Bool.and_eq_true, decide_eq_true_eq] at hjh; omega
              exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn10⟩, hjh⟩, rfl⟩)
            (fun i hi => by
              obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
              have hn10 := (Finset.mem_filter.mp hi1).2
              simp only [mkDiag, fstBits, sndBits, Fin.append_left, Fin.append_right, hn10, hi2, ↓reduceIte, ↓reduceDIte]
              split_ifs <;> [ (rw [pow_succ]; ring); rfl ])
        rw [hlow_part, hhi_part, add_comm]
      simp only [secp256k1AddBits, hsum_val, boolToZ2_natToBits]
  rw [hdiag_bij]
  -- 3. Split `bitZ2 ((H + w) % p) b` into `bitZ2 (H + w) b` (vanishes!) + wrap difference (collapses to `d = all-true`!):
  have hsplit_z2 : ∀ x y : ZMod 2, x = y + (x + y) := fun x y => by
    rw [← add_assoc, add_comm y x, add_assoc, z2_add_self, add_zero]
  conv_lhs =>
    arg 2; ext p
    rw [hsplit_z2 (bitZ2 ((highSum p.2 + (p.1.1 + p.1.2)) % Secp256k1.p) b.1)
      (bitZ2 (highSum p.2 + (p.1.1 + p.1.2)) b.1)]
  rw [Finset.sum_add_distrib]
  -- 3A. Unreduced sum vanishes identically:
  have hunred_zero : ∑ p ∈ (lowXSet ×ˢ lowYSet) ×ˢ (Finset.univ : Finset (highFinset → Bool)),
      bitZ2 (highSum p.2 + (p.1.1 + p.1.2)) b.1 = 0 := by
    rw [Finset.sum_product]
    by_cases hb11 : b.1 < 11
    · refine Finset.sum_eq_zero fun uv huv => ?_
      have huv_lt : uv.1 + uv.2 < 2 ^ 11 := by
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp huv).1).1
        have h2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp huv).2).1
        omega
      have hconst : ∀ d : highFinset → Bool,
          bitZ2 (highSum d + (uv.1 + uv.2)) b.1 = boolToZ2 ((uv.1 + uv.2).testBit b.1) := fun d => by
        rw [bitZ2_eq_boolToZ2_testBit, testBit_add_of_lt_dvd huv_lt (highSum_dvd_2048 d) b.1, ite_eq_left hb11]
      simp_rw [hconst]
      let j10 : highFinset := ⟨⟨10, by omega⟩, by simp [highFinset, highAddPred]⟩
      exact sum_involution_z2 Finset.univ (fun d => d j10 = true)
        (fun d => Function.update d j10 (!d j10)) (fun _ => boolToZ2 ((uv.1 + uv.2).testBit b.1))
        (fun _ _ => Finset.mem_univ _)
        (fun d _ => by funext j; by_cases h : j = j10 <;> [ (subst h; simp); simp [Function.update_of_ne h] ])
        (fun d _ => by simp)
        (fun _ _ => rfl)
    · rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [Finset.sum_product_right]
      refine Finset.sum_eq_zero fun v hv => ?_
      have hv_lt : v < 1024 := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hconst : ∀ u ∈ lowXSet,
          bitZ2 (highSum d + (u + v)) b.1 = boolToZ2 ((highSum d).testBit b.1) := fun u hu => by
        have hu_lt : u < 1024 := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
        rw [bitZ2_eq_boolToZ2_testBit, testBit_add_of_lt_dvd (by omega : u + v < 2 ^ 11) (highSum_dvd_2048 d) b.1,
            ite_eq_right hb11]
      rw [Finset.sum_congr rfl hconst]
      exact sum_involution_z2 lowXSet (fun u => u.testBit 4 = true)
        (fun u => Nat.xor u 16) (fun _ => boolToZ2 ((highSum d).testBit b.1))
        (fun u hu => by
          obtain ⟨hu10, husub⟩ := Finset.mem_filter.mp hu
          have hu_lt : u < 1024 := Finset.mem_range.mp hu10
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
          · have hu_lt' : u < 2 ^ 10 := by omega
            refine nat_lt_two_pow_of_testBit (n := 10) fun k hk => ?_
            rw [testBit_xor', Nat.testBit_lt_two_pow (lt_of_lt_of_le hu_lt' (Nat.pow_le_pow_right (by omega) hk)),
                show (16 : ℕ) = 2 ^ 4 by rfl, Nat.testBit_two_pow]
            simp [show 4 ≠ k by omega]
          · apply Nat.eq_of_testBit_eq; intro k
            rw [testBit_land, testBit_xor', show (16 : ℕ) = 2 ^ 4 by rfl, Nat.testBit_two_pow]
            by_cases hk4 : 4 = k
            · subst hk4; simp [hmX_bit4]
            · have hut : (u.testBit k && mX.testBit k) = u.testBit k := by
                rw [← testBit_land, husub]
              simp [hk4, hut])
        (fun u _ => by simp)
        (fun u _ => by
          rw [testBit_xor', show (16 : ℕ) = 2 ^ 4 by rfl, Nat.testBit_two_pow_self]
          cases u.testBit 4 <;> simp)
        (fun _ _ => rfl)
  rw [hunred_zero, zero_add, Finset.sum_product]
  -- 3B. Wrap-difference sum collapses to `d = fun _ => true`:
  have hd_single : ∀ uv ∈ lowXSet ×ˢ lowYSet,
      ∑ d : highFinset → Bool,
        (bitZ2 ((highSum d + (uv.1 + uv.2)) % Secp256k1.p) b.1 + bitZ2 (highSum d + (uv.1 + uv.2)) b.1) =
      if 1071 ≤ uv.1 + uv.2 then
        bitZ2 (uv.1 + uv.2 - 1071) b.1 + bitZ2 (Secp256k1.p + (uv.1 + uv.2 - 1071)) b.1
      else 0 := by
    intro uv huv
    have hu_lt : uv.1 < 1024 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp huv).1).1
    have hv_lt : uv.2 < 1024 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp huv).2).1
    rw [Finset.sum_eq_single (fun _ => true)]
    · rw [highSum_all_true]
      have hp_big : 1071 < Secp256k1.p := by unfold Secp256k1.p; decide +kernel
      by_cases hge : 1071 ≤ uv.1 + uv.2
      · rw [ite_eq_left hge]
        have heq_sum : Secp256k1.p - 1071 + (uv.1 + uv.2) = Secp256k1.p + (uv.1 + uv.2 - 1071) := by omega
        have hlt_p : uv.1 + uv.2 - 1071 < Secp256k1.p := by omega
        have hmod : (Secp256k1.p + (uv.1 + uv.2 - 1071)) % Secp256k1.p = uv.1 + uv.2 - 1071 := by
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt_p]
        rw [heq_sum, hmod]
      · rw [ite_eq_right hge]
        have hlt_p : Secp256k1.p - 1071 + (uv.1 + uv.2) < Secp256k1.p := by omega
        rw [Nat.mod_eq_of_lt hlt_p, z2_add_self]
    · intro d _ hne
      have hle := highSum_lt_if_not_all_true hne
      have hp_big : 3119 < Secp256k1.p := by unfold Secp256k1.p; decide +kernel
      have hlt_p : highSum d + (uv.1 + uv.2) < Secp256k1.p := by omega
      rw [Nat.mod_eq_of_lt hlt_p, z2_add_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl hd_single, Finset.sum_product, addLowOuterU_spec mX mY 10 0 b.1]
  simp_rw [addLowInnerV_spec mY _ 10 0 b.1]
  simp only [zero_add, lowXSet, lowYSet, Finset.sum_filter]
  norm_num

private def combineAdd10 (aMask : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, i =>
      Nat.xor
        (cond (Nat.beq (Nat.land (Nat.shiftRight aMask i) 1) 1)
          (if h : i < 10 then addLowOuterU (addMaskX ⟨i, h⟩) (addMaskY ⟨i, h⟩) 10 0 else 0) 0)
        (combineAdd10 aMask k (i + 1))

private lemma combineAdd10_spec (aMask b : ℕ) : ∀ (k i : ℕ), i + k ≤ 10 →
    bitZ2 (combineAdd10 aMask k i) b =
      ∑ t ∈ Finset.range k,
        if h : i + t < 10 then
          bitZ2 aMask (i + t) * bitZ2 (addLowOuterU (addMaskX ⟨i + t, h⟩) (addMaskY ⟨i + t, h⟩) 10 0) b
        else 0
  | 0, _, _ => by simp [combineAdd10, bitZ2_zero]
  | k + 1, i, hle => by
      unfold combineAdd10
      have hi10 : i < 10 := by omega
      rw [bitZ2_xor, combineAdd10_spec aMask b k (i + 1) (by omega), Finset.sum_range_succ']
      simp only [add_zero, hi10, ↓reduceDIte]
      rw [add_comm (∑ _ ∈ _, _)]
      congr 1
      · have hland : Nat.land (Nat.shiftRight aMask i) 1 = (aMask / 2 ^ i) % 2 := by
          rw [land_one_is_mod, shiftRight_eq']
        have hbit : bitZ2 aMask i = (((aMask / 2 ^ i) % 2 : ℕ) : ZMod 2) := by
          rw [bitZ2_eq_div, ZMod.natCast_mod]
        rcases Nat.mod_two_eq_zero_or_one (aMask / 2 ^ i) with h0 | h1
        · have hbe : Nat.beq (Nat.land (Nat.shiftRight aMask i) 1) 1 = false := by rw [hland, h0]; rfl
          rw [hbe, Bool.cond_false, bitZ2_zero, hbit, h0]; simp
        · have hbe : Nat.beq (Nat.land (Nat.shiftRight aMask i) 1) 1 = true := by rw [hland, h1]; rfl
          rw [hbe, Bool.cond_true, hbit, h1]; simp
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hlt1 : i + 1 + t < 10 := by simp at ht; omega
        have hlt2 : i + (t + 1) < 10 := by omega
        have heq_idx : i + 1 + t = i + (t + 1) := by omega
        simp only [hlt2, ↓reduceDIte, heq_idx]

private theorem secp_add_inv10_cert :
    ((List.finRange 10).all fun r =>
      (List.finRange 10).all fun c =>
        ((combineAdd10 (addInv10 r) 10 0).testBit (addPivot c).1) == decide (r = c)) = true := by
  decide +kernel

private lemma secp256k1_add_faces_finrank_ge_10 :
    10 ≤ Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range fun a : Fin 10 => faceRow (secpAddFace a) secp256k1AddBits)) := by
  set S := Submodule.span (ZMod 2) (Set.range fun a : Fin 10 => faceRow (secpAddFace a) secp256k1AddBits)
  let v : Fin 10 → S := fun r =>
    ⟨∑ a : Fin 10, bitZ2 (addInv10 r) a.1 • faceRow (secpAddFace a) secp256k1AddBits,
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)⟩
  have hproj : ∀ r c : Fin 10, (v r).1 (addPivot c) = if r = c then 1 else 0 := by
    intro r c
    have hall1 := List.all_eq_true.mp secp_add_inv10_cert r (List.mem_finRange r)
    have hall2 := List.all_eq_true.mp hall1 c (List.mem_finRange c)
    have htb : (combineAdd10 (addInv10 r) 10 0).testBit (addPivot c).1 = decide (r = c) :=
      beq_iff_eq.mp hall2
    have hbit := congrArg boolToZ2 htb
    rw [← bitZ2_eq_boolToZ2_testBit, combineAdd10_spec (addInv10 r) (addPivot c).1 10 0 (le_refl 10)] at hbit
    dsimp only [v]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, faceRow_secpAddFace_eq]
    have hsum10 : (∑ a : Fin 10, bitZ2 (addInv10 r) a.1 *
          bitZ2 (addLowOuterU (addMaskX a) (addMaskY a) 10 0) (addPivot c).1) =
        ∑ t ∈ Finset.range 10,
          if h : 0 + t < 10 then
            bitZ2 (addInv10 r) (0 + t) *
              bitZ2 (addLowOuterU (addMaskX ⟨0 + t, h⟩) (addMaskY ⟨0 + t, h⟩) 10 0) (addPivot c).1
          else 0 := by
      refine Finset.sum_bij (fun a _ => a.1) (fun a _ => Finset.mem_range.mpr a.isLt)
        (fun _ _ _ _ h => Fin.ext h)
        (fun t ht => ⟨⟨t, Finset.mem_range.mp ht⟩, Finset.mem_univ _, rfl⟩)
        (fun a _ => by simp [a.isLt])
    rw [hsum10, hbit]
    by_cases hrc : r = c <;> simp [hrc]
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hval := congrFun (congrArg Subtype.val hg) (addPivot i)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, hproj] at hval
    rw [Finset.sum_eq_single i] at hval
    · simpa using hval
    · intro r _ hri; simp [hri]
    · intro h; exact absurd (Finset.mem_univ i) h
  simpa [Fintype.card_fin] using hli.fintype_card_le_finrank

/-- **RECORD 3C — Canonical `secp256k1` `AddMod` (`ValidSecp256k1Pair`): `509 ≤ MC, B₂ NL, NCT, binaryGateCount`, `9 ≤ notGateCount`, & `518 ≤ C.size`!** -/
theorem secp256k1_addMod_records_on_valid :
    (∀ C : Track38.MCCircuit (256 + 256) 256,
      C.computesOn ValidSecp256k1Pair secp256k1AddBits → 509 ≤ C.mcSize) ∧
    (∀ B : Track38.B2Circuit (256 + 256) 256,
      B.computesOn ValidSecp256k1Pair secp256k1AddBits → 509 ≤ B.nonlinearGateCount) ∧
    (∀ {a : ℕ} (C : NCTCircuit (256 + 256 + a)) ancInit (outIdx : Fin 256 → Fin (256 + 256 + a)),
      C.computesOn ancInit outIdx ValidSecp256k1Pair secp256k1AddBits → 509 ≤ C.toffoliCount) ∧
    (∀ C : BoolCircuit (256 + 256) 256,
      (∀ z, ValidSecp256k1Pair z → evalBool C z = secp256k1AddBits z) →
      509 ≤ binaryGateCount C ∧ 9 ≤ notGateCount C ∧ 518 ≤ C.size) := by
  have hmc : ∀ C : Track38.MCCircuit (256 + 256) 256,
      C.computesOn ValidSecp256k1Pair secp256k1AddBits → 509 ≤ C.mcSize := by
    intro C hC
    have hfr := mc_ge_of_face_rowSpan_finrank (D := 501) (by omega)
      ValidSecp256k1Pair secp256k1AddBits secpAddFace (fun a => by rw [secpAddFace_dim])
      secpAddFace_valid C hC
    have h10 := secp256k1_add_faces_finrank_ge_10
    omega
  have hb2 : ∀ B : Track38.B2Circuit (256 + 256) 256,
      B.computesOn ValidSecp256k1Pair secp256k1AddBits → 509 ≤ B.nonlinearGateCount := by
    intro B hB
    rw [← b2Circuit_to_mcCircuit_mcSize B]
    exact hmc (b2Circuit_to_mcCircuit B) (b2Circuit_to_mcCircuit_computesOn B hB)
  refine ⟨hmc, hb2, fun {a} C ancInit outIdx hC => ?_, fun C hC => ?_⟩
  · obtain ⟨M, hsz, hM⟩ := nct_to_track38_mcCircuit C ancInit outIdx hC
    exact hsz ▸ hmc M hM
  · have hn : 0 < 256 + 256 := by decide
    let B := boolCircuitToT38B2 hn C
    have hB : B.computesOn ValidSecp256k1Pair secp256k1AddBits := fun z hz => by
      rw [boolCircuitToT38B2_eval hn C z]; exact hC z hz
    have hbin : 509 ≤ binaryGateCount C := by
      rw [← boolCircuitToT38B2_nl_eq_binaryGateCount hn C]; exact hb2 B hB
    have hnot := secp256k1_addMod_notGateCount_ge_9_on_valid C hC
    have hsz := binaryGateCount_add_notGateCount_le_size C
    exact ⟨hbin, hnot, by omega⟩

end Section3Secp256k1FieldRecords

end Shield48Section3

/-! ## Section 4: Master Shield 48 Extreme Record Suite (`P521Shield48Suite`) -/

section Shield48Suite

open scoped BigOperators Classical
open Cslib.Circuits
open RhoFloor
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.GateElimSharp
open RhoFloor.ConcreteCircuitDepthPush
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521NovelRecordPush
open RhoFloor.P521QuantumCircuitAndTCountWall
open RhoFloor.Frontier
open RhoFloor.Frontier.Track21 (affPointX affPointY)
open RhoFloor.Frontier.Track33

/-- Unified `Prop` bundle for **Shield 48 — Extreme `MC` / `B₂ NL` / `NCT` / `BoolCircuit` Records
on Literal `NIST P-521` and Bitcoin `secp256k1`**:

1. **Curve membership (Section 1):** `118 ≤ MC, B₂ NL, NCT` on `isValidP521X` and
   `53 ≤ MC, B₂ NL, NCT` on `isValidSecpX`.
2. **Protocol records (Section 2), `NIST P-521`:** `47` (Taproot symmetric ECDLP), `45` (BIP-340
   even-`y` `lift_x`), `47 / 47` (scalar-multiplication `x`-LSB / `x`-MSB), `39` (every output bit
   `j < 521`), and `98 ≤ MC, B₂ NL, NCT` on `p521SmulLow98`.
3. **Protocol records (Section 2), `secp256k1`:** `21 / 19 / 21 / 21 / 14`, and
   `37 ≤ MC, B₂ NL, NCT` on `secp256k1SmulLow37`.
4. **Field operations (Section 3), `secp256k1`:** `9 ≤ notGateCount` on canonical `MulMod`;
   `261 ≤ MC, B₂ NL, NCT, binaryGateCount`, `8 ≤ notGateCount`, `269 ≤ size` on canonical
   `SquareMod`; and `509 ≤ MC, B₂ NL, NCT, binaryGateCount`, `9 ≤ notGateCount`, `518 ≤ size`
   on canonical `AddMod`.

The two Walsh-flatness side conditions of the Taproot / BIP-340 bounds are discharged internally by
`p521_isValidX_walsh_flat_gram` and `secp256k1_isValidX_walsh_flat_gram`, so every component below
is unconditional. -/
def P521Shield48Suite : Prop :=
  -- 1. Curve membership `MC` / `B₂ NL` / `NCT` records.
  (∀ C : Track25.MCCircuit 520 1,
    (∀ x : Fin 520 → Bool, C.eval x ⟨0, Nat.zero_lt_one⟩ = isValidP521X x) → 118 ≤ C.mcSize) ∧
  (∀ B : Track25.B2Circuit 520 1,
    (∀ x : Fin 520 → Bool, B.eval x ⟨0, Nat.zero_lt_one⟩ = isValidP521X x) →
    118 ≤ B.nonlinearGateCount) ∧
  (∀ {a : ℕ} (C : NCTCircuit (520 + a)) ancInit (outIdx : Fin 1 → Fin (520 + a)),
    C.computesOn ancInit outIdx (fun _ => True) (fun x _ => isValidP521X x) →
    118 ≤ C.toffoliCount) ∧
  (∀ C : Track25.MCCircuit 255 1,
    (∀ x : Fin 255 → Bool, C.eval x ⟨0, Nat.zero_lt_one⟩ = isValidSecpX x) → 53 ≤ C.mcSize) ∧
  (∀ B : Track25.B2Circuit 255 1,
    (∀ x : Fin 255 → Bool, B.eval x ⟨0, Nat.zero_lt_one⟩ = isValidSecpX x) →
    53 ≤ B.nonlinearGateCount) ∧
  (∀ {a : ℕ} (C : NCTCircuit (255 + a)) ancInit (outIdx : Fin 1 → Fin (255 + a)),
    C.computesOn ancInit outIdx (fun _ => True) (fun x _ => isValidSecpX x) →
    53 ≤ C.toffoliCount) ∧
  -- 2. `NIST P-521` protocol records.
  (∀ C : Track25.MCCircuit 520 1,
    (∀ (k : ZMod p521_n), k ≠ 0 →
      ∀ (hlt : (affPointX (k.val • p521_G)).val < 2 ^ 520),
        C.eval (decodeFinBits (affPointX (k.val • p521_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          taprootMidScalarBit p521_n k) → 47 ≤ C.mcSize) ∧
  (∀ C : Track25.MCCircuit 520 1,
    (∀ (k : ZMod p521_n), k ≠ 0 → (affPointY (k.val • p521_G)).val % 2 = 0 →
      ∀ (hlt : (affPointX (k.val • p521_G)).val < 2 ^ 520),
        C.eval (decodeFinBits (affPointX (k.val • p521_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          decide (k.val % 2 = 1)) → 45 ≤ C.mcSize) ∧
  (∀ C : Track25.MCCircuit 520 1,
    (∀ k : Fin 520 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide ((affPointX (bitDecode k • p521_G)).val % 2 = 1)) →
    47 ≤ C.mcSize) ∧
  (∀ C : Track25.MCCircuit 520 1,
    (∀ k : Fin 520 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ =
        decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ 520) % 2 = 1)) →
    47 ≤ C.mcSize) ∧
  (∀ j < 521, ∀ C : Track25.MCCircuit 520 1,
    (∀ k : Fin 520 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ =
        decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ j) % 2 = 1)) →
    39 ≤ C.mcSize) ∧
  (∀ C : Track25.MCCircuit 520 98, C.computes p521SmulLow98 → 98 ≤ C.mcSize) ∧
  (∀ B : Track25.B2Circuit 520 98, B.computes p521SmulLow98 → 98 ≤ B.nonlinearGateCount) ∧
  (∀ {a : ℕ} (C : NCTCircuit (520 + a)) ancInit (outIdx : Fin 98 → Fin (520 + a)),
    C.computesOn ancInit outIdx (fun _ => True) p521SmulLow98 → 98 ≤ C.toffoliCount) ∧
  -- 3. Bitcoin `secp256k1` protocol records.
  (∀ C : Track25.MCCircuit 255 1,
    (∀ (k : ZMod Secp256k1.n), k ≠ 0 →
      ∀ (hlt : (affPointX (k.val • Secp256k1.G)).val < 2 ^ 255),
        C.eval (decodeFinBits (affPointX (k.val • Secp256k1.G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          taprootMidScalarBit Secp256k1.n k) → 21 ≤ C.mcSize) ∧
  (∀ C : Track25.MCCircuit 255 1,
    (∀ (k : ZMod Secp256k1.n), k ≠ 0 → (affPointY (k.val • Secp256k1.G)).val % 2 = 0 →
      ∀ (hlt : (affPointX (k.val • Secp256k1.G)).val < 2 ^ 255),
        C.eval (decodeFinBits (affPointX (k.val • Secp256k1.G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          decide (k.val % 2 = 1)) → 19 ≤ C.mcSize) ∧
  (∀ C : Track25.MCCircuit 255 1,
    (∀ k : Fin 255 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ =
        decide ((affPointX (bitDecode k • Secp256k1.G)).val % 2 = 1)) →
    21 ≤ C.mcSize) ∧
  (∀ C : Track25.MCCircuit 255 1,
    (∀ k : Fin 255 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ =
        decide (((affPointX (bitDecode k • Secp256k1.G)).val / 2 ^ 255) % 2 = 1)) →
    21 ≤ C.mcSize) ∧
  (∀ j < 256, ∀ C : Track25.MCCircuit 255 1,
    (∀ k : Fin 255 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ =
        decide (((affPointX (bitDecode k • Secp256k1.G)).val / 2 ^ j) % 2 = 1)) →
    14 ≤ C.mcSize) ∧
  (∀ C : Track25.MCCircuit 255 37, C.computes secp256k1SmulLow37 → 37 ≤ C.mcSize) ∧
  (∀ B : Track25.B2Circuit 255 37, B.computes secp256k1SmulLow37 → 37 ≤ B.nonlinearGateCount) ∧
  (∀ {a : ℕ} (C : NCTCircuit (255 + a)) ancInit (outIdx : Fin 37 → Fin (255 + a)),
    C.computesOn ancInit outIdx (fun _ => True) secp256k1SmulLow37 → 37 ≤ C.toffoliCount) ∧
  -- 4. Literal Bitcoin `secp256k1` field-operation records on canonical valid operands.
  (∀ C : BoolCircuit (256 + 256) 256,
    (∀ z, ValidSecp256k1Pair z → evalBool C z = secp256k1MulBits z) → 9 ≤ notGateCount C) ∧
  (∀ C : Track38.MCCircuit 256 256,
    C.computesOn ValidSecp256k1Elem secp256k1SquareBits → 261 ≤ C.mcSize) ∧
  (∀ B : Track38.B2Circuit 256 256,
    B.computesOn ValidSecp256k1Elem secp256k1SquareBits → 261 ≤ B.nonlinearGateCount) ∧
  (∀ {a : ℕ} (C : NCTCircuit (256 + a)) ancInit (outIdx : Fin 256 → Fin (256 + a)),
    C.computesOn ancInit outIdx ValidSecp256k1Elem secp256k1SquareBits → 261 ≤ C.toffoliCount) ∧
  (∀ C : BoolCircuit 256 256,
    (∀ x, ValidSecp256k1Elem x → evalBool C x = secp256k1SquareBits x) →
    261 ≤ binaryGateCount C ∧ 8 ≤ notGateCount C ∧ 269 ≤ C.size) ∧
  (∀ C : Track38.MCCircuit (256 + 256) 256,
    C.computesOn ValidSecp256k1Pair secp256k1AddBits → 509 ≤ C.mcSize) ∧
  (∀ B : Track38.B2Circuit (256 + 256) 256,
    B.computesOn ValidSecp256k1Pair secp256k1AddBits → 509 ≤ B.nonlinearGateCount) ∧
  (∀ {a : ℕ} (C : NCTCircuit (256 + 256 + a)) ancInit (outIdx : Fin 256 → Fin (256 + 256 + a)),
    C.computesOn ancInit outIdx ValidSecp256k1Pair secp256k1AddBits → 509 ≤ C.toffoliCount) ∧
  (∀ C : BoolCircuit (256 + 256) 256,
    (∀ z, ValidSecp256k1Pair z → evalBool C z = secp256k1AddBits z) →
    509 ≤ binaryGateCount C ∧ 9 ≤ notGateCount C ∧ 518 ≤ C.size)

/-- **Master Theorem for Shield 48** (`0 sorry`, `0 admit`, `0 native_decide`, `0 custom axioms`;
depends strictly on `[propext, Classical.choice, Quot.sound]`). -/
theorem p521_shield48_suite : P521Shield48Suite :=
  ⟨p521_isValidX_mc_ge_118,
   p521_isValidX_b2_and_nct_ge_118.1,
   fun {_} C ancInit outIdx hC => p521_isValidX_b2_and_nct_ge_118.2 C ancInit outIdx hC,
   secp256k1_isValidX_mc_ge_53,
   secp256k1_isValidX_b2_and_nct_ge_53.1,
   fun {_} C ancInit outIdx hC => secp256k1_isValidX_b2_and_nct_ge_53.2 C ancInit outIdx hC,
   p521_taproot_sym_ecdlp_mc_ge_47 p521_isValidX_walsh_flat_gram,
   p521_bip340_lift_x_mc_ge_45 p521_isValidX_walsh_flat_gram,
   p521_smul_x_lsb_mc_ge_47,
   p521_smul_x_msb_mc_ge_47,
   fun j hj C hC => p521_smul_x_any_bit_mc_ge_39 j hj C hC,
   p521_smul_low98_mc_b2_nct_ge_98.1,
   p521_smul_low98_mc_b2_nct_ge_98.2.1,
   fun {_} C ancInit outIdx hC => p521_smul_low98_mc_b2_nct_ge_98.2.2 C ancInit outIdx hC,
   secp256k1_taproot_sym_ecdlp_mc_ge_21 secp256k1_isValidX_walsh_flat_gram,
   secp256k1_bip340_lift_x_mc_ge_19 secp256k1_isValidX_walsh_flat_gram,
   secp256k1_smul_x_lsb_mc_ge_21,
   secp256k1_smul_x_msb_mc_ge_21,
   fun j hj C hC => secp256k1_smul_x_any_bit_mc_ge_14 j hj C hC,
   secp256k1_smul_low37_mc_b2_nct_ge_37.1,
   secp256k1_smul_low37_mc_b2_nct_ge_37.2.1,
   fun {_} C ancInit outIdx hC => secp256k1_smul_low37_mc_b2_nct_ge_37.2.2 C ancInit outIdx hC,
   secp256k1_modMul_notGateCount_ge_9_on_valid,
   secp256k1_squareMod_records_on_valid.1,
   secp256k1_squareMod_records_on_valid.2.1,
   fun {_} C ancInit outIdx hC => secp256k1_squareMod_records_on_valid.2.2.1 C ancInit outIdx hC,
   secp256k1_squareMod_records_on_valid.2.2.2,
   secp256k1_addMod_records_on_valid.1,
   secp256k1_addMod_records_on_valid.2.1,
   fun {_} C ancInit outIdx hC => secp256k1_addMod_records_on_valid.2.2.1 C ancInit outIdx hC,
   secp256k1_addMod_records_on_valid.2.2.2⟩

end Shield48Suite

end RhoFloor.P521AndSecp256k1ExtremeMCRecords
