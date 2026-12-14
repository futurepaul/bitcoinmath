module

public import BlockSquaring.BlockSquaringEngine
import Mathlib.Tactic

/-!
# Section 4: Threshold & Helper-AND Circuit Collapse and Literal `secp256k1` / `NIST P-521` Floors

1. Correlation-to-weight/fan-in lower bounds for `THR_W ∘ Poly_d` and `MAJ_s ∘ Poly_d`
   (`intThreshold_polyDeg_ge_of_corr`, `intThreshold_polyDeg_nat_ge`, `majOfPolyDeg_nat_ge`).
2. Helper-AND structural collapse on straight-line `MCCircuit`s with unlimited free terminal
   AND gates (`mcProgram_helper_collapse`, `mcCircuit_helper_collapse_deg2`,
   `helperGateCount_nat_ge_of_deg2_corr`).
3. Small-power rational arithmetic engine, strict full-width tail counts, 11 concrete deg-2/deg-3
   correlation bounds, 21 flagship circuit lower bounds on literal Bitcoin `secp256k1` and
   `NIST P-521`, and `track34_master_capstone`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace BlockSquaring.Proofs

open scoped BigOperators Polynomial
open Finset Polynomial BlockSquaring BlockSquaring.WeilCharSumEngine

/-! ### 4.1 Correlation-to-Size Lower Bounds (`MAJ ∘ Poly_d` & `THR_W ∘ Poly_d`) -/

/-- Integer sign map `ZMod 2 → {1, -1} ⊂ ℤ`: `0 ↦ 1`, `1 ↦ -1`. -/
def z2SignZ (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

lemma z2SignZ_cast (a : ZMod 2) : (z2SignZ a : ℝ) = z2SignR a := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> norm_num [z2SignZ, z2SignR]

lemma boolSign_eq_one_or_neg_one (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by
  cases b <;> simp [boolSign]

lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign]

lemma boolSign_eq_z2SignR (b : Bool) : boolSign b = z2SignR (1 + boolToZ2 b) := by
  cases b
  · simp [boolSign, boolToZ2, z2SignR]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [boolSign, boolToZ2, h11, z2SignR]

lemma isQRBool_eq_true_iff {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0) :
    isQRBool u = true ↔ IsSquare u := by
  unfold isQRBool
  rw [quadraticChar_apply]
  unfold quadraticCharFun
  simp only [hu, ↓reduceIte]
  by_cases hsq : IsSquare u <;> simp [hsq]

lemma boolSign_isQRBool_eq_quadraticChar {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0) :
    boolSign (isQRBool u) = (quadraticChar (ZMod p) u : ℝ) := by
  unfold isQRBool boolSign
  rw [quadraticChar_apply]
  unfold quadraticCharFun
  simp only [hu, ↓reduceIte]
  by_cases hsq : IsSquare u <;> simp [hsq]

lemma computedByMajOfPolyDeg_imp_intThreshold {m d s : ℕ} {target : (Fin m → Bool) → ℝ}
    (h : ComputedByMajOfPolyDeg d s target) :
    ComputedByIntThresholdOfPolyDeg d s target := by
  rcases h with ⟨polys, hdeg, hpos⟩
  refine ⟨s, fun _ => 1, polys, hdeg, ?_, ?_⟩
  · simp
  · intro x
    simpa using hpos x

/-- **Correlation-to-Weight Lower Bound (`THR_W ∘ Poly_d`):**
If every degree-`≤ d` Boolean polynomial correlates with a `±1` target `target` by at most `ε`,
then any weight-`≤ W` integer threshold gate over degree-`≤ d` polynomials computing `target`
satisfies `1 ≤ W * ε`. -/
theorem intThreshold_polyDeg_ge_of_corr {m d W : ℕ} {target : (Fin m → Bool) → ℝ}
    (htarget : ∀ x, target x = 1 ∨ target x = -1)
    {ε : ℝ} (hε_nn : 0 ≤ ε)
    (hcorr : ∀ q : (Fin m → Bool) → ZMod 2, HasBoolDegLe d q →
      ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, target x * z2SignR (q x)| ≤ ε)
    (hcomp : ComputedByIntThresholdOfPolyDeg d W target) :
    (1 : ℝ) ≤ (W : ℝ) * ε := by
  rcases hcomp with ⟨s, w, polys, hdeg, hW, hpos⟩
  have hge1 : ∀ x : Fin m → Bool,
      (1 : ℝ) ≤ target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x) := fun x => by
    let tZ : ℤ := if target x = 1 then 1 else -1
    have htZ : (tZ : ℝ) = target x := by
      rcases htarget x with hx | hx
      · simp [tZ, hx]
      · dsimp only [tZ]; rw [hx]; norm_num
    let SZ : ℤ := tZ * ∑ i : Fin s, w i * z2SignZ (polys i x)
    have hSZ_cast : (SZ : ℝ) = target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x) := by
      dsimp only [SZ]
      push_cast
      rw [htZ]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by rw [z2SignZ_cast]
    have hSZ_pos : (0 : ℤ) < SZ := by
      have : ((0 : ℤ) : ℝ) < (SZ : ℝ) := by rw [Int.cast_zero, hSZ_cast]; exact hpos x
      exact Int.cast_lt.mp this
    have hSZ_ge : (1 : ℤ) ≤ SZ := by omega
    calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
      _ ≤ (SZ : ℝ) := Int.cast_le.mpr hSZ_ge
      _ = _ := hSZ_cast
  have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have havg1 : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ x : Fin m → Bool, target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x) := by
    calc (1 : ℝ) = ((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ _x : Fin m → Bool, (1 : ℝ) := by
          simp [Fintype.card_fin, Fintype.card_bool]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hge1 x) (by positivity)
  have hswap : ((2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ x : Fin m → Bool, target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x) =
      ∑ i : Fin s, (w i : ℝ) *
        (((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool, target x * z2SignR (polys i x)) := by
    have h1 : ∀ x : Fin m → Bool,
        target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x) =
        ∑ i : Fin s, (w i : ℝ) * (target x * z2SignR (polys i x)) := fun x => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [← Finset.mul_sum]; ring
  calc (1 : ℝ) ≤ ∑ i : Fin s, (w i : ℝ) *
        (((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool, target x * z2SignR (polys i x)) := by
        rwa [← hswap]
    _ ≤ ∑ i : Fin s, ((w i).natAbs : ℝ) * ε := by
        refine Finset.sum_le_sum fun i _ => ?_
        have habs_w : |(w i : ℝ)| = ((w i).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hci := hcorr (polys i) (hdeg i)
        calc (w i : ℝ) * (((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool, target x * z2SignR (polys i x))
            ≤ |(w i : ℝ) * (((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool, target x * z2SignR (polys i x))| :=
              le_abs_self _
          _ = |(w i : ℝ)| * (((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, target x * z2SignR (polys i x)|) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ)⁻¹)]
          _ ≤ ((w i).natAbs : ℝ) * ε := by
              rw [habs_w]
              exact mul_le_mul_of_nonneg_left hci (by positivity)
    _ = ((∑ i : Fin s, (w i).natAbs : ℕ) : ℝ) * ε := by
        rw [← Finset.sum_mul, Nat.cast_sum]
    _ ≤ (W : ℝ) * ε := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hW) hε_nn

/-- Strict integer lower bound: if every `deg ≤ d` correlation is `< N⁻¹`, then `W ≥ N + 1`. -/
theorem intThreshold_polyDeg_nat_ge {m d W N : ℕ} {target : (Fin m → Bool) → ℝ}
    (htarget : ∀ x, target x = 1 ∨ target x = -1)
    (hN : 0 < N)
    (hcorr : ∀ q : (Fin m → Bool) → ZMod 2, HasBoolDegLe d q →
      ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, target x * z2SignR (q x)| < (N : ℝ)⁻¹)
    (hcomp : ComputedByIntThresholdOfPolyDeg d W target) :
    N + 1 ≤ W := by
  by_contra hlt
  have hWN : W ≤ N := by omega
  rcases hcomp with ⟨s, w, polys, hdeg, hW, hpos⟩
  have hcomp' : ComputedByIntThresholdOfPolyDeg d W target := ⟨s, w, polys, hdeg, hW, hpos⟩
  -- Wait: on the finite set `Fin s`, the max of correlations is strictly `< N⁻¹`!
  by_cases hs : s = 0
  · subst hs
    have hx := hpos (fun _ => false)
    simp at hx
  · have hne : (Finset.univ : Finset (Fin s)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hs⟩⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin s => ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, target x * z2SignR (polys i x)|)
      hne
    let ε₀ : ℝ := ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, target x * z2SignR (polys i₀ x)|
    have hε₀_lt : ε₀ < (N : ℝ)⁻¹ := hcorr (polys i₀) (hdeg i₀)
    -- Apply the exact proof restricted to `polys` (bound every `i` by `ε₀`):
    have hge1 : ∀ x : Fin m → Bool,
        (1 : ℝ) ≤ target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x) := fun x => by
      let tZ : ℤ := if target x = 1 then 1 else -1
      have htZ : (tZ : ℝ) = target x := by
        rcases htarget x with hx | hx
        · simp [tZ, hx]
        · dsimp only [tZ]; rw [hx]; norm_num
      let SZ : ℤ := tZ * ∑ i : Fin s, w i * z2SignZ (polys i x)
      have hSZ_cast : (SZ : ℝ) = target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x) := by
        dsimp only [SZ]; push_cast; rw [htZ]
        congr 1; refine Finset.sum_congr rfl fun i _ => by rw [z2SignZ_cast]
      have hSZ_pos : (0 : ℤ) < SZ :=
        (Int.cast_lt (R := ℝ)).mp (by rw [Int.cast_zero, hSZ_cast]; exact hpos x)
      have hSZ_ge : (1 : ℤ) ≤ SZ := by omega
      calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
        _ ≤ (SZ : ℝ) := Int.cast_le.mpr hSZ_ge
        _ = _ := hSZ_cast
    have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have h1le : (1 : ℝ) ≤ (W : ℝ) * ε₀ := by
      have havg1 : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ)⁻¹ *
          ∑ x : Fin m → Bool, target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x) := by
        calc (1 : ℝ) = ((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ _x : Fin m → Bool, (1 : ℝ) := by
              simp [Fintype.card_fin, Fintype.card_bool]
          _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hge1 x) (by positivity)
      have hswap : ((2 ^ m : ℕ) : ℝ)⁻¹ *
          ∑ x : Fin m → Bool, target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x) =
          ∑ i : Fin s, (w i : ℝ) *
            (((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool, target x * z2SignR (polys i x)) := by
        have h1 : ∀ x : Fin m → Bool,
            target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x) =
            ∑ i : Fin s, (w i : ℝ) * (target x * z2SignR (polys i x)) := fun x => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        simp_rw [h1]; rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]; ring
      calc (1 : ℝ) ≤ ∑ i : Fin s, (w i : ℝ) *
            (((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool, target x * z2SignR (polys i x)) := by
            rwa [← hswap]
        _ ≤ ∑ i : Fin s, ((w i).natAbs : ℝ) * ε₀ := by
            refine Finset.sum_le_sum fun i _ => ?_
            have habs_w : |(w i : ℝ)| = ((w i).natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            calc (w i : ℝ) * (((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool, target x * z2SignR (polys i x))
                ≤ |(w i : ℝ) * (((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool, target x * z2SignR (polys i x))| :=
                  le_abs_self _
              _ = |(w i : ℝ)| * (((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, target x * z2SignR (polys i x)|) := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ)⁻¹)]
              _ ≤ ((w i).natAbs : ℝ) * ε₀ := by
                  rw [habs_w]; exact mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ i)) (by positivity)
        _ = ((∑ i : Fin s, (w i).natAbs : ℕ) : ℝ) * ε₀ := by
            rw [← Finset.sum_mul, Nat.cast_sum]
        _ ≤ (W : ℝ) * ε₀ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hW) (by positivity)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hbound : (W : ℝ) * ε₀ < 1 := by
      calc (W : ℝ) * ε₀ ≤ (N : ℝ) * ε₀ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hWN) (by positivity)
        _ < (N : ℝ) * (N : ℝ)⁻¹ := mul_lt_mul_of_pos_left hε₀_lt hN_pos
        _ = 1 := mul_inv_cancel₀ hN_pos.ne'
    linarith

theorem majOfPolyDeg_nat_ge {m d s N : ℕ} {target : (Fin m → Bool) → ℝ}
    (htarget : ∀ x, target x = 1 ∨ target x = -1)
    (hN : 0 < N)
    (hcorr : ∀ q : (Fin m → Bool) → ZMod 2, HasBoolDegLe d q →
      ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, target x * z2SignR (q x)| < (N : ℝ)⁻¹)
    (hcomp : ComputedByMajOfPolyDeg d s target) :
    N + 1 ≤ s :=
  intThreshold_polyDeg_nat_ge htarget hN hcorr (computedByMajOfPolyDeg_imp_intThreshold hcomp)

/-! ### 4.2 Concrete Helper-AND Gate Count & Structural Collapse on `MCCircuit` (`A3.3`) -/

/-- Predicate certifying that every gate in `Q : MCProgram m k` reads only primary inputs `< m`
and earlier gate wires `m + j` marked by `isHelper j = true`. -/
def ValidHelperMask {m : ℕ} (isHelper : ℕ → Bool) : {k : ℕ} → MCProgram m k → Prop
  | 0, .nil => True
  | k + 1, .snoc prev gate =>
      ValidHelperMask isHelper prev ∧
      ∀ j : Fin k,
        (gate.left.mask ⟨m + j.val, by omega⟩ = true ∨
         gate.right.mask ⟨m + j.val, by omega⟩ = true) →
        isHelper j.val = true

lemma validHelperMask_mono {m : ℕ} {isH₁ isH₂ : ℕ → Bool}
    (hmono : ∀ j, isH₁ j = true → isH₂ j = true) :
    ∀ {k : ℕ} (Q : MCProgram m k), ValidHelperMask isH₁ Q → ValidHelperMask isH₂ Q
  | 0, .nil, _ => trivial
  | _ + 1, .snoc prev _, h =>
      ⟨validHelperMask_mono hmono prev h.1, fun j hj => hmono j.val (h.2 j hj)⟩

lemma validHelperMask_of_wireReadByGate {m : ℕ} :
    ∀ {g : ℕ} (P : MCProgram m g), ValidHelperMask (fun j => mcWireReadByGate P (m + j)) P
  | 0, .nil => trivial
  | k + 1, .snoc prev gate => by
    refine ⟨?_, ?_⟩
    · refine validHelperMask_mono (fun j hj => ?_) prev (validHelperMask_of_wireReadByGate prev)
      simp [mcWireReadByGate, hj]
    · intro j hj
      have hlt : m + j.val < m + k := by omega
      simp only [mcWireReadByGate, hlt, ↓reduceDIte]
      rcases hj with hL | hR
      · simp [hL]
      · simp [hR]

lemma affSubspace_cons_subset {m : ℕ} (e : (Fin m → Bool) × ZMod 2)
    (eqs : List ((Fin m → Bool) × ZMod 2)) :
    affSubspace (e :: eqs) ⊆ affSubspace eqs := by
  intro x hx
  simp only [affSubspace, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons] at hx ⊢
  intro e' he'
  exact hx e' (Or.inr he')

/-- Exact halving of an affine subspace when appending a non-constant affine equation. -/
lemma card_affSubspace_cons {m : ℕ} (a : Fin m → Bool) (b : ZMod 2)
    (eqs : List ((Fin m → Bool) × ZMod 2))
    {x₀ x₁ : Fin m → Bool} (hx₀ : x₀ ∈ affSubspace eqs) (hx₁ : x₁ ∈ affSubspace eqs)
    (hne : bitInner a x₀ + b ≠ bitInner a x₁ + b) :
    2 * (affSubspace ((a, b) :: eqs)).card = (affSubspace eqs).card := by
  let d : Fin m → Bool := fun i => xor (x₀ i) (x₁ i)
  have hd_eqs : ∀ e ∈ eqs, bitInner e.1 d = 0 := fun e he => by
    have h0 : bitInner e.1 x₀ + e.2 = 0 :=
      (Finset.mem_filter.mp hx₀).2 e he
    have h1 : bitInner e.1 x₁ + e.2 = 0 :=
      (Finset.mem_filter.mp hx₁).2 e he
    have hd_eq : bitInner e.1 d = bitInner e.1 x₀ + bitInner e.1 x₁ := bitInner_xor_right e.1 x₀ x₁
    rw [hd_eq]
    have h2 : e.2 + e.2 = 0 := z2_add_self e.2
    linear_combination h0 + h1 - h2
  have hd_a : bitInner a d = 1 := by
    have hd_eq : bitInner a d = bitInner a x₀ + bitInner a x₁ := bitInner_xor_right a x₀ x₁
    rcases z2_eq_zero_or_one (bitInner a x₀ + b) with h0 | h0 <;>
    rcases z2_eq_zero_or_one (bitInner a x₁ + b) with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · rw [hd_eq]; have hb : b + b = 0 := z2_add_self b; linear_combination h0 + h1 - hb
    · rw [hd_eq]; have hb : b + b = 0 := z2_add_self b; linear_combination h0 + h1 - hb
    · exact absurd (h0.trans h1.symm) hne
  let V0 : Finset (Fin m → Bool) := (affSubspace eqs).filter fun x => bitInner a x + b = 0
  let V1 : Finset (Fin m → Bool) := (affSubspace eqs).filter fun x => bitInner a x + b ≠ 0
  have hV0_eq : V0 = affSubspace ((a, b) :: eqs) := by
    ext x
    simp only [V0, affSubspace, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ e (rfl | he)
      · exact h2
      · exact h1 e he
    · intro h
      exact ⟨fun e he => h e (Or.inr he), h (a, b) (Or.inl rfl)⟩
  have hpart : V0.card + V1.card = (affSubspace eqs).card := by
    dsimp only [V0, V1]
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ x : Fin m → Bool,
        (if bitInner a x + b = 0 then (1 : ℕ) else 0) +
        (if bitInner a x + b ≠ 0 then (1 : ℕ) else 0) = 1 := fun x => by
      by_cases hx : bitInner a x + b = 0 <;> simp [hx]
    simp_rw [h1]
    simp
  have hcard_eq : V0.card = V1.card := by
    refine Finset.card_bij (fun x _ => fun i => xor (x i) (d i)) ?_ ?_ ?_
    · intro x hx
      simp only [V0, V1, affSubspace, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨fun e he => ?_, ?_⟩
      · rw [bitInner_xor_right, hd_eqs e he, add_zero]; exact hx.1 e he
      · rw [bitInner_xor_right, hd_a]
        have hsum : bitInner a x + 1 + b = (bitInner a x + b) + 1 := by ring
        rw [hsum, hx.2, zero_add]; decide
    · intro x₁ _ x₂ _ h
      funext i
      have hi : xor (x₁ i) (d i) = xor (x₂ i) (d i) := congrFun h i
      revert hi
      cases x₁ i <;> cases x₂ i <;> cases d i <;> decide
    · intro y hy
      refine ⟨fun i => xor (y i) (d i), ?_, ?_⟩
      · simp only [V0, V1, affSubspace, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        refine ⟨fun e he => ?_, ?_⟩
        · rw [bitInner_xor_right, hd_eqs e he, add_zero]; exact hy.1 e he
        · rw [bitInner_xor_right, hd_a]
          rcases z2_eq_zero_or_one (bitInner a y + b) with h0 | h1
          · exact absurd h0 hy.2
          · have hsum : bitInner a y + 1 + b = (bitInner a y + b) + 1 := by ring
            rw [hsum, h1]; decide
      · funext i; dsimp only; cases y i <;> cases d i <;> rfl
  rw [← hV0_eq]; omega

/-- Exact Fourier expansion of the indicator of `affSubspace eqs` into `2^{eqs.length}` affine characters. -/
lemma affSubspace_indicator_expand {m : ℕ} (eqs : List ((Fin m → Bool) × ZMod 2))
    (x : Fin m → Bool) :
    ((2 ^ eqs.length : ℕ) : ℝ) * (if x ∈ affSubspace eqs then (1 : ℝ) else 0) =
      ∑ c : Fin eqs.length → Bool,
        z2SignR (∑ i : Fin eqs.length,
          boolToZ2 (c i) * (bitInner (eqs.get i).1 x + (eqs.get i).2)) := by
  induction eqs with
  | nil =>
    have hx : x ∈ affSubspace ([] : List ((Fin m → Bool) × ZMod 2)) := by
      simp [affSubspace]
    simp [hx, z2SignR_zero]
  | cons e tl ih =>
    let eqv : (Bool × (Fin tl.length → Bool)) ≃ (Fin (e :: tl).length → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun c => (c 0, fun i => c i.succ)
        left_inv := fun ⟨b, f⟩ => by simp
        right_inv := fun c => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
    have hrhs :
        (∑ c : Fin (e :: tl).length → Bool,
          z2SignR (∑ i : Fin (e :: tl).length,
            boolToZ2 (c i) * (bitInner ((e :: tl).get i).1 x + ((e :: tl).get i).2))) =
        (1 + z2SignR (bitInner e.1 x + e.2)) *
          ∑ c' : Fin tl.length → Bool,
            z2SignR (∑ i : Fin tl.length,
              boolToZ2 (c' i) * (bitInner (tl.get i).1 x + (tl.get i).2)) := by
      rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool]
      have hterm : ∀ (b : Bool) (c' : Fin tl.length → Bool),
          z2SignR (∑ i : Fin (e :: tl).length,
            boolToZ2 (eqv (b, c') i) * (bitInner ((e :: tl).get i).1 x + ((e :: tl).get i).2)) =
          z2SignR (boolToZ2 b * (bitInner e.1 x + e.2)) *
            z2SignR (∑ i : Fin tl.length,
              boolToZ2 (c' i) * (bitInner (tl.get i).1 x + (tl.get i).2)) := fun b c' => by
        rw [← z2SignR_add]
        congr 1
        exact Fin.sum_univ_succ (fun i : Fin (tl.length + 1) =>
          boolToZ2 (eqv (b, c') i) * (bitInner ((e :: tl).get i).1 x + ((e :: tl).get i).2))
      simp_rw [hterm]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← add_mul]
      congr 1
      simp only [boolToZ2, one_mul, zero_mul, z2SignR_zero, add_comm]
    rw [hrhs, ← ih]
    have hmem : x ∈ affSubspace (e :: tl) ↔ bitInner e.1 x + e.2 = 0 ∧ x ∈ affSubspace tl := by
      simp only [affSubspace, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons]
      constructor
      · intro h; exact ⟨h e (Or.inl rfl), fun e' he' => h e' (Or.inr he')⟩
      · rintro ⟨h0, htl⟩ e' (rfl | he')
        · exact h0
        · exact htl e' he'
    rcases z2_eq_zero_or_one (bitInner e.1 x + e.2) with he0 | he1
    · have hiff : x ∈ affSubspace (e :: tl) ↔ x ∈ affSubspace tl := by
        rw [hmem]; exact and_iff_right he0
      simp only [hiff, he0, z2SignR_zero, List.length_cons, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      ring
    · have hnot : x ∉ affSubspace (e :: tl) := by
        rw [hmem]; rintro ⟨h0, _⟩; rw [he1] at h0; exact one_ne_zero h0
      have hsign : z2SignR (1 : ZMod 2) = -1 := by norm_num [z2SignR]
      simp [hnot, he1, hsign]

lemma card_filter_fin_succ (p : ℕ → Bool) (k : ℕ) :
    (Finset.univ.filter fun j : Fin (k + 1) => p j.val = true).card =
      (Finset.univ.filter fun j : Fin k => p j.val = true).card +
        if p k = true then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  rfl

/-- **Structural Helper-AND Collapse Theorem (`MCProgram`):**
In ANY straight-line `AND/XOR/1` program `Q : MCProgram m k` whose gate inputs satisfy
`ValidHelperMask isHelper Q`, fixing at most `h` affine equations (`eqs.length ≤ h`, where `h` is
the number of helper gates `j < k` with `isHelper j = true`) preserves exact codimension
`2^{eqs.length} * |V| = 2^m`, collapses EVERY primary input and EVERY helper gate to an affine
form (`HasBoolDegLe 1`) on `V = affSubspace eqs`, and collapses EVERY wire (including arbitrarily
many terminal AND gates!) to a degree-`≤ 2` polynomial (`HasBoolDegLe 2`) on `V`! -/
theorem mcProgram_helper_collapse {m : ℕ} (isHelper : ℕ → Bool) :
    ∀ {k : ℕ} (Q : MCProgram m k), ValidHelperMask isHelper Q →
      ∃ (eqs : List ((Fin m → Bool) × ZMod 2))
        (affWire : Fin (m + k) → (Fin m → Bool) → ZMod 2)
        (deg2Wire : Fin (m + k) → (Fin m → Bool) → ZMod 2),
        eqs.length ≤ (Finset.univ.filter fun j : Fin k => isHelper j.val = true).card ∧
        2 ^ eqs.length * (affSubspace eqs).card = 2 ^ m ∧
        (∀ w : Fin (m + k), w.val < m ∨ isHelper (w.val - m) = true →
          HasBoolDegLe 1 (affWire w) ∧
          ∀ x ∈ affSubspace eqs, boolToZ2 (Q.evalWires x w) = affWire w x) ∧
        (∀ w : Fin (m + k),
          HasBoolDegLe 2 (deg2Wire w) ∧
          ∀ x ∈ affSubspace eqs, boolToZ2 (Q.evalWires x w) = deg2Wire w x)
  | 0, .nil, _ => by
    let wireF : Fin (m + 0) → (Fin m → Bool) → ZMod 2 := fun w x =>
      bitInner (fun i : Fin m => decide (i = Fin.cast (Nat.add_zero m) w)) x + 0
    have hwire_eval : ∀ (w : Fin (m + 0)) (x : Fin m → Bool),
        boolToZ2 (MCProgram.nil.evalWires x w) = wireF w x := fun w x => by
      dsimp only [wireF, MCProgram.evalWires, bitInner]
      have hz0 : ∀ z : ZMod 2, z + 0 = z := add_zero
      rw [hz0, Finset.sum_eq_single (Fin.cast (Nat.add_zero m) w)]
      · simp [boolToZ2]
      · intro i _ hne
        have hdec : decide (i = Fin.cast (Nat.add_zero m) w) = false := decide_eq_false hne
        rw [hdec]; simp [boolToZ2]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    have hcard : (affSubspace ([] : List ((Fin m → Bool) × ZMod 2))).card = 2 ^ m := by
      have : affSubspace ([] : List ((Fin m → Bool) × ZMod 2)) = Finset.univ := by
        ext x; simp [affSubspace]
      rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    refine ⟨[], wireF, wireF, by simp, by simp [hcard], ?_, ?_⟩
    · intro w _
      exact ⟨hasBoolDegLe_affine _ 0, fun x _ => hwire_eval w x⟩
    · intro w
      exact ⟨hasBoolDegLe_succ (hasBoolDegLe_affine _ 0), fun x _ => hwire_eval w x⟩
  | k + 1, .snoc prev gate, ⟨hprev_mask, hgate_mask⟩ => by
    obtain ⟨eqs, affPrev, deg2Prev, hlen, hcard, haff, hdeg2⟩ :=
      mcProgram_helper_collapse isHelper prev hprev_mask
    -- Both affine inputs `gate.left` and `gate.right` collapse to affine functions `fL`, `fR` on `affSubspace eqs`!
    let S_L : Finset (Fin (m + k)) := Finset.univ.filter fun w => gate.left.mask w = true
    let S_R : Finset (Fin (m + k)) := Finset.univ.filter fun w => gate.right.mask w = true
    let fL : (Fin m → Bool) → ZMod 2 := fun x =>
      boolToZ2 gate.left.const + ∑ w ∈ S_L, affPrev w x
    let fR : (Fin m → Bool) → ZMod 2 := fun x =>
      boolToZ2 gate.right.const + ∑ w ∈ S_R, affPrev w x
    have hL_valid : ∀ w ∈ S_L, w.val < m ∨ isHelper (w.val - m) = true := fun w hw => by
      have hmask : gate.left.mask w = true := (Finset.mem_filter.mp hw).2
      by_cases hlt : w.val < m
      · exact Or.inl hlt
      · right
        let j : Fin k := ⟨w.val - m, by omega⟩
        have hw_eq : (⟨m + j.val, by omega⟩ : Fin (m + k)) = w := Fin.ext (by dsimp [j]; omega)
        rw [← hw_eq] at hmask
        exact hgate_mask j (Or.inl hmask)
    have hR_valid : ∀ w ∈ S_R, w.val < m ∨ isHelper (w.val - m) = true := fun w hw => by
      have hmask : gate.right.mask w = true := (Finset.mem_filter.mp hw).2
      by_cases hlt : w.val < m
      · exact Or.inl hlt
      · right
        let j : Fin k := ⟨w.val - m, by omega⟩
        have hw_eq : (⟨m + j.val, by omega⟩ : Fin (m + k)) = w := Fin.ext (by dsimp [j]; omega)
        rw [← hw_eq] at hmask
        exact hgate_mask j (Or.inr hmask)
    have hfL_deg1 : HasBoolDegLe 1 fL :=
      hasBoolDegLe_add (hasBoolDegLe_const 1 _)
        (hasBoolDegLe_sum S_L affPrev fun w hw => (haff w (hL_valid w hw)).1)
    have hfR_deg1 : HasBoolDegLe 1 fR :=
      hasBoolDegLe_add (hasBoolDegLe_const 1 _)
        (hasBoolDegLe_sum S_R affPrev fun w hw => (haff w (hR_valid w hw)).1)
    have hfL_eval : ∀ x ∈ affSubspace eqs,
        boolToZ2 (gate.left.eval (prev.evalWires x)) = fL x := fun x hx => by
      rw [mcAffine_eval_z2]
      dsimp only [fL]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w => gate.left.mask w = true)]
      have h0 : ∑ w ∈ Finset.univ.filter (fun w => ¬ gate.left.mask w = true),
          boolToZ2 (gate.left.mask w) * boolToZ2 (prev.evalWires x w) = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        have hfalse : gate.left.mask w = false :=
          Bool.eq_false_iff.mpr (Finset.mem_filter.mp hw).2
        simp [hfalse, boolToZ2]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun w hw => ?_
      have htrue : gate.left.mask w = true := (Finset.mem_filter.mp hw).2
      rw [htrue, (haff w (hL_valid w hw)).2 x hx]
      simp [boolToZ2]
    have hfR_eval : ∀ x ∈ affSubspace eqs,
        boolToZ2 (gate.right.eval (prev.evalWires x)) = fR x := fun x hx => by
      rw [mcAffine_eval_z2]
      dsimp only [fR]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w => gate.right.mask w = true)]
      have h0 : ∑ w ∈ Finset.univ.filter (fun w => ¬ gate.right.mask w = true),
          boolToZ2 (gate.right.mask w) * boolToZ2 (prev.evalWires x w) = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        have hfalse : gate.right.mask w = false :=
          Bool.eq_false_iff.mpr (Finset.mem_filter.mp hw).2
        simp [hfalse, boolToZ2]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun w hw => ?_
      have htrue : gate.right.mask w = true := (Finset.mem_filter.mp hw).2
      rw [htrue, (haff w (hR_valid w hw)).2 x hx]
      simp [boolToZ2]
    obtain ⟨aL, bL, haL⟩ := (hasBoolDegLe_one_iff fL).mp hfL_deg1
    obtain ⟨aR, bR, haR⟩ := (hasBoolDegLe_one_iff fR).mp hfR_deg1
    have hprod_deg2 : HasBoolDegLe 2 (fun x => fL x * fR x) := by
      have heq : (fun x => fL x * fR x) =
          fun x => (bitInner aL x + bL) * (bitInner aR x + bR) := funext fun x => by
        rw [haL x, haR x]
      rw [heq]
      exact hasBoolDegLe_mul_affine aL aR bL bR
    -- Helper lemma for evaluating `.snoc prev gate` wires:
    have heval_lt : ∀ (x : Fin m → Bool) (w : Fin (m + (k + 1))) (hw : w.val < m + k),
        (MCProgram.snoc prev gate).evalWires x w = prev.evalWires x ⟨w.val, hw⟩ := fun x w hw => by
      have hw_eq : w = Fin.castSucc ⟨w.val, hw⟩ := Fin.ext rfl
      conv_lhs => rw [hw_eq]
      exact Fin.snoc_castSucc (α := fun _ => Bool)
        (gate.left.eval (prev.evalWires x) && gate.right.eval (prev.evalWires x))
        (prev.evalWires x) ⟨w.val, hw⟩
    have heval_last : ∀ (x : Fin m → Bool) (w : Fin (m + (k + 1))) (hw : ¬ w.val < m + k),
        boolToZ2 ((MCProgram.snoc prev gate).evalWires x w) =
          boolToZ2 (gate.left.eval (prev.evalWires x)) *
          boolToZ2 (gate.right.eval (prev.evalWires x)) := fun x w hw => by
      have hw_eq : w = Fin.last (m + k) := Fin.ext (by have := w.isLt; dsimp [Fin.last]; omega)
      rw [hw_eq]
      change boolToZ2 (Fin.snoc (α := fun _ => Bool) (prev.evalWires x)
        (gate.left.eval (prev.evalWires x) && gate.right.eval (prev.evalWires x)) (Fin.last (m + k))) = _
      rw [Fin.snoc_last, boolToZ2_and]
    have hcount := card_filter_fin_succ isHelper k
    by_cases hisH : isHelper k = true
    · -- Helper gate `k`: either `fL` is non-constant on `V` (cut by 1 equation so `fL = 0`),
      -- or `fL` is constant `c` on `V` (keep `eqs`, output = `c * fR` which is affine!).
      by_cases hnc : ∃ x₀ ∈ affSubspace eqs, ∃ x₁ ∈ affSubspace eqs, fL x₀ ≠ fL x₁
      · rcases hnc with ⟨x₀, hx₀, x₁, hx₁, hne⟩
        let eqs' : List ((Fin m → Bool) × ZMod 2) := (aL, bL) :: eqs
        have hsub : affSubspace eqs' ⊆ affSubspace eqs := affSubspace_cons_subset (aL, bL) eqs
        have hhalf : 2 * (affSubspace eqs').card = (affSubspace eqs).card :=
          card_affSubspace_cons aL bL eqs hx₀ hx₁ (by rwa [← haL x₀, ← haL x₁])
        have hcard' : 2 ^ eqs'.length * (affSubspace eqs').card = 2 ^ m := by
          dsimp only [eqs']
          rw [List.length_cons, pow_succ, mul_assoc, hhalf, hcard]
        have hlen' : eqs'.length ≤ (Finset.univ.filter fun j : Fin (k + 1) => isHelper j.val = true).card := by
          dsimp only [eqs']; simp only [List.length_cons, hcount, hisH, ↓reduceIte]; omega
        let affW : Fin (m + (k + 1)) → (Fin m → Bool) → ZMod 2 := fun w =>
          if h : w.val < m + k then affPrev ⟨w.val, h⟩ else fun _ => 0
        let deg2W : Fin (m + (k + 1)) → (Fin m → Bool) → ZMod 2 := fun w =>
          if h : w.val < m + k then deg2Prev ⟨w.val, h⟩ else fun _ => 0
        refine ⟨eqs', affW, deg2W, hlen', hcard', ?_, ?_⟩
        · intro w hw
          by_cases hlt : w.val < m + k
          · simp only [affW, hlt, ↓reduceDIte]
            have hvw : (⟨w.val, hlt⟩ : Fin (m + k)).val < m ∨
                isHelper ((⟨w.val, hlt⟩ : Fin (m + k)).val - m) = true := hw
            exact ⟨(haff _ hvw).1, fun x hx => by
              rw [heval_lt x w hlt]; exact (haff _ hvw).2 x (hsub hx)⟩
          · simp only [affW, hlt, ↓reduceDIte]
            refine ⟨hasBoolDegLe_const 1 0, fun x hx => ?_⟩
            rw [heval_last x w hlt, hfL_eval x (hsub hx), hfR_eval x (hsub hx), haL x]
            have h0 : bitInner aL x + bL = 0 :=
              (Finset.mem_filter.mp hx).2 (aL, bL) (List.mem_cons_self ..)
            rw [h0, zero_mul]
        · intro w
          by_cases hlt : w.val < m + k
          · simp only [deg2W, hlt, ↓reduceDIte]
            exact ⟨(hdeg2 ⟨w.val, hlt⟩).1, fun x hx => by
              rw [heval_lt x w hlt]; exact (hdeg2 ⟨w.val, hlt⟩).2 x (hsub hx)⟩
          · simp only [deg2W, hlt, ↓reduceDIte]
            refine ⟨hasBoolDegLe_const 2 0, fun x hx => ?_⟩
            rw [heval_last x w hlt, hfL_eval x (hsub hx), hfR_eval x (hsub hx), haL x]
            have h0 : bitInner aL x + bL = 0 :=
              (Finset.mem_filter.mp hx).2 (aL, bL) (List.mem_cons_self ..)
            rw [h0, zero_mul]
      · -- `fL` is constant on `affSubspace eqs`! No equation needed!
        push Not at hnc
        have hVne : (affSubspace eqs).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          rw [hempty, Finset.card_empty, mul_zero] at hcard
          exact (by positivity : (0 : ℕ) < 2 ^ m).ne hcard
        obtain ⟨x₀, hx₀⟩ := hVne
        let c : ZMod 2 := fL x₀
        have hc_const : ∀ x ∈ affSubspace eqs, fL x = c := fun x hx => hnc x hx x₀ hx₀
        let gOut : (Fin m → Bool) → ZMod 2 := fun x => c * fR x
        have hgOut_deg1 : HasBoolDegLe 1 gOut := by
          rcases z2_eq_zero_or_one c with hc0 | hc1
          · have : gOut = fun _ => 0 := funext fun x => by dsimp [gOut]; rw [hc0, zero_mul]
            rw [this]; exact hasBoolDegLe_const 1 0
          · have : gOut = fR := funext fun x => by dsimp [gOut]; rw [hc1, one_mul]
            rw [this]; exact hfR_deg1
        have hlen' : eqs.length ≤ (Finset.univ.filter fun j : Fin (k + 1) => isHelper j.val = true).card := by
          rw [hcount]; omega
        let affW : Fin (m + (k + 1)) → (Fin m → Bool) → ZMod 2 := fun w =>
          if h : w.val < m + k then affPrev ⟨w.val, h⟩ else gOut
        let deg2W : Fin (m + (k + 1)) → (Fin m → Bool) → ZMod 2 := fun w =>
          if h : w.val < m + k then deg2Prev ⟨w.val, h⟩ else gOut
        refine ⟨eqs, affW, deg2W, hlen', hcard, ?_, ?_⟩
        · intro w hw
          by_cases hlt : w.val < m + k
          · simp only [affW, hlt, ↓reduceDIte]
            exact ⟨(haff ⟨w.val, hlt⟩ hw).1, fun x hx => by
              rw [heval_lt x w hlt]; exact (haff ⟨w.val, hlt⟩ hw).2 x hx⟩
          · simp only [affW, hlt, ↓reduceDIte]
            refine ⟨hgOut_deg1, fun x hx => ?_⟩
            rw [heval_last x w hlt, hfL_eval x hx, hfR_eval x hx, hc_const x hx]
        · intro w
          by_cases hlt : w.val < m + k
          · simp only [deg2W, hlt, ↓reduceDIte]
            exact ⟨(hdeg2 ⟨w.val, hlt⟩).1, fun x hx => by
              rw [heval_lt x w hlt]; exact (hdeg2 ⟨w.val, hlt⟩).2 x hx⟩
          · simp only [deg2W, hlt, ↓reduceDIte]
            refine ⟨hasBoolDegLe_succ hgOut_deg1, fun x hx => ?_⟩
            rw [heval_last x w hlt, hfL_eval x hx, hfR_eval x hx, hc_const x hx]
    · -- Terminal gate `k` (`isHelper k = false`): ZERO equations added! Output has `HasBoolDegLe 2`!
      have hlen' : eqs.length ≤ (Finset.univ.filter fun j : Fin (k + 1) => isHelper j.val = true).card := by
        rw [hcount]; omega
      let affW : Fin (m + (k + 1)) → (Fin m → Bool) → ZMod 2 := fun w =>
        if h : w.val < m + k then affPrev ⟨w.val, h⟩ else fun _ => 0
      let deg2W : Fin (m + (k + 1)) → (Fin m → Bool) → ZMod 2 := fun w =>
        if h : w.val < m + k then deg2Prev ⟨w.val, h⟩ else fun x => fL x * fR x
      refine ⟨eqs, affW, deg2W, hlen', hcard, ?_, ?_⟩
      · intro w hw
        by_cases hlt : w.val < m + k
        · simp only [affW, hlt, ↓reduceDIte]
          exact ⟨(haff ⟨w.val, hlt⟩ hw).1, fun x hx => by
            rw [heval_lt x w hlt]; exact (haff ⟨w.val, hlt⟩ hw).2 x hx⟩
        · exfalso
          have hval : w.val = m + k := by have := w.isLt; omega
          rcases hw with h1 | h2
          · omega
          · have hsub : w.val - m = k := by omega
            rw [hsub] at h2
            exact hisH h2
      · intro w
        by_cases hlt : w.val < m + k
        · simp only [deg2W, hlt, ↓reduceDIte]
          exact ⟨(hdeg2 ⟨w.val, hlt⟩).1, fun x hx => by
            rw [heval_lt x w hlt]; exact (hdeg2 ⟨w.val, hlt⟩).2 x hx⟩
        · simp only [deg2W, hlt, ↓reduceDIte]
          refine ⟨hprod_deg2, fun x hx => ?_⟩
          rw [heval_last x w hlt, hfL_eval x hx, hfR_eval x hx]

/-- **Circuit-Level Helper-AND Collapse to Degree 2 (`A3.3` Structural Core):**
Every single-output `MCCircuit m 1` with `h = mcCircuitHelperCount C` non-terminal AND gates (and
ARBITRARILY MANY free terminal AND gates!) collapses on a codimension-`≤ h` affine subspace `V`
to a single degree-`≤ 2` Boolean polynomial `q`! -/
theorem mcCircuit_helper_collapse_deg2 {m : ℕ} (C : MCCircuit m 1) :
    ∃ (eqs : List ((Fin m → Bool) × ZMod 2)) (q : (Fin m → Bool) → ZMod 2),
      eqs.length ≤ mcCircuitHelperCount C ∧
      2 ^ eqs.length * (affSubspace eqs).card = 2 ^ m ∧
      HasBoolDegLe 2 q ∧
      ∀ x ∈ affSubspace eqs, boolSign (C.eval x 0) = z2SignR (q x) := by
  obtain ⟨eqs, _, deg2Wire, hlen, hcard, _, hdeg2⟩ :=
    mcProgram_helper_collapse (fun j => mcWireReadByGate C.prog (m + j)) C.prog
      (validHelperMask_of_wireReadByGate C.prog)
  let out : MCAffine (m + C.mcSize) := C.outputs 0
  let Sout : Finset (Fin (m + C.mcSize)) := Finset.univ.filter fun w => out.mask w = true
  let q : (Fin m → Bool) → ZMod 2 := fun x =>
    1 + (boolToZ2 out.const + ∑ w ∈ Sout, deg2Wire w x)
  have hq_deg2 : HasBoolDegLe 2 q :=
    hasBoolDegLe_add (hasBoolDegLe_const 2 1)
      (hasBoolDegLe_add (hasBoolDegLe_const 2 _)
        (hasBoolDegLe_sum Sout deg2Wire fun w _ => (hdeg2 w).1))
  refine ⟨eqs, q, hlen, hcard, hq_deg2, fun x hx => ?_⟩
  rw [boolSign_eq_z2SignR]
  congr 1
  dsimp only [MCCircuit.eval, out, q]
  rw [mcAffine_eval_z2]
  congr 2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w => out.mask w = true)]
  have h0 : ∑ w ∈ Finset.univ.filter (fun w => ¬ out.mask w = true),
      boolToZ2 (out.mask w) * boolToZ2 (C.prog.evalWires x w) = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    have hf : out.mask w = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hw).2
    simp [hf, boolToZ2]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun w hw => ?_
  have ht : out.mask w = true := (Finset.mem_filter.mp hw).2
  rw [ht, (hdeg2 w).2 x hx]
  simp [boolToZ2]

/-- **[A3.3] Degree-2 Non-Correlation Implies Helper-AND Lower Bound (With Unlimited Free Terminal ANDs):**
If a Boolean predicate `F : (Fin m → Bool) → Bool` has correlation `< 2^{-h₀}` against EVERY
degree-`≤ 2` Boolean polynomial, then ANY arbitrary-depth `MCCircuit m 1` computing `F` (even
with UNLIMITED free terminal AND gates!) MUST use at least `h₀ + 1` helper (non-terminal) AND gates! -/
theorem helperGateCount_nat_ge_of_deg2_corr {m h₀ : ℕ} (F : (Fin m → Bool) → Bool)
    (hcorr : ∀ q : (Fin m → Bool) → ZMod 2, HasBoolDegLe 2 q →
      ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, boolSign (F x) * z2SignR (q x)| <
        ((2 ^ h₀ : ℕ) : ℝ)⁻¹)
    (C : MCCircuit m 1) (hC : C.computes fun x _ => F x) :
    h₀ + 1 ≤ mcCircuitHelperCount C := by
  obtain ⟨eqs, q, hlen, hcard, hq_deg2, hq_eq⟩ := mcCircuit_helper_collapse_deg2 C
  -- Sum `(2^|eqs| * 1_V(x)) * boolSign (F x) * z2SignR (q x)` over all `x : Fin m → Bool`!
  have hagree : ∀ x ∈ affSubspace eqs, boolSign (F x) * z2SignR (q x) = 1 := fun x hx => by
    have hFx : C.eval x 0 = F x := congrFun (hC x) 0
    rw [← hFx, hq_eq x hx, ← sq]
    rcases z2_eq_zero_or_one (q x) with hq0 | hq1
    · norm_num [hq0, z2SignR]
    · norm_num [hq1, z2SignR]
  have hlhs_eq :
      ((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool,
        (((2 ^ eqs.length : ℕ) : ℝ) * (if x ∈ affSubspace eqs then (1 : ℝ) else 0)) *
          (boolSign (F x) * z2SignR (q x)) = 1 := by
    have hpt : ∀ x : Fin m → Bool,
        (((2 ^ eqs.length : ℕ) : ℝ) * (if x ∈ affSubspace eqs then (1 : ℝ) else 0)) *
          (boolSign (F x) * z2SignR (q x)) =
        if x ∈ affSubspace eqs then ((2 ^ eqs.length : ℕ) : ℝ) else 0 := fun x => by
      by_cases hx : x ∈ affSubspace eqs
      · simp [hx, hagree x hx]
      · simp [hx]
    simp_rw [hpt]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter fun x : Fin m → Bool => x ∈ affSubspace eqs) = affSubspace eqs := by
      ext x; simp
    rw [hfilt, mul_comm ((affSubspace eqs).card : ℝ), ← Nat.cast_mul, hcard]
    have h2m_ne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
    exact inv_mul_cancel₀ h2m_ne
  -- Expand LHS using `affSubspace_indicator_expand` into `2^{eqs.length}` degree-`≤ 2` correlations!
  have hexpand :
      ((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool,
        (((2 ^ eqs.length : ℕ) : ℝ) * (if x ∈ affSubspace eqs then (1 : ℝ) else 0)) *
          (boolSign (F x) * z2SignR (q x)) =
      ∑ c : Fin eqs.length → Bool,
        ((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool,
          boolSign (F x) *
            z2SignR (q x + ∑ i : Fin eqs.length,
              boolToZ2 (c i) * (bitInner (eqs.get i).1 x + (eqs.get i).2)) := by
    simp_rw [affSubspace_indicator_expand]
    have h1 : ∀ x : Fin m → Bool,
        (∑ c : Fin eqs.length → Bool,
          z2SignR (∑ i : Fin eqs.length,
            boolToZ2 (c i) * (bitInner (eqs.get i).1 x + (eqs.get i).2))) *
          (boolSign (F x) * z2SignR (q x)) =
        ∑ c : Fin eqs.length → Bool,
          boolSign (F x) *
            z2SignR (q x + ∑ i : Fin eqs.length,
              boolToZ2 (c i) * (bitInner (eqs.get i).1 x + (eqs.get i).2)) := fun x => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [z2SignR_add]; ring
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
  have hdeg2_c : ∀ c : Fin eqs.length → Bool,
      HasBoolDegLe 2 (fun x =>
        q x + ∑ i : Fin eqs.length,
          boolToZ2 (c i) * (bitInner (eqs.get i).1 x + (eqs.get i).2)) := fun c => by
    refine hasBoolDegLe_add hq_deg2 (hasBoolDegLe_succ (hasBoolDegLe_sum Finset.univ _ fun i _ => ?_))
    cases c i
    · have : (fun x : Fin m → Bool => boolToZ2 false * (bitInner (eqs.get i).1 x + (eqs.get i).2)) =
          fun _ => 0 := funext fun _ => by simp [boolToZ2]
      rw [this]; exact hasBoolDegLe_const 1 0
    · have : (fun x : Fin m → Bool => boolToZ2 true * (bitInner (eqs.get i).1 x + (eqs.get i).2)) =
          fun x => bitInner (eqs.get i).1 x + (eqs.get i).2 := funext fun _ => by simp [boolToZ2]
      rw [this]; exact hasBoolDegLe_affine _ _
  have h1_lt : (1 : ℝ) < ((2 ^ eqs.length : ℕ) : ℝ) * ((2 ^ h₀ : ℕ) : ℝ)⁻¹ := by
    calc (1 : ℝ) = ∑ c : Fin eqs.length → Bool,
          ((2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : Fin m → Bool,
            boolSign (F x) *
              z2SignR (q x + ∑ i : Fin eqs.length,
                boolToZ2 (c i) * (bitInner (eqs.get i).1 x + (eqs.get i).2)) :=
          (hlhs_eq.symm.trans hexpand)
      _ ≤ ∑ c : Fin eqs.length → Bool,
          ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool,
            boolSign (F x) *
              z2SignR (q x + ∑ i : Fin eqs.length,
                boolToZ2 (c i) * (bitInner (eqs.get i).1 x + (eqs.get i).2))| := by
          refine Finset.sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ < ∑ _c : Fin eqs.length → Bool, ((2 ^ h₀ : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨fun _ => false⟩)
            fun c _ => hcorr _ (hdeg2_c c)
      _ = ((2 ^ eqs.length : ℕ) : ℝ) * ((2 ^ h₀ : ℕ) : ℝ)⁻¹ := by
          simp [Fintype.card_fin, Fintype.card_bool]
  have h2h_pos : (0 : ℝ) < ((2 ^ h₀ : ℕ) : ℝ) := by positivity
  have hlt_pow : ((2 ^ h₀ : ℕ) : ℝ) < ((2 ^ eqs.length : ℕ) : ℝ) := by
    have := mul_lt_mul_of_pos_right h1_lt h2h_pos
    rwa [one_mul, mul_assoc, inv_mul_cancel₀ h2h_pos.ne', mul_one] at this
  have hlt_nat : 2 ^ h₀ < 2 ^ eqs.length := Nat.cast_lt.mp hlt_pow
  have hlt_len : h₀ < eqs.length := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_nat
  omega

/-! ### 4.3 Small-Power Rational Arithmetic Engine & Tail Adjustment (Zero Big Expansions!) -/

lemma lt_of_sq_lt_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 < y ^ 2) : x < y := by
  nlinarith

lemma add_sqrt_lt_of_inner_lt {a inner lim : ℝ} (hdiff : 0 < lim ^ 2 - a)
    (h : inner < (lim ^ 2 - a) ^ 2) :
    a + Real.sqrt inner < lim ^ 2 := by
  have hsq : Real.sqrt inner < lim ^ 2 - a := (Real.sqrt_lt' hdiff).mpr h
  linarith

lemma pow_53_80_32 : (53 / 80 : ℝ) ^ 32 ≤ ((2 ^ 19 : ℕ) : ℝ)⁻¹ := by
  have hnat : 53 ^ 32 * 2 ^ 19 ≤ 80 ^ 32 := by decide
  have hR : (53 : ℝ) ^ 32 * ((2 ^ 19 : ℕ) : ℝ) ≤ (80 : ℝ) ^ 32 := by exact_mod_cast hnat
  rw [div_pow]
  have hpos1 : (0 : ℝ) < (80 : ℝ) ^ 32 := by positivity
  have hpos2 : (0 : ℝ) < ((2 ^ 19 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos1, ← mul_le_mul_iff_right₀ hpos2]
  calc ((2 ^ 19 : ℕ) : ℝ) * (53 : ℝ) ^ 32 = (53 : ℝ) ^ 32 * ((2 ^ 19 : ℕ) : ℝ) := by ring
    _ ≤ (80 : ℝ) ^ 32 := hR
    _ = ((2 ^ 19 : ℕ) : ℝ) * (((2 ^ 19 : ℕ) : ℝ)⁻¹ * (80 : ℝ) ^ 32) := by
        field_simp [hpos2.ne']

lemma pow_53_80_10 : (53 / 80 : ℝ) ^ 10 ≤ (1628889 / 100000000 : ℝ) := by norm_num

lemma pow_1323_2000_52 : (1323 / 2000 : ℝ) ^ 52 ≤ ((2 ^ 31 : ℕ) : ℝ)⁻¹ := by
  have hnat : 1323 ^ 52 * 2 ^ 31 ≤ 2000 ^ 52 := by decide
  have hR : (1323 : ℝ) ^ 52 * ((2 ^ 31 : ℕ) : ℝ) ≤ (2000 : ℝ) ^ 52 := by exact_mod_cast hnat
  rw [div_pow]
  have hpos1 : (0 : ℝ) < (2000 : ℝ) ^ 52 := by positivity
  have hpos2 : (0 : ℝ) < ((2 ^ 31 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos1, ← mul_le_mul_iff_right₀ hpos2]
  calc ((2 ^ 31 : ℕ) : ℝ) * (1323 : ℝ) ^ 52 = (1323 : ℝ) ^ 52 * ((2 ^ 31 : ℕ) : ℝ) := by ring
    _ ≤ (2000 : ℝ) ^ 52 := hR
    _ = ((2 ^ 31 : ℕ) : ℝ) * (((2 ^ 31 : ℕ) : ℝ)⁻¹ * (2000 : ℝ) ^ 52) := by
        field_simp [hpos2.ne']

lemma pow_1323_2000_10 : (1323 / 2000 : ℝ) ^ 10 ≤ (1604348 / 100000000 : ℝ) := by norm_num

lemma pow_le_of_two_blocks {b : ℝ} {e s : ℕ} (hb : 0 ≤ b)
    (hblock : b ^ e ≤ ((2 ^ s : ℕ) : ℝ)⁻¹)
    {p10 : ℝ} (hp10 : b ^ 10 ≤ p10) (q q10 r10 : ℕ) :
    b ^ (e * q + (10 * q10 + r10)) ≤
      ((2 ^ (s * q) : ℕ) : ℝ)⁻¹ * (p10 ^ q10 * b ^ r10) := by
  rw [pow_add, pow_add, pow_mul, pow_mul]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · calc (b ^ e) ^ q ≤ (((2 ^ s : ℕ) : ℝ)⁻¹) ^ q := pow_le_pow_left₀ (pow_nonneg hb e) hblock q
      _ = ((2 ^ (s * q) : ℕ) : ℝ)⁻¹ := by rw [inv_pow, ← Nat.cast_pow, pow_mul]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hb 10) hp10 q10)
      (pow_nonneg hb r10)

lemma pow2_mul_inv_pow2_le (a b : ℕ) (h : a ≤ b) :
    ((2 ^ a : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ)⁻¹ = ((2 ^ (b - a) : ℕ) : ℝ)⁻¹ := by
  have hb : b = a + (b - a) := by omega
  have ha : ((2 ^ a : ℕ) : ℝ) ≠ 0 := by positivity
  have hd : ((2 ^ (b - a) : ℕ) : ℝ) ≠ 0 := by positivity
  conv_lhs => rw [hb, pow_add, Nat.cast_mul]
  field_simp [ha, hd]

lemma pow2_mul_inv_pow2_ge (a b : ℕ) (h : b ≤ a) :
    ((2 ^ a : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ)⁻¹ = ((2 ^ (a - b) : ℕ) : ℝ) := by
  have ha : a = b + (a - b) := by omega
  have hb : ((2 ^ b : ℕ) : ℝ) ≠ 0 := by positivity
  conv_lhs => rw [ha, pow_add, Nat.cast_mul]
  field_simp [hb]

/-- Symbolic cancellation `c * sq * (K * (Cw * lam^k)) * (2^k)⁻¹ ≤ c * K * Cw * sc * (2^{sp2} * (2^{sq2})⁻¹) * rem`:
keeps all large exponents strictly opaque so `ring` NEVER expands any big power! -/
lemma numeric_off_diag_le {c sq K Cw lam sc rem : ℝ} {k sp2 sq2 : ℕ}
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hCw : 0 ≤ Cw) (hlam : 0 ≤ lam) (hsc : 0 ≤ sc)
    (hsq : sq ≤ sc * ((2 ^ sp2 : ℕ) : ℝ))
    (hpow : (lam / 2) ^ k ≤ ((2 ^ sq2 : ℕ) : ℝ)⁻¹ * rem) :
    c * sq * (K * (Cw * lam ^ k)) * ((2 ^ k : ℕ) : ℝ)⁻¹ ≤
      c * K * Cw * sc * (((2 ^ sp2 : ℕ) : ℝ) * ((2 ^ sq2 : ℕ) : ℝ)⁻¹) * rem := by
  have h2k : lam ^ k * ((2 ^ k : ℕ) : ℝ)⁻¹ = (lam / 2) ^ k := by
    rw [div_pow, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
  have h1 : c * sq * (K * (Cw * lam ^ k)) * ((2 ^ k : ℕ) : ℝ)⁻¹ =
      (c * K * Cw) * (sq * (lam / 2) ^ k) := by
    rw [← h2k]; ring
  have h2 : sq * (lam / 2) ^ k ≤ (sc * ((2 ^ sp2 : ℕ) : ℝ)) * (((2 ^ sq2 : ℕ) : ℝ)⁻¹ * rem) :=
    mul_le_mul hsq hpow (by positivity) (by positivity)
  have h3 : (c * K * Cw) * (sq * (lam / 2) ^ k) ≤
      (c * K * Cw) * ((sc * ((2 ^ sp2 : ℕ) : ℝ)) * (((2 ^ sq2 : ℕ) : ℝ)⁻¹ * rem)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [h1]
  exact h3.trans_eq (by ring)

lemma secp256k1_255_le_p : 2 ^ 255 ≤ secp256k1_p := by decide

lemma p521_520_le_p : 2 ^ 520 ≤ p521_p := by
  have h1 : 1 ≤ 2 ^ 520 := Nat.one_le_pow 520 2 (by decide)
  have h2 : 2 ^ 521 = 2 * 2 ^ 520 := by rw [pow_succ']
  change 2 ^ 520 ≤ 2 ^ 521 - 1
  omega

lemma sqrt_secp256k1_p_le : Real.sqrt (secp256k1_p : ℝ) ≤ (1 : ℝ) * ((2 ^ 128 : ℕ) : ℝ) := by
  rw [one_mul]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hp : secp256k1_p ≤ (2 ^ 128) ^ 2 := by decide
  exact_mod_cast hp

lemma sqrt_p521_p_le : Real.sqrt (p521_p : ℝ) ≤ (1415 / 1000 : ℝ) * ((2 ^ 260 : ℕ) : ℝ) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hp_nat : p521_p ≤ 2 * (2 ^ 260) ^ 2 := by
    change 2 ^ 521 - 1 ≤ 2 * (2 ^ 260) ^ 2
    rw [← pow_mul, ← pow_succ']
    exact Nat.sub_le _ _
  have hp_R : (p521_p : ℝ) ≤ 2 * ((2 ^ 260 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hp_nat
  have hsq : (0 : ℝ) ≤ ((2 ^ 260 : ℕ) : ℝ) ^ 2 := by positivity
  have h2 : (2 : ℝ) ≤ (1415 / 1000 : ℝ) ^ 2 := by norm_num
  rw [mul_pow]
  exact hp_R.trans (mul_le_mul_of_nonneg_right h2 hsq)

/-- Triangle-inequality tail adjustment for comparing two `±1`-bounded functions agreeing outside
at most `T` inputs in `{0,1}^m`. -/
lemma corr_le_of_tail_card {m T : ℕ} (f g : (Fin m → Bool) → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1)
    (htail : (Finset.univ.filter fun x : Fin m → Bool => f x ≠ g x).card ≤ T)
    (q : (Fin m → Bool) → ZMod 2) :
    ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, f x * z2SignR (q x)| ≤
      ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, g x * z2SignR (q x)| +
        ((2 * T : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ)⁻¹ := by
  have hsplit : (∑ x : Fin m → Bool, f x * z2SignR (q x)) =
      (∑ x : Fin m → Bool, g x * z2SignR (q x)) +
      ∑ x : Fin m → Bool, (f x - g x) * z2SignR (q x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hdiff_le : |∑ x : Fin m → Bool, (f x - g x) * z2SignR (q x)| ≤ ((2 * T : ℕ) : ℝ) := by
    calc |∑ x : Fin m → Bool, (f x - g x) * z2SignR (q x)|
        ≤ ∑ x : Fin m → Bool, |(f x - g x) * z2SignR (q x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Fin m → Bool, if f x ≠ g x then (2 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_z2SignR, mul_one]
          by_cases hfg : f x = g x
          · simp [hfg]
          · simp only [hfg, ne_eq, not_false_eq_true, ↓reduceIte]
            exact (abs_sub (f x) (g x)).trans (by linarith [hf x, hg x])
      _ = ((Finset.univ.filter fun x : Fin m → Bool => f x ≠ g x).card : ℝ) * 2 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (T : ℝ) * 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr htail) (by norm_num)
      _ = ((2 * T : ℕ) : ℝ) := by push_cast; ring
  have htri : |∑ x : Fin m → Bool, f x * z2SignR (q x)| ≤
      |∑ x : Fin m → Bool, g x * z2SignR (q x)| + ((2 * T : ℕ) : ℝ) := by
    rw [hsplit]
    linarith [abs_add_le (∑ x : Fin m → Bool, g x * z2SignR (q x))
      (∑ x : Fin m → Bool, (f x - g x) * z2SignR (q x)), hdiff_le]
  have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ)⁻¹)
  linarith

/-! ### 4.4 Literal Bitcoin `secp256k1` & `NIST P-521` Validity Predicates & Correlation Floors -/

theorem isValidSecpXMod_eq_true_iff (m : ℕ) (x : Fin m → Bool) :
    isValidSecpXMod m x = true ↔
      IsSquare ((bitDecode x : ZMod secp256k1_p) ^ 3 + (7 : ZMod secp256k1_p)) :=
  isQRBool_eq_true_iff (secp256k1_cubic_ne_zero _)

theorem isValidSecpXStrict_eq_true_iff (x : Fin 256 → Bool) :
    isValidSecpXStrict x = true ↔
      bitDecode x < secp256k1_p ∧
      IsSquare ((bitDecode x : ZMod secp256k1_p) ^ 3 + (7 : ZMod secp256k1_p)) := by
  unfold isValidSecpXStrict
  rw [Bool.and_eq_true, decide_eq_true_iff, isValidSecpXMod_eq_true_iff]

theorem isValidP521XMod_eq_true_iff (m : ℕ) (x : Fin m → Bool) :
    isValidP521XMod m x = true ↔
      IsSquare ((bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
        (p521_b : ZMod p521_p)) :=
  isQRBool_eq_true_iff (p521_cubic_ne_zero _)

theorem isValidP521XStrict_eq_true_iff (x : Fin 521 → Bool) :
    isValidP521XStrict x = true ↔
      bitDecode x < p521_p ∧
      IsSquare ((bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
        (p521_b : ZMod p521_p)) := by
  unfold isValidP521XStrict
  rw [Bool.and_eq_true, decide_eq_true_iff, isValidP521XMod_eq_true_iff]

lemma boolSign_isValidSecpXMod (m : ℕ) (x : Fin m → Bool) :
    boolSign (isValidSecpXMod m x) =
      (quadraticChar (ZMod secp256k1_p)
        ((bitDecode x : ZMod secp256k1_p) ^ 3 + (0 : ZMod secp256k1_p) * (bitDecode x : ZMod secp256k1_p) +
          (7 : ZMod secp256k1_p)) : ℝ) := by
  have hne : (bitDecode x : ZMod secp256k1_p) ^ 3 + (7 : ZMod secp256k1_p) ≠ 0 :=
    secp256k1_cubic_ne_zero _
  unfold isValidSecpXMod
  rw [boolSign_isQRBool_eq_quadraticChar hne]
  simp

lemma boolSign_isValidP521XMod (m : ℕ) (x : Fin m → Bool) :
    boolSign (isValidP521XMod m x) =
      (quadraticChar (ZMod p521_p)
        ((bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)) : ℝ) := by
  unfold isValidP521XMod
  exact boolSign_isQRBool_eq_quadraticChar (p521_cubic_ne_zero _)

/-- Generic canonical-range tail count: restricting `P : (Fin m → Bool) → Bool` by
`bitDecode x < p` changes at most `2^m - p` inputs. -/
lemma strict_tail_card_le {m p T : ℕ} (P : (Fin m → Bool) → Bool) (hT : 2 ^ m - p ≤ T) :
    (Finset.univ.filter fun x : Fin m → Bool =>
      boolSign (decide (bitDecode x < p) && P x) ≠ boolSign (P x)).card ≤ T := by
  have hsub : (Finset.univ.filter fun x : Fin m → Bool =>
      boolSign (decide (bitDecode x < p) && P x) ≠ boolSign (P x)).image bitDecode ⊆
      Finset.Ico p (2 ^ m) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
    have hne := (Finset.mem_filter.mp hx).2
    have hge : p ≤ bitDecode x := by
      by_contra hlt
      push Not at hlt
      apply hne
      rw [decide_eq_true hlt, Bool.true_and]
    exact Finset.mem_Ico.mpr ⟨hge, bitDecode_lt x⟩
  have hcard_img :
      ((Finset.univ.filter fun x : Fin m → Bool =>
        boolSign (decide (bitDecode x < p) && P x) ≠ boolSign (P x)).image bitDecode).card =
      (Finset.univ.filter fun x : Fin m → Bool =>
        boolSign (decide (bitDecode x < p) && P x) ≠ boolSign (P x)).card :=
    Finset.card_image_of_injective _ (bitDecode_injective m)
  calc (Finset.univ.filter fun x : Fin m → Bool =>
          boolSign (decide (bitDecode x < p) && P x) ≠ boolSign (P x)).card
      = _ := hcard_img.symm
    _ ≤ (Finset.Ico p (2 ^ m)).card := Finset.card_le_card hsub
    _ = 2 ^ m - p := Nat.card_Ico _ _
    _ ≤ T := hT

lemma secp256k1_strict_tail_card :
    (Finset.univ.filter fun x : Fin 256 → Bool =>
      boolSign (isValidSecpXStrict x) ≠ boolSign (isValidSecpXMod 256 x)).card ≤ 2 ^ 33 :=
  strict_tail_card_le (isValidSecpXMod 256) (by decide)

lemma p521_strict_tail_card :
    (Finset.univ.filter fun x : Fin 521 → Bool =>
      boolSign (isValidP521XStrict x) ≠ boolSign (isValidP521XMod 521 x)).card ≤ 1 := by
  refine strict_tail_card_le (isValidP521XMod 521) ?_
  have h1 : 1 ≤ 2 ^ 521 := Nat.one_le_pow 521 2 (by decide)
  change 2 ^ 521 - (2 ^ 521 - 1) ≤ 1
  omega

/-! #### 4.4.1 Master Degree-2 Correlation Floors (`secp256k1` & `NIST P-521`, 1-Term & 2-Term) -/

/-- **Bitcoin `secp256k1` (`m = 255` half-cube, 1-term Lyapunov `λ = 53/40`):**
Every degree-`≤ 2` Boolean polynomial has correlation strictly `< 1/61` (`MAJ ≥ 62`, `h ≥ 6`). -/
theorem secp256k1_deg2_corr_1term_255
    (q : (Fin 255 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 255 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 255 → Bool, boolSign (isValidSecpXMod 255 x) * z2SignR (q x)| < (61 : ℝ)⁻¹ := by
  have hbase := deg2_block_squaring_corr_le (p := secp256k1_p) (k := 242) (r := 13)
    (by decide) (by decide) (0 : ZMod secp256k1_p) (7 : ZMod secp256k1_p)
    (L1_bound := (((2 ^ 14 : ℕ) : ℝ) + 1) / (((2 ^ 14 : ℕ) : ℝ) - 1) * ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 242))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_1term (k := 242) (s := 14) (by decide) (by decide)
      secp256k1_255_le_p mask)
    q hq
  simp_rw [← boolSign_isValidSecpXMod 255] at hbase
  have hpow : ((53 / 40 : ℝ) / 2) ^ 242 ≤
      ((2 ^ 133 : ℕ) : ℝ)⁻¹ * ((1628889 / 100000000 : ℝ) ^ 1 * (53 / 80 : ℝ) ^ 8) := by
    have hdiv : (53 / 40 : ℝ) / 2 = 53 / 80 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_53_80_32 pow_53_80_10 7 1 8
  have hoff := numeric_off_diag_le (c := 6) (sq := Real.sqrt (secp256k1_p : ℝ))
    (K := (((2 ^ 14 : ℕ) : ℝ) + 1) / (((2 ^ 14 : ℕ) : ℝ) - 1)) (Cw := 9 / 7)
    (lam := 53 / 40) (sc := 1) (k := 242) (sp2 := 128) (sq2 := 133)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_secp256k1_p_le hpow
  rw [pow2_mul_inv_pow2_le 128 133 (by decide)] at hoff
  have hnum : ((2 ^ 13 : ℕ) : ℝ)⁻¹ +
      6 * ((((2 ^ 14 : ℕ) : ℝ) + 1) / (((2 ^ 14 : ℕ) : ℝ) - 1)) * (9 / 7 : ℝ) * 1 *
        ((2 ^ 5 : ℕ) : ℝ)⁻¹ * ((1628889 / 100000000 : ℝ) ^ 1 * (53 / 80 : ℝ) ^ 8) <
      ((61 : ℝ)⁻¹) ^ 2 := by norm_num
  exact lt_of_sq_lt_sq (by positivity) (by positivity) (hbase.trans_lt ((add_le_add (le_refl _) hoff).trans_lt hnum))

/-- **Bitcoin `secp256k1` (`m = 255` half-cube, 2-term Lyapunov `λ = 1323/1000`):**
Every degree-`≤ 2` Boolean polynomial has correlation strictly `< 1/68` (`MAJ ≥ 69`, `h ≥ 7`). -/
theorem secp256k1_deg2_corr_2term_255
    (q : (Fin 255 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 255 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 255 → Bool, boolSign (isValidSecpXMod 255 x) * z2SignR (q x)| < (68 : ℝ)⁻¹ := by
  have hbase := deg2_block_squaring_corr_le (p := secp256k1_p) (k := 241) (r := 14)
    (by decide) (by decide) (0 : ZMod secp256k1_p) (7 : ZMod secp256k1_p)
    (L1_bound := (((2 ^ 15 : ℕ) : ℝ) + 1) / (((2 ^ 15 : ℕ) : ℝ) - 1) * ((263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ 241))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_2term (k := 241) (s := 15) (by decide) (by decide)
      secp256k1_255_le_p mask)
    q hq
  simp_rw [← boolSign_isValidSecpXMod 255] at hbase
  have hpow : ((1323 / 1000 : ℝ) / 2) ^ 241 ≤
      ((2 ^ 124 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 3 * (1323 / 2000 : ℝ) ^ 3) := by
    have hdiv : (1323 / 1000 : ℝ) / 2 = 1323 / 2000 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_1323_2000_52 pow_1323_2000_10 4 3 3
  have hoff := numeric_off_diag_le (c := 6) (sq := Real.sqrt (secp256k1_p : ℝ))
    (K := (((2 ^ 15 : ℕ) : ℝ) + 1) / (((2 ^ 15 : ℕ) : ℝ) - 1)) (Cw := 263 / 200)
    (lam := 1323 / 1000) (sc := 1) (k := 241) (sp2 := 128) (sq2 := 124)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_secp256k1_p_le hpow
  rw [pow2_mul_inv_pow2_ge 128 124 (by decide)] at hoff
  have hnum : ((2 ^ 14 : ℕ) : ℝ)⁻¹ +
      6 * ((((2 ^ 15 : ℕ) : ℝ) + 1) / (((2 ^ 15 : ℕ) : ℝ) - 1)) * (263 / 200 : ℝ) * 1 *
        ((2 ^ 4 : ℕ) : ℝ) * ((1604348 / 100000000 : ℝ) ^ 3 * (1323 / 2000 : ℝ) ^ 3) <
      ((68 : ℝ)⁻¹) ^ 2 := by norm_num
  exact lt_of_sq_lt_sq (by positivity) (by positivity) (hbase.trans_lt ((add_le_add (le_refl _) hoff).trans_lt hnum))

/-- **Literal Full-Width 256-Bit Bitcoin `secp256k1` (`isValidSecpXStrict`, 2-term Lyapunov):**
Including the exact canonical-range check `bitDecode x < secp256k1_p`, every degree-`≤ 2` Boolean
polynomial on 256 bits has correlation strictly `< 1/78` (`MAJ ≥ 79`, `h ≥ 7`)! -/
theorem secp256k1_deg2_corr_2term_256_strict
    (q : (Fin 256 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 256 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 256 → Bool, boolSign (isValidSecpXStrict x) * z2SignR (q x)| < (78 : ℝ)⁻¹ := by
  have hmod := deg2_block_squaring_corr_le (p := secp256k1_p) (k := 242) (r := 14)
    (by decide) (by decide) (0 : ZMod secp256k1_p) (7 : ZMod secp256k1_p)
    (L1_bound := (((2 ^ 14 : ℕ) : ℝ) + 1) / (((2 ^ 14 : ℕ) : ℝ) - 1) * ((263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ 242))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_2term (k := 242) (s := 14) (by decide) (by decide)
      secp256k1_255_le_p mask)
    q hq
  simp_rw [← boolSign_isValidSecpXMod 256] at hmod
  have hpow : ((1323 / 1000 : ℝ) / 2) ^ 242 ≤
      ((2 ^ 124 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 3 * (1323 / 2000 : ℝ) ^ 4) := by
    have hdiv : (1323 / 1000 : ℝ) / 2 = 1323 / 2000 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_1323_2000_52 pow_1323_2000_10 4 3 4
  have hoff := numeric_off_diag_le (c := 6) (sq := Real.sqrt (secp256k1_p : ℝ))
    (K := (((2 ^ 14 : ℕ) : ℝ) + 1) / (((2 ^ 14 : ℕ) : ℝ) - 1)) (Cw := 263 / 200)
    (lam := 1323 / 1000) (sc := 1) (k := 242) (sp2 := 128) (sq2 := 124)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_secp256k1_p_le hpow
  rw [pow2_mul_inv_pow2_ge 128 124 (by decide)] at hoff
  have hnum : ((2 ^ 14 : ℕ) : ℝ)⁻¹ +
      6 * ((((2 ^ 14 : ℕ) : ℝ) + 1) / (((2 ^ 14 : ℕ) : ℝ) - 1)) * (263 / 200 : ℝ) * 1 *
        ((2 ^ 4 : ℕ) : ℝ) * ((1604348 / 100000000 : ℝ) ^ 3 * (1323 / 2000 : ℝ) ^ 4) <
      ((78 : ℝ)⁻¹ - ((2 ^ 40 : ℕ) : ℝ)⁻¹) ^ 2 := by norm_num
  have hmod_lt : ((2 ^ 256 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 256 → Bool, boolSign (isValidSecpXMod 256 x) * z2SignR (q x)| <
      (78 : ℝ)⁻¹ - ((2 ^ 40 : ℕ) : ℝ)⁻¹ :=
    lt_of_sq_lt_sq (by positivity) (by norm_num) (hmod.trans_lt ((add_le_add (le_refl _) hoff).trans_lt hnum))
  have htail := corr_le_of_tail_card (fun x => boolSign (isValidSecpXStrict x))
    (fun x => boolSign (isValidSecpXMod 256 x))
    (fun x => by rw [abs_boolSign]) (fun x => by rw [abs_boolSign]) secp256k1_strict_tail_card q
  have htail_le : ((2 * 2 ^ 33 : ℕ) : ℝ) * ((2 ^ 256 : ℕ) : ℝ)⁻¹ ≤ ((2 ^ 40 : ℕ) : ℝ)⁻¹ := by
    have h1 : 2 * 2 ^ 33 = 2 ^ 34 := by norm_num
    rw [h1, pow2_mul_inv_pow2_le 34 256 (by decide)]
    exact inv_anti₀ (by positivity) (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (by decide)))
  linarith

/-- **Literal `NIST P-521` (`m = 520` half-cube, 1-term Lyapunov `λ = 53/40`):**
Every degree-`≤ 2` Boolean polynomial has correlation strictly `< 1/13642` (`MAJ ≥ 13,643`, `h ≥ 14`). -/
theorem p521_deg2_corr_1term_520
    (q : (Fin 520 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 520 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 520 → Bool, boolSign (isValidP521XMod 520 x) * z2SignR (q x)| < (13642 : ℝ)⁻¹ := by
  have h29 : 2 ^ 29 ≤ p521_p :=
    le_trans (Nat.pow_le_pow_right (by decide) (by decide : 29 ≤ 520)) p521_520_le_p
  have hp5 : 5 ≤ p521_p := le_trans (by decide : 5 ≤ 2 ^ 29) h29
  have hbase := deg2_block_squaring_corr_le (p := p521_p) (k := 491) (r := 29)
    hp5 h29 (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    (L1_bound := (((2 ^ 30 : ℕ) : ℝ) + 1) / (((2 ^ 30 : ℕ) : ℝ) - 1) * ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 491))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_1term (k := 491) (s := 30) (by decide) (by decide)
      p521_520_le_p mask)
    q hq
  simp_rw [← boolSign_isValidP521XMod 520] at hbase
  have hpow : ((53 / 40 : ℝ) / 2) ^ 491 ≤
      ((2 ^ 285 : ℕ) : ℝ)⁻¹ * ((1628889 / 100000000 : ℝ) ^ 1 * (53 / 80 : ℝ) ^ 1) := by
    have hdiv : (53 / 40 : ℝ) / 2 = 53 / 80 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_53_80_32 pow_53_80_10 15 1 1
  have hoff := numeric_off_diag_le (c := 6) (sq := Real.sqrt (p521_p : ℝ))
    (K := (((2 ^ 30 : ℕ) : ℝ) + 1) / (((2 ^ 30 : ℕ) : ℝ) - 1)) (Cw := 9 / 7)
    (lam := 53 / 40) (sc := 1415 / 1000) (k := 491) (sp2 := 260) (sq2 := 285)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_p521_p_le hpow
  rw [pow2_mul_inv_pow2_le 260 285 (by decide)] at hoff
  have hnum : ((2 ^ 29 : ℕ) : ℝ)⁻¹ +
      6 * ((((2 ^ 30 : ℕ) : ℝ) + 1) / (((2 ^ 30 : ℕ) : ℝ) - 1)) * (9 / 7 : ℝ) * (1415 / 1000 : ℝ) *
        ((2 ^ 25 : ℕ) : ℝ)⁻¹ * ((1628889 / 100000000 : ℝ) ^ 1 * (53 / 80 : ℝ) ^ 1) <
      ((13642 : ℝ)⁻¹) ^ 2 := by norm_num
  exact lt_of_sq_lt_sq (by positivity) (by positivity) (hbase.trans_lt ((add_le_add (le_refl _) hoff).trans_lt hnum))

/-- **Literal `NIST P-521` (`m = 520` half-cube, 2-term Lyapunov `λ = 1323/1000`):**
Every degree-`≤ 2` Boolean polynomial has correlation strictly `< 1/17329` (`MAJ ≥ 17,330`, `h ≥ 15`). -/
theorem p521_deg2_corr_2term_520
    (q : (Fin 520 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 520 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 520 → Bool, boolSign (isValidP521XMod 520 x) * z2SignR (q x)| < (17329 : ℝ)⁻¹ := by
  have h30 : 2 ^ 30 ≤ p521_p :=
    le_trans (Nat.pow_le_pow_right (by decide) (by decide : 30 ≤ 520)) p521_520_le_p
  have hp5 : 5 ≤ p521_p := le_trans (by decide : 5 ≤ 2 ^ 30) h30
  have hbase := deg2_block_squaring_corr_le (p := p521_p) (k := 490) (r := 30)
    hp5 h30 (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    (L1_bound := (((2 ^ 31 : ℕ) : ℝ) + 1) / (((2 ^ 31 : ℕ) : ℝ) - 1) * ((263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ 490))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_2term (k := 490) (s := 31) (by decide) (by decide)
      p521_520_le_p mask)
    q hq
  simp_rw [← boolSign_isValidP521XMod 520] at hbase
  have hpow : ((1323 / 1000 : ℝ) / 2) ^ 490 ≤
      ((2 ^ 279 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 2 * (1323 / 2000 : ℝ) ^ 2) := by
    have hdiv : (1323 / 1000 : ℝ) / 2 = 1323 / 2000 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_1323_2000_52 pow_1323_2000_10 9 2 2
  have hoff := numeric_off_diag_le (c := 6) (sq := Real.sqrt (p521_p : ℝ))
    (K := (((2 ^ 31 : ℕ) : ℝ) + 1) / (((2 ^ 31 : ℕ) : ℝ) - 1)) (Cw := 263 / 200)
    (lam := 1323 / 1000) (sc := 1415 / 1000) (k := 490) (sp2 := 260) (sq2 := 279)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_p521_p_le hpow
  rw [pow2_mul_inv_pow2_le 260 279 (by decide)] at hoff
  have hnum : ((2 ^ 30 : ℕ) : ℝ)⁻¹ +
      6 * ((((2 ^ 31 : ℕ) : ℝ) + 1) / (((2 ^ 31 : ℕ) : ℝ) - 1)) * (263 / 200 : ℝ) * (1415 / 1000 : ℝ) *
        ((2 ^ 19 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 2 * (1323 / 2000 : ℝ) ^ 2) <
      ((17329 : ℝ)⁻¹) ^ 2 := by norm_num
  exact lt_of_sq_lt_sq (by positivity) (by positivity) (hbase.trans_lt ((add_le_add (le_refl _) hoff).trans_lt hnum))

/-- **Literal Full-Width 521-Bit `NIST P-521` (`isValidP521XStrict`, 2-term Lyapunov):**
Including the exact canonical-range check `bitDecode x < 2^521 - 1`, every degree-`≤ 2` Boolean
polynomial on 521 bits has correlation strictly `< 1/19928` (`MAJ ≥ 19,929`, `h ≥ 15`)! -/
theorem p521_deg2_corr_2term_521_strict
    (q : (Fin 521 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 521 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 521 → Bool, boolSign (isValidP521XStrict x) * z2SignR (q x)| < (19928 : ℝ)⁻¹ := by
  have h30 : 2 ^ 30 ≤ p521_p :=
    le_trans (Nat.pow_le_pow_right (by decide) (by decide : 30 ≤ 520)) p521_520_le_p
  have hp5 : 5 ≤ p521_p := le_trans (by decide : 5 ≤ 2 ^ 30) h30
  have hmod := deg2_block_squaring_corr_le (p := p521_p) (k := 491) (r := 30)
    hp5 h30 (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    (L1_bound := (((2 ^ 30 : ℕ) : ℝ) + 1) / (((2 ^ 30 : ℕ) : ℝ) - 1) * ((263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ 491))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_2term (k := 491) (s := 30) (by decide) (by decide)
      p521_520_le_p mask)
    q hq
  simp_rw [← boolSign_isValidP521XMod 521] at hmod
  have hpow : ((1323 / 1000 : ℝ) / 2) ^ 491 ≤
      ((2 ^ 279 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 2 * (1323 / 2000 : ℝ) ^ 3) := by
    have hdiv : (1323 / 1000 : ℝ) / 2 = 1323 / 2000 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_1323_2000_52 pow_1323_2000_10 9 2 3
  have hoff := numeric_off_diag_le (c := 6) (sq := Real.sqrt (p521_p : ℝ))
    (K := (((2 ^ 30 : ℕ) : ℝ) + 1) / (((2 ^ 30 : ℕ) : ℝ) - 1)) (Cw := 263 / 200)
    (lam := 1323 / 1000) (sc := 1415 / 1000) (k := 491) (sp2 := 260) (sq2 := 279)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_p521_p_le hpow
  rw [pow2_mul_inv_pow2_le 260 279 (by decide)] at hoff
  have hnum : ((2 ^ 30 : ℕ) : ℝ)⁻¹ +
      6 * ((((2 ^ 30 : ℕ) : ℝ) + 1) / (((2 ^ 30 : ℕ) : ℝ) - 1)) * (263 / 200 : ℝ) * (1415 / 1000 : ℝ) *
        ((2 ^ 19 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 2 * (1323 / 2000 : ℝ) ^ 3) <
      ((19928 : ℝ)⁻¹ - ((2 ^ 40 : ℕ) : ℝ)⁻¹) ^ 2 := by norm_num
  have hmod_lt : ((2 ^ 521 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 521 → Bool, boolSign (isValidP521XMod 521 x) * z2SignR (q x)| <
      (19928 : ℝ)⁻¹ - ((2 ^ 40 : ℕ) : ℝ)⁻¹ :=
    lt_of_sq_lt_sq (by positivity) (by norm_num) (hmod.trans_lt ((add_le_add (le_refl _) hoff).trans_lt hnum))
  have htail := corr_le_of_tail_card (fun x => boolSign (isValidP521XStrict x))
    (fun x => boolSign (isValidP521XMod 521 x))
    (fun x => by rw [abs_boolSign]) (fun x => by rw [abs_boolSign]) p521_strict_tail_card q
  have htail_le : ((2 * 1 : ℕ) : ℝ) * ((2 ^ 521 : ℕ) : ℝ)⁻¹ ≤ ((2 ^ 40 : ℕ) : ℝ)⁻¹ := by
    have h1 : 2 * 1 = 2 ^ 1 := rfl
    rw [h1, pow2_mul_inv_pow2_le 1 521 (by decide)]
    exact inv_anti₀ (by positivity) (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (by decide)))
  linarith

/-! #### 4.4.2 Master Degree-3 Correlation Floors (`secp256k1` & `NIST P-521`) -/

/-- **Bitcoin `secp256k1` (`m = 255` half-cube, degree 3):**
Every degree-`≤ 3` Boolean polynomial has correlation strictly `< 1/4` (`MAJ ∘ Poly₃ ≥ 5`). -/
theorem secp256k1_deg3_corr_2term_255
    (q : (Fin 255 → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    ((2 ^ 255 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 255 → Bool, boolSign (isValidSecpXMod 255 x) * z2SignR (q x)| < (4 : ℝ)⁻¹ := by
  have hbase := deg3_block_squaring_corr_le (p := secp256k1_p) (k := 238) (r₁ := 7) (r₂ := 10)
    (by decide) (by decide) secp256k1_globallyShiftSmooth
    (L1_bound := (((2 ^ 18 : ℕ) : ℝ) + 1) / (((2 ^ 18 : ℕ) : ℝ) - 1) * ((263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ 238))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_2term (k := 238) (s := 18) (by decide) (by decide)
      secp256k1_255_le_p mask)
    q hq
  simp_rw [← boolSign_isValidSecpXMod 255] at hbase
  have hpow : ((1323 / 1000 : ℝ) / 2) ^ 238 ≤
      ((2 ^ 124 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 3 * (1323 / 2000 : ℝ) ^ 0) := by
    have hdiv : (1323 / 1000 : ℝ) / 2 = 1323 / 2000 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_1323_2000_52 pow_1323_2000_10 4 3 0
  have hoff := numeric_off_diag_le (c := 12) (sq := Real.sqrt (secp256k1_p : ℝ))
    (K := (((2 ^ 18 : ℕ) : ℝ) + 1) / (((2 ^ 18 : ℕ) : ℝ) - 1)) (Cw := 263 / 200)
    (lam := 1323 / 1000) (sc := 1) (k := 238) (sp2 := 128) (sq2 := 124)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_secp256k1_p_le hpow
  rw [pow2_mul_inv_pow2_ge 128 124 (by decide)] at hoff
  have hnum : ((2 ^ 10 : ℕ) : ℝ)⁻¹ +
      12 * ((((2 ^ 18 : ℕ) : ℝ) + 1) / (((2 ^ 18 : ℕ) : ℝ) - 1)) * (263 / 200 : ℝ) * 1 *
        ((2 ^ 4 : ℕ) : ℝ) * ((1604348 / 100000000 : ℝ) ^ 3 * (1323 / 2000 : ℝ) ^ 0) <
      (((4 : ℝ)⁻¹) ^ 2 - ((2 ^ 7 : ℕ) : ℝ)⁻¹) ^ 2 := by norm_num
  exact lt_of_sq_lt_sq (by positivity) (by positivity)
    (hbase.trans_lt (add_sqrt_lt_of_inner_lt (by norm_num) ((add_le_add (le_refl _) hoff).trans_lt hnum)))

/-- **Literal Full-Width 256-Bit Bitcoin `secp256k1` (`isValidSecpXStrict`, degree 3):**
Every degree-`≤ 3` Boolean polynomial on 256 bits has correlation strictly `< 1/4` (`MAJ ∘ Poly₃ ≥ 5`). -/
theorem secp256k1_deg3_corr_2term_256_strict
    (q : (Fin 256 → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    ((2 ^ 256 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 256 → Bool, boolSign (isValidSecpXStrict x) * z2SignR (q x)| < (4 : ℝ)⁻¹ := by
  have hmod := deg3_block_squaring_corr_le (p := secp256k1_p) (k := 238) (r₁ := 7) (r₂ := 11)
    (by decide) (by decide) secp256k1_globallyShiftSmooth
    (L1_bound := (((2 ^ 18 : ℕ) : ℝ) + 1) / (((2 ^ 18 : ℕ) : ℝ) - 1) * ((263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ 238))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_2term (k := 238) (s := 18) (by decide) (by decide)
      secp256k1_255_le_p mask)
    q hq
  simp_rw [← boolSign_isValidSecpXMod 256] at hmod
  have hpow : ((1323 / 1000 : ℝ) / 2) ^ 238 ≤
      ((2 ^ 124 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 3 * (1323 / 2000 : ℝ) ^ 0) := by
    have hdiv : (1323 / 1000 : ℝ) / 2 = 1323 / 2000 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_1323_2000_52 pow_1323_2000_10 4 3 0
  have hoff := numeric_off_diag_le (c := 12) (sq := Real.sqrt (secp256k1_p : ℝ))
    (K := (((2 ^ 18 : ℕ) : ℝ) + 1) / (((2 ^ 18 : ℕ) : ℝ) - 1)) (Cw := 263 / 200)
    (lam := 1323 / 1000) (sc := 1) (k := 238) (sp2 := 128) (sq2 := 124)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_secp256k1_p_le hpow
  rw [pow2_mul_inv_pow2_ge 128 124 (by decide)] at hoff
  have hnum : ((2 ^ 11 : ℕ) : ℝ)⁻¹ +
      12 * ((((2 ^ 18 : ℕ) : ℝ) + 1) / (((2 ^ 18 : ℕ) : ℝ) - 1)) * (263 / 200 : ℝ) * 1 *
        ((2 ^ 4 : ℕ) : ℝ) * ((1604348 / 100000000 : ℝ) ^ 3 * (1323 / 2000 : ℝ) ^ 0) <
      (((4 : ℝ)⁻¹ - ((2 ^ 40 : ℕ) : ℝ)⁻¹) ^ 2 - ((2 ^ 7 : ℕ) : ℝ)⁻¹) ^ 2 := by norm_num
  have hmod_lt : ((2 ^ 256 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 256 → Bool, boolSign (isValidSecpXMod 256 x) * z2SignR (q x)| <
      (4 : ℝ)⁻¹ - ((2 ^ 40 : ℕ) : ℝ)⁻¹ :=
    lt_of_sq_lt_sq (by positivity) (by norm_num)
      (hmod.trans_lt (add_sqrt_lt_of_inner_lt (by norm_num) ((add_le_add (le_refl _) hoff).trans_lt hnum)))
  have htail := corr_le_of_tail_card (fun x => boolSign (isValidSecpXStrict x))
    (fun x => boolSign (isValidSecpXMod 256 x))
    (fun x => by rw [abs_boolSign]) (fun x => by rw [abs_boolSign]) secp256k1_strict_tail_card q
  have htail_le : ((2 * 2 ^ 33 : ℕ) : ℝ) * ((2 ^ 256 : ℕ) : ℝ)⁻¹ ≤ ((2 ^ 40 : ℕ) : ℝ)⁻¹ := by
    have h1 : 2 * 2 ^ 33 = 2 ^ 34 := by norm_num
    rw [h1, pow2_mul_inv_pow2_le 34 256 (by decide)]
    exact inv_anti₀ (by positivity) (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (by decide)))
  linarith

/-- **Literal `NIST P-521` (`m = 520` half-cube, degree 3, 1-term Lyapunov):**
Every degree-`≤ 3` Boolean polynomial has correlation strictly `< 1/40` (`MAJ ∘ Poly₃ ≥ 41`). -/
theorem p521_deg3_corr_1term_520
    (q : (Fin 520 → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    ((2 ^ 520 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 520 → Bool, boolSign (isValidP521XMod 520 x) * z2SignR (q x)| < (40 : ℝ)⁻¹ := by
  have h37 : 2 ^ (14 + 23) ≤ p521_p :=
    le_trans (Nat.pow_le_pow_right (by decide) (by decide : 14 + 23 ≤ 520)) p521_520_le_p
  have hp3 : 3 ≤ p521_p := le_trans (by decide : 3 ≤ 2 ^ (14 + 23)) h37
  have hbase := deg3_block_squaring_corr_le (p := p521_p) (k := 483) (r₁ := 14) (r₂ := 23)
    hp3 h37 p521_globallyShiftSmooth
    (L1_bound := (((2 ^ 38 : ℕ) : ℝ) + 1) / (((2 ^ 38 : ℕ) : ℝ) - 1) * ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 483))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_1term (k := 483) (s := 38) (by decide) (by decide)
      p521_520_le_p mask)
    q hq
  simp_rw [← boolSign_isValidP521XMod 520] at hbase
  have hpow : ((53 / 40 : ℝ) / 2) ^ 483 ≤
      ((2 ^ 285 : ℕ) : ℝ)⁻¹ * ((1628889 / 100000000 : ℝ) ^ 0 * (53 / 80 : ℝ) ^ 3) := by
    have hdiv : (53 / 40 : ℝ) / 2 = 53 / 80 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_53_80_32 pow_53_80_10 15 0 3
  have hoff := numeric_off_diag_le (c := 12) (sq := Real.sqrt (p521_p : ℝ))
    (K := (((2 ^ 38 : ℕ) : ℝ) + 1) / (((2 ^ 38 : ℕ) : ℝ) - 1)) (Cw := 9 / 7)
    (lam := 53 / 40) (sc := 1415 / 1000) (k := 483) (sp2 := 260) (sq2 := 285)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_p521_p_le hpow
  rw [pow2_mul_inv_pow2_le 260 285 (by decide)] at hoff
  have hnum : ((2 ^ 23 : ℕ) : ℝ)⁻¹ +
      12 * ((((2 ^ 38 : ℕ) : ℝ) + 1) / (((2 ^ 38 : ℕ) : ℝ) - 1)) * (9 / 7 : ℝ) * (1415 / 1000 : ℝ) *
        ((2 ^ 25 : ℕ) : ℝ)⁻¹ * ((1628889 / 100000000 : ℝ) ^ 0 * (53 / 80 : ℝ) ^ 3) <
      (((40 : ℝ)⁻¹) ^ 2 - ((2 ^ 14 : ℕ) : ℝ)⁻¹) ^ 2 := by norm_num
  exact lt_of_sq_lt_sq (by positivity) (by positivity)
    (hbase.trans_lt (add_sqrt_lt_of_inner_lt (by norm_num) ((add_le_add (le_refl _) hoff).trans_lt hnum)))

/-- **Literal `NIST P-521` (`m = 520` half-cube, degree 3, 2-term Lyapunov):**
Every degree-`≤ 3` Boolean polynomial has correlation strictly `< 1/44` (`MAJ ∘ Poly₃ ≥ 45`). -/
theorem p521_deg3_corr_2term_520
    (q : (Fin 520 → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    ((2 ^ 520 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 520 → Bool, boolSign (isValidP521XMod 520 x) * z2SignR (q x)| < (44 : ℝ)⁻¹ := by
  have h38 : 2 ^ (14 + 24) ≤ p521_p :=
    le_trans (Nat.pow_le_pow_right (by decide) (by decide : 14 + 24 ≤ 520)) p521_520_le_p
  have hp3 : 3 ≤ p521_p := le_trans (by decide : 3 ≤ 2 ^ (14 + 24)) h38
  have hbase := deg3_block_squaring_corr_le (p := p521_p) (k := 482) (r₁ := 14) (r₂ := 24)
    hp3 h38 p521_globallyShiftSmooth
    (L1_bound := (((2 ^ 39 : ℕ) : ℝ) + 1) / (((2 ^ 39 : ℕ) : ℝ) - 1) * ((263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ 482))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_2term (k := 482) (s := 39) (by decide) (by decide)
      p521_520_le_p mask)
    q hq
  simp_rw [← boolSign_isValidP521XMod 520] at hbase
  have hpow : ((1323 / 1000 : ℝ) / 2) ^ 482 ≤
      ((2 ^ 279 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 1 * (1323 / 2000 : ℝ) ^ 4) := by
    have hdiv : (1323 / 1000 : ℝ) / 2 = 1323 / 2000 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_1323_2000_52 pow_1323_2000_10 9 1 4
  have hoff := numeric_off_diag_le (c := 12) (sq := Real.sqrt (p521_p : ℝ))
    (K := (((2 ^ 39 : ℕ) : ℝ) + 1) / (((2 ^ 39 : ℕ) : ℝ) - 1)) (Cw := 263 / 200)
    (lam := 1323 / 1000) (sc := 1415 / 1000) (k := 482) (sp2 := 260) (sq2 := 279)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_p521_p_le hpow
  rw [pow2_mul_inv_pow2_le 260 279 (by decide)] at hoff
  have hnum : ((2 ^ 24 : ℕ) : ℝ)⁻¹ +
      12 * ((((2 ^ 39 : ℕ) : ℝ) + 1) / (((2 ^ 39 : ℕ) : ℝ) - 1)) * (263 / 200 : ℝ) * (1415 / 1000 : ℝ) *
        ((2 ^ 19 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 1 * (1323 / 2000 : ℝ) ^ 4) <
      (((44 : ℝ)⁻¹) ^ 2 - ((2 ^ 14 : ℕ) : ℝ)⁻¹) ^ 2 := by norm_num
  exact lt_of_sq_lt_sq (by positivity) (by positivity)
    (hbase.trans_lt (add_sqrt_lt_of_inner_lt (by norm_num) ((add_le_add (le_refl _) hoff).trans_lt hnum)))

/-- **Literal Full-Width 521-Bit `NIST P-521` (`isValidP521XStrict`, degree 3, 2-term Lyapunov):**
Every degree-`≤ 3` Boolean polynomial on 521 bits has correlation strictly `< 1/47` (`MAJ ∘ Poly₃ ≥ 48`)! -/
theorem p521_deg3_corr_2term_521_strict
    (q : (Fin 521 → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    ((2 ^ 521 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 521 → Bool, boolSign (isValidP521XStrict x) * z2SignR (q x)| < (47 : ℝ)⁻¹ := by
  have h38 : 2 ^ (14 + 24) ≤ p521_p :=
    le_trans (Nat.pow_le_pow_right (by decide) (by decide : 14 + 24 ≤ 520)) p521_520_le_p
  have hp3 : 3 ≤ p521_p := le_trans (by decide : 3 ≤ 2 ^ (14 + 24)) h38
  have hmod := deg3_block_squaring_corr_le (p := p521_p) (k := 483) (r₁ := 14) (r₂ := 24)
    hp3 h38 p521_globallyShiftSmooth
    (L1_bound := (((2 ^ 38 : ℕ) : ℝ) + 1) / (((2 ^ 38 : ℕ) : ℝ) - 1) * ((263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ 483))
    (by positivity)
    (fun mask => prime_walshRiesz_L1_subprime_2term (k := 483) (s := 38) (by decide) (by decide)
      p521_520_le_p mask)
    q hq
  simp_rw [← boolSign_isValidP521XMod 521] at hmod
  have hpow : ((1323 / 1000 : ℝ) / 2) ^ 483 ≤
      ((2 ^ 279 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 1 * (1323 / 2000 : ℝ) ^ 5) := by
    have hdiv : (1323 / 1000 : ℝ) / 2 = 1323 / 2000 := by norm_num
    rw [hdiv]
    exact pow_le_of_two_blocks (by norm_num) pow_1323_2000_52 pow_1323_2000_10 9 1 5
  have hoff := numeric_off_diag_le (c := 12) (sq := Real.sqrt (p521_p : ℝ))
    (K := (((2 ^ 38 : ℕ) : ℝ) + 1) / (((2 ^ 38 : ℕ) : ℝ) - 1)) (Cw := 263 / 200)
    (lam := 1323 / 1000) (sc := 1415 / 1000) (k := 483) (sp2 := 260) (sq2 := 279)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sqrt_p521_p_le hpow
  rw [pow2_mul_inv_pow2_le 260 279 (by decide)] at hoff
  have hnum : ((2 ^ 24 : ℕ) : ℝ)⁻¹ +
      12 * ((((2 ^ 38 : ℕ) : ℝ) + 1) / (((2 ^ 38 : ℕ) : ℝ) - 1)) * (263 / 200 : ℝ) * (1415 / 1000 : ℝ) *
        ((2 ^ 19 : ℕ) : ℝ)⁻¹ * ((1604348 / 100000000 : ℝ) ^ 1 * (1323 / 2000 : ℝ) ^ 5) <
      (((47 : ℝ)⁻¹ - ((2 ^ 40 : ℕ) : ℝ)⁻¹) ^ 2 - ((2 ^ 14 : ℕ) : ℝ)⁻¹) ^ 2 := by norm_num
  have hmod_lt : ((2 ^ 521 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 521 → Bool, boolSign (isValidP521XMod 521 x) * z2SignR (q x)| <
      (47 : ℝ)⁻¹ - ((2 ^ 40 : ℕ) : ℝ)⁻¹ :=
    lt_of_sq_lt_sq (by positivity) (by norm_num)
      (hmod.trans_lt (add_sqrt_lt_of_inner_lt (by norm_num) ((add_le_add (le_refl _) hoff).trans_lt hnum)))
  have htail := corr_le_of_tail_card (fun x => boolSign (isValidP521XStrict x))
    (fun x => boolSign (isValidP521XMod 521 x))
    (fun x => by rw [abs_boolSign]) (fun x => by rw [abs_boolSign]) p521_strict_tail_card q
  have htail_le : ((2 * 1 : ℕ) : ℝ) * ((2 ^ 521 : ℕ) : ℝ)⁻¹ ≤ ((2 ^ 40 : ℕ) : ℝ)⁻¹ := by
    have h1 : 2 * 1 = 2 ^ 1 := rfl
    rw [h1, pow2_mul_inv_pow2_le 1 521 (by decide)]
    exact inv_anti₀ (by positivity) (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (by decide)))
  linarith

/-! ### 4.5 Flagship Circuit Lower Bounds (`MAJ ∘ Poly₂`, `MAJ ∘ Poly₃`, Helper ANDs) & Capstone -/

/-- Literal Bitcoin `secp256k1` (`m = 255` half-cube, 1-term): `THR_W ∘ Poly₂` needs `W ≥ 62`. -/
theorem secp256k1_255_thr_poly2_ge_62 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidSecpXMod 255 x)) :
    62 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    secp256k1_deg2_corr_1term_255 h

/-- Literal Bitcoin `secp256k1` (`m = 255` half-cube, 2-term): `THR_W ∘ Poly₂` needs `W ≥ 69`. -/
theorem secp256k1_255_thr_poly2_ge_69 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidSecpXMod 255 x)) :
    69 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    secp256k1_deg2_corr_2term_255 h

/-- Literal Bitcoin `secp256k1` (`m = 255` half-cube, 2-term): `MAJ ∘ Poly₂` needs `s ≥ 69`. -/
theorem secp256k1_255_maj_poly2_ge_69 {s : ℕ}
    (h : ComputedByMajOfPolyDeg 2 s fun x => boolSign (isValidSecpXMod 255 x)) :
    69 ≤ s :=
  secp256k1_255_thr_poly2_ge_69 (computedByMajOfPolyDeg_imp_intThreshold h)

/-- Literal full-width 256-bit Bitcoin `secp256k1` (`isValidSecpXStrict`): `THR_W ∘ Poly₂` needs `W ≥ 79`! -/
theorem secp256k1_256_strict_thr_poly2_ge_79 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidSecpXStrict x)) :
    79 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    secp256k1_deg2_corr_2term_256_strict h

/-- Literal full-width 256-bit Bitcoin `secp256k1` (`isValidSecpXStrict`): `MAJ ∘ Poly₂` needs `s ≥ 79`! -/
theorem secp256k1_256_strict_maj_poly2_ge_79 {s : ℕ}
    (h : ComputedByMajOfPolyDeg 2 s fun x => boolSign (isValidSecpXStrict x)) :
    79 ≤ s :=
  secp256k1_256_strict_thr_poly2_ge_79 (computedByMajOfPolyDeg_imp_intThreshold h)

/-- Literal Bitcoin `secp256k1` (`m = 255`, 1-term): `h ≥ 6` helper ANDs even with unlimited free terminal ANDs! -/
theorem secp256k1_255_helper_ands_ge_6 (C : MCCircuit 255 1)
    (hC : C.computes fun x _ => isValidSecpXMod 255 x) :
    6 ≤ mcCircuitHelperCount C :=
  helperGateCount_nat_ge_of_deg2_corr (h₀ := 5) (isValidSecpXMod 255)
    (fun q hq => (secp256k1_deg2_corr_1term_255 q hq).trans (by norm_num)) C hC

/-- Literal Bitcoin `secp256k1` (`m = 255`, 2-term): `h ≥ 7` helper ANDs even with unlimited free terminal ANDs! -/
theorem secp256k1_255_helper_ands_ge_7 (C : MCCircuit 255 1)
    (hC : C.computes fun x _ => isValidSecpXMod 255 x) :
    7 ≤ mcCircuitHelperCount C :=
  helperGateCount_nat_ge_of_deg2_corr (h₀ := 6) (isValidSecpXMod 255)
    (fun q hq => (secp256k1_deg2_corr_2term_255 q hq).trans (by norm_num)) C hC

/-- Literal full-width 256-bit Bitcoin `secp256k1` (`isValidSecpXStrict`):
`h ≥ 7` helper ANDs even with unlimited free terminal ANDs! -/
theorem secp256k1_256_strict_helper_ands_ge_7 (C : MCCircuit 256 1)
    (hC : C.computes fun x _ => isValidSecpXStrict x) :
    7 ≤ mcCircuitHelperCount C :=
  helperGateCount_nat_ge_of_deg2_corr (h₀ := 6) isValidSecpXStrict
    (fun q hq => (secp256k1_deg2_corr_2term_256_strict q hq).trans (by norm_num)) C hC

/-- Literal Bitcoin `secp256k1` (`m = 255`): `THR_W ∘ Poly₃` & `MAJ ∘ Poly₃` need `≥ 5`! -/
theorem secp256k1_255_thr_poly3_ge_5 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 3 W fun x => boolSign (isValidSecpXMod 255 x)) :
    5 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    secp256k1_deg3_corr_2term_255 h

/-- Literal full-width 256-bit Bitcoin `secp256k1` (`isValidSecpXStrict`): `THR_W ∘ Poly₃` & `MAJ ∘ Poly₃` need `≥ 5`! -/
theorem secp256k1_256_strict_thr_poly3_ge_5 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 3 W fun x => boolSign (isValidSecpXStrict x)) :
    5 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    secp256k1_deg3_corr_2term_256_strict h

/-- Literal `NIST P-521` (`m = 520` half-cube, 1-term): `THR_W ∘ Poly₂` needs `W ≥ 13,643`. -/
theorem p521_520_thr_poly2_ge_13643 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidP521XMod 520 x)) :
    13643 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    p521_deg2_corr_1term_520 h

/-- Literal `NIST P-521` (`m = 520` half-cube, 2-term): `THR_W ∘ Poly₂` needs `W ≥ 17,330`! -/
theorem p521_520_thr_poly2_ge_17330 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidP521XMod 520 x)) :
    17330 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    p521_deg2_corr_2term_520 h

/-- Literal `NIST P-521` (`m = 520` half-cube, 2-term): `MAJ ∘ Poly₂` needs `s ≥ 17,330`! -/
theorem p521_520_maj_poly2_ge_17330 {s : ℕ}
    (h : ComputedByMajOfPolyDeg 2 s fun x => boolSign (isValidP521XMod 520 x)) :
    17330 ≤ s :=
  p521_520_thr_poly2_ge_17330 (computedByMajOfPolyDeg_imp_intThreshold h)

/-- Literal full-width 521-bit `NIST P-521` (`isValidP521XStrict`): `THR_W ∘ Poly₂` needs `W ≥ 19,929`! -/
theorem p521_521_strict_thr_poly2_ge_19929 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidP521XStrict x)) :
    19929 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    p521_deg2_corr_2term_521_strict h

/-- Literal full-width 521-bit `NIST P-521` (`isValidP521XStrict`): `MAJ ∘ Poly₂` needs `s ≥ 19,929`! -/
theorem p521_521_strict_maj_poly2_ge_19929 {s : ℕ}
    (h : ComputedByMajOfPolyDeg 2 s fun x => boolSign (isValidP521XStrict x)) :
    19929 ≤ s :=
  p521_521_strict_thr_poly2_ge_19929 (computedByMajOfPolyDeg_imp_intThreshold h)

/-- Literal `NIST P-521` (`m = 520`, 1-term): `h ≥ 14` helper ANDs even with unlimited free terminal ANDs! -/
theorem p521_520_helper_ands_ge_14 (C : MCCircuit 520 1)
    (hC : C.computes fun x _ => isValidP521XMod 520 x) :
    14 ≤ mcCircuitHelperCount C :=
  helperGateCount_nat_ge_of_deg2_corr (h₀ := 13) (isValidP521XMod 520)
    (fun q hq => (p521_deg2_corr_1term_520 q hq).trans (by norm_num)) C hC

/-- Literal `NIST P-521` (`m = 520`, 2-term): `h ≥ 15` helper ANDs even with unlimited free terminal ANDs! -/
theorem p521_520_helper_ands_ge_15 (C : MCCircuit 520 1)
    (hC : C.computes fun x _ => isValidP521XMod 520 x) :
    15 ≤ mcCircuitHelperCount C :=
  helperGateCount_nat_ge_of_deg2_corr (h₀ := 14) (isValidP521XMod 520)
    (fun q hq => (p521_deg2_corr_2term_520 q hq).trans (by norm_num)) C hC

/-- Literal full-width 521-bit `NIST P-521` (`isValidP521XStrict`):
`h ≥ 15` helper ANDs even with unlimited free terminal ANDs! -/
theorem p521_521_strict_helper_ands_ge_15 (C : MCCircuit 521 1)
    (hC : C.computes fun x _ => isValidP521XStrict x) :
    15 ≤ mcCircuitHelperCount C :=
  helperGateCount_nat_ge_of_deg2_corr (h₀ := 14) isValidP521XStrict
    (fun q hq => (p521_deg2_corr_2term_521_strict q hq).trans (by norm_num)) C hC

/-- Literal `NIST P-521` (`m = 520`, 1-term): `THR_W ∘ Poly₃` & `MAJ ∘ Poly₃` need `≥ 41`! -/
theorem p521_520_thr_poly3_ge_41 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 3 W fun x => boolSign (isValidP521XMod 520 x)) :
    41 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    p521_deg3_corr_1term_520 h

/-- Literal `NIST P-521` (`m = 520`, 2-term): `THR_W ∘ Poly₃` & `MAJ ∘ Poly₃` need `≥ 45`! -/
theorem p521_520_thr_poly3_ge_45 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 3 W fun x => boolSign (isValidP521XMod 520 x)) :
    45 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    p521_deg3_corr_2term_520 h

/-- Literal full-width 521-bit `NIST P-521` (`isValidP521XStrict`): `THR_W ∘ Poly₃` & `MAJ ∘ Poly₃` need `≥ 48`! -/
theorem p521_521_strict_thr_poly3_ge_48 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 3 W fun x => boolSign (isValidP521XStrict x)) :
    48 ≤ W :=
  intThreshold_polyDeg_nat_ge (fun x => boolSign_eq_one_or_neg_one _) (by decide)
    p521_deg3_corr_2term_521_strict h

/-- **Track 34 Master Capstone Theorem (Zero-Hypothesis, Unconditional):**
Bundles the strongest 2-term `THR_W ∘ Poly₂`, `THR_W ∘ Poly₃`, and helper-AND floors together with
both curves' algebraic shift-smoothness and zero-2-torsion theorems (`MAJ ∘ Poly_d` follows directly
from `THR_W` via `computedByMajOfPolyDeg_imp_intThreshold`; raw correlation and 1-term theorems are
proved separately in Sections 3–4):
1. `NIST P-521` & `secp256k1` `GloballyShiftSmooth` (via `c³ - 9c ± s₀` / `-1323`) & zero 2-torsion;
2. Literal Bitcoin `secp256k1` (`m = 255` half-cube & `m = 256` strict full-width):
   - `THR_W ∘ Poly₂ ≥ 69` (`m = 255`) and `≥ 79` (`m = 256` strict),
   - `mcCircuitHelperCount ≥ 7` even with unlimited free terminal AND gates (`m = 255` & `m = 256`),
   - `THR_W ∘ Poly₃ ≥ 5` (`m = 255` & `m = 256` strict);
3. Literal `NIST P-521` (`m = 520` half-cube & `m = 521` strict full-width):
   - `THR_W ∘ Poly₂ ≥ 17,330` (`m = 520`) and `≥ 19,929` (`m = 521` strict),
   - `mcCircuitHelperCount ≥ 15` even with unlimited free terminal AND gates (`m = 520` & `m = 521`),
   - `THR_W ∘ Poly₃ ≥ 45` (`m = 520`) and `≥ 48` (`m = 521` strict). -/
theorem track34_master_capstone :
    GloballyShiftSmooth (p := p521_p) (-3 : ZMod p521_p) (p521_b : ZMod p521_p) ∧
    (∀ x : ZMod p521_p, x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) ≠ 0) ∧
    GloballyShiftSmooth (p := secp256k1_p) (0 : ZMod secp256k1_p) (7 : ZMod secp256k1_p) ∧
    (∀ x : ZMod secp256k1_p, x ^ 3 + (7 : ZMod secp256k1_p) ≠ 0) ∧
    ((∀ W, ComputedByIntThresholdOfPolyDeg 2 W (fun x => boolSign (isValidSecpXMod 255 x)) → 69 ≤ W) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 2 W (fun x => boolSign (isValidSecpXStrict x)) → 79 ≤ W) ∧
     (∀ C : MCCircuit 255 1, (C.computes fun x _ => isValidSecpXMod 255 x) → 7 ≤ mcCircuitHelperCount C) ∧
     (∀ C : MCCircuit 256 1, (C.computes fun x _ => isValidSecpXStrict x) → 7 ≤ mcCircuitHelperCount C) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 3 W (fun x => boolSign (isValidSecpXMod 255 x)) → 5 ≤ W) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 3 W (fun x => boolSign (isValidSecpXStrict x)) → 5 ≤ W)) ∧
    ((∀ W, ComputedByIntThresholdOfPolyDeg 2 W (fun x => boolSign (isValidP521XMod 520 x)) → 17330 ≤ W) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 2 W (fun x => boolSign (isValidP521XStrict x)) → 19929 ≤ W) ∧
     (∀ C : MCCircuit 520 1, (C.computes fun x _ => isValidP521XMod 520 x) → 15 ≤ mcCircuitHelperCount C) ∧
     (∀ C : MCCircuit 521 1, (C.computes fun x _ => isValidP521XStrict x) → 15 ≤ mcCircuitHelperCount C) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 3 W (fun x => boolSign (isValidP521XMod 520 x)) → 45 ≤ W) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 3 W (fun x => boolSign (isValidP521XStrict x)) → 48 ≤ W)) :=
  ⟨p521_globallyShiftSmooth,
   p521_cubic_ne_zero,
   secp256k1_globallyShiftSmooth,
   secp256k1_cubic_ne_zero,
   ⟨fun _ h => secp256k1_255_thr_poly2_ge_69 h,
    fun _ h => secp256k1_256_strict_thr_poly2_ge_79 h,
    secp256k1_255_helper_ands_ge_7,
    secp256k1_256_strict_helper_ands_ge_7,
    fun _ h => secp256k1_255_thr_poly3_ge_5 h,
    fun _ h => secp256k1_256_strict_thr_poly3_ge_5 h⟩,
   ⟨fun _ h => p521_520_thr_poly2_ge_17330 h,
    fun _ h => p521_521_strict_thr_poly2_ge_19929 h,
    p521_520_helper_ands_ge_15,
    p521_521_strict_helper_ands_ge_15,
    fun _ h => p521_520_thr_poly3_ge_45 h,
    fun _ h => p521_521_strict_thr_poly3_ge_48 h⟩⟩


end BlockSquaring.Proofs
