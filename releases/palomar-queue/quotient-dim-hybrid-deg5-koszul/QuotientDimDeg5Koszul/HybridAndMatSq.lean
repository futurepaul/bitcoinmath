module

public import QuotientDimDeg5Koszul.QuotientDimCollapse
public import QuotientDimDeg5Koszul.CoupledDiagonalBase

/-!
# Front B: `f2MatSq` (`5/4 n²` & `7/6 n²`), `d_mix` Upgrades, `Pure_B`/`Pure_A` + `(1, 3)+`, & Hybrid `(2, 2) + (1, 3)+`

1. Bi-polar `f2MatSq` bridge and unstructured deg-4 / quotient-dim / zero-cut `f2MatSq` bounds.
2. Subspace-relativized gate-count collapse and Track 30 `d_mix` upgrades.
3. Rank-`≤ 2` cross-polar lemma and unified `Pure_B`/`Pure_A` + `(1, 3)+` peeling & `d_mix` bounds.
4. Full hybrid `(2, 2) + (1, 3)+` pre-collapse compiler (`peel_affine_stepped_to_22_program`) and
   unified `f2MM` / `f2MatSq` theorems.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace QuotientDimDeg5Koszul.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-!
## Section 2: Front B — Unifying Track 35 Koszul Rigidity with Track 30 (`f2MatSq` `5/4 n²`, `d_mix`, `Pure_B`/`Pure_A`) & Track 23 Hybrid `(2, 2) + (1, 3)+` Circuits

We unify all three frontier engines:
1. **Unstructured `(2, 2)` Degree-4 Matrix Squaring `f2MatSq n`** at both the sharp `5/4 n²`
   off-diagonal rate (`offdiag_diagonal_extraction_beyond_nsq`) and the `7/6 n²` direct
   block-orthogonal rate (`coupled_diagonal_extraction_beyond_nsq`), across gate-count,
   quotient-dimension, and exact `t₄ ≤ 1` zero-cut regimes.
2. **Track 30 `d_mix = min(d_B, d_A)` upgrade** for unstructured `(2, 2)` degree-4 `MM_n`
   circuits via a subspace-relativized gate-count collapse engine and output-only cross-polar bridge.
3. **Track 30 `Pure_B`/`Pure_A` + unbounded-degree `(1, 3)+` affine-stepped unification** with
   **zero extra cuts** (upgrading affine-stepped `d₂` to `d_mix` under `IsDeg3ClosedOnGoodGates`).
4. **Full Hybrid `(2, 2)` Arbitrary-Rank + Unbounded-Degree `(1, 3)+` Affine-Stepped circuits**
   for both `MM_n` and `f2MatSq n`, absorbing arbitrarily many unbounded-degree affine-stepped gates
   into `d₂` with zero extra cut overhead via invertible lower-triangular wire replacement.
-/

section FrontBUnification

open Module

/-! ### 2.1 Unstructured `(2, 2)` Degree-4 Matrix Squaring `f2MatSq n` (`5/4 n²` & `7/6 n²`) -/

/-- Every output coordinate `(A * A) i j` of any circuit computing `f2MatSq n` is globally
`IsDegLe 2`, hence `IsDegLe 3`. -/
lemma f2MatSq_output_isDegLe3 {n : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n)) (i j : Fin n) :
    IsDegLe 3 (fun x : Fin (n * n) → ZMod 2 =>
      boolToZ2 (C.outputs (matIdx i j)).const +
        ∑ w : Fin (n * n + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x) := by
  let eFlat := matRectFlattenEquivK (ZMod 2) n n
  have hfun : (fun x : Fin (n * n) → ZMod 2 =>
      boolToZ2 (C.outputs (matIdx i j)).const +
        ∑ w : Fin (n * n + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x) =
      fun x => ∑ k : Fin n, (eFlat.symm x) i k * (eFlat.symm x) k j := by
    funext x
    have h1 := congrFun (hcomp (fun t => z2ToBool (x t))) (matIdx i j)
    have h2 : boolToZ2 (f2MatSq n (fun t => z2ToBool (x t)) (matIdx i j)) =
        (eFlat.symm x * eFlat.symm x) i j := by
      have hsq := boolToZ2_f2MatSq_flatten (eFlat.symm x) i j
      simpa only [eFlat, LinearEquiv.apply_symm_apply] using hsq
    rw [← Matrix.mul_apply, ← h2, ← h1]
    symm
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun t => z2ToBool (x t)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
  rw [hfun]
  refine isDegLe_mono (by omega : 2 ≤ 3) (isDegLe_sum Finset.univ _ fun k _ => ?_)
  let L₁ : (Fin (n * n) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => (eFlat.symm x) i k
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by rw [map_smul]; rfl }
  let L₂ : (Fin (n * n) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => (eFlat.symm x) k j
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by rw [map_smul]; rfl }
  exact isDegLe_mul (isDegLe_linear 1 (le_refl 1) L₁) (isDegLe_linear 1 (le_refl 1) L₂)

/-- **Output-Only Anticommutator Bridge for `f2MatSq n`:**
Given ANY subspace `W ≤ 𝔽₂^{n²}` of codimension `≤ h`, ANY `R`-term separable span `(G, H)`
capturing `polarForm` of every `f2MatSq n` output coordinate on `W`, and ANY anticommutator `MM_c`
extraction on `U ≤ Mat_n(𝔽₂)` of codimension `≤ h`, yields `f2MMTensorRank c ≤ R`. -/
theorem separable_polarForm_matsq_outputs_tensor_rank_le {n h c R : ℕ}
    (W : Submodule (ZMod 2) (Fin (n * n) → ZMod 2))
    (hcodimW : n * n - finrank (ZMod 2) W ≤ h)
    (G H : Fin R → W → ZMod 2)
    (hout_span : ∀ i j : Fin n, ∃ coeff : Fin R → ZMod 2,
      ∀ x y : W, polarForm (fun z : W =>
        boolToZ2 (f2MatSq n (fun k => z2ToBool (z.1 k)) (matIdx i j))) x y =
        ∑ r : Fin R, coeff r * (G r x * H r y))
    (hextract : ∀ U : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)),
      n * n - finrank (ZMod 2) U ≤ h →
      ∃ (Φ₁ Φ₂ : Matrix (Fin c) (Fin c) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
        (P : Matrix (Fin c) (Fin n) (ZMod 2))
        (Q : Matrix (Fin n) (Fin c) (ZMod 2)),
        (∀ X, Φ₁ X ∈ U) ∧ (∀ Y, Φ₂ Y ∈ U) ∧
        (∀ X Y, P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y)) :
    f2MMTensorRank c ≤ R := by
  classical
  let eFlat := matRectFlattenEquivK (ZMod 2) n n
  let U : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) := W.comap eFlat.toLinearMap
  have hdimU : finrank (ZMod 2) U = finrank (ZMod 2) W := by
    have hmap : U.map eFlat.toLinearMap = W := Submodule.map_comap_eq_self (by
      rw [LinearMap.range_eq_top.mpr eFlat.surjective]; exact le_top)
    rw [← hmap, eFlat.finrank_map_eq]
  have hcodimU : n * n - finrank (ZMod 2) U ≤ h := by rw [hdimU]; exact hcodimW
  obtain ⟨Φ₁, Φ₂, P, Q, hΦ₁U, hΦ₂U, hanti⟩ := hextract U hcodimU
  choose coeff hcoeff using hout_span
  refine mmRectTensorRank_le_of_decomp
    { U := fun r a b => G r ⟨eFlat (Φ₁ (Matrix.single a b (1 : ZMod 2))), hΦ₁U _⟩
      V := fun r c' d => H r ⟨eFlat (Φ₂ (Matrix.single c' d (1 : ZMod 2))), hΦ₂U _⟩
      W := fun r i j => ∑ p : Fin n, ∑ q : Fin n, P i p * coeff p q r * Q q j
      spec := fun i j a b c' d => by
        let E1 : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.single a b 1
        let E2 : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.single c' d 1
        let xW : W := ⟨eFlat (Φ₁ E1), hΦ₁U E1⟩
        let yW : W := ⟨eFlat (Φ₂ E2), hΦ₂U E2⟩
        have hpf_entry : ∀ p q : Fin n,
            polarForm (fun z : W => boolToZ2 (f2MatSq n (fun k => z2ToBool (z.1 k)) (matIdx p q))) xW yW =
              (Φ₁ E1 * Φ₂ E2 + Φ₂ E2 * Φ₁ E1) p q := fun p q => by
          unfold polarForm
          have hadd : (xW + yW).1 = eFlat (Φ₁ E1 + Φ₂ E2) := by
            change eFlat (Φ₁ E1) + eFlat (Φ₂ E2) = eFlat (Φ₁ E1 + Φ₂ E2)
            exact (map_add eFlat _ _).symm
          have h0 : (0 : W).1 = eFlat 0 := (map_zero eFlat).symm
          dsimp only; rw [hadd, h0]
          change boolToZ2 (f2MatSq n (fun k => z2ToBool (eFlat (Φ₁ E1 + Φ₂ E2) k)) (matIdx p q)) +
            boolToZ2 (f2MatSq n (fun k => z2ToBool (eFlat (Φ₁ E1) k)) (matIdx p q)) +
            boolToZ2 (f2MatSq n (fun k => z2ToBool (eFlat (Φ₂ E2) k)) (matIdx p q)) +
            boolToZ2 (f2MatSq n (fun k => z2ToBool (eFlat 0 k)) (matIdx p q)) = _
          rw [boolToZ2_f2MatSq_flatten, boolToZ2_f2MatSq_flatten, boolToZ2_f2MatSq_flatten,
            boolToZ2_f2MatSq_flatten]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_zero, Matrix.add_apply, Matrix.zero_apply, add_zero]
          have hrearr : ∀ t11 t12 t21 t22 : ZMod 2,
              (t11 + t21 + (t12 + t22)) + t11 + t22 = t12 + t21 := fun t11 t12 t21 t22 => by
            calc (t11 + t21 + (t12 + t22)) + t11 + t22
                = (t11 + t11) + (t22 + t22) + (t12 + t21) := by ring
              _ = t12 + t21 := by simp [zmod2_add_self]
          exact hrearr _ _ _ _
        have hLHS : ∑ r : Fin R,
              G r xW * H r yW * (∑ p : Fin n, ∑ q : Fin n, P i p * coeff p q r * Q q j) =
            (P * (Φ₁ E1 * Φ₂ E2 + Φ₂ E2 * Φ₁ E1) * Q) i j := by
          calc ∑ r : Fin R, G r xW * H r yW * (∑ p : Fin n, ∑ q : Fin n, P i p * coeff p q r * Q q j)
              = ∑ r : Fin R, ∑ p : Fin n, ∑ q : Fin n, P i p * (coeff p q r * (G r xW * H r yW)) * Q q j := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
            _ = ∑ p : Fin n, ∑ q : Fin n, P i p * (∑ r : Fin R, coeff p q r * (G r xW * H r yW)) * Q q j := by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
            _ = ∑ p : Fin n, ∑ q : Fin n, P i p * (Φ₁ E1 * Φ₂ E2 + Φ₂ E2 * Φ₁ E1) p q * Q q j := by
                  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                  rw [← hcoeff p q xW yW, hpf_entry p q]
            _ = (P * (Φ₁ E1 * Φ₂ E2 + Φ₂ E2 * Φ₁ E1) * Q) i j := by
                  rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_comm
        rw [hLHS, hanti E1 E2, Matrix.mul_apply]
        by_cases h : i = a ∧ b = c' ∧ d = j
        · rcases h with ⟨rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [Finset.sum_eq_single b]
          · simp [E1, E2, Matrix.single]
          · intro t _ ht; simp [E1, Matrix.single, ht.symm]
          · intro hm; exact absurd (Finset.mem_univ b) hm
        · simp only [h, ↓reduceIte]
          refine Finset.sum_eq_zero fun t _ => ?_
          by_cases h1 : a = i ∧ b = t
          · rcases h1 with ⟨rfl, rfl⟩
            have h2 : ¬ (c' = b ∧ d = j) := fun ⟨hcb, hdj⟩ => h ⟨rfl, hcb.symm, hdj⟩
            simp [E2, Matrix.single, h2]
          · simp [E1, Matrix.single, h1] }

/-- Private helper: connect ANY degree-3 collapse `(W₂, P')` to `f2MatSq n` via Track 23 peeling. -/
private lemma matsq_tensor_rank_of_deg3_collapse {n h c : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (W₂ : Submodule (ZMod 2) (Fin (n * n) → ZMod 2))
    (P' : MCProgram (n * n) C.mcSize)
    (hP'_deg3 : ∀ i : Fin (n * n + C.mcSize), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1))
    (hcodim_tot : n * n - finrank (ZMod 2) W₂ + degQuotDimOn P' 2 W₂ ≤ h)
    (helim : ∀ (c₀ : ZMod 2) (α : Fin (n * n + C.mcSize) → ZMod 2),
      IsDegLe 3 (fun x : Fin (n * n) → ZMod 2 => c₀ + ∑ j, α j * C.program.wireZ2 j x) →
      ∃ (c' : ZMod 2) (β : Fin (n * n + C.mcSize) → ZMod 2),
        ∀ x : W₂, c₀ + ∑ j, α j * C.program.wireZ2 j x.1 = c' + ∑ j, β j * P'.wireZ2 j x.1)
    (hextract : ∀ U : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)),
      n * n - finrank (ZMod 2) U ≤ h →
      ∃ (Φ₁ Φ₂ : Matrix (Fin c) (Fin c) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
        (P : Matrix (Fin c) (Fin n) (ZMod 2))
        (Q : Matrix (Fin n) (Fin c) (ZMod 2)),
        (∀ X, Φ₁ X ∈ U) ∧ (∀ Y, Φ₂ Y ∈ U) ∧
        (∀ X Y, P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y)) :
    f2MMTensorRank c ≤ 3150 * C.mcSize := by
  obtain ⟨W₃, hW₃_le, hW₃_codim, G, H, hspan⟩ :=
    deg3_non_erasure_one_cut_peeling P' (degQuotDimOn P' 2 W₂) W₂ rfl hP'_deg3
  have hW₃_tot : n * n - finrank (ZMod 2) W₃ ≤ h := by
    have h1 : finrank (ZMod 2) W₂ ≤ n * n := by have := Submodule.finrank_le W₂; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₃ ≤ finrank (ZMod 2) W₂ := Submodule.finrank_mono hW₃_le
    omega
  refine separable_polarForm_matsq_outputs_tensor_rank_le W₃ hW₃_tot G H ?_ hextract
  intro i j
  have hout_eq : ∀ x : Fin (n * n) → ZMod 2,
      boolToZ2 (f2MatSq n (fun k => z2ToBool (x k)) (matIdx i j)) =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun x => by
    have h1 := congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j); rw [← h1]
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
  obtain ⟨c', β, hβ_W₂⟩ := helim _ _ (f2MatSq_output_isDegLe3 C hcomp i j)
  choose wcoeff hwcoeff using hspan
  refine ⟨fun r => ∑ w : Fin (n * n + C.mcSize), β w * wcoeff w r, fun x y => ?_⟩
  have hfun_W₃ : (fun z : W₃ => boolToZ2 (f2MatSq n (fun k => z2ToBool (z.1 k)) (matIdx i j))) =
      (fun _ : W₃ => c') + (fun z : W₃ => ∑ w : Fin (n * n + C.mcSize), β w * P'.wireZ2 w z.1) := by
    funext z; rw [hout_eq z.1]; exact hβ_W₂ ⟨z.1, hW₃_le z.2⟩
  rw [hfun_W₃, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
  calc ∑ w : Fin (n * n + C.mcSize), polarForm (fun z : W₃ => β w * P'.wireZ2 w z.1) x y
      = ∑ w : Fin (n * n + C.mcSize), β w * ∑ r : Fin (3150 * C.mcSize), wcoeff w r * (G r x * H r y) :=
        Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hwcoeff w x y]
    _ = ∑ r : Fin (3150 * C.mcSize), (∑ w : Fin (n * n + C.mcSize), β w * wcoeff w r) * (G r x * H r y) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

/-- **`[FRONT B HEADLINE 1 — UNSTRUCTURED DEG-4 MATRIX SQUARING AT SHARP 5/4 n²]`:**
For EVERY `n, t₄ : ℕ` and EVERY circuit `C` computing `f2MatSq n` with `≤ t₄` arbitrary-rank
`(2, 2)` degree-4 gates:
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{\lfloor n/2 \rfloor - \lfloor\sqrt{d_2(C) + 2 t_4^2 + 3 t_4}\rfloor}\right)
  \;\le\; 3150 \cdot C.\mathrm{mcSize}. $$ -/
theorem track36_unstructured_deg4_matsq_quarter_nsq {n t₄ : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ t₄) :
    f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄)) ≤
      3150 * C.mcSize := by
  obtain ⟨W₁, P', hW₁_codim, hP'_deg3, hP'_dim, helim⟩ :=
    unstructured_deg4_collapse_to_deg3_subspace C.program h22 hcnt
  exact matsq_tensor_rank_of_deg3_collapse C hcomp W₁ P' hP'_deg3 (by omega) helim
    (fun U hU => offdiag_diagonal_extraction_beyond_nsq U hU)

/-- **`[FRONT B COMPANION — UNSTRUCTURED DEG-4 MATRIX SQUARING AT DIRECT 7/6 n²]`:** -/
theorem track36_unstructured_deg4_matsq_direct_7_6 {n t₄ : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ t₄) :
    f2MMTensorRank (n / 2 - Nat.sqrt (3 * (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄) / 2)) ≤
      3150 * C.mcSize := by
  obtain ⟨W₁, P', hW₁_codim, hP'_deg3, hP'_dim, helim⟩ :=
    unstructured_deg4_collapse_to_deg3_subspace C.program h22 hcnt
  exact matsq_tensor_rank_of_deg3_collapse C hcomp W₁ P' hP'_deg3 (by omega) helim
    (fun U hU => coupled_diagonal_extraction_beyond_nsq U hU)

/-- **`[FRONT B HEADLINE 2 — QUOTIENT-DIMENSION degQuotDim 3 ≤ t₄ MATRIX SQUARING AT 5/4 n²]`:**
Arbitrarily many `(2, 2)` degree-4 gates spanning `degQuotDim C.program 3 ≤ t₄` dimensions mod `RM(3)`! -/
theorem track36_quotient_dim_deg4_matsq_quarter_nsq {n t₄ : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hdim3 : degQuotDim C.program 3 ≤ t₄) :
    f2MMTensorRank (n / 2 - Nat.sqrt (2 * degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄)) ≤
      3150 * C.mcSize := by
  obtain ⟨W₂, P', d_diff, _, hd_le, _, hW₂_codim, hP'_deg3, hP'_dim, _, helim⟩ :=
    quotient_dim_deg4_collapse_to_deg3_subspace C.program ⊤ (isDeg3OrUnstructured22ProgramOn_top h22) hdim3
  rw [finrank_top, Module.finrank_fin_fun] at hW₂_codim
  change degQuotDimOn P' 2 W₂ ≤ degQuotDim C.program 2 - d_diff at hP'_dim
  change d_diff ≤ degQuotDim C.program 2 at hd_le
  refine matsq_tensor_rank_of_deg3_collapse C hcomp W₂ P' hP'_deg3 (by omega) ?_
    (fun U hU => offdiag_diagonal_extraction_beyond_nsq U hU)
  intro c₀ α h3
  exact helim c₀ α (isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n) → ZMod 2)) => x.1) (fun _ _ => rfl) h3)

/-- **`[FRONT B HEADLINE 3 — EXACT deg4GateCount ≤ 1 ZERO-CUT MATRIX SQUARING AT 5/4 n²]`:**
Under `IsDeg3OrUnstructured22Program`, a single lone deg-4 gate (unrestricted rank) incurs **ZERO** extra cuts! -/
theorem track36_single_deg4_matsq_zero_cut {n : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ 1) :
    f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize := by
  obtain ⟨P', _, _, hP'_deg3, hP'_dim, helim⟩ :=
    single_high_deg_gate_zero_cut_collapse C.program (isDeg3ClosedOnGoodGates_of_unstructured22 h22) hcnt
  have hP'_deg3_top : ∀ i : Fin (n * n + C.mcSize),
      IsDegLe 3 (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n) → ZMod 2)) => P'.wireZ2 i x.1) :=
    fun i => isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n) → ZMod 2)) => x.1) (fun _ _ => rfl) (hP'_deg3 i)
  refine matsq_tensor_rank_of_deg3_collapse C hcomp ⊤ P' hP'_deg3_top ?_ (fun c₀ α h3 => ?_)
    (fun U hU => offdiag_diagonal_extraction_beyond_nsq U hU)
  · rw [finrank_top, Module.finrank_fin_fun, Nat.sub_self, zero_add]; exact hP'_dim
  · exact ⟨c₀, α, fun x => helim c₀ α h3 x.1⟩

/-! ### 2.2 Subspace-Relativized Gate-Count Collapse & Track 30 `d_mix` Upgrade for Degree-4 `MM_n` -/

lemma deg4GateCountOn_top {N m : ℕ} (P : MCProgram N m) :
    deg4GateCountOn P ⊤ = deg4GateCount P := by
  classical
  unfold deg4GateCountOn deg4GateCount
  congr 1; ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h h3; exact h (isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => x.1) (fun _ _ => rfl) h3)
  · intro h h3; exact h (isDegLe_comp_add (fun x : Fin N → ZMod 2 => (⟨x, trivial⟩ : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)))) (fun _ _ => rfl) h3)

/-- Private kernel-friendly helper: completes `unstructured_deg4_collapse_to_deg3_subspace_on`
from an already-peeled `(Vstar, W₁, J, eJ, lamB, ctailB)` without exposing `let`-bound definitions. -/
private lemma unstructured_deg4_collapse_from_peeled {N m : ℕ} (P : MCProgram N m)
    (V₀ Vstar W₁ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hVstar_le : Vstar ≤ V₀) (hW₁_le_Vstar : W₁ ≤ Vstar)
    (L₁ L₂ : ∀ (g : ℕ), g < m → MCAffine (N + g))
    (hgate : ∀ (g : ℕ) (hg : g < m) (x : V₀), P.wireZ2 ⟨N + g, by omega⟩ x.1 =
      (boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
      (boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1))
    (hbranch : ∀ (g : ℕ) (hg : g < m),
      (IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + g, by omega⟩ x.1) ∧
       IsDegLe 3 (fun x : V₀ => boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
       IsDegLe 3 (fun x : V₀ => boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∨
      (IsDegLe 2 (fun x : V₀ => boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
       IsDegLe 2 (fun x : V₀ => boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)))
    (G₄ : Finset (Fin m)) (eG₄ : Fin G₄.card ↪o Fin m)
    (heG₄_mem : ∀ p, eG₄ p ∈ G₄) (heG₄_surj : ∀ b ∈ G₄, b ∈ Set.range eG₄)
    (hG₄_iff : ∀ g : Fin m, g ∈ G₄ ↔ ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + g.1, by omega⟩ x.1))
    (gateOfB : Fin (2 * G₄.card) → Fin m)
    (hgateOfB_mono : ∀ {κ₁ κ₂ : Fin (2 * G₄.card)}, κ₁ ≤ κ₂ → (gateOfB κ₁).1 ≤ (gateOfB κ₂).1)
    (opB : Fin (2 * G₄.card) → (Fin N → ZMod 2) → ZMod 2)
    (hopB_gate : ∀ κ x, opB κ x =
      if κ.1 % 2 = 0
      then boolToZ2 (L₁ (gateOfB κ).1 (gateOfB κ).isLt).const +
        ∑ j : Fin (N + (gateOfB κ).1), boolToZ2 ((L₁ (gateOfB κ).1 (gateOfB κ).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
      else boolToZ2 (L₂ (gateOfB κ).1 (gateOfB κ).isLt).const +
        ∑ j : Fin (N + (gateOfB κ).1), boolToZ2 ((L₂ (gateOfB κ).1 (gateOfB κ).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)
    (hopB_deg2 : ∀ κ, IsDegLe 2 (fun x : V₀ => opB κ x.1))
    (Bop : Fin (2 * G₄.card) → Alt2FormOn V₀)
    (hBopRaw : ∀ κ (x y : V₀), (Bop κ).bilin x y = polarForm (fun z : V₀ => opB κ z.1) x y)
    (J : Finset (Fin (2 * G₄.card))) (eJ : Fin J.card ≃ J)
    (hωJ_rk : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      2 * J.card + 2 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict (Vstar.comap V₀.subtype)).bilin)))
    (lamB : Fin (2 * G₄.card) → Fin (2 * G₄.card) → ZMod 2)
    (hlamB_supp : ∀ κ a, lamB κ a ≠ 0 → a ∈ J ∧ a ≤ κ)
    (hlamB_eq : ∀ κ, ((Bop κ).restrict (Vstar.comap V₀.subtype)).bilin =
      ∑ a ∈ J, lamB κ a • ((Bop a).restrict (Vstar.comap V₀.subtype)).bilin)
    (ctailB : Fin (2 * G₄.card) → ZMod 2)
    (hopB_W₁ : ∀ κ (x : W₁), opB κ x.1 = ctailB κ + ∑ a ∈ J, lamB κ a * opB a x.1)
    (leftIdx rightIdx : Fin G₄.card → Fin (2 * G₄.card))
    (hgl_eq : ∀ p, gateOfB (leftIdx p) = eG₄ p)
    (hgr_eq : ∀ p, gateOfB (rightIdx p) = eG₄ p)
    (hB₄_mul : ∀ p (x : V₀), opB (leftIdx p) x.1 * opB (rightIdx p) x.1 = P.wireZ2 ⟨N + (eG₄ p).1, by omega⟩ x.1) :
    ∃ (P' : MCProgram N m),
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₁ => P'.wireZ2 i x.1)) ∧
      degQuotDimOn P' 2 W₁ ≤ degQuotDimOn P 2 V₀ ∧
      (∀ i : Fin (N + m),
        (∀ x : W₁, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₁, P'.wireZ2 i x.1 = 0)) ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : V₀ => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₁, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  classical
  have hW₁_le_V₀ : W₁ ≤ V₀ := le_trans hW₁_le_Vstar hVstar_le
  let cBasis : Fin m → Fin m → ZMod 2 := fun g b => if g = b ∧ b ∈ G₄ then 1 else 0
  let δ : Fin m → (Fin N → ZMod 2) → ZMod 2 := fun g x =>
    P.wireZ2 ⟨N + g.1, by omega⟩ x + ∑ b ∈ G₄, cBasis g b * P.wireZ2 ⟨N + b.1, by omega⟩ x
  have hδ_deg3_V₀ : ∀ g : Fin m, IsDegLe 3 (fun x : V₀ => δ g x.1) := fun g => by
    by_cases hg : g ∈ G₄
    · have h0 : (fun x : V₀ => δ g x.1) = fun _ => 0 := funext fun x => by
        dsimp only [δ]; rw [Finset.sum_eq_single g]
        · simp [cBasis, hg, zmod2_add_self]
        · intro b _ hbg; simp [cBasis, hbg.symm]
        · intro hm; exact absurd hg hm
      rw [h0]; exact isDegLe_const 3 0
    · have hfn : (fun x : V₀ => δ g x.1) = fun x : V₀ => P.wireZ2 ⟨N + g.1, by omega⟩ x.1 := funext fun x => by
        dsimp only [δ]
        have hs0 : ∑ b ∈ G₄, cBasis g b * P.wireZ2 ⟨N + b.1, by omega⟩ x.1 = 0 :=
          Finset.sum_eq_zero fun b hb => by
            have hne : g ≠ b := fun heq => hg (heq ▸ hb)
            simp [cBasis, hne]
        rw [hs0, add_zero]
      rw [hfn]; by_contra hnot3; exact hg ((hG₄_iff g).mpr hnot3)
  have hHeavy_iff : ∀ g : Fin m, g ∈ (∅ : Finset (Fin m)) ↔
      ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + g.1, by omega⟩ z.1) ∧ g ∉ G₄ := fun g => by
    simp only [Finset.notMem_empty, false_iff, not_and, not_not]
    intro hnot3; exact (hG₄_iff g).mpr fun h3 =>
      hnot3 (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) h3)
  have hchron_elim := chronological_elim_heavy_and_basis P V₀ Vstar W₁ hVstar_le hW₁_le_V₀ L₁ L₂
    G₄ eG₄ heG₄_mem heG₄_surj cBasis
    (fun g b hne => by
      have hcond : g = b ∧ b ∈ G₄ := by by_contra hnc; exact hne (by simp [cBasis, hnc])
      exact ⟨hcond.2, hcond.1 ▸ le_refl b⟩)
    δ (fun _ _ => rfl) hδ_deg3_V₀ gateOfB hgateOfB_mono opB hopB_gate hopB_deg2 Bop hBopRaw J eJ hωJ_rk
    lamB hlamB_supp hlamB_eq ctailB hopB_W₁ leftIdx rightIdx hgl_eq hgr_eq hB₄_mul
    ∅ hHeavy_iff (fun g => absurd g.2 (Finset.notMem_empty _)) (fun g => absurd g.2 (Finset.notMem_empty _))
    (fun g => absurd g.2 (Finset.notMem_empty _)) (fun g => absurd g.2 (Finset.notMem_empty _))
  have hdeg3_ops : ∀ (g : ℕ) (hg : g < m),
      IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + g, by omega⟩ z.1) →
      IsDegLe 3 (fun z : Vstar => boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) ∧
      IsDegLe 3 (fun z : Vstar => boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := fun g hg _ => by
    rcases hbranch g hg with ⟨_, hu3, hv3⟩ | ⟨hu2, hv2⟩
    · exact ⟨isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) hu3,
        isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) hv3⟩
    · exact ⟨isDegLe_mono (by omega) (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) hu2),
        isDegLe_mono (by omega) (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) hv2)⟩
  obtain ⟨P', hP'_good, hP'_bad, hP'_deg3, hP'_elim⟩ :=
    build_deg3_program_from_elim_on P V₀ Vstar W₁ hVstar_le hW₁_le_Vstar L₁ L₂ hgate hdeg3_ops hchron_elim
  have hdim_le : degQuotDimOn P' 2 W₁ ≤ degQuotDimOn P 2 V₀ := by
    let resLin : (V₀ → ZMod 2) →ₗ[ZMod 2] (W₁ → ZMod 2) :=
      { toFun := fun f x => f ⟨x.1, hW₁_le_V₀ x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hmap_sub : degLeSubmodule V₀ 2 ≤ (degLeSubmodule W₁ 2).comap resLin :=
      fun f hf => isDegLe_comp_add (fun x : W₁ => (⟨x.1, hW₁_le_V₀ x.2⟩ : V₀)) (fun _ _ => rfl) hf
    let qMap := Submodule.mapQ (degLeSubmodule V₀ 2) (degLeSubmodule W₁ 2) resLin hmap_sub
    have hsp_le : Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
          Submodule.Quotient.mk (p := degLeSubmodule W₁ 2) (fun x : W₁ => P'.wireZ2 i x.1)) ≤
        (Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
          Submodule.Quotient.mk (p := degLeSubmodule V₀ 2) (fun x : V₀ => P.wireZ2 i x.1))).map qMap := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩
      by_cases h3 : IsDegLe 3 (fun z : Vstar => P.wireZ2 i z.1)
      · refine ⟨Submodule.Quotient.mk (p := degLeSubmodule V₀ 2) (fun x : V₀ => P.wireZ2 i x.1),
          Submodule.subset_span ⟨i, rfl⟩, ?_⟩
        exact congrArg (Submodule.Quotient.mk (p := degLeSubmodule W₁ 2)) (funext fun x => (hP'_good i h3 x).symm)
      · have hfn : (fun x : W₁ => P'.wireZ2 i x.1) = 0 := funext fun x => hP'_bad i h3 x
        dsimp only; rw [hfn, Submodule.Quotient.mk_zero]; exact Submodule.zero_mem _
    exact le_trans (Submodule.finrank_mono hsp_le) (Submodule.finrank_map_le qMap _)
  exact ⟨P', hP'_deg3, hdim_le,
    fun i => by by_cases h3 : IsDegLe 3 (fun z : Vstar => P.wireZ2 i z.1); · exact Or.inl (hP'_good i h3)
                · exact Or.inr (hP'_bad i h3),
    fun c₀ α h3 => hP'_elim c₀ α (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) h3)⟩

/-- **Subspace-Relativized Gate-Count Collapse Engine (`2 t₄² + 3 t₄` cuts + wire-identity/zero):**
Given ANY subspace `V₀ ≤ 𝔽₂^N` with `IsDeg3OrUnstructured22ProgramOn P V₀` and
`deg4GateCountOn P V₀ ≤ t₄`, produces `W₁ ≤ V₀` and `P' : MCProgram N m` with:
- `finrank V₀ - finrank W₁ ≤ 2 * t₄² + 3 * t₄`,
- every wire of `P'` is `IsDegLe 3` on `W₁` and equals either `P.wireZ2 i` or `0` on `W₁`,
- `degQuotDimOn P' 2 W₁ ≤ degQuotDimOn P 2 V₀`, and
- every `IsDegLe 3` affine wire combination of `P` on `V₀` equals an affine combination of `P'` on `W₁`. -/
theorem unstructured_deg4_collapse_to_deg3_subspace_on {N m t₄ : ℕ} (P : MCProgram N m)
    (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (h22 : IsDeg3OrUnstructured22ProgramOn P V₀)
    (hcnt : deg4GateCountOn P V₀ ≤ t₄) :
    ∃ (W₁ : Submodule (ZMod 2) (Fin N → ZMod 2)) (P' : MCProgram N m),
      W₁ ≤ V₀ ∧
      finrank (ZMod 2) V₀ - finrank (ZMod 2) W₁ ≤ 2 * t₄ ^ 2 + 3 * t₄ ∧
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₁ => P'.wireZ2 i x.1)) ∧
      degQuotDimOn P' 2 W₁ ≤ degQuotDimOn P 2 V₀ ∧
      (∀ i : Fin (N + m),
        (∀ x : W₁, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₁, P'.wireZ2 i x.1 = 0)) ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : V₀ => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₁, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  classical
  choose L₁ L₂ hgate hbranch using h22
  have hG₄_ex : ∃ (G₄ : Finset (Fin m)), G₄.card ≤ t₄ ∧
      ∀ g : Fin m, g ∈ G₄ ↔ ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + g.1, by omega⟩ x.1) := by
    let S := Finset.univ.filter (fun g : Fin m => ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + g.1, by omega⟩ x.1))
    refine ⟨S, ?_, fun g => by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]⟩
    have heq : S.card = deg4GateCountOn P V₀ := by
      unfold deg4GateCountOn
      exact Finset.card_bij (fun g _ => g)
        (fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩)
        (fun _ _ _ _ h => h)
        (fun g hg => ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩, rfl⟩)
    omega
  obtain ⟨G₄, hG₄_card, hG₄_iff⟩ := hG₄_ex
  have hG₄_deg2 : ∀ g ∈ G₄,
      IsDegLe 2 (fun x : V₀ => boolToZ2 (L₁ g.1 g.isLt).const + ∑ j : Fin (N + g.1), boolToZ2 ((L₁ g.1 g.isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
      IsDegLe 2 (fun x : V₀ => boolToZ2 (L₂ g.1 g.isLt).const + ∑ j : Fin (N + g.1), boolToZ2 ((L₂ g.1 g.isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) := fun g hg => by
    rcases hbranch g.1 g.isLt with ⟨h3, _, _⟩ | h2
    · exact absurd h3 ((hG₄_iff g).mp hg)
    · exact h2
  let eG₄ : Fin G₄.card ↪o Fin m := G₄.orderEmbOfFin rfl
  let gateOfB : Fin (2 * G₄.card) → Fin m := fun κ => eG₄ ⟨κ.1 / 2, by have := κ.isLt; omega⟩
  have hgateOfB_mem : ∀ κ, gateOfB κ ∈ G₄ := fun κ => G₄.orderEmbOfFin_mem rfl ⟨κ.1 / 2, by have := κ.isLt; omega⟩
  have hgateOfB_mono : ∀ {κ₁ κ₂ : Fin (2 * G₄.card)}, κ₁ ≤ κ₂ → (gateOfB κ₁).1 ≤ (gateOfB κ₂).1 := fun hle =>
    eG₄.monotone (show (⟨_ / 2, _⟩ : Fin G₄.card) ≤ ⟨_ / 2, _⟩ from Nat.div_le_div_right hle)
  let opB : Fin (2 * G₄.card) → (Fin N → ZMod 2) → ZMod 2 := fun κ x =>
    if κ.1 % 2 = 0
    then boolToZ2 (L₁ (gateOfB κ).1 (gateOfB κ).isLt).const + ∑ j : Fin (N + (gateOfB κ).1), boolToZ2 ((L₁ (gateOfB κ).1 (gateOfB κ).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
    else boolToZ2 (L₂ (gateOfB κ).1 (gateOfB κ).isLt).const + ∑ j : Fin (N + (gateOfB κ).1), boolToZ2 ((L₂ (gateOfB κ).1 (gateOfB κ).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  have hopB_deg2 : ∀ κ, IsDegLe 2 (fun x : V₀ => opB κ x.1) := fun κ => by
    by_cases h0 : κ.1 % 2 = 0
    · have hfn : (fun x : V₀ => opB κ x.1) =
          (fun x : V₀ => boolToZ2 (L₁ (gateOfB κ).1 (gateOfB κ).isLt).const +
            ∑ j : Fin (N + (gateOfB κ).1), boolToZ2 ((L₁ (gateOfB κ).1 (gateOfB κ).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) :=
        funext fun x => by dsimp only [opB]; simp only [h0, ↓reduceIte]
      rw [hfn]; exact (hG₄_deg2 (gateOfB κ) (hgateOfB_mem κ)).1
    · have hfn : (fun x : V₀ => opB κ x.1) =
          (fun x : V₀ => boolToZ2 (L₂ (gateOfB κ).1 (gateOfB κ).isLt).const +
            ∑ j : Fin (N + (gateOfB κ).1), boolToZ2 ((L₂ (gateOfB κ).1 (gateOfB κ).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) :=
        funext fun x => by dsimp only [opB]; simp only [h0, ↓reduceIte]
      rw [hfn]; exact (hG₄_deg2 (gateOfB κ) (hgateOfB_mem κ)).2
  have hBop_ex : ∃ (Bop : Fin (2 * G₄.card) → Alt2FormOn V₀),
      ∀ κ (x y : V₀), (Bop κ).bilin x y = polarForm (fun z : V₀ => opB κ z.1) x y := by
    choose BopRaw hBopRaw using fun κ => polarForm_bilinear (hopB_deg2 κ)
    exact ⟨fun κ => ⟨BopRaw κ, fun x => by rw [hBopRaw κ x x, polarForm_self]⟩, hBopRaw⟩
  obtain ⟨Bop, hBopRaw⟩ := hBop_ex
  obtain ⟨Vsub, Vstar, J, eJ, lamB, LtailB, ctailB, s₀, hs₀_le_k, hVstar_le, hVstar_dim, hVsub_eq_comap,
    hVstar_codim0, hVsub_mem, hωJ_rk0, hlamB_supp, hlamB_eq0, htailB⟩ :=
    peel_alt2_ops_on_subspace V₀ opB Bop hBopRaw 1 0
  let K_B : Submodule (ZMod 2) Vsub := ⨅ κ : Fin (2 * G₄.card), LinearMap.ker (LtailB κ)
  let W₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := (K_B.map Vsub.subtype).map V₀.subtype
  have hW₁_le_Vstar : W₁ ≤ Vstar := by rintro _ ⟨_, ⟨z, _, rfl⟩, rfl⟩; exact hVsub_mem z
  have hW₁_codim : finrank (ZMod 2) V₀ - finrank (ZMod 2) W₁ ≤ 2 * t₄ ^ 2 + 3 * t₄ := by
    let eVS : Vsub ≃ₗ[ZMod 2] Vstar :=
      { toFun := fun z => ⟨z.1.1, hVsub_mem z⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun z => ⟨⟨z.1, hVstar_le z.2⟩, hVsub_eq_comap ▸ z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eVsub := eVS.trans (Module.finBasis (ZMod 2) Vstar).equivFun
    let Φ : (Fin (finrank (ZMod 2) Vstar) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * G₄.card) → ZMod 2) :=
      { toFun := fun v κ => LtailB κ (eVsub.symm v)
        map_add' := fun x y => funext fun κ => by rw [map_add, map_add]; rfl
        map_smul' := fun c x => funext fun κ => by rw [map_smul, map_smul]; rfl }
    have hker_le : (LinearMap.ker Φ).map eVsub.symm.toLinearMap ≤ K_B := by
      rintro _ ⟨v, hv, rfl⟩; dsimp only [K_B]; rw [Submodule.mem_iInf]; intro κ; exact congrFun hv κ
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [Module.finrank_fin_fun] at hrn
    have hrg : finrank (ZMod 2) (LinearMap.range Φ) ≤ 2 * G₄.card := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range Φ)
    have hmono := Submodule.finrank_mono hker_le
    rw [eVsub.symm.finrank_map_eq] at hmono
    have hW₁_dim : finrank (ZMod 2) W₁ = finrank (ZMod 2) K_B := by
      dsimp only [W₁]; rw [Submodule.finrank_map_subtype_eq V₀, Submodule.finrank_map_subtype_eq Vsub]
    have h1 := Submodule.finrank_mono hVstar_le
    have h2 : finrank (ZMod 2) K_B ≤ finrank (ZMod 2) Vstar := by rw [hVstar_dim]; exact Submodule.finrank_le K_B
    have hquad : s₀ * (s₀ + 1) / 2 ≤ 2 * t₄ ^ 2 + t₄ := by
      have hmul : s₀ * (s₀ + 1) ≤ (2 * t₄) * (2 * t₄ + 1) :=
        Nat.mul_le_mul (by omega) (show s₀ + 1 ≤ 2 * t₄ + 1 by omega)
      have hring : (2 * t₄) * (2 * t₄ + 1) = 2 * (2 * t₄ ^ 2 + t₄) := by ring
      omega
    rw [one_mul, zero_mul, add_zero] at hVstar_codim0
    rw [hW₁_dim]; omega
  have hωJ_rk : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      2 * J.card + 2 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict (Vstar.comap V₀.subtype)).bilin)) := fun c hc => by
    rw [hVsub_eq_comap]; have := hωJ_rk0 c hc; omega
  have hopB_W₁ : ∀ κ (x : W₁), opB κ x.1 = ctailB κ + ∑ a ∈ J, lamB κ a * opB a x.1 := fun κ x => by
    rcases x.2 with ⟨x₀, ⟨z, hz_K, hzx₀⟩, hx₀x⟩
    have hzx : z.1.1 = x.1 := by change V₀.subtype (Vsub.subtype z) = x.1; rw [hzx₀, hx₀x]
    have hKz : LtailB κ z = 0 := by
      have h : z ∈ (⨅ κ' : Fin (2 * G₄.card), LinearMap.ker (LtailB κ')) := hz_K
      rw [Submodule.mem_iInf] at h; exact h κ
    rw [← hzx, htailB κ z, hKz, zero_add]
  let leftIdx : Fin G₄.card → Fin (2 * G₄.card) := fun p => ⟨2 * p.1, by have := p.isLt; omega⟩
  let rightIdx : Fin G₄.card → Fin (2 * G₄.card) := fun p => ⟨2 * p.1 + 1, by have := p.isLt; omega⟩
  have hgl_eq : ∀ p : Fin G₄.card, gateOfB (leftIdx p) = eG₄ p := fun p =>
    congrArg eG₄ (Fin.ext (by dsimp only [leftIdx]; omega))
  have hgr_eq : ∀ p : Fin G₄.card, gateOfB (rightIdx p) = eG₄ p := fun p =>
    congrArg eG₄ (Fin.ext (by dsimp only [rightIdx]; omega))
  have hB₄_mul : ∀ p (x : V₀), opB (leftIdx p) x.1 * opB (rightIdx p) x.1 = P.wireZ2 ⟨N + (eG₄ p).1, by omega⟩ x.1 := fun p x => by
    have h1 : (leftIdx p).1 % 2 = 0 := by dsimp only [leftIdx]; omega
    have h2 : (rightIdx p).1 % 2 ≠ 0 := by dsimp only [rightIdx]; omega
    have hL : ∀ g₁ g₂ : Fin m, g₁ = g₂ →
        (boolToZ2 (L₁ g₁.1 g₁.isLt).const + ∑ j : Fin (N + g₁.1), boolToZ2 ((L₁ g₁.1 g₁.isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) =
        (boolToZ2 (L₁ g₂.1 g₂.isLt).const + ∑ j : Fin (N + g₂.1), boolToZ2 ((L₁ g₂.1 g₂.isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) := by
      rintro _ _ rfl; rfl
    have hR : ∀ g₁ g₂ : Fin m, g₁ = g₂ →
        (boolToZ2 (L₂ g₁.1 g₁.isLt).const + ∑ j : Fin (N + g₁.1), boolToZ2 ((L₂ g₁.1 g₁.isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) =
        (boolToZ2 (L₂ g₂.1 g₂.isLt).const + ∑ j : Fin (N + g₂.1), boolToZ2 ((L₂ g₂.1 g₂.isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) := by
      rintro _ _ rfl; rfl
    dsimp only [opB]; simp only [h1, h2, ↓reduceIte]
    rw [hL _ _ (hgl_eq p), hR _ _ (hgr_eq p), ← hgate (eG₄ p).1 (eG₄ p).isLt x]
  obtain ⟨P', hP'_deg3, hdim_le, hP'_eq0, hP'_elim⟩ :=
    unstructured_deg4_collapse_from_peeled P V₀ Vstar W₁ hVstar_le hW₁_le_Vstar L₁ L₂ hgate hbranch
      G₄ eG₄ (fun p => G₄.orderEmbOfFin_mem rfl p)
      (fun b hb => by rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin G₄ rfl] at hb; exact hb)
      hG₄_iff gateOfB hgateOfB_mono opB (fun _ _ => rfl) hopB_deg2 Bop hBopRaw J eJ hωJ_rk
      lamB hlamB_supp (fun κ => by rw [hVsub_eq_comap]; exact hlamB_eq0 κ) ctailB hopB_W₁
      leftIdx rightIdx hgl_eq hgr_eq hB₄_mul
  exact ⟨W₁, P', le_trans hW₁_le_Vstar hVstar_le, hW₁_codim, hP'_deg3, hdim_le, hP'_eq0, hP'_elim⟩

/-- Shared monotonicity of quotient span dimensions under wire-identity/zero replacement on `W ≤ V`. -/
private lemma quotSpanDim_le_of_eq_or_zero {N m : ℕ} (P P' : MCProgram N m)
    {W V : Submodule (ZMod 2) (Fin N → ZMod 2)} (hle : W ≤ V)
    (QV : Submodule (ZMod 2) (V → ZMod 2)) (QW : Submodule (ZMod 2) (W → ZMod 2))
    (hres : ∀ f ∈ QV, (fun x : W => f ⟨x.1, hle x.2⟩) ∈ QW)
    (heq0 : ∀ i : Fin (N + m), (∀ x : W, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W, P'.wireZ2 i x.1 = 0)) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) => Submodule.Quotient.mk (p := QW) (fun x : W => P'.wireZ2 i x.1))) ≤
    finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) => Submodule.Quotient.mk (p := QV) (fun x : V => P.wireZ2 i x.1))) := by
  let resLin : (V → ZMod 2) →ₗ[ZMod 2] (W → ZMod 2) := ⟨⟨fun f x => f ⟨x.1, hle x.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let qMap := Submodule.mapQ QV QW resLin fun f hf => hres f hf
  refine le_trans (Submodule.finrank_mono (Submodule.span_le.mpr ?_)) (Submodule.finrank_map_le qMap _)
  rintro _ ⟨i, rfl⟩
  rcases heq0 i with hEq | h0
  · exact ⟨Submodule.Quotient.mk (p := QV) (fun x : V => P.wireZ2 i x.1), Submodule.subset_span ⟨i, rfl⟩,
      congrArg (Submodule.Quotient.mk (p := QW)) (funext fun x => (hEq x).symm)⟩
  · have hfn : (fun x : W => P'.wireZ2 i x.1) = 0 := funext h0
    dsimp only; rw [hfn, Submodule.Quotient.mk_zero]; exact Submodule.zero_mem _

private lemma mixedCubicSpanDimOnB_le_of_eq_or_zero {n m : ℕ} (P P' : MCProgram (n * n + n * n) m)
    {W V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)} (hle : W ≤ V)
    (heq0 : ∀ i : Fin (n * n + n * n + m), (∀ x : W, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W, P'.wireZ2 i x.1 = 0)) :
    mixedCubicSpanDimOnB P' W ≤ mixedCubicSpanDimOnB P V :=
  quotSpanDim_le_of_eq_or_zero P P' hle (deg2PureBSubmodule V) (deg2PureBSubmodule W) (fun f hf => by
    rcases Submodule.mem_sup.mp hf with ⟨q, hq, hB, ⟨h, hh⟩, rfl⟩
    exact Submodule.add_mem _ (Submodule.mem_sup_left (isDegLe_comp_add (fun x : W => (⟨x.1, hle x.2⟩ : V)) (fun _ _ => rfl) hq))
      (Submodule.mem_sup_right ⟨h, fun x => hh ⟨x.1, hle x.2⟩⟩)) heq0

private lemma mixedCubicSpanDimOnA_le_of_eq_or_zero {n m : ℕ} (P P' : MCProgram (n * n + n * n) m)
    {W V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)} (hle : W ≤ V)
    (heq0 : ∀ i : Fin (n * n + n * n + m), (∀ x : W, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W, P'.wireZ2 i x.1 = 0)) :
    mixedCubicSpanDimOnA P' W ≤ mixedCubicSpanDimOnA P V :=
  quotSpanDim_le_of_eq_or_zero P P' hle (deg2PureASubmodule V) (deg2PureASubmodule W) (fun f hf => by
    rcases Submodule.mem_sup.mp hf with ⟨q, hq, hA, ⟨h, hh⟩, rfl⟩
    exact Submodule.add_mem _ (Submodule.mem_sup_left (isDegLe_comp_add (fun x : W => (⟨x.1, hle x.2⟩ : V)) (fun _ _ => rfl) hq))
      (Submodule.mem_sup_right ⟨h, fun x => hh ⟨x.1, hle x.2⟩⟩)) heq0

/-- Unified output-only cross-polar tensor-rank extraction for both `B`-anchored and `A`-anchored
coupled embeddings of `MM_c` inside a subspace `W ≤ 𝔽₂^{2n²}`. -/
private lemma mm_tensor_rank_of_output_cross_polar {n c R : ℕ}
    (W : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (ΦA ΦB : Matrix (Fin c) (Fin c) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (P : Matrix (Fin c) (Fin n) (ZMod 2)) (Q : Matrix (Fin n) (Fin c) (ZMod 2))
    (hEx : ∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y)
    (p₁ p₂ : Matrix (Fin c) (Fin c) (ZMod 2) → W)
    (hpf_entry : ∀ (u t : Fin n) X Y,
      polarForm (fun z : W => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) u t)
        (p₁ X) (p₂ Y) = (ΦA X * ΦB Y) u t)
    (G H : Fin R → Matrix (Fin c) (Fin c) (ZMod 2) → ZMod 2)
    (hout_pf : ∀ i j : Fin n, ∃ coeff : Fin R → ZMod 2,
      ∀ X Y, polarForm (fun z : W => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) i j)
        (p₁ X) (p₂ Y) = ∑ r : Fin R, coeff r * (G r X * H r Y)) :
    f2MMTensorRank c ≤ R := by
  classical
  choose outCoeff hout using hout_pf
  exact mmRectTensorRank_le_of_decomp
    { U := fun r a b => G r (Matrix.single a b 1)
      V := fun r c' d => H r (Matrix.single c' d 1)
      W := fun r i j => ∑ u : Fin n, ∑ t : Fin n, P i u * outCoeff u t r * Q t j
      spec := fun i j a b c' d => by
        let X : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.single a b 1
        let Y : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.single c' d 1
        have hLHS : ∑ r : Fin R, G r X * H r Y *
              (∑ u : Fin n, ∑ t : Fin n, P i u * outCoeff u t r * Q t j) =
            (P * (ΦA X * ΦB Y) * Q) i j := by
          calc ∑ r : Fin R, G r X * H r Y * (∑ u : Fin n, ∑ t : Fin n, P i u * outCoeff u t r * Q t j)
              = ∑ u : Fin n, ∑ t : Fin n, P i u * (∑ r : Fin R, outCoeff u t r * (G r X * H r Y)) * Q t j := by
                  simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => by ring
            _ = ∑ u : Fin n, ∑ t : Fin n, P i u * (ΦA X * ΦB Y) u t * Q t j := by
                  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
                  rw [← hout u t X Y, hpf_entry u t X Y]
            _ = (P * (ΦA X * ΦB Y) * Q) i j := by
                  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
        rw [hLHS, hEx X Y, Matrix.mul_apply]
        by_cases hcond : i = a ∧ b = c' ∧ d = j
        · rcases hcond with ⟨rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [Finset.sum_eq_single b]
          · simp [X, Y, Matrix.single]
          · intro r _ hrb; simp [X, Y, Matrix.single, hrb.symm]
          · intro hm; exact absurd (Finset.mem_univ b) hm
        · simp only [hcond, ↓reduceIte]
          refine Finset.sum_eq_zero fun r _ => ?_
          simp only [X, Y, Matrix.single, Matrix.of_apply]
          by_cases h1 : a = i ∧ b = r
          · by_cases h2 : c' = r ∧ d = j
            · exact absurd ⟨h1.1.symm, h1.2.trans h2.1.symm, h2.2⟩ hcond
            · simp [h2]
          · simp [h1] }

/-- Private helper: connect ANY wire-identity/zero degree-3 collapse `(W₂, P')` to Track 30's
two-sided `d_mix = min(d_B, d_A)` bound `f2MMTensorRank (n - √(d_mix + codim_W₂)) ≤ 3150 * mcSize`! -/
private lemma mm_tensor_rank_of_deg3_collapse_dmix {n h_extra : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (W₂ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) (P' : MCProgram (n * n + n * n) C.mcSize)
    (hW₂_codim : (n * n + n * n) - finrank (ZMod 2) W₂ ≤ h_extra)
    (hP'_deg3 : ∀ i : Fin (n * n + n * n + C.mcSize), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1))
    (hP'_eq0 : ∀ i : Fin (n * n + n * n + C.mcSize),
      (∀ x : W₂, P'.wireZ2 i x.1 = C.program.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0))
    (helim : ∀ (c₀ : ZMod 2) (α : Fin (n * n + n * n + C.mcSize) → ZMod 2),
      IsDegLe 3 (fun x : Fin (n * n + n * n) → ZMod 2 => c₀ + ∑ j, α j * C.program.wireZ2 j x) →
      ∃ (c' : ZMod 2) (β : Fin (n * n + n * n + C.mcSize) → ZMod 2),
        ∀ x : W₂, c₀ + ∑ j, α j * C.program.wireZ2 j x.1 = c' + ∑ j, β j * P'.wireZ2 j x.1) :
    f2MMTensorRank (n - Nat.sqrt (d_mix C.program + h_extra)) ≤ 3150 * C.mcSize := by
  let N := n * n + n * n
  have hdeg3_gate : ∀ g : Fin C.mcSize, ∃ L₁ L₂ : MCAffine (N + g.1),
      (∀ x : W₂, P'.wireZ2 ⟨N + g.1, by omega⟩ x.1 =
        (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P'.wireZ2 ⟨j.1, by omega⟩ x.1) *
        (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P'.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      IsDegLe 3 (fun x : W₂ => P'.wireZ2 ⟨N + g.1, by omega⟩ x.1) ∧
      IsDegLe 3 (fun x : W₂ => boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P'.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
      IsDegLe 3 (fun x : W₂ => boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P'.wireZ2 ⟨j.1, by omega⟩ x.1) := fun g => by
    obtain ⟨L₁, L₂, hgate⟩ := mcProgram_gate_wire_eq_mul P' g.1 g.isLt
    exact ⟨L₁, L₂, fun x => hgate x.1, hP'_deg3 ⟨N + g.1, by omega⟩,
      isDegLe_add (isDegLe_const 3 _) (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hP'_deg3 ⟨j.1, by omega⟩)),
      isDegLe_add (isDegLe_const 3 _) (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hP'_deg3 ⟨j.1, by omega⟩))⟩
  have hout_eq : ∀ (i j : Fin n) (x : Fin N → ZMod 2),
      (((packMatPair n).symm x).1 * ((packMatPair n).symm x).2) i j =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (N + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun i j x => by
    have h1 := boolToZ2_f2MM_packMatPair ((packMatPair n).symm x).1 ((packMatPair n).symm x).2 i j
    rw [LinearEquiv.apply_symm_apply] at h1; rw [← h1]
    have h2 := congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j); rw [← h2]
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]; rfl
  have hWmat_dim : ∀ W₃ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2),
      finrank (ZMod 2) (W₃.comap (packMatPair n).toLinearMap) = finrank (ZMod 2) W₃ := fun W₃ => by
    have heq : (W₃.comap (packMatPair n).toLinearMap).map (packMatPair n).toLinearMap = W₃ := by
      ext z; simp only [Submodule.mem_map, Submodule.mem_comap]
      exact ⟨fun ⟨p, hp, hpz⟩ => hpz ▸ hp, fun hz => ⟨(packMatPair n).symm z, by simpa using hz, by simp⟩⟩
    conv_rhs => rw [← heq]
    rw [(packMatPair n).finrank_map_eq]
  have hout_lift : ∀ {c : ℕ} (W₃ : Submodule (ZMod 2) (Fin N → ZMod 2)) (_ : W₃ ≤ W₂)
      (p₁ p₂ : Matrix (Fin c) (Fin c) (ZMod 2) → W₃)
      (G H : Fin (3150 * C.mcSize) → Matrix (Fin c) (Fin c) (ZMod 2) → ZMod 2),
      (∀ w : Fin (N + C.mcSize), ∃ coeff : Fin (3150 * C.mcSize) → ZMod 2,
        ∀ X Y, polarForm (fun z : W₃ => P'.wireZ2 w z.1) (p₁ X) (p₂ Y) = ∑ r, coeff r * (G r X * H r Y)) →
      ∀ i j : Fin n, ∃ coeff : Fin (3150 * C.mcSize) → ZMod 2,
        ∀ X Y, polarForm (fun z : W₃ => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) i j) (p₁ X) (p₂ Y) =
          ∑ r, coeff r * (G r X * H r Y) := fun W₃ hle p₁ p₂ G H hsp i j => by
    obtain ⟨c', β, hβ_W₂⟩ := helim _ _ (f2MM_output_isDegLe3 C hcomp i j)
    choose wcoeff hwcoeff using hsp
    refine ⟨fun r => ∑ w : Fin (N + C.mcSize), β w * wcoeff w r, fun X Y => ?_⟩
    have hfun : (fun z : W₃ => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) i j) =
        (fun _ : W₃ => c') + (fun z : W₃ => ∑ w : Fin (N + C.mcSize), β w * P'.wireZ2 w z.1) :=
      funext fun z => by rw [hout_eq i j z.1]; exact hβ_W₂ ⟨z.1, hle z.2⟩
    rw [hfun, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
    calc ∑ w : Fin (N + C.mcSize), polarForm (fun z : W₃ => β w * P'.wireZ2 w z.1) (p₁ X) (p₂ Y)
        = ∑ w : Fin (N + C.mcSize), β w * ∑ r, wcoeff w r * (G r X * H r Y) :=
          Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hwcoeff w X Y]
      _ = _ := by simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
  have hN_eq : N = n * n + n * n := rfl
  have hW₂_le_N : finrank (ZMod 2) W₂ ≤ N := by have := Submodule.finrank_le W₂; rwa [Module.finrank_fin_fun] at this
  unfold d_mix
  rcases le_total (mixedCubicSpanDimB C.program) (mixedCubicSpanDimA C.program) with hle | hle
  · rw [min_eq_left hle]
    obtain ⟨W₃, hW₃_le, hW₃_codim, hsplit⟩ :=
      deg3_pureB_coset_dickson_peeling P' (mixedCubicSpanDimOnB P' W₂) W₂ rfl (fun g => Or.inr (Or.inr (hdeg3_gate g)))
    have hdimB_le : mixedCubicSpanDimOnB P' W₂ ≤ mixedCubicSpanDimB C.program :=
      mixedCubicSpanDimOnB_le_of_eq_or_zero C.program P' le_top hP'_eq0
    have hW₃_le_W₂ := Submodule.finrank_mono hW₃_le
    let Wmat := W₃.comap (packMatPair n).toLinearMap
    have hcodim_mat : n * n + n * n - finrank (ZMod 2) Wmat ≤ mixedCubicSpanDimB C.program + h_extra := by rw [hWmat_dim W₃]; omega
    obtain ⟨ΦA, ΦB, Λ_ex, P, Q, hMem, hEx⟩ := polarized_sharp_square_extraction Wmat hcodim_mat
    obtain ⟨W_A, W_B, Λ_rn, hsum_rn, hWA_iff, hWB_iff, hΛ_rn⟩ := polarized_rank_nullity_split_canonical Wmat
    rw [hWmat_dim W₃] at hsum_rn
    have hWA_mem : ∀ A ∈ W_A, packMatPair n (A, 0) ∈ W₃ := fun A hA => (hWA_iff A).mp hA
    have hWB_mem : ∀ B ∈ W_B, packMatPair n (Λ_rn B, B) ∈ W₃ := fun B hB => hΛ_rn B hB
    obtain ⟨G, H, hspan⟩ := hsplit W_A W_B Λ_rn hsum_rn hWA_mem hWB_mem
    have hΦA_in : ∀ X, ΦA X ∈ W_A := fun X => (hWA_iff (ΦA X)).mpr (by simpa [map_zero] using hMem X 0)
    have hΦB_in : ∀ Y, ΦB Y ∈ W_B := fun Y => (hWB_iff (ΦB Y)).mpr ⟨Λ_ex (ΦB Y), by simpa [map_zero] using hMem 0 Y⟩
    let p₁ : Matrix (Fin _) (Fin _) (ZMod 2) → W₃ := fun X => ⟨packMatPair n (ΦA X, 0), hWA_mem _ (hΦA_in X)⟩
    let p₂ : Matrix (Fin _) (Fin _) (ZMod 2) → W₃ := fun Y => ⟨packMatPair n (Λ_rn (ΦB Y), ΦB Y), hWB_mem _ (hΦB_in Y)⟩
    refine mm_tensor_rank_of_output_cross_polar W₃ ΦA ΦB P Q hEx p₁ p₂ (fun u t X Y => ?_)
      (fun r X => G r ⟨ΦA X, hΦA_in X⟩) (fun r Y => H r ⟨ΦB Y, hΦB_in Y⟩)
      (hout_lift W₃ hW₃_le p₁ p₂ _ _ fun w => by obtain ⟨c, hc⟩ := hspan w; exact ⟨c, fun X Y => hc ⟨ΦA X, hΦA_in X⟩ ⟨ΦB Y, hΦB_in Y⟩⟩)
    have hadd : (p₁ X + p₂ Y).1 = packMatPair n (ΦA X + Λ_rn (ΦB Y), ΦB Y) := by
      change packMatPair n (ΦA X, 0) + packMatPair n (Λ_rn (ΦB Y), ΦB Y) = _; rw [← map_add]; simp
    have h0 : ((0 : W₃).1) = packMatPair n (0, 0) := (map_zero _).symm
    dsimp only [polarForm, p₁, p₂]; rw [hadd, h0]
    simp only [LinearEquiv.symm_apply_apply, Matrix.add_mul, Matrix.mul_zero, Matrix.add_apply, Matrix.zero_apply, add_zero]
    rw [add_assoc, zmod2_add_self, add_zero]
  · rw [min_eq_right hle]
    obtain ⟨W₃, hW₃_le, hW₃_codim, hsplit⟩ :=
      deg3_pureA_coset_dickson_peeling P' (mixedCubicSpanDimOnA P' W₂) W₂ rfl (fun g => Or.inr (Or.inr (hdeg3_gate g)))
    have hdimA_le : mixedCubicSpanDimOnA P' W₂ ≤ mixedCubicSpanDimA C.program :=
      mixedCubicSpanDimOnA_le_of_eq_or_zero C.program P' le_top hP'_eq0
    have hW₃_le_W₂ := Submodule.finrank_mono hW₃_le
    let Wmat := W₃.comap (packMatPair n).toLinearMap
    have hcodim_mat : n * n + n * n - finrank (ZMod 2) Wmat ≤ mixedCubicSpanDimA C.program + h_extra := by rw [hWmat_dim W₃]; omega
    obtain ⟨ΦA, ΦB, Λ_ex', P, Q, hMemA, hMemB, hEx⟩ := polarized_sharp_square_extraction_A Wmat hcodim_mat
    obtain ⟨W_A', W_B', Λ_rn', hsum_rn, hWA_iff, hWB_iff, hΛ_rn'⟩ := polarized_rank_nullity_split_canonical_A Wmat
    rw [hWmat_dim W₃] at hsum_rn
    have hWA_mem : ∀ A ∈ W_A', packMatPair n (A, Λ_rn' A) ∈ W₃ := fun A hA => hΛ_rn' A hA
    have hWB_mem : ∀ B ∈ W_B', packMatPair n (0, B) ∈ W₃ := fun B hB => (hWB_iff B).mp hB
    obtain ⟨G, H, hspan⟩ := hsplit W_A' W_B' Λ_rn' hsum_rn hWA_mem hWB_mem
    have hΦA_in : ∀ X, ΦA X ∈ W_A' := fun X => (hWA_iff (ΦA X)).mpr ⟨Λ_ex' (ΦA X), hMemA X⟩
    have hΦB_in : ∀ Y, ΦB Y ∈ W_B' := fun Y => (hWB_iff (ΦB Y)).mpr (hMemB Y)
    let p₁ : Matrix (Fin _) (Fin _) (ZMod 2) → W₃ := fun X => ⟨packMatPair n (ΦA X, Λ_rn' (ΦA X)), hWA_mem _ (hΦA_in X)⟩
    let p₂ : Matrix (Fin _) (Fin _) (ZMod 2) → W₃ := fun Y => ⟨packMatPair n (0, ΦB Y), hWB_mem _ (hΦB_in Y)⟩
    refine mm_tensor_rank_of_output_cross_polar W₃ ΦA ΦB P Q hEx p₁ p₂ (fun u t X Y => ?_)
      (fun r X => G r ⟨ΦA X, hΦA_in X⟩) (fun r Y => H r ⟨ΦB Y, hΦB_in Y⟩)
      (hout_lift W₃ hW₃_le p₁ p₂ _ _ fun w => by obtain ⟨c, hc⟩ := hspan w; exact ⟨c, fun X Y => hc ⟨ΦA X, hΦA_in X⟩ ⟨ΦB Y, hΦB_in Y⟩⟩)
    have hadd : (p₁ X + p₂ Y).1 = packMatPair n (ΦA X, Λ_rn' (ΦA X) + ΦB Y) := by
      change packMatPair n (ΦA X, Λ_rn' (ΦA X)) + packMatPair n (0, ΦB Y) = _; rw [← map_add]; simp
    have h0 : ((0 : W₃).1) = packMatPair n (0, 0) := (map_zero _).symm
    dsimp only [polarForm, p₁, p₂]; rw [hadd, h0]
    simp only [LinearEquiv.symm_apply_apply, Matrix.mul_add, Matrix.mul_zero, Matrix.zero_mul, Matrix.add_apply, Matrix.zero_apply, add_zero]
    calc (ΦA X * Λ_rn' (ΦA X)) u t + (ΦA X * ΦB Y) u t + (ΦA X * Λ_rn' (ΦA X)) u t
        = (ΦA X * ΦB Y) u t + ((ΦA X * Λ_rn' (ΦA X)) u t + (ΦA X * Λ_rn' (ΦA X)) u t) := by ring
      _ = (ΦA X * ΦB Y) u t := by rw [zmod2_add_self, add_zero]

/-- **`[FRONT B HEADLINE 4 — TRACK 30 d_mix UPGRADE FOR UNSTRUCTURED (2, 2) DEGREE-4 MM_n]`:**
Strictly sharpens Track 35's `track35_unstructured_deg4_mm_peeling_tight` from `cubicSpanDim`
down to Track 30's two-sided `d_mix = min(d_B, d_A)`:
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_{\mathrm{mix}}(C) + 2 t_4^2 + 3 t_4}\rfloor}\right)
  \;\le\; 3150 \cdot C.\mathrm{mcSize}. $$ -/
theorem track36_unstructured_deg4_dmix_mm {n t₄ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ t₄) :
    f2MMTensorRank (n - Nat.sqrt (d_mix C.program + 2 * t₄ ^ 2 + 3 * t₄)) ≤ 3150 * C.mcSize := by
  have hcnt_top : deg4GateCountOn C.program ⊤ ≤ t₄ := by rw [deg4GateCountOn_top]; exact hcnt
  obtain ⟨W₁, P', _, hW₁_codim, hP'_deg3, _, hP'_eq0, helim⟩ :=
    unstructured_deg4_collapse_to_deg3_subspace_on C.program ⊤ (isDeg3OrUnstructured22ProgramOn_top h22) hcnt_top
  rw [finrank_top, Module.finrank_fin_fun] at hW₁_codim
  have hbound : d_mix C.program + 2 * t₄ ^ 2 + 3 * t₄ = d_mix C.program + (2 * t₄ ^ 2 + 3 * t₄) := by ring
  rw [hbound]
  refine mm_tensor_rank_of_deg3_collapse_dmix C hcomp W₁ P' hW₁_codim hP'_deg3 hP'_eq0 ?_
  intro c₀ α h3
  exact helim c₀ α (isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => x.1) (fun _ _ => rfl) h3)

/-- **`[FRONT B HEADLINE 5 — TRACK 30 d_mix UPGRADE FOR QUOTIENT-DIMENSION QUAD-SHIFTED DEG-4 MM_n]`:**
For arbitrarily many `(2, 2)` degree-4 gates spanning `degQuotDim 3 ≤ t₄` with quadratic shifts:
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_{\mathrm{mix}}(C) + 4 t_4^2 + 8 t_4}\rfloor}\right)
  \;\le\; 3150 \cdot C.\mathrm{mcSize}. $$ -/
theorem track36_quotient_dim_deg4_quad_shifted_dmix_mm {n t₄ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hdim3 : degQuotDim C.program 3 ≤ t₄)
    (hqs : IsQuadShiftedQuarticQuotientOn C.program ⊤) :
    f2MMTensorRank (n - Nat.sqrt (d_mix C.program + 4 * t₄ ^ 2 + 8 * t₄)) ≤ 3150 * C.mcSize := by
  obtain ⟨W₂, P', d_diff, _, _, hqs0, hW₂_codim, hP'_deg3, _, hP'_eq0, helim⟩ :=
    quotient_dim_deg4_collapse_to_deg3_subspace C.program ⊤ (isDeg3OrUnstructured22ProgramOn_top h22) hdim3
  have hd0 : d_diff = 0 := hqs0 hqs
  rw [hd0, mul_zero, add_zero, finrank_top, Module.finrank_fin_fun] at hW₂_codim
  have hbound : d_mix C.program + 4 * t₄ ^ 2 + 8 * t₄ = d_mix C.program + (4 * t₄ ^ 2 + 8 * t₄) := by ring
  rw [hbound]
  refine mm_tensor_rank_of_deg3_collapse_dmix C hcomp W₂ P' hW₂_codim hP'_deg3 hP'_eq0 ?_
  intro c₀ α h3
  exact helim c₀ α (isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => x.1) (fun _ _ => rfl) h3)

/-! ### 2.3 Track 30 `Pure_B`/`Pure_A` + Track 23 Unbounded-Degree `(1, 3)+` Affine-Stepped (`ZERO` Extra Cuts!) -/

/-- Any bilinear form `B : U →ₗ V →ₗ 𝔽₂` vanishing on `ker ℓU × ker ℓV` has separable rank `≤ 2`. -/
lemma bilinear_vanish_codim1_rank_le_two {U V : Type*}
    [AddCommGroup U] [Module (ZMod 2) U] [AddCommGroup V] [Module (ZMod 2) V]
    (B : U →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
    (ℓU : U →ₗ[ZMod 2] ZMod 2) (ℓV : V →ₗ[ZMod 2] ZMod 2)
    (hvan : ∀ u v, ℓU u = 0 → ℓV v = 0 → B u v = 0) :
    ∃ (G₁ G₂ : U → ZMod 2) (H₁ H₂ : V → ZMod 2),
      ∀ u v, B u v = G₁ u * H₁ v + G₂ u * H₂ v := by
  by_cases hU0 : ∀ u, ℓU u = 0
  · by_cases hV0 : ∀ v, ℓV v = 0
    · exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun u v => by rw [hvan u v (hU0 u) (hV0 v)]; ring⟩
    · push Not at hV0; obtain ⟨v₀, hv₀⟩ := hV0
      have hv1 : ℓV v₀ = 1 := (zmod2_eq_zero_or_one _).resolve_left hv₀
      refine ⟨fun u => B u v₀, fun _ => 0, fun v => ℓV v, fun _ => 0, fun u v => ?_⟩
      have hv' : ℓV (v + ℓV v • v₀) = 0 := by rw [map_add, map_smul, smul_eq_mul, hv1, mul_one, zmod2_add_self]
      have h0 := hvan u (v + ℓV v • v₀) (hU0 u) hv'
      rw [map_add, map_smul, smul_eq_mul] at h0
      have hsum : B u v = ℓV v * B u v₀ := by
        calc B u v = (B u v + ℓV v * B u v₀) + ℓV v * B u v₀ := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = ℓV v * B u v₀ := by rw [h0, zero_add]
      rw [hsum]; ring
  · push Not at hU0; obtain ⟨u₀, hu₀⟩ := hU0
    have hu1 : ℓU u₀ = 1 := (zmod2_eq_zero_or_one _).resolve_left hu₀
    by_cases hV0 : ∀ v, ℓV v = 0
    · refine ⟨fun u => ℓU u, fun _ => 0, fun v => B u₀ v, fun _ => 0, fun u v => ?_⟩
      have hu' : ℓU (u + ℓU u • u₀) = 0 := by rw [map_add, map_smul, smul_eq_mul, hu1, mul_one, zmod2_add_self]
      have h0 := hvan (u + ℓU u • u₀) v hu' (hV0 v)
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h0
      have hsum : B u v = ℓU u * B u₀ v := by
        calc B u v = (B u v + ℓU u * B u₀ v) + ℓU u * B u₀ v := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = ℓU u * B u₀ v := by rw [h0, zero_add]
      rw [hsum]; ring
    · push Not at hV0; obtain ⟨v₀, hv₀⟩ := hV0
      have hv1 : ℓV v₀ = 1 := (zmod2_eq_zero_or_one _).resolve_left hv₀
      refine ⟨fun u => ℓU u, fun u => B u v₀ + ℓU u * B u₀ v₀, fun v => B u₀ v, fun v => ℓV v, fun u v => ?_⟩
      have hu' : ℓU (u + ℓU u • u₀) = 0 := by rw [map_add, map_smul, smul_eq_mul, hu1, mul_one, zmod2_add_self]
      have hv' : ℓV (v + ℓV v • v₀) = 0 := by rw [map_add, map_smul, smul_eq_mul, hv1, mul_one, zmod2_add_self]
      have h0 := hvan (u + ℓU u • u₀) (v + ℓV v • v₀) hu' hv'
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h0
      have hrearr : ∀ a b c d : ZMod 2, a + b + (c + d) = 0 → a = b + c + d := fun a b c d h => by
        calc a = (a + b + (c + d)) + (b + c + d) := by
              calc a = a + (b + b) + (c + c) + (d + d) := by simp [zmod2_add_self]
                _ = (a + b + (c + d)) + (b + c + d) := by ring
          _ = b + c + d := by rw [h, zero_add]
      have hB : B u v = ℓU u * B u₀ v + (ℓV v * B u v₀ + ℓU u * (ℓV v * B u₀ v₀)) := by
        have h0' : B u v + ℓU u * B u₀ v + (ℓV v * B u v₀ + ℓU u * (ℓV v * B u₀ v₀)) = 0 := by
          calc B u v + ℓU u * B u₀ v + (ℓV v * B u v₀ + ℓU u * (ℓV v * B u₀ v₀))
              = B u v + ℓU u * B u₀ v + ℓV v * (B u v₀ + ℓU u * B u₀ v₀) := by ring
            _ = 0 := h0
        have := hrearr _ _ _ _ h0'; rw [this]; ring
      rw [hB]; ring

private lemma lin_mul_in_deg2Pure_core {V U₁ U₂ : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup U₁] [Module (ZMod 2) U₁] [AddCommGroup U₂] [Module (ZMod 2) U₂]
    (p₁ : U₁ →ₗ[ZMod 2] V) (p₂ : U₂ →ₗ[ZMod 2] V)
    {q h f : V → ZMod 2} (hq : IsDegLe 2 q) (hpf0 : ∀ u v, polarForm h (p₁ u) (p₂ v) = 0)
    (hf_sum : f = q + h) (L : V →ₗ[ZMod 2] ZMod 2) (v : V → ZMod 2) (hf_eq : ∀ z : V, f z = L z * v z) :
    ∃ (G : Fin 2 → U₁ → ZMod 2) (H : Fin 2 → U₂ → ZMod 2), ∀ u w, polarForm f (p₁ u) (p₂ w) = ∑ r : Fin 2, G r u * H r w := by
  obtain ⟨Bq, hBq⟩ := polarForm_bilinear hq
  let B_12 : U₁ →ₗ[ZMod 2] U₂ →ₗ[ZMod 2] ZMod 2 :=
    ⟨⟨fun u => (Bq (p₁ u)).comp p₂, fun _ _ => LinearMap.ext fun _ => by simp [map_add]⟩,
      fun _ _ => LinearMap.ext fun _ => by simp [map_smul]⟩
  have hB_eq : ∀ u w, B_12 u w = polarForm f (p₁ u) (p₂ w) := fun u w => by
    change Bq (p₁ u) (p₂ w) = _; rw [hf_sum, polarForm_add_fn, hBq, hpf0 u w, add_zero]
  obtain ⟨G₁, G₂, H₁, H₂, hGH⟩ := bilinear_vanish_codim1_rank_le_two B_12 (L.comp p₁) (L.comp p₂) fun u w hu hw => by
    rw [hB_eq]; unfold polarForm
    have hu' : L (p₁ u) = 0 := hu; have hw' : L (p₂ w) = 0 := hw
    have h1 : L (p₁ u + p₂ w) = 0 := by rw [map_add, hu', hw', add_zero]
    rw [hf_eq, hf_eq, hf_eq, hf_eq, h1, hu', hw', map_zero]; ring
  exact ⟨![G₁, G₂], ![H₁, H₂], fun u w => by rw [← hB_eq u w, hGH u w, Fin.sum_univ_two]; rfl⟩

/-- **Zero-Cut Cross-Polar Rank `≤ 2` for Linear-Multiple Gates in `Deg_≤2 + Pure_B`:** -/
theorem lin_mul_in_deg2PureB_cross_polar_rank_le_two {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (W_A W_B : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hWA : ∀ A ∈ W_A, packMatPair n (A, 0) ∈ V) (hWB : ∀ B ∈ W_B, packMatPair n (Λ B, B) ∈ V)
    {f : V → ZMod 2} (L : V →ₗ[ZMod 2] ZMod 2) (v : V → ZMod 2)
    (hf_eq : ∀ z : V, f z = L z * v z) (hf_mem : f ∈ deg2PureBSubmodule V) :
    ∃ (G : Fin 2 → W_A → ZMod 2) (H : Fin 2 → W_B → ZMod 2),
      ∀ (A : W_A) (B : W_B), polarForm f ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩ ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
        ∑ r : Fin 2, G r A * H r B := by
  rcases Submodule.mem_sup.mp hf_mem with ⟨q, hq, hB, hhB, rfl⟩
  let pA : W_A →ₗ[ZMod 2] V :=
    ⟨⟨fun A => ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩,
      fun _ _ => Subtype.ext (by change packMatPair n (_ + _, 0) = packMatPair n (_, 0) + packMatPair n (_, 0); rw [← map_add]; simp)⟩,
      fun c _ => Subtype.ext (by change packMatPair n (c • _, 0) = c • packMatPair n (_, 0); rw [← map_smul]; simp)⟩
  let pB : W_B →ₗ[ZMod 2] V :=
    ⟨⟨fun B => ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩,
      fun _ _ => Subtype.ext (by change packMatPair n (Λ (_ + _), _ + _) = packMatPair n (_, _) + packMatPair n (_, _); rw [← map_add]; exact congrArg (packMatPair n) (Prod.ext (map_add Λ _ _) rfl))⟩,
      fun c _ => Subtype.ext (by change packMatPair n (Λ (c • _), c • _) = c • packMatPair n (_, _); rw [← map_smul]; exact congrArg (packMatPair n) (Prod.ext (map_smul Λ c _) rfl))⟩
  exact lin_mul_in_deg2Pure_core pA pB hq (fun A B => pureB_cross_polar_zero V Λ hhB (hWA A.1 A.2) (hWB B.1 B.2)) rfl L v hf_eq

/-- Symmetric `A`-anchored version of `lin_mul_in_deg2PureB_cross_polar_rank_le_two`. -/
theorem lin_mul_in_deg2PureA_cross_polar_rank_le_two {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (W_A W_B : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hWA : ∀ A ∈ W_A, packMatPair n (A, Λ' A) ∈ V) (hWB : ∀ B ∈ W_B, packMatPair n (0, B) ∈ V)
    {f : V → ZMod 2} (L : V →ₗ[ZMod 2] ZMod 2) (v : V → ZMod 2)
    (hf_eq : ∀ z : V, f z = L z * v z) (hf_mem : f ∈ deg2PureASubmodule V) :
    ∃ (G : Fin 2 → W_A → ZMod 2) (H : Fin 2 → W_B → ZMod 2),
      ∀ (A : W_A) (B : W_B), polarForm f ⟨packMatPair n (A.1, Λ' A.1), hWA A.1 A.2⟩ ⟨packMatPair n (0, B.1), hWB B.1 B.2⟩ =
        ∑ r : Fin 2, G r A * H r B := by
  rcases Submodule.mem_sup.mp hf_mem with ⟨q, hq, hA, hhA, rfl⟩
  let pA : W_A →ₗ[ZMod 2] V :=
    ⟨⟨fun A => ⟨packMatPair n (A.1, Λ' A.1), hWA A.1 A.2⟩,
      fun _ _ => Subtype.ext (by change packMatPair n (_ + _, Λ' (_ + _)) = packMatPair n (_, _) + packMatPair n (_, _); rw [← map_add]; exact congrArg (packMatPair n) (Prod.ext rfl (map_add Λ' _ _)))⟩,
      fun c _ => Subtype.ext (by change packMatPair n (c • _, Λ' (c • _)) = c • packMatPair n (_, _); rw [← map_smul]; exact congrArg (packMatPair n) (Prod.ext rfl (map_smul Λ' c _)))⟩
  let pB : W_B →ₗ[ZMod 2] V :=
    ⟨⟨fun B => ⟨packMatPair n (0, B.1), hWB B.1 B.2⟩,
      fun _ _ => Subtype.ext (by change packMatPair n (0, _ + _) = packMatPair n (0, _) + packMatPair n (0, _); rw [← map_add]; simp)⟩,
      fun c _ => Subtype.ext (by change packMatPair n (0, c • _) = c • packMatPair n (0, _); rw [← map_smul]; simp)⟩
  exact lin_mul_in_deg2Pure_core pA pB hq (fun A B => pureA_cross_polar_zero V Λ' hhA (hWA A.1 A.2) (hWB B.1 B.2)) rfl L v hf_eq

private lemma pad_separable_3150 {α β : Type*} {k : ℕ} (hk : k ≤ 3150)
    (u : Fin k → α → ZMod 2) (v : Fin k → β → ZMod 2) :
    ∃ (G : Fin 3150 → α → ZMod 2) (H : Fin 3150 → β → ZMod 2),
      ∀ x y, ∑ r : Fin 3150, G r x * H r y = ∑ j : Fin k, u j x * v j y := by
  let G : Fin 3150 → α → ZMod 2 := fun r x => if h : r.1 < k then u ⟨r.1, h⟩ x else 0
  let H : Fin 3150 → β → ZMod 2 := fun r y => if h : r.1 < k then v ⟨r.1, h⟩ y else 0
  refine ⟨G, H, fun x y => ?_⟩
  calc ∑ r : Fin 3150, G r x * H r y
      = ∑ r ∈ Finset.univ.filter (fun r : Fin 3150 => r.1 < k), G r x * H r y := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => by
          have hn : ¬ r.1 < k := by simpa using hr
          simp [G, hn]
    _ = ∑ j : Fin k, u j x * v j y := by
        refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.isLt hk⟩, by simp [j.isLt], Fin.ext rfl⟩)
          (fun r hr => by have hlt : r.1 < k := (Finset.mem_filter.mp hr).2; simp [G, H, hlt])

/-- Shared inductive assembly of a `3150 * m` separable cross-polar span from per-gate choices. -/
private lemma cross_polar_assemble_3150_span {N m : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) {α β : Type*} (pA : α → V) (pB : β → V)
    (hgate_choice : ∀ g : Fin m,
      (∃ (Gg : Fin 3150 → α → ZMod 2) (Hg : Fin 3150 → β → ZMod 2),
        ∀ A B, polarForm (fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1) (pA A) (pB B) =
          ∑ q : Fin 3150, Gg q A * Hg q B) ∨
      (∃ (L₁ L₂ : MCAffine (N + g.1)) (a b : ZMod 2)
        (Gg : Fin 3150 → α → ZMod 2) (Hg : Fin 3150 → β → ZMod 2),
        (∀ x : V, P.wireZ2 ⟨N + g.1, by omega⟩ x.1 =
          (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
          (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
        (∀ A B, polarForm (fun z : V =>
          ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
          ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b))
          (pA A) (pB B) = ∑ q : Fin 3150, Gg q A * Hg q B))) :
    ∃ (G : Fin (3150 * m) → α → ZMod 2) (H : Fin (3150 * m) → β → ZMod 2),
      ∀ w : Fin (N + m), ∃ coeff : Fin (3150 * m) → ZMod 2,
        ∀ A B, polarForm (fun z : V => P.wireZ2 w z.1) (pA A) (pB B) =
          ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) := by
  classical
  have hpack : ∀ g : Fin m, ∃ (Gg : Fin 3150 → α → ZMod 2) (Hg : Fin 3150 → β → ZMod 2),
      (∀ A B, polarForm (fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1) (pA A) (pB B) =
        ∑ q : Fin 3150, Gg q A * Hg q B) ∨
      (∃ (L₁ L₂ : MCAffine (N + g.1)) (a b : ZMod 2),
        (∀ x : V, P.wireZ2 ⟨N + g.1, by omega⟩ x.1 =
          (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
          (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
        (∀ A B, polarForm (fun z : V =>
          ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
          ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b))
          (pA A) (pB B) = ∑ q : Fin 3150, Gg q A * Hg q B)) := fun g => by
    rcases hgate_choice g with ⟨Gg, Hg, hdir⟩ | ⟨L₁, L₂, a, b, Gg, Hg, hgt, hpf⟩
    · exact ⟨Gg, Hg, Or.inl hdir⟩
    · exact ⟨Gg, Hg, Or.inr ⟨L₁, L₂, a, b, hgt, hpf⟩⟩
  choose Gg Hg hspec using hpack
  let eIdx : Fin 3150 × Fin m ≃ Fin (3150 * m) := finProdFinEquiv
  let G : Fin (3150 * m) → α → ZMod 2 := fun r => Gg (eIdx.symm r).2 (eIdx.symm r).1
  let H : Fin (3150 * m) → β → ZMod 2 := fun r => Hg (eIdx.symm r).2 (eIdx.symm r).1
  refine ⟨G, H, ?_⟩
  have hwire : ∀ idx : ℕ, (hidx : idx < N + m) → ∃ coeff : Fin (3150 * m) → ZMod 2,
      ∀ A B, polarForm (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) (pA A) (pB B) =
        ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx
        by_cases hin : idx < N
        · refine ⟨fun _ => 0, fun A B => ?_⟩
          have hlin : (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) = fun z => (coordLin ⟨idx, hin⟩).comp V.subtype z :=
            funext fun z => mcProgram_input_wire_eq P ⟨idx, hin⟩ z.1
          rw [hlin, polarForm_linear]; simp
        · let g : Fin m := ⟨idx - N, by omega⟩
          have hg_eq : N + g.1 = idx := by dsimp only [g]; omega
          let c_f : Fin (3150 * m) → ZMod 2 := fun r => if (eIdx.symm r).2 = g then 1 else 0
          have hcf_sum : ∀ A B, ∑ r : Fin (3150 * m), c_f r * (G r A * H r B) = ∑ q : Fin 3150, Gg g q A * Hg g q B := by
            intro A B; rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_eq_single g]
            · simp [c_f, G, H]
            · intro g' _ hne; simp [c_f, hne]
            · intro hm; exact absurd (Finset.mem_univ g) hm
          rcases hspec g with hdir | ⟨L₁, L₂, a, b, hgt, hpf⟩
          · refine ⟨c_f, fun A B => ?_⟩
            have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g.1, by omega⟩ := Fin.ext hg_eq.symm
            rw [hidx_eq, hdir A B, ← hcf_sum A B]
          · choose cprev hcprev using fun j : Fin (N + g.1) => ih j.1 (by omega) (by omega)
            let c_u : Fin (3150 * m) → ZMod 2 := fun r => ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * cprev j r
            let c_v : Fin (3150 * m) → ZMod 2 := fun r => ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * cprev j r
            refine ⟨fun r => c_f r + b * c_u r + a * c_v r, fun A B => ?_⟩
            let u_g : V → ZMod 2 := fun z => boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
            let v_g : V → ZMod 2 := fun z => boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
            let f_g : V → ZMod 2 := fun z => (u_g z + a) * (v_g z + b)
            have hpf_lin : ∀ (M : MCAffine (N + g.1)),
                polarForm (fun z : V => boolToZ2 M.const + ∑ j : Fin (N + g.1), boolToZ2 (M.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) (pA A) (pB B) =
                  ∑ r : Fin (3150 * m), (∑ j : Fin (N + g.1), boolToZ2 (M.mask j) * cprev j r) * (G r A * H r B) := fun M => by
              have hsp : (fun z : V => boolToZ2 M.const + ∑ j : Fin (N + g.1), boolToZ2 (M.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) =
                  (fun _ => boolToZ2 M.const) + (fun z => ∑ j : Fin (N + g.1), boolToZ2 (M.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := rfl
              rw [hsp, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
              calc ∑ j : Fin (N + g.1), polarForm (fun z : V => boolToZ2 (M.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) (pA A) (pB B)
                  = ∑ j : Fin (N + g.1), boolToZ2 (M.mask j) * ∑ r : Fin (3150 * m), cprev j r * (G r A * H r B) :=
                    Finset.sum_congr rfl fun j _ => by rw [polarForm_smul_fn, hcprev j A B]
                _ = _ := by simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
            have hw_eq : (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) =
                ((f_g + fun z => b * u_g z) + fun z => a * v_g z) + fun _ => a * b := by
              funext z; have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g.1, by omega⟩ := Fin.ext hg_eq.symm
              rw [hidx_eq, hgt z]; simp only [Pi.add_apply, f_g, u_g, v_g]
              have hrearr : ∀ x y : ZMod 2, x * y = ((x + a) * (y + b) + b * x + a * y) + a * b := fun x y => by
                calc x * y = x * y + (b * x + b * x) + (a * y + a * y) + (a * b + a * b) := by simp [zmod2_add_self]
                  _ = ((x + a) * (y + b) + b * x + a * y) + a * b := by ring
              exact hrearr _ _
            rw [hw_eq, polarForm_add_fn, polarForm_const, add_zero, polarForm_add_fn, polarForm_add_fn,
              polarForm_smul_fn, polarForm_smul_fn, hpf A B, ← hcf_sum A B, hpf_lin L₁, hpf_lin L₂]
            dsimp only [c_u, c_v]
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => by ring
  exact fun w => hwire w.1 w.isLt

/-- Shared affine wire-combination membership in `span(wires)` modulo any submodule `Q` containing constants. -/
private lemma shifted_gate_mem_wire_quot_span {N m : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (Q : Submodule (ZMod 2) (V → ZMod 2))
    (hconst : ∀ c : ZMod 2, (fun _ : V => c) ∈ Q)
    (g : Fin m) (L₁ L₂ : MCAffine (N + g.1)) (a b : ZMod 2)
    (hgate : ∀ x : V, P.wireZ2 ⟨N + g.1, by omega⟩ x.1 =
      (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
      (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) :
    Submodule.Quotient.mk (p := Q) (fun z : V =>
      ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
      ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b)) ∈
      Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := Q) (fun x : V => P.wireZ2 i x.1)) := by
  let c0 : ZMod 2 := b * boolToZ2 L₁.const + a * boolToZ2 L₂.const + a * b
  have hfn : (fun z : V =>
      ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
      ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b)) =
      (fun _ : V => c0) + (fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1) +
      (∑ j : Fin (N + g.1), (b * boolToZ2 (L₁.mask j) + a * boolToZ2 (L₂.mask j)) •
        (fun z : V => P.wireZ2 ⟨j.1, by omega⟩ z.1)) := by
    funext z; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hgate z]
    have hsum : (∑ j : Fin (N + g.1), (b * boolToZ2 (L₁.mask j) + a * boolToZ2 (L₂.mask j)) * P.wireZ2 ⟨j.1, by omega⟩ z.1) =
        b * (∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) +
        a * (∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]; dsimp only [c0]; ring
  rw [hfn, Submodule.Quotient.mk_add, Submodule.Quotient.mk_add]
  have hc0 : Submodule.Quotient.mk (p := Q) (fun _ : V => c0) = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr (hconst c0)
  rw [hc0, zero_add]
  refine Submodule.add_mem _ (Submodule.subset_span ⟨⟨N + g.1, by omega⟩, rfl⟩) ?_
  change Q.mkQ (∑ j : Fin (N + g.1), _) ∈ _; rw [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1, by omega⟩, rfl⟩)

open Classical in
/-- Shared peeling core for `deg3_pureB_affine_stepped_peeling` and `deg3_pureA_affine_stepped_peeling`:
handles the entire strong induction, `(1, 3)+` affine-stepped 1-cut peel, and quarter-weight dichotomy once. -/
private lemma deg3_pure_affine_stepped_peeling_core {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    (Q : ∀ V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2), Submodule (ZMod 2) (V → ZMod 2))
    (dQ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2) → ℕ)
    (hQ_deg2 : ∀ (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) (f : V → ZMod 2), IsDegLe 2 f → f ∈ Q V)
    (hdrop_span : ∀ {V₁ V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)} (hle : V₁ ≤ V)
      (f : V → ZMod 2),
      Submodule.Quotient.mk (p := Q V) f ∈ Submodule.span (ZMod 2)
        (Set.range fun i : Fin (n * n + n * n + m) => Submodule.Quotient.mk (p := Q V) (fun x : V => P.wireZ2 i x.1)) →
      f ∉ Q V → (fun x : V₁ => f (Submodule.inclusion hle x)) ∈ Q V₁ → dQ V₁ + 1 ≤ dQ V)
    (IsGoodOn : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2) → Prop)
    (hGood_mono : ∀ {V₁ V}, V₁ ≤ V → IsGoodOn V → IsGoodOn V₁)
    (Params : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2) → Type)
    (α β : ∀ V, Params V → Type)
    (pA : ∀ V (π : Params V), α V π → V) (pB : ∀ V (π : Params V), β V π → V)
    (hgate_handle : ∀ V (π : Params V), IsGoodOn V → ∀ g : Fin m,
      (∃ (Gg : Fin 3150 → α V π → ZMod 2) (Hg : Fin 3150 → β V π → ZMod 2),
        ∀ A B, polarForm (fun z : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ z.1) (pA V π A) (pB V π B) =
          ∑ q : Fin 3150, Gg q A * Hg q B) ∨
      ∃ L₁ L₂ : MCAffine (n * n + n * n + g.1),
        (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 =
          (boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
          (boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
        ((IsDegLe 3 (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∧
          IsDegLe 3 (fun x : V => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
          IsDegLe 3 (fun x : V => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∨
         (IsDegLe 1 (fun x : V => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∨
          IsDegLe 1 (fun x : V => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1))))
    (hcoset : ∀ V (π : Params V) (f : V → ZMod 2), f ∈ Q V → 4 * wtZ2 f ≤ Fintype.card V →
      ∃ (G : Fin 2 → α V π → ZMod 2) (H : Fin 2 → β V π → ZMod 2),
        ∀ A B, polarForm f (pA V π A) (pB V π B) = ∑ r : Fin 2, G r A * H r B)
    (hlin_mul : ∀ V (π : Params V) (f : V → ZMod 2) (L : V →ₗ[ZMod 2] ZMod 2) (v : V → ZMod 2),
      (∀ z, f z = L z * v z) → f ∈ Q V →
      ∃ (G : Fin 2 → α V π → ZMod 2) (H : Fin 2 → β V π → ZMod 2),
        ∀ A B, polarForm f (pA V π A) (pB V π B) = ∑ r : Fin 2, G r A * H r B) :
    ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)),
      dQ V = k → IsGoodOn V →
      ∃ W ≤ V, finrank (ZMod 2) V - finrank (ZMod 2) W ≤ k ∧
        ∀ (π : Params W),
          ∃ (G : Fin (3150 * m) → α W π → ZMod 2) (H : Fin (3150 * m) → β W π → ZMod 2),
            ∀ w : Fin (n * n + n * n + m), ∃ coeff : Fin (3150 * m) → ZMod 2,
              ∀ A B, polarForm (fun z : W => P.wireZ2 w z.1) (pA W π A) (pB W π B) =
                ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro V hk hgood
      by_cases hcut : ∃ V₁ ≤ V, finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 ∧ dQ V₁ + 1 ≤ dQ V
      · obtain ⟨V₁, hle1, hcod1, hdrop⟩ := hcut
        obtain ⟨W, hleW, hcodW, hsp⟩ := ih (dQ V₁) (by omega) V₁ rfl (hGood_mono hle1 hgood)
        have h1 := Submodule.finrank_mono hle1; have h2 := Submodule.finrank_mono hleW
        exact ⟨W, le_trans hleW hle1, by omega, hsp⟩
      · refine ⟨V, le_refl V, by omega, fun π => ?_⟩
        classical
        let N := n * n + n * n
        let eV : V ≃ₗ[ZMod 2] (Fin (finrank (ZMod 2) V) → ZMod 2) := (Module.finBasis (ZMod 2) V).equivFun
        refine cross_polar_assemble_3150_span P V (pA V π) (pB V π) fun g => ?_
        rcases hgate_handle V π hgood g with hdir | ⟨L₁, L₂, hgt, hbr⟩
        · exact Or.inl hdir
        · rcases hbr with ⟨hw3, hu3, hv3⟩ | haff
          · let u : V → ZMod 2 := fun z => boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
            let v : V → ZMod 2 := fun z => boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
            obtain ⟨a, b, hwt'⟩ := exists_quarter_weight_fiber (fun t => u (eV.symm t)) (fun t => v (eV.symm t))
            let f : V → ZMod 2 := fun z => (u z + a) * (v z + b)
            let f' : (Fin (finrank (ZMod 2) V) → ZMod 2) → ZMod 2 := fun t => (u (eV.symm t) + a) * (v (eV.symm t) + b)
            have hf_eq_f' : ∀ z : V, f z = f' (eV z) := fun z => by dsimp only [f, f']; rw [eV.symm_apply_apply]
            have hwt_V : 4 * wtZ2 f ≤ Fintype.card V := by
              have hcard_eq : Fintype.card V = 2 ^ finrank (ZMod 2) V := by rw [Fintype.card_congr eV.toEquiv, card_fin_fun_zmod2]
              have hwt_eq : wtZ2 f = wtZ2 f' := Finset.card_bij (fun z _ => eV z)
                (fun z hz => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; rwa [← hf_eq_f' z])
                (fun _ _ _ _ h => eV.injective h)
                (fun t ht => ⟨eV.symm t, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; rwa [hf_eq_f', eV.apply_symm_apply], eV.apply_symm_apply t⟩)
              rw [hwt_eq, hcard_eq]; exact hwt'
            by_cases hf_in : f ∈ Q V
            · obtain ⟨G2, H2, hGH2⟩ := hcoset V π f hf_in hwt_V
              obtain ⟨Gg, Hg, hpad⟩ := pad_separable_3150 (by omega : 2 ≤ 3150) G2 H2
              exact Or.inr ⟨L₁, L₂, a, b, Gg, Hg, hgt, fun A B => by rw [hpad A B, hGH2 A B]⟩
            · have hf_deg3 : IsDegLe 3 f := by
                have hfn : f = fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1 + b * u z + a * v z + a * b := funext fun z => by
                  dsimp only [f]; rw [hgt z]; change (u z + a) * (v z + b) = u z * v z + b * u z + a * v z + a * b; ring
                rw [hfn]; exact isDegLe_add (isDegLe_add (isDegLe_add hw3 (isDegLe_smul b hu3)) (isDegLe_smul a hv3)) (isDegLe_const 3 _)
              rcases rm3_quarter_weight_dichotomy (isDegLe_comp_add eV.symm (fun x y => map_add eV.symm x y) hf_deg3) hwt' with ⟨L', hL'⟩ | ⟨G', H', hGH'⟩
              · exfalso; apply hcut
                let L_V : V →ₗ[ZMod 2] ZMod 2 := L'.comp eV.toLinearMap
                let V₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := (LinearMap.ker L_V).map V.subtype
                have hle : V₁ ≤ V := by rintro _ ⟨z, _, rfl⟩; exact z.2
                have hcod1 : finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 := by
                  have hdim : finrank (ZMod 2) V₁ = finrank (ZMod 2) (LinearMap.ker L_V) :=
                    Submodule.finrank_map_subtype_eq V (LinearMap.ker L_V)
                  have hrn := LinearMap.finrank_range_add_finrank_ker L_V
                  have hrg : finrank (ZMod 2) (LinearMap.range L_V) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range L_V); rwa [Module.finrank_self] at this
                  omega
                have hf_V1 : (fun x : V₁ => f (Submodule.inclusion hle x)) ∈ Q V₁ := by
                  refine hQ_deg2 V₁ _ ?_
                  let φ : V₁ →ₗ[ZMod 2] LinearMap.ker L' :=
                    { toFun := fun x => ⟨eV (Submodule.inclusion hle x), by
                        rcases x.2 with ⟨z, hz, hzx⟩; have : Submodule.inclusion hle x = z := Subtype.ext hzx.symm; rw [this]; exact hz⟩
                      map_add' := fun _ _ => Subtype.ext (by simp [map_add])
                      map_smul' := fun _ _ => Subtype.ext (by simp [map_smul]) }
                  exact isDegLe_comp_add φ (fun x y => map_add φ x y) hL' (fun z => hf_eq_f' (Submodule.inclusion hle z))
                have hf_mem := shifted_gate_mem_wire_quot_span P V (Q V) (fun c => hQ_deg2 V _ (isDegLe_const 2 c)) g L₁ L₂ a b hgt
                exact ⟨V₁, hle, hcod1, hdrop_span hle f hf_mem hf_in hf_V1⟩
              · exact Or.inr ⟨L₁, L₂, a, b, fun q A => G' q (eV (pA V π A)), fun q B => H' q (eV (pB V π B)), hgt, fun A B => by
                  have hp : polarForm f (pA V π A) (pB V π B) = polarForm f' (eV (pA V π A)) (eV (pB V π B)) := by
                    unfold polarForm; simp only [hf_eq_f', map_add, map_zero]
                  rw [hp, hGH']⟩
          · have hsw : ∃ (M₁ M₂ : MCAffine (N + g.1)),
                (∀ x : V, P.wireZ2 ⟨N + g.1, by omega⟩ x.1 =
                  (boolToZ2 M₁.const + ∑ j : Fin (N + g.1), boolToZ2 (M₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
                  (boolToZ2 M₂.const + ∑ j : Fin (N + g.1), boolToZ2 (M₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
                IsDegLe 1 (fun x : V => boolToZ2 M₁.const + ∑ j : Fin (N + g.1), boolToZ2 (M₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) :=
              haff.elim (fun hu1 => ⟨L₁, L₂, hgt, hu1⟩) (fun hv1 => ⟨L₂, L₁, fun x => by rw [hgt x, mul_comm], hv1⟩)
            obtain ⟨M₁, M₂, hmgt, hm1⟩ := hsw
            obtain ⟨L, c, hLc⟩ := (isDegLe_one_iff_affine _).mp hm1
            let v : V → ZMod 2 := fun z => boolToZ2 M₂.const + ∑ j : Fin (N + g.1), boolToZ2 (M₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
            let f : V → ZMod 2 := fun z => ((boolToZ2 M₁.const + ∑ j : Fin (N + g.1), boolToZ2 (M₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + c) * (v z + 0)
            have hf_Lv : ∀ z : V, f z = L z * v z := fun z => by dsimp only [f]; rw [hLc z, add_assoc, zmod2_add_self, add_zero, add_zero]
            by_cases hf_in : f ∈ Q V
            · obtain ⟨G2, H2, hGH2⟩ := hlin_mul V π f L v hf_Lv hf_in
              obtain ⟨Gg, Hg, hpad⟩ := pad_separable_3150 (by omega : 2 ≤ 3150) G2 H2
              exact Or.inr ⟨M₁, M₂, c, 0, Gg, Hg, hmgt, fun A B => by rw [hpad A B, hGH2 A B]⟩
            · exfalso; apply hcut
              let V₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := (LinearMap.ker L).map V.subtype
              have hle : V₁ ≤ V := by rintro _ ⟨z, _, rfl⟩; exact z.2
              have hcod1 : finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 := by
                have hdim : finrank (ZMod 2) V₁ = finrank (ZMod 2) (LinearMap.ker L) :=
                  Submodule.finrank_map_subtype_eq V (LinearMap.ker L)
                have hrn := LinearMap.finrank_range_add_finrank_ker L
                have hrg : finrank (ZMod 2) (LinearMap.range L) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range L); rwa [Module.finrank_self] at this
                omega
              have hf_V1 : (fun x : V₁ => f (Submodule.inclusion hle x)) ∈ Q V₁ := by
                refine hQ_deg2 V₁ _ ?_
                have h0 : (fun x : V₁ => f (Submodule.inclusion hle x)) = fun _ => 0 := funext fun x => by
                  rw [hf_Lv]; rcases x.2 with ⟨z, hz, hzx⟩; have : Submodule.inclusion hle x = z := Subtype.ext hzx.symm; rw [this, hz, zero_mul]
                rw [h0]; exact isDegLe_const 2 0
              have hf_mem := shifted_gate_mem_wire_quot_span P V (Q V) (fun c' => hQ_deg2 V _ (isDegLe_const 2 c')) g M₁ M₂ c 0 hmgt
              exact ⟨V₁, hle, hcod1, hdrop_span hle f hf_mem hf_in hf_V1⟩

/-- **`[COSET DICKSON + AFFINE-STEPPED ONE-CUT PEELING — B-ANCHORED (ZERO EXTRA CUTS)]`:** -/
theorem deg3_pureB_affine_stepped_peeling {n m : ℕ} (P : MCProgram (n * n + n * n) m) :
    ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)),
      mixedCubicSpanDimOnB P V = k →
      IsDeg3OrPureBOrAffineSteppedOn P V →
      ∃ (W : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)), W ≤ V ∧
        finrank (ZMod 2) V - finrank (ZMod 2) W ≤ k ∧
        ∀ (W_A W_B : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
          (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)),
          finrank (ZMod 2) W_A + finrank (ZMod 2) W_B = finrank (ZMod 2) W →
          (hWA : ∀ A ∈ W_A, packMatPair n (A, 0) ∈ W) →
          (hWB : ∀ B ∈ W_B, packMatPair n (Λ B, B) ∈ W) →
          ∃ (G : Fin (3150 * m) → W_A → ZMod 2) (H : Fin (3150 * m) → W_B → ZMod 2),
            ∀ w : Fin (n * n + n * n + m), ∃ coeff : Fin (3150 * m) → ZMod 2,
              ∀ (A : W_A) (B : W_B),
                polarForm (fun z : W => P.wireZ2 w z.1)
                  ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                  ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
                ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) := by
  let ParamsB (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) :=
    { t : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) ×
          Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) ×
          (Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)) //
      finrank (ZMod 2) t.1 + finrank (ZMod 2) t.2.1 = finrank (ZMod 2) V ∧
      (∀ A ∈ t.1, packMatPair n (A, 0) ∈ V) ∧ (∀ B ∈ t.2.1, packMatPair n (t.2.2 B, B) ∈ V) }
  intro k V hk hprep
  classical
  obtain ⟨W, hleW, hcodW, hsp⟩ := deg3_pure_affine_stepped_peeling_core P
    deg2PureBSubmodule (mixedCubicSpanDimOnB P) (fun _ _ h2 => Submodule.mem_sup_left h2)
    (fun hle f hm hn h1 => mixedCubicSpanDimOnB_strict_drop_span P hle f hm hn h1)
    (IsDeg3OrPureBOrAffineSteppedOn P)
    (fun hle h g => by
      rcases h g with ⟨f, hf⟩ | ⟨u, v, huv, hu1, ⟨f, hf⟩⟩ | ⟨L₁, L₂, hgt, hbr⟩
      · exact Or.inl ⟨f, fun x => hf ⟨x.1, hle x.2⟩⟩
      · exact Or.inr (Or.inl ⟨fun x => u ⟨x.1, hle x.2⟩, fun x => v ⟨x.1, hle x.2⟩, fun x => huv ⟨x.1, hle x.2⟩,
          isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl) hu1, ⟨f, fun x => hf ⟨x.1, hle x.2⟩⟩⟩)
      · exact Or.inr (Or.inr ⟨L₁, L₂, fun x => hgt ⟨x.1, hle x.2⟩, hbr.imp
          (fun ⟨a, b, c⟩ => ⟨isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl) a,
            isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl) b,
            isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl) c⟩)
          (fun h1 => h1.imp (isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl))
            (isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl)))⟩))
    ParamsB (fun _ π => π.1.1) (fun _ π => π.1.2.1)
    (fun _ π A => ⟨packMatPair n (A.1, 0), π.2.2.1 A.1 A.2⟩)
    (fun _ π B => ⟨packMatPair n (π.1.2.2 B.1, B.1), π.2.2.2 B.1 B.2⟩)
    (fun V π hg g => by
      rcases hg g with hpB | ⟨u, v, huv, hu1, hvB⟩ | ⟨L₁, L₂, hgt, hbr⟩
      · exact Or.inl ⟨fun _ _ => 0, fun _ _ => 0, fun A B => by
          rw [pureB_cross_polar_zero V π.1.2.2 hpB (π.2.2.1 A.1 A.2) (π.2.2.2 B.1 B.2)]; simp⟩
      · obtain ⟨G1, H1, hGH1⟩ := aff_mul_pureB_cross_polar_rank_le_one V π.1.1 π.1.2.1 π.1.2.2 π.2.2.1 π.2.2.2 hu1 hvB
        obtain ⟨Gg, Hg, hpad⟩ := pad_separable_3150 (by omega : 1 ≤ 3150) (fun _ => G1) (fun _ => H1)
        exact Or.inl ⟨Gg, Hg, fun A B => by
          have hfn : (fun z : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ z.1) = fun z => u z * v z := funext huv
          rw [hfn, hGH1 A B, hpad A B]; simp⟩
      · exact Or.inr ⟨L₁, L₂, hgt, hbr⟩)
    (fun V π _ hf hwt => coset_dickson_coupled_B V π.1.1 π.1.2.1 π.1.2.2 π.2.1 π.2.2.1 π.2.2.2 hf hwt)
    (fun V π _ L v hLv hf => lin_mul_in_deg2PureB_cross_polar_rank_le_two V π.1.1 π.1.2.1 π.1.2.2 π.2.2.1 π.2.2.2 L v hLv hf)
    k V hk hprep
  exact ⟨W, hleW, hcodW, fun W_A W_B Λ hsum hWA hWB => hsp ⟨(W_A, W_B, Λ), hsum, hWA, hWB⟩⟩

/-- **`[COSET DICKSON + AFFINE-STEPPED ONE-CUT PEELING — A-ANCHORED (ZERO EXTRA CUTS)]`:** -/
theorem deg3_pureA_affine_stepped_peeling {n m : ℕ} (P : MCProgram (n * n + n * n) m) :
    ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)),
      mixedCubicSpanDimOnA P V = k →
      IsDeg3OrPureAOrAffineSteppedOn P V →
      ∃ (W : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)), W ≤ V ∧
        finrank (ZMod 2) V - finrank (ZMod 2) W ≤ k ∧
        ∀ (W_A W_B : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
          (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)),
          finrank (ZMod 2) W_A + finrank (ZMod 2) W_B = finrank (ZMod 2) W →
          (hWA : ∀ A ∈ W_A, packMatPair n (A, Λ' A) ∈ W) →
          (hWB : ∀ B ∈ W_B, packMatPair n (0, B) ∈ W) →
          ∃ (G : Fin (3150 * m) → W_A → ZMod 2) (H : Fin (3150 * m) → W_B → ZMod 2),
            ∀ w : Fin (n * n + n * n + m), ∃ coeff : Fin (3150 * m) → ZMod 2,
              ∀ (A : W_A) (B : W_B),
                polarForm (fun z : W => P.wireZ2 w z.1)
                  ⟨packMatPair n (A.1, Λ' A.1), hWA A.1 A.2⟩
                  ⟨packMatPair n (0, B.1), hWB B.1 B.2⟩ =
                ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) := by
  let ParamsA (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) :=
    { t : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) ×
          Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) ×
          (Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)) //
      finrank (ZMod 2) t.1 + finrank (ZMod 2) t.2.1 = finrank (ZMod 2) V ∧
      (∀ A ∈ t.1, packMatPair n (A, t.2.2 A) ∈ V) ∧ (∀ B ∈ t.2.1, packMatPair n (0, B) ∈ V) }
  intro k V hk hprep
  classical
  obtain ⟨W, hleW, hcodW, hsp⟩ := deg3_pure_affine_stepped_peeling_core P
    deg2PureASubmodule (mixedCubicSpanDimOnA P) (fun _ _ h2 => Submodule.mem_sup_left h2)
    (fun hle f hm hn h1 => mixedCubicSpanDimOnA_strict_drop_span P hle f hm hn h1)
    (IsDeg3OrPureAOrAffineSteppedOn P)
    (fun hle h g => by
      rcases h g with ⟨f, hf⟩ | ⟨u, v, huv, hu1, ⟨f, hf⟩⟩ | ⟨L₁, L₂, hgt, hbr⟩
      · exact Or.inl ⟨f, fun x => hf ⟨x.1, hle x.2⟩⟩
      · exact Or.inr (Or.inl ⟨fun x => u ⟨x.1, hle x.2⟩, fun x => v ⟨x.1, hle x.2⟩, fun x => huv ⟨x.1, hle x.2⟩,
          isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl) hu1, ⟨f, fun x => hf ⟨x.1, hle x.2⟩⟩⟩)
      · exact Or.inr (Or.inr ⟨L₁, L₂, fun x => hgt ⟨x.1, hle x.2⟩, hbr.imp
          (fun ⟨a, b, c⟩ => ⟨isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl) a,
            isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl) b,
            isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl) c⟩)
          (fun h1 => h1.imp (isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl))
            (isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl)))⟩))
    ParamsA (fun _ π => π.1.1) (fun _ π => π.1.2.1)
    (fun _ π A => ⟨packMatPair n (A.1, π.1.2.2 A.1), π.2.2.1 A.1 A.2⟩)
    (fun _ π B => ⟨packMatPair n (0, B.1), π.2.2.2 B.1 B.2⟩)
    (fun V π hg g => by
      rcases hg g with hpA | ⟨u, v, huv, hu1, hvA⟩ | ⟨L₁, L₂, hgt, hbr⟩
      · exact Or.inl ⟨fun _ _ => 0, fun _ _ => 0, fun A B => by
          rw [pureA_cross_polar_zero V π.1.2.2 hpA (π.2.2.1 A.1 A.2) (π.2.2.2 B.1 B.2)]; simp⟩
      · obtain ⟨G1, H1, hGH1⟩ := aff_mul_pureA_cross_polar_rank_le_one V π.1.1 π.1.2.1 π.1.2.2 π.2.2.1 π.2.2.2 hu1 hvA
        obtain ⟨Gg, Hg, hpad⟩ := pad_separable_3150 (by omega : 1 ≤ 3150) (fun _ => G1) (fun _ => H1)
        exact Or.inl ⟨Gg, Hg, fun A B => by
          have hfn : (fun z : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ z.1) = fun z => u z * v z := funext huv
          rw [hfn, hGH1 A B, hpad A B]; simp⟩
      · exact Or.inr ⟨L₁, L₂, hgt, hbr⟩)
    (fun V π _ hf hwt => coset_dickson_coupled_A V π.1.1 π.1.2.1 π.1.2.2 π.2.1 π.2.2.1 π.2.2.2 hf hwt)
    (fun V π _ L v hLv hf => lin_mul_in_deg2PureA_cross_polar_rank_le_two V π.1.1 π.1.2.1 π.1.2.2 π.2.2.1 π.2.2.2 L v hLv hf)
    k V hk hprep
  exact ⟨W, hleW, hcodW, fun W_A W_B Λ' hsum hWA hWB => hsp ⟨(W_A, W_B, Λ'), hsum, hWA, hWB⟩⟩

/-- **`[FRONT B HEADLINE 6 — PURE-B PREPROCESSING + UNBOUNDED-DEGREE (1, 3)+ AFFINE-STEPPED MM_n]`:** -/
theorem track36_pureB_prep_and_affine_stepped_mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (hprep : IsDeg3OrPureBOrAffineStepped C.program) :
    f2MMTensorRank (n - Nat.sqrt (mixedCubicSpanDimB C.program)) ≤ 3150 * C.mcSize := by
  obtain ⟨W, _, hcodimW, hsplit⟩ :=
    deg3_pureB_affine_stepped_peeling C.program (mixedCubicSpanDimB C.program) ⊤ rfl hprep
  rw [finrank_top, Module.finrank_fin_fun] at hcodimW
  let Wmat := W.comap (packMatPair n).toLinearMap
  have hWmat_dim : finrank (ZMod 2) Wmat = finrank (ZMod 2) W := by
    have heq : Wmat.map (packMatPair n).toLinearMap = W := by
      ext z; simp only [Submodule.mem_map, Wmat, Submodule.mem_comap]
      exact ⟨fun ⟨p, hp, hpz⟩ => hpz ▸ hp, fun hz => ⟨(packMatPair n).symm z, by simpa using hz, by simp⟩⟩
    rw [← heq, (packMatPair n).finrank_map_eq]
  have hcodim_mat : (n * n + n * n) - finrank (ZMod 2) Wmat ≤ mixedCubicSpanDimB C.program := by
    rw [hWmat_dim]; exact hcodimW
  obtain ⟨ΦA, ΦB, Λ_ex, P, Q, hMem, hEx⟩ := polarized_sharp_square_extraction Wmat hcodim_mat
  obtain ⟨W_A, W_B, Λ_rn, hsum_rn, hWA_iff, hWB_iff, hΛ_rn⟩ := polarized_rank_nullity_split_canonical Wmat
  rw [hWmat_dim] at hsum_rn
  have hWA_mem : ∀ A ∈ W_A, packMatPair n (A, 0) ∈ W := fun A hA => (hWA_iff A).mp hA
  have hWB_mem : ∀ B ∈ W_B, packMatPair n (Λ_rn B, B) ∈ W := fun B hB => hΛ_rn B hB
  obtain ⟨G, H, hspan⟩ := hsplit W_A W_B Λ_rn hsum_rn hWA_mem hWB_mem
  have hΦA_in : ∀ X, ΦA X ∈ W_A := fun X => (hWA_iff (ΦA X)).mpr (by simpa [map_zero] using hMem X 0)
  have hΦB_in : ∀ Y, ΦB Y ∈ W_B := fun Y => (hWB_iff (ΦB Y)).mpr ⟨Λ_ex (ΦB Y), by simpa [map_zero] using hMem 0 Y⟩
  exact cross_polar_rect_tensor_rank_le_B C hcomp W 0 ΦA ΦB Λ_rn P Q
    (fun X => hWA_mem _ (hΦA_in X)) (fun Y => hWB_mem _ (hΦB_in Y)) hEx
    (fun r X => G r ⟨ΦA X, hΦA_in X⟩) (fun r Y => H r ⟨ΦB Y, hΦB_in Y⟩)
    (fun w => by obtain ⟨c, hc⟩ := hspan w; exact ⟨c, fun X Y => by simpa only [add_zero] using hc ⟨ΦA X, hΦA_in X⟩ ⟨ΦB Y, hΦB_in Y⟩⟩)

/-- Symmetric `A`-side unified `Pure_A + (1, 3)+` affine-stepped headline theorem. -/
theorem track36_pureA_prep_and_affine_stepped_mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (hprep : IsDeg3OrPureAOrAffineStepped C.program) :
    f2MMTensorRank (n - Nat.sqrt (mixedCubicSpanDimA C.program)) ≤ 3150 * C.mcSize := by
  obtain ⟨W, _, hcodimW, hsplit⟩ :=
    deg3_pureA_affine_stepped_peeling C.program (mixedCubicSpanDimA C.program) ⊤ rfl hprep
  rw [finrank_top, Module.finrank_fin_fun] at hcodimW
  let Wmat := W.comap (packMatPair n).toLinearMap
  have hWmat_dim : finrank (ZMod 2) Wmat = finrank (ZMod 2) W := by
    have heq : Wmat.map (packMatPair n).toLinearMap = W := by
      ext z; simp only [Submodule.mem_map, Wmat, Submodule.mem_comap]
      exact ⟨fun ⟨p, hp, hpz⟩ => hpz ▸ hp, fun hz => ⟨(packMatPair n).symm z, by simpa using hz, by simp⟩⟩
    rw [← heq, (packMatPair n).finrank_map_eq]
  have hcodim_mat : (n * n + n * n) - finrank (ZMod 2) Wmat ≤ mixedCubicSpanDimA C.program := by
    rw [hWmat_dim]; exact hcodimW
  obtain ⟨ΦA, ΦB, Λ_ex', P, Q, hMemA, hMemB, hEx⟩ := polarized_sharp_square_extraction_A Wmat hcodim_mat
  obtain ⟨W_A', W_B', Λ_rn', hsum_rn, hWA_iff, hWB_iff, hΛ_rn'⟩ := polarized_rank_nullity_split_canonical_A Wmat
  rw [hWmat_dim] at hsum_rn
  have hWA_mem : ∀ A ∈ W_A', packMatPair n (A, Λ_rn' A) ∈ W := fun A hA => hΛ_rn' A hA
  have hWB_mem : ∀ B ∈ W_B', packMatPair n (0, B) ∈ W := fun B hB => (hWB_iff B).mp hB
  obtain ⟨G, H, hspan⟩ := hsplit W_A' W_B' Λ_rn' hsum_rn hWA_mem hWB_mem
  have hΦA_in : ∀ X, ΦA X ∈ W_A' := fun X => (hWA_iff (ΦA X)).mpr ⟨Λ_ex' (ΦA X), hMemA X⟩
  have hΦB_in : ∀ Y, ΦB Y ∈ W_B' := fun Y => (hWB_iff (ΦB Y)).mpr (hMemB Y)
  exact cross_polar_rect_tensor_rank_le_A C hcomp W 0 ΦA ΦB Λ_rn' P Q
    (fun X => hWA_mem _ (hΦA_in X)) (fun Y => hWB_mem _ (hΦB_in Y)) hEx
    (fun r X => G r ⟨ΦA X, hΦA_in X⟩) (fun r Y => H r ⟨ΦB Y, hΦB_in Y⟩)
    (fun w => by obtain ⟨c, hc⟩ := hspan w; exact ⟨c, fun X Y => by simpa only [add_zero] using hc ⟨ΦA X, hΦA_in X⟩ ⟨ΦB Y, hΦB_in Y⟩⟩)

/-- **`[FRONT B HEADLINE 7 — TWO-SIDED d_mix BOUND FOR AFFINE-STEPPED + DEG-3-CLOSED CIRCUITS]`:**
Upgrades the affine-stepped `MM_n` bound from `d₂` to `d_mix = min(d_B, d_A)` under the strictly
stronger hypothesis `IsDeg3ClosedOnGoodGates C.program` (plus `IsAffineSteppedAbove 3`) with constant `3150`! -/
theorem track36_deg3_or_affine_stepped_dmix_mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (hclosed : IsDeg3ClosedOnGoodGates C.program)
    (haff : IsAffineSteppedAbove 3 C.program) :
    f2MMTensorRank (n - Nat.sqrt (d_mix C.program)) ≤ 3150 * C.mcSize := by
  have hboth : ∀ g : Fin C.mcSize, ∃ L₁ L₂ : MCAffine (n * n + n * n + g.1),
      (∀ x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)), C.program.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 =
        (boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x.1) *
        (boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      ((IsDegLe 3 (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => C.program.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∧
        IsDegLe 3 (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
        IsDegLe 3 (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x.1)) ∨
       (IsDegLe 1 (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x.1) ∨
        IsDegLe 1 (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x.1))) := fun g => by
    by_cases h3 : IsDegLe 3 (C.program.wireZ2 ⟨n * n + n * n + g.1, by omega⟩)
    · obtain ⟨L₁, L₂, hgt, hu3, hv3⟩ := hclosed g.1 g.isLt h3
      exact ⟨L₁, L₂, fun x => hgt x.1, Or.inl ⟨isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) _) => x.1) (fun _ _ => rfl) h3,
        isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) _) => x.1) (fun _ _ => rfl) hu3,
        isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) _) => x.1) (fun _ _ => rfl) hv3⟩⟩
    · obtain ⟨L₁, L₂, hgt, h1⟩ := haff g.1 g.isLt h3
      exact ⟨L₁, L₂, fun x => hgt x.1, Or.inr (h1.imp
        (fun hu1 => isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) _) => x.1) (fun _ _ => rfl) hu1)
        (fun hv1 => isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) _) => x.1) (fun _ _ => rfl) hv1))⟩
  unfold d_mix
  rcases le_total (mixedCubicSpanDimB C.program) (mixedCubicSpanDimA C.program) with hle | hle
  · rw [min_eq_left hle]; exact track36_pureB_prep_and_affine_stepped_mm C hcomp (fun g => Or.inr (Or.inr (hboth g)))
  · rw [min_eq_right hle]; exact track36_pureA_prep_and_affine_stepped_mm C hcomp (fun g => Or.inr (Or.inr (hboth g)))

/-! ### 2.4 Full Hybrid `(2, 2)` Arbitrary-Rank + Unbounded-Degree `(1, 3)+` Affine-Stepped (`MM_n` & `f2MatSq n`) -/

/-- Exact degree-2 linearization of a linear multiple: if `IsDegLe 2 (L * v)` then `L * v = L * (L' + c')`. -/
lemma lin_mul_isDegLe2_eq_lin_mul_aff {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2) (v : E → ZMod 2)
    (h2 : IsDegLe 2 (fun x => L x * v x)) :
    ∃ (L' : E →ₗ[ZMod 2] ZMod 2) (c' : ZMod 2), ∀ x, L x * v x = L x * (L' x + c') := by
  by_cases hL0 : ∀ x, L x = 0
  · exact ⟨0, 0, fun x => by rw [hL0 x]; simp⟩
  · push Not at hL0; obtain ⟨e, he⟩ := hL0
    have he1 : L e = 1 := (zmod2_eq_zero_or_one _).resolve_left he
    obtain ⟨Bf, hBf⟩ := polarForm_bilinear h2
    let L' : E →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => Bf x e
        map_add' := fun x y => by rw [map_add]; rfl
        map_smul' := fun c x => by rw [map_smul]; rfl }
    refine ⟨L', L e * v e, fun x => ?_⟩
    rcases zmod2_eq_zero_or_one (L x) with hx0 | hx1
    · rw [hx0, zero_mul, zero_mul]
    · have hxe : L (x + e) = 0 := by rw [map_add, hx1, he1, zmod2_add_self]
      have hpf : L' x = L x * v x + L e * v e := by
        change Bf x e = _; rw [hBf x e]; unfold polarForm; dsimp only
        rw [hxe, map_zero, zero_mul, zero_mul, zero_add, add_zero]
      rw [hpf, add_assoc, zmod2_add_self, add_zero, hx1, one_mul, one_mul]

/-- Compose an `MCAffine k` mask with a bank of `k` earlier `MCAffine k` expressions over `ZMod 2`. -/
private def composeMCAffine {k : ℕ} (M : MCAffine k) (T : Fin k → MCAffine k) : MCAffine k where
  const := z2ToBool (boolToZ2 M.const + ∑ j : Fin k, boolToZ2 (M.mask j) * boolToZ2 (T j).const)
  mask := fun i => z2ToBool (∑ j : Fin k, boolToZ2 (M.mask j) * boolToZ2 ((T j).mask i))

private lemma composeMCAffine_eval {k : ℕ} (M : MCAffine k) (T : Fin k → MCAffine k) (w : Fin k → ZMod 2) :
    boolToZ2 (composeMCAffine M T).const + ∑ i : Fin k, boolToZ2 ((composeMCAffine M T).mask i) * w i =
      boolToZ2 M.const + ∑ j : Fin k, boolToZ2 (M.mask j) * (boolToZ2 (T j).const + ∑ i : Fin k, boolToZ2 ((T j).mask i) * w i) := by
  simp only [composeMCAffine, boolToZ2_z2ToBool]
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [add_assoc]; congr 1; congr 1; exact Finset.sum_comm

/-- **`[AFFINE-STEPPED ABSORPTION INTO (2, 2) PROGRAM — ZERO EXTRA CUTS]`:**
For ANY hybrid `(2, 2)` + unbounded-degree `(1, 3)+` affine-stepped program `P : MCProgram N m`,
peels `⊤ → V_aff` (`h_aff = N - finrank V_aff` cuts, all paid out of `degQuotDim P 2`!) and
constructs an invertible lower-triangular replacement `P_mid : MCProgram N m` on `V_aff` with:
- `N - finrank V_aff + degQuotDimOn P_mid 2 V_aff ≤ degQuotDim P 2`,
- `degQuotDimOn P_mid 3 V_aff ≤ degQuotDim P 3`,
- `deg4GateCountOn P_mid V_aff ≤ deg22GateCount P`,
- `IsDeg3OrUnstructured22ProgramOn P_mid V_aff`, and
- every affine wire combination of `P` equals an affine wire combination of `P_mid` on `V_aff`! -/
theorem peel_affine_stepped_to_22_program {N m : ℕ} (P : MCProgram N m)
    (hhyb : IsHybrid22AndAffineSteppedProgram P) :
    ∃ (V_aff : Submodule (ZMod 2) (Fin N → ZMod 2)) (P_mid : MCProgram N m),
      N - finrank (ZMod 2) V_aff + degQuotDimOn P_mid 2 V_aff ≤ degQuotDim P 2 ∧
      degQuotDimOn P_mid 3 V_aff ≤ degQuotDim P 3 ∧
      deg4GateCountOn P_mid V_aff ≤ deg22GateCount P ∧
      IsDeg3OrUnstructured22ProgramOn P_mid V_aff ∧
      ∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : V_aff, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P_mid.wireZ2 j x.1 := by
  classical
  -- Step 1: Peel `⊤ → V_aff` until no 1-cut drops `degQuotDimOn P 2 V_aff`.
  have hpeel_d2 : ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin N → ZMod 2)),
      degQuotDimOn P 2 V = k →
      ∃ V_aff ≤ V, finrank (ZMod 2) V - finrank (ZMod 2) V_aff + degQuotDimOn P 2 V_aff ≤ k ∧
        ¬ ∃ V₁ ≤ V_aff, finrank (ZMod 2) V_aff - finrank (ZMod 2) V₁ ≤ 1 ∧
          degQuotDimOn P 2 V₁ + 1 ≤ degQuotDimOn P 2 V_aff := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro V hk
        by_cases hcut : ∃ V₁ ≤ V, finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 ∧ degQuotDimOn P 2 V₁ + 1 ≤ degQuotDimOn P 2 V
        · obtain ⟨V₁, hle1, hcod1, hdrop⟩ := hcut
          obtain ⟨V_aff, hle2, hbud2, hno⟩ := ih (degQuotDimOn P 2 V₁) (by omega) V₁ rfl
          have h1 := Submodule.finrank_mono hle1; have h2 := Submodule.finrank_mono hle2
          exact ⟨V_aff, le_trans hle2 hle1, by omega, hno⟩
        · exact ⟨V, le_refl V, by omega, hcut⟩
  obtain ⟨V_aff, _, hVaff_bud, hno_cut⟩ := hpeel_d2 (degQuotDim P 2) ⊤ (degQuotDimOn_top P 2)
  rw [finrank_top, Module.finrank_fin_fun] at hVaff_bud
  obtain ⟨projV, hprojV⟩ := LinearMap.exists_leftInverse_of_injective V_aff.subtype (Submodule.ker_subtype V_aff)
  let extAff : ∀ (k : ℕ), (V_aff →ₗ[ZMod 2] ZMod 2) → ZMod 2 → MCAffine (N + k) := fun k L c =>
    ⟨z2ToBool c, fun j => if h : j.1 < N then z2ToBool (L (projV (Pi.single ⟨j.1, h⟩ 1))) else false⟩
  have hextAff_eval : ∀ (k : ℕ) (Pk : MCProgram N k) (L : V_aff →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) (x : V_aff),
      boolToZ2 (extAff k L c).const + ∑ j : Fin (N + k), boolToZ2 ((extAff k L c).mask j) * Pk.wireZ2 j x.1 = L x + c := fun k Pk L c x => by
    dsimp only [extAff]; rw [boolToZ2_z2ToBool]
    have hsum : (∑ j : Fin (N + k), boolToZ2 (if h : j.1 < N then z2ToBool (L (projV (Pi.single ⟨j.1, h⟩ 1))) else false) *
          Pk.wireZ2 j x.1) = L x := by
      calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + k) => j.1 < N),
                boolToZ2 (if h : j.1 < N then z2ToBool (L (projV (Pi.single ⟨j.1, h⟩ 1))) else false) * Pk.wireZ2 j x.1 := by
              symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by have hn : ¬ j.1 < N := (by simpa using hj); simp [hn, boolToZ2]
        _ = ∑ i : Fin N, L (projV (Pi.single i 1)) * x.1 i :=
              Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun i _ => ⟨⟨i.1, by omega⟩, by simp [i.isLt], Fin.ext rfl⟩)
                (fun j hj => by have hlt : j.1 < N := (Finset.mem_filter.mp hj).2; simp only [hlt, ↓reduceDIte, boolToZ2_z2ToBool]; congr 1; exact mcProgram_input_wire_eq Pk ⟨j.1, hlt⟩ x.1)
        _ = L (projV (∑ i : Fin N, x.1 i • Pi.single i (1 : ZMod 2))) := by
              rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_eq_mul, mul_comm]
        _ = L (projV x.1) := by
              congr 2; ext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
              · intro hm; exact absurd (Finset.mem_univ i) hm
        _ = L x := by have hpx : projV x.1 = x := LinearMap.congr_fun hprojV x; rw [hpx]
    rw [hsum, add_comm]
  have hbf : boolToZ2 false = 0 := rfl; have hbt : boolToZ2 true = 1 := rfl
  have hlt_pres : ∀ (k : ℕ) (Pk : MCProgram N k) (gate_k : MCGate N k),
      IsDeg3OrUnstructured22ProgramOn Pk V_aff → ∀ (g : ℕ) (hgk : g < k),
        ∃ A₁ A₂ : MCAffine (N + g),
          (∀ x : V_aff, (MCProgram.gate Pk gate_k).wireZ2 ⟨N + g, by omega⟩ x.1 =
            (boolToZ2 A₁.const + ∑ j : Fin (N + g), boolToZ2 (A₁.mask j) * (MCProgram.gate Pk gate_k).wireZ2 ⟨j.1, by omega⟩ x.1) *
            (boolToZ2 A₂.const + ∑ j : Fin (N + g), boolToZ2 (A₂.mask j) * (MCProgram.gate Pk gate_k).wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
          ((IsDegLe 3 (fun x : V_aff => (MCProgram.gate Pk gate_k).wireZ2 ⟨N + g, by omega⟩ x.1) ∧
            IsDegLe 3 (fun x : V_aff => boolToZ2 A₁.const + ∑ j : Fin (N + g), boolToZ2 (A₁.mask j) * (MCProgram.gate Pk gate_k).wireZ2 ⟨j.1, by omega⟩ x.1) ∧
            IsDegLe 3 (fun x : V_aff => boolToZ2 A₂.const + ∑ j : Fin (N + g), boolToZ2 (A₂.mask j) * (MCProgram.gate Pk gate_k).wireZ2 ⟨j.1, by omega⟩ x.1)) ∨
           (IsDegLe 2 (fun x : V_aff => boolToZ2 A₁.const + ∑ j : Fin (N + g), boolToZ2 (A₁.mask j) * (MCProgram.gate Pk gate_k).wireZ2 ⟨j.1, by omega⟩ x.1) ∧
            IsDegLe 2 (fun x : V_aff => boolToZ2 A₂.const + ∑ j : Fin (N + g), boolToZ2 (A₂.mask j) * (MCProgram.gate Pk gate_k).wireZ2 ⟨j.1, by omega⟩ x.1))) := fun k Pk gate_k h22k g hgk => by
    obtain ⟨A₁, A₂, hgt', hbr'⟩ := h22k g hgk
    have hw_eq : ∀ (j : Fin (N + g)) (x : Fin N → ZMod 2), (MCProgram.gate Pk gate_k).wireZ2 ⟨j.1, by omega⟩ x = Pk.wireZ2 ⟨j.1, by omega⟩ x :=
      fun j x => mcProgram_wireZ2_castSucc Pk gate_k ⟨j.1, by omega⟩ x
    have hsame : ∀ (M : MCAffine (N + g)),
        (fun x : V_aff => boolToZ2 M.const + ∑ j : Fin (N + g), boolToZ2 (M.mask j) * (MCProgram.gate Pk gate_k).wireZ2 ⟨j.1, by omega⟩ x.1) =
        fun x : V_aff => boolToZ2 M.const + ∑ j : Fin (N + g), boolToZ2 (M.mask j) * Pk.wireZ2 ⟨j.1, by omega⟩ x.1 :=
      fun M => funext fun x => by congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hw_eq j x.1]
    have hwg : (fun x : V_aff => (MCProgram.gate Pk gate_k).wireZ2 ⟨N + g, by omega⟩ x.1) = fun x => Pk.wireZ2 ⟨N + g, by omega⟩ x.1 :=
      funext fun x => mcProgram_wireZ2_castSucc Pk gate_k ⟨N + g, by omega⟩ x.1
    exact ⟨A₁, A₂, fun x => by rw [congrFun hwg x, hgt' x]; simp_rw [hw_eq _ x.1], by rw [hwg, hsame A₁, hsame A₂]; exact hbr'⟩
  -- Step 2: Build `P_mid : MCProgram N m` inductively on `k ≤ m` with invertible `(fwd, bwd)`.
  have hbuild : ∀ (k : ℕ) (hkm : k ≤ m),
      ∃ (Pk : MCProgram N k) (fwd bwd : Fin (N + k) → MCAffine (N + k)),
        (∀ i : Fin (N + k), ∀ x : V_aff, P.wireZ2 ⟨i.1, by omega⟩ x.1 = boolToZ2 (fwd i).const + ∑ j : Fin (N + k), boolToZ2 ((fwd i).mask j) * Pk.wireZ2 j x.1) ∧
        (∀ i : Fin (N + k), ∀ x : V_aff, Pk.wireZ2 i x.1 = boolToZ2 (bwd i).const + ∑ j : Fin (N + k), boolToZ2 ((bwd i).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
        IsDeg3OrUnstructured22ProgramOn Pk V_aff ∧
        ∀ (g : ℕ) (hg : g < k),
          (IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) ∨
           ∃ L₁ L₂ : MCAffine (N + g),
             (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g, by omega⟩ x =
               (boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
               (boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
             (IsDegLe 1 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∨
              IsDegLe 1 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))) →
          IsDegLe 3 (fun x : V_aff => Pk.wireZ2 ⟨N + g, by omega⟩ x.1) := by
    intro k; induction k with
    | zero =>
        intro _; let idA : Fin (N + 0) → MCAffine (N + 0) := fun i => ⟨false, fun j => decide (j = i)⟩
        have hid : ∀ (Q : MCProgram N 0) (i : Fin (N + 0)) (x : V_aff),
            boolToZ2 (idA i).const + ∑ j : Fin (N + 0), boolToZ2 ((idA i).mask j) * Q.wireZ2 j x.1 = Q.wireZ2 i x.1 := fun Q i x => by
          dsimp only [idA]; rw [hbf, zero_add, Finset.sum_eq_single i]
          · simp [hbt]
          · intro j _ hji; simp [hji, hbf]
          · intro hm; exact absurd (Finset.mem_univ i) hm
        refine ⟨MCProgram.empty, idA, idA, fun i x => ?_, fun i x => ?_, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
        · rw [hid, mcProgram_input_wire_eq P ⟨i.1, i.isLt⟩ x.1, mcProgram_input_wire_eq MCProgram.empty ⟨i.1, i.isLt⟩ x.1]
        · rw [mcProgram_input_wire_eq MCProgram.empty ⟨i.1, i.isLt⟩ x.1]; dsimp only [idA]; rw [hbf, zero_add, Finset.sum_eq_single i]
          · simp [hbt, mcProgram_input_wire_eq P ⟨i.1, i.isLt⟩ x.1]
          · intro j _ hji; simp [hji, hbf]
          · intro hm; exact absurd (Finset.mem_univ i) hm
    | succ k ih =>
        intro hkm; obtain ⟨Pk, fwd, bwd, hfwd, hbwd, h22k, hgoodk⟩ := ih (by omega)
        let liftA : MCAffine (N + k) → MCAffine (N + (k + 1)) := fun M => ⟨M.const, fun j => if h : j.1 < N + k then M.mask ⟨j.1, h⟩ else false⟩
        have hlift_eval : ∀ (M : MCAffine (N + k)) (w : Fin (N + (k + 1)) → ZMod 2),
            boolToZ2 (liftA M).const + ∑ j : Fin (N + (k + 1)), boolToZ2 ((liftA M).mask j) * w j =
              boolToZ2 M.const + ∑ j : Fin (N + k), boolToZ2 (M.mask j) * w ⟨j.1, by omega⟩ := fun M w => by
          dsimp only [liftA]; congr 1
          calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + (k + 1)) => j.1 < N + k),
                    boolToZ2 (if h : j.1 < N + k then M.mask ⟨j.1, h⟩ else false) * w j := by
                  symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by have hn : ¬ j.1 < N + k := (by simpa using hj); simp [hn, hbf]
            _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
                  (fun j hj => by have hlt : j.1 < N + k := (Finset.mem_filter.mp hj).2; simp [hlt])
        by_cases haff_k : ∃ L₁ L₂ : MCAffine (N + k),
            (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + k, by omega⟩ x =
              (boolToZ2 L₁.const + ∑ j : Fin (N + k), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
              (boolToZ2 L₂.const + ∑ j : Fin (N + k), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
            (IsDegLe 1 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + k), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∨
             IsDegLe 1 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + k), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))
        · -- Case A: Gate `k` is affine-stepped `w_k = (L + c) * v`. Absorb into `(1, 1)` gate `L * (L' + c')`!
          obtain ⟨L₁, L₂, hgt, h1⟩ := haff_k
          obtain ⟨M₁, M₂, hmgt, hm1⟩ : ∃ (M₁ M₂ : MCAffine (N + k)),
              (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + k, by omega⟩ x =
                (boolToZ2 M₁.const + ∑ j : Fin (N + k), boolToZ2 (M₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
                (boolToZ2 M₂.const + ∑ j : Fin (N + k), boolToZ2 (M₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
              IsDegLe 1 (fun x : V_aff => boolToZ2 M₁.const + ∑ j : Fin (N + k), boolToZ2 (M₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) :=
            h1.elim (fun hu1 => ⟨L₁, L₂, hgt, isDegLe_comp_add (fun x : V_aff => x.1) (fun _ _ => rfl) hu1⟩)
              (fun hv1 => ⟨L₂, L₁, fun x => by rw [hgt x, mul_comm], isDegLe_comp_add (fun x : V_aff => x.1) (fun _ _ => rfl) hv1⟩)
          obtain ⟨L, c, hLc⟩ := (isDegLe_one_iff_affine _).mp hm1
          let v : V_aff → ZMod 2 := fun x => boolToZ2 M₂.const + ∑ j : Fin (N + k), boolToZ2 (M₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1
          let f : V_aff → ZMod 2 := fun x => L x * v x
          have hf_deg2 : IsDegLe 2 f := by
            by_contra hnot2; apply hno_cut
            let V₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := (LinearMap.ker L).map V_aff.subtype
            have hle : V₁ ≤ V_aff := by rintro _ ⟨z, _, rfl⟩; exact z.2
            have hcod1 : finrank (ZMod 2) V_aff - finrank (ZMod 2) V₁ ≤ 1 := by
              have hdim : finrank (ZMod 2) V₁ = finrank (ZMod 2) (LinearMap.ker L) := Submodule.finrank_map_subtype_eq V_aff (LinearMap.ker L)
              have hrn := LinearMap.finrank_range_add_finrank_ker L
              have hrg : finrank (ZMod 2) (LinearMap.range L) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range L); rwa [Module.finrank_self] at this
              omega
            have hf_V1 : IsDegLe 2 (fun x : V₁ => f (Submodule.inclusion hle x)) := by
              have h0 : (fun x : V₁ => f (Submodule.inclusion hle x)) = fun _ => 0 := funext fun x => by
                dsimp only [f]; rcases x.2 with ⟨z, hz, hzx⟩; rw [show Submodule.inclusion hle x = z from Subtype.ext hzx.symm, hz, zero_mul]
              rw [h0]; exact isDegLe_const 2 0
            have hf_mem := shifted_gate_mem_wire_quot_span P V_aff (degLeSubmodule V_aff 2) (fun c' => isDegLe_const 2 c') ⟨k, by omega⟩ M₁ M₂ c 0 (fun x => hmgt x.1)
            have hf_eq_sh : f = fun z : V_aff => ((boolToZ2 M₁.const + ∑ j : Fin (N + k), boolToZ2 (M₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + c) * (v z + 0) :=
              funext fun z => by dsimp only [f]; rw [hLc z, add_assoc, zmod2_add_self, add_zero, add_zero]
            rw [← hf_eq_sh] at hf_mem; exact ⟨V₁, hle, hcod1, degQuotDimOn_strict_drop_span P 2 hle f hf_mem hnot2 hf_V1⟩
          obtain ⟨L', c', hLv_eq⟩ := lin_mul_isDegLe2_eq_lin_mul_aff L v hf_deg2
          let gate_k : MCGate N k := ⟨extAff k L 0, extAff k L' c'⟩; let Pk1 : MCProgram N (k + 1) := MCProgram.gate Pk gate_k
          have hwire_lt : ∀ (j : Fin (N + k)) (x : Fin N → ZMod 2), Pk1.wireZ2 ⟨j.1, by omega⟩ x = Pk.wireZ2 j x := fun j x => mcProgram_wireZ2_castSucc Pk gate_k j x
          have hwire_top : ∀ x : V_aff, Pk1.wireZ2 ⟨N + k, by omega⟩ x.1 = L x * (L' x + c') := fun x => by
            have h1 := mcProgram_wireZ2_last Pk gate_k x.1
            change Pk1.wireZ2 (Fin.last (N + k)) x.1 = L x * (L' x + c')
            dsimp only [Pk1, gate_k] at h1 ⊢; rw [h1, hextAff_eval k Pk L 0 x, add_zero, hextAff_eval k Pk L' c' x]
          have hPk1_eq_P : ∀ x : V_aff, Pk1.wireZ2 ⟨N + k, by omega⟩ x.1 = P.wireZ2 ⟨N + k, by omega⟩ x.1 + c * v x := fun x => by
            rw [hwire_top x, ← hLv_eq x, hmgt x.1, hLc x]; dsimp only [v]
            have hrearr : ∀ a b d : ZMod 2, a * d = (a + b) * d + b * d := fun a b d => by
              calc a * d = a * d + (b * d + b * d) := by rw [zmod2_add_self, add_zero]
                _ = (a + b) * d + b * d := by ring
            exact hrearr _ _ _
          let M₂_fwd : MCAffine (N + k) := composeMCAffine M₂ fwd
          let mkTop : MCAffine (N + k) → MCAffine (N + (k + 1)) := fun M =>
            ⟨z2ToBool (c * boolToZ2 M.const), fun j => if h : j.1 < N + k then z2ToBool (c * boolToZ2 (M.mask ⟨j.1, h⟩)) else true⟩
          have htop_eval : ∀ (M : MCAffine (N + k)) (w : Fin (N + (k + 1)) → ZMod 2),
              boolToZ2 (mkTop M).const + ∑ j : Fin (N + (k + 1)), boolToZ2 ((mkTop M).mask j) * w j =
                w ⟨N + k, by omega⟩ + c * (boolToZ2 M.const + ∑ j : Fin (N + k), boolToZ2 (M.mask j) * w ⟨j.1, by omega⟩) := fun M w => by
            dsimp only [mkTop]; rw [boolToZ2_z2ToBool]; change c * boolToZ2 M.const + ∑ j : Fin ((N + k) + 1), _ = _; rw [Fin.sum_univ_castSucc]
            have hlast : ¬ (Fin.last (N + k)).1 < N + k := by simp
            simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, hlast, boolToZ2_z2ToBool, hbt, one_mul, Fin.eta]
            have h1 : w (Fin.last (N + k)) = w ⟨N + k, by omega⟩ := rfl
            have h2 : ∀ x : Fin (N + k), w x.castSucc = w ⟨x.1, by omega⟩ := fun _ => rfl
            simp_rw [h1, h2, mul_add, Finset.mul_sum, mul_assoc]; ring
          refine ⟨Pk1, fun i => if h : i.1 < N + k then liftA (fwd ⟨i.1, h⟩) else mkTop M₂_fwd,
            fun i => if h : i.1 < N + k then liftA (bwd ⟨i.1, h⟩) else mkTop M₂, ?_, ?_, ?_, ?_⟩
          · intro i x; dsimp only; split_ifs with hi
            · rw [hlift_eval, hfwd ⟨i.1, hi⟩ x]; congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hwire_lt j x.1]
            · have hidx : (⟨i.1, by omega⟩ : Fin (N + m)) = ⟨N + k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
              rw [hidx, htop_eval M₂_fwd]
              have hv_eq : boolToZ2 M₂_fwd.const + ∑ j : Fin (N + k), boolToZ2 (M₂_fwd.mask j) * Pk1.wireZ2 ⟨j.1, by omega⟩ x.1 = v x := by
                have h1 : (∑ j : Fin (N + k), boolToZ2 (M₂_fwd.mask j) * Pk1.wireZ2 ⟨j.1, by omega⟩ x.1) = ∑ j : Fin (N + k), boolToZ2 (M₂_fwd.mask j) * Pk.wireZ2 j x.1 :=
                  Finset.sum_congr rfl fun j _ => by rw [hwire_lt j x.1]
                rw [h1, composeMCAffine_eval M₂ fwd (fun j => Pk.wireZ2 j x.1)]; dsimp only [v]; congr 1; exact Finset.sum_congr rfl fun j _ => by rw [← hfwd j x]
              rw [hv_eq, hPk1_eq_P x, add_assoc, zmod2_add_self, add_zero]
          · intro i x; dsimp only; split_ifs with hi
            · rw [hlift_eval, ← hbwd ⟨i.1, hi⟩ x]; exact hwire_lt ⟨i.1, hi⟩ x.1
            · rw [show i = ⟨N + k, by omega⟩ from Fin.ext (by have := i.isLt; dsimp only; omega), htop_eval M₂, hPk1_eq_P x]
          · intro g hg; by_cases hgk : g < k
            · exact hlt_pres k Pk gate_k h22k g hgk
            · have hgk_eq : g = k := by omega
              subst g
              have hEval : ∀ (L₀ : V_aff →ₗ[ZMod 2] ZMod 2) (c₀ : ZMod 2),
                  (fun x : V_aff => boolToZ2 (extAff k L₀ c₀).const + ∑ j : Fin (N + k), boolToZ2 ((extAff k L₀ c₀).mask j) * Pk1.wireZ2 ⟨j.1, by omega⟩ x.1) =
                  fun x => L₀ x + c₀ := fun L₀ c₀ => funext fun x => by
                have hs : (∑ j : Fin (N + k), boolToZ2 ((extAff k L₀ c₀).mask j) * Pk1.wireZ2 ⟨j.1, by omega⟩ x.1) =
                    ∑ j : Fin (N + k), boolToZ2 ((extAff k L₀ c₀).mask j) * Pk.wireZ2 j x.1 := Finset.sum_congr rfl fun j _ => by rw [hwire_lt j x.1]
                rw [hs, hextAff_eval k Pk L₀ c₀ x]
              exact ⟨extAff k L 0, extAff k L' c', fun x => by rw [hwire_top x, congrFun (hEval L 0) x, congrFun (hEval L' c') x, add_zero],
                Or.inr ⟨by rw [hEval L 0]; exact isDegLe_add (isDegLe_linear 2 (by omega) L) (isDegLe_const 2 0),
                  by rw [hEval L' c']; exact isDegLe_add (isDegLe_linear 2 (by omega) L') (isDegLe_const 2 c')⟩⟩
          · intro g hg hgood; by_cases hgk : g < k
            · rw [show (fun x : V_aff => Pk1.wireZ2 ⟨N + g, by omega⟩ x.1) = fun x => Pk.wireZ2 ⟨N + g, by omega⟩ x.1 from funext fun x => hwire_lt ⟨N + g, by omega⟩ x.1]
              exact hgoodk g hgk hgood
            · have hgk_eq : g = k := by omega
              subst g; rw [show (fun x : V_aff => Pk1.wireZ2 ⟨N + k, by omega⟩ x.1) = fun x => (L x + 0) * (L' x + c') from funext fun x => by rw [hwire_top x, add_zero]]
              exact isDegLe_mono (by omega : 2 ≤ 3) (isDegLe_aff_mul_aff L L' 0 c')
        · -- Case B: Gate `k` is deg-3 or `(2, 2)`. Preserve `Pk1.wireZ2 (N + k) = P.wireZ2 (N + k)` via `composeMCAffine`!
          obtain ⟨L₁, L₂, hgt, hbr⟩ := hhyb k (by omega)
          have hbr22 : _ ∨ _ := hbr.elim Or.inl (fun h23 => h23.elim Or.inr fun h1 => absurd ⟨L₁, L₂, hgt, h1⟩ haff_k)
          let A₁ := composeMCAffine L₁ fwd; let A₂ := composeMCAffine L₂ fwd
          let gate_k : MCGate N k := ⟨A₁, A₂⟩; let Pk1 : MCProgram N (k + 1) := MCProgram.gate Pk gate_k
          have hwire_lt : ∀ (j : Fin (N + k)) (x : Fin N → ZMod 2), Pk1.wireZ2 ⟨j.1, by omega⟩ x = Pk.wireZ2 j x := fun j x => mcProgram_wireZ2_castSucc Pk gate_k j x
          have hA_eval : ∀ (M : MCAffine (N + k)) (x : V_aff),
              boolToZ2 (composeMCAffine M fwd).const + ∑ j : Fin (N + k), boolToZ2 ((composeMCAffine M fwd).mask j) * Pk.wireZ2 j x.1 =
              boolToZ2 M.const + ∑ j : Fin (N + k), boolToZ2 (M.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 := fun M x => by
            rw [composeMCAffine_eval M fwd (fun j => Pk.wireZ2 j x.1)]; congr 1; exact Finset.sum_congr rfl fun j _ => by rw [← hfwd j x]
          have hwire_top : ∀ x : V_aff, Pk1.wireZ2 ⟨N + k, by omega⟩ x.1 = P.wireZ2 ⟨N + k, by omega⟩ x.1 := fun x => by
            have h1 := mcProgram_wireZ2_last Pk gate_k x.1
            change Pk1.wireZ2 (Fin.last (N + k)) x.1 = _; dsimp only [Pk1, gate_k, A₁, A₂] at h1 ⊢; rw [h1, hA_eval L₁ x, hA_eval L₂ x, hgt x.1]
          let topId : MCAffine (N + (k + 1)) := ⟨false, fun j => decide (j.1 = N + k)⟩
          have htopId_eval : ∀ (w : Fin (N + (k + 1)) → ZMod 2),
              boolToZ2 topId.const + ∑ j : Fin (N + (k + 1)), boolToZ2 (topId.mask j) * w j = w ⟨N + k, by omega⟩ := fun w => by
            dsimp only [topId]; rw [hbf, zero_add, Finset.sum_eq_single ⟨N + k, by omega⟩]
            · simp [hbt]
            · intro j _ hj; have hne : j.1 ≠ N + k := fun h => hj (Fin.ext h); simp [hne, hbf]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          refine ⟨Pk1, fun i => if h : i.1 < N + k then liftA (fwd ⟨i.1, h⟩) else topId,
            fun i => if h : i.1 < N + k then liftA (bwd ⟨i.1, h⟩) else topId, ?_, ?_, ?_, ?_⟩
          · intro i x; dsimp only; split_ifs with hi
            · rw [hlift_eval, hfwd ⟨i.1, hi⟩ x]; congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hwire_lt j x.1]
            · rw [show (⟨i.1, by omega⟩ : Fin (N + m)) = ⟨N + k, by omega⟩ from Fin.ext (by have := i.isLt; dsimp only; omega), htopId_eval, hwire_top x]
          · intro i x; dsimp only; split_ifs with hi
            · rw [hlift_eval, ← hbwd ⟨i.1, hi⟩ x]; exact hwire_lt ⟨i.1, hi⟩ x.1
            · rw [show i = ⟨N + k, by omega⟩ from Fin.ext (by have := i.isLt; dsimp only; omega), htopId_eval, hwire_top x]
          · intro g hg; by_cases hgk : g < k
            · exact hlt_pres k Pk gate_k h22k g hgk
            · have hgk_eq : g = k := by omega
              subst g
              have hev : ∀ (M : MCAffine (N + k)),
                  (fun x : V_aff => boolToZ2 (composeMCAffine M fwd).const + ∑ j : Fin (N + k), boolToZ2 ((composeMCAffine M fwd).mask j) * Pk1.wireZ2 ⟨j.1, by omega⟩ x.1) =
                  fun x : V_aff => boolToZ2 M.const + ∑ j : Fin (N + k), boolToZ2 (M.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 := fun M => funext fun x => by
                have hs : (∑ j : Fin (N + k), boolToZ2 ((composeMCAffine M fwd).mask j) * Pk1.wireZ2 ⟨j.1, by omega⟩ x.1) =
                    ∑ j : Fin (N + k), boolToZ2 ((composeMCAffine M fwd).mask j) * Pk.wireZ2 j x.1 := Finset.sum_congr rfl fun j _ => by rw [hwire_lt j x.1]
                rw [hs, hA_eval M x]
              refine ⟨A₁, A₂, fun x => by rw [hwire_top x, hgt x.1, ← congrFun (hev L₁) x, ← congrFun (hev L₂) x], ?_⟩
              dsimp only [A₁, A₂]; rw [show (fun x : V_aff => Pk1.wireZ2 ⟨N + k, by omega⟩ x.1) = fun x => P.wireZ2 ⟨N + k, by omega⟩ x.1 from funext hwire_top, hev L₁, hev L₂]
              rcases hbr22 with ⟨hw3, hu3, hv3⟩ | ⟨hu2, hv2⟩
              · exact Or.inl ⟨isDegLe_comp_add (fun x : V_aff => x.1) (fun _ _ => rfl) hw3, isDegLe_comp_add (fun x : V_aff => x.1) (fun _ _ => rfl) hu3, isDegLe_comp_add (fun x : V_aff => x.1) (fun _ _ => rfl) hv3⟩
              · exact Or.inr ⟨isDegLe_comp_add (fun x : V_aff => x.1) (fun _ _ => rfl) hu2, isDegLe_comp_add (fun x : V_aff => x.1) (fun _ _ => rfl) hv2⟩
          · intro g hg hgood; by_cases hgk : g < k
            · rw [show (fun x : V_aff => Pk1.wireZ2 ⟨N + g, by omega⟩ x.1) = fun x => Pk.wireZ2 ⟨N + g, by omega⟩ x.1 from funext fun x => hwire_lt ⟨N + g, by omega⟩ x.1]
              exact hgoodk g hgk hgood
            · have hgk_eq : g = k := by omega
              subst g
              rcases hgood with h3 | haff'
              · rw [show (fun x : V_aff => Pk1.wireZ2 ⟨N + k, by omega⟩ x.1) = fun x => P.wireZ2 ⟨N + k, by omega⟩ x.1 from funext hwire_top]
                exact isDegLe_comp_add (fun x : V_aff => x.1) (fun _ _ => rfl) h3
              · exact absurd haff' haff_k
  obtain ⟨P_mid, fwd, bwd, hfwd, hbwd, h22_mid, hgood_mid⟩ := hbuild m (le_refl m)
  -- Step 3: Derive `degQuotDimOn P_mid d V_aff ≤ degQuotDimOn P d V_aff`, `deg4GateCountOn ≤ deg22GateCount`, and `helim`!
  have hdim_le : ∀ d : ℕ, degQuotDimOn P_mid d V_aff ≤ degQuotDimOn P d V_aff := fun d => Submodule.finrank_mono <| Submodule.span_le.mpr fun _ ⟨i, hi⟩ => by
    subst hi
    have hfn : (fun x : V_aff => P_mid.wireZ2 i x.1) = (fun _ : V_aff => boolToZ2 (bwd i).const) +
        ∑ j : Fin (N + m), boolToZ2 ((bwd i).mask j) • (fun x : V_aff => P.wireZ2 j x.1) :=
      funext fun x => by simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; exact hbwd i x
    dsimp only; rw [hfn, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr (isDegLe_const d _), zero_add]
    change (degLeSubmodule V_aff d).mkQ (∑ j : Fin (N + m), _) ∈ _; rw [map_sum]
    exact Submodule.sum_mem _ fun j _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hdim3_le : degQuotDimOn P_mid 3 V_aff ≤ degQuotDim P 3 :=
    le_trans (hdim_le 3) (by rw [← degQuotDimOn_top P 3]; exact degQuotDimOn_le_of_le P 3 le_top)
  have hcnt_le : deg4GateCountOn P_mid V_aff ≤ deg22GateCount P := Finset.card_le_card fun g hg =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h3 => (Finset.mem_filter.mp hg).2 (hgood_mid g.1 g.isLt (Or.inl h3)),
      fun haff => (Finset.mem_filter.mp hg).2 (hgood_mid g.1 g.isLt (Or.inr haff))⟩
  refine ⟨V_aff, P_mid, by have := hdim_le 2; omega, hdim3_le, hcnt_le, h22_mid, fun c₀ α =>
    ⟨c₀ + ∑ j : Fin (N + m), α j * boolToZ2 (fwd j).const, fun i => ∑ j : Fin (N + m), α j * boolToZ2 ((fwd j).mask i), fun x => ?_⟩⟩
  calc c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1
      = c₀ + ∑ j : Fin (N + m), α j * (boolToZ2 (fwd j).const + ∑ i : Fin (N + m), boolToZ2 ((fwd j).mask i) * P_mid.wireZ2 i x.1) := by
        congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hfwd j x]
    _ = _ := by simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [add_assoc]; congr 1; congr 1; exact Finset.sum_comm

/-- Helper composing `peel_affine_stepped_to_22_program`'s elimination map with a degree-3 collapse on `W ≤ V_aff`. -/
private lemma compose_elim_subspace {N m : ℕ} (P P_mid P' : MCProgram N m)
    {W V_aff : Submodule (ZMod 2) (Fin N → ZMod 2)} (hW_le : W ≤ V_aff)
    (helim_mid : ∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
      ∃ (c₁ : ZMod 2) (β₁ : Fin (N + m) → ZMod 2),
        ∀ x : V_aff, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 = c₁ + ∑ j, β₁ j * P_mid.wireZ2 j x.1)
    (helim' : ∀ (c₁ : ZMod 2) (β₁ : Fin (N + m) → ZMod 2),
      IsDegLe 3 (fun x : V_aff => c₁ + ∑ j : Fin (N + m), β₁ j * P_mid.wireZ2 j x.1) →
      ∃ (c₂ : ZMod 2) (β₂ : Fin (N + m) → ZMod 2),
        ∀ x : W, c₁ + ∑ j, β₁ j * P_mid.wireZ2 j x.1 = c₂ + ∑ j, β₂ j * P'.wireZ2 j x.1) :
    ∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
      IsDegLe 3 (fun x : Fin N → ZMod 2 => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
      ∃ (c₂ : ZMod 2) (β₂ : Fin (N + m) → ZMod 2),
        ∀ x : W, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 = c₂ + ∑ j, β₂ j * P'.wireZ2 j x.1 := fun c₀ α h3 => by
  obtain ⟨c₁, β₁, hβ₁⟩ := helim_mid c₀ α
  have h3_mid : IsDegLe 3 (fun x : V_aff => c₁ + ∑ j, β₁ j * P_mid.wireZ2 j x.1) := by
    have hfn : (fun x : V_aff => c₁ + ∑ j, β₁ j * P_mid.wireZ2 j x.1) =
        fun x : V_aff => c₀ + ∑ j, α j * P.wireZ2 j x.1 := funext fun x => (hβ₁ x).symm
    rw [hfn]; exact isDegLe_comp_add (fun x : V_aff => x.1) (fun _ _ => rfl) h3
  obtain ⟨c₂, β₂, hβ₂⟩ := helim' c₁ β₁ h3_mid
  exact ⟨c₂, β₂, fun x => by rw [hβ₁ ⟨x.1, hW_le x.2⟩, hβ₂ x]⟩

/-- **`[FRONT B HEADLINE 8 — FULL HYBRID (2, 2) ARBITRARY-RANK + UNBOUNDED-DEGREE (1, 3)+ MM_n]`:**
Unifies unbounded-degree `(1, 3)+` affine-stepped gates AND `≤ t₄` arbitrary-rank `(2, 2)` deg-4 gates
under `IsHybrid22AndAffineSteppedProgram` (subject to its per-gate semantic restrictions) with **ZERO extra cuts** for
the affine-stepped gates:
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_2(C) + 2 t_4^2 + 3 t_4}\rfloor}\right)
  \;\le\; 3150 \cdot C.\mathrm{mcSize}. $$ -/
theorem track36_hybrid_22_and_affine_stepped_mm {n t₄ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (hhyb : IsHybrid22AndAffineSteppedProgram C.program)
    (hcnt : deg22GateCount C.program ≤ t₄) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄)) ≤ 3150 * C.mcSize := by
  obtain ⟨V_aff, P_mid, hVaff_bud, _, hcnt_mid, h22_mid, helim_mid⟩ := peel_affine_stepped_to_22_program C.program hhyb
  obtain ⟨W₁, P', hW₁_le, hW₁_codim, hP'_deg3, hP'_dim, _, helim'⟩ :=
    unstructured_deg4_collapse_to_deg3_subspace_on P_mid V_aff h22_mid (le_trans hcnt_mid hcnt)
  have h1 : finrank (ZMod 2) V_aff ≤ n * n + n * n := by have := Submodule.finrank_le V_aff; rwa [Module.finrank_fin_fun] at this
  have h2 := Submodule.finrank_mono hW₁_le
  exact mm_tensor_rank_of_deg3_collapse C hcomp W₁ P' hP'_deg3 (by omega)
    (compose_elim_subspace C.program P_mid P' hW₁_le helim_mid helim')

/-- **`[FRONT B HEADLINE 9 — HYBRID (2, 2) + (1, 3)+ QUOTIENT-DIMENSION degQuotDim 3 ≤ t₄ MM_n]`:** -/
theorem track36_hybrid_22_and_affine_stepped_quotient_dim_mm {n t₄ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (hhyb : IsHybrid22AndAffineSteppedProgram C.program)
    (hdim3 : degQuotDim C.program 3 ≤ t₄) :
    f2MMTensorRank (n - Nat.sqrt (2 * degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄)) ≤ 3150 * C.mcSize := by
  obtain ⟨V_aff, P_mid, hVaff_bud, hdim3_mid, _, h22_mid, helim_mid⟩ := peel_affine_stepped_to_22_program C.program hhyb
  obtain ⟨W₂, P', d_diff, hW₂_le, hd_le, _, hW₂_codim, hP'_deg3, hP'_dim, _, helim'⟩ :=
    quotient_dim_deg4_collapse_to_deg3_subspace P_mid V_aff h22_mid (le_trans hdim3_mid hdim3)
  have h1 : finrank (ZMod 2) V_aff ≤ n * n + n * n := by have := Submodule.finrank_le V_aff; rwa [Module.finrank_fin_fun] at this
  have h2 := Submodule.finrank_mono hW₂_le
  exact mm_tensor_rank_of_deg3_collapse C hcomp W₂ P' hP'_deg3 (by omega)
    (compose_elim_subspace C.program P_mid P' hW₂_le helim_mid helim')

/-- **`[FRONT B HEADLINE 10 — FULL HYBRID (2, 2) + (1, 3)+ MATRIX SQUARING AT SHARP 5/4 n²]`:** -/
theorem track36_hybrid_22_and_affine_stepped_matsq_quarter_nsq {n t₄ : ℕ}
    (C : MCCircuit (n * n) (n * n)) (hcomp : C.computes (f2MatSq n))
    (hhyb : IsHybrid22AndAffineSteppedProgram C.program)
    (hcnt : deg22GateCount C.program ≤ t₄) :
    f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄)) ≤ 3150 * C.mcSize := by
  obtain ⟨V_aff, P_mid, hVaff_bud, _, hcnt_mid, h22_mid, helim_mid⟩ := peel_affine_stepped_to_22_program C.program hhyb
  obtain ⟨W₁, P', hW₁_le, hW₁_codim, hP'_deg3, hP'_dim, _, helim'⟩ :=
    unstructured_deg4_collapse_to_deg3_subspace_on P_mid V_aff h22_mid (le_trans hcnt_mid hcnt)
  have h1 : finrank (ZMod 2) V_aff ≤ n * n := by have := Submodule.finrank_le V_aff; rwa [Module.finrank_fin_fun] at this
  have h2 := Submodule.finrank_mono hW₁_le
  exact matsq_tensor_rank_of_deg3_collapse C hcomp W₁ P' hP'_deg3 (by omega)
    (compose_elim_subspace C.program P_mid P' hW₁_le helim_mid helim')
    (fun U hU => offdiag_diagonal_extraction_beyond_nsq U hU)

/-- **`[FRONT B COMPANION — HYBRID (2, 2) + (1, 3)+ QUOTIENT-DIMENSION MATRIX SQUARING AT 5/4 n²]`:** -/
theorem track36_hybrid_22_and_affine_stepped_quotient_dim_matsq {n t₄ : ℕ}
    (C : MCCircuit (n * n) (n * n)) (hcomp : C.computes (f2MatSq n))
    (hhyb : IsHybrid22AndAffineSteppedProgram C.program)
    (hdim3 : degQuotDim C.program 3 ≤ t₄) :
    f2MMTensorRank (n / 2 - Nat.sqrt (2 * degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄)) ≤ 3150 * C.mcSize := by
  obtain ⟨V_aff, P_mid, hVaff_bud, hdim3_mid, _, h22_mid, helim_mid⟩ := peel_affine_stepped_to_22_program C.program hhyb
  obtain ⟨W₂, P', d_diff, hW₂_le, hd_le, _, hW₂_codim, hP'_deg3, hP'_dim, _, helim'⟩ :=
    quotient_dim_deg4_collapse_to_deg3_subspace P_mid V_aff h22_mid (le_trans hdim3_mid hdim3)
  have h1 : finrank (ZMod 2) V_aff ≤ n * n := by have := Submodule.finrank_le V_aff; rwa [Module.finrank_fin_fun] at this
  have h2 := Submodule.finrank_mono hW₂_le
  exact matsq_tensor_rank_of_deg3_collapse C hcomp W₂ P' hP'_deg3 (by omega)
    (compose_elim_subspace C.program P_mid P' hW₂_le helim_mid helim')
    (fun U hU => offdiag_diagonal_extraction_beyond_nsq U hU)

end FrontBUnification


end QuotientDimDeg5Koszul.Proofs
