module

public import RectAvoidAndHyperbolicGrowth.ExactRectAvoid
public import RectAvoidAndHyperbolicGrowth.FqQ5WStar

/-!
# Upgraded Non-Vacuous `𝔽₄`-Sound `Res(⊕)` Seam Conservation & Rectangular Lower Bounds

Self-contained pure-Mathlib4 proofs of:
- `res_xor_f4_tblock_q5_seam_cover_ge_268` (`≥ 268 · 257^{t - 1}`, paired with kernel non-vacuity)
- `res_xor_f4_rect_matmul_m3_upgraded_width_and_count` (universal `3 ≤ m < b` `+1` codimension lift)
- `res_xor_f4_matmul_m3_exact_threshold` (`m = 3, b ≥ 4` lower bounds paired with exact avoiding codim `= b`)
- `res_xor_f4_matmul_35_exact_lb` (`(3, 5)` `5 / 32 / 1,024`)
- `res_xor_f4_matmul_45_upgraded_lb` (`(4, 5)` `4 / 16 / 256`)
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RectAvoidAndHyperbolicGrowth.Proofs

open scoped BigOperators Matrix
open Module Submodule


section Section3FrontCResXorUpgrades

open Classical in
/-- **`[FRONT C.1]` Upgraded `t`-Block `Q_5` `𝔽₄`-Sound `Res(⊕)` First-Capture Seam Cover (`≥ 268 · 257^{t - 1}`),
Paired With Kernel Non-Vacuity Witness:**
Upgrades `res_xor_f4_tblock_q5_seam_cover_ge` (`267 · 257^{t - 1}`) using
`hyperbolic_b5_f4_cover_ge_268`, and invokes `exists_satisfiable_confined_tblock_seam_refutation`
at `b = 5` to certify 100% non-vacuity inside the Lean kernel! -/
theorem res_xor_f4_tblock_q5_seam_cover_ge_268 {t : ℕ} (ht : 1 ≤ t) :
    (∀ {n : ℕ} (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n)))
      (_hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation n Clauses)
      (π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin 5 → F4) × (Fin 5 → F4))),
      (∀ f : Fin t → (Fin 5 → F4) × (Fin 5 → F4),
        (∀ i : Fin t, hyperbolicQ F4 5 (f i) = 0) → ∃ z ∈ variety F4 F, π z = f) →
      (∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
        ∀ z ∈ sheet F4 pf.lines[u.1], ∀ i : Fin t, hyperbolicQ F4 5 (π z i) = 0) →
      268 * 257 ^ (t - 1) ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
        IsFirstCaptureSeamStep F4 F pf.lines u.1).card) ∧
    (let n := 4 * (t * 5) + 1
     ∃ (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n)))
       (_hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation n Clauses)
       (π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin 5 → F4) × (Fin 5 → F4))),
       variety (ZMod 2) F = ∅ ∧
       (∀ f : Fin t → (Fin 5 → F4) × (Fin 5 → F4),
         (∀ i : Fin t, hyperbolicQ F4 5 (f i) = 0) → ∃ z ∈ variety F4 F, π z = f) ∧
       (∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
         ∀ z ∈ sheet F4 pf.lines[u.1], ∀ i : Fin t, hyperbolicQ F4 5 (π z i) = 0)) := by
  classical
  refine ⟨fun F Clauses hsound pf π hsurj_var hconf => ?_,
    exists_satisfiable_confined_tblock_seam_refutation ht (by omega : 1 ≤ 5)⟩
  let I : Finset (Fin pf.lines.length) := Finset.univ.filter fun u =>
    IsFirstCaptureSeamStep F4 F pf.lines u.1
  have hpick : ∀ u : Fin pf.lines.length, ∃ z₀ : Fin _ → F4, u ∈ I → z₀ ∈ sheet F4 pf.lines[u.1] := fun u => by
    by_cases hu : u ∈ I
    · obtain ⟨_, _, z₀, _, hz₀, _⟩ := (Finset.mem_filter.mp hu).2; exact ⟨z₀, fun _ => hz₀⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose z₀ hz₀ using hpick
  have hlb := hyperbolic_prod_cover_lb_general (K := F4) ⟨F4.omega, F4.omega_ne_zero, F4.omega_ne_one⟩
    (b := 5) (by omega) (L := 268) hyperbolic_b5_f4_cover_ge_268 t ht I
    (fun u => π (z₀ u)) (fun u => (clauseDir F4 pf.lines[u.1]).map π)
    (fun u hu w hw i => by
      rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
      have hzv : z₀ u + v ∈ sheet F4 pf.lines[u.1] := by
        rw [(sheet_eq_affine_and_codim_invariance F4 pf.lines[u.1]).1 (z₀ u) (hz₀ u hu)]; simpa using hv
      rw [show π (z₀ u) i + π v i = π (z₀ u + v) i by simp [map_add]]
      exact hconf u (Finset.mem_filter.mp hu).2 (z₀ u + v) hzv i)
    (fun f hf => by
      obtain ⟨z, hzV, rfl⟩ := hsurj_var f hf
      obtain ⟨u, hu, p₀, q₀, _, _, _, _, _, hbin, hleak, _, hmin⟩ := seam_conservation_cover F4 F Clauses hsound pf z hzV
      let uFin : Fin pf.lines.length := ⟨u, hu⟩
      have huI : uFin ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨p₀, q₀, hbin⟩, hu, z, hzV, hleak.1.2, hmin⟩⟩
      refine ⟨uFin, huI, ?_⟩
      have hdiff : z - z₀ uFin ∈ clauseDir F4 pf.lines[uFin.1] :=
        ((sheet_eq_affine_and_codim_invariance F4 pf.lines[uFin.1]).1 (z₀ uFin) (hz₀ uFin huI) z).mp hleak.1.2
      rw [← map_sub]; exact Submodule.mem_map_of_mem hdiff)
  have h257 : Fintype.card F4 ^ (5 - 1) + 1 = 257 := by rw [F4.card_eq_four]; norm_num
  rwa [h257] at hlb

open Classical in
/-- **`[FRONT C.2]` Upgraded General-`(m, b)` (`3 ≤ m < b`) `𝔽₄`-Sound `Res(⊕)` Rectangular Lower Bounds:**
Upgrades `res_xor_f4_rect_matmul_unconditional_width_and_count` and
`res_xor_f4_rect_matmul_f4_cover_ge_four_pow` by `+1` codimension across EVERY `3 ≤ m < b`:
1. Every `𝔽₄`-sound input clause `C ∈ Clauses` with `(sheet F4 C).Nonempty` has **codimension
   `≥ b - m + 3`** and **width `C.length ≥ b - m + 3`**;
2. Every `Res(⊕)` refutation `pf` has **at least `2^{b - m + 3}` input-clause line indices**;
3. Every `𝔽₄`-domain cover by sheets avoiding clause-dependent targets `T_α` has **at least
   `4^{b - m + 3}` sheets**! -/
theorem res_xor_f4_rect_matmul_m3_upgraded_width_and_count {m b : ℕ}
    (hm : 3 ≤ m) (hmb : m < b) :
    (∀ (Clauses : Set (List (LinLit (2 * m * b)))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := m) (b := b) (by omega)} Clauses →
      ∀ (pf : GhostRefutation (2 * m * b) Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty →
          b - m + 3 ≤ 2 * m * b - finrank F4 (clauseDir F4 C) ∧ b - m + 3 ≤ C.length) ∧
        2 ^ (b - m + 3) ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
          pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit (2 * m * b))),
      (∀ α ∈ I, ∃ T : Matrix (Fin m) (Fin m) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 m b z).1 * (vecToMatPairEquiv F4 m b z).2ᵀ ≠ T) →
      (∀ z : Fin (2 * m * b) → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      4 ^ (b - m + 3) ≤ I.card) := by
  classical
  let e := vecToMatPairEquiv F4 m b
  refine ⟨fun Clauses hsound pf => ?_, fun I C havoid hcover => ?_⟩
  · let T₀ : Matrix (Fin m) (Fin m) F4 := Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ F4.omega
    have hT00 : T₀ ⟨0, by omega⟩ ⟨0, by omega⟩ = F4.omega := by simp [T₀, Matrix.single]
    have hcod_ge : ∀ C ∈ Clauses, (sheet F4 C).Nonempty →
        b - m + 3 ≤ 2 * m * b - finrank F4 (clauseDir F4 C) ∧ b - m + 3 ≤ C.length := fun C hC ⟨z₀, hz₀⟩ => by
      have hcod_ub : 2 * m * b - finrank F4 (clauseDir F4 C) ≤ C.length :=
        (sheet_eq_affine_and_codim_invariance F4 C).2.1
      have hdim_le : finrank F4 (clauseDir F4 C) + (b - m + 3) ≤ 2 * m * b := by
        by_contra hgt; push Not at hgt
        have hcod_le : 2 * m * b - (b - m + 2) ≤ finrank F4 ((clauseDir F4 C).map e.toLinearMap) := by
          rw [LinearEquiv.finrank_map_eq]; omega
        obtain ⟨w, hw, hEq⟩ := matmul_surjective_of_codim_le_b_sub_m_add_2 hm hmb
          (e z₀) ((clauseDir F4 C).map e.toLinearMap) hcod_le T₀
        rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
        have hz_mem : z₀ + v ∈ sheet F4 C := by
          rw [(sheet_eq_affine_and_codim_invariance F4 C).1 z₀ hz₀]; simpa using hv
        have hz_var : z₀ + v ∈ variety F4 {rectMatmulUnsatPoly (m := m) (b := b) (by omega)} :=
          rectMatmulUnsatPoly_f4_contains_fiber (m := m) (b := b) (by omega) T₀ hT00 (z₀ + v)
            (by simpa [e, map_add] using hEq)
        have hdisj := hsound C hC
        have : z₀ + v ∈ sheet F4 C ∩ variety F4 {rectMatmulUnsatPoly (m := m) (b := b) (by omega)} := ⟨hz_mem, hz_var⟩
        rw [hdisj] at this; exact this
      have hcod : b - m + 3 ≤ 2 * m * b - finrank F4 (clauseDir F4 C) := by omega
      exact ⟨hcod, hcod.trans hcod_ub⟩
    refine ⟨hcod_ge, ?_⟩
    let I : Finset (Fin pf.lines.length) := Finset.univ.filter fun u => pf.lines[u.1] ∈ Clauses
    let S : Fin pf.lines.length → Finset (Fin (2 * m * b) → ZMod 2) := fun u =>
      Finset.univ.filter fun x => x ∈ sheet (ZMod 2) pf.lines[u.1]
    have hcov : (Finset.univ : Finset (Fin (2 * m * b) → ZMod 2)) ⊆ I.biUnion S := fun x _ => by
      obtain ⟨u, huC, hxu⟩ := refutation_inputClauses_cover_bool pf x
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩⟩
    have hcard_le : ∀ u ∈ I, (S u).card * 2 ^ (b - m + 3) ≤ 2 ^ (2 * m * b) := fun u hu => by
      have huC : pf.lines[u.1] ∈ Clauses := (Finset.mem_filter.mp hu).2
      by_cases hne2 : (S u).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne2
        have hx₀S : x₀ ∈ sheet (ZMod 2) pf.lines[u.1] := (Finset.mem_filter.mp hx₀).2
        have hne4 : (sheet F4 pf.lines[u.1]).Nonempty := ⟨fun i => algebraMap (ZMod 2) F4 (x₀ i), fun l hl => by
          have h0 : ∑ i, l.coeff i * x₀ i = l.rhs + 1 := by simpa [isFalsified, evalLin] using hx₀S l hl
          change ∑ i, algebraMap (ZMod 2) F4 (l.coeff i) * algebraMap (ZMod 2) F4 (x₀ i) =
            algebraMap (ZMod 2) F4 (l.rhs + 1)
          rw [← h0, map_sum]; exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm⟩
        have hcod := (hcod_ge _ huC hne4).1
        have hinv := (sheet_eq_affine_and_codim_invariance F4 pf.lines[u.1]).2.2
        have hcardS : (S u).card = 2 ^ finrank (ZMod 2) (clauseDir (ZMod 2) pf.lines[u.1]) := by
          have hbij : S u = Finset.univ.image (fun w : clauseDir (ZMod 2) pf.lines[u.1] => x₀ + w.1) := by
            ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            rw [(sheet_eq_affine_and_codim_invariance (ZMod 2) pf.lines[u.1]).1 x₀ hx₀S]
            exact ⟨fun h => ⟨⟨x - x₀, h⟩, add_sub_cancel x₀ x⟩, fun ⟨w, hw⟩ => by rw [← hw]; simp [w.2]⟩
          rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (add_left_cancel h)), Finset.card_univ]
          simpa [Nat.card_eq_fintype_card, ZMod.card] using
            Module.card_eq_pow_finrank (K := ZMod 2) (V := clauseDir (ZMod 2) pf.lines[u.1])
        have hle : finrank F4 (clauseDir F4 pf.lines[u.1]) ≤ 2 * m * b := (Submodule.finrank_le _).trans (by simp)
        rw [hcardS, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne2]; simp
    have hunion : 2 ^ (2 * m * b) ≤ ∑ u ∈ I, (S u).card := by
      have htot : (Finset.univ : Finset (Fin (2 * m * b) → ZMod 2)).card = 2 ^ (2 * m * b) := by
        rw [Finset.card_univ, Fintype.card_pi]; simp [ZMod.card]
      rw [← htot]; exact (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hmul : 2 ^ (2 * m * b) * 2 ^ (b - m + 3) ≤ I.card * 2 ^ (2 * m * b) := calc
      2 ^ (2 * m * b) * 2 ^ (b - m + 3) ≤ (∑ u ∈ I, (S u).card) * 2 ^ (b - m + 3) := Nat.mul_le_mul_right _ hunion
      _ = ∑ u ∈ I, (S u).card * 2 ^ (b - m + 3) := Finset.sum_mul _ _ _
      _ ≤ ∑ _u ∈ I, 2 ^ (2 * m * b) := Finset.sum_le_sum hcard_le
      _ = I.card * 2 ^ (2 * m * b) := by simp
    rw [mul_comm] at hmul; exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  · let I' := I.filter fun α => (sheet F4 (C α)).Nonempty
    have hpick : ∀ α, ∃ z₀ : Fin (2 * m * b) → F4, α ∈ I' → z₀ ∈ sheet F4 (C α) := fun α => by
      by_cases h : α ∈ I'
      · obtain ⟨z₀, hz₀⟩ := (Finset.mem_filter.mp h).2; exact ⟨z₀, fun _ => hz₀⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose z₀ hz₀ using hpick
    have hlb := matmul_rect_sheet_cover_lb_m3 (K := F4) hm hmb I' (fun α => e (z₀ α))
      (fun α => (clauseDir F4 (C α)).map e.toLinearMap)
      (fun α hα => by
        obtain ⟨T, hT⟩ := havoid α (Finset.mem_filter.mp hα).1; refine ⟨T, fun w hw => ?_⟩
        rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
        have hz_mem : z₀ α + v ∈ sheet F4 (C α) := by
          rw [(sheet_eq_affine_and_codim_invariance F4 (C α)).1 (z₀ α) (hz₀ α hα)]; simpa using hv
        simpa [e, map_add] using hT (z₀ α + v) hz_mem)
      (fun p => by
        obtain ⟨α, hα, hz⟩ := hcover (e.symm p)
        have hα' : α ∈ I' := Finset.mem_filter.mpr ⟨hα, ⟨e.symm p, hz⟩⟩
        refine ⟨α, hα', ?_⟩
        have hdiff : e.symm p - z₀ α ∈ clauseDir F4 (C α) :=
          ((sheet_eq_affine_and_codim_invariance F4 (C α)).1 (z₀ α) (hz₀ α hα') (e.symm p)).mp hz
        rw [show p - e (z₀ α) = e (e.symm p - z₀ α) by rw [map_sub, e.apply_symm_apply]]
        exact Submodule.mem_map_of_mem hdiff)
    rw [F4.card_eq_four] at hlb
    exact hlb.trans (Finset.card_le_card (Finset.filter_subset _ I))

open Classical in
/-- **`[FRONT C.3]` Exact `m = 3` (`b ≥ 4`) `𝔽₄`-Sound `Res(⊕)` Threshold (`minAvoidCodim(3, b, F4) = b`,
Width `≥ b`, Boolean Input Lines `≥ 2^b`, `𝔽₄`-Domain Cover `≥ 4^b`):** -/
theorem res_xor_f4_matmul_m3_exact_threshold {b : ℕ} (hb : 4 ≤ b) :
    (∃ (z₀ : Matrix (Fin 3) (Fin b) F4 × Matrix (Fin 3) (Fin b) F4)
       (W : Submodule F4 (Matrix (Fin 3) (Fin b) F4 × Matrix (Fin 3) (Fin b) F4))
       (T : Matrix (Fin 3) (Fin 3) F4),
       finrank F4 W + b = 6 * b ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) ∧
    (∀ (Clauses : Set (List (LinLit (2 * 3 * b)))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 3) (b := b) (by omega)} Clauses →
      ∀ (pf : GhostRefutation (2 * 3 * b) Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty →
          b ≤ 2 * 3 * b - finrank F4 (clauseDir F4 C) ∧ b ≤ C.length) ∧
        2 ^ b ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit (2 * 3 * b))),
      (∀ α ∈ I, ∃ T : Matrix (Fin 3) (Fin 3) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 3 b z).1 * (vecToMatPairEquiv F4 3 b z).2ᵀ ≠ T) →
      (∀ z : Fin (2 * 3 * b) → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      4 ^ b ≤ I.card) := by
  have hbm : b - 3 + 3 = b := by omega
  have h1 := (matmul_m3_rect_exact_min_avoid_codim (K := F4) hb).2
  have h2 := res_xor_f4_rect_matmul_m3_upgraded_width_and_count (m := 3) (b := b) (by omega) (by omega)
  rw [hbm] at h2
  exact ⟨h1, h2.1, h2.2⟩

open Classical in
/-- **`[FRONT C.4]` Concrete `(3, 5)` Exact `𝔽₄`-Sound `Res(⊕)` Lower Bounds (`5 / 32 / 1024`, Closing Open Fence #5):** -/
theorem res_xor_f4_matmul_35_exact_lb :
    (∀ (Clauses : Set (List (LinLit 30))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 3) (b := 5) (by omega)} Clauses →
      ∀ (pf : GhostRefutation 30 Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty → 5 ≤ 30 - finrank F4 (clauseDir F4 C) ∧ 5 ≤ C.length) ∧
        32 ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit 30)),
      (∀ α ∈ I, ∃ T : Matrix (Fin 3) (Fin 3) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 3 5 z).1 * (vecToMatPairEquiv F4 3 5 z).2ᵀ ≠ T) →
      (∀ z : Fin 30 → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      1024 ≤ I.card) := by
  have h := (res_xor_f4_matmul_m3_exact_threshold (b := 5) (by omega)).2
  norm_num at h; exact h

open Classical in
/-- **`[FRONT C.5]` Concrete `(4, 5)` Upgraded `𝔽₄`-Sound `Res(⊕)` Lower Bounds (`4 / 16 / 256`, Was `3 / 8 / 64`):** -/
theorem res_xor_f4_matmul_45_upgraded_lb :
    (∀ (Clauses : Set (List (LinLit 40))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 4) (b := 5) (by omega)} Clauses →
      ∀ (pf : GhostRefutation 40 Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty → 4 ≤ 40 - finrank F4 (clauseDir F4 C) ∧ 4 ≤ C.length) ∧
        16 ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit 40)),
      (∀ α ∈ I, ∃ T : Matrix (Fin 4) (Fin 4) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 4 5 z).1 * (vecToMatPairEquiv F4 4 5 z).2ᵀ ≠ T) →
      (∀ z : Fin 40 → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      256 ≤ I.card) := by
  have h := res_xor_f4_rect_matmul_m3_upgraded_width_and_count (m := 4) (b := 5) (by omega) (by omega)
  norm_num at h; exact h

end Section3FrontCResXorUpgrades


end RectAvoidAndHyperbolicGrowth.Proofs
