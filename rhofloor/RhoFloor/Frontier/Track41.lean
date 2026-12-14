module

public import RhoFloor.Frontier.Track20
public import RhoFloor.Frontier.Track31
public import RhoFloor.Frontier.Track37Rect
public import RhoFloor.Frontier.Track37
public import RhoFloor.Frontier.Track41RectCore
public import RhoFloor.Frontier.Track41Rect
public import RhoFloor.Frontier.Track41Hyperbolic

/-!
# Track 41 (`OPEN_PROBLEMS.md` #6 & #7):
# Universal Rectangular Codim-`(b - m + 3)` Surjectivity (`minAvoidCodim(4, b, K) = b`),
# Universal Odd-`b` `W*` 4-Case Parity Elimination, Universal `𝔽₂` Symplectic Excess-Slice
# & Saturated-Direction Isotropy (`Q_5` `n = 19` Multiplicity Ceiling `≤ 17`),
# & Upgraded `𝔽₄`-Sound `Res(⊕)` Lower Bounds

100% lightweight, zero-shard Lean 4 formalization importing ONLY `RhoFloor.Frontier.Track20`,
`RhoFloor.Frontier.Track31`, `RhoFloor.Frontier.Track37Rect`, `RhoFloor.Frontier.Track37`,
`RhoFloor.Frontier.Track41RectCore`, `RhoFloor.Frontier.Track41Rect`, and
`RhoFloor.Frontier.Track41Hyperbolic` (complete kernel-verified proofs, standard Lean foundations
only).

## Contents
- **Section 1 (`Track41RectCore.lean` & `Track41Rect.lean`, re-exported here) — `[FRONT A / OPEN PROBLEM #6]`:**
  - `matmul_surjective_of_codim_le_b_sub_m_add_3`: for ALL `4 ≤ m < b` and EVERY field `K`,
    `X * Yᵀ : M_{m×b}(K) × M_{m×b}(K) → M_{m×m}(K)` is surjective on EVERY affine sheet of
    codimension `≤ b - m + 3`.
  - `matmul_m4_rect_exact_min_avoid_codim`: exact `minAvoidCodim(4, b, K) = b` for ALL `b ≥ 5`
    and EVERY field `K`.
  - `matmul_45_exact_min_avoid_codim`: exact `minAvoidCodim(4, 5, K) = 5` over EVERY field `K`,
    closing the flagship `(4, 5) ∈ [4, 5]` bracket in `OPEN_PROBLEMS.md` #6.
  - `matmul_56_min_avoid_codim_bracket_5_6` (`(5, 6) ∈ [5, 6]`) and
    `matmul_67_min_avoid_codim_bracket_5_6` (`(6, 7) ∈ [5, 6]`), tightening both from `[4, 6]`.
  - `matmul_rect_sheet_cover_lb_m4`: finite-field cover lower bound `|K|^{b - m + 4} ≤ I.card`
    for ALL `4 ≤ m < b`.
- **Section 2 (`Track41Hyperbolic.lean`, re-exported here) — `[FRONT B / OPEN PROBLEM #7]`:**
  - `hyperbolic_odd_fq_wstar_universal_ineq` & `hyperbolic_odd_fq_affine_wstar_universal_ineq`:
    universal all-odd-`b` (`k ≥ 2`), all-`𝔽_q` `W*` 4-case parity elimination.
  - `ip_f2_odd_linear_cover_ge_2pow2k_add_half_add_2`: for ALL `k ≥ 2`, linear covers of
    `Q_{2k+1}⁻¹(0)` over `𝔽₂` satisfy `2^{2k} + 2^{k-1} + 2 ≤ I.card` (upgrading Track 31's
    general `k ≥ 2` inequality for all `k ≥ 2`, matching `k = 2` exact `20`, lifting `Q_7 ≥ 70`, `Q_9 ≥ 266`, `Q_11 ≥ 1042`).
  - Concrete all-affine `𝔽_q` (`q ≥ 3`) upgrades: `𝔽₂₃ Q_5 ≥ 280209`, `𝔽₅ Q_7 ≥ 15706`,
    `𝔽₄ Q_9 ≥ 65695`, `𝔽₄ Q_11 ≥ 1049205`.
  - `f2_odd_cover_excess_slice_eq`: universal `𝔽₂` symplectic excess-slice identity (all `b ≥ 1`).
  - `f2_odd_cover_saturated_dirs_totally_isotropic`: universal `𝔽₂` saturated-direction total
    isotropy + full-dim single-flat overlap localization (all `b ≥ 2`, `s ≥ 2`).
  - `ip_f2_b5_affine19_mult_le_17`: eliminates `m(p₀) ≥ 18` in any hypothetical 19-sheet affine
    cover of `Q_5⁻¹(0)` over `𝔽₂`, tightening the multiplicity window from `[6, 18]` to `[6, 17]`.
- **Section 3 (this file) — `[FRONT C]` Upgraded `𝔽₄`-Sound `Res(⊕)` Lower Bounds:**
  - `res_xor_f4_tblock_q9_seam_cover_ge_65695` (`≥ 65695 · 65537^{t - 1}`) and
    `res_xor_f4_tblock_q11_seam_cover_ge_1049205` (`≥ 1049205 · 1048577^{t - 1}`), each paired
    with a kernel non-vacuity witness.
  - `res_xor_f4_rect_matmul_m4_upgraded_width_and_count` (`4 ≤ m < b`: width `≥ b - m + 4`,
    Boolean input lines `≥ 2^{b - m + 4}`, `𝔽₄` sheet cover `≥ 4^{b - m + 4}`).
  - `res_xor_f4_matmul_m4_exact_threshold` (exact `minAvoidCodim(4, b, F4) = b` + induced `b / 2^b / 4^b` bounds),
    `res_xor_f4_matmul_45_exact_lb` (induced `5 / 32 / 1024` lower bounds from exact `minAvoidCodim(4, 5, F4) = 5`),
    `res_xor_f4_matmul_56_upgraded_lb` (`5 / 32 / 1024`), and
    `res_xor_f4_matmul_67_upgraded_lb` (`5 / 32 / 1024`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace RhoFloor.Frontier.Track41

open Module Submodule Matrix
open RhoFloor.Frontier.Track20
open RhoFloor.Frontier.Track31
open RhoFloor.Frontier.Track37

section Section3FrontCResXorUpgrades

open Classical in
/-- **`[FRONT C.1]` Upgraded `t`-Block `Q_9` `𝔽₄`-Sound `Res(⊕)` First-Capture Seam Cover
(`≥ 65695 · 65537^{t - 1}`), Paired With Kernel Non-Vacuity Witness:**
Upgrades `Track31`'s `65694 · 65537^{t - 1}` bound using `hyperbolic_b9_f4_cover_ge_65695`, and
invokes `Track31.exists_satisfiable_confined_tblock_seam_refutation` at `b = 9` to certify 100%
non-vacuity inside the Lean kernel. -/
theorem res_xor_f4_tblock_q9_seam_cover_ge_65695 {t : ℕ} (ht : 1 ≤ t) :
    (∀ {n : ℕ} (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n)))
      (_hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation n Clauses)
      (π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin 9 → F4) × (Fin 9 → F4))),
      (∀ f : Fin t → (Fin 9 → F4) × (Fin 9 → F4),
        (∀ i : Fin t, hyperbolicQ F4 9 (f i) = 0) → ∃ z ∈ variety F4 F, π z = f) →
      (∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
        ∀ z ∈ sheet F4 pf.lines[u.1], ∀ i : Fin t, hyperbolicQ F4 9 (π z i) = 0) →
      65695 * 65537 ^ (t - 1) ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
        IsFirstCaptureSeamStep F4 F pf.lines u.1).card) ∧
    (let n := 4 * (t * 9) + 1
     ∃ (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n)))
       (_hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation n Clauses)
       (π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin 9 → F4) × (Fin 9 → F4))),
       variety (ZMod 2) F = ∅ ∧
       (∀ f : Fin t → (Fin 9 → F4) × (Fin 9 → F4),
         (∀ i : Fin t, hyperbolicQ F4 9 (f i) = 0) → ∃ z ∈ variety F4 F, π z = f) ∧
       (∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
         ∀ z ∈ sheet F4 pf.lines[u.1], ∀ i : Fin t, hyperbolicQ F4 9 (π z i) = 0)) := by
  refine ⟨fun F Clauses hsound pf π hsurj_var hconf => ?_,
    exists_satisfiable_confined_tblock_seam_refutation ht (by omega : 1 ≤ 9)⟩
  let I : Finset (Fin pf.lines.length) := Finset.univ.filter fun u =>
    IsFirstCaptureSeamStep F4 F pf.lines u.1
  have hpick : ∀ u : Fin pf.lines.length, ∃ z₀ : Fin _ → F4, u ∈ I → z₀ ∈ sheet F4 pf.lines[u.1] := fun u => by
    by_cases hu : u ∈ I
    · obtain ⟨_, _, z₀, _, hz₀, _⟩ := (Finset.mem_filter.mp hu).2; exact ⟨z₀, fun _ => hz₀⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose z₀ hz₀ using hpick
  have hlb := hyperbolic_prod_cover_lb_general (K := F4) ⟨F4.omega, F4.omega_ne_zero, F4.omega_ne_one⟩
    (b := 9) (by omega) (L := 65695) hyperbolic_b9_f4_cover_ge_65695 t ht I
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
  have h65537 : Fintype.card F4 ^ (9 - 1) + 1 = 65537 := by rw [F4.card_eq_four]; norm_num
  rwa [h65537] at hlb

open Classical in
/-- **`[FRONT C.2]` Upgraded `t`-Block `Q_11` `𝔽₄`-Sound `Res(⊕)` First-Capture Seam Cover
(`≥ 1049205 · 1048577^{t - 1}`), Paired With Kernel Non-Vacuity Witness:**
Upgrades `Track31`'s `1049204 · 1048577^{t - 1}` bound using `hyperbolic_b11_f4_cover_ge_1049205`,
and invokes `Track31.exists_satisfiable_confined_tblock_seam_refutation` at `b = 11` to certify
100% non-vacuity inside the Lean kernel. -/
theorem res_xor_f4_tblock_q11_seam_cover_ge_1049205 {t : ℕ} (ht : 1 ≤ t) :
    (∀ {n : ℕ} (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n)))
      (_hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation n Clauses)
      (π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin 11 → F4) × (Fin 11 → F4))),
      (∀ f : Fin t → (Fin 11 → F4) × (Fin 11 → F4),
        (∀ i : Fin t, hyperbolicQ F4 11 (f i) = 0) → ∃ z ∈ variety F4 F, π z = f) →
      (∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
        ∀ z ∈ sheet F4 pf.lines[u.1], ∀ i : Fin t, hyperbolicQ F4 11 (π z i) = 0) →
      1049205 * 1048577 ^ (t - 1) ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
        IsFirstCaptureSeamStep F4 F pf.lines u.1).card) ∧
    (let n := 4 * (t * 11) + 1
     ∃ (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n)))
       (_hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation n Clauses)
       (π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin 11 → F4) × (Fin 11 → F4))),
       variety (ZMod 2) F = ∅ ∧
       (∀ f : Fin t → (Fin 11 → F4) × (Fin 11 → F4),
         (∀ i : Fin t, hyperbolicQ F4 11 (f i) = 0) → ∃ z ∈ variety F4 F, π z = f) ∧
       (∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
         ∀ z ∈ sheet F4 pf.lines[u.1], ∀ i : Fin t, hyperbolicQ F4 11 (π z i) = 0)) := by
  refine ⟨fun F Clauses hsound pf π hsurj_var hconf => ?_,
    exists_satisfiable_confined_tblock_seam_refutation ht (by omega : 1 ≤ 11)⟩
  let I : Finset (Fin pf.lines.length) := Finset.univ.filter fun u =>
    IsFirstCaptureSeamStep F4 F pf.lines u.1
  have hpick : ∀ u : Fin pf.lines.length, ∃ z₀ : Fin _ → F4, u ∈ I → z₀ ∈ sheet F4 pf.lines[u.1] := fun u => by
    by_cases hu : u ∈ I
    · obtain ⟨_, _, z₀, _, hz₀, _⟩ := (Finset.mem_filter.mp hu).2; exact ⟨z₀, fun _ => hz₀⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose z₀ hz₀ using hpick
  have hlb := hyperbolic_prod_cover_lb_general (K := F4) ⟨F4.omega, F4.omega_ne_zero, F4.omega_ne_one⟩
    (b := 11) (by omega) (L := 1049205) hyperbolic_b11_f4_cover_ge_1049205 t ht I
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
  have h1048577 : Fintype.card F4 ^ (11 - 1) + 1 = 1048577 := by rw [F4.card_eq_four]; norm_num
  rwa [h1048577] at hlb

open Classical in
/-- **`[FRONT C.3]` Upgraded General-`(m, b)` (`4 ≤ m < b`) `𝔽₄`-Sound `Res(⊕)` Rectangular Lower Bounds:**
Upgrades `Track37.res_xor_f4_rect_matmul_m3_upgraded_width_and_count` by `+1` codimension across
EVERY `4 ≤ m < b`:
1. Every `𝔽₄`-sound input clause `C ∈ Clauses` with `(sheet F4 C).Nonempty` has **codimension
   `≥ b - m + 4`** and **width `C.length ≥ b - m + 4`**;
2. Every `Res(⊕)` refutation `pf` has **at least `2^{b - m + 4}` input-clause line indices**;
3. Every `𝔽₄`-domain cover by sheets avoiding clause-dependent targets `T_α` has **at least
   `4^{b - m + 4}` sheets**. -/
theorem res_xor_f4_rect_matmul_m4_upgraded_width_and_count {m b : ℕ}
    (hm : 4 ≤ m) (hmb : m < b) :
    (∀ (Clauses : Set (List (LinLit (2 * m * b)))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := m) (b := b) (by omega)} Clauses →
      ∀ (pf : GhostRefutation (2 * m * b) Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty →
          b - m + 4 ≤ 2 * m * b - finrank F4 (clauseDir F4 C) ∧ b - m + 4 ≤ C.length) ∧
        2 ^ (b - m + 4) ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
          pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit (2 * m * b))),
      (∀ α ∈ I, ∃ T : Matrix (Fin m) (Fin m) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 m b z).1 * (vecToMatPairEquiv F4 m b z).2ᵀ ≠ T) →
      (∀ z : Fin (2 * m * b) → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      4 ^ (b - m + 4) ≤ I.card) := by
  let e := vecToMatPairEquiv F4 m b
  refine ⟨fun Clauses hsound pf => ?_, fun I C havoid hcover => ?_⟩
  · let T₀ : Matrix (Fin m) (Fin m) F4 := Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ F4.omega
    have hT00 : T₀ ⟨0, by omega⟩ ⟨0, by omega⟩ = F4.omega := by simp [T₀, Matrix.single]
    have hcod_ge : ∀ C ∈ Clauses, (sheet F4 C).Nonempty →
        b - m + 4 ≤ 2 * m * b - finrank F4 (clauseDir F4 C) ∧ b - m + 4 ≤ C.length := fun C hC ⟨z₀, hz₀⟩ => by
      have hcod_ub : 2 * m * b - finrank F4 (clauseDir F4 C) ≤ C.length :=
        (sheet_eq_affine_and_codim_invariance F4 C).2.1
      have hdim_le : finrank F4 (clauseDir F4 C) + (b - m + 4) ≤ 2 * m * b := by
        by_contra hgt; push Not at hgt
        have hcod_le : 2 * m * b - (b - m + 3) ≤ finrank F4 ((clauseDir F4 C).map e.toLinearMap) := by
          rw [LinearEquiv.finrank_map_eq]; omega
        obtain ⟨w, hw, hEq⟩ := matmul_surjective_of_codim_le_b_sub_m_add_3 hm hmb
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
      have hcod : b - m + 4 ≤ 2 * m * b - finrank F4 (clauseDir F4 C) := by omega
      exact ⟨hcod, hcod.trans hcod_ub⟩
    refine ⟨hcod_ge, ?_⟩
    let I : Finset (Fin pf.lines.length) := Finset.univ.filter fun u => pf.lines[u.1] ∈ Clauses
    let S : Fin pf.lines.length → Finset (Fin (2 * m * b) → ZMod 2) := fun u =>
      Finset.univ.filter fun x => x ∈ sheet (ZMod 2) pf.lines[u.1]
    have hcov : (Finset.univ : Finset (Fin (2 * m * b) → ZMod 2)) ⊆ I.biUnion S := fun x _ => by
      obtain ⟨u, huC, hxu⟩ := refutation_inputClauses_cover_bool pf x
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩⟩
    have hcard_le : ∀ u ∈ I, (S u).card * 2 ^ (b - m + 4) ≤ 2 ^ (2 * m * b) := fun u hu => by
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
    have hmul : 2 ^ (2 * m * b) * 2 ^ (b - m + 4) ≤ I.card * 2 ^ (2 * m * b) := calc
      2 ^ (2 * m * b) * 2 ^ (b - m + 4) ≤ (∑ u ∈ I, (S u).card) * 2 ^ (b - m + 4) := Nat.mul_le_mul_right _ hunion
      _ = ∑ u ∈ I, (S u).card * 2 ^ (b - m + 4) := Finset.sum_mul _ _ _
      _ ≤ ∑ _u ∈ I, 2 ^ (2 * m * b) := Finset.sum_le_sum hcard_le
      _ = I.card * 2 ^ (2 * m * b) := by simp
    rw [mul_comm] at hmul; exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  · let I' := I.filter fun α => (sheet F4 (C α)).Nonempty
    have hpick : ∀ α, ∃ z₀ : Fin (2 * m * b) → F4, α ∈ I' → z₀ ∈ sheet F4 (C α) := fun α => by
      by_cases h : α ∈ I'
      · obtain ⟨z₀, hz₀⟩ := (Finset.mem_filter.mp h).2; exact ⟨z₀, fun _ => hz₀⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose z₀ hz₀ using hpick
    have hlb := matmul_rect_sheet_cover_lb_m4 (K := F4) hm hmb I' (fun α => e (z₀ α))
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
/-- **`[FRONT C.4]` Exact `minAvoidCodim(4, b, F4) = b` (`b ≥ 5`) & Induced `𝔽₄`-Sound `Res(⊕)` Bounds
(Width `≥ b`, Boolean Input Lines `≥ 2^b`, `𝔽₄`-Domain Cover `≥ 4^b`; lower bounds only):** -/
theorem res_xor_f4_matmul_m4_exact_threshold {b : ℕ} (hb : 5 ≤ b) :
    (∃ (z₀ : Matrix (Fin 4) (Fin b) F4 × Matrix (Fin 4) (Fin b) F4)
       (W : Submodule F4 (Matrix (Fin 4) (Fin b) F4 × Matrix (Fin 4) (Fin b) F4))
       (T : Matrix (Fin 4) (Fin 4) F4),
       finrank F4 W + b = 8 * b ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) ∧
    (∀ (Clauses : Set (List (LinLit (2 * 4 * b)))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 4) (b := b) (by omega)} Clauses →
      ∀ (pf : GhostRefutation (2 * 4 * b) Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty →
          b ≤ 2 * 4 * b - finrank F4 (clauseDir F4 C) ∧ b ≤ C.length) ∧
        2 ^ b ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit (2 * 4 * b))),
      (∀ α ∈ I, ∃ T : Matrix (Fin 4) (Fin 4) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 4 b z).1 * (vecToMatPairEquiv F4 4 b z).2ᵀ ≠ T) →
      (∀ z : Fin (2 * 4 * b) → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      4 ^ b ≤ I.card) := by
  have hbm : b - 4 + 4 = b := by omega
  have h1 := (matmul_m4_rect_exact_min_avoid_codim (K := F4) hb).2
  have h2 := res_xor_f4_rect_matmul_m4_upgraded_width_and_count (m := 4) (b := b) (by omega) (by omega)
  rw [hbm] at h2
  exact ⟨h1, h2.1, h2.2⟩

open Classical in
/-- **`[FRONT C.5]` Concrete `(4, 5)` Induced `𝔽₄`-Sound `Res(⊕)` Lower Bounds
(`5 / 32 / 1024`, induced by exact `minAvoidCodim(4, 5, F4) = 5`; lower bounds only):** -/
theorem res_xor_f4_matmul_45_exact_lb :
    (∀ (Clauses : Set (List (LinLit 40))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 4) (b := 5) (by omega)} Clauses →
      ∀ (pf : GhostRefutation 40 Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty → 5 ≤ 40 - finrank F4 (clauseDir F4 C) ∧ 5 ≤ C.length) ∧
        32 ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit 40)),
      (∀ α ∈ I, ∃ T : Matrix (Fin 4) (Fin 4) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 4 5 z).1 * (vecToMatPairEquiv F4 4 5 z).2ᵀ ≠ T) →
      (∀ z : Fin 40 → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      1024 ≤ I.card) := by
  have h := (res_xor_f4_matmul_m4_exact_threshold (b := 5) (by omega)).2
  norm_num at h; exact h

open Classical in
/-- **`[FRONT C.6]` Concrete `(5, 6)` Upgraded `𝔽₄`-Sound `Res(⊕)` Lower Bounds
(`5 / 32 / 1024`, Was `4 / 16 / 256`):** -/
theorem res_xor_f4_matmul_56_upgraded_lb :
    (∀ (Clauses : Set (List (LinLit 60))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 5) (b := 6) (by omega)} Clauses →
      ∀ (pf : GhostRefutation 60 Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty → 5 ≤ 60 - finrank F4 (clauseDir F4 C) ∧ 5 ≤ C.length) ∧
        32 ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit 60)),
      (∀ α ∈ I, ∃ T : Matrix (Fin 5) (Fin 5) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 5 6 z).1 * (vecToMatPairEquiv F4 5 6 z).2ᵀ ≠ T) →
      (∀ z : Fin 60 → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      1024 ≤ I.card) := by
  have h := res_xor_f4_rect_matmul_m4_upgraded_width_and_count (m := 5) (b := 6) (by omega) (by omega)
  norm_num at h; exact h

open Classical in
/-- **`[FRONT C.7]` Concrete `(6, 7)` Upgraded `𝔽₄`-Sound `Res(⊕)` Lower Bounds
(`5 / 32 / 1024`, Was `4 / 16 / 256`):** -/
theorem res_xor_f4_matmul_67_upgraded_lb :
    (∀ (Clauses : Set (List (LinLit 84))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 6) (b := 7) (by omega)} Clauses →
      ∀ (pf : GhostRefutation 84 Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty → 5 ≤ 84 - finrank F4 (clauseDir F4 C) ∧ 5 ≤ C.length) ∧
        32 ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit 84)),
      (∀ α ∈ I, ∃ T : Matrix (Fin 6) (Fin 6) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 6 7 z).1 * (vecToMatPairEquiv F4 6 7 z).2ᵀ ≠ T) →
      (∀ z : Fin 84 → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      1024 ≤ I.card) := by
  have h := res_xor_f4_rect_matmul_m4_upgraded_width_and_count (m := 6) (b := 7) (by omega) (by omega)
  norm_num at h; exact h

end Section3FrontCResXorUpgrades

end RhoFloor.Frontier.Track41
