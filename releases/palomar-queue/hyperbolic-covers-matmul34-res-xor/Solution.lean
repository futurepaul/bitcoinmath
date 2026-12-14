module

public import HyperbolicResXor

/-!
# Solution Module for `hyperbolic-covers-matmul34-res-xor`

Exports complete, kernel-checked proofs of all 34 headline theorems stated in `Challenge.lean`
under the exact same declaration names and syntactically identical types in namespace
`HyperbolicResXor`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace HyperbolicResXor

open scoped BigOperators Matrix

/-- Scalar extension of `𝔽₂`-sheet inclusion to any field extension `K / 𝔽₂`. -/
theorem sheet_mono_of_bool_sheet_mono (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    {D C : List (LinLit n)} (hsub : sheet (ZMod 2) D ⊆ sheet (ZMod 2) C) :
    sheet K D ⊆ sheet K C :=
  Proofs.sheet_mono_of_bool_sheet_mono K hsub

/-- Exact `K`-leakage characterization for a binary resolution (`res`) step. -/
theorem leak_res_eq (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2)))
    (L : Fin n → ZMod 2) (C₁ C₂ : List (LinLit n)) :
    (variety K F ∩ sheet K (C₁ ++ C₂)) \
        (sheet K (⟨L, 0⟩ :: C₁) ∪ sheet K (⟨L, 1⟩ :: C₂)) =
      { z ∈ variety K F ∩ sheet K (C₁ ++ C₂) | ¬ isBooleanVal K (evalLin K L z) } :=
  Proofs.leak_res_eq K F L C₁ C₂

/-- Exact `K`-leakage characterization for a linear-combination (`lin`) step. -/
theorem leak_lin_eq (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2)))
    (L₁ L₂ : Fin n → ZMod 2) (b₁ b₂ : ZMod 2) (C₁ C₂ : List (LinLit n)) :
    (variety K F ∩ sheet K (⟨L₁ + L₂, b₁ + b₂⟩ :: (C₁ ++ C₂))) \
        (sheet K (⟨L₁, b₁⟩ :: C₁) ∪ sheet K (⟨L₂, b₂⟩ :: C₂)) =
      { z ∈ variety K F ∩ sheet K (⟨L₁ + L₂, b₁ + b₂⟩ :: (C₁ ++ C₂)) |
          ¬ isBooleanVal K (evalLin K L₁ z) } :=
  Proofs.leak_lin_eq K F L₁ L₂ b₁ b₂ C₁ C₂

/-- Exact `K`-leakage characterization for a binary semantic-linear (`sem2`) step. -/
theorem leak_sem2_eq (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2)))
    (Cp Cq C : List (LinLit n))
    (hsem : sheet (ZMod 2) C ⊆ sheet (ZMod 2) Cp ∪ sheet (ZMod 2) Cq) :
    sheet K C ⊆ sheet K Cp ∪ sheet K Cq ∨
      ∃ L : Fin n → ZMod 2,
        (variety K F ∩ sheet K C) \ (sheet K Cp ∪ sheet K Cq) =
          { z ∈ variety K F ∩ sheet K C | ¬ isBooleanVal K (evalLin K L z) } :=
  Proofs.leak_sem2_eq K F Cp Cq C hsem

/-- Universal `K`-sound `Res(⊕)` first-capture seam conservation law: every ghost point `z ∈ variety K F` in a `K`-sound `GhostRefutation` is first captured at a unique earliest line `u` (`∀ j < u, z ∉ sheet K pf.lines[j]`), which must be a leaking binary step (`res`/`lin`/`sem2`; semantic weakening never leaks). -/
theorem seam_conservation_cover (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n)))
    (hsound : KSoundEncoding K F Clauses)
    (pf : GhostRefutation n Clauses) :
    ∀ z ∈ variety K F,
      ∃ (u : ℕ) (hu : u < pf.lines.length) (p q : ℕ) (hp : p < pf.lines.length)
        (hq : q < pf.lines.length) (L : Fin n → ZMod 2),
        p < u ∧ q < u ∧
        IsBinaryGhostStep pf.lines u p q ∧
        z ∈ (variety K F ∩ sheet K pf.lines[u]) \ (sheet K pf.lines[p] ∪ sheet K pf.lines[q]) ∧
        ¬ isBooleanVal K (evalLin K L z) ∧
        ∀ (j : ℕ) (hj : j < pf.lines.length), j < u → z ∉ sheet K pf.lines[j] :=
  Proofs.seam_conservation_cover K F Clauses hsound pf

/-- Every `GhostRefutation`'s input clauses cover the entire Boolean cube `(Fin n → ZMod 2)`. -/
theorem refutation_inputClauses_cover_bool {n : ℕ} {Clauses : Set (List (LinLit n))}
    (pf : GhostRefutation n Clauses) :
    ∀ x : Fin n → ZMod 2, ∃ u : Fin pf.lines.length,
      pf.lines[u.1] ∈ Clauses ∧ x ∈ sheet (ZMod 2) pf.lines[u.1] :=
  Proofs.refutation_inputClauses_cover_bool pf

/-- Affine sheet representation and base-change codimension invariance for any linear clause `C` over any field extension `K / 𝔽₂`. -/
theorem sheet_eq_affine_and_codim_invariance (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (C : List (LinLit n)) :
    (∀ z₀ ∈ sheet K C, ∀ z : Fin n → K, z ∈ sheet K C ↔ z - z₀ ∈ clauseDir K C) ∧
    n - Module.finrank K (clauseDir K C) ≤ C.length ∧
    Module.finrank K (clauseDir K C) = Module.finrank (ZMod 2) (clauseDir (ZMod 2) C) :=
  Proofs.sheet_eq_affine_and_codim_invariance K C

/-- Exact `b = 3` hyperbolic `𝔽₄` sheet-cover classification: `cover(Q_3⁻¹(0), 𝔽₄) = 4² + 4 = 20`, paired with a 20-sheet linear 3-subspace cover. -/
theorem f4_hyperbolic_b3_exact_cover_20 :
    (∀ {ι : Type*} (I : Finset ι)
      (z : ι → (Fin 3 → F4) × (Fin 3 → F4))
      (W : ι → Submodule F4 ((Fin 3 → F4) × (Fin 3 → F4))),
      (∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ F4 3 (z α + w) = 0) →
      (∀ p : (Fin 3 → F4) × (Fin 3 → F4), hyperbolicQ F4 3 p = 0 →
        ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) →
      20 ≤ I.card) ∧
    (∃ (WOf : Fin 20 → Submodule F4 ((Fin 3 → F4) × (Fin 3 → F4))),
      (∀ α, Module.finrank F4 (WOf α) = 3) ∧
      (∀ α, ∀ w ∈ WOf α, hyperbolicQ F4 3 w = 0) ∧
      (∀ z : (Fin 3 → F4) × (Fin 3 → F4), hyperbolicQ F4 3 z = 0 → ∃ α, z ∈ WOf α)) :=
  Proofs.f4_hyperbolic_b3_exact_cover_20

open Classical in
/-- Non-vacuous `≥ 20` first-capture seam lower bound for fiber-confined `𝔽₄`-sound `Res(⊕)` refutations whose projected variety contains `Q_3⁻¹(0)`. -/
theorem res_xor_f4_q3_seam_cover_ge_20 {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2)))
    (Clauses : Set (List (LinLit n)))
    (hsound : KSoundEncoding F4 F Clauses)
    (pf : GhostRefutation n Clauses)
    (π : (Fin n → F4) →ₗ[F4] ((Fin 3 → F4) × (Fin 3 → F4)))
    (hsurj_var : ∀ p : (Fin 3 → F4) × (Fin 3 → F4), hyperbolicQ F4 3 p = 0 →
      ∃ z ∈ variety F4 F, π z = p)
    (hconf : ∀ (u : Fin pf.lines.length),
      IsFirstCaptureSeamStep F4 F pf.lines u.1 →
      ∀ z ∈ sheet F4 pf.lines[u.1], hyperbolicQ F4 3 (π z) = 0) :
    20 ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
      IsFirstCaptureSeamStep F4 F pf.lines u.1).card :=
  Proofs.res_xor_f4_q3_seam_cover_ge_20 F Clauses hsound pf π hsurj_var hconf

open Classical in
/-- Unconfined 1-step rim-sealing wall: for the Boolean-UNSAT 7-variable system `F = { Q_3(X_0..X_5), X_6² + X_6 + 1 }` projecting surjectively onto `Q_3⁻¹(0)` over `𝔽₄`, omitting first-capture confinement permits a 3-line `𝔽₄`-sound `Res(⊕)` refutation with only 1 first-capture seam step (`≤ 1` binary step total) violating `hconf`. -/
theorem res_xor_f4_q3_unconfined_wall :
    let q3Poly : MvPolynomial (Fin 7) (ZMod 2) :=
      MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 4 +
      MvPolynomial.X 2 * MvPolynomial.X 5
    let ghostPoly : MvPolynomial (Fin 7) (ZMod 2) := MvPolynomial.X 6 ^ 2 + MvPolynomial.X 6 + 1
    let F : Set (MvPolynomial (Fin 7) (ZMod 2)) := {q3Poly, ghostPoly}
    let π : (Fin 7 → F4) →ₗ[F4] ((Fin 3 → F4) × (Fin 3 → F4)) :=
      { toFun := fun z => (fun i => z ⟨i.1, by omega⟩, fun i => z ⟨3 + i.1, by omega⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    variety (ZMod 2) F = ∅ ∧
    (∀ p : (Fin 3 → F4) × (Fin 3 → F4), hyperbolicQ F4 3 p = 0 →
      ∃ z ∈ variety F4 F, π z = p) ∧
    ∃ (Clauses : Set (List (LinLit 7))),
      KSoundEncoding F4 F Clauses ∧
      ∃ pf : GhostRefutation 7 Clauses,
        pf.lines.length = 3 ∧
        (Finset.univ.filter fun u : Fin pf.lines.length =>
          ∃ p q : ℕ, IsBinaryGhostStep pf.lines u.1 p q).card ≤ 1 ∧
        (Finset.univ.filter fun u : Fin pf.lines.length =>
          IsFirstCaptureSeamStep F4 F pf.lines u.1).card = 1 ∧
        ¬ (∀ u : Fin pf.lines.length,
            IsFirstCaptureSeamStep F4 F pf.lines u.1 →
            ∀ z ∈ sheet F4 pf.lines[u.1], hyperbolicQ F4 3 (π z) = 0) :=
  by
  have h := Proofs.res_xor_f4_q3_unconfined_wall
  rcases h with ⟨hunsat, hproj, hsound, hpf⟩
  exact ⟨hunsat, hproj, _, hsound, hpf⟩

open Classical in
/-- Kernel-certified non-vacuity witness for all `t ≥ 1, b ≥ 1`: simultaneous satisfiability of Boolean UNSAT, `𝔽₄`-soundness, surjective projection onto `(Q_b⁻¹(0))^t`, and first-capture fiber confinement. -/
theorem exists_satisfiable_confined_tblock_seam_refutation {t b : ℕ} (ht : 1 ≤ t) (hb : 1 ≤ b) :
    let n := 4 * (t * b) + 1
    ∃ (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n)))
      (_hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation n Clauses)
      (π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin b → F4) × (Fin b → F4))),
      variety (ZMod 2) F = ∅ ∧
      (∀ f : Fin t → (Fin b → F4) × (Fin b → F4),
        (∀ i : Fin t, hyperbolicQ F4 b (f i) = 0) → ∃ z ∈ variety F4 F, π z = f) ∧
      (∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
        ∀ z ∈ sheet F4 pf.lines[u.1], ∀ i : Fin t, hyperbolicQ F4 b (π z i) = 0) :=
  Proofs.exists_satisfiable_confined_tblock_seam_refutation ht hb

open Classical in
/-- Direct non-vacuity witness corollary for `res_xor_f4_q3_seam_cover_ge_20` at `n = 13`, certifying `≥ 20` first-capture seam steps. -/
theorem exists_satisfiable_confined_q3_seam_refutation :
    ∃ (F : Set (MvPolynomial (Fin 13) (ZMod 2))) (Clauses : Set (List (LinLit 13)))
      (_hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation 13 Clauses)
      (π : (Fin 13 → F4) →ₗ[F4] ((Fin 3 → F4) × (Fin 3 → F4))),
      variety (ZMod 2) F = ∅ ∧
      (∀ p : (Fin 3 → F4) × (Fin 3 → F4), hyperbolicQ F4 3 p = 0 → ∃ z ∈ variety F4 F, π z = p) ∧
      (∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
        ∀ z ∈ sheet F4 pf.lines[u.1], hyperbolicQ F4 3 (π z) = 0) ∧
      20 ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
        IsFirstCaptureSeamStep F4 F pf.lines u.1).card :=
  Proofs.exists_satisfiable_confined_q3_seam_refutation

open Classical in
/-- Unconditional rectangular `X * Yᵀ` `𝔽₄`-sound `Res(⊕)` width (`≥ b - m + 2` for every input clause with nonempty falsifier sheet) and Boolean input-line-index count (`≥ 2^{b - m + 2}`) for all `2 ≤ m < b`. -/
theorem res_xor_f4_rect_matmul_unconditional_width_and_count {m b : ℕ}
    (hm : 2 ≤ m) (hmb : m < b)
    (Clauses : Set (List (LinLit (2 * m * b))))
    (hsound : KSoundEncoding F4 {rectMatmulUnsatPoly (b := b) (by omega)} Clauses)
    (pf : GhostRefutation (2 * m * b) Clauses) :
    (∀ C ∈ Clauses, (sheet F4 C).Nonempty →
      b - m + 2 ≤ 2 * m * b - Module.finrank F4 (clauseDir F4 C) ∧ b - m + 2 ≤ C.length) ∧
    2 ^ (b - m + 2) ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
      pf.lines[u.1] ∈ Clauses).card :=
  Proofs.res_xor_f4_rect_matmul_unconditional_width_and_count hm hmb Clauses hsound pf

/-- Exponential `𝔽₄`-domain clause-cover lower bound (`≥ 4^{b - m + 2}`) for `𝔽₂`-defined linear clauses where each clause avoids at least one (possibly clause-dependent) target matrix `T_α` of `X * Yᵀ` (`2 ≤ m < b`). -/
theorem res_xor_f4_rect_matmul_f4_cover_ge_four_pow {m b : ℕ}
    (hm : 2 ≤ m) (hmb : m < b)
    {ι : Type*} (I : Finset ι)
    (C : ι → List (LinLit (2 * m * b)))
    (havoid : ∀ α ∈ I, ∃ T : Matrix (Fin m) (Fin m) F4,
      ∀ z ∈ sheet F4 (C α),
        (vecToMatPairEquiv F4 m b z).1 * (vecToMatPairEquiv F4 m b z).2ᵀ ≠ T)
    (hcover : ∀ z : Fin (2 * m * b) → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) :
    4 ^ (b - m + 2) ≤ I.card :=
  Proofs.res_xor_f4_rect_matmul_f4_cover_ge_four_pow hm hmb I C havoid hcover

/-- `m = 2` `𝔽₄` specialization (`b ≥ 3`): `≥ 4^b` `𝔽₄`-domain clause-cover lower bound paired with an exact codimension-`b` avoiding affine sheet witness. -/
theorem f4_matmul_m2_exact_threshold {b : ℕ} (hb : 3 ≤ b) :
    (∀ {ι : Type*} (I : Finset ι)
      (C : ι → List (LinLit (2 * 2 * b))),
      (∀ α ∈ I, ∃ T : Matrix (Fin 2) (Fin 2) F4,
        ∀ z ∈ sheet F4 (C α),
          (vecToMatPairEquiv F4 2 b z).1 * (vecToMatPairEquiv F4 2 b z).2ᵀ ≠ T) →
      (∀ z : Fin (2 * 2 * b) → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      4 ^ b ≤ I.card) ∧
    (∃ (z₀ : Matrix (Fin 2) (Fin b) F4 × Matrix (Fin 2) (Fin b) F4)
      (W : Submodule F4 (Matrix (Fin 2) (Fin b) F4 × Matrix (Fin 2) (Fin b) F4))
      (T : Matrix (Fin 2) (Fin 2) F4),
      Module.finrank F4 W + b = 2 * 2 * b ∧
      ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) :=
  Proofs.f4_matmul_m2_exact_threshold hb

/-- Coupled-product decoupling over every field `K`: any affine sheet inside a direct product `∏_i S_i` is contained in the product of its coordinate projections. -/
theorem affine_sheet_in_prod_decouples {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {t : ℕ} (S : Fin t → Set V)
    (z₀ : Fin t → V) (W : Submodule K (Fin t → V))
    (hin : ∀ w ∈ W, ∀ i : Fin t, z₀ i + w i ∈ S i) :
    let Wi : Fin t → Submodule K V := fun i => W.map (LinearMap.proj i)
    (∀ i : Fin t, ∀ v ∈ Wi i, z₀ i + v ∈ S i) ∧
    (∀ f : Fin t → V, f - z₀ ∈ W → ∀ i : Fin t, f i - z₀ i ∈ Wi i) :=
  Proofs.affine_sheet_in_prod_decouples S z₀ W hin

/-- Exponential `t`-block tensorized hyperbolic cover lower bound over every finite field `𝔽_q` (`q ≥ 3`): any (possibly coupled) affine cover of `(Q_b⁻¹(0))^t` has cardinality `≥ L · (q^{b - 1} + 1)^{t - 1}`. -/
theorem hyperbolic_prod_cover_lb_general {K : Type*} [Field K] [Fintype K]
    (hK3 : ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1) {b : ℕ} (hb : 1 ≤ b)
    {L : ℕ} {ι : Type*}
    (hsingle : ∀ (I : Finset ι)
      (z : ι → (Fin b → K) × (Fin b → K))
      (W : ι → Submodule K ((Fin b → K) × (Fin b → K))),
      (∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K b (z α + w) = 0) →
      (∀ p : (Fin b → K) × (Fin b → K), hyperbolicQ K b p = 0 →
        ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) →
      L ≤ I.card) :
    ∀ t : ℕ, 1 ≤ t →
      ∀ (I : Finset ι)
        (z : ι → Fin t → (Fin b → K) × (Fin b → K))
        (W : ι → Submodule K (Fin t → (Fin b → K) × (Fin b → K))),
        (∀ α ∈ I, ∀ w ∈ W α, ∀ i : Fin t, hyperbolicQ K b (z α i + w i) = 0) →
        (∀ f : Fin t → (Fin b → K) × (Fin b → K),
          (∀ i : Fin t, hyperbolicQ K b (f i) = 0) →
          ∃ α ∈ I, f - z α ∈ W α) →
        L * (Fintype.card K ^ (b - 1) + 1) ^ (t - 1) ≤ I.card :=
  Proofs.hyperbolic_prod_cover_lb_general hK3 hb hsingle

open Classical in
/-- Exponential `t`-block `Q_3` `𝔽₄`-sound `Res(⊕)` first-capture seam lower bound (`≥ 20 · 17^{t - 1}`). -/
theorem res_xor_f4_tblock_q3_seam_cover_ge {t n : ℕ} (ht : 1 ≤ t)
    (F : Set (MvPolynomial (Fin n) (ZMod 2)))
    (Clauses : Set (List (LinLit n)))
    (hsound : KSoundEncoding F4 F Clauses)
    (pf : GhostRefutation n Clauses)
    (π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin 3 → F4) × (Fin 3 → F4)))
    (hsurj_var : ∀ f : Fin t → (Fin 3 → F4) × (Fin 3 → F4),
      (∀ i : Fin t, hyperbolicQ F4 3 (f i) = 0) → ∃ z ∈ variety F4 F, π z = f)
    (hconf : ∀ u : Fin pf.lines.length,
      IsFirstCaptureSeamStep F4 F pf.lines u.1 →
      ∀ z ∈ sheet F4 pf.lines[u.1], ∀ i : Fin t, hyperbolicQ F4 3 (π z i) = 0) :
    20 * 17 ^ (t - 1) ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
      IsFirstCaptureSeamStep F4 F pf.lines u.1).card :=
  Proofs.res_xor_f4_tblock_q3_seam_cover_ge ht F Clauses hsound pf π hsurj_var hconf

/-- Strict submultiplicativity wall (`33 < 36 = 6²`): `Q_3⁻¹(0) × Q_3⁻¹(0)` over `𝔽₂` can be covered by 33 linear totally singular product subspaces. -/
theorem hyperbolic_b3_prod_submultiplicative_wall_f2 :
    ∃ (W : Fin 33 → Submodule (ZMod 2)
        (((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) × ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)))),
      (∀ α, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 3 w.1 = 0 ∧ hyperbolicQ (ZMod 2) 3 w.2 = 0) ∧
      (∀ z₁ z₂ : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2),
        hyperbolicQ (ZMod 2) 3 z₁ = 0 → hyperbolicQ (ZMod 2) 3 z₂ = 0 →
        ∃ α : Fin 33, (z₁, z₂) ∈ W α) :=
  Proofs.hyperbolic_b3_prod_submultiplicative_wall_f2

/-- Hyperbolic two-family intersection parity over every field `K` (including characteristic 2): `dim(W₁ ∩ W₂) ≡ b + dim(W₁ ∩ W₀) + dim(W₂ ∩ W₀) (mod 2)` for maximal totally singular subspaces `W₁, W₂`. -/
theorem hyperbolic_max_ts_inter_parity {K : Type*} [Field K] {b : ℕ}
    (W₁ W₂ : Submodule K ((Fin b → K) × (Fin b → K)))
    (hd₁ : Module.finrank K W₁ = b) (hd₂ : Module.finrank K W₂ = b)
    (hQ₁ : ∀ w ∈ W₁, hyperbolicQ K b w = 0)
    (hQ₂ : ∀ w ∈ W₂, hyperbolicQ K b w = 0) :
    Module.finrank K ↥(W₁ ⊓ W₂) % 2 =
      (b + Module.finrank K ↥(W₁ ⊓ stdW0 K b) + Module.finrank K ↥(W₂ ⊓ stdW0 K b)) % 2 :=
  Proofs.hyperbolic_max_ts_inter_parity W₁ W₂ hd₁ hd₂ hQ₁ hQ₂

/-- Universal `𝔽_q` odd-`b` quadratic linear-cover inequality: `N(N - 2)(q - 1) ≤ 2(N - q^{2k})(N - q^{2k} - 1)(q^{2k + 1} - 1)` for all `k ≥ 1`. -/
theorem hyperbolic_odd_fq_linear_cover_ineq {K : Type*} [Field K] [Fintype K] {k : ℕ} (hk : 1 ≤ k)
    {ι : Type*} (I : Finset ι)
    (W : ι → Submodule K ((Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K)))
    (hQ : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K (2 * k + 1) w = 0)
    (hcov : ∀ z : (Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K),
      hyperbolicQ K (2 * k + 1) z = 0 → ∃ α ∈ I, z ∈ W α) :
    let q := Fintype.card K; let N := I.card
    q ^ (2 * k) + 1 ≤ N ∧
    N * (N - 2) * (q - 1) ≤
      2 * (N - q ^ (2 * k)) * (N - q ^ (2 * k) - 1) * (q ^ (2 * k + 1) - 1) :=
  Proofs.hyperbolic_odd_fq_linear_cover_ineq hk I W hQ hcov

/-- Universal `𝔽_q` (`q ≥ 3`) all-affine odd-`b` quadratic cover inequality. -/
theorem hyperbolic_odd_fq_affine_cover_ineq {K : Type*} [Field K] [Fintype K]
    (hK3 : ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1) {k : ℕ} (hk : 1 ≤ k)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K))
    (W : ι → Submodule K ((Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K (2 * k + 1) (z α + w) = 0)
    (hcov : ∀ p : (Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K),
      hyperbolicQ K (2 * k + 1) p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    let q := Fintype.card K; let N := I.card
    q ^ (2 * k) + 1 ≤ N ∧
    N * (N - 2) * (q - 1) ≤
      2 * (N - q ^ (2 * k)) * (N - q ^ (2 * k) - 1) * (q ^ (2 * k + 1) - 1) :=
  Proofs.hyperbolic_odd_fq_affine_cover_ineq hK3 hk I z W hin hcov

/-- Upgraded `Q_5⁻¹(0)` all-affine cover lower bound over `𝔽₃` (`≥ 88`). -/
theorem hyperbolic_b5_f3_cover_ge_88 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → ZMod 3) × (Fin 5 → ZMod 3))
    (W : ι → Submodule (ZMod 3) ((Fin 5 → ZMod 3) × (Fin 5 → ZMod 3)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 3) 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → ZMod 3) × (Fin 5 → ZMod 3),
      hyperbolicQ (ZMod 3) 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    88 ≤ I.card :=
  Proofs.hyperbolic_b5_f3_cover_ge_88 I z W hin hcov

/-- Upgraded `Q_5⁻¹(0)` all-affine cover lower bound over `𝔽₄` (`≥ 267`). -/
theorem hyperbolic_b5_f4_cover_ge_267 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → F4) × (Fin 5 → F4))
    (W : ι → Submodule F4 ((Fin 5 → F4) × (Fin 5 → F4)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ F4 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → F4) × (Fin 5 → F4),
      hyperbolicQ F4 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    267 ≤ I.card :=
  Proofs.hyperbolic_b5_f4_cover_ge_267 I z W hin hcov

open Classical in
/-- Exponential `t`-block `Q_5` `𝔽₄`-sound `Res(⊕)` first-capture seam lower bound (`≥ 267 · 257^{t - 1}`). -/
theorem res_xor_f4_tblock_q5_seam_cover_ge {t n : ℕ} (ht : 1 ≤ t)
    (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n)))
    (hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation n Clauses)
    (π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin 5 → F4) × (Fin 5 → F4)))
    (hsurj_var : ∀ f : Fin t → (Fin 5 → F4) × (Fin 5 → F4),
      (∀ i : Fin t, hyperbolicQ F4 5 (f i) = 0) → ∃ z ∈ variety F4 F, π z = f)
    (hconf : ∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
      ∀ z ∈ sheet F4 pf.lines[u.1], ∀ i : Fin t, hyperbolicQ F4 5 (π z i) = 0) :
    267 * 257 ^ (t - 1) ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
      IsFirstCaptureSeamStep F4 F pf.lines u.1).card :=
  Proofs.res_xor_f4_tblock_q5_seam_cover_ge ht F Clauses hsound pf π hsurj_var hconf

/-- Exact linear cover classification `cover_linear(Q_5⁻¹(0), 𝔽₂) = 20`, matching a 20-sheet linear 5-subspace cover. -/
theorem ip_f2_b5_linear_cover_exact_20 :
    (∀ {ι : Type*} (I : Finset ι)
      (W : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 5 w = 0) →
      (∀ z : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 z = 0 → ∃ α ∈ I, z ∈ W α) →
      20 ≤ I.card) ∧
    (∃ (W : Fin 20 → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ i, Module.finrank (ZMod 2) (W i) = 5) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) 5 w = 0) ∧
      (∀ z : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 z = 0 → ∃ i, z ∈ W i)) :=
  Proofs.ip_f2_b5_linear_cover_exact_20

/-- Sharp nonzero-fiber dimension ceiling over every field `K`: no `b`-dimensional affine sheet can lie in `Q_b⁻¹(c)` for `c ≠ 0`. -/
theorem hyperbolic_no_dim_b_sheet_in_nonzero_fiber {K : Type*} [Field K] {b : ℕ}
    (z₀ : (Fin b → K) × (Fin b → K)) (W : Submodule K ((Fin b → K) × (Fin b → K)))
    (val : K) (hval : val ≠ 0) (hconst : ∀ w ∈ W, hyperbolicQ K b (z₀ + w) = val) :
    Module.finrank K W < b :=
  Proofs.hyperbolic_no_dim_b_sheet_in_nonzero_fiber z₀ W val hval hconst

/-- Unconditional all-affine `𝔽₂` odd-`b` cover lower bound `≥ 2^{2k} + 3` for all `k ≥ 2`. -/
theorem ip_f2_odd_affine_cover_ge_2pow2k_add_3 {k : ℕ} (hk : 2 ≤ k) :
    ∀ {ι : Type*} (I : Finset ι)
      (z : ι → (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2))
      (W : ι → Submodule (ZMod 2) ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2))),
      (∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) (2 * k + 1) (z α + w) = 0) →
      (∀ p : (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2),
        hyperbolicQ (ZMod 2) (2 * k + 1) p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) →
      2 ^ (2 * k) + 3 ≤ I.card :=
  Proofs.ip_f2_odd_affine_cover_ge_2pow2k_add_3 hk

/-- Tightened unconditional all-affine bracket `[19, 20]` for `cover(Q_5⁻¹(0), 𝔽₂)`. -/
theorem ip_f2_b5_affine_cover_bracket_19_20 :
    (∀ {ι : Type*} (I : Finset ι)
      (z : ι → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))
      (W : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 5 (z α + w) = 0) →
      (∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2),
        hyperbolicQ (ZMod 2) 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) →
      19 ≤ I.card) ∧
    (∃ (W : Fin 20 → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ i, Module.finrank (ZMod 2) (W i) = 5) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) 5 w = 0) ∧
      (∀ z : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 z = 0 → ∃ i, z ∈ W i)) :=
  Proofs.ip_f2_b5_affine_cover_bracket_19_20

/-- Tightened unconditional full 10-bit cube monochromatic cover bracket `[50, 51]` for `Q_5` over `𝔽₂`. -/
theorem ip_f2_b5_full_cube_cover_bracket_50_51 :
    (∀ {ι : Type*} (I : Finset ι)
      (z : ι → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))
      (W : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ α ∈ I, ∃ val : ZMod 2, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 5 (z α + w) = val) →
      (∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) →
      50 ≤ I.card) ∧
    (∃ (zOf : Fin 51 → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))
      (WOf : Fin 51 → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ i, ∃ val : ZMod 2, ∀ w ∈ WOf i, hyperbolicQ (ZMod 2) 5 (zOf i + w) = val) ∧
      (∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), ∃ i, p ∈ affineSheetSet (zOf i) (WOf i))) :=
  Proofs.ip_f2_b5_full_cube_cover_bracket_50_51

/-- Field-universal codimension-3 surjectivity for `(3, 4)` rectangular matrix multiplication `(X, Y) ↦ X * Yᵀ` over every field `K`. -/
theorem matmul_34_surjective_of_codim_le_3 {K : Type*} [Field K]
    (z₀ : Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K)
    (W : Submodule K (Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K))
    (hdim : 21 ≤ Module.finrank K W) (T : Matrix (Fin 3) (Fin 3) K) :
    ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T :=
  Proofs.matmul_34_surjective_of_codim_le_3 z₀ W hdim T

/-- Exact classification `minAvoidCodim(3, 4, K) = 4` over every field `K`. -/
theorem matmul_34_exact_min_avoid_codim {K : Type*} [Field K] :
    (∀ (z₀ : Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K)
       (W : Submodule K (Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K)),
       21 ≤ Module.finrank K W →
       ∀ T : Matrix (Fin 3) (Fin 3) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ∧
    (∃ (z₀ : Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K)
       (W : Submodule K (Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K))
       (T : Matrix (Fin 3) (Fin 3) K),
       Module.finrank K W + 4 = 24 ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) :=
  Proofs.matmul_34_exact_min_avoid_codim

/-- Upgraded finite-field `(3, 4)` avoiding sheet-cover lower bound `≥ |K|⁴`. -/
theorem matmul_34_sheet_cover_lb {K : Type*} [Field K] [Fintype K]
    {ι : Type*} (I : Finset ι)
    (z : ι → Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K)
    (W : ι → Submodule K (Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K))
    (havoid : ∀ α ∈ I, ∃ T : Matrix (Fin 3) (Fin 3) K, ∀ w ∈ W α, (z α + w).1 * (z α + w).2ᵀ ≠ T)
    (hcover : ∀ p : Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K, ∃ α ∈ I, p - z α ∈ W α) :
    Fintype.card K ^ 4 ≤ I.card :=
  Proofs.matmul_34_sheet_cover_lb I z W havoid hcover

open Classical in
/-- Upgraded `(3, 4)` `𝔽₄`-sound `Res(⊕)` lower bounds: nonempty-sheet codimension & width `≥ 4`, Boolean input-line-index count `≥ 16`, and `𝔽₄`-domain cover `≥ 256` (allowing clause-dependent avoided targets). -/
theorem res_xor_f4_matmul_34_upgraded_lb :
    (∀ (Clauses : Set (List (LinLit 24))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 3) (b := 4) (by omega)} Clauses →
      ∀ (pf : GhostRefutation 24 Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty →
          4 ≤ 24 - Module.finrank F4 (clauseDir F4 C) ∧ 4 ≤ C.length) ∧
        16 ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit 24)),
      (∀ α ∈ I, ∃ T : Matrix (Fin 3) (Fin 3) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 3 4 z).1 * (vecToMatPairEquiv F4 3 4 z).2ᵀ ≠ T) →
      (∀ z : Fin 24 → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      256 ≤ I.card) :=
  Proofs.res_xor_f4_matmul_34_upgraded_lb

end HyperbolicResXor
