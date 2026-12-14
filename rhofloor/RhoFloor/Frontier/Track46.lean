module

public import RhoFloor.Frontier.Track46RectCore
public import RhoFloor.Frontier.Track46Rect
public import RhoFloor.Frontier.Track46Hyperbolic

/-!
# Track 46. Induced lower bounds for F₄-sound resolution with parity

The proof uses the fiber over ω E₀₀. The codimension and width estimates
require a nonempty falsifier sheet. Input lines are counted by index.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace RhoFloor.Frontier.Track46

open Module Submodule Matrix
open RhoFloor.Frontier.Track20
open RhoFloor.Frontier.Track31
open RhoFloor.Frontier.Track37

open Classical in
theorem res_xor_f4_rect_matmul_m5_upgraded_width_and_count {m b : ℕ}
    (hm : 5 ≤ m) (hmb : m < b) :
    (∀ (Clauses : Set (List (LinLit (2 * m * b)))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := m) (b := b) (by omega)} Clauses →
      ∀ (pf : GhostRefutation (2 * m * b) Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty →
          b - m + 5 ≤ 2 * m * b - finrank F4 (clauseDir F4 C) ∧ b - m + 5 ≤ C.length) ∧
        2 ^ (b - m + 5) ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
          pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit (2 * m * b))),
      (∀ α ∈ I, ∃ T : Matrix (Fin m) (Fin m) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 m b z).1 * (vecToMatPairEquiv F4 m b z).2ᵀ ≠ T) →
      (∀ z : Fin (2 * m * b) → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      4 ^ (b - m + 5) ≤ I.card) := by
  let e := vecToMatPairEquiv F4 m b
  refine ⟨fun Clauses hsound pf => ?_, fun I C havoid hcover => ?_⟩
  · let T₀ : Matrix (Fin m) (Fin m) F4 := Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ F4.omega
    have hT00 : T₀ ⟨0, by omega⟩ ⟨0, by omega⟩ = F4.omega := by simp [T₀, Matrix.single]
    have hcod_ge : ∀ C ∈ Clauses, (sheet F4 C).Nonempty →
        b - m + 5 ≤ 2 * m * b - finrank F4 (clauseDir F4 C) ∧ b - m + 5 ≤ C.length := fun C hC ⟨z₀, hz₀⟩ => by
      have hcod_ub : 2 * m * b - finrank F4 (clauseDir F4 C) ≤ C.length :=
        (sheet_eq_affine_and_codim_invariance F4 C).2.1
      have hdim_le : finrank F4 (clauseDir F4 C) + (b - m + 5) ≤ 2 * m * b := by
        by_contra hgt; push Not at hgt
        have hcod_le : 2 * m * b - (b - m + 4) ≤ finrank F4 ((clauseDir F4 C).map e.toLinearMap) := by
          rw [LinearEquiv.finrank_map_eq]; omega
        obtain ⟨w, hw, hEq⟩ := matmul_surjective_of_codim_le_b_sub_m_add_4 hm hmb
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
      have hcod : b - m + 5 ≤ 2 * m * b - finrank F4 (clauseDir F4 C) := by omega
      exact ⟨hcod, hcod.trans hcod_ub⟩
    refine ⟨hcod_ge, ?_⟩
    let I : Finset (Fin pf.lines.length) := Finset.univ.filter fun u => pf.lines[u.1] ∈ Clauses
    let S : Fin pf.lines.length → Finset (Fin (2 * m * b) → ZMod 2) := fun u =>
      Finset.univ.filter fun x => x ∈ sheet (ZMod 2) pf.lines[u.1]
    have hcov : (Finset.univ : Finset (Fin (2 * m * b) → ZMod 2)) ⊆ I.biUnion S := fun x _ => by
      obtain ⟨u, huC, hxu⟩ := refutation_inputClauses_cover_bool pf x
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩⟩
    have hcard_le : ∀ u ∈ I, (S u).card * 2 ^ (b - m + 5) ≤ 2 ^ (2 * m * b) := fun u hu => by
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
    have hmul : 2 ^ (2 * m * b) * 2 ^ (b - m + 5) ≤ I.card * 2 ^ (2 * m * b) := calc
      2 ^ (2 * m * b) * 2 ^ (b - m + 5) ≤ (∑ u ∈ I, (S u).card) * 2 ^ (b - m + 5) := Nat.mul_le_mul_right _ hunion
      _ = ∑ u ∈ I, (S u).card * 2 ^ (b - m + 5) := Finset.sum_mul _ _ _
      _ ≤ ∑ _u ∈ I, 2 ^ (2 * m * b) := Finset.sum_le_sum hcard_le
      _ = I.card * 2 ^ (2 * m * b) := by simp
    rw [mul_comm] at hmul; exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  · let I' := I.filter fun α => (sheet F4 (C α)).Nonempty
    have hpick : ∀ α, ∃ z₀ : Fin (2 * m * b) → F4, α ∈ I' → z₀ ∈ sheet F4 (C α) := fun α => by
      by_cases h : α ∈ I'
      · obtain ⟨z₀, hz₀⟩ := (Finset.mem_filter.mp h).2; exact ⟨z₀, fun _ => hz₀⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose z₀ hz₀ using hpick
    have hlb := matmul_rect_sheet_cover_lb_m5 (K := F4) hm hmb I' (fun α => e (z₀ α))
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
theorem res_xor_f4_matmul_m5_induced_lb {b : ℕ} (hb : 6 ≤ b) :
    (∃ (z₀ : Matrix (Fin 5) (Fin b) F4 × Matrix (Fin 5) (Fin b) F4)
       (W : Submodule F4 (Matrix (Fin 5) (Fin b) F4 × Matrix (Fin 5) (Fin b) F4))
       (T : Matrix (Fin 5) (Fin 5) F4),
       finrank F4 W + b = 10 * b ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) ∧
    (∀ (Clauses : Set (List (LinLit (2 * 5 * b)))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 5) (b := b) (by omega)} Clauses →
      ∀ (pf : GhostRefutation (2 * 5 * b) Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty →
          b ≤ 2 * 5 * b - finrank F4 (clauseDir F4 C) ∧ b ≤ C.length) ∧
        2 ^ b ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit (2 * 5 * b))),
      (∀ α ∈ I, ∃ T : Matrix (Fin 5) (Fin 5) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 5 b z).1 * (vecToMatPairEquiv F4 5 b z).2ᵀ ≠ T) →
      (∀ z : Fin (2 * 5 * b) → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      4 ^ b ≤ I.card) := by
  have hbm : b - 5 + 5 = b := by omega
  have h1 := (matmul_m5_rect_exact_min_avoid_codim (K := F4) hb).2
  have h2 := res_xor_f4_rect_matmul_m5_upgraded_width_and_count (m := 5) (b := b) (by omega) (by omega)
  rw [hbm] at h2
  exact ⟨h1, h2.1, h2.2⟩

open Classical in
theorem res_xor_f4_matmul_diag_induced_lb {m : ℕ} (hm : 5 ≤ m) :
    (∀ (Clauses : Set (List (LinLit (2 * m * (m + 1))))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := m) (b := m + 1) (by omega)} Clauses →
      ∀ (pf : GhostRefutation (2 * m * (m + 1)) Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty → 6 ≤ (2 * m * (m + 1)) - finrank F4 (clauseDir F4 C) ∧ 6 ≤ C.length) ∧
        64 ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit (2 * m * (m + 1)))),
      (∀ α ∈ I, ∃ T : Matrix (Fin m) (Fin m) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 m (m + 1) z).1 * (vecToMatPairEquiv F4 m (m + 1) z).2ᵀ ≠ T) →
      (∀ z : Fin (2 * m * (m + 1)) → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      4096 ≤ I.card) := by
  have h := res_xor_f4_rect_matmul_m5_upgraded_width_and_count (m := m) (b := m + 1) (by omega) (by omega)
  rw [show m + 1 - m = 1 by omega] at h
  exact h

open Classical in
theorem res_xor_f4_matmul_56_induced_lb :
    (∀ (Clauses : Set (List (LinLit 60))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 5) (b := 6) (by omega)} Clauses →
      ∀ (pf : GhostRefutation 60 Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty → 6 ≤ 60 - finrank F4 (clauseDir F4 C) ∧ 6 ≤ C.length) ∧
        64 ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit 60)),
      (∀ α ∈ I, ∃ T : Matrix (Fin 5) (Fin 5) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 5 6 z).1 * (vecToMatPairEquiv F4 5 6 z).2ᵀ ≠ T) →
      (∀ z : Fin 60 → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      4096 ≤ I.card) := by
  exact res_xor_f4_matmul_diag_induced_lb (m := 5) (by omega)

open Classical in
theorem res_xor_f4_matmul_67_induced_lb :
    (∀ (Clauses : Set (List (LinLit 84))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 6) (b := 7) (by omega)} Clauses →
      ∀ (pf : GhostRefutation 84 Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty → 6 ≤ 84 - finrank F4 (clauseDir F4 C) ∧ 6 ≤ C.length) ∧
        64 ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit 84)),
      (∀ α ∈ I, ∃ T : Matrix (Fin 6) (Fin 6) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 6 7 z).1 * (vecToMatPairEquiv F4 6 7 z).2ᵀ ≠ T) →
      (∀ z : Fin 84 → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      4096 ≤ I.card) := by
  exact res_xor_f4_matmul_diag_induced_lb (m := 6) (by omega)

/-- The distinguished fiber has a point, and all its points lie in the variety. -/
theorem rect_matmul_f4_omega_fiber {m b : ℕ} (hm : 5 ≤ m) (hmb : m < b) :
    let T : Matrix (Fin m) (Fin m) F4 := Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ F4.omega
    let e := vecToMatPairEquiv F4 m b
    let D := {z | (e z).1 * (e z).2ᵀ = T}
    D.Nonempty ∧ D ⊆ variety F4 {rectMatmulUnsatPoly (m := m) (b := b) (by omega)} := by
  intro T e D
  constructor
  · obtain ⟨w,_,hw⟩ := matmul_surjective_of_codim_le_b_sub_m_add_4 hm hmb 0 ⊤
      (by rw [finrank_top, Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin,
        Fintype.card_fin]; rw [two_mul,add_mul,Module.finrank_self,mul_one]; exact Nat.sub_le _ _) T
    refine ⟨e.symm w, ?_⟩
    change (e (e.symm w)).1 * (e (e.symm w)).2ᵀ = T
    rw [e.apply_symm_apply]
    simpa using hw
  · exact fun z hz => rectMatmulUnsatPoly_f4_contains_fiber (by omega) T
      (by simp [T,Matrix.single]) z hz

/-! A truth table supplies a sound instance with a refutation. Prefix
validity and the literal calculation follow Track 31. -/

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl
private def pinLit (n : ℕ) (i : Fin n) (val : ZMod 2) : LinLit n := ⟨Pi.single i 1, val + 1⟩

private lemma isFalsified_pinLit (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (i : Fin n) (val : ZMod 2) (z : Fin n → K) :
    isFalsified K (pinLit n i val) z ↔ z i = algebraMap (ZMod 2) K val := by
  have h11 : val + 1 + 1 = val := by rcases zmod2_eq_zero_or_one val with rfl | rfl <;> decide
  have hev : evalLin K (Pi.single i 1) z = z i := by
    unfold evalLin; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  simp only [isFalsified, pinLit, hev, h11]

private def SimpleValidPrefix (n : ℕ) (Clauses : Set (List (LinLit n))) (L : List (List (LinLit n))) : Prop :=
  ∀ (idx : ℕ) (hidx : idx < L.length), L[idx] ∈ Clauses ∨
    ∃ (p q : ℕ), p < idx ∧ q < idx ∧ ∃ (hp : p < L.length) (hq : q < L.length),
      sheet (ZMod 2) L[idx] ⊆ sheet (ZMod 2) L[p] ∪ sheet (ZMod 2) L[q]

private lemma simpleValid_snoc_in {n : ℕ} {Clauses : Set (List (LinLit n))} {L : List (List (LinLit n))} {C : List (LinLit n)}
    (hL : SimpleValidPrefix n Clauses L) (hC : C ∈ Clauses) : SimpleValidPrefix n Clauses (L ++ [C]) := fun idx hidx => by
  by_cases hlt : idx < L.length
  · rw [List.getElem_append_left hlt]; rcases hL idx hlt with h1 | ⟨p, q, hp, hq, hpl, hql, himp⟩
    · exact Or.inl h1
    · refine Or.inr ⟨p, q, hp, hq, by simp; omega, by simp; omega, ?_⟩
      rwa [List.getElem_append_left hpl, List.getElem_append_left hql]
  · have heq : idx = L.length := by simp at hidx; omega
    subst heq; simp [hC]

private lemma simpleValid_snoc_sem2 {n : ℕ} {Clauses : Set (List (LinLit n))} {L : List (List (LinLit n))}
    {C C₁ C₂ : List (LinLit n)} (hL : SimpleValidPrefix n Clauses L) (h1 : C₁ ∈ L) (h2 : C₂ ∈ L)
    (himp : sheet (ZMod 2) C ⊆ sheet (ZMod 2) C₁ ∪ sheet (ZMod 2) C₂) : SimpleValidPrefix n Clauses (L ++ [C]) := fun idx hidx => by
  by_cases hlt : idx < L.length
  · rw [List.getElem_append_left hlt]; rcases hL idx hlt with ha | ⟨p, q, hp, hq, hpl, hql, hsub⟩
    · exact Or.inl ha
    · refine Or.inr ⟨p, q, hp, hq, by simp; omega, by simp; omega, ?_⟩
      rwa [List.getElem_append_left hpl, List.getElem_append_left hql]
  · have heq : idx = L.length := by simp at hidx; omega
    subst heq; obtain ⟨p, hp, hLp⟩ := List.mem_iff_getElem.mp h1; obtain ⟨q, hq, hLq⟩ := List.mem_iff_getElem.mp h2; refine Or.inr ⟨p, q, hp, hq, by simp; omega, by simp; omega, ?_⟩
    simpa [List.getElem_append_left hp, List.getElem_append_left hq, hLp, hLq] using himp

private def pins (n : ℕ) : Set (List (LinLit n)) :=
  {C | ∀ z ∈ sheet F4 C, ∀ i, ∃ a : ZMod 2, z i = algebraMap (ZMod 2) F4 a}

private lemma pin_tree {n : ℕ} (r : Finset (Fin n)) :
    ∀ C : List (LinLit n),
    (∀ z ∈ sheet F4 C, ∀ i ∉ r, ∃ a : ZMod 2, z i = algebraMap (ZMod 2) F4 a) →
    ∀ L, SimpleValidPrefix n (pins n) L →
      ∃ L', SimpleValidPrefix n (pins n) L' ∧ L ⊆ L' ∧ C ∈ L' := by
  induction r using Finset.induction_on with
  | empty =>
    intro C hc L hl
    have hin : C ∈ pins n := fun z hz i => hc z hz i (Finset.notMem_empty _)
    exact ⟨_,simpleValid_snoc_in hl hin,List.subset_append_left _ _,by simp⟩
  | @insert i r _ ih =>
    intro C hc L hl
    let D := fun a => pinLit n i a :: C
    have hd (a : ZMod 2) : ∀ z ∈ sheet F4 (D a), ∀ j ∉ r,
        ∃ c : ZMod 2, z j = algebraMap (ZMod 2) F4 c := by
      intro z hz j hj
      rw [show D a = _ :: C from rfl,sheet_cons,Set.mem_inter_iff,
        Set.mem_ofPred_eq,isFalsified_pinLit] at hz
      by_cases h : j = i
      · exact ⟨a,h ▸ hz.1⟩
      exact hc z hz.2 j (by simp [h,hj])
    obtain ⟨L₀,h₀,hs₀,hc₀⟩ := ih _ (hd 0) L hl
    obtain ⟨L₁,h₁,hs₁,hc₁⟩ := ih _ (hd 1) L₀ h₀
    have himp : sheet (ZMod 2) C ⊆ sheet (ZMod 2) (D 0) ∪ sheet (ZMod 2) (D 1) := by
      intro x hx
      simp only [D,Set.mem_union,sheet_cons,Set.mem_inter_iff,Set.mem_ofPred_eq,isFalsified_pinLit]
      rcases zmod2_eq_zero_or_one (x i) with h|h
      · exact Or.inl ⟨by simpa using h,hx⟩
      · exact Or.inr ⟨by simpa using h,hx⟩
    exact ⟨_,simpleValid_snoc_sem2 h₁ (hs₁ hc₀) hc₁ himp,
      fun _ hx => List.mem_append_left _ (hs₁ (hs₀ hx)),by simp⟩

private lemma pin_refutation (n : ℕ) : Nonempty (GhostRefutation n (pins n)) := by
  obtain ⟨L,hL,_,h⟩ := pin_tree (n := n) Finset.univ [] (by simp) [] (by simp [SimpleValidPrefix])
  have hv := simpleValid_snoc_sem2 hL h h (fun _ hx => Or.inl hx)
  exact ⟨{ lines := L ++ [[]]
           valid := fun idx hidx => by
             rcases hv idx hidx with hC | ⟨p,q,hp,hq,hpl,hql,himp⟩
             · exact GhostRefStep.inputClause hC
             · exact GhostRefStep.sem2 p q hp hq hpl hql himp
           refutes := by rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl }⟩

/-- The soundness, refutation and nonempty input hypotheses can hold together. -/
theorem res_xor_f4_rect_matmul_nonvacuous {m b : ℕ} (hm : 1 ≤ m) :
    ∃ Clauses : Set (List (LinLit (2 * m * b))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := m) (b := b) (by omega)} Clauses ∧
      Nonempty (GhostRefutation (2 * m * b) Clauses) ∧
      ∃ C ∈ Clauses, (sheet F4 C).Nonempty := by
  let n := 2 * m * b
  refine ⟨pins n,?_,pin_refutation n,?_⟩
  · intro C hc
    apply Set.eq_empty_of_forall_notMem
    rintro z ⟨hz,hv⟩
    choose a ha using hc z hz
    let φ := Algebra.ofId (ZMod 2) F4
    have he : z = fun i => φ (a i) := funext ha
    have h : a ∈ variety (ZMod 2) {rectMatmulUnsatPoly (m := m) (b := b) (by omega)} := by
      intro p hp
      apply φ.injective
      change φ (MvPolynomial.aeval a p) = φ 0
      rw [map_zero,MvPolynomial.comp_aeval_apply,← he]
      exact hv p hp
    rw [rectMatmulUnsatPoly_bool_unsat] at h
    exact h
  · let C := List.ofFn fun i : Fin n => pinLit n i 0
    have hc (i : Fin n) : pinLit n i 0 ∈ C := List.mem_ofFn.mpr ⟨i,rfl⟩
    refine ⟨C,fun z hz i => ⟨0,(isFalsified_pinLit F4 i 0 z).mp (hz _ (hc i))⟩,0,?_⟩
    intro l hl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    rw [isFalsified_pinLit]; simp

end RhoFloor.Frontier.Track46
