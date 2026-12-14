module

public import RectAvoidAndHyperbolicGrowth.Track20Rect
public import RectAvoidAndHyperbolicGrowth.Track20Hyperbolic

/-!
# Self-Contained `𝔽₄` & `K`-Sound `Res(⊕)` Seam Conservation, `Q_3` / `X * Yᵀ` / `t`-Block Bounds, & Walls

Self-contained pure-Mathlib4 proofs of:
- Universal `K`-sound `Res(⊕)` / `Sem-Lin` first-capture seam conservation (`seam_conservation_cover`),
  scalar-extension sheet monotonicity (`sheet_mono_of_bool_sheet_mono`), exact binary leakage formulas,
  Boolean input cover (`refutation_inputClauses_cover_bool`), and affine codimension invariance.
- Exact `b = 3` hyperbolic `𝔽₄` cover (`= 20`), non-vacuous first-capture seam lower bound (`≥ 20`),
  kernel-certified satisfiable witnesses, and the unconfined 1-step rim-sealing wall.
- Unconditional rectangular `X * Yᵀ` `𝔽₄`-sound `Res(⊕)` width & input-line-index bounds, `≥ 4^{b-m+2}`
  `𝔽₄`-domain cover bounds, and exact `m = 2` avoiding codimension.
- Coupled-product decoupling, exponential `t`-block lower bounds (`≥ 20 · 17^{t-1}`), and the
  kernel-verified `33 < 36` submultiplicativity wall on `Q_3⁻¹(0)²` over `𝔽₂`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RectAvoidAndHyperbolicGrowth.F4

theorem card_eq_four : Fintype.card F4 = 4 := rfl

theorem omega_sq_add_omega_add_one : F4.omega ^ 2 + F4.omega + 1 = 0 := by
  change mul (mul omega omega) one + omega + one = zero; decide

theorem omega_ne_zero : F4.omega ≠ 0 := by decide
theorem omega_ne_one : F4.omega ≠ 1 := by decide

theorem omega1_sq_add_omega1_add_one : F4.omega1 ^ 2 + F4.omega1 + 1 = 0 := by
  change mul (mul omega1 omega1) one + omega1 + one = zero; decide


end RectAvoidAndHyperbolicGrowth.F4

namespace RectAvoidAndHyperbolicGrowth.Proofs

/-- Predicate that a field element `v ∈ K` lies on the Boolean floor `{0, 1} ⊆ K`. -/
def isBooleanVal (K : Type*) [Field K] [Algebra (ZMod 2) K] (v : K) : Prop :=
  v = 0 ∨ v = 1

open scoped BigOperators Matrix
open Module Submodule

/-! ## Section 1 — Self-Contained `𝔽₄` & Universal `K`-Sound `Res(⊕)` Seam Conservation -/

section Section1F4AndSeamConservation


lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

lemma char2_add_self {K : Type*} [Ring K] [Algebra (ZMod 2) K] (x : K) : x + x = 0 := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  have h11 : (1 : K) + 1 = 0 := by rw [← map_one (algebraMap (ZMod 2) K), ← map_add, h2, map_zero]
  calc x + x = 1 * x + 1 * x := by rw [one_mul]
    _ = (1 + 1) * x := (add_mul 1 1 x).symm
    _ = 0 * x := by rw [h11]
    _ = 0 := zero_mul x

private lemma algebraMap_zmod2_pair_eq_bool {K : Type*} [Ring K] [Algebra (ZMod 2) K]
    (b : ZMod 2) (v : K) :
    (v = algebraMap (ZMod 2) K b ∨ v = algebraMap (ZMod 2) K (b + 1)) ↔ (v = 0 ∨ v = 1) := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, map_one, map_zero, or_comm]

private lemma exists_dual_eq_one_of_ne_zero {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    {q : E} (hq : q ≠ 0) :
    ∃ g : E →ₗ[F] F, g q = 1 := by
  classical
  let L : Submodule F E := Submodule.span F {q}; obtain ⟨M, hLM⟩ := Submodule.exists_isCompl L; let proj : E →ₗ[F] L := L.projectionOnto M hLM
  let coord : L ≃ₗ[F] F := (LinearEquiv.toSpanNonzeroSingleton F E q hq).symm; refine ⟨coord.toLinearMap.comp proj, ?_⟩
  have hqL : q ∈ L := Submodule.subset_span (Set.mem_singleton q); have hproj : proj q = ⟨q, hqL⟩ := Submodule.projectionOnto_apply_left hLM ⟨q, hqL⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hproj]; change (LinearEquiv.toSpanNonzeroSingleton F E q hq).symm ⟨q, hqL⟩ = 1
  apply (LinearEquiv.toSpanNonzeroSingleton F E q hq).injective; rw [LinearEquiv.apply_symm_apply]; apply Subtype.ext; change q = (1 : F) • q; rw [one_smul]

private lemma exists_linearMap_vanishing_on_eq_one {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (W : Submodule F V) {v : V} (hv : v ∉ W) :
    ∃ ψ : V →ₗ[F] F, (∀ w ∈ W, ψ w = 0) ∧ ψ v = 1 := by
  have hq : W.mkQ v ≠ 0 := by intro h; exact hv ((Submodule.Quotient.mk_eq_zero W).mp h)
  obtain ⟨g, hg⟩ := exists_dual_eq_one_of_ne_zero (F := F) hq; refine ⟨g.comp W.mkQ, ?_, hg⟩
  intro w hw
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero]

private lemma exists_linearMap_extension {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (W : Submodule F V) (g : W →ₗ[F] F) :
    ∃ ψ : V →ₗ[F] F, ∀ w : W, ψ w.1 = g w := by
  classical
  obtain ⟨M, hWM⟩ := Submodule.exists_isCompl W; let proj : V →ₗ[F] W := W.projectionOnto M hWM; refine ⟨g.comp proj, fun w => ?_⟩
  simp only [LinearMap.comp_apply]; have hproj : proj w.1 = w := Submodule.projectionOnto_apply_left hWM w; rw [hproj]


lemma evalLin_add (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (a₁ a₂ : Fin n → ZMod 2) (z : Fin n → K) :
    evalLin K (a₁ + a₂) z = evalLin K a₁ z + evalLin K a₂ z := by
  unfold evalLin; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.add_apply, map_add, add_mul]

lemma evalLin_zero (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (z : Fin n → K) : evalLin K 0 z = 0 := by
  simp [evalLin]

lemma evalLin_add_right (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (a : Fin n → ZMod 2) (z₁ z₂ : Fin n → K) :
    evalLin K a (z₁ + z₂) = evalLin K a z₁ + evalLin K a z₂ := by
  unfold evalLin; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by simp [Pi.add_apply, mul_add]

lemma evalLin_smul_right (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (a : Fin n → ZMod 2) (c : K) (z : Fin n → K) :
    evalLin K a (c • z) = c * evalLin K a z := by
  unfold evalLin; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply, smul_eq_mul]; ring


lemma sheet_nil (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ} :
    sheet K ([] : List (LinLit n)) = Set.univ := by
  ext z; simp [sheet]

lemma sheet_cons (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (l : LinLit n) (C : List (LinLit n)) :
    sheet K (l :: C) = { z | isFalsified K l z } ∩ sheet K C := by
  ext z; simp [sheet]

lemma sheet_append (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (C₁ C₂ : List (LinLit n)) :
    sheet K (C₁ ++ C₂) = sheet K C₁ ∩ sheet K C₂ := by
  ext z; simp [sheet, or_imp, forall_and]


/-- Scalar extension of `𝔽₂`-sheet inclusion to ANY field extension `K / 𝔽₂`. -/
theorem sheet_mono_of_bool_sheet_mono (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    {D C : List (LinLit n)} (hsub : sheet (ZMod 2) D ⊆ sheet (ZMod 2) C) :
    sheet K D ⊆ sheet K C := by
  classical
  let Φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin D.length → ZMod 2) :=
    { toFun := fun x j => ∑ i : Fin n, (D[j]).coeff i * x i
      map_add' := fun x y => by ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext j; simp [Finset.mul_sum]; congr 1; ext i; ring }
  let bD : Fin D.length → ZMod 2 := fun j => (D[j]).rhs + 1
  have hmemD : ∀ x : Fin n → ZMod 2, x ∈ sheet (ZMod 2) D ↔ Φ x = bD := by
    intro x; constructor
    · intro hx; ext j; have hj := hx (D[j]) (List.getElem_mem j.isLt); simpa [isFalsified, evalLin, Φ, bD] using hj
    · intro hΦ l hl; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl; have hjj := congrFun hΦ ⟨j, hj⟩; simpa [isFalsified, evalLin, Φ, bD] using hjj
  by_cases hEmpty : ∃ x₀ : Fin n → ZMod 2, x₀ ∈ sheet (ZMod 2) D
  · obtain ⟨x₀, hx₀D⟩ := hEmpty; have hx₀C : x₀ ∈ sheet (ZMod 2) C := hsub hx₀D; intro z hzD l hlC
    let φl : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => ∑ i : Fin n, l.coeff i * x i
        map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          congr 1; ext i; ring }
    have hker : LinearMap.ker Φ ≤ LinearMap.ker φl := by
      intro v hv; have hxv : x₀ + v ∈ sheet (ZMod 2) D := by rw [hmemD] at hx₀D ⊢; rw [map_add, hv, add_zero, hx₀D]
      have h1 : φl (x₀ + v) = l.rhs + 1 := by simpa [isFalsified, evalLin, φl] using hsub hxv l hlC
      have h0 : φl x₀ = l.rhs + 1 := by simpa [isFalsified, evalLin, φl] using hx₀C l hlC
      rw [map_add, h0] at h1
      have hsub0 : (l.rhs + 1) + φl v - (l.rhs + 1) = (l.rhs + 1) - (l.rhs + 1) :=
        congrArg (· - (l.rhs + 1)) h1
      simpa [LinearMap.mem_ker] using hsub0
    let g_range : LinearMap.range Φ →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun y => φl y.2.choose
        map_add' := fun y₁ y₂ => by
          have hd : (y₁ + y₂).2.choose - (y₁.2.choose + y₂.2.choose) ∈ LinearMap.ker Φ := by
            rw [LinearMap.mem_ker, map_sub, map_add, y₁.2.choose_spec, y₂.2.choose_spec,
              (y₁ + y₂).2.choose_spec]; simp
          have h0 := hker hd; rw [LinearMap.mem_ker, map_sub, map_add, sub_eq_zero] at h0; exact h0
        map_smul' := fun c y => by
          have hd : (c • y).2.choose - c • y.2.choose ∈ LinearMap.ker Φ := by rw [LinearMap.mem_ker, map_sub, map_smul, y.2.choose_spec, (c • y).2.choose_spec]; simp
          have h0 := hker hd
          rw [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at h0; exact h0 }
    obtain ⟨ψ, hψ⟩ := exists_linearMap_extension (LinearMap.range Φ) g_range
    have hψΦ : ∀ v : Fin n → ZMod 2, ψ (Φ v) = φl v := by
      intro v; have h1 := hψ ⟨Φ v, ⟨v, rfl⟩⟩; dsimp only [g_range, LinearMap.coe_mk, AddHom.coe_mk] at h1
      have hd : (⟨Φ v, ⟨v, rfl⟩⟩ : LinearMap.range Φ).2.choose - v ∈ LinearMap.ker Φ := by
        rw [LinearMap.mem_ker, map_sub, (⟨Φ v, ⟨v, rfl⟩⟩ : LinearMap.range Φ).2.choose_spec,
          sub_self]
      have h0 := hker hd; rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h0; exact h1.trans h0
    let w : Fin D.length → ZMod 2 := fun j => ψ (Pi.single j 1)
    have hψ_eval : ∀ y : Fin D.length → ZMod 2, ψ y = ∑ j : Fin D.length, w j * y j := by
      intro y; have hy : y = ∑ j : Fin D.length, y j • Pi.single j (1 : ZMod 2) := by ext k; simp [Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hcoeff : ∀ i : Fin n, l.coeff i = ∑ j : Fin D.length, w j * (D[j]).coeff i := by
      intro i; have hi := hψΦ (Pi.single i 1); rw [hψ_eval] at hi; have hφi : φl (Pi.single i 1) = l.coeff i := by simp [φl, Pi.single_apply]
      have hΦi : ∀ j : Fin D.length, Φ (Pi.single i 1) j = (D[j]).coeff i := fun j => by simp [Φ, Pi.single_apply]
      rw [hφi] at hi; simpa [hΦi] using hi.symm
    have hrhs : l.rhs + 1 = ∑ j : Fin D.length, w j * ((D[j]).rhs + 1) := by
      have hx := hψΦ x₀; rw [hψ_eval, (hmemD x₀).mp hx₀D] at hx; have hφx : φl x₀ = l.rhs + 1 := by simpa [isFalsified, evalLin, φl] using hx₀C l hlC
      rw [hφx] at hx; simpa [bD] using hx.symm
    change evalLin K l.coeff z = algebraMap (ZMod 2) K (l.rhs + 1)
    calc evalLin K l.coeff z
        = ∑ i : Fin n, algebraMap (ZMod 2) K (∑ j : Fin D.length, w j * (D[j]).coeff i) * z i := by
            unfold evalLin; refine Finset.sum_congr rfl fun i _ => by rw [hcoeff i]
      _ = ∑ i : Fin n, ∑ j : Fin D.length,
            algebraMap (ZMod 2) K (w j) * (algebraMap (ZMod 2) K ((D[j]).coeff i) * z i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
      _ = ∑ j : Fin D.length, algebraMap (ZMod 2) K (w j) * evalLin K (D[j]).coeff z := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]; rfl
      _ = ∑ j : Fin D.length,
            algebraMap (ZMod 2) K (w j) * algebraMap (ZMod 2) K ((D[j]).rhs + 1) := by
            refine Finset.sum_congr rfl fun j _ => by rw [hzD (D[j]) (List.getElem_mem j.isLt)]
      _ = algebraMap (ZMod 2) K (∑ j : Fin D.length, w j * ((D[j]).rhs + 1)) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_mul]
      _ = algebraMap (ZMod 2) K (l.rhs + 1) := by rw [← hrhs]
  · have hbD : bD ∉ LinearMap.range Φ := by
      rintro ⟨x₀, hx₀⟩; exact hEmpty ⟨x₀, (hmemD x₀).mpr hx₀⟩
    obtain ⟨ψ, hψ0, hψ1⟩ := exists_linearMap_vanishing_on_eq_one (LinearMap.range Φ) hbD; let w : Fin D.length → ZMod 2 := fun j => ψ (Pi.single j 1)
    have hψ_eval : ∀ y : Fin D.length → ZMod 2, ψ y = ∑ j : Fin D.length, w j * y j := by
      intro y; have hy : y = ∑ j : Fin D.length, y j • Pi.single j (1 : ZMod 2) := by ext k; simp [Pi.single_apply]
      conv_lhs => rw [hy]; rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have h0coeff : ∀ i : Fin n, ∑ j : Fin D.length, w j * (D[j]).coeff i = 0 := by
      intro i; have hi := hψ0 (Φ (Pi.single i 1)) ⟨Pi.single i 1, rfl⟩; rw [hψ_eval] at hi; have hΦi : ∀ j : Fin D.length, Φ (Pi.single i 1) j = (D[j]).coeff i := fun j => by simp [Φ, Pi.single_apply]
      simpa [hΦi] using hi
    have h1rhs : ∑ j : Fin D.length, w j * ((D[j]).rhs + 1) = 1 := by rw [← hψ_eval bD]; exact hψ1
    intro z hzD; exfalso
    have hzero : (0 : K) = 1 := by
      calc (0 : K)
          = ∑ i : Fin n, algebraMap (ZMod 2) K (∑ j : Fin D.length, w j * (D[j]).coeff i) * z i := by
              simp only [h0coeff, map_zero, zero_mul, Finset.sum_const_zero]
        _ = ∑ i : Fin n, ∑ j : Fin D.length,
              algebraMap (ZMod 2) K (w j) * (algebraMap (ZMod 2) K ((D[j]).coeff i) * z i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
        _ = ∑ j : Fin D.length, algebraMap (ZMod 2) K (w j) * evalLin K (D[j]).coeff z := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]; rfl
        _ = ∑ j : Fin D.length,
              algebraMap (ZMod 2) K (w j) * algebraMap (ZMod 2) K ((D[j]).rhs + 1) := by
              refine Finset.sum_congr rfl fun j _ => by rw [hzD (D[j]) (List.getElem_mem j.isLt)]
        _ = algebraMap (ZMod 2) K (∑ j : Fin D.length, w j * ((D[j]).rhs + 1)) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_mul]
        _ = 1 := by rw [h1rhs, map_one]
    exact zero_ne_one hzero

/-- Exact local leak equality for the `res` rule. -/
theorem leak_res_eq (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2)))
    (L : Fin n → ZMod 2) (C₁ C₂ : List (LinLit n)) :
    (variety K F ∩ sheet K (C₁ ++ C₂)) \
        (sheet K (⟨L, 0⟩ :: C₁) ∪ sheet K (⟨L, 1⟩ :: C₂)) =
      { z ∈ variety K F ∩ sheet K (C₁ ++ C₂) | ¬ isBooleanVal K (evalLin K L z) } := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq,
    sheet_append, sheet_cons, isFalsified, isBooleanVal]
  constructor
  · rintro ⟨⟨hzV, hz1, hz2⟩, hnot⟩
    refine ⟨⟨hzV, hz1, hz2⟩, ?_⟩
    rintro (h0 | h1)
    · apply hnot; right; refine ⟨?_, hz2⟩
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, map_zero]; exact h0
    · apply hnot; left; refine ⟨?_, hz1⟩
      rw [zero_add, map_one]; exact h1
  · rintro ⟨⟨hzV, hz1, hz2⟩, hnb⟩
    refine ⟨⟨hzV, hz1, hz2⟩, ?_⟩
    rintro (⟨hp, _⟩ | ⟨hq, _⟩)
    · rw [zero_add, map_one] at hp; exact hnb (Or.inr hp)
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, map_zero] at hq; exact hnb (Or.inl hq)

/-- Exact local leak equality for the `lin` rule. -/
theorem leak_lin_eq (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2)))
    (L₁ L₂ : Fin n → ZMod 2) (b₁ b₂ : ZMod 2) (C₁ C₂ : List (LinLit n)) :
    (variety K F ∩ sheet K (⟨L₁ + L₂, b₁ + b₂⟩ :: (C₁ ++ C₂))) \
        (sheet K (⟨L₁, b₁⟩ :: C₁) ∪ sheet K (⟨L₂, b₂⟩ :: C₂)) =
      { z ∈ variety K F ∩ sheet K (⟨L₁ + L₂, b₁ + b₂⟩ :: (C₁ ++ C₂)) |
          ¬ isBooleanVal K (evalLin K L₁ z) } := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq,
    sheet_cons, sheet_append, isFalsified, isBooleanVal]
  constructor
  · rintro ⟨⟨hzV, hsum, hz1, hz2⟩, hnot⟩
    refine ⟨⟨hzV, hsum, hz1, hz2⟩, ?_⟩
    rw [evalLin_add] at hsum; intro hbool; rw [← algebraMap_zmod2_pair_eq_bool b₁] at hbool; apply hnot; rcases hbool with hb₁ | hb₁'
    · right; refine ⟨?_, hz2⟩
      have h2 : evalLin K L₂ z = algebraMap (ZMod 2) K (b₁ + b₂ + 1) + evalLin K L₁ z := by
        have h' := congrArg (· + evalLin K L₁ z) hsum
        have hcancel : evalLin K L₁ z + evalLin K L₂ z + evalLin K L₁ z = evalLin K L₂ z := by
          calc evalLin K L₁ z + evalLin K L₂ z + evalLin K L₁ z
              = (evalLin K L₁ z + evalLin K L₁ z) + evalLin K L₂ z := by ring
            _ = 0 + evalLin K L₂ z := by rw [char2_add_self]
            _ = evalLin K L₂ z := zero_add _
        rwa [hcancel] at h'
      rw [h2, hb₁, ← map_add]; congr 1
      calc b₁ + b₂ + 1 + b₁ = (b₁ + b₁) + (b₂ + 1) := by ring
        _ = 0 + (b₂ + 1) := by rw [char2_add_self]
        _ = b₂ + 1 := zero_add _
    · left; exact ⟨hb₁', hz1⟩
  · rintro ⟨⟨hzV, hsum, hz1, hz2⟩, hnb⟩
    refine ⟨⟨hzV, hsum, hz1, hz2⟩, ?_⟩
    rw [evalLin_add] at hsum
    rintro (⟨hp, _⟩ | ⟨hq, _⟩)
    · apply hnb; rw [← algebraMap_zmod2_pair_eq_bool b₁]; right; exact hp
    · apply hnb; rw [← algebraMap_zmod2_pair_eq_bool b₁]; left
      have h1 : evalLin K L₁ z = algebraMap (ZMod 2) K (b₁ + b₂ + 1) + evalLin K L₂ z := by
        have h' := congrArg (· + evalLin K L₂ z) hsum
        have hcancel : evalLin K L₁ z + evalLin K L₂ z + evalLin K L₂ z = evalLin K L₁ z := by
          calc evalLin K L₁ z + evalLin K L₂ z + evalLin K L₂ z
              = evalLin K L₁ z + (evalLin K L₂ z + evalLin K L₂ z) := by ring
            _ = evalLin K L₁ z + 0 := by rw [char2_add_self]
            _ = evalLin K L₁ z := add_zero _
        rwa [hcancel] at h'
      rw [h1, hq, ← map_add]; congr 1
      calc b₁ + b₂ + 1 + (b₂ + 1) = b₁ + ((b₂ + 1) + (b₂ + 1)) := by ring
        _ = b₁ + 0 := by rw [char2_add_self]
        _ = b₁ := add_zero _

/-- Exact local leak trichotomy / equality for sound two-premise semantic inference (`Sem-Lin`). -/
theorem leak_sem2_eq (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2)))
    (Cp Cq C : List (LinLit n))
    (hsem : sheet (ZMod 2) C ⊆ sheet (ZMod 2) Cp ∪ sheet (ZMod 2) Cq) :
    sheet K C ⊆ sheet K Cp ∪ sheet K Cq ∨
      ∃ L : Fin n → ZMod 2,
        (variety K F ∩ sheet K C) \ (sheet K Cp ∪ sheet K Cq) =
          { z ∈ variety K F ∩ sheet K C | ¬ isBooleanVal K (evalLin K L z) } := by
  classical
  by_cases hCp : sheet (ZMod 2) C ⊆ sheet (ZMod 2) Cp
  · left; exact (sheet_mono_of_bool_sheet_mono K hCp).trans Set.subset_union_left
  by_cases hCq : sheet (ZMod 2) C ⊆ sheet (ZMod 2) Cq
  · left; exact (sheet_mono_of_bool_sheet_mono K hCq).trans Set.subset_union_right
  right; have hnotCp : ∃ x₂, x₂ ∈ sheet (ZMod 2) C ∧ x₂ ∉ sheet (ZMod 2) Cp := by by_contra h; push Not at h; exact hCp h
  have hnotCq : ∃ x₁, x₁ ∈ sheet (ZMod 2) C ∧ x₁ ∉ sheet (ZMod 2) Cq := by by_contra h; push Not at h; exact hCq h
  obtain ⟨x₂, hx₂C, hx₂nCp⟩ := hnotCp; obtain ⟨x₁, hx₁C, hx₁nCq⟩ := hnotCq; have hx₂Cq : x₂ ∈ sheet (ZMod 2) Cq := (hsem hx₂C).resolve_left hx₂nCp; have hx₁Cp : x₁ ∈ sheet (ZMod 2) Cp := (hsem hx₁C).resolve_right hx₁nCq
  let mkSub : List (LinLit n) → Submodule (ZMod 2) (Fin n → ZMod 2) := fun D =>
    { carrier := { v | ∀ l ∈ D, (∑ i : Fin n, l.coeff i * v i) = 0 }
      add_mem' := fun {u v} hu hv l hl => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu l hl, hv l hl, add_zero]
      zero_mem' := fun _ _ => by simp
      smul_mem' := fun c {v} hv l hl => by
        simp only [Pi.smul_apply, smul_eq_mul]; have : ∑ i : Fin n, l.coeff i * (c * v i) = c * ∑ i : Fin n, l.coeff i * v i := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, hv l hl, mul_zero] }
  let W := mkSub C; let W₁ := mkSub (C ++ Cp); let W₂ := mkSub (C ++ Cq)
  have hsheet_shift : ∀ (D : List (LinLit n)) {a : Fin n → ZMod 2}, a ∈ sheet (ZMod 2) D →
      ∀ x : Fin n → ZMod 2, x ∈ sheet (ZMod 2) D ↔ x - a ∈ mkSub D := by
    intro D a ha x; constructor
    · intro hx l hl; have h1 : (∑ i, l.coeff i * x i) = l.rhs + 1 := by simpa [isFalsified, evalLin] using hx l hl
      have h0 : (∑ i, l.coeff i * a i) = l.rhs + 1 := by simpa [isFalsified, evalLin] using ha l hl
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h1, h0, sub_self]
    · intro hsub l hl; have hd : (∑ i, l.coeff i * (x i - a i)) = 0 := hsub l hl; have h0 : (∑ i, l.coeff i * a i) = l.rhs + 1 := by simpa [isFalsified, evalLin] using ha l hl
      simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hd
      change (∑ i, algebraMap (ZMod 2) (ZMod 2) (l.coeff i) * x i) =
        algebraMap (ZMod 2) (ZMod 2) (l.rhs + 1)
      simpa using hd.trans h0
  have hW₁_le : W₁ ≤ W := fun v hv l hl => hv l (List.mem_append_left _ hl); have hW₂_le : W₂ ≤ W := fun v hv l hl => hv l (List.mem_append_left _ hl); have hx₁_in_1 : x₁ ∈ sheet (ZMod 2) (C ++ Cp) := by rw [sheet_append]; exact ⟨hx₁C, hx₁Cp⟩
  have hx₂_in_2 : x₂ ∈ sheet (ZMod 2) (C ++ Cq) := by rw [sheet_append]; exact ⟨hx₂C, hx₂Cq⟩
  have hW₁_lt : W₁ < W := lt_of_le_of_ne hW₁_le fun hEq => by
    have hdiff : x₂ - x₁ ∈ W := (hsheet_shift C hx₁C x₂).mp hx₂C; rw [← hEq] at hdiff; have hx₂1 := (hsheet_shift (C ++ Cp) hx₁_in_1 x₂).mpr hdiff; rw [sheet_append] at hx₂1; exact hx₂nCp hx₂1.2
  have hW₂_lt : W₂ < W := lt_of_le_of_ne hW₂_le fun hEq => by
    have hdiff : x₁ - x₂ ∈ W := (hsheet_shift C hx₂C x₁).mp hx₁C; rw [← hEq] at hdiff; have hx₁2 := (hsheet_shift (C ++ Cq) hx₂_in_2 x₁).mpr hdiff; rw [sheet_append] at hx₁2; exact hx₁nCq hx₁2.2
  have hcard_lt : ∀ {U : Submodule (ZMod 2) (Fin n → ZMod 2)}, U < W →
      2 * Fintype.card U ≤ Fintype.card W := by
    intro U hU; have hfin : Module.finrank (ZMod 2) U < Module.finrank (ZMod 2) W := Submodule.finrank_lt_finrank_of_lt hU
    have h1 : Fintype.card U = 2 ^ Module.finrank (ZMod 2) U := by have := Module.card_eq_pow_finrank (K := ZMod 2) (V := U); simpa [Nat.card_eq_fintype_card, ZMod.card] using this
    have h2 : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by have := Module.card_eq_pow_finrank (K := ZMod 2) (V := W); simpa [Nat.card_eq_fintype_card, ZMod.card] using this
    rw [h1, h2]; have hpow : 2 ^ (Module.finrank (ZMod 2) U + 1) ≤ 2 ^ Module.finrank (ZMod 2) W := Nat.pow_le_pow_right (by omega) hfin; simpa [pow_succ, mul_comm] using hpow
  have hc1 := hcard_lt hW₁_lt; have hc2 := hcard_lt hW₂_lt
  let S_W : Finset (Fin n → ZMod 2) := Finset.univ.filter (· ∈ W)
  let S_1 : Finset (Fin n → ZMod 2) := Finset.univ.filter (· ∈ W₁)
  let S_2 : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun v => v - (x₂ - x₁) ∈ W₂)
  have hcover : S_W ⊆ S_1 ∪ S_2 := by
    intro v hv; simp only [S_W, Finset.mem_filter, Finset.mem_univ, true_and] at hv; have hx : x₁ + v ∈ sheet (ZMod 2) C := by rw [hsheet_shift C hx₁C]; simpa using hv
    rcases hsem hx with h1 | h2
    · apply Finset.mem_union_left; simp only [S_1, Finset.mem_filter, Finset.mem_univ, true_and]; have h1' : x₁ + v ∈ sheet (ZMod 2) (C ++ Cp) := by rw [sheet_append]; exact ⟨hx, h1⟩
      simpa using (hsheet_shift (C ++ Cp) hx₁_in_1 (x₁ + v)).mp h1'
    · apply Finset.mem_union_right; simp only [S_2, Finset.mem_filter, Finset.mem_univ, true_and]; have h2' : x₁ + v ∈ sheet (ZMod 2) (C ++ Cq) := by rw [sheet_append]; exact ⟨hx, h2⟩
      have := (hsheet_shift (C ++ Cq) hx₂_in_2 (x₁ + v)).mp h2'; rwa [show x₁ + v - x₂ = v - (x₂ - x₁) by abel] at this
  have hcard_SW : S_W.card = Fintype.card W := by simpa [S_W] using (Fintype.card_subtype (· ∈ W)).symm
  have hcard_S1 : S_1.card = Fintype.card W₁ := by simpa [S_1] using (Fintype.card_subtype (· ∈ W₁)).symm
  have hcard_S2 : S_2.card = Fintype.card W₂ := by
    have hbij : S_2 = (Finset.univ.filter (· ∈ W₂)).image (fun u => u + (x₂ - x₁)) := by
      ext v; simp only [S_2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hv => ⟨v - (x₂ - x₁), hv, sub_add_cancel v (x₂ - x₁)⟩,
        fun ⟨u, hu, hEq⟩ => by rw [← hEq]; simpa using hu⟩
    rw [hbij, Finset.card_image_of_injective _ (add_left_injective _)]
    simpa using (Fintype.card_subtype (· ∈ W₂)).symm
  have hdisj : Disjoint S_1 S_2 := by
    rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne; have hpos : 0 < (S_1 ∩ S_2).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hsum := Finset.card_union_add_card_inter S_1 S_2; have hle : S_W.card ≤ (S_1 ∪ S_2).card := Finset.card_le_card hcover; rw [hcard_SW] at hle; rw [hcard_S1, hcard_S2] at hsum; omega
  have hcard_eq1 : 2 * Fintype.card W₁ = Fintype.card W := by have hle : S_W.card ≤ S_1.card + S_2.card := (Finset.card_le_card hcover).trans (Finset.card_union_le S_1 S_2); rw [hcard_SW, hcard_S1, hcard_S2] at hle; omega
  have hfin1 : Module.finrank (ZMod 2) W₁ + 1 = Module.finrank (ZMod 2) W := by
    have h1 : Fintype.card W₁ = 2 ^ Module.finrank (ZMod 2) W₁ := by simpa [Nat.card_eq_fintype_card, ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := W₁)
    have h2 : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by simpa [Nat.card_eq_fintype_card, ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
    rw [h1, h2] at hcard_eq1; exact Nat.pow_right_injective (le_refl 2) (by simpa [pow_succ, mul_comm] using hcard_eq1)
  have hW_eq : W₁ = W₂ := by
    by_contra hne
    have hsup_gt : W₁ < W₁ ⊔ W₂ := lt_of_le_of_ne le_sup_left fun hEq => by
      have h2le1 : W₂ ≤ W₁ := le_sup_right.trans hEq.symm.le; have hle : S_W.card ≤ S_1.card + S_2.card := (Finset.card_le_card hcover).trans (Finset.card_union_le S_1 S_2)
      rw [hcard_SW, hcard_S1, hcard_S2] at hle; have hc2_eq : Fintype.card W₂ = Fintype.card W₁ := by omega
      have ha : Fintype.card W₁ = 2 ^ Module.finrank (ZMod 2) W₁ := by simpa [Nat.card_eq_fintype_card, ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := W₁)
      have hb : Fintype.card W₂ = 2 ^ Module.finrank (ZMod 2) W₂ := by simpa [Nat.card_eq_fintype_card, ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := W₂)
      rw [ha, hb] at hc2_eq; exact hne (Submodule.eq_of_le_of_finrank_eq h2le1 (Nat.pow_right_injective (le_refl 2) hc2_eq)).symm
    have hsup_eq : W₁ ⊔ W₂ = W := by apply Submodule.eq_of_le_of_finrank_eq (sup_le hW₁_le hW₂_le); have hgt := Submodule.finrank_lt_finrank_of_lt hsup_gt; have hle := Submodule.finrank_mono (sup_le hW₁_le hW₂_le); omega
    have hdiffW : x₂ - x₁ ∈ W₁ ⊔ W₂ := by rw [hsup_eq]; exact (hsheet_shift C hx₁C x₂).mp hx₂C
    obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp hdiffW; have hw₁_S1 : w₁ ∈ S_1 := by simp [S_1, hw₁]
    have hw₁_S2 : w₁ ∈ S_2 := by simp only [S_2, Finset.mem_filter, Finset.mem_univ, true_and]; rw [show w₁ - (x₂ - x₁) = -w₂ by rw [← hsum]; abel]; exact W₂.neg_mem hw₂
    exact Finset.disjoint_left.mp hdisj hw₁_S1 hw₁_S2
  have hdiff_notin : x₂ - x₁ ∉ W₁ := fun hmem => by have hx₂1 := (hsheet_shift (C ++ Cp) hx₁_in_1 x₂).mpr hmem; rw [sheet_append] at hx₂1; exact hx₂nCp hx₂1.2
  obtain ⟨ψ, hψW₁, hψdiff⟩ := exists_linearMap_vanishing_on_eq_one W₁ hdiff_notin; let L : Fin n → ZMod 2 := fun i => ψ (Pi.single i 1)
  have hψ_eval : ∀ x : Fin n → ZMod 2, ψ x = ∑ i : Fin n, L i * x i := by
    intro x; have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by ext k; simp [Pi.single_apply]
    conv_lhs => rw [hx]; rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  let b₁ : ZMod 2 := ψ x₁
  have hψx₂ : ψ x₂ = b₁ + 1 := by
    have h := map_sub ψ x₂ x₁; rw [hψdiff] at h
    have hadd := congrArg (· + ψ x₁) h.symm
    simpa [b₁, add_comm] using hadd
  have hb11 : b₁ + 1 + 1 = b₁ := by
    calc b₁ + 1 + 1 = b₁ + (1 + 1) := by ring
      _ = b₁ + 0 := by rw [char2_add_self]
      _ = b₁ := add_zero _
  have hB1_eq : sheet (ZMod 2) (C ++ Cp) = sheet (ZMod 2) (⟨L, b₁ + 1⟩ :: C) := by
    ext x; rw [sheet_cons]; constructor
    · intro hx; have hxC : x ∈ sheet (ZMod 2) C := (sheet_append (ZMod 2) C Cp ▸ hx).1; have hd : x - x₁ ∈ W₁ := (hsheet_shift (C ++ Cp) hx₁_in_1 x).mp hx; refine ⟨?_, hxC⟩
      change (∑ i, algebraMap (ZMod 2) (ZMod 2) (L i) * x i) = algebraMap (ZMod 2) (ZMod 2) (b₁ + 1 + 1); rw [hb11]; have hψ0 := hψW₁ (x - x₁) hd; rw [map_sub, sub_eq_zero] at hψ0; simpa [hψ_eval, b₁] using hψ0
    · rintro ⟨hLx, hxC⟩
      have hψx : ψ x = b₁ := by
        have hLx' : (∑ i, L i * x i) = b₁ + 1 + 1 := by simpa [isFalsified, evalLin] using hLx
        rw [hψ_eval, hLx', hb11]
      rcases hsem hxC with h1 | h2
      · rw [sheet_append]; exact ⟨hxC, h1⟩
      · exfalso; have hd2 : x - x₂ ∈ W₂ := (hsheet_shift (C ++ Cq) hx₂_in_2 x).mp (by rw [sheet_append]; exact ⟨hxC, h2⟩)
        rw [← hW_eq] at hd2; have hψ0 := hψW₁ (x - x₂) hd2; rw [map_sub, sub_eq_zero, hψx, hψx₂] at hψ0
        exact (zero_ne_one : (0 : ZMod 2) ≠ 1) (by simpa using congrArg (· - b₁) hψ0)
  have hB2_eq : sheet (ZMod 2) (C ++ Cq) = sheet (ZMod 2) (⟨L, b₁⟩ :: C) := by
    ext x; rw [sheet_cons]; constructor
    · intro hx; have hxC : x ∈ sheet (ZMod 2) C := (sheet_append (ZMod 2) C Cq ▸ hx).1; have hd : x - x₂ ∈ W₂ := (hsheet_shift (C ++ Cq) hx₂_in_2 x).mp hx; rw [← hW_eq] at hd; refine ⟨?_, hxC⟩
      have hψ0 := hψW₁ (x - x₂) hd; rw [map_sub, sub_eq_zero, hψx₂] at hψ0; change (∑ i, algebraMap (ZMod 2) (ZMod 2) (L i) * x i) = algebraMap (ZMod 2) (ZMod 2) (b₁ + 1); simpa [hψ_eval] using hψ0
    · rintro ⟨hLx, hxC⟩
      have hψx : ψ x = b₁ + 1 := by
        have hLx' : (∑ i, L i * x i) = b₁ + 1 := by simpa [isFalsified, evalLin] using hLx
        rw [hψ_eval, hLx']
      rcases hsem hxC with h1 | h2
      · exfalso; have hd1 : x - x₁ ∈ W₁ := (hsheet_shift (C ++ Cp) hx₁_in_1 x).mp (by rw [sheet_append]; exact ⟨hxC, h1⟩)
        have hψ0 := hψW₁ (x - x₁) hd1; rw [map_sub, sub_eq_zero, hψx] at hψ0
        exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [b₁] using congrArg (· - b₁) hψ0)
      · rw [sheet_append]; exact ⟨hxC, h2⟩
  have hKB1 : sheet K (C ++ Cp) = sheet K (⟨L, b₁ + 1⟩ :: C) := Set.Subset.antisymm (sheet_mono_of_bool_sheet_mono K hB1_eq.le) (sheet_mono_of_bool_sheet_mono K hB1_eq.ge)
  have hKB2 : sheet K (C ++ Cq) = sheet K (⟨L, b₁⟩ :: C) := Set.Subset.antisymm (sheet_mono_of_bool_sheet_mono K hB2_eq.le) (sheet_mono_of_bool_sheet_mono K hB2_eq.ge); refine ⟨L, ?_⟩
  ext z; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, isBooleanVal]; constructor
  · rintro ⟨⟨hzV, hzC⟩, hnot⟩
    refine ⟨⟨hzV, hzC⟩, ?_⟩
    rw [← algebraMap_zmod2_pair_eq_bool b₁]
    rintro (h0 | h1)
    · apply hnot; left
      have hz1 : z ∈ sheet K (⟨L, b₁ + 1⟩ :: C) := by
        rw [sheet_cons]; refine ⟨?_, hzC⟩
        change evalLin K L z = algebraMap (ZMod 2) K (b₁ + 1 + 1); rw [hb11]; exact h0
      rw [← hKB1, sheet_append] at hz1; exact hz1.2
    · apply hnot; right; have hz2 : z ∈ sheet K (⟨L, b₁⟩ :: C) := by rw [sheet_cons]; exact ⟨h1, hzC⟩
      rw [← hKB2, sheet_append] at hz2; exact hz2.2
  · rintro ⟨⟨hzV, hzC⟩, hnb⟩
    refine ⟨⟨hzV, hzC⟩, ?_⟩
    rintro (hzCp | hzCq)
    · apply hnb; rw [← algebraMap_zmod2_pair_eq_bool b₁]; left; have hz1 : z ∈ sheet K (C ++ Cp) := by rw [sheet_append]; exact ⟨hzC, hzCp⟩
      rw [hKB1, sheet_cons] at hz1; have h1 : evalLin K L z = algebraMap (ZMod 2) K (b₁ + 1 + 1) := hz1.1; rwa [hb11] at h1
    · apply hnb; rw [← algebraMap_zmod2_pair_eq_bool b₁]; right; have hz2 : z ∈ sheet K (C ++ Cq) := by rw [sheet_append]; exact ⟨hzC, hzCq⟩
      rw [hKB2, sheet_cons] at hz2; exact hz2.1


/-- **`[INFRA 1A]` Universal `K`-Ghost Tape-Seam Conservation Law:**
For ANY field extension `K / 𝔽₂`, ANY `K`-sound encoding `Clauses` of `F`, and ANY DAG refutation
`pf`, EVERY `K`-root `z ∈ V_K(F)` is first captured at a unique earliest line `u` (so `z ∉ S_K(C_j)`
for all `j < u`), which is a binary inference step (with parents `p, q < u`, never an input clause
or semantic weakening step) witnessing `L(z) ∉ 𝔽₂`. -/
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
        ∀ (j : ℕ) (hj : j < pf.lines.length), j < u → z ∉ sheet K pf.lines[j] := by
  classical
  intro z hzV; have hne : pf.lines ≠ [] := fun h => by have href := pf.refutes; rw [h] at href; simp at href
  have hlast_idx : pf.lines.length - 1 < pf.lines.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
  have hlast_eq : pf.lines[pf.lines.length - 1]'hlast_idx = [] := by
    have h1 := List.getLast?_eq_some_getLast hne
    rw [pf.refutes] at h1; have h2 : pf.lines.getLast hne = [] := Option.some.inj h1.symm; rwa [List.getLast_eq_getElem] at h2
  have hex : ∃ u : ℕ, ∃ hu : u < pf.lines.length, z ∈ sheet K pf.lines[u] := ⟨pf.lines.length - 1, hlast_idx, by rw [hlast_eq, sheet_nil]; trivial⟩; let u := Nat.find hex; obtain ⟨hu, hzu⟩ := Nat.find_spec hex
  have hmin : ∀ j < u, ∀ hj : j < pf.lines.length, z ∉ sheet K pf.lines[j] := fun j hj hjlt hzj =>
    Nat.find_min hex hj ⟨hjlt, hzj⟩
  rcases pf.valid u hu with
    hC | ⟨L, hC⟩ | ⟨C₁, p, hp, hp_lt, hp_eq, hC⟩ | ⟨p, hp, hp_lt, himp⟩ |
    ⟨L, C₁, C₂, p, q, hp, hq, hp_lt, hq_lt, hp_eq, hq_eq, hC⟩ |
    ⟨L₁, L₂, b₁, b₂, C₁, C₂, p, q, hp, hq, hp_lt, hq_lt, hp_eq, hq_eq, hC⟩ |
    ⟨p, q, hp, hq, hp_lt, hq_lt, himp⟩
  · exfalso; have hdisj := hsound _ hC
    have : z ∈ sheet K pf.lines[u] ∩ variety K F := ⟨hzu, hzV⟩; rw [hdisj] at this; exact this
  · exfalso; rw [hC, sheet_cons, sheet_cons, sheet_nil] at hzu
    have h0 : evalLin K L z = 1 := by simpa [isFalsified] using hzu.1
    have h1 : evalLin K L z = 0 := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simpa [isFalsified, h11] using hzu.2.1
    exact zero_ne_one (h1.symm.trans h0)
  · exfalso; apply hmin p hp hp_lt; rw [hp_eq, sheet_cons]
    refine ⟨?_, by rwa [← hC]⟩
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [isFalsified, evalLin_zero, h11]
  · exfalso; exact hmin p hp hp_lt (sheet_mono_of_bool_sheet_mono K himp hzu)
  · have hnp : z ∉ sheet K pf.lines[p] := hmin p hp hp_lt; have hnq : z ∉ sheet K pf.lines[q] := hmin q hq hq_lt
    have hleak : z ∈ (variety K F ∩ sheet K pf.lines[u]) \
        (sheet K pf.lines[p] ∪ sheet K pf.lines[q]) := ⟨⟨hzV, hzu⟩, fun h => h.elim hnp hnq⟩
    have hL : ¬ isBooleanVal K (evalLin K L z) := by have hleak' := hleak; rw [hC, hp_eq, hq_eq, leak_res_eq] at hleak'; exact hleak'.2
    have hbin : IsBinaryGhostStep pf.lines u p q := by
      refine ⟨hp, hq, hp_lt, hq_lt, hu, fun x hx => ?_⟩
      rw [hC, sheet_append] at hx; rw [hp_eq, hq_eq, sheet_cons, sheet_cons]; rcases zmod2_eq_zero_or_one (evalLin (ZMod 2) L x) with h0 | h1
      · right; have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        exact ⟨by simpa [isFalsified, h11] using h0, hx.2⟩
      · left; exact ⟨by simpa [isFalsified] using h1, hx.1⟩
    exact ⟨u, hu, p, q, hp_lt, hq_lt, L, hp, hq, hbin, hleak, hL, fun j hj hju => hmin j hju hj⟩
  · have hnp : z ∉ sheet K pf.lines[p] := hmin p hp hp_lt; have hnq : z ∉ sheet K pf.lines[q] := hmin q hq hq_lt
    have hleak : z ∈ (variety K F ∩ sheet K pf.lines[u]) \
        (sheet K pf.lines[p] ∪ sheet K pf.lines[q]) := ⟨⟨hzV, hzu⟩, fun h => h.elim hnp hnq⟩
    have hL : ¬ isBooleanVal K (evalLin K L₁ z) := by have hleak' := hleak; rw [hC, hp_eq, hq_eq, leak_lin_eq] at hleak'; exact hleak'.2
    have hbin : IsBinaryGhostStep pf.lines u p q := by
      refine ⟨hp, hq, hp_lt, hq_lt, hu, fun x hx => ?_⟩
      rw [hC, sheet_cons, sheet_append] at hx; rw [hp_eq, hq_eq, sheet_cons, sheet_cons]; have hsum : evalLin (ZMod 2) L₁ x + evalLin (ZMod 2) L₂ x = b₁ + b₂ + 1 := by simpa [isFalsified, evalLin_add] using hx.1
      by_cases h1 : evalLin (ZMod 2) L₁ x = b₁ + 1
      · left; exact ⟨by simpa [isFalsified] using h1, hx.2.1⟩
      · right
        have hb : evalLin (ZMod 2) L₁ x = b₁ := by
          have hpair : evalLin (ZMod 2) L₁ x = b₁ ∨ evalLin (ZMod 2) L₁ x = b₁ + 1 := by
            simpa using (algebraMap_zmod2_pair_eq_bool (K := ZMod 2) b₁ (evalLin (ZMod 2) L₁ x)).mpr
              (zmod2_eq_zero_or_one _)
          exact hpair.resolve_right h1
        have h2 : evalLin (ZMod 2) L₂ x = b₂ + 1 := by
          rw [hb] at hsum
          have h' := congrArg (· + b₁) hsum
          have hlhs : b₁ + evalLin (ZMod 2) L₂ x + b₁ = evalLin (ZMod 2) L₂ x := by
            calc b₁ + evalLin (ZMod 2) L₂ x + b₁ = (b₁ + b₁) + evalLin (ZMod 2) L₂ x := by ring
              _ = 0 + evalLin (ZMod 2) L₂ x := by rw [char2_add_self]
              _ = evalLin (ZMod 2) L₂ x := zero_add _
          have hrhs : b₁ + b₂ + 1 + b₁ = b₂ + 1 := by
            calc b₁ + b₂ + 1 + b₁ = (b₁ + b₁) + (b₂ + 1) := by ring
              _ = 0 + (b₂ + 1) := by rw [char2_add_self]
              _ = b₂ + 1 := zero_add _
          rwa [hlhs, hrhs] at h'
        exact ⟨by simpa [isFalsified] using h2, hx.2.2⟩
    exact ⟨u, hu, p, q, hp_lt, hq_lt, L₁, hp, hq, hbin, hleak, hL, fun j hj hju => hmin j hju hj⟩
  · have hnp : z ∉ sheet K pf.lines[p] := hmin p hp hp_lt; have hnq : z ∉ sheet K pf.lines[q] := hmin q hq hq_lt
    have hleak : z ∈ (variety K F ∩ sheet K pf.lines[u]) \
        (sheet K pf.lines[p] ∪ sheet K pf.lines[q]) := ⟨⟨hzV, hzu⟩, fun h => h.elim hnp hnq⟩
    rcases leak_sem2_eq K F pf.lines[p] pf.lines[q] pf.lines[u] himp with hzero | ⟨L, hLeq⟩
    · exfalso; exact (hzero hzu).elim hnp hnq
    · have hL : ¬ isBooleanVal K (evalLin K L z) := by rw [hLeq] at hleak; exact hleak.2
      exact ⟨u, hu, p, q, hp_lt, hq_lt, L, hp, hq, ⟨hp, hq, hp_lt, hq_lt, hu, himp⟩, hleak, hL, fun j hj hju => hmin j hju hj⟩

/-- **`[INFRA 1B]` Boolean Soundness Cover of Used Input Clauses in Any `Res(⊕)` Refutation:**
For EVERY `pf : GhostRefutation n Clauses` and EVERY Boolean point `x : Fin n → ZMod 2`,
some line `u < pf.lines.length` of `pf` is an input clause (`pf.lines[u] ∈ Clauses`) whose
Boolean falsifier sheet contains `x`. -/
theorem refutation_inputClauses_cover_bool {n : ℕ} {Clauses : Set (List (LinLit n))}
    (pf : GhostRefutation n Clauses) :
    ∀ x : Fin n → ZMod 2, ∃ u : Fin pf.lines.length,
      pf.lines[u.1] ∈ Clauses ∧ x ∈ sheet (ZMod 2) pf.lines[u.1] := by
  classical
  intro x; have hne : pf.lines ≠ [] := fun h => by have href := pf.refutes; rw [h] at href; simp at href
  have hlast_idx : pf.lines.length - 1 < pf.lines.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
  have hlast_eq : pf.lines[pf.lines.length - 1]'hlast_idx = [] := by
    have h1 := List.getLast?_eq_some_getLast hne
    rw [pf.refutes] at h1; have h2 : pf.lines.getLast hne = [] := Option.some.inj h1.symm; rwa [List.getLast_eq_getElem] at h2
  have hex : ∃ u : ℕ, ∃ hu : u < pf.lines.length, x ∈ sheet (ZMod 2) pf.lines[u] := ⟨pf.lines.length - 1, hlast_idx, by rw [hlast_eq, sheet_nil]; trivial⟩; let u := Nat.find hex; obtain ⟨hu, hxu⟩ := Nat.find_spec hex
  have hmin : ∀ j < u, ∀ hj : j < pf.lines.length, x ∉ sheet (ZMod 2) pf.lines[j] := fun j hj hjlt hxj => Nat.find_min hex hj ⟨hjlt, hxj⟩
  rcases pf.valid u hu with
    hC | ⟨L, hC⟩ | ⟨C₁, p, hp, hp_lt, hp_eq, hC⟩ | ⟨p, hp, hp_lt, himp⟩ |
    ⟨L, C₁, C₂, p, q, hp, hq, hp_lt, hq_lt, hp_eq, hq_eq, hC⟩ |
    ⟨L₁, L₂, b₁, b₂, C₁, C₂, p, q, hp, hq, hp_lt, hq_lt, hp_eq, hq_eq, hC⟩ |
    ⟨p, q, hp, hq, hp_lt, hq_lt, himp⟩
  · exact ⟨⟨u, hu⟩, hC, hxu⟩
  · exfalso; rw [hC, sheet_cons, sheet_cons, sheet_nil] at hxu
    have h0 : evalLin (ZMod 2) L x = 1 := by simpa [isFalsified] using hxu.1
    have h1 : evalLin (ZMod 2) L x = 0 := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simpa [isFalsified, h11] using hxu.2.1
    exact zero_ne_one (h1.symm.trans h0)
  · exfalso; apply hmin p hp hp_lt; rw [hp_eq, sheet_cons]
    refine ⟨?_, by rwa [← hC]⟩
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [isFalsified, evalLin_zero, h11]
  · exfalso; exact hmin p hp hp_lt (himp hxu)
  · exfalso; rw [hC, sheet_append] at hxu
    rcases zmod2_eq_zero_or_one (evalLin (ZMod 2) L x) with h0 | h1
    · apply hmin q hq hq_lt; rw [hq_eq, sheet_cons]; have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      exact ⟨by simpa [isFalsified, h11] using h0, hxu.2⟩
    · apply hmin p hp hp_lt; rw [hp_eq, sheet_cons]; exact ⟨by simpa [isFalsified] using h1, hxu.1⟩
  · exfalso; rw [hC, sheet_cons, sheet_append] at hxu
    have hsum : evalLin (ZMod 2) L₁ x + evalLin (ZMod 2) L₂ x = b₁ + b₂ + 1 := by simpa [isFalsified, evalLin_add] using hxu.1
    by_cases h1 : evalLin (ZMod 2) L₁ x = b₁ + 1
    · apply hmin p hp hp_lt; rw [hp_eq, sheet_cons]; exact ⟨by simpa [isFalsified] using h1, hxu.2.1⟩
    · apply hmin q hq hq_lt; rw [hq_eq, sheet_cons]
      have hb : evalLin (ZMod 2) L₁ x = b₁ := by
        have hpair : evalLin (ZMod 2) L₁ x = b₁ ∨ evalLin (ZMod 2) L₁ x = b₁ + 1 := by
          simpa using (algebraMap_zmod2_pair_eq_bool (K := ZMod 2) b₁ (evalLin (ZMod 2) L₁ x)).mpr
            (zmod2_eq_zero_or_one _)
        exact hpair.resolve_right h1
      have h2 : evalLin (ZMod 2) L₂ x = b₂ + 1 := by
        rw [hb] at hsum
        have h' := congrArg (· + b₁) hsum
        have hlhs : b₁ + evalLin (ZMod 2) L₂ x + b₁ = evalLin (ZMod 2) L₂ x := by
          calc b₁ + evalLin (ZMod 2) L₂ x + b₁ = (b₁ + b₁) + evalLin (ZMod 2) L₂ x := by ring
            _ = 0 + evalLin (ZMod 2) L₂ x := by rw [char2_add_self]
            _ = evalLin (ZMod 2) L₂ x := zero_add _
        have hrhs : b₁ + b₂ + 1 + b₁ = b₂ + 1 := by
          calc b₁ + b₂ + 1 + b₁ = (b₁ + b₁) + (b₂ + 1) := by ring
            _ = 0 + (b₂ + 1) := by rw [char2_add_self]
            _ = b₂ + 1 := zero_add _
        rwa [hlhs, hrhs] at h'
      exact ⟨by simpa [isFalsified] using h2, hxu.2.2⟩
  · exfalso; rcases himp hxu with hp' | hq'
    · exact hmin p hp hp_lt hp'
    · exact hmin q hq hq_lt hq'


/-- **`[INFRA 1C]` Affine Sheet Characterization & Codimension Bound for Any Linear Clause:**
For any field extension `K / 𝔽₂`, any linear clause `C : List (LinLit n)`, and any `z₀ ∈ sheet K C`:
1. `sheet K C = { z | z - z₀ ∈ clauseDir K C }` (exact affine subspace);
2. `n - finrank K (clauseDir K C) ≤ C.length` (codimension bounded by clause width);
3. Scalar-extension invariance: `finrank K (clauseDir K C) = finrank (ZMod 2) (clauseDir (ZMod 2) C)`. -/
theorem sheet_eq_affine_and_codim_invariance (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (C : List (LinLit n)) :
    (∀ z₀ ∈ sheet K C, ∀ z : Fin n → K, z ∈ sheet K C ↔ z - z₀ ∈ clauseDir K C) ∧
    n - finrank K (clauseDir K C) ≤ C.length ∧
    finrank K (clauseDir K C) = finrank (ZMod 2) (clauseDir (ZMod 2) C) := by
  classical
  have haff : ∀ z₀ ∈ sheet K C, ∀ z : Fin n → K, z ∈ sheet K C ↔ z - z₀ ∈ clauseDir K C := by
    intro z₀ hz₀ z; constructor
    · intro hz l hl; rw [show z - z₀ = z + (-1 : K) • z₀ by ext i; simp [sub_eq_add_neg]]; rw [evalLin_add_right, evalLin_smul_right, hz l hl, hz₀ l hl]; ring
    · intro hdir l hl; have h0 : evalLin K l.coeff (z - z₀) = 0 := hdir l hl; have hrew : z = z₀ + (z - z₀) := (add_sub_cancel z₀ z).symm; change evalLin K l.coeff z = algebraMap (ZMod 2) K (l.rhs + 1)
      rw [hrew, evalLin_add_right, h0, add_zero]; exact hz₀ l hl
  -- Matrix representation `M : Matrix (Fin C.length) (Fin n) (ZMod 2)` of `clauseDir`
  let M : Matrix (Fin C.length) (Fin n) (ZMod 2) := Matrix.of fun j i => (C[j]).coeff i
  let φK : (Fin n → K) →ₗ[K] (Fin C.length → K) := (M.map (algebraMap (ZMod 2) K)).mulVecLin; let φ2 : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin C.length → ZMod 2) := M.mulVecLin
  have hkerK : LinearMap.ker φK = clauseDir K C := by
    ext w
    simp only [LinearMap.mem_ker, φK, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, M, Matrix.of_apply, funext_iff, Pi.zero_apply]
    constructor
    · intro h l hl; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl; exact h ⟨j, hj⟩
    · intro h j; exact h (C[j]) (List.getElem_mem j.isLt)
  have hker2 : LinearMap.ker φ2 = clauseDir (ZMod 2) C := by
    ext w
    simp only [LinearMap.mem_ker, φ2, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      M, Matrix.of_apply, funext_iff, Pi.zero_apply]
    constructor
    · intro h l hl; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl; simpa [evalLin] using h ⟨j, hj⟩
    · intro h j; simpa [evalLin] using h (C[j]) (List.getElem_mem j.isLt)
  have hcodim : n - finrank K (clauseDir K C) ≤ C.length := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φK; rw [hkerK, Module.finrank_pi_fintype] at hrn
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hrn
    have hrg : finrank K (LinearMap.range φK) ≤ C.length := by
      calc finrank K (LinearMap.range φK) ≤ finrank K (Fin C.length → K) := Submodule.finrank_le _
        _ = C.length := by simp
    omega
  -- Prove `finrank K (ker φK) = finrank (ZMod 2) (ker φ2)` via lifting an `𝔽₂`-basis of `ker φ2` and
  -- dual functionals vanishing on `ker φ2`!
  have hfin_eq : finrank K (clauseDir K C) = finrank (ZMod 2) (clauseDir (ZMod 2) C) := by
    -- Let `r = finrank (ZMod 2) (clauseDir (ZMod 2) C)`.
    -- First show `r ≤ finrank K (clauseDir K C)` by mapping a basis of `clauseDir (ZMod 2) C` via `algebraMap`.
    let b2 := Module.finBasis (ZMod 2) (clauseDir (ZMod 2) C); let liftVec : (Fin n → ZMod 2) → (Fin n → K) := fun v i => algebraMap (ZMod 2) K (v i)
    have hlift_mem : ∀ v ∈ clauseDir (ZMod 2) C, liftVec v ∈ clauseDir K C := by
      intro v hv l hl; change ∑ i : Fin n, algebraMap (ZMod 2) K (l.coeff i) * algebraMap (ZMod 2) K (v i) = 0; have h0 : ∑ i : Fin n, l.coeff i * v i = 0 := by simpa [evalLin] using hv l hl
      calc ∑ i : Fin n, algebraMap (ZMod 2) K (l.coeff i) * algebraMap (ZMod 2) K (v i)
          = algebraMap (ZMod 2) K (∑ i : Fin n, l.coeff i * v i) := by
              rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
        _ = 0 := by rw [h0, map_zero]
    -- Show `r ≤ finrank K (clauseDir K C)` AND `finrank K (range φK) ≥ finrank (ZMod 2) (range φ2)`!
    -- Even cleaner: prove BOTH `finrank (ZMod 2) (ker φ2) ≤ finrank K (ker φK)` AND
    -- `finrank (ZMod 2) (range φ2) ≤ finrank K (range φK)` using linear independence preservation!
    have hlin_lift : ∀ {k m : ℕ} (v : Fin k → (Fin m → ZMod 2)),
        LinearIndependent (ZMod 2) v →
        LinearIndependent K (fun j i => algebraMap (ZMod 2) K (v j i)) := by
      intro k m v hv; rw [Fintype.linearIndependent_iff]; intro c hc j₀
      -- Dualize over `ZMod 2`: for each `j₀ : Fin k`, pick a linear functional `ψ : (Fin m → ZMod 2) →ₗ ZMod 2`
      -- mapping `v j₀ ↦ 1` and `v j ↦ 0` for `j ≠ j₀`!
      let S : Submodule (ZMod 2) (Fin m → ZMod 2) := Submodule.span (ZMod 2) (Set.range fun j : {j : Fin k // j ≠ j₀} => v j.1)
      have hv_notin : v j₀ ∉ S := by
        intro hmem; rw [Submodule.mem_span_range_iff_exists_fun] at hmem; obtain ⟨a, ha⟩ := hmem; let g : Fin k → ZMod 2 := fun j => if hj : j = j₀ then 1 else -a ⟨j, hj⟩
        have hsum0 : ∑ j : Fin k, g j • v j = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]; have hg0 : g j₀ = 1 := by simp [g]
          rw [hg0, one_smul]
          have hrest : ∑ j ∈ Finset.univ.erase j₀, g j • v j = -(∑ j : {j : Fin k // j ≠ j₀}, a j • v j.1) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_bij (fun j hj => (⟨j, Finset.ne_of_mem_erase hj⟩ : {j : Fin k // j ≠ j₀}))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
              (fun j hj => by
                have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
                simp only [g, hne, ↓reduceDIte, neg_smul])
          rw [hrest, ha, add_neg_cancel]
        have hg0 := Fintype.linearIndependent_iff.mp hv g hsum0 j₀; simp [g] at hg0
      obtain ⟨ψ, hψS, hψ1⟩ := exists_linearMap_vanishing_on_eq_one S hv_notin; let w : Fin m → ZMod 2 := fun i => ψ (Pi.single i 1)
      have hψ_dot : ∀ u : Fin m → ZMod 2, ψ u = ∑ i : Fin m, w i * u i := by
        intro u; have hu : u = ∑ i : Fin m, u i • Pi.single i (1 : ZMod 2) := by ext t; simp [Pi.single_apply]
        conv_lhs => rw [hu]; rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
      have h0 : ∑ i : Fin m, algebraMap (ZMod 2) K (w i) * (∑ j : Fin k, c j • (fun t => algebraMap (ZMod 2) K (v j t))) i = 0 := by rw [hc]; simp
      have hsimp : ∑ i : Fin m, algebraMap (ZMod 2) K (w i) * (∑ j : Fin k, c j * algebraMap (ZMod 2) K (v j i)) =
          ∑ j : Fin k, c j * algebraMap (ZMod 2) K (ψ (v j)) := by
        calc ∑ i : Fin m, algebraMap (ZMod 2) K (w i) * (∑ j : Fin k, c j * algebraMap (ZMod 2) K (v j i))
            = ∑ i : Fin m, ∑ j : Fin k, c j * (algebraMap (ZMod 2) K (w i) * algebraMap (ZMod 2) K (v j i)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j : Fin k, c j * ∑ i : Fin m, algebraMap (ZMod 2) K (w i * v j i) := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_mul]
          _ = ∑ j : Fin k, c j * algebraMap (ZMod 2) K (ψ (v j)) := by
                refine Finset.sum_congr rfl fun j _ => by rw [← map_sum, hψ_dot]
      have h0' : ∑ j : Fin k, c j * algebraMap (ZMod 2) K (ψ (v j)) = 0 := by rw [← hsimp]; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
      rw [Finset.sum_eq_single j₀] at h0'
      · rw [hψ1, map_one, mul_one] at h0'; exact h0'
      · intro j _ hjne; have hmem : v j ∈ S := Submodule.subset_span ⟨⟨j, hjne⟩, rfl⟩; rw [hψS (v j) hmem, map_zero, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ j₀) hm
    have hker_le : finrank (ZMod 2) (clauseDir (ZMod 2) C) ≤ finrank K (clauseDir K C) := by
      let v : Fin (finrank (ZMod 2) (clauseDir (ZMod 2) C)) → (Fin n → ZMod 2) := fun j => (b2 j).1
      have hv_ind : LinearIndependent (ZMod 2) v := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        exact Fintype.linearIndependent_iff.mp b2.linearIndependent g
          (Subtype.ext (by rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; exact hg))
      let vK : Fin (finrank (ZMod 2) (clauseDir (ZMod 2) C)) → clauseDir K C := fun j => ⟨liftVec (v j), hlift_mem (v j) (b2 j).2⟩
      have hvK_ind : LinearIndependent K vK := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        exact Fintype.linearIndependent_iff.mp (hlin_lift v hv_ind) g
          (by simpa [vK, liftVec] using congrArg Subtype.val hg)
      have hcard := hvK_ind.fintype_card_le_finrank; simpa using hcard
    have hrg_le : finrank (ZMod 2) (LinearMap.range φ2) ≤ finrank K (LinearMap.range φK) := by
      let br := Module.finBasis (ZMod 2) (LinearMap.range φ2); let r := finrank (ZMod 2) (LinearMap.range φ2); let y : Fin r → (Fin C.length → ZMod 2) := fun j => (br j).1
      have hy_ind : LinearIndependent (ZMod 2) y := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        exact Fintype.linearIndependent_iff.mp br.linearIndependent g
          (Subtype.ext (by rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; exact hg))
      have hy_mem : ∀ j : Fin r, (fun s => algebraMap (ZMod 2) K (y j s)) ∈ LinearMap.range φK := by
        intro j; obtain ⟨x, hx⟩ := (br j).2; refine ⟨liftVec x, ?_⟩
        ext s; have hxs := congrFun hx s
        change (∑ i : Fin n, algebraMap (ZMod 2) K (M s i) * algebraMap (ZMod 2) K (x i)) =
          algebraMap (ZMod 2) K ((br j).1 s)
        rw [← hxs]
        change (∑ i : Fin n, algebraMap (ZMod 2) K (M s i) * algebraMap (ZMod 2) K (x i)) =
          algebraMap (ZMod 2) K (∑ i : Fin n, M s i * x i)
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
      let yK : Fin r → LinearMap.range φK := fun j => ⟨fun s => algebraMap (ZMod 2) K (y j s), hy_mem j⟩
      have hyK_ind : LinearIndependent K yK := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        exact Fintype.linearIndependent_iff.mp (hlin_lift y hy_ind) g
          (by simpa [yK] using congrArg Subtype.val hg)
      simpa [r] using hyK_ind.fintype_card_le_finrank
    have hrnK := LinearMap.finrank_range_add_finrank_ker φK; have hrn2 := LinearMap.finrank_range_add_finrank_ker φ2; rw [hkerK, Module.finrank_pi_fintype] at hrnK; rw [hker2, Module.finrank_pi_fintype] at hrn2
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hrnK hrn2
    omega
  exact ⟨haff, hcodim, hfin_eq⟩

end Section1F4AndSeamConservation

/-! ## Section 2 — `[FRONT A / UPGRADE C12]` Wiring Track 20 Sheet Covers Into `𝔽₄`-Sound `Res(⊕)` -/

section Section2FrontAC12

/-- Linear equivalence identifying `Fin (2 * b) → K` with `(Fin b → K) × (Fin b → K)`. -/
def vecToPairEquiv (K : Type*) [Field K] (b : ℕ) :
    (Fin (2 * b) → K) ≃ₗ[K] ((Fin b → K) × (Fin b → K)) where
  toFun z := (fun i => z ⟨i.1, by omega⟩, fun i => z ⟨b + i.1, by omega⟩)
  invFun p i := if h : i.1 < b then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - b, by omega⟩
  left_inv z := by
    funext i; by_cases h : i.1 < b
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    apply Prod.ext <;> funext i
    · simp [i.isLt]
    · have hnot : ¬ (b + i.1 < b) := by omega
      simp [hnot]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **`[ADVANCE A1.1]` Exact `b = 3` Hyperbolic `𝔽₄` Sheet-Cover Classification (`= 20`):**
Instantiates `hyperbolic_b3_exact_cover_general` at `K = F4` (`q = 4`), proving exact
minimum cover size `4² + 4 = 20` (strictly beating `16`, `17`, and `18`) with an explicit
20-sheet linear 3-subspace witness. -/
theorem f4_hyperbolic_b3_exact_cover_20 :
    (∀ {ι : Type*} (I : Finset ι)
      (z : ι → (Fin 3 → F4) × (Fin 3 → F4))
      (W : ι → Submodule F4 ((Fin 3 → F4) × (Fin 3 → F4))),
      (∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ F4 3 (z α + w) = 0) →
      (∀ p : (Fin 3 → F4) × (Fin 3 → F4), hyperbolicQ F4 3 p = 0 →
        ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) →
      20 ≤ I.card) ∧
    (∃ (WOf : Fin 20 → Submodule F4 ((Fin 3 → F4) × (Fin 3 → F4))),
      (∀ α, finrank F4 (WOf α) = 3) ∧
      (∀ α, ∀ w ∈ WOf α, hyperbolicQ F4 3 w = 0) ∧
      (∀ z : (Fin 3 → F4) × (Fin 3 → F4), hyperbolicQ F4 3 z = 0 → ∃ α, z ∈ WOf α)) := by
  have h := hyperbolic_b3_exact_cover_general F4; have h20 : Fintype.card F4 ^ 2 + Fintype.card F4 = 20 := by rw [F4.card_eq_four]; norm_num
  refine ⟨fun I z W hin hcov => ?_, ?_⟩
  · have hlb := h.1 I z W hin hcov; omega
  · obtain ⟨WOf, hdim, hQ, hcov⟩ := h.2
    exact ⟨fun α => WOf (finCongr h20.symm α), fun α => hdim _, fun α => hQ _,
      fun z hz => by obtain ⟨α, hα⟩ := hcov z hz; exact ⟨finCongr h20 α, by simpa using hα⟩⟩

open Classical in
/-- **`[ADVANCE A1.2]` Exact `≥ 20` First-Capture Seam Lower Bound for Fiber-Confined `𝔽₄`-Sound `Res(⊕)` Refutations Covering `Q_3⁻¹(0)`:**
Let `F ⊆ 𝔽₂[X_0..X_{n-1}]` be ANY polynomial system and `π : (Fin n → F4) →ₗ[F4] ((Fin 3 → F4) × (Fin 3 → F4))`
any `𝔽₄`-linear projection such that `Q_3⁻¹(0) ⊆ π '' variety F4 F`.
If `Clauses` is an `𝔽₄`-sound encoding of `F`, and `pf` is ANY `Res(⊕)` refutation whose
**first-capture variety seam steps** (`IsFirstCaptureSeamStep F4 F pf.lines u`) project wholly inside
`Q_3⁻¹(0)` (`∀ z ∈ sheet F4 pf.lines[u], Q_3(π z) = 0`), then `pf` has **at least `20`** (`= 4² + 4`)
distinct first-capture seam steps! (Non-vacuity is certified inside Lean below by
`exists_satisfiable_confined_q3_seam_refutation`.) -/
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
      IsFirstCaptureSeamStep F4 F pf.lines u.1).card := by
  classical
  let I : Finset (Fin pf.lines.length) := Finset.univ.filter fun u =>
    IsFirstCaptureSeamStep F4 F pf.lines u.1
  have hpick : ∀ u : Fin pf.lines.length, ∃ z₀ : Fin n → F4,
      u ∈ I → z₀ ∈ sheet F4 pf.lines[u.1] := fun u => by
    by_cases hu : u ∈ I
    · obtain ⟨_, _, z₀, _, hz₀, _⟩ := (Finset.mem_filter.mp hu).2; exact ⟨z₀, fun _ => hz₀⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose z₀ hz₀ using hpick; let zProj : Fin pf.lines.length → (Fin 3 → F4) × (Fin 3 → F4) := fun u => π (z₀ u); let WProj : Fin pf.lines.length → Submodule F4 ((Fin 3 → F4) × (Fin 3 → F4)) := fun u => (clauseDir F4 pf.lines[u.1]).map π
  have hin : ∀ u ∈ I, ∀ w ∈ WProj u, hyperbolicQ F4 3 (zProj u + w) = 0 := by
    intro u hu w hw; rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩; have hz₀_mem : z₀ u ∈ sheet F4 pf.lines[u.1] := hz₀ u hu
    have hzv_mem : z₀ u + v ∈ sheet F4 pf.lines[u.1] := by rw [(sheet_eq_affine_and_codim_invariance F4 pf.lines[u.1]).1 (z₀ u) hz₀_mem]; simpa using hv
    have hfc := (Finset.mem_filter.mp hu).2; rw [show zProj u + π v = π (z₀ u + v) by simp [zProj, map_add]]; exact hconf u hfc (z₀ u + v) hzv_mem
  have hcov : ∀ p : (Fin 3 → F4) × (Fin 3 → F4), hyperbolicQ F4 3 p = 0 →
      ∃ u ∈ I, p ∈ affineSheetSet (zProj u) (WProj u) := by
    intro p hp; obtain ⟨z, hzV, rfl⟩ := hsurj_var p hp; obtain ⟨u, hu, p₀, q₀, _, _, _, _, _, hbin, hleak, _, hmin⟩ := seam_conservation_cover F4 F Clauses hsound pf z hzV
    have hzu : z ∈ sheet F4 pf.lines[u] := hleak.1.2; let uFin : Fin pf.lines.length := ⟨u, hu⟩; have huI : uFin ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨p₀, q₀, hbin⟩, hu, z, hzV, hzu, hmin⟩⟩; refine ⟨uFin, huI, ?_⟩
    have hz₀_mem : z₀ uFin ∈ sheet F4 pf.lines[uFin.1] := hz₀ uFin huI; have hdiff : z - z₀ uFin ∈ clauseDir F4 pf.lines[uFin.1] := ((sheet_eq_affine_and_codim_invariance F4 pf.lines[uFin.1]).1 (z₀ uFin) hz₀_mem z).mp hzu
    change π z - π (z₀ uFin) ∈ (clauseDir F4 pf.lines[uFin.1]).map π; rw [← map_sub]; exact Submodule.mem_map_of_mem hdiff
  exact f4_hyperbolic_b3_exact_cover_20.1 I zProj WProj hin hcov

open Classical in
/-- **`[WALL A1.3]` Rim-Guarding Unconfined-Refutation Counterexample (`1` First-Capture Seam Step Without Confinement):**
For the Boolean-UNSAT 7-variable system `F_3 = { Q_3(X_0..X_5), X_6² + X_6 + 1 }` whose `𝔽₄`-variety
projects surjectively onto `Q_3⁻¹(0)` (`V_{𝔽₄}(F_3) = Q_3⁻¹(0) × {ω, ω+1}`), omitting the
first-capture fiber-confinement hypothesis permits a 3-line `𝔽₄`-sound `Res(⊕)` refutation with ONLY
**1** first-capture seam step (and `≤ 1` binary step total), whose single resolution step `[]`
genuinely violates first-capture confinement `hconf` (projecting onto all of `𝔽₄^6 ⊄ Q_3⁻¹(0)`). -/
theorem res_xor_f4_q3_unconfined_wall :
    let q3Poly : MvPolynomial (Fin 7) (ZMod 2) :=
      MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 4 +
      MvPolynomial.X 2 * MvPolynomial.X 5
    let ghostPoly : MvPolynomial (Fin 7) (ZMod 2) := MvPolynomial.X 6 ^ 2 + MvPolynomial.X 6 + 1; let F : Set (MvPolynomial (Fin 7) (ZMod 2)) := {q3Poly, ghostPoly}
    let e6 : Fin 7 → ZMod 2 := Pi.single 6 1; let C0 : List (LinLit 7) := [⟨e6, 0⟩]; let C1 : List (LinLit 7) := [⟨e6, 1⟩]; let Clauses : Set (List (LinLit 7)) := {C0, C1}
    let π : (Fin 7 → F4) →ₗ[F4] ((Fin 3 → F4) × (Fin 3 → F4)) :=
      { toFun := fun z => (fun i => z ⟨i.1, by omega⟩, fun i => z ⟨3 + i.1, by omega⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    variety (ZMod 2) F = ∅ ∧
    (∀ p : (Fin 3 → F4) × (Fin 3 → F4), hyperbolicQ F4 3 p = 0 →
      ∃ z ∈ variety F4 F, π z = p) ∧
    KSoundEncoding F4 F Clauses ∧
    ∃ pf : GhostRefutation 7 Clauses,
      pf.lines.length = 3 ∧
      (Finset.univ.filter fun u : Fin pf.lines.length =>
        ∃ p q : ℕ, IsBinaryGhostStep pf.lines u.1 p q).card ≤ 1 ∧
      (Finset.univ.filter fun u : Fin pf.lines.length =>
        IsFirstCaptureSeamStep F4 F pf.lines u.1).card = 1 ∧
      ¬ (∀ u : Fin pf.lines.length,
          IsFirstCaptureSeamStep F4 F pf.lines u.1 →
          ∀ z ∈ sheet F4 pf.lines[u.1], hyperbolicQ F4 3 (π z) = 0) := by
  intro q3Poly ghostPoly F e6 C0 C1 Clauses π
  have hunsat : variety (ZMod 2) F = ∅ := by
    ext x; simp only [variety, F, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨ghostPoly, Or.inr rfl, ?_⟩
    simp only [ghostPoly, map_add, map_pow, map_one, MvPolynomial.aeval_X]; rcases zmod2_eq_zero_or_one (x 6) with h | h <;> rw [h] <;> decide
  have hproj : ∀ p : (Fin 3 → F4) × (Fin 3 → F4), hyperbolicQ F4 3 p = 0 →
      ∃ z ∈ variety F4 F, π z = p := by
    intro ⟨x, y⟩ hQ
    let z : Fin 7 → F4 := fun i =>
      if h : i.1 < 3 then x ⟨i.1, h⟩
      else if h2 : i.1 < 6 then y ⟨i.1 - 3, by omega⟩
      else F4.omega
    refine ⟨z, ?_, Prod.ext (funext fun i => by simp [π, z]) (funext fun i => by
      have h2 : 3 + i.1 < 6 := by omega
      simp [π, z, h2])⟩
    intro f hf; rcases hf with rfl | rfl
    · simp only [q3Poly, map_add, map_mul, MvPolynomial.aeval_X, z]; have hQ' : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 0 := by simpa [hyperbolicQ, dotProduct, Fin.sum_univ_three] using hQ
      simpa using hQ'
    · simp only [ghostPoly, map_add, map_pow, map_one, MvPolynomial.aeval_X, z]; exact F4.omega_sq_add_omega_add_one
  have heval6 : ∀ z : Fin 7 → F4, evalLin F4 e6 z = z 6 := fun z => by
    unfold evalLin e6; rw [Finset.sum_eq_single (6 : Fin 7)]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsound : KSoundEncoding F4 F Clauses := by
    intro C hC; ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]; intro hzS hzV
    have hgh : z 6 ^ 2 + z 6 + 1 = 0 := by simpa [ghostPoly, map_add, map_pow, map_one, MvPolynomial.aeval_X] using hzV ghostPoly (Or.inr rfl)
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases hC with rfl | rfl
    · have hz6 : z 6 = 1 := by
        simpa [C0, sheet_cons, sheet_nil, isFalsified, heval6] using hzS
      rw [hz6] at hgh; exact absurd hgh (by decide)
    · have hz6 : z 6 = 0 := by
        simpa [C1, sheet_cons, sheet_nil, isFalsified, heval6, h11] using hzS
      rw [hz6] at hgh; exact absurd hgh (by decide)
  let pf : GhostRefutation 7 Clauses :=
    { lines := [C0, C1, []]
      valid := fun idx hidx => by
        simp only [List.length_cons, List.length_nil] at hidx
        interval_cases idx
        · exact GhostRefStep.inputClause (Or.inl rfl)
        · exact GhostRefStep.inputClause (Or.inr rfl)
        · exact GhostRefStep.res e6 [] [] 0 1 (by omega) (by omega) (by simp) (by simp) rfl rfl rfl
      refutes := rfl }
  have hsub : (Finset.univ.filter fun u : Fin pf.lines.length =>
      ∃ p q : ℕ, IsBinaryGhostStep pf.lines u.1 p q) ⊆ {⟨2, by simp [pf]⟩} := by
    intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hu ⊢; obtain ⟨p, q, hpu, hqu, _, _, _, hcov⟩ := hu; have hu_lt : u.1 < 3 := u.2
    interval_cases h : u.1
    · omega
    · exfalso; have hp0 : p = 0 := by omega
      have hq0 : q = 0 := by omega
      subst hp0; subst hq0
      have hmem : (fun _ : Fin 7 => (0 : ZMod 2)) ∈ sheet (ZMod 2) C1 := by
        simp only [C1, sheet_cons, sheet_nil, Set.mem_inter_iff, Set.mem_univ, and_true,
          Set.mem_ofPred_eq, isFalsified, evalLin, mul_zero, Finset.sum_const_zero]
        decide
      have hcontra := hcov (by simpa [pf, h] using hmem)
      simp only [pf, List.getElem_cons_zero, Set.mem_union, or_self, C0, sheet_cons, sheet_nil,
        Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_ofPred_eq, isFalsified, evalLin,
        mul_zero, Finset.sum_const_zero] at hcontra
      exact absurd hcontra (by decide)
    · exact Fin.ext h
  have hfc2 : IsFirstCaptureSeamStep F4 F pf.lines 2 := by
    obtain ⟨z₀, hz₀V, _⟩ := hproj (0, 0) (by simp [hyperbolicQ]); obtain ⟨u, hu, p₀, q₀, _, _, _, _, _, hbin, hleak, _, hmin⟩ := seam_conservation_cover F4 F Clauses hsound pf z₀ hz₀V
    have hu2 : u = 2 := by have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨u, hu⟩, ⟨p₀, q₀, hbin⟩⟩); exact congrArg Fin.val (Finset.mem_singleton.mp hmem)
    subst hu2; exact ⟨⟨p₀, q₀, hbin⟩, hu, z₀, hz₀V, hleak.1.2, hmin⟩
  have hfc_eq : (Finset.univ.filter fun u : Fin pf.lines.length =>
      IsFirstCaptureSeamStep F4 F pf.lines u.1) = {⟨2, by simp [pf]⟩} := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => Finset.mem_singleton.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h.1⟩)),
      fun h => by rw [h]; exact hfc2⟩
  refine ⟨hunsat, hproj, hsound, pf, rfl, (Finset.card_le_card hsub).trans (by simp), by rw [hfc_eq]; simp, fun hconf => ?_⟩
  let w : Fin 7 → F4 := fun i => if i.1 = 0 ∨ i.1 = 3 then 1 else 0; have hQ0 := hconf ⟨2, by simp [pf]⟩ hfc2 w (by change w ∈ sheet F4 []; rw [sheet_nil]; trivial); have hQ1 : hyperbolicQ F4 3 (π w) = 1 := by simp [hyperbolicQ, dotProduct, π, w]
  rw [hQ1] at hQ0; exact one_ne_zero hQ0

private def f4Re : F4 → ZMod 2
  | F4.zero => 0 | F4.one => 1 | F4.omega => 0 | F4.omega1 => 1

private def f4Im : F4 → ZMod 2
  | F4.zero => 0 | F4.one => 0 | F4.omega => 1 | F4.omega1 => 1

private lemma f4_re_im (a : F4) :
    algebraMap (ZMod 2) F4 (f4Re a) + F4.omega * algebraMap (ZMod 2) F4 (f4Im a) = a := by
  change F4.ofZMod2 (f4Re a) + F4.omega * F4.ofZMod2 (f4Im a) = a; cases a <;> decide

private lemma f4_bool_iff (a : F4) : a ^ 2 + a = 0 ↔ ∃ c : ZMod 2, a = algebraMap (ZMod 2) F4 c := by
  constructor
  · intro h; cases a
    · exact ⟨0, by change F4.zero = F4.ofZMod2 0; decide⟩
    · exact ⟨1, by change F4.one = F4.ofZMod2 1; decide⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · rintro ⟨c, rfl⟩; rcases zmod2_eq_zero_or_one c with rfl | rfl <;> (change (F4.ofZMod2 _) ^ 2 + F4.ofZMod2 _ = 0; decide)

private lemma f4_sq_sum {ι : Type*} (s : Finset ι) (f : ι → F4) : (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  have hadd : ∀ a b : F4, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by cases a <;> cases b <;> decide
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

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

private def pinClause (M : ℕ) : (k : ℕ) → k ≤ M → (Fin M → ZMod 2) → List (LinLit (M + 1))
  | 0, _, _ => []
  | k + 1, hk, a => pinLit (M + 1) ⟨k, by omega⟩ (a ⟨k, by omega⟩) :: pinClause M k (by omega) a

private lemma mem_sheet_pinClause (K : Type*) [Field K] [Algebra (ZMod 2) K] (M : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ M) (a : Fin M → ZMod 2) (z : Fin (M + 1) → K),
    z ∈ sheet K (pinClause M k hk a) ↔ ∀ (i : Fin M), i.1 < k → z ⟨i.1, by omega⟩ = algebraMap (ZMod 2) K (a i)
  | 0, _, _, _ => by simp [pinClause, sheet_nil]
  | k + 1, hk, a, z => by
    rw [pinClause, sheet_cons, Set.mem_inter_iff, Set.mem_ofPred_eq, isFalsified_pinLit,
      mem_sheet_pinClause K M k (by omega)]
    constructor
    · rintro ⟨hkz, hlt⟩ i hik; by_cases hlt' : i.1 < k
      · exact hlt i hlt'
      · have heq : i = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega); rw [heq]; exact hkz
    · intro h; exact ⟨h ⟨k, by omega⟩ (Nat.lt_succ_self k), fun i hik => h i (by omega)⟩

private lemma pinClause_eq {M k₁ k₂ : ℕ} (h : k₁ = k₂) (hk₁ : k₁ ≤ M) (hk₂ : k₂ ≤ M) (a : Fin M → ZMod 2) :
    pinClause M k₁ hk₁ a = pinClause M k₂ hk₂ a := by subst h; rfl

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

private lemma exists_boolean_pin_refutation (M : ℕ) :
    let Clauses : Set (List (LinLit (M + 1))) := { C | ∃ (a : Fin M → ZMod 2) (b : ZMod 2), C = pinLit (M + 1) ⟨M, Nat.lt_succ_self M⟩ b :: pinClause M M le_rfl a }
    ∃ (L₁ R : List (List (LinLit (M + 1)))) (pf : GhostRefutation (M + 1) Clauses),
      pf.lines = L₁ ++ R ∧ (∀ a : Fin M → ZMod 2, pinClause M M le_rfl a ∈ L₁) ∧
      (∀ C ∈ L₁, C ∈ Clauses ∨ ∃ a : Fin M → ZMod 2, C = pinClause M M le_rfl a) := by
  classical
  intro Clauses; let allA : List (Fin M → ZMod 2) := (Finset.univ : Finset (Fin M → ZMod 2)).toList; have hallA : ∀ a : Fin M → ZMod 2, a ∈ allA := fun a => Finset.mem_toList.mpr (Finset.mem_univ a)
  have hstage1 : ∀ as : List (Fin M → ZMod 2), ∃ L₁, SimpleValidPrefix (M + 1) Clauses L₁ ∧
      (∀ a ∈ as, pinClause M M le_rfl a ∈ L₁) ∧ (∀ C ∈ L₁, C ∈ Clauses ∨ ∃ a, C = pinClause M M le_rfl a) := by
    intro as; induction as with
    | nil => exact ⟨[], fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
    | cons a rest ih =>
      obtain ⟨L, hLv, hLmem, hLonly⟩ := ih; let c0 := pinLit (M + 1) ⟨M, Nat.lt_succ_self M⟩ 0 :: pinClause M M le_rfl a; let c1 := pinLit (M + 1) ⟨M, Nat.lt_succ_self M⟩ 1 :: pinClause M M le_rfl a
      let L' := ((L ++ [c0]) ++ [c1]) ++ [pinClause M M le_rfl a]; have hv0 : SimpleValidPrefix (M + 1) Clauses (L ++ [c0]) := simpleValid_snoc_in hLv ⟨a, 0, rfl⟩
      have hv1 : SimpleValidPrefix (M + 1) Clauses ((L ++ [c0]) ++ [c1]) := simpleValid_snoc_in hv0 ⟨a, 1, rfl⟩
      have himp : sheet (ZMod 2) (pinClause M M le_rfl a) ⊆ sheet (ZMod 2) c0 ∪ sheet (ZMod 2) c1 := fun x hx => by
        simp only [c0, c1, Set.mem_union, sheet_cons, Set.mem_inter_iff, Set.mem_ofPred_eq, isFalsified_pinLit]; rcases zmod2_eq_zero_or_one (x ⟨M, Nat.lt_succ_self M⟩) with h0 | h1
        · left; exact ⟨by simpa using h0, hx⟩
        · right; exact ⟨by simpa using h1, hx⟩
      have hv2 : SimpleValidPrefix (M + 1) Clauses L' := simpleValid_snoc_sem2 hv1 (by simp) (by simp) himp; refine ⟨L', hv2, fun b hb => ?_, fun C hC => ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hbr
        · simp [L']
        · simp [L', hLmem b hbr]
      · simp only [L', List.mem_append, List.mem_singleton] at hC; rcases hC with ((hCL | rfl) | rfl) | rfl
        · exact hLonly C hCL
        · exact Or.inl ⟨a, 0, rfl⟩
        · exact Or.inl ⟨a, 1, rfl⟩
        · exact Or.inr ⟨a, rfl⟩
  obtain ⟨L₁, hL1v, hL1all, hL1only⟩ := hstage1 allA; have hL1pins : ∀ a : Fin M → ZMod 2, pinClause M M le_rfl a ∈ L₁ := fun a => hL1all a (hallA a)
  have hstep : ∀ (m : ℕ) (hm : m + 1 ≤ M) (L : List (List (LinLit (M + 1)))),
      SimpleValidPrefix (M + 1) Clauses L → (∀ a : Fin M → ZMod 2, pinClause M (m + 1) hm a ∈ L) →
      ∀ bs : List (Fin M → ZMod 2), ∃ R', SimpleValidPrefix (M + 1) Clauses (L ++ R') ∧
        ∀ a ∈ bs, pinClause M m (by omega) a ∈ L ++ R' := fun m hm L hLv hLall bs => by
    induction bs with
    | nil => exact ⟨[], by simpa using hLv, fun _ h => by simp at h⟩
    | cons a rest ih =>
      obtain ⟨R', hRv, hRmem⟩ := ih; let a0 : Fin M → ZMod 2 := Function.update a ⟨m, by omega⟩ 0; let a1 : Fin M → ZMod 2 := Function.update a ⟨m, by omega⟩ 1
      have himp : sheet (ZMod 2) (pinClause M m (by omega) a) ⊆
          sheet (ZMod 2) (pinClause M (m + 1) hm a0) ∪ sheet (ZMod 2) (pinClause M (m + 1) hm a1) := fun x hx => by
        rw [mem_sheet_pinClause] at hx; rw [Set.mem_union, mem_sheet_pinClause, mem_sheet_pinClause]; rcases zmod2_eq_zero_or_one (x ⟨m, by omega⟩) with h0 | h1
        · left; intro i hik; by_cases him : i.1 < m
          · have hne : i ≠ ⟨m, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp only [a0, Function.update_of_ne hne]; exact hx i him
          · have heq : i = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega); rw [heq]; simpa [a0] using h0
        · right; intro i hik; by_cases him : i.1 < m
          · have hne : i ≠ ⟨m, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp only [a1, Function.update_of_ne hne]; exact hx i him
          · have heq : i = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega); rw [heq]; simpa [a1] using h1
      refine ⟨R' ++ [pinClause M m (by omega) a], ?_, fun b hb => ?_⟩
      · rw [← List.append_assoc]; exact simpleValid_snoc_sem2 hRv
          (List.mem_append_left _ (hLall a0)) (List.mem_append_left _ (hLall a1)) himp
      · rcases List.mem_cons.mp hb with rfl | hbr
        · simp
        · rw [← List.append_assoc]; exact List.mem_append_left _ (hRmem b hbr)
  have hdown : ∀ d : ℕ, d ≤ M → ∃ R, SimpleValidPrefix (M + 1) Clauses (L₁ ++ R) ∧
      ∀ a : Fin M → ZMod 2, pinClause M (M - d) (by omega) a ∈ L₁ ++ R := by
    intro d; induction d with
    | zero => intro _; exact ⟨[], by simpa using hL1v, fun a => by simpa using hL1pins a⟩
    | succ d ih =>
      intro hd; obtain ⟨R, hRv, hRall⟩ := ih (by omega); have hMd : M - d = (M - (d + 1)) + 1 := by omega
      have hRall' : ∀ a : Fin M → ZMod 2, pinClause M ((M - (d + 1)) + 1) (by omega) a ∈ L₁ ++ R := fun a => by rw [← pinClause_eq hMd (by omega) (by omega) a]; exact hRall a
      obtain ⟨R', hR'v, hR'mem⟩ := hstep (M - (d + 1)) (by omega) (L₁ ++ R) hRv hRall' allA; exact ⟨R ++ R', by rwa [← List.append_assoc], fun a => by rw [← List.append_assoc]; exact hR'mem a (hallA a)⟩
  obtain ⟨R, hRv, hRnil⟩ := hdown M le_rfl; have hnil_mem : ([] : List (LinLit (M + 1))) ∈ L₁ ++ R := by have h := hRnil (fun _ => 0); simpa [Nat.sub_self, pinClause] using h
  have hfin_v : SimpleValidPrefix (M + 1) Clauses ((L₁ ++ R) ++ [[]]) := simpleValid_snoc_sem2 hRv hnil_mem hnil_mem (fun _ hx => Or.inl hx)
  let pf : GhostRefutation (M + 1) Clauses :=
    { lines := (L₁ ++ R) ++ [[]]
      valid := fun idx hidx => by
        rcases hfin_v idx hidx with hC | ⟨p, q, hp, hq, hpl, hql, himp⟩
        · exact GhostRefStep.inputClause hC
        · exact GhostRefStep.sem2 p q hp hq hpl hql himp
      refutes := by rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl }
  exact ⟨L₁, R ++ [[]], pf, List.append_assoc L₁ R [[]], hL1pins, hL1only⟩

open Classical in
/-- **`[NON-VACUITY WITNESS A1.4]` Satisfiability of First-Capture Fiber-Confinement Hypotheses (All `t ≥ 1, b ≥ 1`):**
For EVERY `t ≥ 1` and `b ≥ 1`, there exist a Boolean-UNSAT polynomial system `F` over `𝔽₂` in
`n = 4 * t * b + 1` variables, an `𝔽₄`-sound encoding `Clauses`, a valid `GhostRefutation n Clauses`,
and an `𝔽₄`-linear projection `π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin b → F4) × (Fin b → F4))`
simultaneously satisfying `variety (ZMod 2) F = ∅`, `KSoundEncoding F4 F Clauses`, `hsurj_var`,
AND first-capture confinement `hconf`! This certifies inside the Lean kernel that ALL THREE
first-capture seam theorems (`res_xor_f4_q3_seam_cover_ge_20`, `res_xor_f4_tblock_q3_seam_cover_ge`,
`res_xor_f4_tblock_q5_seam_cover_ge`) are **100% non-vacuous**. -/
theorem exists_satisfiable_confined_tblock_seam_refutation {t b : ℕ} (ht : 1 ≤ t) (hb : 1 ≤ b) :
    let n := 4 * (t * b) + 1
    ∃ (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n)))
      (_hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation n Clauses)
      (π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin b → F4) × (Fin b → F4))),
      variety (ZMod 2) F = ∅ ∧
      (∀ f : Fin t → (Fin b → F4) × (Fin b → F4),
        (∀ i : Fin t, hyperbolicQ F4 b (f i) = 0) → ∃ z ∈ variety F4 F, π z = f) ∧
      (∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
        ∀ z ∈ sheet F4 pf.lines[u.1], ∀ i : Fin t, hyperbolicQ F4 b (π z i) = 0) := by
  intro n; let M := 4 * (t * b); have htb_pos : 0 < t * b := by nlinarith
  have hij_lt : ∀ (i : Fin t) (j : Fin b), i.1 * b + j.1 < t * b := fun i j => by nlinarith [i.isLt, j.isLt]
  let idxRX : Fin t → Fin b → Fin n := fun i j => ⟨i.1 * b + j.1, by have := hij_lt i j; dsimp only [n]; omega⟩; let idxRY : Fin t → Fin b → Fin n := fun i j => ⟨t * b + (i.1 * b + j.1), by have := hij_lt i j; dsimp only [n]; omega⟩
  let idxIX : Fin t → Fin b → Fin n := fun i j => ⟨2 * (t * b) + (i.1 * b + j.1), by have := hij_lt i j; dsimp only [n]; omega⟩
  let idxIY : Fin t → Fin b → Fin n := fun i j => ⟨3 * (t * b) + (i.1 * b + j.1), by have := hij_lt i j; dsimp only [n]; omega⟩; let idxG : Fin n := ⟨M, Nat.lt_succ_self M⟩
  let π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin b → F4) × (Fin b → F4)) :=
    { toFun := fun z i => (fun j => z (idxRX i j) + F4.omega * z (idxIX i j), fun j => z (idxRY i j) + F4.omega * z (idxIY i j))
      map_add' := fun z₁ z₂ => funext fun i => Prod.ext (funext fun j => by dsimp; ring) (funext fun j => by dsimp; ring)
      map_smul' := fun c z => funext fun i => Prod.ext (funext fun j => by dsimp; ring) (funext fun j => by dsimp; ring) }
  let ghostPoly : MvPolynomial (Fin n) (ZMod 2) := MvPolynomial.X idxG ^ 2 + MvPolynomial.X idxG + 1; let boolPoly : Fin M → MvPolynomial (Fin n) (ZMod 2) := fun k => MvPolynomial.X ⟨k.1, by omega⟩ ^ 2 + MvPolynomial.X ⟨k.1, by omega⟩
  let quadPoly : Fin t → MvPolynomial (Fin n) (ZMod 2) := fun i =>
    ∑ j : Fin b, (MvPolynomial.X (idxRX i j) + MvPolynomial.X idxG * MvPolynomial.X (idxIX i j)) *
      (MvPolynomial.X (idxRY i j) + MvPolynomial.X idxG * MvPolynomial.X (idxIY i j))
  let F : Set (MvPolynomial (Fin n) (ZMod 2)) := {ghostPoly} ∪ Set.range boolPoly ∪ Set.range quadPoly; let Clauses : Set (List (LinLit n)) := { C | ∃ (a : Fin M → ZMod 2) (b0 : ZMod 2), C = pinLit n idxG b0 :: pinClause M M le_rfl a }
  have hunsat : variety (ZMod 2) F = ∅ := by
    ext x; simp only [variety, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]; refine ⟨ghostPoly, Or.inl (Or.inl rfl), ?_⟩
    simp only [ghostPoly, map_add, map_pow, map_one, MvPolynomial.aeval_X]; rcases zmod2_eq_zero_or_one (x idxG) with h | h <;> rw [h] <;> decide
  have hsound : KSoundEncoding F4 F Clauses := fun C ⟨a, b0, hC⟩ => by
    ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]; intro hzS hzV
    have hgh : z idxG ^ 2 + z idxG + 1 = 0 := by simpa [ghostPoly, map_add, map_pow, map_one, MvPolynomial.aeval_X] using hzV ghostPoly (Or.inl (Or.inl rfl))
    have hzG : z idxG = algebraMap (ZMod 2) F4 b0 := by rw [hC, sheet_cons, Set.mem_inter_iff, Set.mem_ofPred_eq, isFalsified_pinLit] at hzS; exact hzS.1
    rw [hzG] at hgh; rcases zmod2_eq_zero_or_one b0 with rfl | rfl <;> exact absurd hgh (by change (F4.ofZMod2 _) ^ 2 + F4.ofZMod2 _ + 1 ≠ 0; decide)
  have hsurj : ∀ f : Fin t → (Fin b → F4) × (Fin b → F4),
      (∀ i : Fin t, hyperbolicQ F4 b (f i) = 0) → ∃ z ∈ variety F4 F, π z = f := fun f hf => by
    let z : Fin n → F4 := fun k =>
      if h1 : k.1 < t * b then algebraMap (ZMod 2) F4 (f4Re ((f ⟨k.1 / b, Nat.div_lt_of_lt_mul (by rw [mul_comm b t]; exact h1)⟩).1 ⟨k.1 % b, Nat.mod_lt _ hb⟩))
      else if h2 : k.1 < 2 * (t * b) then algebraMap (ZMod 2) F4 (f4Re ((f ⟨(k.1 - t * b) / b, Nat.div_lt_of_lt_mul (by rw [mul_comm b t]; omega)⟩).2 ⟨(k.1 - t * b) % b, Nat.mod_lt _ hb⟩))
      else if h3 : k.1 < 3 * (t * b) then algebraMap (ZMod 2) F4 (f4Im ((f ⟨(k.1 - 2 * (t * b)) / b, Nat.div_lt_of_lt_mul (by rw [mul_comm b t]; omega)⟩).1 ⟨(k.1 - 2 * (t * b)) % b, Nat.mod_lt _ hb⟩))
      else if h4 : k.1 < 4 * (t * b) then algebraMap (ZMod 2) F4 (f4Im ((f ⟨(k.1 - 3 * (t * b)) / b, Nat.div_lt_of_lt_mul (by rw [mul_comm b t]; omega)⟩).2 ⟨(k.1 - 3 * (t * b)) % b, Nat.mod_lt _ hb⟩))
      else F4.omega
    have hdiv : ∀ (i : Fin t) (j : Fin b), (i.1 * b + j.1) / b = i.1 ∧ (i.1 * b + j.1) % b = j.1 := fun i j =>
      ⟨by rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, add_zero],
       by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]⟩
    have hfin2 : ∀ (g : Fin t → Fin b → F4) (a c : Fin t) (u v : Fin b), a.1 = c.1 → u.1 = v.1 → g a u = g c v :=
      fun _ _ _ _ _ hac huv => by rw [Fin.ext hac, Fin.ext huv]
    have hzRX : ∀ i j, z (idxRX i j) = algebraMap (ZMod 2) F4 (f4Re ((f i).1 j)) := fun i j => by
      have hlt : i.1 * b + j.1 < t * b := hij_lt i j; simp only [z, idxRX, hlt, ↓reduceDIte]
      exact hfin2 (fun i' j' => algebraMap (ZMod 2) F4 (f4Re ((f i').1 j'))) _ i _ j (hdiv i j).1 (hdiv i j).2
    have hzRY : ∀ i j, z (idxRY i j) = algebraMap (ZMod 2) F4 (f4Re ((f i).2 j)) := fun i j => by
      have hlt := hij_lt i j; have h1 : ¬ (t * b + (i.1 * b + j.1) < t * b) := by omega
      have h2 : t * b + (i.1 * b + j.1) < 2 * (t * b) := by omega
      simp only [z, idxRY, h1, h2, ↓reduceDIte]
      refine hfin2 (fun i' j' => algebraMap (ZMod 2) F4 (f4Re ((f i').2 j'))) _ i _ j ?_ ?_
      · dsimp; rw [Nat.add_sub_cancel_left]; exact (hdiv i j).1
      · dsimp; rw [Nat.add_sub_cancel_left]; exact (hdiv i j).2
    have hzIX : ∀ i j, z (idxIX i j) = algebraMap (ZMod 2) F4 (f4Im ((f i).1 j)) := fun i j => by
      have hlt := hij_lt i j; have h1 : ¬ (2 * (t * b) + (i.1 * b + j.1) < t * b) := by omega
      have h2 : ¬ (2 * (t * b) + (i.1 * b + j.1) < 2 * (t * b)) := by omega
      have h3 : 2 * (t * b) + (i.1 * b + j.1) < 3 * (t * b) := by omega
      simp only [z, idxIX, h1, h2, h3, ↓reduceDIte]
      refine hfin2 (fun i' j' => algebraMap (ZMod 2) F4 (f4Im ((f i').1 j'))) _ i _ j ?_ ?_
      · dsimp; rw [Nat.add_sub_cancel_left]; exact (hdiv i j).1
      · dsimp; rw [Nat.add_sub_cancel_left]; exact (hdiv i j).2
    have hzIY : ∀ i j, z (idxIY i j) = algebraMap (ZMod 2) F4 (f4Im ((f i).2 j)) := fun i j => by
      have hlt := hij_lt i j; have h1 : ¬ (3 * (t * b) + (i.1 * b + j.1) < t * b) := by omega
      have h2 : ¬ (3 * (t * b) + (i.1 * b + j.1) < 2 * (t * b)) := by omega
      have h3 : ¬ (3 * (t * b) + (i.1 * b + j.1) < 3 * (t * b)) := by omega
      have h4 : 3 * (t * b) + (i.1 * b + j.1) < 4 * (t * b) := by omega
      simp only [z, idxIY, h1, h2, h3, h4, ↓reduceDIte]
      refine hfin2 (fun i' j' => algebraMap (ZMod 2) F4 (f4Im ((f i').2 j'))) _ i _ j ?_ ?_
      · dsimp; rw [Nat.add_sub_cancel_left]; exact (hdiv i j).1
      · dsimp; rw [Nat.add_sub_cancel_left]; exact (hdiv i j).2
    have hzG : z idxG = F4.omega := by
      have h1 : ¬ (M < t * b) := by dsimp only [M]; omega
      have h2 : ¬ (M < 2 * (t * b)) := by dsimp only [M]; omega
      have h3 : ¬ (M < 3 * (t * b)) := by dsimp only [M]; omega
      have h4 : ¬ (M < 4 * (t * b)) := by dsimp only [M]; omega
      simp only [z, idxG, h1, h2, h3, h4, ↓reduceDIte]
    have hπz : π z = f := funext fun i => Prod.ext
      (funext fun j => by simp only [π, LinearMap.coe_mk, AddHom.coe_mk, hzRX, hzIX, f4_re_im])
      (funext fun j => by simp only [π, LinearMap.coe_mk, AddHom.coe_mk, hzRY, hzIY, f4_re_im])
    refine ⟨z, fun p hp => ?_, hπz⟩
    rcases hp with (rfl | ⟨k, rfl⟩) | ⟨i, rfl⟩
    · simp only [ghostPoly, map_add, map_pow, map_one, MvPolynomial.aeval_X, hzG]; exact F4.omega_sq_add_omega_add_one
    · simp only [boolPoly, map_add, map_pow, MvPolynomial.aeval_X]; rw [f4_bool_iff]; dsimp only [z]; split_ifs with h1 h2 h3 h4
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · have hklt : k.1 < 4 * (t * b) := k.isLt; omega
    · simp only [quadPoly, map_sum, map_mul, map_add, MvPolynomial.aeval_X, hzG, hzRX, hzIX, hzRY, hzIY, f4_re_im]; exact hf i
  obtain ⟨L₁, R, pf, hlines, hL1pins, hL1only⟩ := exists_boolean_pin_refutation M
  have hvar_quad : ∀ z ∈ variety F4 F, ∀ i : Fin t, hyperbolicQ F4 b (π z i) = 0 := fun z hzV i => by
    have hbool : ∀ k : Fin M, z ⟨k.1, by omega⟩ ^ 2 = z ⟨k.1, by omega⟩ := fun k => by
      have hk := hzV (boolPoly k) (Or.inl (Or.inr ⟨k, rfl⟩)); simp only [boolPoly, map_add, map_pow, MvPolynomial.aeval_X] at hk
      cases hzk : z ⟨k.1, by omega⟩ <;> rw [hzk] at hk <;> first | decide | exact absurd hk (by decide)
    have hgh : z idxG ^ 2 + z idxG + 1 = 0 := by simpa [ghostPoly, map_add, map_pow, map_one, MvPolynomial.aeval_X] using hzV ghostPoly (Or.inl (Or.inl rfl))
    have hq : ∑ j : Fin b, (z (idxRX i j) + z idxG * z (idxIX i j)) * (z (idxRY i j) + z idxG * z (idxIY i j)) = 0 := by simpa [quadPoly, map_sum, map_mul, map_add, MvPolynomial.aeval_X] using hzV (quadPoly i) (Or.inr ⟨i, rfl⟩)
    have hg_cases : z idxG = F4.omega ∨ z idxG = F4.omega1 := by
      cases hzg : z idxG <;> rw [hzg] at hgh <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hgh (by decide)
    rcases hg_cases with hω | hω1
    · rw [hω] at hq; exact hq
    · have hsq : (hyperbolicQ F4 b (π z i)) ^ 2 = 0 := by
        change (∑ j : Fin b, (z (idxRX i j) + F4.omega * z (idxIX i j)) * (z (idxRY i j) + F4.omega * z (idxIY i j))) ^ 2 = 0; rw [f4_sq_sum]; rw [hω1] at hq; rw [← hq]; refine Finset.sum_congr rfl fun j _ => ?_
        have hadd : ∀ a c : F4, (a + c) ^ 2 = a ^ 2 + c ^ 2 := fun a c => by cases a <;> cases c <;> decide
        have hωsq : F4.omega ^ 2 = F4.omega1 := by decide
        have hlt := hij_lt i j
        rw [mul_pow, hadd, hadd, mul_pow, mul_pow, hωsq,
          hbool ⟨(idxRX i j).1, by dsimp only [idxRX, M]; omega⟩, hbool ⟨(idxIX i j).1, by dsimp only [idxIX, M]; omega⟩,
          hbool ⟨(idxRY i j).1, by dsimp only [idxRY, M]; omega⟩, hbool ⟨(idxIY i j).1, by dsimp only [idxIY, M]; omega⟩]
      cases hval : hyperbolicQ F4 b (π z i) <;> rw [hval] at hsq <;> first | rfl | exact absurd hsq (by decide)
  refine ⟨F, Clauses, hsound, pf, π, hunsat, hsurj, fun u hfc w hw i => ?_⟩
  obtain ⟨_, hu, z, hzV, hzu, hmin⟩ := hfc
  have hex_a : ∀ k : Fin M, ∃ c : ZMod 2, z ⟨k.1, by omega⟩ = algebraMap (ZMod 2) F4 c := fun k =>
    (f4_bool_iff _).mp (by simpa [boolPoly, map_add, map_pow, MvPolynomial.aeval_X] using hzV (boolPoly k) (Or.inl (Or.inr ⟨k, rfl⟩)))
  choose a ha using hex_a; obtain ⟨j, hjL1, hL1j⟩ := List.mem_iff_getElem.mp (hL1pins a); have hj_lt : j < pf.lines.length := by rw [hlines, List.length_append]; omega
  have hzj : z ∈ sheet F4 pf.lines[j] := by rw [show pf.lines[j] = pinClause M M le_rfl a by simp [hlines, List.getElem_append_left hjL1, hL1j], mem_sheet_pinClause]; exact fun k _ => ha k
  have hu_le : u.1 ≤ j := by by_contra hgt; exact hmin j hj_lt (by omega) hzj
  have huL1 : u.1 < L₁.length := by omega
  have hline_in : pf.lines[u.1] ∈ L₁ := by
    have heq : pf.lines[u.1] = L₁[u.1] := by simp [hlines, List.getElem_append_left huL1]
    rw [heq]; exact List.getElem_mem huL1
  rcases hL1only pf.lines[u.1] hline_in with hC | ⟨a', ha'⟩
  · exfalso; have hdisj := hsound _ hC
    have hmem : z ∈ sheet F4 pf.lines[u.1] ∩ variety F4 F := ⟨hzu, hzV⟩; rw [hdisj] at hmem; exact hmem
  · rw [ha', mem_sheet_pinClause] at hzu hw
    have hπeq : π w = π z := funext fun i' => Prod.ext
      (funext fun j' => by
        have hlt := hij_lt i' j'; simp only [π, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hw ⟨(idxRX i' j').1, by dsimp only [idxRX, M]; omega⟩ (by dsimp only [idxRX, M]; omega),
          hzu ⟨(idxRX i' j').1, by dsimp only [idxRX, M]; omega⟩ (by dsimp only [idxRX, M]; omega),
          hw ⟨(idxIX i' j').1, by dsimp only [idxIX, M]; omega⟩ (by dsimp only [idxIX, M]; omega),
          hzu ⟨(idxIX i' j').1, by dsimp only [idxIX, M]; omega⟩ (by dsimp only [idxIX, M]; omega)])
      (funext fun j' => by
        have hlt := hij_lt i' j'; simp only [π, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hw ⟨(idxRY i' j').1, by dsimp only [idxRY, M]; omega⟩ (by dsimp only [idxRY, M]; omega),
          hzu ⟨(idxRY i' j').1, by dsimp only [idxRY, M]; omega⟩ (by dsimp only [idxRY, M]; omega),
          hw ⟨(idxIY i' j').1, by dsimp only [idxIY, M]; omega⟩ (by dsimp only [idxIY, M]; omega),
          hzu ⟨(idxIY i' j').1, by dsimp only [idxIY, M]; omega⟩ (by dsimp only [idxIY, M]; omega)])
    rw [hπeq]; exact hvar_quad z hzV i

open Classical in
/-- **`[NON-VACUITY COROLLARY A1.5]` Direct Satisfiability Witness for `res_xor_f4_q3_seam_cover_ge_20`:**
Instantiates `exists_satisfiable_confined_tblock_seam_refutation` at `t = 1, b = 3` (`n = 13`),
exhibiting an explicit `(F, Clauses, hsound, pf, π)` satisfying EVERY hypothesis of
`res_xor_f4_q3_seam_cover_ge_20` and directly witnessing `20 ≤ first-capture seam steps` on `pf`! -/
theorem exists_satisfiable_confined_q3_seam_refutation :
    ∃ (F : Set (MvPolynomial (Fin 13) (ZMod 2))) (Clauses : Set (List (LinLit 13)))
      (_hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation 13 Clauses)
      (π : (Fin 13 → F4) →ₗ[F4] ((Fin 3 → F4) × (Fin 3 → F4))),
      variety (ZMod 2) F = ∅ ∧
      (∀ p : (Fin 3 → F4) × (Fin 3 → F4), hyperbolicQ F4 3 p = 0 → ∃ z ∈ variety F4 F, π z = p) ∧
      (∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
        ∀ z ∈ sheet F4 pf.lines[u.1], hyperbolicQ F4 3 (π z) = 0) ∧
      20 ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
        IsFirstCaptureSeamStep F4 F pf.lines u.1).card := by
  obtain ⟨F, Clauses, hsound, pf, π₁, hunsat, hsurj₁, hconf₁⟩ := exists_satisfiable_confined_tblock_seam_refutation (t := 1) (b := 3) le_rfl (by omega)
  let π : (Fin 13 → F4) →ₗ[F4] ((Fin 3 → F4) × (Fin 3 → F4)) := { toFun := fun z => π₁ z 0, map_add' := fun a b => by simp [map_add], map_smul' := fun c a => by simp [map_smul] }
  have hsurj : ∀ p : (Fin 3 → F4) × (Fin 3 → F4), hyperbolicQ F4 3 p = 0 → ∃ z ∈ variety F4 F, π z = p := fun p hp => by obtain ⟨z, hzV, hπz⟩ := hsurj₁ (fun _ => p) (fun _ => hp); exact ⟨z, hzV, congrFun hπz 0⟩
  have hconf : ∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
      ∀ z ∈ sheet F4 pf.lines[u.1], hyperbolicQ F4 3 (π z) = 0 := fun u hfc z hz => hconf₁ u hfc z hz 0
  exact ⟨F, Clauses, hsound, pf, π, hunsat, hsurj, hconf,
    res_xor_f4_q3_seam_cover_ge_20 F Clauses hsound pf π hsurj hconf⟩

/-! ### 2.2 Unconditional Rectangular `X * Yᵀ` `𝔽₄`-Sound `Res(⊕)` Lower Bounds -/


lemma rectMatmulUnsatPoly_bool_unsat {m b : ℕ} (hm : 1 ≤ m) :
    variety (ZMod 2) {rectMatmulUnsatPoly (b := b) hm} = ∅ := by
  ext x
  simp only [variety, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq,
    Set.mem_empty_iff_false, iff_false, rectMatmulUnsatPoly, map_add, map_pow, map_one]
  set v := MvPolynomial.aeval x (∑ j : Fin b,
    (MvPolynomial.X ⟨0 * b + j.1, by nlinarith [j.isLt, hm]⟩ : MvPolynomial (Fin (2 * m * b)) (ZMod 2)) *
    MvPolynomial.X ⟨m * b + (0 * b + j.1), by nlinarith [j.isLt, hm]⟩)
  rcases zmod2_eq_zero_or_one v with h | h <;> rw [h] <;> decide

lemma rectMatmulUnsatPoly_f4_contains_fiber {m b : ℕ} (hm : 1 ≤ m)
    (T : Matrix (Fin m) (Fin m) F4) (hT00 : T ⟨0, hm⟩ ⟨0, hm⟩ = F4.omega)
    (z : Fin (2 * m * b) → F4)
    (hprod : (vecToMatPairEquiv F4 m b z).1 * (vecToMatPairEquiv F4 m b z).2ᵀ = T) :
    z ∈ variety F4 {rectMatmulUnsatPoly (b := b) hm} := by
  intro f hf; rw [Set.mem_singleton_iff] at hf; subst hf; have h00 := congrFun (congrFun hprod ⟨0, hm⟩) ⟨0, hm⟩; rw [hT00] at h00
  have heval : MvPolynomial.aeval z (∑ j : Fin b,
      (MvPolynomial.X ⟨0 * b + j.1, by nlinarith [j.isLt, hm]⟩ : MvPolynomial (Fin (2 * m * b)) (ZMod 2)) *
      MvPolynomial.X ⟨m * b + (0 * b + j.1), by nlinarith [j.isLt, hm]⟩) = F4.omega := by
    simp only [map_sum, map_mul, MvPolynomial.aeval_X]; exact h00
  simp only [rectMatmulUnsatPoly, map_add, map_pow, map_one, heval]; exact F4.omega_sq_add_omega_add_one

open Classical in
/-- **`[ADVANCE A2.1]` UNCONDITIONAL Rectangular `X * Yᵀ` `𝔽₄`-Sound `Res(⊕)` Clause-Width & Boolean Input-Line Lower Bounds:**
For ALL `2 ≤ m < b`, ANY `𝔽₄`-sound linear-CNF encoding `Clauses` of `rectMatmulUnsatPoly`, and
ANY `Res(⊕)` refutation `pf : GhostRefutation (2 * m * b) Clauses`:
1. Every `𝔽₄`-sound input clause `C ∈ Clauses` with nonempty falsifier sheet has **codimension `≥ b - m + 2`** and
   **width `C.length ≥ b - m + 2`** (`≥ b` at `m = 2`).
2. Every `Res(⊕)` refutation `pf` MUST contain **at least `2^{b - m + 2}` input-clause line indices**
   (`≥ 2^b` at `m = 2`).
*(Note: this bound follows purely from rectangular avoiding codimension; because `rectMatmulUnsatPoly`
depends only on the zeroth rows `(X * Yᵀ)_{0,0}`, `𝔽₄`-soundness forces every Boolean input sheet to be
monochromatic for the `2b`-bit inner product, where Track 14's monochromatic cube-cover bound gives the
stronger `≥ 3 · 2^{b - 1}`, e.g. `24` at `(3, 4)`.)* -/
theorem res_xor_f4_rect_matmul_unconditional_width_and_count {m b : ℕ}
    (hm : 2 ≤ m) (hmb : m < b)
    (Clauses : Set (List (LinLit (2 * m * b))))
    (hsound : KSoundEncoding F4 {rectMatmulUnsatPoly (b := b) (by omega)} Clauses)
    (pf : GhostRefutation (2 * m * b) Clauses) :
    (∀ C ∈ Clauses, (sheet F4 C).Nonempty →
      b - m + 2 ≤ 2 * m * b - finrank F4 (clauseDir F4 C) ∧ b - m + 2 ≤ C.length) ∧
    2 ^ (b - m + 2) ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
      pf.lines[u.1] ∈ Clauses).card := by
  classical
  let e := vecToMatPairEquiv F4 m b; let T₀ : Matrix (Fin m) (Fin m) F4 := Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ F4.omega; have hT00 : T₀ ⟨0, by omega⟩ ⟨0, by omega⟩ = F4.omega := by simp [T₀, Matrix.single]
  have hcodim_ge : ∀ C ∈ Clauses, (sheet F4 C).Nonempty →
      b - m + 2 ≤ 2 * m * b - finrank F4 (clauseDir F4 C) ∧ b - m + 2 ≤ C.length := by
    intro C hC ⟨z₀, hz₀⟩; have hcod_ub := (sheet_eq_affine_and_codim_invariance F4 C).2.1
    have hdim_le : finrank F4 (clauseDir F4 C) + (b - m + 2) ≤ 2 * m * b := by
      by_contra hgt; push Not at hgt; have hge : 2 * m * b - (b - m + 1) ≤ finrank F4 ((clauseDir F4 C).map e.toLinearMap) := by rw [LinearEquiv.finrank_map_eq]; omega
      obtain ⟨w, hw, hEq⟩ := matmul_surjective_of_codim_le_b_sub_m_add_one hm hmb (e z₀) ((clauseDir F4 C).map e.toLinearMap) hge T₀
      rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩; have hz_mem : z₀ + v ∈ sheet F4 C := by rw [(sheet_eq_affine_and_codim_invariance F4 C).1 z₀ hz₀]; simpa using hv
      have hz_var : z₀ + v ∈ variety F4 {rectMatmulUnsatPoly (b := b) (by omega)} := by
        refine rectMatmulUnsatPoly_f4_contains_fiber (by omega) T₀ hT00 (z₀ + v) ?_
        simpa [e, map_add] using hEq
      have hdisj := hsound C hC; have : z₀ + v ∈ sheet F4 C ∩ variety F4 {rectMatmulUnsatPoly (b := b) (by omega)} := ⟨hz_mem, hz_var⟩; rw [hdisj] at this; exact this
    have hfin_le : finrank F4 (clauseDir F4 C) ≤ 2 * m * b := by
      calc finrank F4 (clauseDir F4 C) ≤ finrank F4 (Fin (2 * m * b) → F4) := Submodule.finrank_le _
        _ = 2 * m * b := by simp
    exact ⟨by omega, by omega⟩
  refine ⟨hcodim_ge, ?_⟩
  -- Boolean cover count using `refutation_inputClauses_cover_bool` + codimension invariance!
  let I : Finset (Fin pf.lines.length) := Finset.univ.filter fun u => pf.lines[u.1] ∈ Clauses; let S : Fin pf.lines.length → Finset (Fin (2 * m * b) → ZMod 2) := fun u => Finset.univ.filter fun x => x ∈ sheet (ZMod 2) pf.lines[u.1]
  have hcov : (Finset.univ : Finset (Fin (2 * m * b) → ZMod 2)) ⊆ I.biUnion S := fun x _ => by
    obtain ⟨u, huC, hxu⟩ := refutation_inputClauses_cover_bool pf x
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩⟩
  have hcard_le : ∀ u ∈ I, (S u).card * 2 ^ (b - m + 2) ≤ 2 ^ (2 * m * b) := by
    intro u hu; have huC : pf.lines[u.1] ∈ Clauses := (Finset.mem_filter.mp hu).2
    by_cases hne2 : (S u).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne2; have hx₀S : x₀ ∈ sheet (ZMod 2) pf.lines[u.1] := (Finset.mem_filter.mp hx₀).2
      have hne4 : (sheet F4 pf.lines[u.1]).Nonempty := by
        refine ⟨fun i => algebraMap (ZMod 2) F4 (x₀ i), fun l hl => ?_⟩
        have hlx := hx₀S l hl
        change ∑ i, algebraMap (ZMod 2) F4 (l.coeff i) * algebraMap (ZMod 2) F4 (x₀ i) =
          algebraMap (ZMod 2) F4 (l.rhs + 1)
        have h0 : ∑ i, l.coeff i * x₀ i = l.rhs + 1 := by simpa [isFalsified, evalLin] using hlx
        calc ∑ i, algebraMap (ZMod 2) F4 (l.coeff i) * algebraMap (ZMod 2) F4 (x₀ i)
            = algebraMap (ZMod 2) F4 (∑ i, l.coeff i * x₀ i) := by
                rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
          _ = algebraMap (ZMod 2) F4 (l.rhs + 1) := by rw [h0]
      have hcod := (hcodim_ge _ huC hne4).1; have hinv := (sheet_eq_affine_and_codim_invariance F4 pf.lines[u.1]).2.2
      have hcardS : (S u).card = 2 ^ finrank (ZMod 2) (clauseDir (ZMod 2) pf.lines[u.1]) := by
        have hbij : S u = Finset.univ.image (fun w : clauseDir (ZMod 2) pf.lines[u.1] => x₀ + w.1) := by
          ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]; rw [(sheet_eq_affine_and_codim_invariance (ZMod 2) pf.lines[u.1]).1 x₀ hx₀S]
          exact ⟨fun h => ⟨⟨x - x₀, h⟩, add_sub_cancel x₀ x⟩, fun ⟨w, hw⟩ => by rw [← hw]; simp [w.2]⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (add_left_cancel h)),
          Finset.card_univ]
        simpa [Nat.card_eq_fintype_card, ZMod.card] using
          Module.card_eq_pow_finrank (K := ZMod 2) (V := clauseDir (ZMod 2) pf.lines[u.1])
      rw [hcardS, ← pow_add]
      have hdim_le : finrank (ZMod 2) (clauseDir (ZMod 2) pf.lines[u.1]) + (b - m + 2) ≤ 2 * m * b := by
        have hle : finrank F4 (clauseDir F4 pf.lines[u.1]) ≤ 2 * m * b := by
          calc finrank F4 (clauseDir F4 pf.lines[u.1]) ≤ finrank F4 (Fin (2 * m * b) → F4) := Submodule.finrank_le _
            _ = 2 * m * b := by simp
        omega
      exact Nat.pow_le_pow_right (by omega) hdim_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne2]; simp
  have hunion : 2 ^ (2 * m * b) ≤ ∑ u ∈ I, (S u).card := by
    have htot : (Finset.univ : Finset (Fin (2 * m * b) → ZMod 2)).card = 2 ^ (2 * m * b) := by rw [Finset.card_univ, Fintype.card_pi]; simp [ZMod.card]
    rw [← htot]; exact (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hmul : 2 ^ (2 * m * b) * 2 ^ (b - m + 2) ≤ I.card * 2 ^ (2 * m * b) := by
    calc 2 ^ (2 * m * b) * 2 ^ (b - m + 2)
        ≤ (∑ u ∈ I, (S u).card) * 2 ^ (b - m + 2) := Nat.mul_le_mul_right _ hunion
      _ = ∑ u ∈ I, (S u).card * 2 ^ (b - m + 2) := Finset.sum_mul _ _ _
      _ ≤ ∑ _u ∈ I, 2 ^ (2 * m * b) := Finset.sum_le_sum hcard_le
      _ = I.card * 2 ^ (2 * m * b) := by simp
  rw [mul_comm] at hmul; exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- **`[ADVANCE A2.2]` Exponential `≥ 4^{b - m + 2}` (and `m = 2` `≥ 4^b`) `𝔽₄`-Domain Clause-Cover Lower Bound:**
Over `𝔽₄`, ANY finite family of `𝔽₂`-defined linear clauses `C α` where each clause avoids at least
one (possibly clause-dependent!) target matrix `T_α ∈ Mat_{m×m}(𝔽₄)` of `X * Yᵀ` and whose `𝔽₄`-sheets
cover `(𝔽₄^{m×b})²` has cardinality **at least `4^{b - m + 2}`** for ALL `2 ≤ m < b` (`≥ 4^b` for
`m = 2, b ≥ 3`). *(Note: `minAvoidCodim(2, b, F4) = b` is exact for individual avoiding sheets, whereas
for `𝔽₂`-defined clauses covering `(𝔽₄^{2×b})²`, equality `= 4^b` is impossible since `4^b` disjoint
codim-`b` `𝔽₂`-defined sheets would need `4^b · 2^{3b} = 2^{5b} > 2^{4b}` Boolean points.)* -/
theorem res_xor_f4_rect_matmul_f4_cover_ge_four_pow {m b : ℕ}
    (hm : 2 ≤ m) (hmb : m < b)
    {ι : Type*} (I : Finset ι)
    (C : ι → List (LinLit (2 * m * b)))
    (havoid : ∀ α ∈ I, ∃ T : Matrix (Fin m) (Fin m) F4,
      ∀ z ∈ sheet F4 (C α),
        (vecToMatPairEquiv F4 m b z).1 * (vecToMatPairEquiv F4 m b z).2ᵀ ≠ T)
    (hcover : ∀ z : Fin (2 * m * b) → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) :
    4 ^ (b - m + 2) ≤ I.card := by
  classical
  let e := vecToMatPairEquiv F4 m b; let I' := I.filter fun α => (sheet F4 (C α)).Nonempty
  have hpick : ∀ α : ι, ∃ z₀ : Fin (2 * m * b) → F4, α ∈ I' → z₀ ∈ sheet F4 (C α) := fun α => by
    by_cases h : α ∈ I'
    · obtain ⟨z₀, hz₀⟩ := (Finset.mem_filter.mp h).2; exact ⟨z₀, fun _ => hz₀⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose z₀ hz₀ using hpick
  have hlb := matmul_rect_sheet_cover_lb (K := F4) hm hmb I'
    (fun α => e (z₀ α))
    (fun α => (clauseDir F4 (C α)).map e.toLinearMap)
    (fun α hα => by
      obtain ⟨T, hT⟩ := havoid α (Finset.mem_filter.mp hα).1; refine ⟨T, fun w hw => ?_⟩
      rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩; have hz_mem : z₀ α + v ∈ sheet F4 (C α) := by rw [(sheet_eq_affine_and_codim_invariance F4 (C α)).1 (z₀ α) (hz₀ α hα)]; simpa using hv
      simpa [e, map_add] using hT (z₀ α + v) hz_mem)
    (fun p => by
      obtain ⟨α, hα, hz⟩ := hcover (e.symm p); have hα' : α ∈ I' := Finset.mem_filter.mpr ⟨hα, ⟨e.symm p, hz⟩⟩; refine ⟨α, hα', ?_⟩
      have hdiff : e.symm p - z₀ α ∈ clauseDir F4 (C α) := ((sheet_eq_affine_and_codim_invariance F4 (C α)).1 (z₀ α) (hz₀ α hα') (e.symm p)).mp hz; have hmap : p - e (z₀ α) = e (e.symm p - z₀ α) := by rw [map_sub, e.apply_symm_apply]
      rw [hmap]; exact Submodule.mem_map_of_mem hdiff)
  rw [F4.card_eq_four] at hlb; exact hlb.trans (Finset.card_le_card (Finset.filter_subset _ I))

/-- `m = 2` `𝔽₄` specialization: `≥ 4^b` `𝔽₄`-domain clause-cover lower bound paired with exact
individual avoiding codimension witness `minAvoidCodim(2, b, F4) = b`. -/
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
      finrank F4 W + b = 2 * 2 * b ∧
      ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) := by
  refine ⟨fun I C hav hcov => ?_, (matmul_m2_rect_exact_min_avoid_codim (K := F4) hb).2⟩
  have h := res_xor_f4_rect_matmul_f4_cover_ge_four_pow (m := 2) (b := b) (le_refl 2) (by omega) I C hav hcov; rwa [show b - 2 + 2 = b by omega] at h

/-! ### 2.3 Direct-Sum / Tensorized `t`-Block `∏_{i=1}^t Q_b⁻¹(0)` `[ADVANCE]` & Submultiplicativity `[WALL]` -/

/-- **`[ADVANCE A3.1]` Coupled-Product Decoupling Theorem:**
For ANY field `K`, ANY family of sets `S : Fin t → Set V`, and ANY (arbitrarily coupled!) affine
subspace `z₀ + W ⊆ {f : Fin t → V | ∀ i, f i ∈ S i}`, every projection `z₀ i + W_i` lies inside
`S i` AND `z₀ + W ⊆ ∏_{i : Fin t} (z₀ i + W_i)`. Thus coupled affine subspaces give ZERO advantage
over uncoupled product boxes on direct-product varieties! -/
theorem affine_sheet_in_prod_decouples {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {t : ℕ} (S : Fin t → Set V)
    (z₀ : Fin t → V) (W : Submodule K (Fin t → V))
    (hin : ∀ w ∈ W, ∀ i : Fin t, z₀ i + w i ∈ S i) :
    let Wi : Fin t → Submodule K V := fun i => W.map (LinearMap.proj i)
    (∀ i : Fin t, ∀ v ∈ Wi i, z₀ i + v ∈ S i) ∧
    (∀ f : Fin t → V, f - z₀ ∈ W → ∀ i : Fin t, f i - z₀ i ∈ Wi i) := by
  intro Wi; refine ⟨fun i v hv => ?_, fun f hf i => ?_⟩
  · rcases Submodule.mem_map.mp hv with ⟨w, hw, rfl⟩; exact hin w hw i
  · exact Submodule.mem_map.mpr ⟨f - z₀, hf, rfl⟩

/-- **`[ADVANCE A3.2]` Exponential `t`-Block Tensorized Hyperbolic Cover Lower Bound Over Every `𝔽_q` (`q ≥ 3`):**
For EVERY finite field `K` (`q = |K| ≥ 3`), EVERY `b ≥ 1`, and EVERY `t ≥ 1`:
1. If single-block affine covers of `Q_b⁻¹(0)` satisfy `L ≤ |I|`, then ANY (possibly coupled!)
   affine-sheet cover of `(Q_b⁻¹(0))^t` has size **at least `L · (q^{b - 1} + 1)^{t - 1}`**!
2. In particular, `cover((Q_3⁻¹(0))^t, 𝔽_q) ≥ (q² + q) · (q² + 1)^{t - 1}` (`≥ 20 · 17^{t - 1}` over `𝔽₄`!). -/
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
        L * (Fintype.card K ^ (b - 1) + 1) ^ (t - 1) ≤ I.card := by
  classical
  set q := Fintype.card K
  have hq_pos : 0 < q := Fintype.card_pos; have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hF0_nz_card : (Finset.univ.filter fun p : (Fin b → K) × (Fin b → K) =>
      hyperbolicQ K b p = 0 ∧ p ≠ 0).card = (q ^ (b - 1) + 1) * (q ^ b - 1) := by
    have hF0 := hyperbolic_fiber0_card_general (K := K) hb
    have h0_mem : (0 : (Fin b → K) × (Fin b → K)) ∈
        Finset.univ.filter (fun p : (Fin b → K) × (Fin b → K) => hyperbolicQ K b p = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hyperbolicQ, dotProduct]⟩
    have herase : (Finset.univ.filter fun p : (Fin b → K) × (Fin b → K) =>
        hyperbolicQ K b p = 0 ∧ p ≠ 0) =
        (Finset.univ.filter fun p : (Fin b → K) × (Fin b → K) => hyperbolicQ K b p = 0).erase 0 := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
    rw [herase, Finset.card_erase_of_mem h0_mem, hF0]
    have hqb : q ^ b = q ^ (b - 1) * q := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
    have h1 : 1 ≤ q ^ b := Nat.one_le_pow b q hq_pos
    have h2 : 1 ≤ q ^ (b - 1) * (q ^ b + q - 1) := by
      have h3 : 1 ≤ q ^ (b - 1) := Nat.one_le_pow _ q hq_pos; have h4 : 1 ≤ q ^ b + q - 1 := by omega
      exact Nat.mul_pos h3 h4
    have hZ : ((q ^ (b - 1) * (q ^ b + q - 1) - 1 : ℕ) : ℤ) =
        (((q ^ (b - 1) + 1) * (q ^ b - 1) : ℕ) : ℤ) := by
      simp only [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_add, Nat.cast_sub h1, Nat.cast_one]
      have hsubq : ((q ^ b + q - 1 : ℕ) : ℤ) = (q ^ b : ℤ) + (q : ℤ) - 1 := by
        have : 1 ≤ q ^ b + q := by omega
        rw [Nat.cast_sub this]; push_cast; ring
      rw [hsubq]; have hqbZ : ((q ^ b : ℕ) : ℤ) = ((q ^ (b - 1) : ℕ) : ℤ) * (q : ℤ) := by exact_mod_cast hqb
      push_cast at hqbZ ⊢; nlinarith
    exact_mod_cast hZ
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _ I z W hin hcov
    cases t with
    | zero =>
      -- Base `t = 1`: identify `Fin 1 → V` with `V` and invoke `hsingle`!
      simp only [Nat.add_sub_cancel, pow_zero, mul_one]; let ev0 : (Fin 1 → (Fin b → K) × (Fin b → K)) →ₗ[K] ((Fin b → K) × (Fin b → K)) := LinearMap.proj 0; refine hsingle I (fun α => z α 0) (fun α => (W α).map ev0) ?_ ?_
      · intro α hα w hw; rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩; exact hin α hα v hv 0
      · intro p hp; obtain ⟨α, hα, hmem⟩ := hcov (fun _ => p) (fun _ => hp); exact ⟨α, hα, Submodule.mem_map.mpr ⟨(fun _ => p) - z α, hmem, rfl⟩⟩
    | succ t' =>
      -- Induction step `t' + 2 = 1 + (t' + 1)`: slice double counting over `p ∈ Q_b⁻¹(0) \ {0}`!
      let Fnz : Finset ((Fin b → K) × (Fin b → K)) := Finset.univ.filter fun p => hyperbolicQ K b p = 0 ∧ p ≠ 0
      -- Decouple each sheet `α ∈ I` on block `0` and lift to a linear `b`-subspace `W0 α`!
      let W0_proj : ι → Submodule K ((Fin b → K) × (Fin b → K)) := fun α => (W α).map (LinearMap.proj 0)
      have h0_in : ∀ α ∈ I, ∀ w ∈ W0_proj α, hyperbolicQ K b (z α 0 + w) = 0 := fun α hα w hw => by rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩; exact hin α hα v hv 0
      have hlift0 : ∀ α : ι, ∃ W0 : Submodule K ((Fin b → K) × (Fin b → K)),
          α ∈ I → finrank K W0 = b ∧
            (∀ p ∈ affineSheetSet (z α 0) (W0_proj α), p ∈ W0) ∧
            (∀ w ∈ W0, hyperbolicQ K b w = 0) := fun α => by
        by_cases hα : α ∈ I
        · obtain ⟨W0, hd, hsub, hQ⟩ :=
            hyperbolic_affine_sheet_lifts_to_linear hK3 (z α 0) (W0_proj α) (h0_in α hα)
          exact ⟨W0, fun _ => ⟨hd, hsub, hQ⟩⟩
        · exact ⟨⊥, fun h => absurd h hα⟩
      choose W0 hW0 using hlift0
      -- For every `p ∈ Fnz`, the slice `I_p := {α ∈ I | p ∈ W0 α}` covers `(Q_b⁻¹(0))^{t' + 1}`!
      have hslice_lb : ∀ p ∈ Fnz,
          L * (q ^ (b - 1) + 1) ^ t' ≤ (I.filter fun α => p ∈ W0 α).card := by
        intro p hp; have hpQ : hyperbolicQ K b p = 0 := (Finset.mem_filter.mp hp).2.1
        let tailMap : (Fin (t' + 2) → (Fin b → K) × (Fin b → K)) →ₗ[K]
            (Fin (t' + 1) → (Fin b → K) × (Fin b → K)) :=
          { toFun := fun f i => f i.succ
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        refine ih (by omega) (I.filter fun α => p ∈ W0 α)
          (fun α i => z α i.succ)
          (fun α => (W α).map tailMap) ?_ ?_
        · intro α hα w hw i; rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩; exact hin α (Finset.mem_filter.mp hα).1 v hv i.succ
        · intro f hf; let fExt : Fin (t' + 2) → (Fin b → K) × (Fin b → K) := Fin.cons p f; have hfExt : ∀ i : Fin (t' + 2), hyperbolicQ K b (fExt i) = 0 := Fin.cases hpQ hf; obtain ⟨α, hαI, hmem⟩ := hcov fExt hfExt
          have hp_in_aff : p ∈ affineSheetSet (z α 0) (W0_proj α) := by change p - z α 0 ∈ (W α).map (LinearMap.proj 0); exact Submodule.mem_map.mpr ⟨fExt - z α, hmem, rfl⟩
          have hp_in_W0 : p ∈ W0 α := (hW0 α hαI).2.1 p hp_in_aff; refine ⟨α, Finset.mem_filter.mpr ⟨hαI, hp_in_W0⟩, ?_⟩
          exact Submodule.mem_map.mpr ⟨fExt - z α, hmem, funext fun i => rfl⟩
      -- Each `W0 α` (`α ∈ I`) has `≤ q^b - 1` nonzero points!
      have hsheet_ub : ∀ α ∈ I, (Fnz.filter fun p => p ∈ W0 α).card ≤ q ^ b - 1 := by
        intro α hα; have hW0_dim : finrank K (W0 α) = b := (hW0 α hα).1
        have hsub : (Fnz.filter fun p => p ∈ W0 α) ⊆
            (Finset.univ.filter fun p : (Fin b → K) × (Fin b → K) => p ∈ W0 α).erase 0 := by
          intro p hp; rw [Finset.mem_filter] at hp
          exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp.1).2.2,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩⟩
        have h0_in_W0 : (0 : (Fin b → K) × (Fin b → K)) ∈
            Finset.univ.filter (fun p : (Fin b → K) × (Fin b → K) => p ∈ W0 α) := by
          simp
        calc (Fnz.filter fun p => p ∈ W0 α).card
            ≤ ((Finset.univ.filter fun p : (Fin b → K) × (Fin b → K) => p ∈ W0 α).erase 0).card :=
              Finset.card_le_card hsub
          _ = (Finset.univ.filter fun p : (Fin b → K) × (Fin b → K) => p ∈ W0 α).card - 1 :=
              Finset.card_erase_of_mem h0_in_W0
          _ = Fintype.card (W0 α) - 1 := by rw [Fintype.card_subtype]
          _ = q ^ b - 1 := by rw [Module.card_eq_pow_finrank (K := K) (V := W0 α), hW0_dim]
      -- Double count incidences `{(p, α) ∈ Fnz × I | p ∈ W0 α}`!
      have hdc : ∑ p ∈ Fnz, (I.filter fun α => p ∈ W0 α).card =
          ∑ α ∈ I, (Fnz.filter fun p => p ∈ W0 α).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      have hmul : (q ^ (b - 1) + 1) * (q ^ b - 1) * (L * (q ^ (b - 1) + 1) ^ t') ≤
          I.card * (q ^ b - 1) := by
        calc (q ^ (b - 1) + 1) * (q ^ b - 1) * (L * (q ^ (b - 1) + 1) ^ t')
            = Fnz.card * (L * (q ^ (b - 1) + 1) ^ t') := by rw [hF0_nz_card]
          _ = ∑ _p ∈ Fnz, (L * (q ^ (b - 1) + 1) ^ t') := by simp
          _ ≤ ∑ p ∈ Fnz, (I.filter fun α => p ∈ W0 α).card := Finset.sum_le_sum hslice_lb
          _ = ∑ α ∈ I, (Fnz.filter fun p => p ∈ W0 α).card := hdc
          _ ≤ ∑ _α ∈ I, (q ^ b - 1) := Finset.sum_le_sum hsheet_ub
          _ = I.card * (q ^ b - 1) := by simp
      have hpos : 0 < q ^ b - 1 := by
        have hqb2 : 2 ≤ q ^ b := by
          calc 2 ≤ q := hq2
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ b := Nat.pow_le_pow_right hq_pos hb
        omega
      have hmul' : L * (q ^ (b - 1) + 1) ^ (t' + 1) * (q ^ b - 1) ≤ I.card * (q ^ b - 1) := by
        have hrew : L * (q ^ (b - 1) + 1) ^ (t' + 1) * (q ^ b - 1) =
            (q ^ (b - 1) + 1) * (q ^ b - 1) * (L * (q ^ (b - 1) + 1) ^ t') := by
          rw [pow_succ]; ring
        rw [hrew]; exact hmul
      exact Nat.le_of_mul_le_mul_right hmul' hpos

open Classical in
/-- **`[ADVANCE A3.3]` Exponential `20 · 17^{t - 1}` `𝔽₄` Direct-Sum `Q_3` First-Capture `Res(⊕)` Seam Lower Bound:**
For EVERY `t ≥ 1`, any `𝔽₄`-sound `Res(⊕)` refutation whose projected variety contains `(Q_3⁻¹(0))^t`
and whose **first-capture variety seam steps** (`IsFirstCaptureSeamStep`) project wholly inside
`(Q_3⁻¹(0))^t` has **at least `20 · 17^{t - 1}` distinct first-capture seam steps**!
(Non-vacuity is certified inside Lean by `exists_satisfiable_confined_tblock_seam_refutation`.) -/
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
      IsFirstCaptureSeamStep F4 F pf.lines u.1).card := by
  classical
  have hF4_3 : ∃ lam : F4, lam ≠ 0 ∧ lam ≠ 1 := ⟨F4.omega, F4.omega_ne_zero, F4.omega_ne_one⟩
  let I : Finset (Fin pf.lines.length) := Finset.univ.filter fun u =>
    IsFirstCaptureSeamStep F4 F pf.lines u.1
  have hpick : ∀ u : Fin pf.lines.length, ∃ z₀ : Fin n → F4,
      u ∈ I → z₀ ∈ sheet F4 pf.lines[u.1] := fun u => by
    by_cases hu : u ∈ I
    · obtain ⟨_, _, z₀, _, hz₀, _⟩ := (Finset.mem_filter.mp hu).2; exact ⟨z₀, fun _ => hz₀⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose z₀ hz₀ using hpick
  have hlb := hyperbolic_prod_cover_lb_general (K := F4) hF4_3 (b := 3) (by omega) (L := 20)
    f4_hyperbolic_b3_exact_cover_20.1 t ht I
    (fun u => π (z₀ u)) (fun u => (clauseDir F4 pf.lines[u.1]).map π)
    (fun u hu w hw i => by
      rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩; have hz₀_mem := hz₀ u hu; have hzv : z₀ u + v ∈ sheet F4 pf.lines[u.1] := by rw [(sheet_eq_affine_and_codim_invariance F4 pf.lines[u.1]).1 (z₀ u) hz₀_mem]; simpa using hv
      rw [show π (z₀ u) i + π v i = π (z₀ u + v) i by simp [map_add]]
      exact hconf u (Finset.mem_filter.mp hu).2 (z₀ u + v) hzv i)
    (fun f hf => by
      obtain ⟨z, hzV, rfl⟩ := hsurj_var f hf; obtain ⟨u, hu, p₀, q₀, _, _, _, _, _, hbin, hleak, _, hmin⟩ := seam_conservation_cover F4 F Clauses hsound pf z hzV; let uFin : Fin pf.lines.length := ⟨u, hu⟩
      have huI : uFin ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨p₀, q₀, hbin⟩, hu, z, hzV, hleak.1.2, hmin⟩⟩; refine ⟨uFin, huI, ?_⟩
      have hdiff : z - z₀ uFin ∈ clauseDir F4 pf.lines[uFin.1] := ((sheet_eq_affine_and_codim_invariance F4 pf.lines[uFin.1]).1 (z₀ uFin) (hz₀ uFin huI) z).mp hleak.1.2
      rw [← map_sub]; exact Submodule.mem_map_of_mem hdiff)
  have h17 : Fintype.card F4 ^ (3 - 1) + 1 = 17 := by rw [F4.card_eq_four]; norm_num
  rwa [h17] at hlb

/-! #### Part 2.3B `[WALL A3.4]`: Strict Submultiplicativity of `cover(Q_3⁻¹(0) × Q_3⁻¹(0), 𝔽₂)` (`33 < 36 = 6²`) -/

/-- Plücker `4 × 4` skew matrix `A(x, y)` over `𝔽₂` (plane-star annihilator). -/
private def pluckerMatA (z : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of
    ![![0,     z.1 0, z.1 1, z.1 2],
      ![z.1 0, 0,     z.2 2, z.2 1],
      ![z.1 1, z.2 2, 0,     z.2 0],
      ![z.1 2, z.2 1, z.2 0, 0    ]]

/-- Dual Plücker `4 × 4` skew matrix `A*(x, y)` over `𝔽₂` (point-star annihilator). -/
private def pluckerMatAStar (z : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of
    ![![0,     z.2 0, z.2 1, z.2 2],
      ![z.2 0, 0,     z.1 2, z.1 1],
      ![z.2 1, z.1 2, 0,     z.1 0],
      ![z.2 2, z.1 1, z.1 0, 0    ]]

private lemma pluckerMatA_mul_AStar (z : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :
    pluckerMatA z * pluckerMatAStar z = hyperbolicQ (ZMod 2) 3 z • (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  ext i j; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, pluckerMatA, pluckerMatAStar, hyperbolicQ, dotProduct, Fin.sum_univ_three] <;>
    ring_nf <;> simp [h2]

private lemma pluckerMatAStar_mul_A (z : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :
    pluckerMatAStar z * pluckerMatA z = hyperbolicQ (ZMod 2) 3 z • (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  ext i j; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, pluckerMatA, pluckerMatAStar, hyperbolicQ, dotProduct, Fin.sum_univ_three] <;>
    ring_nf <;> simp [h2]

/-- Decode a 4-bit integer `k ∈ 1..15` to a nonzero vector in `Fin 4 → ZMod 2`. -/
private def natToVec4 (k : ℕ) : Fin 4 → ZMod 2 :=
  fun i => if ((k >>> i.1) &&& 1) = 1 then 1 else 0

private lemma natToVec4_ne_zero {k : ℕ} (hk1 : 1 ≤ k) (hk15 : k ≤ 15) : natToVec4 k ≠ 0 := by
  intro h0; have hcheck : ∀ n : Fin 16, 1 ≤ n.1 → ∃ i : Fin 4, natToVec4 n.1 i ≠ 0 := by decide
  obtain ⟨i, hi⟩ := hcheck ⟨k, by omega⟩ hk1; exact hi (congrFun h0 i)

/-- The 30 linear 3-subspaces (15 point-stars `0..14` + 15 plane-stars `15..29`) inside `Q_3⁻¹(0) ⊆ 𝔽₂⁶`. -/
private def pg32StarSub (s : Fin 30) : Submodule (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) where
  carrier := { z | if s.1 < 15 then (pluckerMatAStar z).mulVec (natToVec4 (s.1 + 1)) = 0
                   else (pluckerMatA z).mulVec (natToVec4 (s.1 - 15 + 1)) = 0 }
  zero_mem' := by
    change (if s.1 < 15 then _ else _)
    split_ifs <;> (ext i; fin_cases i <;> simp [pluckerMatA, pluckerMatAStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four])
  add_mem' {a b} ha hb := by
    have hA : pluckerMatA (a + b) = pluckerMatA a + pluckerMatA b := by
      ext i j; rw [Matrix.add_apply]; fin_cases i <;> fin_cases j <;> simp [pluckerMatA]
    have hAs : pluckerMatAStar (a + b) = pluckerMatAStar a + pluckerMatAStar b := by
      ext i j; rw [Matrix.add_apply]; fin_cases i <;> fin_cases j <;> simp [pluckerMatAStar]
    change (if s.1 < 15 then _ else _) at ha hb ⊢
    split_ifs at ha hb ⊢
    · rw [hAs, Matrix.add_mulVec, ha, hb, add_zero]
    · rw [hA, Matrix.add_mulVec, ha, hb, add_zero]
  smul_mem' c {a} ha := by
    have hA : pluckerMatA (c • a) = c • pluckerMatA a := by
      ext i j; rw [Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [pluckerMatA]
    have hAs : pluckerMatAStar (c • a) = c • pluckerMatAStar a := by
      ext i j; rw [Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [pluckerMatAStar]
    change (if s.1 < 15 then _ else _) at ha ⊢
    split_ifs at ha ⊢
    · rw [hAs, Matrix.smul_mulVec, ha, smul_zero]
    · rw [hA, Matrix.smul_mulVec, ha, smul_zero]

private lemma pg32StarSub_in_Q3 (s : Fin 30) (z : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))
    (hz : z ∈ pg32StarSub s) : hyperbolicQ (ZMod 2) 3 z = 0 := by
  change (if s.1 < 15 then _ else _) at hz; split_ifs at hz with hs
  · have hmul := congrArg (pluckerMatA z).mulVec hz
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, pluckerMatA_mul_AStar,
      Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    exact (smul_eq_zero.mp hmul).resolve_right (natToVec4_ne_zero (by omega) (by omega))
  · have hmul := congrArg (pluckerMatAStar z).mulVec hz
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, pluckerMatAStar_mul_A,
      Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    exact (smul_eq_zero.mp hmul).resolve_right (natToVec4_ne_zero (by omega) (by omega))

/-- Explicit 33-element list of `(s₁, s₂) ∈ Fin 30 × Fin 30` product stars covering ALL `1,296` points
of `Q_3⁻¹(0) × Q_3⁻¹(0)` over `𝔽₂` (`33 < 36 = 6²`). -/
private def pg32SqCover33 : Array (Fin 30 × Fin 30) :=
  #[(8,20),(27,18),(13,25),(2,25),(5,18),(7,24),(19,18),(14,11),(10,19),(0,22),
    (26,14),(5,19),(26,18),(16,12),(19,6),(1,11),(25,11),(4,24),(28,13),(10,11),
    (16,11),(14,21),(9,23),(11,22),(1,21),(3,18),(25,4),(18,18),(6,23),(3,20),
    (23,3),(5,11),(21,5)]

private def decodeQ3Pt (n : Fin 64) : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) :=
  (fun i => if ((n.1 >>> i.1) &&& 1) = 1 then 1 else 0,
   fun i => if ((n.1 >>> (i.1 + 3)) &&& 1) = 1 then 1 else 0)

private def encodeQ3Pt (z : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) : Fin 64 :=
  ⟨(z.1 0).val + 2 * (z.1 1).val + 4 * (z.1 2).val +
   8 * (z.2 0).val + 16 * (z.2 1).val + 32 * (z.2 2).val, by
    have h0 := (z.1 0).val_lt; have h1 := (z.1 1).val_lt; have h2 := (z.1 2).val_lt
    have h3 := (z.2 0).val_lt; have h4 := (z.2 1).val_lt; have h5 := (z.2 2).val_lt
    omega⟩

private lemma decode_encode_Q3Pt (z : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :
    decodeQ3Pt (encodeQ3Pt z) = z := by
  have hbit : ∀ a b c d e f : ZMod 2,
      decodeQ3Pt (encodeQ3Pt (![a, b, c], ![d, e, f])) = (![a, b, c], ![d, e, f]) := by
    intro a b c d e f
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
      (apply Prod.ext <;> (ext i; fin_cases i <;> decide))
  have hz : z = (![z.1 0, z.1 1, z.1 2], ![z.2 0, z.2 1, z.2 2]) := by apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
  conv_lhs => rw [hz]
  conv_rhs => rw [hz]
  exact hbit (z.1 0) (z.1 1) (z.1 2) (z.2 0) (z.2 1) (z.2 2)

private def bitAt (m i : Nat) : Bool := ((m >>> i) &&& 1) == 1

private def boolToF2 (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma boolToF2_xor (a b : Bool) : boolToF2 (xor a b) = boolToF2 a + boolToF2 b := by
  cases a <;> cases b <;> decide

private lemma boolToF2_and (a b : Bool) : boolToF2 (a && b) = boolToF2 a * boolToF2 b := by
  cases a <;> cases b <;> decide

private lemma boolToF2_eq_zero_iff (b : Bool) : boolToF2 b = 0 ↔ b = false := by
  cases b <;> decide

private def memStarBool (s : Fin 30) (n : Fin 64) : Bool :=
  let x0 := bitAt n.1 0; let x1 := bitAt n.1 1; let x2 := bitAt n.1 2
  let y0 := bitAt n.1 3; let y1 := bitAt n.1 4; let y2 := bitAt n.1 5
  if s.1 < 15 then
    let k := s.1 + 1
    let v0 := bitAt k 0; let v1 := bitAt k 1; let v2 := bitAt k 2; let v3 := bitAt k 3
    let r0 := xor (xor (y0 && v1) (y1 && v2)) (y2 && v3)
    let r1 := xor (xor (y0 && v0) (x2 && v2)) (x1 && v3)
    let r2 := xor (xor (y1 && v0) (x2 && v1)) (x0 && v3)
    let r3 := xor (xor (y2 && v0) (x1 && v1)) (x0 && v2)
    !r0 && !r1 && !r2 && !r3
  else
    let k := s.1 - 15 + 1
    let v0 := bitAt k 0; let v1 := bitAt k 1; let v2 := bitAt k 2; let v3 := bitAt k 3
    let r0 := xor (xor (x0 && v1) (x1 && v2)) (x2 && v3)
    let r1 := xor (xor (x0 && v0) (y2 && v2)) (y1 && v3)
    let r2 := xor (xor (x1 && v0) (y2 && v1)) (y0 && v3)
    let r3 := xor (xor (x2 && v0) (y1 && v1)) (y0 && v2)
    !r0 && !r1 && !r2 && !r3

private lemma decodeQ3Pt_fst_eq (n : Fin 64) (i : Fin 3) :
    (decodeQ3Pt n).1 i = boolToF2 (bitAt n.1 i.1) := by
  simp [decodeQ3Pt, boolToF2, bitAt]

private lemma decodeQ3Pt_snd_eq (n : Fin 64) (i : Fin 3) :
    (decodeQ3Pt n).2 i = boolToF2 (bitAt n.1 (i.1 + 3)) := by
  simp [decodeQ3Pt, boolToF2, bitAt]

private lemma natToVec4_eq (k : Nat) (i : Fin 4) :
    natToVec4 k i = boolToF2 (bitAt k i.1) := by
  simp [natToVec4, boolToF2, bitAt]

private lemma memStarBool_true_iff (s : Fin 30) (n : Fin 64) :
    memStarBool s n = true ↔ decodeQ3Pt n ∈ pg32StarSub s := by
  have h4 : ∀ f : Fin 4 → ZMod 2, (f = 0) ↔ f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 := fun f =>
    ⟨fun h => by rw [h]; simp, fun ⟨h0, h1, h2, h3⟩ => funext fun i => by fin_cases i <;> assumption⟩
  change (if s.1 < 15 then _ else _) = true ↔ (if s.1 < 15 then _ else _); split_ifs with hs
  · rw [h4]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, pluckerMatAStar,
      decodeQ3Pt_fst_eq, decodeQ3Pt_snd_eq, natToVec4_eq,
      ← boolToF2_and, ← boolToF2_xor, boolToF2_eq_zero_iff]
    tauto
  · rw [h4]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, pluckerMatA,
      decodeQ3Pt_fst_eq, decodeQ3Pt_snd_eq, natToVec4_eq,
      ← boolToF2_and, ← boolToF2_xor, boolToF2_eq_zero_iff]
    tauto

private def isQ3ZeroBool (n : Fin 64) : Bool :=
  !(xor (xor (bitAt n.1 0 && bitAt n.1 3) (bitAt n.1 1 && bitAt n.1 4)) (bitAt n.1 2 && bitAt n.1 5))

private lemma isQ3ZeroBool_true_iff (n : Fin 64) :
    isQ3ZeroBool n = true ↔ hyperbolicQ (ZMod 2) 3 (decodeQ3Pt n) = 0 := by
  simp only [isQ3ZeroBool, Bool.not_eq_true', hyperbolicQ, dotProduct, Fin.sum_univ_three,
    decodeQ3Pt_fst_eq, decodeQ3Pt_snd_eq, Fin.val_zero, Fin.val_one, Fin.val_two,
    ← boolToF2_and, ← boolToF2_xor, boolToF2_eq_zero_iff]

private def starMask1 (n : Fin 64) : Nat :=
  (List.finRange 33).foldl (fun acc i =>
    if memStarBool (pg32SqCover33[i.1]'(by simp [pg32SqCover33])).1 n
    then acc ||| (1 <<< i.1) else acc) 0

private def starMask2 (n : Fin 64) : Nat :=
  (List.finRange 33).foldl (fun acc i =>
    if memStarBool (pg32SqCover33[i.1]'(by simp [pg32SqCover33])).2 n
    then acc ||| (1 <<< i.1) else acc) 0

private def checkCover33 : Bool :=
  let q3 := Array.ofFn isQ3ZeroBool
  let m1 := Array.ofFn starMask1
  let m2 := Array.ofFn starMask2
  (List.finRange 64).all fun n₁ =>
    !(q3[n₁.1]'(by simp [q3])) ||
    (List.finRange 64).all fun n₂ =>
      !(q3[n₂.1]'(by simp [q3])) ||
      ((m1[n₁.1]'(by simp [m1])) &&& (m2[n₂.1]'(by simp [m2]))) != 0

private lemma checkCover33_eq_true : checkCover33 = true := by decide

private lemma pg32SqCover33_masks_hit :
    ∀ n₁ n₂ : Fin 64, isQ3ZeroBool n₁ = true → isQ3ZeroBool n₂ = true →
      (starMask1 n₁ &&& starMask2 n₂) ≠ 0 := by
  intro n₁ n₂ h1 h2; have h := checkCover33_eq_true; unfold checkCover33 at h; dsimp only at h; rw [List.all_eq_true] at h; have hn₁ := h n₁ (List.mem_finRange n₁)
  simp only [Array.getElem_ofFn, h1, Bool.not_true, Bool.false_or, List.all_eq_true] at hn₁; have hn₂ := hn₁ n₂ (List.mem_finRange n₂); simp only [h2, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at hn₂; exact hn₂

private lemma foldl_mask_bit (f : Fin 33 → Bool) (L : List (Fin 33)) (acc : Nat) (k : Nat) :
    ((L.foldl (fun a i => if f i then a ||| (1 <<< i.1) else a) acc).testBit k = true) →
    acc.testBit k = true ∨ ∃ i ∈ L, i.1 = k ∧ f i = true := by
  induction L generalizing acc with
  | nil => intro h; exact Or.inl h
  | cons x xs ih =>
    intro h; rcases ih _ h with hacc | ⟨i, hi, hik, hfi⟩
    · by_cases hfx : f x = true
      · simp only [hfx, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at hacc; rcases hacc with h0 | h1
        · exact Or.inl h0
        · rw [Nat.testBit_shiftLeft] at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          have hxk : x.1 = k := by
            have h1' := h1.2
            have hsub0 : k - x.1 = 0 := by
              by_contra hne
              cases hd : k - x.1 with
              | zero => exact hne hd
              | succ m => rw [hd] at h1'; simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at h1'
            omega
          exact Or.inr ⟨x, List.mem_cons_self, hxk, hfx⟩
      · simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hacc; exact Or.inl hacc
    · exact Or.inr ⟨i, List.mem_cons_of_mem x hi, hik, hfi⟩

/-- **`[WALL A3.4]` Strict Submultiplicativity of `cover(Q_3⁻¹(0) × Q_3⁻¹(0), 𝔽₂)` (`33 < 36 = 6²`):**
Even using ONLY **uncoupled linear product subspaces** `W_1(α) × W_2(α) ⊆ Q_3⁻¹(0) × Q_3⁻¹(0)`,
there exists an explicit **`33`-sheet** cover of `Q_3⁻¹(0) × Q_3⁻¹(0)` over `𝔽₂`, strictly beating
`cover(Q_3⁻¹(0), 𝔽₂)² = 6² = 36`! This rigorously seals the direct-sum rim: naive product
multiplicativity `cover(S × S) ≥ cover(S)²` FAILS on `Q_3⁻¹(0)`, confirming why our exponential
lower bound `L · (q² + 1)^{t - 1}` (using fractional base `q² + 1`, not `q² + q`) is the right law! -/
theorem hyperbolic_b3_prod_submultiplicative_wall_f2 :
    ∃ (W : Fin 33 → Submodule (ZMod 2)
        (((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) × ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)))),
      (∀ α, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 3 w.1 = 0 ∧ hyperbolicQ (ZMod 2) 3 w.2 = 0) ∧
      (∀ z₁ z₂ : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2),
        hyperbolicQ (ZMod 2) 3 z₁ = 0 → hyperbolicQ (ZMod 2) 3 z₂ = 0 →
        ∃ α : Fin 33, (z₁, z₂) ∈ W α) := by
  let W : Fin 33 → Submodule (ZMod 2)
      (((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) × ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))) :=
    fun α =>
      let pair := pg32SqCover33[α.1]'(by simp [pg32SqCover33])
      (pg32StarSub pair.1).prod (pg32StarSub pair.2)
  refine ⟨W, ?_, ?_⟩
  · intro α w hw; exact ⟨pg32StarSub_in_Q3 _ w.1 hw.1, pg32StarSub_in_Q3 _ w.2 hw.2⟩
  · intro z₁ z₂ hz₁ hz₂; let n₁ := encodeQ3Pt z₁; let n₂ := encodeQ3Pt z₂; have h1 : isQ3ZeroBool n₁ = true := by rw [isQ3ZeroBool_true_iff, decode_encode_Q3Pt]; exact hz₁
    have h2 : isQ3ZeroBool n₂ = true := by rw [isQ3ZeroBool_true_iff, decode_encode_Q3Pt]; exact hz₂
    have hne := pg32SqCover33_masks_hit n₁ n₂ h1 h2
    -- Extract a set bit `k` in `starMask1 n₁ &&& starMask2 n₂`!
    have hex_bit : ∃ k : ℕ, (starMask1 n₁ &&& starMask2 n₂).testBit k = true := by
      by_contra hall; push Not at hall; apply hne; apply Nat.eq_of_testBit_eq; intro k; have hk := hall k
      cases hb : (starMask1 n₁ &&& starMask2 n₂).testBit k
      · simp
      · exact absurd hb hk
    obtain ⟨k, hk⟩ := hex_bit; rw [Nat.testBit_and, Bool.and_eq_true] at hk; have hm1 := foldl_mask_bit _ _ 0 k hk.1; have hm2 := foldl_mask_bit _ _ 0 k hk.2
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hm1 hm2; obtain ⟨i₁, _, hi₁k, hfi₁⟩ := hm1; obtain ⟨i₂, _, hi₂k, hfi₂⟩ := hm2; have hi_eq : i₁ = i₂ := Fin.ext (hi₁k.trans hi₂k.symm); subst hi_eq; refine ⟨i₁, ?_, ?_⟩
    · rw [← decode_encode_Q3Pt z₁]; exact (memStarBool_true_iff _ n₁).mp hfi₁
    · rw [← decode_encode_Q3Pt z₂]; exact (memStarBool_true_iff _ n₂).mp hfi₂

end Section2FrontAC12

end RectAvoidAndHyperbolicGrowth.Proofs
