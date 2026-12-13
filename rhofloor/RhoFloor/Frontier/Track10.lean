module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Track 10 Frontier Formalization: Adaptive Bilinear Surjectivity at Sharp Width `b = m + 2r`

Self-contained, zero-`sorry`, zero-custom-`axiom`, zero-`native_decide` Lean 4 formalization
closing the Track 10 `⌈log_q m⌉` slack fence completely:

- **Section 0:** Nondegenerate bilinear pairings `NondegenPairing K E F`, exact annihilator
  dimension duality, finite- and infinite-field affine subspace avoidance lemmas.
- **Section 1:** Zero-target closure (`T = 0` at `b ≥ m + 2r`) over EVERY field `K`
  (infinite fields via `r`-step transverse span, finite fields `m ≤ 3` via greedy
  `0 ∈ L_k` / `0 ∉ L_k` avoidance, finite fields `m ≥ 4` via elementary `E^d` counting
  with `d = r + ⌊m/2⌋`).
- **Section 2 (`[ADVANCE 1]`):** Adaptive Schur-complement peeling induction proving
  **Adaptive Bilinear Surjectivity at Sharp Width `b ≥ m + 2r`** over every field `K`
  and all `m, r : ℕ`, specialized to matrix products `X * Yᵀ = T`, global affine systems
  with row-block rank `≤ r`, and `𝔽₂ → K` base change (including concrete `F4`).
- **Section 3 (`[ADVANCE 2]`):** Target-independent (fixed-`X`) surjectivity at
  `b ≥ m + 2r + ⌈log_q m⌉` (and exact `m ≤ q` threshold at `b ≥ m + 2r`).
- **Section 4 (`[WALL 1]` & `[WALL 2]`):**
  - `[WALL 1]` Sharpness wall at `b = m + 2r - 1` (rank `≤ m - 1`, missing `I_m`).
  - `[WALL 2]` Adaptive-vs-fixed-`X` separation wall for every finite field `𝔽_q` at
    `m = q + 1, r = 1, b = q + 3` (projective line `PG(1, q)` inside a 2-plane), plus
    the concrete `m = 3, r = 1, b = 5` witness over `𝔽₂`.
- **Section 5 (`[ADVANCE 3]`):** `2^{r+1}` encoding-density and Boolean-cube
  sheet-cover lower bound for nonempty binary affine sheets avoiding bilinear fibers
  over field extensions `K / 𝔽₂` (not claimed pointwise tight).
-/

@[expose] public section

namespace RhoFloor.Frontier.Track10

open scoped BigOperators
open Module Submodule

/-! ## Section 0: Nondegenerate Bilinear Pairings, Duality & Avoidance -/

/-- A nondegenerate bilinear pairing between two `K`-vector spaces `E` and `F`. -/
structure NondegenPairing (K : Type*) [Field K] (E F : Type*)
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] where
  B : E →ₗ[K] F →ₗ[K] K
  left_nondegen : ∀ x : E, (∀ y : F, B x y = 0) → x = 0
  right_nondegen : ∀ y : F, (∀ x : E, B x y = 0) → y = 0

namespace NondegenPairing

variable {K E F : Type*} [Field K]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

/-- Swap the two arguments of a nondegenerate bilinear pairing. -/
def flip (P : NondegenPairing K E F) : NondegenPairing K F E where
  B := P.B.flip
  left_nondegen := P.right_nondegen
  right_nondegen := P.left_nondegen

@[simp] lemma flip_B (P : NondegenPairing K E F) (y : F) (x : E) :
    P.flip.B y x = P.B x y := rfl

/-- Right annihilator `U⊥ = { y ∈ F | ∀ u ∈ U, B u y = 0 }`. -/
def rightAnn (P : NondegenPairing K E F) (U : Submodule K E) : Submodule K F where
  carrier := { y : F | ∀ u ∈ U, P.B u y = 0 }
  zero_mem' := fun u _ => by simp
  add_mem' := fun {y₁ y₂} hy₁ hy₂ u hu => by simp [hy₁ u hu, hy₂ u hu]
  smul_mem' := fun c {y} hy u hu => by simp [hy u hu]

/-- Left annihilator `V⊥ = { x ∈ E | ∀ v ∈ V, B x v = 0 }`. -/
def leftAnn (P : NondegenPairing K E F) (V : Submodule K F) : Submodule K E :=
  P.flip.rightAnn V

@[simp] lemma mem_rightAnn (P : NondegenPairing K E F) (U : Submodule K E) (y : F) :
    y ∈ P.rightAnn U ↔ ∀ u ∈ U, P.B u y = 0 := Iff.rfl

@[simp] lemma mem_leftAnn (P : NondegenPairing K E F) (V : Submodule K F) (x : E) :
    x ∈ P.leftAnn V ↔ ∀ v ∈ V, P.B x v = 0 := Iff.rfl

lemma ker_B (P : NondegenPairing K E F) : LinearMap.ker P.B = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  exact P.left_nondegen x (fun y => by simpa using LinearMap.congr_fun hx y)

lemma ker_B_flip (P : NondegenPairing K E F) : LinearMap.ker P.B.flip = ⊥ :=
  P.flip.ker_B

lemma finrank_eq [FiniteDimensional K E] [FiniteDimensional K F]
    (P : NondegenPairing K E F) :
    finrank K E = finrank K F := by
  have h1 : finrank K E ≤ finrank K F := by
    have hinj : Function.Injective P.B := LinearMap.ker_eq_bot.mp P.ker_B
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_linearMap, Module.finrank_self] using hle
  have h2 : finrank K F ≤ finrank K E := by
    have hinj : Function.Injective P.B.flip := LinearMap.ker_eq_bot.mp P.ker_B_flip
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_linearMap, Module.finrank_self] using hle
  exact le_antisymm h1 h2

lemma surjective_B_flip [FiniteDimensional K E] [FiniteDimensional K F]
    (P : NondegenPairing K E F) :
    Function.Surjective P.B.flip := by
  have hinj : Function.Injective P.B.flip := LinearMap.ker_eq_bot.mp P.ker_B_flip
  have hdim : finrank K F = finrank K (E →ₗ[K] K) := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one, P.finrank_eq]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj

lemma surjective_B [FiniteDimensional K E] [FiniteDimensional K F]
    (P : NondegenPairing K E F) :
    Function.Surjective P.B :=
  P.flip.surjective_B_flip

/-- Restriction map `F →ₗ[K] (U →ₗ[K] K)` induced by `B`. -/
def restrictRight (P : NondegenPairing K E F) (U : Submodule K E) :
    F →ₗ[K] (U →ₗ[K] K) where
  toFun y := (P.B.flip y).comp U.subtype
  map_add' y₁ y₂ := by ext u; simp
  map_smul' c y := by ext u; simp

lemma ker_restrictRight (P : NondegenPairing K E F) (U : Submodule K E) :
    LinearMap.ker (P.restrictRight U) = P.rightAnn U := by
  ext y
  simp only [LinearMap.mem_ker, mem_rightAnn]
  constructor
  · intro hy u hu
    simpa [restrictRight] using LinearMap.congr_fun hy ⟨u, hu⟩
  · intro hy
    ext ⟨u, hu⟩
    simpa [restrictRight] using hy u hu

lemma surjective_restrictRight [FiniteDimensional K E] [FiniteDimensional K F]
    (P : NondegenPairing K E F) (U : Submodule K E) :
    Function.Surjective (P.restrictRight U) := by
  intro φ
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective U.subtype (Submodule.ker_subtype U)
  obtain ⟨y, hy⟩ := P.surjective_B_flip (φ.comp r)
  refine ⟨y, ?_⟩
  ext u
  change P.B u.1 y = φ u
  have h1 : P.B.flip y u.1 = (φ.comp r) u.1 := LinearMap.congr_fun hy u.1
  have h2 : r u.1 = u := LinearMap.congr_fun hr u
  simpa [h2] using h1

lemma finrank_add_finrank_rightAnn [FiniteDimensional K E] [FiniteDimensional K F]
    (P : NondegenPairing K E F) (U : Submodule K E) :
    finrank K U + finrank K (P.rightAnn U) = finrank K F := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (P.restrictRight U)
  rw [LinearMap.range_eq_top.mpr (P.surjective_restrictRight U), finrank_top,
    P.ker_restrictRight, Module.finrank_linearMap, Module.finrank_self, mul_one] at hrn
  exact hrn

lemma finrank_add_finrank_leftAnn [FiniteDimensional K E] [FiniteDimensional K F]
    (P : NondegenPairing K E F) (V : Submodule K F) :
    finrank K V + finrank K (P.leftAnn V) = finrank K E :=
  P.flip.finrank_add_finrank_rightAnn V

lemma leftAnn_rightAnn [FiniteDimensional K E] [FiniteDimensional K F]
    (P : NondegenPairing K E F) (U : Submodule K E) :
    P.leftAnn (P.rightAnn U) = U := by
  have hle : U ≤ P.leftAnn (P.rightAnn U) := fun u hu y hy => hy u hu
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have h1 := P.finrank_add_finrank_rightAnn U
  have h2 := P.finrank_add_finrank_leftAnn (P.rightAnn U)
  have h3 := P.finrank_eq
  omega

lemma rightAnn_leftAnn [FiniteDimensional K E] [FiniteDimensional K F]
    (P : NondegenPairing K E F) (V : Submodule K F) :
    P.rightAnn (P.leftAnn V) = V :=
  P.flip.leftAnn_rightAnn V

lemma rightAnn_sup (P : NondegenPairing K E F) (U₁ U₂ : Submodule K E) :
    P.rightAnn (U₁ ⊔ U₂) = P.rightAnn U₁ ⊓ P.rightAnn U₂ := by
  ext y
  simp only [mem_rightAnn, Submodule.mem_inf]
  constructor
  · intro hy
    exact ⟨fun u hu => hy u (Submodule.mem_sup_left hu),
           fun u hu => hy u (Submodule.mem_sup_right hu)⟩
  · rintro ⟨h1, h2⟩ u hu
    rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rw [map_add, LinearMap.add_apply, h1 u₁ hu₁, h2 u₂ hu₂, add_zero]

lemma leftAnn_sup (P : NondegenPairing K E F) (V₁ V₂ : Submodule K F) :
    P.leftAnn (V₁ ⊔ V₂) = P.leftAnn V₁ ⊓ P.leftAnn V₂ :=
  P.flip.rightAnn_sup V₁ V₂

lemma exists_rightAnn_eq_one_of_notMem [FiniteDimensional K E] [FiniteDimensional K F]
    (P : NondegenPairing K E F) (U : Submodule K E) {x : E} (hx : x ∉ U) :
    ∃ y ∈ P.rightAnn U, P.B x y = 1 := by
  have hx' : x ∉ P.leftAnn (P.rightAnn U) := by rwa [P.leftAnn_rightAnn]
  rw [mem_leftAnn] at hx'
  push Not at hx'
  obtain ⟨y₀, hy₀, hne⟩ := hx'
  refine ⟨(P.B x y₀)⁻¹ • y₀, (P.rightAnn U).smul_mem _ hy₀, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne]

lemma exists_leftAnn_eq_one_of_notMem [FiniteDimensional K E] [FiniteDimensional K F]
    (P : NondegenPairing K E F) (V : Submodule K F) {y : F} (hy : y ∉ V) :
    ∃ x ∈ P.leftAnn V, P.B x y = 1 :=
  P.flip.exists_rightAnn_eq_one_of_notMem V hy

lemma sup_rightAnn_eq_top_of_inf_leftAnn_eq_bot [FiniteDimensional K E] [FiniteDimensional K F]
    (P : NondegenPairing K E F) (W : Submodule K E) (V : Submodule K F)
    (hinf : W ⊓ P.leftAnn V = ⊥) :
    P.rightAnn W ⊔ V = ⊤ := by
  have hl : P.leftAnn (P.rightAnn W ⊔ V) = ⊥ := by
    rw [P.leftAnn_sup, P.leftAnn_rightAnn, hinf]
  have hdim := P.finrank_add_finrank_leftAnn (P.rightAnn W ⊔ V)
  rw [hl, finrank_bot, add_zero, P.finrank_eq] at hdim
  exact Submodule.eq_top_of_finrank_eq hdim

end NondegenPairing

/-! ### Finite & Infinite Field Subspace Avoidance Helpers -/

section Avoidance

/-- Over an infinite field `K`, a vector space is not covered by finitely many proper subspaces. -/
lemma exists_notMem_finset_submodule_of_infinite
    {K V : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    (S : Finset (Submodule K V)) (hS : ∀ W ∈ S, W ≠ ⊤) :
    ∃ v : V, ∀ W ∈ S, v ∉ W := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert W S hW ih =>
    have hS' : ∀ U ∈ S, U ≠ ⊤ := fun U hU => hS U (Finset.mem_insert_of_mem hU)
    obtain ⟨x, hx⟩ := ih hS'
    by_cases hxW : x ∈ W
    · have hWne : W ≠ ⊤ := hS W (Finset.mem_insert_self W S)
      have hy_ex : ∃ y : V, y ∉ W := by
        by_contra hall; push Not at hall
        exact hWne (Submodule.eq_top_iff'.mpr hall)
      obtain ⟨y, hy⟩ := hy_ex
      -- For each `U ∈ S`, at most one `t : K` satisfies `y + t • x ∈ U`.
      have huniq : ∀ U ∈ S, ∀ t₁ t₂ : K, y + t₁ • x ∈ U → y + t₂ • x ∈ U → t₁ = t₂ := by
        intro U hU t₁ t₂ h1 h2
        by_contra hne
        have hsub : (t₁ - t₂) • x ∈ U := by
          have : (y + t₁ • x) - (y + t₂ • x) ∈ U := U.sub_mem h1 h2
          rwa [show (y + t₁ • x) - (y + t₂ • x) = (t₁ - t₂) • x by module] at this
        have hxU : x ∈ U := by
          have := U.smul_mem (t₁ - t₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        exact hx U hU hxU
      let bad : Finset K := S.biUnion fun U =>
        if h : ∃ t : K, y + t • x ∈ U then {h.choose} else ∅
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
      refine ⟨y + t • x, ?_⟩
      intro U hU
      rcases Finset.mem_insert.mp hU with rfl | hUS
      · intro hmem
        have : y ∈ U := by
          have := U.sub_mem hmem (U.smul_mem t hxW)
          rwa [add_sub_cancel_right] at this
        exact hy this
      · intro hmem
        have hex : ∃ t₀ : K, y + t₀ • x ∈ U := ⟨t, hmem⟩
        have heq : t = hex.choose := huniq U hUS t hex.choose hmem hex.choose_spec
        apply ht
        rw [Finset.mem_biUnion]
        refine ⟨U, hUS, ?_⟩
        simp [hex, heq]
    · refine ⟨x, ?_⟩
      intro U hU
      rcases Finset.mem_insert.mp hU with rfl | hUS
      · exact hxW
      · exact hx U hUS

/-- Over an infinite field `K`, an affine subspace `u + U` is not covered by finitely many
subspaces `N j` each of strictly smaller dimension than `U`. -/
lemma exists_mem_affine_notMem_submodules_of_infinite
    {K E ι : Type*} [Field K] [Infinite K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Fintype ι]
    (u : E) (U : Submodule K E) (N : ι → Submodule K E)
    (hdim : ∀ j : ι, finrank K (N j) < finrank K U) :
    ∃ x : E, x - u ∈ U ∧ ∀ j : ι, x ∉ N j := by
  classical
  -- Pull each `N j` back to `U`; since `dim (N j) < dim U`, each pullback is proper in `U`.
  let S : Finset (Submodule K U) := Finset.univ.image fun j => (N j).comap U.subtype
  have hS : ∀ W ∈ S, W ≠ ⊤ := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨j, _, rfl⟩
    intro htop
    have hle : U ≤ N j := by
      intro w hw
      have : (⟨w, hw⟩ : U) ∈ (N j).comap U.subtype := by rw [htop]; trivial
      exact this
    have := Submodule.finrank_mono hle
    exact absurd this (not_le_of_gt (hdim j))
  obtain ⟨w, hw⟩ := exists_notMem_finset_submodule_of_infinite S hS
  have hwN : ∀ j : ι, w.1 ∉ N j := by
    intro j hj
    exact hw ((N j).comap U.subtype) (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hj
  -- On the affine line `u + t • w.1`, each `N j` contains at most one `t : K`.
  have huniq : ∀ j : ι, ∀ t₁ t₂ : K, u + t₁ • w.1 ∈ N j → u + t₂ • w.1 ∈ N j → t₁ = t₂ := by
    intro j t₁ t₂ h1 h2
    by_contra hne
    have hsub : (t₁ - t₂) • w.1 ∈ N j := by
      have := (N j).sub_mem h1 h2
      rwa [show (u + t₁ • w.1) - (u + t₂ • w.1) = (t₁ - t₂) • w.1 by module] at this
    have hwj : w.1 ∈ N j := by
      have := (N j).smul_mem (t₁ - t₂)⁻¹ hsub
      rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
    exact hwN j hwj
  let bad : Finset K := Finset.univ.biUnion fun j : ι =>
    if h : ∃ t : K, u + t • w.1 ∈ N j then {h.choose} else ∅
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨u + t • w.1, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact U.smul_mem t w.2
  · intro j hj
    have hex : ∃ t₀ : K, u + t₀ • w.1 ∈ N j := ⟨t, hj⟩
    have heq : t = hex.choose := huniq j t hex.choose hj hex.choose_spec
    apply ht
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_univ j, by simp [hex, heq]⟩

/-- Cardinality of a submodule over a finite field `K`. -/
lemma card_submodule_eq_pow_finrank
    {K E : Type*} [Field K] [Fintype K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Fintype E] (U : Submodule K E) [DecidablePred (· ∈ U)] :
    (Finset.univ.filter (· ∈ U)).card = (Fintype.card K) ^ (finrank K U) := by
  have h1 : (Finset.univ.filter (· ∈ U)).card = Fintype.card U :=
    (Fintype.card_subtype (· ∈ U)).symm
  rw [h1]
  have h2 := Module.card_eq_pow_finrank (K := K) (V := U)
  simpa [Nat.card_eq_fintype_card] using h2

/-- Cardinality of an affine translate `u + U` over a finite field `K`. -/
lemma card_affine_eq_pow_finrank
    {K E : Type*} [Field K] [Fintype K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Fintype E] (u : E) (U : Submodule K E)
    [DecidablePred fun x : E => x - u ∈ U] :
    (Finset.univ.filter fun x : E => x - u ∈ U).card = (Fintype.card K) ^ (finrank K U) := by
  classical
  have hset : (Finset.univ.filter fun x : E => x - u ∈ U) =
      (Finset.univ.filter (· ∈ U)).image (fun w => u + w) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx; exact ⟨x - u, hx, add_sub_cancel u x⟩
    · rintro ⟨w, hw, rfl⟩; simpa using hw
  rw [hset, Finset.card_image_of_injective _ (add_right_injective u)]
  exact card_submodule_eq_pow_finrank U

/-- Over a finite field `K`, if `∑_j |N_j| < |u + U|`, then `u + U` contains a point avoiding
every `N_j`. -/
lemma exists_mem_affine_notMem_submodules_of_card_lt
    {K E ι : Type*} [Field K] [Fintype K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Fintype E] [Fintype ι]
    (u : E) (U : Submodule K E) (N : ι → Submodule K E)
    (hlt : ∑ j : ι, (Fintype.card K) ^ (finrank K (N j)) < (Fintype.card K) ^ (finrank K U)) :
    ∃ x : E, x - u ∈ U ∧ ∀ j : ι, x ∉ N j := by
  classical
  let L : Finset E := Finset.univ.filter fun x => x - u ∈ U
  let B : Finset E := Finset.univ.biUnion fun j : ι => Finset.univ.filter (· ∈ N j)
  have hL : L.card = (Fintype.card K) ^ (finrank K U) := card_affine_eq_pow_finrank u U
  have hB : B.card ≤ ∑ j : ι, (Fintype.card K) ^ (finrank K (N j)) := by
    calc B.card ≤ ∑ j : ι, (Finset.univ.filter (· ∈ N j)).card := Finset.card_biUnion_le
      _ = ∑ j : ι, (Fintype.card K) ^ (finrank K (N j)) := by
          refine Finset.sum_congr rfl fun j _ => card_submodule_eq_pow_finrank (N j)
  have hlt' : B.card < L.card := lt_of_le_of_lt hB (hL ▸ hlt)
  have hne : (L \ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : L ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hlt')
  obtain ⟨x, hx⟩ := hne
  rw [Finset.mem_sdiff] at hx
  refine ⟨x, (Finset.mem_filter.mp hx.1).2, ?_⟩
  intro j hj
  apply hx.2
  rw [Finset.mem_biUnion]
  exact ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hj⟩⟩

/-- Elementary arithmetic: for all `k : ℕ` and `q ≥ 2`, `k < q ^ k`. -/
lemma lt_pow_self_of_two_le {q : ℕ} (hq : 2 ≤ q) : ∀ k : ℕ, k < q ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := lt_pow_self_of_two_le hq k
    have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
    calc k + 1 < q ^ k + q ^ k := by omega
      _ = 2 * q ^ k := by ring
      _ ≤ q * q ^ k := Nat.mul_le_mul_right _ hq
      _ = q ^ (k + 1) := by rw [pow_succ']

/-- Unified affine avoidance over ANY field `K` (finite or infinite) whenever
`#ι + r ≤ dim U` and every `dim (N j) ≤ r` (with `#ι ≥ 1` or `dim U > r`). -/
lemma exists_mem_affine_notMem_submodules
    {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Fintype ι]
    {r : ℕ} (u : E) (U : Submodule K E) (N : ι → Submodule K E)
    (hU : Fintype.card ι + r ≤ finrank K U)
    (hN : ∀ j : ι, finrank K (N j) ≤ r) :
    ∃ x : E, x - u ∈ U ∧ ∀ j : ι, x ∉ N j := by
  by_cases hcard0 : Fintype.card ι = 0
  · refine ⟨u, by simp, fun j => ?_⟩
    exact absurd (Fintype.card_pos_iff.mpr ⟨j⟩) (by omega)
  · by_cases hfin : Finite K
    · have : Fintype K := Fintype.ofFinite K
      let bE := Module.finBasis K E
      have : Fintype E := Fintype.ofEquiv (Fin (finrank K E) → K) bE.equivFun.symm
      have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
      apply exists_mem_affine_notMem_submodules_of_card_lt u U N
      have hsum : ∑ j : ι, (Fintype.card K) ^ (finrank K (N j)) ≤
          Fintype.card ι * (Fintype.card K) ^ r := by
        calc ∑ j : ι, (Fintype.card K) ^ (finrank K (N j))
            ≤ ∑ _j : ι, (Fintype.card K) ^ r :=
              Finset.sum_le_sum fun j _ => Nat.pow_le_pow_right (by omega) (hN j)
          _ = Fintype.card ι * (Fintype.card K) ^ r := by simp
      have hlt_k : Fintype.card ι < (Fintype.card K) ^ (Fintype.card ι) :=
        lt_pow_self_of_two_le hq (Fintype.card ι)
      have hpow_pos : 0 < (Fintype.card K) ^ r := Nat.pos_of_ne_zero (by positivity)
      calc ∑ j : ι, (Fintype.card K) ^ (finrank K (N j))
          ≤ Fintype.card ι * (Fintype.card K) ^ r := hsum
        _ < (Fintype.card K) ^ (Fintype.card ι) * (Fintype.card K) ^ r :=
            Nat.mul_lt_mul_of_pos_right hlt_k hpow_pos
        _ = (Fintype.card K) ^ (Fintype.card ι + r) := (pow_add _ _ _).symm
        _ ≤ (Fintype.card K) ^ (finrank K U) := Nat.pow_le_pow_right (by omega) hU
    · have : Infinite K := not_finite_iff_infinite.mp hfin
      apply exists_mem_affine_notMem_submodules_of_infinite u U N
      intro j
      have := hN j
      omega

end Avoidance

/-! ## Section 1: Zero-Target Closure (`T = 0` at `b ≥ m + 2r` Over Every Field `K`) -/

section ZeroTarget

variable {K E F : Type*} [Field K]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
  [FiniteDimensional K E] [FiniteDimensional K F]

omit [FiniteDimensional K E] [FiniteDimensional K F] in
/-- Sufficient condition for solving `T = 0`: a subspace `W ≤ E` meeting every `u_i + U_i`
whose right annihilator `W⊥ ≤ F` meets every `v_j + V_j`. -/
lemma solve_zero_of_subspace
    (P : NondegenPairing K E F) {m : ℕ}
    (u : Fin m → E) (U : Fin m → Submodule K E)
    (v : Fin m → F) (V : Fin m → Submodule K F)
    (W : Submodule K E)
    (hL : ∀ i : Fin m, u i ∈ W ⊔ U i)
    (hR : ∀ j : Fin m, v j ∈ P.rightAnn W ⊔ V j) :
    ∃ (x : Fin m → E) (y : Fin m → F),
      (∀ i, x i - u i ∈ U i) ∧ (∀ j, y j - v j ∈ V j) ∧ (∀ i j, P.B (x i) (y j) = 0) := by
  have hx_ex : ∀ i : Fin m, ∃ x : E, x ∈ W ∧ x - u i ∈ U i := by
    intro i
    rcases Submodule.mem_sup.mp (hL i) with ⟨w, hw, u', hu', hwu⟩
    refine ⟨w, hw, ?_⟩
    have : w - u i = -u' := by
      calc w - u i = w - (w + u') := by rw [hwu]
        _ = -u' := by abel
    rw [this]
    exact (U i).neg_mem hu'
  have hy_ex : ∀ j : Fin m, ∃ y : F, y ∈ P.rightAnn W ∧ y - v j ∈ V j := by
    intro j
    rcases Submodule.mem_sup.mp (hR j) with ⟨z, hz, v', hv', hzv⟩
    refine ⟨z, hz, ?_⟩
    have : z - v j = -v' := by
      calc z - v j = z - (z + v') := by rw [hzv]
        _ = -v' := by abel
    rw [this]
    exact (V j).neg_mem hv'
  choose x hxW hxU using hx_ex
  choose y hyW hyV using hy_ex
  exact ⟨x, y, hxU, hyV, fun i j => hyW j (x i) (hxW i)⟩

/-- Subcase 1.1: Zero-target closure over any INFINITE field `K` at `b ≥ m + 2r`. -/
lemma adaptive_bilinear_surjective_zero_infinite [Infinite K]
    (P : NondegenPairing K E F) {m r b : ℕ}
    (hE : finrank K E = b) (hb : m + 2 * r ≤ b)
    (u : Fin m → E) (U : Fin m → Submodule K E) (hU : ∀ i, b - r ≤ finrank K (U i))
    (v : Fin m → F) (V : Fin m → Submodule K F) (hV : ∀ j, b - r ≤ finrank K (V j)) :
    ∃ (x : Fin m → E) (y : Fin m → F),
      (∀ i, x i - u i ∈ U i) ∧ (∀ j, y j - v j ∈ V j) ∧ (∀ i j, P.B (x i) (y j) = 0) := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun j => j.elim0, fun i => i.elim0⟩
  -- Inductively construct `W_t` (`0 ≤ t ≤ r`) with `dim W_t ≤ t`, `W_t ⊓ N_j = ⊥`,
  -- and `min b (dim U_i + t) ≤ dim (U_i ⊔ W_t)`.
  have hstep : ∀ t : ℕ, t ≤ r → ∃ W : Submodule K E,
      finrank K W ≤ t ∧
      (∀ j : Fin m, W ⊓ P.leftAnn (V j) = ⊥) ∧
      (∀ i : Fin m, min b (finrank K (U i) + t) ≤ finrank K ↥(U i ⊔ W)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨⊥, by simp, fun j => by simp, fun i => ?_⟩
      rw [sup_bot_eq, add_zero]
      exact min_le_right _ _
    | succ t ih =>
      intro ht
      obtain ⟨W, hWdim, hWinf, hWsup⟩ := ih (Nat.le_of_succ_le ht)
      let S₁ : Finset (Submodule K E) := Finset.univ.image fun j : Fin m => W ⊔ P.leftAnn (V j)
      let S₂ : Finset (Submodule K E) :=
        (Finset.univ.image fun i : Fin m => U i ⊔ W).filter (· ≠ ⊤)
      have hS : ∀ Z ∈ S₁ ∪ S₂, Z ≠ ⊤ := by
        intro Z hZ
        rcases Finset.mem_union.mp hZ with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
          intro htop
          have hNj : finrank K (P.leftAnn (V j)) ≤ r := by
            have := P.finrank_add_finrank_leftAnn (V j)
            have := hV j
            omega
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (P.leftAnn (V j))
          rw [htop, finrank_top, hE] at hsup
          omega
        · exact (Finset.mem_filter.mp h2).2
      obtain ⟨w, hw⟩ := exists_notMem_finset_submodule_of_infinite (S₁ ∪ S₂) hS
      let W' : Submodule K E := W ⊔ Submodule.span K {w}
      refine ⟨W', ?_, ?_, ?_⟩
      · change finrank K ↥(W ⊔ Submodule.span K {w}) ≤ t + 1
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span K {w})
        have h2 : finrank K ↥(Submodule.span K ({w} : Set E)) ≤ 1 := by
          simpa using finrank_span_le_card (R := K) ({w} : Set E)
        omega
      · intro j
        rw [Submodule.eq_bot_iff]
        intro z hz
        rcases hz with ⟨hzW', hzN⟩
        rcases Submodule.mem_sup.mp hzW' with ⟨w₀, hw₀, s, hs, rfl⟩
        rcases Submodule.mem_span_singleton.mp hs with ⟨c, rfl⟩
        by_cases hc : c = 0
        · subst hc
          simp only [zero_smul, add_zero] at hzN ⊢
          have : w₀ ∈ W ⊓ P.leftAnn (V j) := ⟨hw₀, hzN⟩
          rwa [hWinf j, Submodule.mem_bot] at this
        · exfalso
          have hwmem : w ∈ W ⊔ P.leftAnn (V j) := by
            have hcw : c • w ∈ W ⊔ P.leftAnn (V j) := by
              have h1 : w₀ + c • w ∈ W ⊔ P.leftAnn (V j) := Submodule.mem_sup_right hzN
              have h2 : w₀ ∈ W ⊔ P.leftAnn (V j) := Submodule.mem_sup_left hw₀
              have := (W ⊔ P.leftAnn (V j)).sub_mem h1 h2
              rwa [add_sub_cancel_left] at this
            have := (W ⊔ P.leftAnn (V j)).smul_mem c⁻¹ hcw
            rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
          exact hw (W ⊔ P.leftAnn (V j))
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) hwmem
      · intro i
        by_cases htop : U i ⊔ W = ⊤
        · have htop' : U i ⊔ W' = ⊤ :=
            eq_top_iff.mpr (htop ▸ sup_le_sup_left le_sup_left (U i))
          rw [htop', finrank_top, hE]
          exact min_le_left _ _
        · have hw_not : w ∉ U i ⊔ W := by
            apply hw (U i ⊔ W)
            apply Finset.mem_union_right
            exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), htop⟩
          have hstrict : U i ⊔ W < U i ⊔ W' := by
            refine lt_of_le_of_ne (sup_le_sup_left le_sup_left _) ?_
            intro heq
            apply hw_not
            rw [heq]
            exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
          have hlt := Submodule.finrank_lt_finrank_of_lt hstrict
          have hprev := hWsup i
          have hltb : finrank K ↥(U i ⊔ W) < b := by
            rw [← hE]
            exact Submodule.finrank_lt htop
          omega
  obtain ⟨W, _, hWinf, hWsup⟩ := hstep r le_rfl
  apply solve_zero_of_subspace P u U v V W
  · intro i
    have h1 := hWsup i
    have h2 := hU i
    have hdim_top : finrank K ↥(W ⊔ U i) = finrank K E := by
      rw [sup_comm]
      have hle : finrank K ↥(U i ⊔ W) ≤ finrank K E := Submodule.finrank_le _
      omega
    rw [Submodule.eq_top_of_finrank_eq hdim_top]
    trivial
  · intro j
    rw [P.sup_rightAnn_eq_top_of_inf_leftAnn_eq_bot W (V j) (hWinf j)]
    trivial

/-- Subcase 1.2: Zero-target closure over any FINITE field `K` with `m ≤ 3` at `b ≥ m + 2r`. -/
lemma adaptive_bilinear_surjective_zero_small [Fintype K] [Fintype E]
    (P : NondegenPairing K E F) {m r b : ℕ}
    (hm3 : m ≤ 3) (hE : finrank K E = b) (hb : m + 2 * r ≤ b)
    (u : Fin m → E) (U : Fin m → Submodule K E) (hU : ∀ i, b - r ≤ finrank K (U i))
    (v : Fin m → F) (V : Fin m → Submodule K F) (hV : ∀ j, b - r ≤ finrank K (V j)) :
    ∃ (x : Fin m → E) (y : Fin m → F),
      (∀ i, x i - u i ∈ U i) ∧ (∀ j, y j - v j ∈ V j) ∧ (∀ i j, P.B (x i) (y j) = 0) := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  -- Build `x_0, ..., x_{k-1}` inductively with `W_k = span {x_0, ..., x_{k-1}}` disjoint from `N_j`.
  have hbuild : ∀ (k : ℕ) (hk : k ≤ m), ∃ (xs : Fin k → E),
      (∀ t : Fin k, xs t - u ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩ ∈ U ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩) ∧
      (∀ j : Fin m, Submodule.span K (Set.range xs) ⊓ P.leftAnn (V j) = ⊥) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun t => t.elim0, fun j => ?_⟩
      have : Set.range (Fin.elim0 : Fin 0 → E) = ∅ := Set.range_eq_empty _
      simp [this]
    | succ k ih =>
      intro hk
      obtain ⟨xs, hxsU, hxsInf⟩ := ih (Nat.le_of_succ_le hk)
      let W : Submodule K E := Submodule.span K (Set.range xs)
      have hWdim : finrank K W ≤ k := by
        change finrank K ↥(Submodule.span K (Set.range xs)) ≤ k
        have h1 := finrank_span_le_card (R := K) (Set.range xs)
        have h2 : (Set.range xs).toFinset.card ≤ k := by
          simpa using (Finset.card_image_le (f := xs) (s := Finset.univ))
        have h3 : Fintype.card (Set.range xs) = (Set.range xs).toFinset.card :=
          (Set.toFinset_card (Set.range xs)).symm
        omega
      let kIdx : Fin m := ⟨k, hk⟩
      -- Choose `xk ∈ u kIdx + U kIdx` with `(W ⊔ span {xk}) ⊓ N j = ⊥` for all `j`.
      have hxk_ex : ∃ xk : E, xk - u kIdx ∈ U kIdx ∧
          ∀ j : Fin m, (W ⊔ Submodule.span K {xk}) ⊓ P.leftAnn (V j) = ⊥ := by
        by_cases h0 : (0 : E) - u kIdx ∈ U kIdx
        · refine ⟨0, h0, fun j => ?_⟩
          simp only [Submodule.span_zero_singleton, sup_bot_eq]
          exact hxsInf j
        · -- `0 ∉ u kIdx + U kIdx`, so every subspace `S j = W ⊔ N j` intersects `u kIdx + U kIdx`
          -- in at most `q ^ (r + k - 1)` points (strictly smaller than `|S j|`)!
          let L : Finset E := Finset.univ.filter fun x => x - u kIdx ∈ U kIdx
          let B : Finset E := Finset.univ.biUnion fun j : Fin m =>
            L.filter fun x => x ∈ W ⊔ P.leftAnn (V j)
          have hLcard : L.card = (Fintype.card K) ^ (finrank K (U kIdx)) :=
            card_affine_eq_pow_finrank (u kIdx) (U kIdx)
          have hBterm : ∀ j : Fin m,
              (L.filter fun x => x ∈ W ⊔ P.leftAnn (V j)).card ≤
                (Fintype.card K) ^ (r + m - 2) := by
            intro j
            let S : Submodule K E := W ⊔ P.leftAnn (V j)
            by_cases hemp : (L.filter fun x => x ∈ S).Nonempty
            · obtain ⟨z, hz⟩ := hemp
              rw [Finset.mem_filter] at hz
              have hzL : z - u kIdx ∈ U kIdx := (Finset.mem_filter.mp hz.1).2
              have hzS : z ∈ S := hz.2
              -- `z ∉ U kIdx`, because otherwise `0 - u kIdx ∈ U kIdx`!
              have hz_notU : z ∉ U kIdx := by
                intro hzU
                have := (U kIdx).sub_mem hzL hzU
                rw [show (z - u kIdx) - z = 0 - u kIdx by abel] at this
                exact h0 this
              -- `L ∩ S = z + (S ∩ U kIdx)`.
              have hset_eq : (L.filter fun x => x ∈ S) =
                  (Finset.univ.filter fun w => w ∈ S ⊓ U kIdx).image (fun w => z + w) := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Submodule.mem_inf, L]
                constructor
                · rintro ⟨hxU, hxS⟩
                  refine ⟨x - z, ⟨S.sub_mem hxS hzS, ?_⟩, add_sub_cancel z x⟩
                  have := (U kIdx).sub_mem hxU hzL
                  rwa [show (x - u kIdx) - (z - u kIdx) = x - z by abel] at this
                · rintro ⟨w, ⟨hwS, hwU⟩, rfl⟩
                  refine ⟨?_, S.add_mem hzS hwS⟩
                  have := (U kIdx).add_mem hzL hwU
                  rwa [show (z - u kIdx) + w = (z + w) - u kIdx by abel] at this
              rw [hset_eq, Finset.card_image_of_injective _ (add_right_injective z),
                card_submodule_eq_pow_finrank]
              -- Since `z ∈ S` and `z ∉ U kIdx`, `S ⊓ U kIdx < S`, so `dim (S ⊓ U kIdx) < dim S`.
              have hstrict : S ⊓ U kIdx < S := by
                refine lt_of_le_of_ne inf_le_left ?_
                intro heq
                have : z ∈ S ⊓ U kIdx := heq.symm ▸ hzS
                exact hz_notU this.2
              have hlt_dim : finrank K ↥(S ⊓ U kIdx) < finrank K S :=
                Submodule.finrank_lt_finrank_of_lt hstrict
              have hNj : finrank K (P.leftAnn (V j)) ≤ r := by
                have := P.finrank_add_finrank_leftAnn (V j)
                have := hV j
                omega
              have hSdim : finrank K S ≤ r + k := by
                change finrank K ↥(W ⊔ P.leftAnn (V j)) ≤ r + k
                have := Submodule.finrank_sup_add_finrank_inf_eq W (P.leftAnn (V j))
                omega
              have hdim_le : finrank K ↥(S ⊓ U kIdx) ≤ r + m - 2 := by omega
              exact Nat.pow_le_pow_right (by omega) hdim_le
            · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]
              exact Nat.zero_le _
          have hBcard : B.card < L.card := by
            have hle1 : B.card ≤ m * (Fintype.card K) ^ (r + m - 2) := by
              calc B.card ≤ ∑ j : Fin m, (L.filter fun x => x ∈ W ⊔ P.leftAnn (V j)).card :=
                    Finset.card_biUnion_le
                _ ≤ ∑ _j : Fin m, (Fintype.card K) ^ (r + m - 2) :=
                    Finset.sum_le_sum fun j _ => hBterm j
                _ = m * (Fintype.card K) ^ (r + m - 2) := by simp
            -- Wait: if `r + m < 2`, then `r = 0` and `m = 1`, in which case `U kIdx = ⊤`,
            -- contradicting `h0 : 0 - u kIdx ∉ U kIdx`!
            have hrm2 : 2 ≤ r + m := by
              by_contra hlt2
              have hr0 : r = 0 := by omega
              have htop : U kIdx = ⊤ := by
                apply Submodule.eq_top_of_finrank_eq
                have := hU kIdx
                have := Submodule.finrank_le (U kIdx)
                omega
              exact h0 (htop ▸ Submodule.mem_top)
            have hq2 : m < (Fintype.card K) ^ 2 := by
              have : 4 ≤ (Fintype.card K) ^ 2 := by nlinarith
              omega
            have hpow_pos : 0 < (Fintype.card K) ^ (r + m - 2) :=
              Nat.pos_of_ne_zero (by positivity)
            have hUdim : m + r ≤ finrank K (U kIdx) := by
              have := hU kIdx; omega
            rw [hLcard]
            calc B.card ≤ m * (Fintype.card K) ^ (r + m - 2) := hle1
              _ < (Fintype.card K) ^ 2 * (Fintype.card K) ^ (r + m - 2) :=
                  Nat.mul_lt_mul_of_pos_right hq2 hpow_pos
              _ = (Fintype.card K) ^ (2 + (r + m - 2)) := (pow_add _ _ _).symm
              _ = (Fintype.card K) ^ (m + r) := by congr 1; omega
              _ ≤ (Fintype.card K) ^ (finrank K (U kIdx)) := Nat.pow_le_pow_right (by omega) hUdim
          have hne : (L \ B).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            exact absurd (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp))
              (not_le_of_gt hBcard)
          obtain ⟨xk, hxk⟩ := hne
          rw [Finset.mem_sdiff] at hxk
          have hxkU : xk - u kIdx ∈ U kIdx := (Finset.mem_filter.mp hxk.1).2
          have hxkNotS : ∀ j : Fin m, xk ∉ W ⊔ P.leftAnn (V j) := by
            intro j hj
            apply hxk.2
            rw [Finset.mem_biUnion]
            exact ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hxk.1, hj⟩⟩
          refine ⟨xk, hxkU, fun j => ?_⟩
          rw [Submodule.eq_bot_iff]
          intro z hz
          rcases hz with ⟨hzW', hzN⟩
          rcases Submodule.mem_sup.mp hzW' with ⟨w₀, hw₀, s, hs, rfl⟩
          rcases Submodule.mem_span_singleton.mp hs with ⟨c, rfl⟩
          by_cases hc : c = 0
          · subst hc
            simp only [zero_smul, add_zero] at hzN ⊢
            have : w₀ ∈ W ⊓ P.leftAnn (V j) := ⟨hw₀, hzN⟩
            rwa [hxsInf j, Submodule.mem_bot] at this
          · exfalso
            have hxmem : xk ∈ W ⊔ P.leftAnn (V j) := by
              have h1 : w₀ + c • xk ∈ W ⊔ P.leftAnn (V j) := Submodule.mem_sup_right hzN
              have h2 : w₀ ∈ W ⊔ P.leftAnn (V j) := Submodule.mem_sup_left hw₀
              have hsub := (W ⊔ P.leftAnn (V j)).sub_mem h1 h2
              rw [add_sub_cancel_left] at hsub
              have := (W ⊔ P.leftAnn (V j)).smul_mem c⁻¹ hsub
              rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
            exact hxkNotS j hxmem
      obtain ⟨xk, hxkU, hxkInf⟩ := hxk_ex
      let xs' : Fin (k + 1) → E := Fin.snoc xs xk
      have hrange : Set.range xs' = Set.range xs ∪ {xk} := by
        ext z
        simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, xs']
        constructor
        · rintro ⟨t, rfl⟩
          refine Fin.lastCases ?_ ?_ t
          · right; simp [Fin.snoc]
          · intro t'; left; exact ⟨t', by simp [Fin.snoc]⟩
        · rintro (⟨t', rfl⟩ | rfl)
          · exact ⟨t'.castSucc, by simp [Fin.snoc]⟩
          · exact ⟨Fin.last k, by simp [Fin.snoc]⟩
      refine ⟨xs', ?_, ?_⟩
      · intro t
        refine Fin.lastCases ?_ ?_ t
        · simpa [xs', kIdx] using hxkU
        · intro t'
          simpa [xs'] using hxsU t'
      · intro j
        rw [hrange, Submodule.span_union]
        exact hxkInf j
  obtain ⟨xs, hxsU, hxsInf⟩ := hbuild m le_rfl
  let W : Submodule K E := Submodule.span K (Set.range xs)
  apply solve_zero_of_subspace P u U v V W
  · intro i
    have h1 : xs i ∈ W ⊔ U i := Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
    have h2 : xs i - u i ∈ U i := hxsU i
    have h3 : xs i - u i ∈ W ⊔ U i := Submodule.mem_sup_right h2
    have := (W ⊔ U i).sub_mem h1 h3
    rwa [sub_sub_cancel] at this
  · intro j
    rw [P.sup_rightAnn_eq_top_of_inf_leftAnn_eq_bot W (V j) (hxsInf j)]
    trivial

/-- Elementary arithmetic bound for `T = 0` at `m ≥ 4`, `q ≥ 2`:
`m * (q ^ (c - a) + 1) ≤ q ^ (c + 1)` where `a = m / 2`, `c = m - a`. -/
lemma zero_large_arith {m q : ℕ} (hm4 : 4 ≤ m) (hq : 2 ≤ q) :
    m * (q ^ ((m - m / 2) - m / 2) + 1) ≤ q ^ (m - m / 2 + 1) := by
  have heven_aux : ∀ a : ℕ, 1 ≤ a → 2 * a ≤ 2 ^ a := by
    intro a
    induction a with
    | zero => intro h; omega
    | succ a ih =>
      intro _
      by_cases ha : a = 0
      · subst ha; norm_num
      · have := ih (by omega)
        have : 2 ≤ 2 ^ a := by
          calc 2 = 2 * 1 := by ring
            _ ≤ 2 * a := by omega
            _ ≤ 2 ^ a := this
        rw [pow_succ']
        omega
  have hodd_aux : ∀ a : ℕ, 2 ≤ a → (2 * a + 1) * (q + 1) ≤ q ^ (a + 2) := by
    intro a
    induction a with
    | zero => intro h; omega
    | succ a ih =>
      intro ha
      by_cases ha2 : a = 1
      · subst ha2
        -- Need `5 * (q + 1) ≤ q ^ 4` for `q ≥ 2`.
        have hq2 : 4 ≤ q ^ 2 := by nlinarith
        have hq3 : 8 ≤ q ^ 3 := by nlinarith
        have hq4 : 5 * (q + 1) ≤ q ^ 4 := by
          have h1 : 5 * (q + 1) ≤ q * q ^ 3 := by nlinarith
          simpa [pow_succ'] using h1
        exact hq4
      · have ih' := ih (by omega)
        have h2q : 2 * (q + 1) ≤ q ^ (a + 2) := by
          have : 2 * a + 1 ≥ 2 := by omega
          nlinarith
        calc (2 * (a + 1) + 1) * (q + 1)
            = (2 * a + 1) * (q + 1) + 2 * (q + 1) := by ring
          _ ≤ q ^ (a + 2) + q ^ (a + 2) := Nat.add_le_add ih' h2q
          _ = 2 * q ^ (a + 2) := by ring
          _ ≤ q * q ^ (a + 2) := Nat.mul_le_mul_right _ hq
          _ = q ^ (a + 1 + 2) := by
              rw [show a + 1 + 2 = (a + 2) + 1 by omega]
              exact (pow_succ' q (a + 2)).symm
  rcases Nat.even_or_odd m with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · -- `m = a + a`, `a ≥ 2`
    have ha : 2 ≤ a := by omega
    have hdiv : (a + a) / 2 = a := by omega
    have hsub : a + a - a = a := by omega
    rw [hdiv, hsub, Nat.sub_self, pow_zero]
    have h1 : 2 * a ≤ 2 ^ a := heven_aux a (by omega)
    calc (a + a) * (1 + 1) = 2 * (2 * a) := by ring
      _ ≤ 2 * 2 ^ a := Nat.mul_le_mul_left 2 h1
      _ = 2 ^ (a + 1) := by rw [pow_succ']
      _ ≤ q ^ (a + 1) := Nat.pow_le_pow_left hq _
  · -- `m = 2 * a + 1`, `a ≥ 2`
    have ha : 2 ≤ a := by omega
    have hdiv : (2 * a + 1) / 2 = a := by omega
    have hsub : 2 * a + 1 - a = a + 1 := by omega
    have hca : a + 1 - a = 1 := by omega
    rw [hdiv, hsub, hca, pow_one]
    have := hodd_aux a ha
    simpa [add_assoc] using this

/-- Subcase 1.3: Zero-target closure over any FINITE field `K` with `m ≥ 4` at `b ≥ m + 2r`,
via elementary finite counting over `Ω = (Fin d → E)` with `d = r + ⌊m/2⌋`. -/
lemma adaptive_bilinear_surjective_zero_large [Fintype K] [Fintype E] [Fintype F]
    (P : NondegenPairing K E F) {m r b : ℕ}
    (hm4 : 4 ≤ m) (hE : finrank K E = b) (hb : m + 2 * r ≤ b)
    (u : Fin m → E) (U : Fin m → Submodule K E) (hU : ∀ i, b - r ≤ finrank K (U i))
    (v : Fin m → F) (V : Fin m → Submodule K F) (hV : ∀ j, b - r ≤ finrank K (V j)) :
    ∃ (x : Fin m → E) (y : Fin m → F),
      (∀ i, x i - u i ∈ U i) ∧ (∀ j, y j - v j ∈ V j) ∧ (∀ i j, P.B (x i) (y j) = 0) := by
  classical
  -- If `r = 0`, then `U i = ⊤` and `V j = ⊤`, so `x = 0, y = 0` works trivially!
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨0, 0, fun i => ?_, fun j => ?_, fun i j => by simp⟩
    · have htop : U i = ⊤ := Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le _) (by have := hU i; omega))
      rw [htop]; trivial
    · have htop : V j = ⊤ := Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le _) (by have := hV j; have := P.finrank_eq; omega))
      rw [htop]; trivial
  have hr1 : 1 ≤ r := by omega
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  set q := Fintype.card K
  set a := m / 2
  set c := m - a
  set d := r + a
  have ha2 : 2 ≤ a := by omega
  have hc2 : 2 ≤ c := by omega
  have hac : a ≤ c := by omega
  have hd_pos : 1 ≤ d := by omega
  have hb_ge : d + (r + c) ≤ b := by omega
  -- Sample space `Ω = Fin d → E`, `W w = span (range w)`.
  let Wof : (Fin d → E) → Submodule K E := fun w => Submodule.span K (Set.range w)
  let badL : Fin m → Finset (Fin d → E) := fun i =>
    Finset.univ.filter fun w => u i ∉ Wof w ⊔ U i
  let badR : Fin m → Finset (Fin d → E) := fun j =>
    Finset.univ.filter fun w => v j ∉ P.rightAnn (Wof w) ⊔ V j
  have hcardE : Fintype.card E = q ^ b := by
    have := Module.card_eq_pow_finrank (K := K) (V := E)
    simpa [Nat.card_eq_fintype_card, hE, q] using this
  have hcardΩ : Fintype.card (Fin d → E) = q ^ (b * d) := by
    rw [Fintype.card_fun, hcardE, Fintype.card_fin, ← pow_mul]
  -- Bound `|badL i| ≤ q ^ (b * d - (a + 1))`.
  have hbadL : ∀ i : Fin m, (badL i).card ≤ q ^ (b * d - (a + 1)) := by
    intro i
    by_cases hui : u i ∈ U i
    · have hemp : badL i = ∅ := by
        ext w; simp [badL, Submodule.mem_sup_right hui]
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · -- `M_i = rightAnn (U i)` has `1 ≤ dim M_i ≤ r`.
      let Mi : Submodule K F := P.rightAnn (U i)
      let Pi_set : Finset F := Finset.univ.filter fun η => η ∈ Mi ∧ P.B (u i) η = 1
      -- `badL i ⊆ ⋃_{η ∈ Pi_set} {w | ∀ t, B (w t) η = 0}`.
      have hsub : badL i ⊆ Pi_set.biUnion fun η =>
          Finset.univ.filter fun w : Fin d → E => ∀ t : Fin d, P.B (w t) η = 0 := by
        intro w hw
        have hnot : u i ∉ Wof w ⊔ U i := (Finset.mem_filter.mp hw).2
        obtain ⟨η, hη, hη1⟩ := P.exists_rightAnn_eq_one_of_notMem (Wof w ⊔ U i) hnot
        rw [P.rightAnn_sup, Submodule.mem_inf] at hη
        rw [Finset.mem_biUnion]
        refine ⟨η, Finset.mem_filter.mpr ⟨Finset.mem_univ η, hη.2, hη1⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, fun t => ?_⟩
        exact hη.1 (w t) (Submodule.subset_span ⟨t, rfl⟩)
      -- Count `|Pi_set| = q ^ (dim Mi - 1) ≤ q ^ (r - 1)`.
      have hPi_card : Pi_set.card ≤ q ^ (r - 1) := by
        obtain ⟨η₀, hη₀, hη₀1⟩ := P.exists_rightAnn_eq_one_of_notMem (U i) hui
        let φ : Mi →ₗ[K] K := (P.B (u i)).comp Mi.subtype
        have hφ_surj : Function.Surjective φ := by
          intro s
          refine ⟨⟨s • η₀, Mi.smul_mem s hη₀⟩, ?_⟩
          simp [φ, hη₀1]
        have hker_dim : finrank K (LinearMap.ker φ) + 1 = finrank K Mi := by
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self] at hrn
          omega
        -- Bijection `Pi_set ≃ ker φ` via `η ↦ η - η₀`.
        have hPi_eq : Pi_set = (Finset.univ.filter fun η : Mi => η ∈ LinearMap.ker φ).image
            (fun η => η₀ + η.1) := by
          ext η
          simp only [Pi_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            LinearMap.mem_ker, φ, LinearMap.comp_apply, Submodule.coe_subtype]
          constructor
          · rintro ⟨hηMi, hη1⟩
            refine ⟨⟨η - η₀, Mi.sub_mem hηMi hη₀⟩, ?_, add_sub_cancel η₀ η⟩
            rw [map_sub, hη1, hη₀1, sub_self]
          · rintro ⟨⟨z, hzMi⟩, hz0, rfl⟩
            exact ⟨Mi.add_mem hη₀ hzMi, by rw [map_add, hη₀1, hz0, add_zero]⟩
        rw [hPi_eq, Finset.card_image_of_injective]
        · have h1 : (Finset.univ.filter fun η : Mi => η ∈ LinearMap.ker φ).card =
              Fintype.card (LinearMap.ker φ) :=
            (Fintype.card_subtype (fun η : Mi => η ∈ LinearMap.ker φ)).symm
          rw [h1]
          have h2 := Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker φ)
          rw [h2]
          have hMi_le : finrank K Mi ≤ r := by
            change finrank K (P.rightAnn (U i)) ≤ r
            have := P.finrank_add_finrank_rightAnn (U i)
            have := hU i
            have := P.finrank_eq
            omega
          exact Nat.pow_le_pow_right (by omega) (by omega)
        · intro x₁ x₂ hx
          apply Subtype.ext
          exact add_left_cancel hx
      -- For each `η ∈ Pi_set`, `η ≠ 0`, so `{w : Fin d → E | ∀ t, B (w t) η = 0}` has size `q ^ ((b - 1) * d)`.
      have hfiber : ∀ η ∈ Pi_set,
          (Finset.univ.filter fun w : Fin d → E => ∀ t : Fin d, P.B (w t) η = 0).card =
            q ^ ((b - 1) * d) := by
        intro η hη
        have hη1 : P.B (u i) η = 1 := (Finset.mem_filter.mp hη).2.2
        have hsurj : Function.Surjective (P.B.flip η) := by
          intro s
          exact ⟨s • u i, by simp [hη1]⟩
        have hker_dim : finrank K (LinearMap.ker (P.B.flip η)) = b - 1 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker (P.B.flip η)
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hE] at hrn
          omega
        let H := LinearMap.ker (P.B.flip η)
        have hcardH : Fintype.card H = q ^ (b - 1) := by
          have := Module.card_eq_pow_finrank (K := K) (V := H)
          rw [this]
          exact congrArg (q ^ ·) hker_dim
        have hcard_eq : (Finset.univ.filter fun w : Fin d → E => ∀ t : Fin d, P.B (w t) η = 0).card =
            Fintype.card (Fin d → H) := by
          rw [← Fintype.card_subtype]
          refine Fintype.card_congr
            { toFun := fun ⟨w, hw⟩ t => ⟨w t, hw t⟩
              invFun := fun f => ⟨fun t => (f t).1, fun t => (f t).2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hcard_eq, Fintype.card_fun, hcardH, Fintype.card_fin, ← pow_mul]
      calc (badL i).card
          ≤ ∑ η ∈ Pi_set,
              (Finset.univ.filter fun w : Fin d → E => ∀ t : Fin d, P.B (w t) η = 0).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ = Pi_set.card * q ^ ((b - 1) * d) := by
            rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
        _ ≤ q ^ (r - 1) * q ^ ((b - 1) * d) := Nat.mul_le_mul_right _ hPi_card
        _ = q ^ (r - 1 + (b - 1) * d) := (pow_add _ _ _).symm
        _ = q ^ (b * d - (a + 1)) := by
            congr 1
            have hb1 : 1 ≤ b := by omega
            have hmul : (b - 1) * d + d = b * d := by
              calc (b - 1) * d + d = ((b - 1) + 1) * d := by ring
                _ = b * d := by rw [Nat.sub_add_cancel hb1]
            omega
  -- Bound `|badR j| < q ^ (b * d - (c + 1))` (STRICT inequality!).
  have hbadR : ∀ j : Fin m, (badR j).card < q ^ (b * d - (c + 1)) := by
    intro j
    have hpos_rhs : 0 < q ^ (b * d - (c + 1)) := Nat.pos_of_ne_zero (by positivity)
    by_cases hvj : v j ∈ V j
    · have hemp : badR j = ∅ := by
        ext w; simp [badR, Submodule.mem_sup_right hvj]
      rw [hemp, Finset.card_empty]; exact hpos_rhs
    · let Nj : Submodule K E := P.leftAnn (V j)
      let Qj_set : Finset E := Finset.univ.filter fun ξ => ξ ∈ Nj ∧ P.B ξ (v j) = 1
      let nonZeroC : Finset (Fin d → K) := Finset.univ.filter (· ≠ 0)
      -- `badR j ⊆ ⋃_{ξ ∈ Qj_set} ⋃_{γ ∈ nonZeroC} {w | ∑ t, γ t • w t = ξ}`.
      have hsub : badR j ⊆ Qj_set.biUnion fun ξ =>
          nonZeroC.biUnion fun γ =>
            Finset.univ.filter fun w : Fin d → E => ∑ t : Fin d, γ t • w t = ξ := by
        intro w hw
        have hnot : v j ∉ P.rightAnn (Wof w) ⊔ V j := (Finset.mem_filter.mp hw).2
        obtain ⟨ξ, hξ, hξ1⟩ := P.exists_leftAnn_eq_one_of_notMem (P.rightAnn (Wof w) ⊔ V j) hnot
        rw [P.leftAnn_sup, P.leftAnn_rightAnn, Submodule.mem_inf] at hξ
        have hξ_span : ξ ∈ Submodule.span K (Set.range w) := hξ.1
        rw [Submodule.mem_span_range_iff_exists_fun] at hξ_span
        obtain ⟨γ, hγ⟩ := hξ_span
        have hγ_ne : γ ≠ 0 := by
          intro h0; subst h0
          simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hγ
          rw [← hγ, map_zero, LinearMap.zero_apply] at hξ1
          exact zero_ne_one hξ1
        rw [Finset.mem_biUnion]
        refine ⟨ξ, Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, hξ.2, hξ1⟩, ?_⟩
        rw [Finset.mem_biUnion]
        exact ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_univ γ, hγ_ne⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, hγ⟩⟩
      -- Count `|Qj_set| ≤ q ^ (r - 1)` (completely symmetric to `Pi_set`!).
      have hQj_card : Qj_set.card ≤ q ^ (r - 1) := by
        obtain ⟨ξ₀, hξ₀, hξ₀1⟩ := P.exists_leftAnn_eq_one_of_notMem (V j) hvj
        let φ : Nj →ₗ[K] K := (P.B.flip (v j)).comp Nj.subtype
        have hφ_surj : Function.Surjective φ := by
          intro s
          refine ⟨⟨s • ξ₀, Nj.smul_mem s hξ₀⟩, ?_⟩
          simp [φ, hξ₀1]
        have hker_dim : finrank K (LinearMap.ker φ) + 1 = finrank K Nj := by
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self] at hrn
          omega
        have hQj_eq : Qj_set = (Finset.univ.filter fun ξ : Nj => ξ ∈ LinearMap.ker φ).image
            (fun ξ => ξ₀ + ξ.1) := by
          ext ξ
          simp only [Qj_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            LinearMap.mem_ker, φ, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.flip_apply]
          constructor
          · rintro ⟨hξNj, hξ1⟩
            refine ⟨⟨ξ - ξ₀, Nj.sub_mem hξNj hξ₀⟩, ?_, add_sub_cancel ξ₀ ξ⟩
            rw [map_sub, LinearMap.sub_apply, hξ1, hξ₀1, sub_self]
          · rintro ⟨⟨z, hzNj⟩, hz0, rfl⟩
            exact ⟨Nj.add_mem hξ₀ hzNj, by rw [map_add, LinearMap.add_apply, hξ₀1, hz0, add_zero]⟩
        rw [hQj_eq, Finset.card_image_of_injective]
        · have h1 : (Finset.univ.filter fun ξ : Nj => ξ ∈ LinearMap.ker φ).card =
              Fintype.card (LinearMap.ker φ) :=
            (Fintype.card_subtype (fun ξ : Nj => ξ ∈ LinearMap.ker φ)).symm
          rw [h1]
          have h2 := Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker φ)
          rw [h2]
          have hNj_le : finrank K Nj ≤ r := by
            change finrank K (P.leftAnn (V j)) ≤ r
            have := P.finrank_add_finrank_leftAnn (V j)
            have := hV j
            omega
          exact Nat.pow_le_pow_right (by omega) (by omega)
        · intro x₁ x₂ hx
          apply Subtype.ext
          exact add_left_cancel hx
      -- Count `|nonZeroC| = q ^ d - 1`.
      have hnonZeroC : nonZeroC.card = q ^ d - 1 := by
        have h1 : nonZeroC = Finset.univ.erase (0 : Fin d → K) := by
          ext γ; simp [nonZeroC]
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin]
      -- For each `γ ≠ 0` and `ξ`, the fiber `{w | ∑ t, γ t • w t = ξ}` has cardinality `q ^ (b * (d - 1))`.
      have hfiber : ∀ (ξ : E) (γ : Fin d → K), γ ∈ nonZeroC →
          (Finset.univ.filter fun w : Fin d → E => ∑ t : Fin d, γ t • w t = ξ).card =
            q ^ (b * (d - 1)) := by
        intro ξ γ hγ
        have hγ_ne : γ ≠ 0 := (Finset.mem_filter.mp hγ).2
        have hex_t : ∃ t₀ : Fin d, γ t₀ ≠ 0 := by
          by_contra hall; push Not at hall
          exact hγ_ne (funext hall)
        obtain ⟨t₀, ht₀⟩ := hex_t
        let Φ : (Fin d → E) →ₗ[K] E :=
          { toFun := fun w => ∑ t : Fin d, γ t • w t
            map_add' := fun w₁ w₂ => by simp [smul_add, Finset.sum_add_distrib]
            map_smul' := fun s w => by
              change ∑ t : Fin d, γ t • (s • w t) = s • ∑ t : Fin d, γ t • w t
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun t _ => smul_comm (γ t) s (w t) }
        have hΦ_surj : Function.Surjective Φ := by
          intro e
          refine ⟨fun t => if t = t₀ then (γ t₀)⁻¹ • e else 0, ?_⟩
          change ∑ t : Fin d, γ t • (if t = t₀ then (γ t₀)⁻¹ • e else 0) = e
          rw [Finset.sum_eq_single t₀]
          · simp only [↓reduceIte, smul_smul, mul_inv_cancel₀ ht₀, one_smul]
          · intro t _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ t₀) h
        obtain ⟨w₀, hw₀⟩ := hΦ_surj ξ
        have hker_dim : finrank K (LinearMap.ker Φ) = b * (d - 1) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker Φ
          rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, hE] at hrn
          have hdom : finrank K (Fin d → E) = d * b := by
            rw [Module.finrank_pi_fintype]; simp [hE]
          rw [hdom] at hrn
          have hmul : b * (d - 1) + b = d * b := by
            calc b * (d - 1) + b = b * ((d - 1) + 1) := by ring
              _ = b * d := by rw [Nat.sub_add_cancel hd_pos]
              _ = d * b := mul_comm b d
          omega
        have hset_eq : (Finset.univ.filter fun w : Fin d → E => Φ w = ξ) =
            (Finset.univ.filter fun z : Fin d → E => z ∈ LinearMap.ker Φ).image (fun z => w₀ + z) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            LinearMap.mem_ker]
          constructor
          · intro hw
            exact ⟨w - w₀, by rw [map_sub, hw, hw₀, sub_self], add_sub_cancel w₀ w⟩
          · rintro ⟨z, hz, rfl⟩
            rw [map_add, hw₀, hz, add_zero]
        change (Finset.univ.filter fun w : Fin d → E => Φ w = ξ).card = q ^ (b * (d - 1))
        rw [hset_eq, Finset.card_image_of_injective _ (add_right_injective w₀),
          card_submodule_eq_pow_finrank, hker_dim]
      -- Combine the union bound with `q ^ d - 1 < q ^ d`!
      have hcard_le : (badR j).card ≤ Qj_set.card * ((q ^ d - 1) * q ^ (b * (d - 1))) := by
        calc (badR j).card
            ≤ ∑ ξ ∈ Qj_set, (nonZeroC.biUnion fun γ =>
                Finset.univ.filter fun w : Fin d → E => ∑ t : Fin d, γ t • w t = ξ).card :=
              (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          _ ≤ ∑ ξ ∈ Qj_set, ∑ γ ∈ nonZeroC,
                (Finset.univ.filter fun w : Fin d → E => ∑ t : Fin d, γ t • w t = ξ).card :=
              Finset.sum_le_sum fun ξ _ => Finset.card_biUnion_le
          _ = ∑ _ξ ∈ Qj_set, ((q ^ d - 1) * q ^ (b * (d - 1))) := by
              refine Finset.sum_congr rfl fun ξ _ => ?_
              rw [Finset.sum_congr rfl (fun γ hγ => hfiber ξ γ hγ),
                Finset.sum_const, smul_eq_mul, hnonZeroC]
          _ = Qj_set.card * ((q ^ d - 1) * q ^ (b * (d - 1))) := by
              rw [Finset.sum_const, smul_eq_mul]
      have hlt_qd : q ^ d - 1 < q ^ d := Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) (by omega)
      have hpos1 : 0 < q ^ (b * (d - 1)) := Nat.pos_of_ne_zero (by positivity)
      have hpos2 : 0 < q ^ (r - 1) := Nat.pos_of_ne_zero (by positivity)
      have hexp : r - 1 + (d + b * (d - 1)) ≤ b * d - (c + 1) := by
        have hmul : b * (d - 1) + b = b * d := by
          calc b * (d - 1) + b = b * ((d - 1) + 1) := by ring
            _ = b * d := by rw [Nat.sub_add_cancel hd_pos]
        omega
      calc (badR j).card
          ≤ Qj_set.card * ((q ^ d - 1) * q ^ (b * (d - 1))) := hcard_le
        _ ≤ q ^ (r - 1) * ((q ^ d - 1) * q ^ (b * (d - 1))) := Nat.mul_le_mul_right _ hQj_card
        _ < q ^ (r - 1) * (q ^ d * q ^ (b * (d - 1))) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hlt_qd hpos1) hpos2
        _ = q ^ (r - 1 + (d + b * (d - 1))) := by rw [← pow_add, ← pow_add]
        _ ≤ q ^ (b * d - (c + 1)) := Nat.pow_le_pow_right (by omega) hexp
  -- Total bad tuples `< q ^ (b * d) = |Ω|`.
  let allBad : Finset (Fin d → E) :=
    (Finset.univ.biUnion badL) ∪ (Finset.univ.biUnion badR)
  have hsumL : (Finset.univ.biUnion badL).card ≤ m * q ^ (b * d - (a + 1)) := by
    calc (Finset.univ.biUnion badL).card
        ≤ ∑ i : Fin m, (badL i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin m, q ^ (b * d - (a + 1)) := Finset.sum_le_sum fun i _ => hbadL i
      _ = m * q ^ (b * d - (a + 1)) := by simp
  have hsumR : (Finset.univ.biUnion badR).card < m * q ^ (b * d - (c + 1)) := by
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    calc (Finset.univ.biUnion badR).card
        ≤ ∑ j : Fin m, (badR j).card := Finset.card_biUnion_le
      _ < ∑ _j : Fin m, q ^ (b * d - (c + 1)) :=
          Finset.sum_lt_sum_of_nonempty hne fun j _ => hbadR j
      _ = m * q ^ (b * d - (c + 1)) := by simp
  have hallBad_lt : allBad.card < Fintype.card (Fin d → E) := by
    rw [hcardΩ]
    have h1 : allBad.card < m * q ^ (b * d - (a + 1)) + m * q ^ (b * d - (c + 1)) := by
      have hcard_un : allBad.card ≤
          (Finset.univ.biUnion badL).card + (Finset.univ.biUnion badR).card :=
        Finset.card_union_le (Finset.univ.biUnion badL) (Finset.univ.biUnion badR)
      omega
    -- Multiply by `q ^ (c + 1)` to compare cleanly in `ℕ`!
    have hqc_pos : 0 < q ^ (c + 1) := Nat.pos_of_ne_zero (by positivity)
    suffices hmul : allBad.card * q ^ (c + 1) < q ^ (b * d) * q ^ (c + 1) from
      Nat.lt_of_mul_lt_mul_right hmul
    have hbd_ge : c + 1 ≤ b * d := by nlinarith
    have hbd_ge_a : a + 1 ≤ b * d := by omega
    have hpowL : q ^ (b * d - (a + 1)) * q ^ (c + 1) = q ^ (b * d) * q ^ (c - a) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpowR : q ^ (b * d - (c + 1)) * q ^ (c + 1) = q ^ (b * d) := by
      rw [← pow_add, Nat.sub_add_cancel hbd_ge]
    have harith := zero_large_arith hm4 hq
    calc allBad.card * q ^ (c + 1)
        < (m * q ^ (b * d - (a + 1)) + m * q ^ (b * d - (c + 1))) * q ^ (c + 1) :=
          Nat.mul_lt_mul_of_pos_right h1 hqc_pos
      _ = m * (q ^ (b * d - (a + 1)) * q ^ (c + 1)) +
            m * (q ^ (b * d - (c + 1)) * q ^ (c + 1)) := by ring
      _ = m * (q ^ (b * d) * q ^ (c - a)) + m * q ^ (b * d) := by rw [hpowL, hpowR]
      _ = q ^ (b * d) * (m * (q ^ (c - a) + 1)) := by ring
      _ ≤ q ^ (b * d) * q ^ (c + 1) := Nat.mul_le_mul_left _ harith
  have hex_good : ∃ w : Fin d → E, w ∉ allBad := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset (Fin d → E)) ⊆ allBad := fun w _ => hall w
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  obtain ⟨w, hw⟩ := hex_good
  apply solve_zero_of_subspace P u U v V (Wof w)
  · intro i
    by_contra hnot
    apply hw
    exact Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hnot⟩⟩)
  · intro j
    by_contra hnot
    apply hw
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hnot⟩⟩)

/-- Unified Zero-Target Closure (`T = 0` at `b ≥ m + 2r`) over EVERY field `K` (finite or infinite)
and ALL `m, r : ℕ`. -/
theorem adaptive_bilinear_surjective_zero
    (P : NondegenPairing K E F) {m r b : ℕ}
    (hE : finrank K E = b) (hb : m + 2 * r ≤ b)
    (u : Fin m → E) (U : Fin m → Submodule K E) (hU : ∀ i, b - r ≤ finrank K (U i))
    (v : Fin m → F) (V : Fin m → Submodule K F) (hV : ∀ j, b - r ≤ finrank K (V j)) :
    ∃ (x : Fin m → E) (y : Fin m → F),
      (∀ i, x i - u i ∈ U i) ∧ (∀ j, y j - v j ∈ V j) ∧ (∀ i j, P.B (x i) (y j) = 0) := by
  by_cases hfin : Finite K
  · have : Fintype K := Fintype.ofFinite K
    let bE := Module.finBasis K E
    let bF := Module.finBasis K F
    have : Fintype E := Fintype.ofEquiv (Fin (finrank K E) → K) bE.equivFun.symm
    have : Fintype F := Fintype.ofEquiv (Fin (finrank K F) → K) bF.equivFun.symm
    by_cases hm3 : m ≤ 3
    · exact adaptive_bilinear_surjective_zero_small P hm3 hE hb u U hU v V hV
    · exact adaptive_bilinear_surjective_zero_large P (by omega) hE hb u U hU v V hV
  · have : Infinite K := not_finite_iff_infinite.mp hfin
    exact adaptive_bilinear_surjective_zero_infinite P hE hb u U hU v V hV

end ZeroTarget

/-! ## Section 2 `[ADVANCE 1]`: Schur-Complement Peeling & Sharp Adaptive Surjectivity at `b ≥ m + 2r` -/

section SchurPeeling

/-- Restricted nondegenerate pairing on `E' = ker (B · y₀)` and `F' = ker (B x₀ ·)`
whenever `B x₀ y₀ ≠ 0`. -/
def NondegenPairing.restrictOrtho {K E F : Type*} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    (P : NondegenPairing K E F) (x₀ : E) (y₀ : F) (hlam : P.B x₀ y₀ ≠ 0) :
    NondegenPairing K (LinearMap.ker (P.B.flip y₀)) (LinearMap.ker (P.B x₀)) where
  B :=
    { toFun := fun x' =>
        { toFun := fun y' => P.B x'.1 y'.1
          map_add' := fun y₁ y₂ => by simp
          map_smul' := fun c y => by simp }
      map_add' := fun x₁ x₂ => by ext y; simp
      map_smul' := fun c x => by ext y; simp }
  left_nondegen := by
    intro x' hx'
    apply Subtype.ext
    apply P.left_nondegen x'.1
    intro y
    let c : K := P.B x₀ y / P.B x₀ y₀
    let y' : F := y - c • y₀
    have hy' : y' ∈ LinearMap.ker (P.B x₀) := by
      rw [LinearMap.mem_ker]
      simp only [y', map_sub, map_smul, smul_eq_mul, c]
      rw [div_mul_cancel₀ _ hlam, sub_self]
    have hy_eq : y = c • y₀ + y' := by simp [y']
    rw [hy_eq, map_add, map_smul, smul_eq_mul]
    have h1 : P.B x'.1 y₀ = 0 := x'.2
    have h2 : P.B x'.1 y' = 0 := hx' ⟨y', hy'⟩
    rw [h1, mul_zero, zero_add, h2]
  right_nondegen := by
    intro y' hy'
    apply Subtype.ext
    apply P.right_nondegen y'.1
    intro x
    let c : K := P.B x y₀ / P.B x₀ y₀
    let x' : E := x - c • x₀
    have hx' : x' ∈ LinearMap.ker (P.B.flip y₀) := by
      rw [LinearMap.mem_ker]
      change P.B x' y₀ = 0
      simp only [x', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, c]
      rw [div_mul_cancel₀ _ hlam, sub_self]
    have hx_eq : x = c • x₀ + x' := by simp [x']
    rw [hx_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have h1 : P.B x₀ y'.1 = 0 := y'.2
    have h2 : P.B x' y'.1 = 0 := hy' ⟨x', hx'⟩
    rw [h1, mul_zero, zero_add, h2]

/-- **`[ADVANCE 1A]` Sharp Adaptive Bilinear Surjectivity (Abstract Nondegenerate Pairing):**
Over **every field `K`** (finite or infinite), for **all `m, r, b : ℕ`** with `b ≥ m + 2r`,
any nondegenerate bilinear pairing `B : E × F → K` of dimension `b`, and any nonempty affine
subspaces `L_i = u_i + U_i ⊆ E` and `R_j = v_j + V_j ⊆ F` of codimension `≤ r`, **every**
target matrix `T : Matrix (Fin m) (Fin m) K` is attained by some `(x, y)` with `x_i ∈ L_i` and
`y_j ∈ R_j`!

Proved by induction on `m` via **Adaptive Schur-Complement Peeling** when `T ≠ 0`, reducing
to the zero-target base case `adaptive_bilinear_surjective_zero` when `T = 0`. -/
theorem adaptive_bilinear_surjective_pairing
    {K : Type*} [Field K] :
    ∀ (m : ℕ) {r b : ℕ}
      {E F : Type*} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
      [FiniteDimensional K E] [FiniteDimensional K F]
      (P : NondegenPairing K E F)
      (_hE : finrank K E = b) (_hb : m + 2 * r ≤ b)
      (u : Fin m → E) (U : Fin m → Submodule K E) (_hU : ∀ i, b - r ≤ finrank K (U i))
      (v : Fin m → F) (V : Fin m → Submodule K F) (_hV : ∀ j, b - r ≤ finrank K (V j))
      (T : Matrix (Fin m) (Fin m) K),
      ∃ (x : Fin m → E) (y : Fin m → F),
        (∀ i, x i - u i ∈ U i) ∧ (∀ j, y j - v j ∈ V j) ∧ (∀ i j, P.B (x i) (y j) = T i j) := by
  intro m
  induction m with
  | zero =>
    intro r b E F _ _ _ _ _ _ P _ _ u U _ v V _ T
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun j => j.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro r b E F _ _ _ _ _ _ P hE hb u U hU v V hV T
    by_cases hT0 : ∀ i j : Fin (k + 1), T i j = 0
    · obtain ⟨x, y, hx, hy, hB⟩ := adaptive_bilinear_surjective_zero P hE hb u U hU v V hV
      exact ⟨x, y, hx, hy, fun i j => by rw [hB i j, hT0 i j]⟩
    · -- Pick a nonzero pivot entry `T i₀ j₀ = lam ≠ 0`.
      push Not at hT0
      obtain ⟨i₀, j₀, hlam⟩ := hT0
      set lam : K := T i₀ j₀
      -- Step 1: Choose `x₀ ∈ u i₀ + U i₀` avoiding `N j = P.leftAnn (V j)` for all `j : Fin (k + 1)`.
      have hU_i₀ : Fintype.card (Fin (k + 1)) + r ≤ finrank K (U i₀) := by
        rw [Fintype.card_fin]; have := hU i₀; omega
      have hN_le : ∀ j : Fin (k + 1), finrank K (P.leftAnn (V j)) ≤ r := by
        intro j
        have := P.finrank_add_finrank_leftAnn (V j)
        have := hV j
        omega
      obtain ⟨x₀, hx₀U, hx₀N⟩ := exists_mem_affine_notMem_submodules (u i₀) (U i₀)
        (fun j => P.leftAnn (V j)) hU_i₀ hN_le
      -- Step 2: Since `x₀ ∉ V j₀⊥`, `v ↦ B x₀ v` is surjective on `V j₀`.
      -- Construct `R_{j₀}^* = {y ∈ v j₀ + V j₀ | B x₀ y = lam}` of dimension `≥ k + r`.
      let φ₀ : V j₀ →ₗ[K] K := (P.B x₀).comp (V j₀).subtype
      have hφ₀_surj : Function.Surjective φ₀ := by
        have hnot : x₀ ∉ P.leftAnn (V j₀) := hx₀N j₀
        rw [NondegenPairing.mem_leftAnn] at hnot
        push Not at hnot
        obtain ⟨w, hw, hwne⟩ := hnot
        intro s
        refine ⟨⟨(s / P.B x₀ w) • w, (V j₀).smul_mem _ hw⟩, ?_⟩
        change P.B x₀ ((s / P.B x₀ w) • w) = s
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hwne]
      obtain ⟨w₀, hw₀⟩ := hφ₀_surj (lam - P.B x₀ (v j₀))
      let y_star : F := v j₀ + w₀.1
      have hy_star_V : y_star - v j₀ ∈ V j₀ := by
        rw [show y_star - v j₀ = w₀.1 by simp [y_star]]; exact w₀.2
      have hy_star_B : P.B x₀ y_star = lam := by
        have h1 : P.B x₀ w₀.1 = lam - P.B x₀ (v j₀) := hw₀
        simp only [y_star, map_add, h1]
        ring
      let V_star : Submodule K F := V j₀ ⊓ LinearMap.ker (P.B x₀)
      have hV_star_dim : k + r ≤ finrank K V_star := by
        have hrn := LinearMap.finrank_range_add_finrank_ker φ₀
        rw [LinearMap.range_eq_top.mpr hφ₀_surj, finrank_top, Module.finrank_self] at hrn
        -- `LinearMap.ker φ₀ ≃ₗ[K] V_star`
        have hker_eq : finrank K (LinearMap.ker φ₀) = finrank K V_star := by
          refine LinearEquiv.finrank_eq
            { toFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
              invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
        have := hV j₀
        omega
      -- Choose `y₀ ∈ y_star + V_star` avoiding `M (i₀.succAbove s)` for all `s : Fin k`.
      have hM_le : ∀ s : Fin k, finrank K (P.rightAnn (U (i₀.succAbove s))) ≤ r := by
        intro s
        have := P.finrank_add_finrank_rightAnn (U (i₀.succAbove s))
        have := hU (i₀.succAbove s)
        have := P.finrank_eq
        omega
      obtain ⟨y₀, hy₀_star, hy₀M⟩ := exists_mem_affine_notMem_submodules y_star V_star
        (fun s : Fin k => P.rightAnn (U (i₀.succAbove s)))
        (by rw [Fintype.card_fin]; exact hV_star_dim) hM_le
      have hy₀V : y₀ - v j₀ ∈ V j₀ := by
        have h1 : y₀ - y_star ∈ V j₀ := hy₀_star.1
        have h2 := (V j₀).add_mem h1 hy_star_V
        rwa [show (y₀ - y_star) + (y_star - v j₀) = y₀ - v j₀ by abel] at h2
      have hy₀B : P.B x₀ y₀ = lam := by
        have h1 : P.B x₀ (y₀ - y_star) = 0 := hy₀_star.2
        rw [map_sub, sub_eq_zero] at h1
        rw [h1, hy_star_B]
      -- Step 3: Restrict to `E' = ker (B · y₀)` and `F' = ker (B x₀ ·)` of dimension `b - 1`.
      let E' := LinearMap.ker (P.B.flip y₀)
      let F' := LinearMap.ker (P.B x₀)
      have hE'_dim : finrank K E' = b - 1 := by
        have hsurj : Function.Surjective (P.B.flip y₀) := by
          intro c
          exact ⟨(c / lam) • x₀, by
            change P.B ((c / lam) • x₀) y₀ = c
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hy₀B, div_mul_cancel₀ _ hlam]⟩
        have hrn := LinearMap.finrank_range_add_finrank_ker (P.B.flip y₀)
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hE] at hrn
        change finrank K (LinearMap.ker (P.B.flip y₀)) = b - 1
        omega
      have hF'_dim : finrank K F' = b - 1 := by
        have hsurj : Function.Surjective (P.B x₀) := by
          intro c
          exact ⟨(c / lam) • y₀, by rw [map_smul, smul_eq_mul, hy₀B, div_mul_cancel₀ _ hlam]⟩
        have hrn := LinearMap.finrank_range_add_finrank_ker (P.B x₀)
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, ← P.finrank_eq, hE] at hrn
        change finrank K (LinearMap.ker (P.B x₀)) = b - 1
        omega
      let P' : NondegenPairing K E' F' := P.restrictOrtho x₀ y₀ (by rwa [hy₀B])
      -- Step 4: Shift each remaining `L_{i₀.succAbove s}` into `E'` and `R_{j₀.succAbove t}` into `F'`.
      have hL'_ex : ∀ s : Fin k, ∃ u' : E',
          (T (i₀.succAbove s) j₀ / lam) • x₀ + u'.1 - u (i₀.succAbove s) ∈ U (i₀.succAbove s) := by
        intro s
        have hnot : y₀ ∉ P.rightAnn (U (i₀.succAbove s)) := hy₀M s
        rw [NondegenPairing.mem_rightAnn] at hnot
        push Not at hnot
        obtain ⟨w, hw, hwne⟩ := hnot
        let α : K := (T (i₀.succAbove s) j₀ - P.B (u (i₀.succAbove s)) y₀) / P.B w y₀
        let x_hit : E := u (i₀.succAbove s) + α • w
        have hx_hit_B : P.B x_hit y₀ = T (i₀.succAbove s) j₀ := by
          simp only [x_hit, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_eq_mul, α]
          rw [div_mul_cancel₀ _ hwne]
          ring
        let u'val : E := x_hit - (T (i₀.succAbove s) j₀ / lam) • x₀
        have hu'mem : u'val ∈ E' := by
          rw [LinearMap.mem_ker]
          change P.B u'val y₀ = 0
          simp only [u'val, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
            smul_eq_mul, hx_hit_B, hy₀B]
          rw [div_mul_cancel₀ _ hlam, sub_self]
        refine ⟨⟨u'val, hu'mem⟩, ?_⟩
        have heq : (T (i₀.succAbove s) j₀ / lam) • x₀ + u'val - u (i₀.succAbove s) = α • w := by
          simp only [u'val, x_hit]; module
        rw [heq]
        exact (U (i₀.succAbove s)).smul_mem α hw
      choose u' hu' using hL'_ex
      let U' : Fin k → Submodule K E' := fun s => (U (i₀.succAbove s)).comap E'.subtype
      have hU'_dim : ∀ s : Fin k, (b - 1) - r ≤ finrank K (U' s) := by
        intro s
        -- `U' s ≃ₗ[K] U (i₀.succAbove s) ⊓ E'`, which is kernel of surjective `U_i → K`, `w ↦ B w y₀`.
        let ψ : U (i₀.succAbove s) →ₗ[K] K := (P.B.flip y₀).comp (U (i₀.succAbove s)).subtype
        have hψ_surj : Function.Surjective ψ := by
          have hnot : y₀ ∉ P.rightAnn (U (i₀.succAbove s)) := hy₀M s
          rw [NondegenPairing.mem_rightAnn] at hnot
          push Not at hnot
          obtain ⟨w, hw, hwne⟩ := hnot
          intro c
          refine ⟨⟨(c / P.B w y₀) • w, (U (i₀.succAbove s)).smul_mem _ hw⟩, ?_⟩
          change P.B ((c / P.B w y₀) • w) y₀ = c
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hwne]
        have hrn := LinearMap.finrank_range_add_finrank_ker ψ
        rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Module.finrank_self] at hrn
        have heq_dim : finrank K (LinearMap.ker ψ) = finrank K (U' s) := by
          refine LinearEquiv.finrank_eq
            { toFun := fun z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩
              invFun := fun z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
        have := hU (i₀.succAbove s)
        omega
      have hR'_ex : ∀ t : Fin k, ∃ v' : F',
          (T i₀ (j₀.succAbove t) / lam) • y₀ + v'.1 - v (j₀.succAbove t) ∈ V (j₀.succAbove t) := by
        intro t
        have hnot : x₀ ∉ P.leftAnn (V (j₀.succAbove t)) := hx₀N (j₀.succAbove t)
        rw [NondegenPairing.mem_leftAnn] at hnot
        push Not at hnot
        obtain ⟨w, hw, hwne⟩ := hnot
        let β : K := (T i₀ (j₀.succAbove t) - P.B x₀ (v (j₀.succAbove t))) / P.B x₀ w
        let y_hit : F := v (j₀.succAbove t) + β • w
        have hy_hit_B : P.B x₀ y_hit = T i₀ (j₀.succAbove t) := by
          simp only [y_hit, map_add, map_smul, smul_eq_mul, β]
          rw [div_mul_cancel₀ _ hwne]
          ring
        let v'val : F := y_hit - (T i₀ (j₀.succAbove t) / lam) • y₀
        have hv'mem : v'val ∈ F' := by
          rw [LinearMap.mem_ker]
          simp only [v'val, map_sub, map_smul, smul_eq_mul, hy_hit_B, hy₀B]
          rw [div_mul_cancel₀ _ hlam, sub_self]
        refine ⟨⟨v'val, hv'mem⟩, ?_⟩
        have heq : (T i₀ (j₀.succAbove t) / lam) • y₀ + v'val - v (j₀.succAbove t) = β • w := by
          simp only [v'val, y_hit]; module
        rw [heq]
        exact (V (j₀.succAbove t)).smul_mem β hw
      choose v' hv' using hR'_ex
      let V' : Fin k → Submodule K F' := fun t => (V (j₀.succAbove t)).comap F'.subtype
      have hV'_dim : ∀ t : Fin k, (b - 1) - r ≤ finrank K (V' t) := by
        intro t
        let ψ : V (j₀.succAbove t) →ₗ[K] K := (P.B x₀).comp (V (j₀.succAbove t)).subtype
        have hψ_surj : Function.Surjective ψ := by
          have hnot : x₀ ∉ P.leftAnn (V (j₀.succAbove t)) := hx₀N (j₀.succAbove t)
          rw [NondegenPairing.mem_leftAnn] at hnot
          push Not at hnot
          obtain ⟨w, hw, hwne⟩ := hnot
          intro c
          refine ⟨⟨(c / P.B x₀ w) • w, (V (j₀.succAbove t)).smul_mem _ hw⟩, ?_⟩
          change P.B x₀ ((c / P.B x₀ w) • w) = c
          rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hwne]
        have hrn := LinearMap.finrank_range_add_finrank_ker ψ
        rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Module.finrank_self] at hrn
        have heq_dim : finrank K (LinearMap.ker ψ) = finrank K (V' t) := by
          refine LinearEquiv.finrank_eq
            { toFun := fun z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩
              invFun := fun z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
        have := hV (j₀.succAbove t)
        omega
      -- Step 5: Apply IH to the `k × k` Schur complement target matrix `T'`.
      let T' : Matrix (Fin k) (Fin k) K := fun s t =>
        T (i₀.succAbove s) (j₀.succAbove t) -
          T (i₀.succAbove s) j₀ * T i₀ (j₀.succAbove t) / lam
      obtain ⟨x', y', hx'U, hy'V, hB'⟩ :=
        ih (r := r) (b := b - 1) P' hE'_dim (by omega) u' U' hU'_dim v' V' hV'_dim T'
      -- Step 6: Reconstruct full `(x, y)` via `Fin.succAboveCases` and check all `m²` pairings!
      let x : Fin (k + 1) → E :=
        i₀.succAboveCases x₀ (fun s => (T (i₀.succAbove s) j₀ / lam) • x₀ + (x' s).1)
      let y : Fin (k + 1) → F :=
        j₀.succAboveCases y₀ (fun t => (T i₀ (j₀.succAbove t) / lam) • y₀ + (y' t).1)
      have hx_self : x i₀ = x₀ := by simp [x]
      have hx_succ : ∀ s : Fin k, x (i₀.succAbove s) = (T (i₀.succAbove s) j₀ / lam) • x₀ + (x' s).1 :=
        fun s => by simp [x]
      have hy_self : y j₀ = y₀ := by simp [y]
      have hy_succ : ∀ t : Fin k, y (j₀.succAbove t) = (T i₀ (j₀.succAbove t) / lam) • y₀ + (y' t).1 :=
        fun t => by simp [y]
      refine ⟨x, y, ?_, ?_, ?_⟩
      · intro i
        refine i₀.succAboveCases ?_ ?_ i
        · rw [hx_self]; exact hx₀U
        · intro s
          rw [hx_succ s]
          have h1 : (x' s).1 - (u' s).1 ∈ U (i₀.succAbove s) := by
            have := hx'U s
            exact this
          have h2 := hu' s
          have h3 := (U (i₀.succAbove s)).add_mem h2 h1
          rwa [show ((T (i₀.succAbove s) j₀ / lam) • x₀ + (u' s).1 - u (i₀.succAbove s)) +
              ((x' s).1 - (u' s).1) =
              (T (i₀.succAbove s) j₀ / lam) • x₀ + (x' s).1 - u (i₀.succAbove s) by abel] at h3
      · intro j
        refine j₀.succAboveCases ?_ ?_ j
        · rw [hy_self]; exact hy₀V
        · intro t
          rw [hy_succ t]
          have h1 : (y' t).1 - (v' t).1 ∈ V (j₀.succAbove t) := by
            have := hy'V t
            exact this
          have h2 := hv' t
          have h3 := (V (j₀.succAbove t)).add_mem h2 h1
          rwa [show ((T i₀ (j₀.succAbove t) / lam) • y₀ + (v' t).1 - v (j₀.succAbove t)) +
              ((y' t).1 - (v' t).1) =
              (T i₀ (j₀.succAbove t) / lam) • y₀ + (y' t).1 - v (j₀.succAbove t) by abel] at h3
      · intro i j
        refine i₀.succAboveCases ?_ ?_ i
        · refine j₀.succAboveCases ?_ ?_ j
          · rw [hx_self, hy_self]; exact hy₀B
          · intro t
            rw [hx_self, hy_succ t, map_add, map_smul, smul_eq_mul]
            have h0 : P.B x₀ (y' t).1 = 0 := (y' t).2
            rw [hy₀B, h0, add_zero, div_mul_cancel₀ _ hlam]
        · intro s
          refine j₀.succAboveCases ?_ ?_ j
          · rw [hx_succ s, hy_self, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul]
            have h0 : P.B (x' s).1 y₀ = 0 := (x' s).2
            rw [hy₀B, h0, add_zero, div_mul_cancel₀ _ hlam]
          · intro t
            rw [hx_succ s, hy_succ t]
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            have hx0 : P.B (x' s).1 y₀ = 0 := (x' s).2
            have hy0 : P.B x₀ (y' t).1 = 0 := (y' t).2
            have hst : P.B (x' s).1 (y' t).1 = T' s t := hB' s t
            rw [hy₀B, hx0, hy0, hst]
            simp only [T']
            field_simp [hlam]
            ring

/-- Standard dot-product nondegenerate pairing on `Fin b → K`. -/
def dotPairing (K : Type*) [Field K] (b : ℕ) :
    NondegenPairing K (Fin b → K) (Fin b → K) where
  B :=
    { toFun := fun x =>
        { toFun := fun y => dotProduct x y
          map_add' := fun y₁ y₂ => dotProduct_add x y₁ y₂
          map_smul' := fun c y => dotProduct_smul c x y }
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => add_dotProduct x₁ x₂ y
      map_smul' := fun c x => LinearMap.ext fun y => smul_dotProduct c x y }
  left_nondegen := by
    intro x hx
    ext t
    have h : dotProduct x (Pi.single t 1) = 0 := hx (Pi.single t 1)
    rwa [dotProduct_single, mul_one] at h
  right_nondegen := by
    intro y hy
    ext t
    have h : dotProduct (Pi.single t 1) y = 0 := hy (Pi.single t 1)
    rwa [single_dotProduct, one_mul] at h

/-- **`[ADVANCE 1B]` Sharp Adaptive Matrix Surjectivity (`X * Yᵀ = T` at `b ≥ m + 2r`):**
Over every field `K`, for all `m, r, b : ℕ` with `b ≥ m + 2r`, if each row `i` of `X` is
constrained to a nonempty affine subspace `u_i + U_i ⊆ K^b` (`dim U_i ≥ b - r`) and each
row `j` of `Y` is constrained to a nonempty affine subspace `v_j + V_j ⊆ K^b` (`dim V_j ≥ b - r`),
then `(X, Y) ↦ X * Yᵀ` is **surjective onto ALL `m × m` target matrices `T`**! -/
theorem adaptive_matrix_surjective_sharp
    {K : Type*} [Field K] {m r b : ℕ} (hb : m + 2 * r ≤ b)
    (u : Fin m → (Fin b → K)) (U : Fin m → Submodule K (Fin b → K))
    (hU : ∀ i, b - r ≤ finrank K (U i))
    (v : Fin m → (Fin b → K)) (V : Fin m → Submodule K (Fin b → K))
    (hV : ∀ j, b - r ≤ finrank K (V j))
    (T : Matrix (Fin m) (Fin m) K) :
    ∃ (X Y : Matrix (Fin m) (Fin b) K),
      (∀ i, X i - u i ∈ U i) ∧ (∀ j, Y j - v j ∈ V j) ∧ X * Y.transpose = T := by
  have hE : finrank K (Fin b → K) = b := by
    rw [Module.finrank_pi_fintype]; simp
  obtain ⟨X, Y, hX, hY, hB⟩ := adaptive_bilinear_surjective_pairing m (r := r) (b := b)
    (dotPairing K b) hE hb u U hU v V hV T
  refine ⟨Matrix.of X, Matrix.of Y, hX, hY, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  exact hB i j

/-! ### Global Affine Systems with Individual Row-Block Rank `≤ r` & `𝔽₂ → K` Base Change -/

/-- Pack two `m × b` matrices `(X, Y)` into a single vector indexed by `(Fin m × Fin b) ⊕ (Fin m × Fin b)`. -/
def packMat {K : Type*} {m b : ℕ} (X Y : Matrix (Fin m) (Fin b) K) :
    (Fin m × Fin b) ⊕ (Fin m × Fin b) → K :=
  Sum.elim (fun p => X p.1 p.2) (fun p => Y p.1 p.2)

/-- Column block of a global linear constraint matrix `A` on row `i` of the left matrix `X`. -/
def leftRowBlock {K : Type*} {s m b : ℕ}
    (A : Matrix (Fin s) ((Fin m × Fin b) ⊕ (Fin m × Fin b)) K) (i : Fin m) :
    Matrix (Fin s) (Fin b) K :=
  fun p t => A p (Sum.inl (i, t))

/-- Column block of a global linear constraint matrix `A` on row `j` of the right matrix `Y`. -/
def rightRowBlock {K : Type*} {s m b : ℕ}
    (A : Matrix (Fin s) ((Fin m × Fin b) ⊕ (Fin m × Fin b)) K) (j : Fin m) :
    Matrix (Fin s) (Fin b) K :=
  fun p t => A p (Sum.inr (j, t))

lemma mulVec_packMat_eq_sum {K : Type*} [Field K] {s m b : ℕ}
    (A : Matrix (Fin s) ((Fin m × Fin b) ⊕ (Fin m × Fin b)) K)
    (X Y : Matrix (Fin m) (Fin b) K) :
    A.mulVec (packMat X Y) =
      (∑ i : Fin m, (leftRowBlock A i).mulVec (X i)) +
      (∑ j : Fin m, (rightRowBlock A j).mulVec (Y j)) := by
  ext p
  simp only [Matrix.mulVec, dotProduct, packMat, leftRowBlock, rightRowBlock,
    Pi.add_apply, Finset.sum_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
    Sum.elim_inr]

/-- Matrix rank does not increase under entrywise application of any ring homomorphism
`f : R →+* K` between fields. -/
lemma matrix_rank_map_le {R K : Type*} [Field R] [Field K] {s b : ℕ}
    (f : R →+* K) (M : Matrix (Fin s) (Fin b) R) :
    (M.map f).rank ≤ M.rank := by
  classical
  let B := Module.finBasis R (LinearMap.range M.mulVecLin)
  let d := M.rank
  have hd : finrank R (LinearMap.range M.mulVecLin) = d := rfl
  let img : Fin d → (Fin s → K) := fun k p => f ((B (k.cast hd.symm)).1 p)
  have hle : LinearMap.range (M.map f).mulVecLin ≤ Submodule.span K (Set.range img) := by
    rintro _ ⟨v, rfl⟩
    -- Express `M.map f *ᵥ v` as `∑ t, v t • col_t(M.map f)`.
    have hdecomp : (M.map f).mulVec v = ∑ t : Fin b, v t • (fun p => f (M p t)) := by
      ext p
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm]
    change (M.map f).mulVec v ∈ Submodule.span K (Set.range img)
    rw [hdecomp]
    refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ (v t) ?_
    -- Column `t` of `M` is `M *ᵥ Pi.single t 1 ∈ range M.mulVecLin`, so expand in basis `B`.
    have hcol_mem : (fun p => M p t) ∈ LinearMap.range M.mulVecLin := by
      refine ⟨Pi.single t 1, ?_⟩
      ext p
      change dotProduct (M p) (Pi.single t 1) = M p t
      rw [dotProduct_single, mul_one]
    let c : Fin (finrank R (LinearMap.range M.mulVecLin)) → R :=
      B.repr ⟨fun p => M p t, hcol_mem⟩
    have hexpand : ∀ p : Fin s, M p t = ∑ k : Fin d, c (k.cast hd.symm) * (B (k.cast hd.symm)).1 p := by
      intro p
      have h1 := B.sum_repr ⟨fun p => M p t, hcol_mem⟩
      have h2 := congrArg (fun z : LinearMap.range M.mulVecLin => z.1 p) h1
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at h2
      rw [← h2]
      refine Fintype.sum_equiv (finCongr hd.symm) _ _ fun k => rfl
    have hmap_col : (fun p => f (M p t)) = ∑ k : Fin d, f (c (k.cast hd.symm)) • img k := by
      ext p
      simp only [hexpand p, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, img]
    rw [hmap_col]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  calc (M.map f).rank = finrank K (LinearMap.range (M.map f).mulVecLin) := rfl
    _ ≤ finrank K ↥(Submodule.span K (Set.range img)) := Submodule.finrank_mono hle
    _ ≤ (Set.range img).toFinset.card := finrank_span_le_card (R := K) (Set.range img)
    _ ≤ d := by
        simpa using (Finset.card_image_le (f := img) (s := Finset.univ))

/-- **`[ADVANCE 1C]` Sharp Surjectivity for Any Nonempty Global Affine System Over `K`:**
Given ANY nonempty global affine system `A(X, Y) = c` over any field `K` whose individual
left-row and right-row column blocks all have rank `≤ r`, the bilinear product map
`(X, Y) ↦ X * Yᵀ` is surjective onto ALL `m × m` targets `T` whenever `b ≥ m + 2r`. -/
theorem global_affine_bilinear_surjective_sharp
    {K : Type*} [Field K] {s m r b : ℕ} (hb : m + 2 * r ≤ b)
    (A : Matrix (Fin s) ((Fin m × Fin b) ⊕ (Fin m × Fin b)) K) (c : Fin s → K)
    (X₀ Y₀ : Matrix (Fin m) (Fin b) K) (hsol : A.mulVec (packMat X₀ Y₀) = c)
    (hL : ∀ i : Fin m, (leftRowBlock A i).rank ≤ r)
    (hR : ∀ j : Fin m, (rightRowBlock A j).rank ≤ r)
    (T : Matrix (Fin m) (Fin m) K) :
    ∃ (X Y : Matrix (Fin m) (Fin b) K),
      A.mulVec (packMat X Y) = c ∧ X * Y.transpose = T := by
  let U : Fin m → Submodule K (Fin b → K) := fun i => LinearMap.ker (leftRowBlock A i).mulVecLin
  let V : Fin m → Submodule K (Fin b → K) := fun j => LinearMap.ker (rightRowBlock A j).mulVecLin
  have hU : ∀ i : Fin m, b - r ≤ finrank K (U i) := by
    intro i
    have hrn := LinearMap.finrank_range_add_finrank_ker (leftRowBlock A i).mulVecLin
    have hdom : finrank K (Fin b → K) = b := by rw [Module.finrank_pi_fintype]; simp
    rw [hdom] at hrn
    change (leftRowBlock A i).rank + finrank K (U i) = b at hrn
    have := hL i
    omega
  have hV : ∀ j : Fin m, b - r ≤ finrank K (V j) := by
    intro j
    have hrn := LinearMap.finrank_range_add_finrank_ker (rightRowBlock A j).mulVecLin
    have hdom : finrank K (Fin b → K) = b := by rw [Module.finrank_pi_fintype]; simp
    rw [hdom] at hrn
    change (rightRowBlock A j).rank + finrank K (V j) = b at hrn
    have := hR j
    omega
  obtain ⟨X, Y, hX, hY, hXY⟩ := adaptive_matrix_surjective_sharp hb X₀ U hU Y₀ V hV T
  refine ⟨X, Y, ?_, hXY⟩
  have hdiff : A.mulVec (packMat X Y) - A.mulVec (packMat X₀ Y₀) = 0 := by
    rw [mulVec_packMat_eq_sum, mulVec_packMat_eq_sum]
    ext p
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.zero_apply]
    have hX0 : ∀ i : Fin m, (leftRowBlock A i).mulVec (X i) p = (leftRowBlock A i).mulVec (X₀ i) p := by
      intro i
      have hi : (leftRowBlock A i).mulVec (X i - X₀ i) = 0 := hX i
      rw [Matrix.mulVec_sub, sub_eq_zero] at hi
      exact congrFun hi p
    have hY0 : ∀ j : Fin m, (rightRowBlock A j).mulVec (Y j) p = (rightRowBlock A j).mulVec (Y₀ j) p := by
      intro j
      have hj : (rightRowBlock A j).mulVec (Y j - Y₀ j) = 0 := hY j
      rw [Matrix.mulVec_sub, sub_eq_zero] at hj
      exact congrFun hj p
    simp [hX0, hY0]
  rw [sub_eq_zero] at hdiff
  rw [hdiff, hsol]

/-- **`[ADVANCE 1D]` Binary-to-Extension (`𝔽₂ → K`, e.g. `𝔽₄`) Base-Change Surjectivity:**
Given a nonempty binary affine system `A(X, Y) = c` over `ZMod 2` whose individual row blocks
all have `𝔽₂`-rank `≤ r`, over **EVERY** field extension `K / 𝔽₂` (including `𝔽₂` itself and
`𝔽₄ = GaloisField 2 2`), the `K`-extension `A_K(X, Y) = c_K` maps surjectively via
`(X, Y) ↦ X * Yᵀ` onto ALL targets `T ∈ K^{m × m}` whenever `b ≥ m + 2r`! -/
theorem f2_global_affine_ext_surjective_sharp
    {s m r b : ℕ} (hb : m + 2 * r ≤ b)
    (A : Matrix (Fin s) ((Fin m × Fin b) ⊕ (Fin m × Fin b)) (ZMod 2)) (c : Fin s → ZMod 2)
    (X₀ Y₀ : Matrix (Fin m) (Fin b) (ZMod 2)) (hsol : A.mulVec (packMat X₀ Y₀) = c)
    (hL : ∀ i : Fin m, (leftRowBlock A i).rank ≤ r)
    (hR : ∀ j : Fin m, (rightRowBlock A j).rank ≤ r)
    (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (T : Matrix (Fin m) (Fin m) K) :
    ∃ (X Y : Matrix (Fin m) (Fin b) K),
      (A.map (algebraMap (ZMod 2) K)).mulVec (packMat X Y) =
        (fun p => algebraMap (ZMod 2) K (c p)) ∧
      X * Y.transpose = T := by
  let f := algebraMap (ZMod 2) K
  have hsolK : (A.map f).mulVec (packMat (X₀.map f) (Y₀.map f)) = fun p => f (c p) := by
    ext p
    have hp := congrFun hsol p
    rw [← hp]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, packMat, map_sum, map_mul]
    refine Finset.sum_congr rfl fun idx _ => ?_
    cases idx <;> simp
  have hLK : ∀ i : Fin m, (leftRowBlock (A.map f) i).rank ≤ r := by
    intro i
    have heq : leftRowBlock (A.map f) i = (leftRowBlock A i).map f := rfl
    rw [heq]
    exact (matrix_rank_map_le f (leftRowBlock A i)).trans (hL i)
  have hRK : ∀ j : Fin m, (rightRowBlock (A.map f) j).rank ≤ r := by
    intro j
    have heq : rightRowBlock (A.map f) j = (rightRowBlock A j).map f := rfl
    rw [heq]
    exact (matrix_rank_map_le f (rightRowBlock A j)).trans (hR j)
  exact global_affine_bilinear_surjective_sharp hb (A.map f) (fun p => f (c p))
    (X₀.map f) (Y₀.map f) hsolK hLK hRK T

end SchurPeeling

/-! ## Section 3 `[ADVANCE 2]`: Target-Independent (Fixed-`X`) Upper Bound at `b ≥ m + 2r + ⌈log_q m⌉` -/

section FixedLeft

/-- **`[ADVANCE 2A]` Target-Independent (Fixed-`X`) Surjectivity Under the Sharp Union Bound:**
Over any finite field `K` (`|K| = q`), whenever `b ≥ m + 2r` and `m ≤ q ^ (b - (m + 2r) + 1)`
(which holds BOTH at sharp width `b = m + 2r` whenever `m ≤ q`, AND for all `m` whenever
`b ≥ m + 2r + ⌈log_q m⌉`), there exists a **single target-independent** `X` with rows in `u_i + U_i`
such that for **EVERY** target `T : Matrix (Fin m) (Fin m) K`, there exists `Y` with rows in
`v_j + V_j` satisfying `X * Yᵀ = T`! -/
theorem fixed_left_surjective_of_union_bound
    {K : Type*} [Field K] [Fintype K] {m r b : ℕ}
    (hb : m + 2 * r ≤ b)
    (hm_bound : m ≤ (Fintype.card K) ^ (b - (m + 2 * r) + 1))
    (u : Fin m → (Fin b → K)) (U : Fin m → Submodule K (Fin b → K))
    (hU : ∀ i, b - r ≤ finrank K (U i))
    (v : Fin m → (Fin b → K)) (V : Fin m → Submodule K (Fin b → K))
    (hV : ∀ j, b - r ≤ finrank K (V j)) :
    ∃ X : Matrix (Fin m) (Fin b) K,
      (∀ i, X i - u i ∈ U i) ∧
      ∀ T : Matrix (Fin m) (Fin m) K,
        ∃ Y : Matrix (Fin m) (Fin b) K,
          (∀ j, Y j - v j ∈ V j) ∧ X * Y.transpose = T := by
  classical
  let P := dotPairing K b
  have hE : finrank K (Fin b → K) = b := by rw [Module.finrank_pi_fintype]; simp
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  set q := Fintype.card K
  -- Build `x_0, ..., x_{k-1}` linearly independent with `span {x_0, ..., x_{k-1}} ⊓ N_j = ⊥`.
  have hbuild : ∀ (k : ℕ) (hk : k ≤ m), ∃ xs : Fin k → (Fin b → K),
      (∀ t : Fin k, xs t - u ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩ ∈ U ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩) ∧
      finrank K ↥(Submodule.span K (Set.range xs)) = k ∧
      (∀ j : Fin m, Submodule.span K (Set.range xs) ⊓ P.leftAnn (V j) = ⊥) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun t => t.elim0, ?_, fun j => ?_⟩
      · have : Set.range (Fin.elim0 : Fin 0 → (Fin b → K)) = ∅ := Set.range_eq_empty _
        simp [this]
      · have : Set.range (Fin.elim0 : Fin 0 → (Fin b → K)) = ∅ := Set.range_eq_empty _
        simp [this]
    | succ k ih =>
      intro hk
      obtain ⟨xs, hxsU, hxsDim, hxsInf⟩ := ih (Nat.le_of_succ_le hk)
      let W : Submodule K (Fin b → K) := Submodule.span K (Set.range xs)
      have hWdim : finrank K W = k := hxsDim
      let kIdx : Fin m := ⟨k, hk⟩
      let S : Fin m → Submodule K (Fin b → K) := fun j => W ⊔ P.leftAnn (V j)
      have hSdim : ∀ j : Fin m, finrank K (S j) ≤ r + (m - 1) := by
        intro j
        have hNj : finrank K (P.leftAnn (V j)) ≤ r := by
          have := P.finrank_add_finrank_leftAnn (V j)
          have := hV j
          omega
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (P.leftAnn (V j))
        change finrank K ↥(W ⊔ P.leftAnn (V j)) ≤ r + (m - 1)
        omega
      -- Count `|⋃_j S j| < |u kIdx + U kIdx|`.
      let L : Finset (Fin b → K) := Finset.univ.filter fun x => x - u kIdx ∈ U kIdx
      let B : Finset (Fin b → K) := Finset.univ.biUnion fun j : Fin m =>
        Finset.univ.filter fun x => x ∈ S j
      have hLcard : L.card = q ^ (finrank K (U kIdx)) := card_affine_eq_pow_finrank (u kIdx) (U kIdx)
      have hB_lt : B.card < L.card := by
        rw [hLcard]
        by_cases hm1 : m = 1
        · have hk0 : k = 0 := by omega
          have hB1 : B.card ≤ q ^ r := by
            have h0 : B = Finset.univ.filter fun x => x ∈ S ⟨0, by omega⟩ := by
              ext x
              simp only [B, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
              constructor
              · rintro ⟨j, hj⟩
                have : j = ⟨0, by omega⟩ := Fin.ext (by omega)
                rwa [← this]
              · intro hx; exact ⟨⟨0, by omega⟩, hx⟩
            rw [h0, card_submodule_eq_pow_finrank]
            have hNj : finrank K (P.leftAnn (V ⟨0, by omega⟩)) ≤ r := by
              have := P.finrank_add_finrank_leftAnn (V ⟨0, by omega⟩)
              have := hV ⟨0, by omega⟩
              omega
            have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (P.leftAnn (V ⟨0, by omega⟩))
            have hS0 : finrank K (S ⟨0, by omega⟩) ≤ r := by
              change finrank K ↥(W ⊔ P.leftAnn (V ⟨0, by omega⟩)) ≤ r
              omega
            exact Nat.pow_le_pow_right (by omega) hS0
          have hU_ge : r + 1 ≤ finrank K (U kIdx) := by have := hU kIdx; omega
          have hlt1 : q ^ r < q ^ (r + 1) := by
            rw [pow_succ']
            have hpos : 0 < q ^ r := Nat.pos_of_ne_zero (by positivity)
            nlinarith
          exact lt_of_le_of_lt hB1 (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) hU_ge))
        · -- `m ≥ 2`: every `S j` contains `0`, so `|⋃_j S j| ≤ 1 + ∑_j (|S j| - 1) < m * q ^ (r + m - 1)`.
          have hm2 : 2 ≤ m := by omega
          have hB_decomp : B ⊆ insert (0 : Fin b → K)
              (Finset.univ.biUnion fun j : Fin m => (Finset.univ.filter fun x => x ∈ S j).erase 0) := by
            intro x hx
            by_cases hx0 : x = 0
            · subst hx0; exact Finset.mem_insert_self _ _
            · apply Finset.mem_insert_of_mem
              rw [Finset.mem_biUnion] at hx ⊢
              obtain ⟨j, _, hj⟩ := hx
              exact ⟨j, Finset.mem_univ j, Finset.mem_erase.mpr ⟨hx0, hj⟩⟩
          have hB_le : B.card ≤ 1 + m * (q ^ (r + (m - 1)) - 1) := by
            have h1 := (Finset.card_le_card hB_decomp).trans (Finset.card_insert_le _ _)
            have h2 : (Finset.univ.biUnion fun j : Fin m =>
                (Finset.univ.filter fun x => x ∈ S j).erase 0).card ≤
                ∑ j : Fin m, ((Finset.univ.filter fun x => x ∈ S j).erase 0).card :=
              Finset.card_biUnion_le
            have h3 : ∀ j : Fin m,
                ((Finset.univ.filter fun x => x ∈ S j).erase 0).card ≤ q ^ (r + (m - 1)) - 1 := by
              intro j
              have h0mem : (0 : Fin b → K) ∈ Finset.univ.filter fun x => x ∈ S j :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ 0, (S j).zero_mem⟩
              rw [Finset.card_erase_of_mem h0mem, card_submodule_eq_pow_finrank]
              exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (hSdim j)) 1
            have h4 : ∑ j : Fin m, ((Finset.univ.filter fun x => x ∈ S j).erase 0).card ≤
                m * (q ^ (r + (m - 1)) - 1) := by
              calc ∑ j : Fin m, ((Finset.univ.filter fun x => x ∈ S j).erase 0).card
                  ≤ ∑ _j : Fin m, (q ^ (r + (m - 1)) - 1) := Finset.sum_le_sum fun j _ => h3 j
                _ = m * (q ^ (r + (m - 1)) - 1) := by simp
            omega
          have hpow_ge1 : 1 ≤ q ^ (r + (m - 1)) := Nat.one_le_pow _ _ (by omega)
          have hstrict : 1 + m * (q ^ (r + (m - 1)) - 1) < m * q ^ (r + (m - 1)) := by
            have hmul : m * (q ^ (r + (m - 1)) - 1) + m = m * q ^ (r + (m - 1)) := by
              calc m * (q ^ (r + (m - 1)) - 1) + m
                  = m * ((q ^ (r + (m - 1)) - 1) + 1) := by ring
                _ = m * q ^ (r + (m - 1)) := by rw [Nat.sub_add_cancel hpow_ge1]
            omega
          have hmul_le : m * q ^ (r + (m - 1)) ≤ q ^ (finrank K (U kIdx)) := by
            have hexp : b - (m + 2 * r) + 1 + (r + (m - 1)) = b - r := by omega
            calc m * q ^ (r + (m - 1))
                ≤ q ^ (b - (m + 2 * r) + 1) * q ^ (r + (m - 1)) :=
                  Nat.mul_le_mul_right _ hm_bound
              _ = q ^ (b - (m + 2 * r) + 1 + (r + (m - 1))) := (pow_add _ _ _).symm
              _ = q ^ (b - r) := by rw [hexp]
              _ ≤ q ^ (finrank K (U kIdx)) := Nat.pow_le_pow_right (by omega) (hU kIdx)
          omega
      have hne : (L \ B).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact absurd (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp))
          (not_le_of_gt hB_lt)
      obtain ⟨xk, hxk⟩ := hne
      rw [Finset.mem_sdiff] at hxk
      have hxkU : xk - u kIdx ∈ U kIdx := (Finset.mem_filter.mp hxk.1).2
      have hxkNotS : ∀ j : Fin m, xk ∉ W ⊔ P.leftAnn (V j) := by
        intro j hj
        apply hxk.2
        rw [Finset.mem_biUnion]
        exact ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ xk, hj⟩⟩
      have hxkNotW : xk ∉ W := fun hw =>
        hxkNotS kIdx (Submodule.mem_sup_left hw)
      let xs' : Fin (k + 1) → (Fin b → K) := Fin.snoc xs xk
      have hrange : Set.range xs' = Set.range xs ∪ {xk} := by
        ext z
        simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, xs']
        constructor
        · rintro ⟨t, rfl⟩
          refine Fin.lastCases ?_ ?_ t
          · right; simp [Fin.snoc]
          · intro t'; left; exact ⟨t', by simp [Fin.snoc]⟩
        · rintro (⟨t', rfl⟩ | rfl)
          · exact ⟨t'.castSucc, by simp [Fin.snoc]⟩
          · exact ⟨Fin.last k, by simp [Fin.snoc]⟩
      refine ⟨xs', ?_, ?_, ?_⟩
      · intro t
        refine Fin.lastCases ?_ ?_ t
        · simpa [xs', kIdx] using hxkU
        · intro t'; simpa [xs'] using hxsU t'
      · rw [hrange, Submodule.span_union]
        have hinf_bot : W ⊓ Submodule.span K {xk} = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro z ⟨hzW, hzx⟩
          rcases Submodule.mem_span_singleton.mp hzx with ⟨c, rfl⟩
          by_cases hc : c = 0
          · simp [hc]
          · exfalso
            have := W.smul_mem c⁻¹ hzW
            rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
            exact hxkNotW this
        have hxk_ne : xk ≠ 0 := fun h0 => hxkNotW (h0 ▸ W.zero_mem)
        have hdim_x : finrank K ↥(Submodule.span K ({xk} : Set (Fin b → K))) = 1 :=
          finrank_span_singleton hxk_ne
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span K {xk})
        rw [hinf_bot, finrank_bot, add_zero, hdim_x] at hsup
        change finrank K ↥(W ⊔ Submodule.span K {xk}) = k + 1
        omega
      · intro j
        rw [hrange, Submodule.span_union, Submodule.eq_bot_iff]
        intro z ⟨hzW', hzN⟩
        rcases Submodule.mem_sup.mp hzW' with ⟨w₀, hw₀, s, hs, rfl⟩
        rcases Submodule.mem_span_singleton.mp hs with ⟨c, rfl⟩
        by_cases hc : c = 0
        · subst hc
          simp only [zero_smul, add_zero] at hzN ⊢
          have : w₀ ∈ W ⊓ P.leftAnn (V j) := ⟨hw₀, hzN⟩
          rwa [hxsInf j, Submodule.mem_bot] at this
        · exfalso
          have h1 : w₀ + c • xk ∈ W ⊔ P.leftAnn (V j) := Submodule.mem_sup_right hzN
          have h2 : w₀ ∈ W ⊔ P.leftAnn (V j) := Submodule.mem_sup_left hw₀
          have hsub := (W ⊔ P.leftAnn (V j)).sub_mem h1 h2
          rw [add_sub_cancel_left] at hsub
          have hxmem := (W ⊔ P.leftAnn (V j)).smul_mem c⁻¹ hsub
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hxmem
          exact hxkNotS j hxmem
  obtain ⟨X_rows, hXU, hXdim, hXinf⟩ := hbuild m le_rfl
  let X : Matrix (Fin m) (Fin b) K := Matrix.of X_rows
  refine ⟨X, hXU, ?_⟩
  intro T
  let W : Submodule K (Fin b → K) := Submodule.span K (Set.range X_rows)
  -- For each `j`, `w ↦ (fun i => dotProduct (X i) w)` maps `V j` surjectively onto `Fin m → K`!
  have hy_ex : ∀ j : Fin m, ∃ y : Fin b → K,
      y - v j ∈ V j ∧ ∀ i : Fin m, dotProduct (X i) y = T i j := by
    intro j
    let Ψ : V j →ₗ[K] (Fin m → K) :=
      { toFun := fun w i => dotProduct (X i) w.1
        map_add' := fun w₁ w₂ => by ext i; exact dotProduct_add _ _ _
        map_smul' := fun c w => by ext i; exact dotProduct_smul _ _ _ }
    have hΨ_surj : Function.Surjective Ψ := by
      -- Compute `finrank K (LinearMap.ker Ψ)` via `ker Ψ ≃ₗ[K] P.rightAnn (W ⊔ P.leftAnn (V j))`.
      have hker_dim : finrank K (LinearMap.ker Ψ) + m = finrank K (V j) := by
        have hker_eq : finrank K (LinearMap.ker Ψ) =
            finrank K ↥(P.rightAnn (W ⊔ P.leftAnn (V j))) := by
          refine LinearEquiv.finrank_eq
            { toFun := fun z => ⟨z.1.1, by
                rw [P.rightAnn_sup, P.rightAnn_leftAnn, Submodule.mem_inf]
                refine ⟨?_, z.1.2⟩
                rw [NondegenPairing.mem_rightAnn]
                intro x hx
                rw [Submodule.mem_span_range_iff_exists_fun] at hx
                obtain ⟨c, rfl⟩ := hx
                change dotProduct (∑ i : Fin m, c i • X_rows i) z.1.1 = 0
                rw [sum_dotProduct]
                refine Finset.sum_eq_zero fun i _ => ?_
                rw [smul_dotProduct, smul_eq_mul]
                have hi : dotProduct (X i) z.1.1 = 0 := congrFun z.2 i
                rw [show X_rows i = X i from rfl, hi, mul_zero]⟩
              invFun := fun z =>
                have hzW : z.1 ∈ P.rightAnn W := fun w hw => z.2 w (Submodule.mem_sup_left hw)
                have hzV : z.1 ∈ V j := by
                  have h1 : z.1 ∈ P.rightAnn (P.leftAnn (V j)) :=
                    fun x hx => z.2 x (Submodule.mem_sup_right hx)
                  rwa [P.rightAnn_leftAnn (V j)] at h1
                ⟨⟨z.1, hzV⟩, by
                  rw [LinearMap.mem_ker]
                  ext i
                  exact hzW (X_rows i) (Submodule.subset_span ⟨i, rfl⟩)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
        rw [hker_eq]
        have h1 := P.finrank_add_finrank_rightAnn (W ⊔ P.leftAnn (V j))
        have h2 := Submodule.finrank_sup_add_finrank_inf_eq W (P.leftAnn (V j))
        rw [hXinf j, finrank_bot, add_zero] at h2
        have h3 := P.finrank_add_finrank_leftAnn (V j)
        have h4 : finrank K W = m := hXdim
        omega
      have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
      have hrange_top : LinearMap.range Ψ = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hcod : finrank K (Fin m → K) = m := by rw [Module.finrank_pi_fintype]; simp
        omega
      exact LinearMap.range_eq_top.mp hrange_top
    obtain ⟨w, hw⟩ := hΨ_surj (fun i => T i j - dotProduct (X i) (v j))
    refine ⟨v j + w.1, ?_, fun i => ?_⟩
    · simp [w.2]
    · rw [dotProduct_add]
      have hi : dotProduct (X i) w.1 = T i j - dotProduct (X i) (v j) := congrFun hw i
      rw [hi]
      ring
  choose Y_rows hYV hYdot using hy_ex
  refine ⟨Matrix.of Y_rows, hYV, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  exact hYdot j i

/-- **`[ADVANCE 2B]` Target-Independent Fixed-`X` Surjectivity at Sharp Width `b ≥ m + 2r` When `m ≤ q`:** -/
theorem fixed_left_surjective_of_le_card
    {K : Type*} [Field K] [Fintype K] {m r b : ℕ}
    (hb : m + 2 * r ≤ b) (hmq : m ≤ Fintype.card K)
    (u : Fin m → (Fin b → K)) (U : Fin m → Submodule K (Fin b → K))
    (hU : ∀ i, b - r ≤ finrank K (U i))
    (v : Fin m → (Fin b → K)) (V : Fin m → Submodule K (Fin b → K))
    (hV : ∀ j, b - r ≤ finrank K (V j)) :
    ∃ X : Matrix (Fin m) (Fin b) K,
      (∀ i, X i - u i ∈ U i) ∧
      ∀ T : Matrix (Fin m) (Fin m) K,
        ∃ Y : Matrix (Fin m) (Fin b) K,
          (∀ j, Y j - v j ∈ V j) ∧ X * Y.transpose = T := by
  apply fixed_left_surjective_of_union_bound hb _ u U hU v V hV
  have h1 : 1 ≤ b - (m + 2 * r) + 1 := by omega
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  calc m ≤ Fintype.card K := hmq
    _ = (Fintype.card K) ^ 1 := (pow_one _).symm
    _ ≤ (Fintype.card K) ^ (b - (m + 2 * r) + 1) := Nat.pow_le_pow_right hq h1

/-- **`[ADVANCE 2C]` Target-Independent Fixed-`X` Surjectivity at `b ≥ m + 2r + ⌈log_q m⌉`:**
Stated purely in `ℕ`: if `m ≤ q ^ s` and `b ≥ m + 2r + s`, a single target-independent `X`
suffices for all `T ∈ K^{m × m}`. -/
theorem fixed_left_surjective_of_log_slack
    {K : Type*} [Field K] [Fintype K] {m r s b : ℕ}
    (hb : m + 2 * r + s ≤ b) (hms : m ≤ (Fintype.card K) ^ s)
    (u : Fin m → (Fin b → K)) (U : Fin m → Submodule K (Fin b → K))
    (hU : ∀ i, b - r ≤ finrank K (U i))
    (v : Fin m → (Fin b → K)) (V : Fin m → Submodule K (Fin b → K))
    (hV : ∀ j, b - r ≤ finrank K (V j)) :
    ∃ X : Matrix (Fin m) (Fin b) K,
      (∀ i, X i - u i ∈ U i) ∧
      ∀ T : Matrix (Fin m) (Fin m) K,
        ∃ Y : Matrix (Fin m) (Fin b) K,
          (∀ j, Y j - v j ∈ V j) ∧ X * Y.transpose = T := by
  apply fixed_left_surjective_of_union_bound (by omega) _ u U hU v V hV
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  exact hms.trans (Nat.pow_le_pow_right hq (by omega))

end FixedLeft

/-! ## Section 4 `[WALL 1]` & `[WALL 2]`: Sharpness at `b = m + 2r - 1` & Adaptive vs. Fixed-`X` Separation -/

section Walls

/-- **`[WALL 1]` Sharpness Wall at `b = m + 2r - 1` (Identity `I_m` Unattainable):**
For EVERY field `K`, every `m ≥ 1`, and every `r : ℕ`, at width `b = m + 2r - 1`, killing the
first `r` coordinates on every left row and the last `r` coordinates on every right row gives
homogeneous codimension-`r` subspaces `U, V ≤ K^b` (`dim U = dim V = b - r`) such that **every**
`X, Y` with `X i ∈ U` and `Y j ∈ V` satisfies `(X * Yᵀ).rank ≤ m - 1` and hence `X * Yᵀ ≠ 1`. -/
theorem sharp_width_wall_below_m_add_two_r
    (K : Type*) [Field K] {m r : ℕ} (hm : 1 ≤ m) :
    let b := m + 2 * r - 1
    let U : Submodule K (Fin b → K) :=
      { carrier := { x | ∀ t : Fin b, t.1 < r → x t = 0 }
        zero_mem' := fun _ _ => rfl
        add_mem' := fun {x y} hx hy t ht => by simp [hx t ht, hy t ht]
        smul_mem' := fun c {x} hx t ht => by simp [hx t ht] }
    let V : Submodule K (Fin b → K) :=
      { carrier := { y | ∀ t : Fin b, r + (m - 1) ≤ t.1 → y t = 0 }
        zero_mem' := fun _ _ => rfl
        add_mem' := fun {x y} hx hy t ht => by simp [hx t ht, hy t ht]
        smul_mem' := fun c {x} hx t ht => by simp [hx t ht] }
    finrank K U = b - r ∧ finrank K V = b - r ∧
    ∀ (X Y : Matrix (Fin m) (Fin b) K),
      (∀ i, X i ∈ U) → (∀ j, Y j ∈ V) →
      (X * Y.transpose).rank ≤ m - 1 ∧ X * Y.transpose ≠ (1 : Matrix (Fin m) (Fin m) K) := by
  intro b U V
  have hb_eq : b = r + (m - 1) + r := by omega
  have hU_dim : finrank K U = b - r := by
    let φ : (Fin b → K) →ₗ[K] (Fin r → K) :=
      { toFun := fun x t => x ⟨t.1, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hsurj : Function.Surjective φ := by
      intro z
      refine ⟨fun t => if h : t.1 < r then z ⟨t.1, h⟩ else 0, ?_⟩
      ext t; simp [φ, t.2]
    have hker : LinearMap.ker φ = U := by
      ext x
      change φ x = 0 ↔ ∀ t : Fin b, t.1 < r → x t = 0
      constructor
      · intro hx t ht
        exact congrFun hx ⟨t.1, ht⟩
      · intro hx
        ext t
        exact hx ⟨t.1, by omega⟩ t.2
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker,
      Module.finrank_pi_fintype, Module.finrank_pi_fintype] at hrn
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hrn
    omega
  have hV_dim : finrank K V = b - r := by
    let φ : (Fin b → K) →ₗ[K] (Fin r → K) :=
      { toFun := fun y t => y ⟨r + (m - 1) + t.1, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hsurj : Function.Surjective φ := by
      intro z
      refine ⟨fun t => if h : r + (m - 1) ≤ t.1 then z ⟨t.1 - (r + (m - 1)), by omega⟩ else 0, ?_⟩
      ext t
      have hge : r + (m - 1) ≤ r + (m - 1) + t.1 := by omega
      simp [φ, hge]
    have hker : LinearMap.ker φ = V := by
      ext y
      change φ y = 0 ↔ ∀ t : Fin b, r + (m - 1) ≤ t.1 → y t = 0
      constructor
      · intro hy t ht
        have h1 : y ⟨r + (m - 1) + (t.1 - (r + (m - 1))), by omega⟩ = 0 :=
          congrFun hy ⟨t.1 - (r + (m - 1)), by omega⟩
        have heq : (⟨r + (m - 1) + (t.1 - (r + (m - 1))), by omega⟩ : Fin b) = t := by
          apply Fin.ext; dsimp; omega
        rwa [heq] at h1
      · intro hy
        ext t
        exact hy ⟨r + (m - 1) + t.1, by omega⟩ (by dsimp; omega)
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker,
      Module.finrank_pi_fintype, Module.finrank_pi_fintype] at hrn
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hrn
    omega
  refine ⟨hU_dim, hV_dim, ?_⟩
  intro X Y hX hY
  -- Factor `X * Yᵀ = X_mid * Y_midᵀ` through the `m - 1` middle coordinates `t ∈ [r, r + (m - 1))`.
  let X_mid : Matrix (Fin m) (Fin (m - 1)) K := fun i t => X i ⟨r + t.1, by omega⟩
  let Y_mid : Matrix (Fin m) (Fin (m - 1)) K := fun j t => Y j ⟨r + t.1, by omega⟩
  have hfactor : X * Y.transpose = X_mid * Y_mid.transpose := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    -- Every coordinate outside `[r, r + (m - 1))` contributes `0`!
    have hzero_out : ∀ t : Fin b, ¬ (r ≤ t.1 ∧ t.1 < r + (m - 1)) →
        X i t * Y.transpose t j = 0 := by
      intro t ht
      rw [Matrix.transpose_apply]
      by_cases hlt : t.1 < r
      · rw [hX i t hlt, zero_mul]
      · have hge : r + (m - 1) ≤ t.1 := by omega
        rw [hY j t hge, mul_zero]
    let f : Fin (m - 1) ↪ Fin b :=
      ⟨fun t => ⟨r + t.1, by omega⟩, fun t₁ t₂ h => by
        apply Fin.ext
        have hv := congrArg Fin.val h
        dsimp at hv
        omega⟩
    have hsum_eq : ∑ t : Fin b, X i t * Y.transpose t j =
        ∑ t ∈ Finset.univ.map f, X i t * Y.transpose t j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro t _ ht
      apply hzero_out t
      rintro ⟨h1, h2⟩
      apply ht
      rw [Finset.mem_map]
      exact ⟨⟨t.1 - r, by omega⟩, Finset.mem_univ _, Fin.ext (by change r + (t.1 - r) = t.1; omega)⟩
    rw [hsum_eq, Finset.sum_map]
    refine Finset.sum_congr rfl fun t _ => rfl
  have hrk : (X * Y.transpose).rank ≤ m - 1 := by
    rw [hfactor]
    have h1 : (X_mid * Y_mid.transpose).rank ≤ X_mid.rank := Matrix.rank_mul_le_left _ _
    have h2 : X_mid.rank ≤ m - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker X_mid.mulVecLin
      have hdom : finrank K (Fin (m - 1) → K) = m - 1 := by rw [Module.finrank_pi_fintype]; simp
      rw [hdom] at hrn
      change X_mid.rank + finrank K (LinearMap.ker X_mid.mulVecLin) = m - 1 at hrn
      omega
    exact h1.trans h2
  refine ⟨hrk, ?_⟩
  intro heq
  rw [heq] at hrk
  have hid : (1 : Matrix (Fin m) (Fin m) K).rank = m := by
    have hsurj : LinearMap.range (1 : Matrix (Fin m) (Fin m) K).mulVecLin = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro z
      exact ⟨z, by simp⟩
    change finrank K (LinearMap.range (1 : Matrix (Fin m) (Fin m) K).mulVecLin) = m
    rw [hsurj, finrank_top, Module.finrank_pi_fintype]
    simp
  omega

/-- **`[WALL 2A]` Universal Adaptive-vs-Fixed-`X` Separation Wall Over Every Finite Field `𝔽_q`:**
For EVERY finite field `K` (`|K| = q`), at the exact first threshold `m = q + 1, r = 1, b = m + 2`:
Putting all left rows in the shared hyperplane `U = {x | x_{b-1} = 0}` (`dim U = m + 1`) and the
`q + 1` right normals as the `q + 1` projective-line directions `PG(1, q)` inside the `2`-plane
`span {e_0, e_1} ⊆ U`:
1. **NO** single target-independent `X` with rows in `U` hits all targets `T ∈ K^{m × m}`!
2. **YET** by `adaptive_matrix_surjective_sharp`, **EVERY** target `T ∈ K^{m × m}` IS attained
   when `X = X(T)` adapts to `T`! -/
theorem nonadaptive_fixed_left_wall_general
    (K : Type*) [Field K] [Fintype K] :
    let q := Fintype.card K
    let m := q + 1
    let b := m + 2
    let eK := Fintype.equivFin K
    let U : Submodule K (Fin b → K) :=
      { carrier := { x | x (Fin.last (m + 1)) = 0 }
        zero_mem' := rfl
        add_mem' := fun {x y} hx hy => by
          change x (Fin.last (m + 1)) + y (Fin.last (m + 1)) = 0
          rw [show x (Fin.last (m + 1)) = 0 from hx, show y (Fin.last (m + 1)) = 0 from hy, add_zero]
        smul_mem' := fun c {x} hx => by
          change c * x (Fin.last (m + 1)) = 0
          rw [show x (Fin.last (m + 1)) = 0 from hx, mul_zero] }
    let normals : Fin m → (Fin b → K) := fun j =>
      if h : j.1 = 0 then
        Pi.single (M := fun _ : Fin b => K) ⟨0, by omega⟩ 1
      else
        Pi.single (M := fun _ : Fin b => K) ⟨1, by omega⟩ 1 +
          (eK.symm ⟨j.1 - 1, by omega⟩) • Pi.single (M := fun _ : Fin b => K) ⟨0, by omega⟩ 1
    let V : Fin m → Submodule K (Fin b → K) := fun j =>
      { carrier := { y | dotProduct (normals j) y = 0 }
        zero_mem' := by change dotProduct (normals j) 0 = 0; simp
        add_mem' := fun {y₁ y₂} h1 h2 => by
          change dotProduct (normals j) (y₁ + y₂) = 0
          rw [dotProduct_add, show dotProduct (normals j) y₁ = 0 from h1,
            show dotProduct (normals j) y₂ = 0 from h2, add_zero]
        smul_mem' := fun c {y} h1 => by
          change dotProduct (normals j) (c • y) = 0
          rw [dotProduct_smul, show dotProduct (normals j) y = 0 from h1, smul_zero] }
    finrank K U = b - 1 ∧
    (∀ j : Fin m, finrank K (V j) = b - 1) ∧
    (¬ ∃ X : Matrix (Fin m) (Fin b) K,
        (∀ i, X i ∈ U) ∧
        ∀ T : Matrix (Fin m) (Fin m) K,
          ∃ Y : Matrix (Fin m) (Fin b) K, (∀ j, Y j ∈ V j) ∧ X * Y.transpose = T) ∧
    (∀ T : Matrix (Fin m) (Fin m) K,
        ∃ (X Y : Matrix (Fin m) (Fin b) K),
          (∀ i, X i ∈ U) ∧ (∀ j, Y j ∈ V j) ∧ X * Y.transpose = T) := by
  classical
  intro q m b eK U normals V
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hU_dim : finrank K U = b - 1 := by
    let φ : (Fin b → K) →ₗ[K] K := LinearMap.proj (Fin.last (m + 1))
    have hsurj : Function.Surjective φ := fun c => ⟨Pi.single (Fin.last (m + 1)) c, by simp [φ]⟩
    have hker : LinearMap.ker φ = U := by ext x; rfl
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_self,
      Module.finrank_pi_fintype] at hrn
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hrn
    omega
  have hV_dim : ∀ j : Fin m, finrank K (V j) = b - 1 := by
    intro j
    let φ : (Fin b → K) →ₗ[K] K :=
      { toFun := fun y => dotProduct (normals j) y
        map_add' := fun y₁ y₂ => dotProduct_add _ _ _
        map_smul' := fun c y => dotProduct_smul _ _ _ }
    have hsurj : Function.Surjective φ := by
      intro c
      by_cases hj : j.1 = 0
      · refine ⟨Pi.single (M := fun _ : Fin b => K) ⟨0, by omega⟩ c, ?_⟩
        change dotProduct (normals j) (Pi.single (M := fun _ : Fin b => K) ⟨0, by omega⟩ c) = c
        simp only [normals, hj, ↓reduceDIte, dotProduct_single, Pi.single_eq_same, one_mul]
      · refine ⟨Pi.single (M := fun _ : Fin b => K) ⟨1, by omega⟩ c, ?_⟩
        change dotProduct (normals j) (Pi.single (M := fun _ : Fin b => K) ⟨1, by omega⟩ c) = c
        simp only [normals, hj, ↓reduceDIte, dotProduct_single, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Pi.single_eq_same]
        have hne01 : (⟨1, by omega⟩ : Fin b) ≠ ⟨0, by omega⟩ :=
          fun h => Nat.one_ne_zero (congrArg Fin.val h)
        rw [Pi.single_eq_of_ne hne01, mul_zero, add_zero, one_mul]
    have hker : LinearMap.ker φ = V j := by ext y; rfl
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_self,
      Module.finrank_pi_fintype] at hrn
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hrn
    omega
  refine ⟨hU_dim, hV_dim, ?_, ?_⟩
  · -- Part 1: NO single target-independent `X` works!
    rintro ⟨X, hXU, hXall⟩
    let W : Submodule K (Fin b → K) := Submodule.span K (Set.range fun i : Fin m => X i)
    -- Every `W` has `dim W ≤ m`, and `W ≤ U` (`dim U = m + 1`).
    -- Let `P2 = span {e_0, e_1} ≤ U` (`dim P2 = 2`).
    let e0 : Fin b → K := Pi.single ⟨0, by omega⟩ 1
    let e1 : Fin b → K := Pi.single ⟨1, by omega⟩ 1
    let P2 : Submodule K (Fin b → K) := Submodule.span K ({e0, e1} : Set (Fin b → K))
    have hW_le_U : W ≤ U := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hXU i)
    have hP2_le_U : P2 ≤ U := by
      rw [Submodule.span_le]
      rintro z (rfl | rfl)
      · change e0 (Fin.last (m + 1)) = 0
        have hne : Fin.last (m + 1) ≠ (⟨0, by omega⟩ : Fin b) := by
          intro h; have := congrArg Fin.val h; simp at this
        exact Pi.single_eq_of_ne hne 1
      · change e1 (Fin.last (m + 1)) = 0
        have hne : Fin.last (m + 1) ≠ (⟨1, by omega⟩ : Fin b) := by
          intro h; have := congrArg Fin.val h; simp at this
        exact Pi.single_eq_of_ne hne 1
    have hP2_dim : finrank K P2 = 2 := by
      have hlin : LinearIndependent K ![e0, e1] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 := congrFun hc ⟨0, by omega⟩
        have h1 := congrFun hc ⟨1, by omega⟩
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e0, e1] at h0 h1
        have hne01 : (⟨0, by omega⟩ : Fin b) ≠ ⟨1, by omega⟩ :=
          fun h => Nat.zero_ne_one (congrArg Fin.val h)
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne01, Pi.single_eq_of_ne hne01.symm,
          mul_one, mul_zero, add_zero, zero_add] at h0 h1
        intro i
        fin_cases i
        · exact h0
        · exact h1
      have hrange : Set.range ![e0, e1] = {e0, e1} := by
        ext z; simp [or_comm]
      have hdim := finrank_span_eq_card hlin
      rw [hrange] at hdim
      simpa using hdim
    -- Either `finrank K W < m` (then `X` misses `I_m`), OR `finrank K W = m` (then `W ⊓ P2 ≠ ⊥`)!
    by_cases hWlt : finrank K W < m
    · -- `rank X = finrank W < m`, so `X * Yᵀ ≠ 1` for all `Y`!
      obtain ⟨Y, _, hXY⟩ := hXall 1
      -- Actually `X` is `m × b`, and `rowspan X = W`, so `rank (Xᵀ) = finrank W < m`!
      -- Even simpler: since `dim W < m`, `X_rows` are linearly dependent: `∃ λ ≠ 0, ∑ i, λ i • X i = 0`.
      have hdep : ∃ lam : Fin m → K, lam ≠ 0 ∧ ∑ i : Fin m, lam i • X i = 0 := by
        let φ : (Fin m → K) →ₗ[K] W :=
          { toFun := fun lam => ⟨∑ i : Fin m, lam i • X i,
              Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
            map_add' := fun l₁ l₂ => by
              apply Subtype.ext; ext t; simp [add_smul, Finset.sum_add_distrib]
            map_smul' := fun c l => by
              apply Subtype.ext; ext t; simp [Finset.smul_sum, mul_smul] }
        have hker_pos : 0 < finrank K (LinearMap.ker φ) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          have hdom : finrank K (Fin m → K) = m := by rw [Module.finrank_pi_fintype]; simp
          have hle : finrank K (LinearMap.range φ) ≤ finrank K W := Submodule.finrank_le _
          omega
        have hker_ne : LinearMap.ker φ ≠ ⊥ := by
          intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
        obtain ⟨lam, hlam_ker, hlam_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        exact ⟨lam, hlam_ne, congrArg Subtype.val hlam_ker⟩
      obtain ⟨lam, hlam_ne, hlam_sum⟩ := hdep
      have hex_i : ∃ i₀ : Fin m, lam i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hlam_ne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex_i
      have h0 : ∑ i : Fin m, lam i * (X * Y.transpose) i i₀ = 0 := by
        have hdot : dotProduct (∑ i : Fin m, lam i • X i) (Y i₀) = 0 := by
          rw [hlam_sum, zero_dotProduct]
        rw [sum_dotProduct] at hdot
        calc ∑ i : Fin m, lam i * (X * Y.transpose) i i₀
            = ∑ i : Fin m, lam i • dotProduct (X i) (Y i₀) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Matrix.mul_apply, smul_eq_mul]; rfl
          _ = ∑ i : Fin m, dotProduct (lam i • X i) (Y i₀) := by
                refine Finset.sum_congr rfl fun i _ => (smul_dotProduct (lam i) (X i) (Y i₀)).symm
          _ = 0 := hdot
      rw [hXY] at h0
      have h1 : ∑ i : Fin m, lam i * (1 : Matrix (Fin m) (Fin m) K) i i₀ = lam i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hne; simp [Matrix.one_apply_ne hne]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [h1] at h0
      exact hi₀ h0
    · -- `finrank K W ≥ m`, so `finrank (W ⊓ P2) ≥ 1`, hence `∃ v ∈ W ⊓ P2`, `v ≠ 0`!
      have hinf_pos : 1 ≤ finrank K ↥(W ⊓ P2) := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq W P2
        have hleU : W ⊔ P2 ≤ U := sup_le hW_le_U hP2_le_U
        have hdim_sup : finrank K ↥(W ⊔ P2) ≤ finrank K U := Submodule.finrank_mono hleU
        omega
      have hinf_ne : W ⊓ P2 ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hinf_pos; omega
      obtain ⟨z, ⟨hzW, hzP2⟩, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
      -- Express `z = a • e0 + c • e1` with `(a, c) ≠ (0, 0)`.
      have hz_form : ∃ a c : K, a • e0 + c • e1 = z := by
        change z ∈ Submodule.span K ({e0, e1} : Set (Fin b → K)) at hzP2
        rw [Submodule.mem_span_pair] at hzP2
        exact hzP2
      obtain ⟨a, c, rfl⟩ := hz_form
      -- Every nonzero `a • e0 + c • e1` is a nonzero scalar multiple of some `normals j₀`!
      have hhit : ∃ j₀ : Fin m, normals j₀ ∈ W := by
        by_cases hc : c = 0
        · subst hc
          have ha : a ≠ 0 := by intro h0; subst h0; exact hz_ne (by simp)
          refine ⟨⟨0, by omega⟩, ?_⟩
          have h1 : a • e0 ∈ W := by simpa using hzW
          have h2 := W.smul_mem a⁻¹ h1
          rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at h2
          simpa [normals, e0] using h2
        · let α : K := c⁻¹ * a
          let j₀ : Fin m := ⟨(eK α).1 + 1, by have := (eK α).2; omega⟩
          refine ⟨j₀, ?_⟩
          have h2 := W.smul_mem c⁻¹ hzW
          have hnorm : normals j₀ = c⁻¹ • (a • e0 + c • e1) := by
            have hj0_ne : j₀.1 ≠ 0 := by simp [j₀]
            simp only [normals, hj0_ne, ↓reduceDIte]
            have hidx : (⟨j₀.1 - 1, by omega⟩ : Fin q) = eK α := by
              apply Fin.ext; simp [j₀]
            rw [hidx, Equiv.symm_apply_apply]
            ext t
            simp only [α, e0, e1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [mul_add, ← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc, one_mul, ← mul_assoc, add_comm]
          rwa [hnorm]
      obtain ⟨j₀, hj₀W⟩ := hhit
      -- Write `normals j₀ = ∑ i, lam i • X i` with `lam ≠ 0`.
      rw [Submodule.mem_span_range_iff_exists_fun] at hj₀W
      obtain ⟨lam, hlam⟩ := hj₀W
      have hlam_ne : lam ≠ 0 := by
        intro h0; subst h0
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hlam
        by_cases hj : j₀.1 = 0
        · have h := congrFun hlam ⟨0, by omega⟩
          simp only [normals, hj, ↓reduceDIte, Pi.zero_apply, Pi.single_eq_same] at h
          exact zero_ne_one h
        · have h := congrFun hlam ⟨1, by omega⟩
          have hne01 : (⟨1, by omega⟩ : Fin b) ≠ ⟨0, by omega⟩ :=
            fun heq => Nat.one_ne_zero (congrArg Fin.val heq)
          simp only [normals, hj, ↓reduceDIte, Pi.zero_apply, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne hne01, mul_zero, add_zero] at h
          exact zero_ne_one h
      have hex_i : ∃ i₀ : Fin m, lam i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hlam_ne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex_i
      -- Test on the target `T` having `1` at `(i₀, j₀)` and `0` elsewhere!
      let T : Matrix (Fin m) (Fin m) K := fun i j => if i = i₀ ∧ j = j₀ then 1 else 0
      obtain ⟨Y, hYV, hXY⟩ := hXall T
      have hzero : ∑ i : Fin m, lam i * (X * Y.transpose) i j₀ = 0 := by
        have hdot : dotProduct (normals j₀) (Y j₀) = 0 := hYV j₀
        rw [← hlam, sum_dotProduct] at hdot
        calc ∑ i : Fin m, lam i * (X * Y.transpose) i j₀
            = ∑ i : Fin m, lam i • dotProduct (X i) (Y j₀) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Matrix.mul_apply, smul_eq_mul]; rfl
          _ = ∑ i : Fin m, dotProduct (lam i • X i) (Y j₀) := by
                refine Finset.sum_congr rfl fun i _ => (smul_dotProduct (lam i) (X i) (Y j₀)).symm
          _ = 0 := hdot
      rw [hXY] at hzero
      have hval : ∑ i : Fin m, lam i * T i j₀ = lam i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp [T]
        · intro i _ hne; simp [T, hne]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hval] at hzero
      exact hi₀ hzero
  · -- Part 2: Adaptive `X = X(T)` hits EVERY target `T` by `[ADVANCE 1B]`!
    intro T
    obtain ⟨X, Y, hX, hY, hXY⟩ := adaptive_matrix_surjective_sharp (r := 1) (b := b) (by omega)
      (fun _ => 0) (fun _ => U) (fun _ => by omega)
      (fun _ => 0) V (fun j => by rw [hV_dim j]) T
    refine ⟨X, Y, ?_, ?_, hXY⟩
    · intro i; simpa using hX i
    · intro j; simpa using hY j

/-- **`[WALL 2B]` Concrete `𝔽₂` Test-10 Witness (`m = 3, r = 1, b = 5`):**
Direct specialization of `nonadaptive_fixed_left_wall_general` to `ZMod 2`. -/
theorem nonadaptive_fixed_left_wall_f2_m3_r1_b5 :
    let U : Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
      { carrier := { x | x 4 = 0 }
        zero_mem' := rfl
        add_mem' := fun {x y} hx hy => by
          change x 4 + y 4 = 0
          rw [show x 4 = 0 from hx, show y 4 = 0 from hy, add_zero]
        smul_mem' := fun c {x} hx => by
          change c * x 4 = 0
          rw [show x 4 = 0 from hx, mul_zero] }
    let n : Fin 3 → (Fin 5 → ZMod 2) :=
      ![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1 + Pi.single 1 1]
    let V : Fin 3 → Submodule (ZMod 2) (Fin 5 → ZMod 2) := fun j =>
      { carrier := { y | dotProduct (n j) y = 0 }
        zero_mem' := by change dotProduct (n j) 0 = 0; simp
        add_mem' := fun {y₁ y₂} h1 h2 => by
          change dotProduct (n j) (y₁ + y₂) = 0
          rw [dotProduct_add, show dotProduct (n j) y₁ = 0 from h1,
            show dotProduct (n j) y₂ = 0 from h2, add_zero]
        smul_mem' := fun c {y} h1 => by
          change dotProduct (n j) (c • y) = 0
          rw [dotProduct_smul, show dotProduct (n j) y = 0 from h1, smul_zero] }
    (¬ ∃ X : Matrix (Fin 3) (Fin 5) (ZMod 2),
        (∀ i, X i ∈ U) ∧
        ∀ T : Matrix (Fin 3) (Fin 3) (ZMod 2),
          ∃ Y : Matrix (Fin 3) (Fin 5) (ZMod 2), (∀ j, Y j ∈ V j) ∧ X * Y.transpose = T) ∧
    (∀ T : Matrix (Fin 3) (Fin 3) (ZMod 2),
        ∃ (X Y : Matrix (Fin 3) (Fin 5) (ZMod 2)),
          (∀ i, X i ∈ U) ∧ (∀ j, Y j ∈ V j) ∧ X * Y.transpose = T) := by
  intro U n V
  have hU_dim : finrank (ZMod 2) U = 4 := by
    let φ : (Fin 5 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj (4 : Fin 5)
    have hsurj : Function.Surjective φ := fun c => ⟨Pi.single 4 c, by simp [φ]⟩
    have hker : LinearMap.ker φ = U := by ext x; rfl
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_self,
      Module.finrank_pi_fintype] at hrn
    simp at hrn; omega
  have hV_dim : ∀ j : Fin 3, finrank (ZMod 2) (V j) = 4 := by
    intro j
    let φ : (Fin 5 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun y => dotProduct (n j) y
        map_add' := fun y₁ y₂ => dotProduct_add _ _ _
        map_smul' := fun c y => dotProduct_smul _ _ _ }
    have hsurj : Function.Surjective φ := by
      intro c
      fin_cases j
      · exact ⟨Pi.single 0 c, by simp [φ, n]⟩
      · exact ⟨Pi.single 1 c, by simp [φ, n]⟩
      · refine ⟨Pi.single 0 c, ?_⟩
        change dotProduct (Pi.single (0 : Fin 5) (1 : ZMod 2) + Pi.single (1 : Fin 5) (1 : ZMod 2))
          (Pi.single (0 : Fin 5) c) = c
        rw [add_dotProduct, dotProduct_single, dotProduct_single]
        simp
    have hker : LinearMap.ker φ = V j := by ext y; rfl
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_self,
      Module.finrank_pi_fintype] at hrn
    simp at hrn; omega
  constructor
  · -- Direct proof that NO fixed `X` works (any 3-subspace of `U` meets `span {e0, e1}` in `n 0, n 1`, or `n 2`)!
    rintro ⟨X, hXU, hXall⟩
    let W : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) (Set.range fun i : Fin 3 => X i)
    let e0 : Fin 5 → ZMod 2 := Pi.single 0 1
    let e1 : Fin 5 → ZMod 2 := Pi.single 1 1
    let P2 : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) ({e0, e1} : Set (Fin 5 → ZMod 2))
    have hW_le_U : W ≤ U := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hXU i)
    have hP2_le_U : P2 ≤ U := by
      rw [Submodule.span_le]
      rintro z (rfl | rfl)
      · change e0 4 = 0; decide
      · change e1 4 = 0; decide
    have hP2_dim : finrank (ZMod 2) P2 = 2 := by
      have hlin : LinearIndependent (ZMod 2) ![e0, e1] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 := congrFun hc 0
        have h1 := congrFun hc 1
        simp [Fin.sum_univ_two, e0, e1] at h0 h1
        intro i; fin_cases i <;> assumption
      have hrange : Set.range ![e0, e1] = {e0, e1} := by ext z; simp [or_comm]
      have hdim := finrank_span_eq_card hlin
      rw [hrange] at hdim
      simpa using hdim
    by_cases hWlt : finrank (ZMod 2) W < 3
    · obtain ⟨Y, _, hXY⟩ := hXall 1
      have hdep : ∃ lam : Fin 3 → ZMod 2, lam ≠ 0 ∧ ∑ i : Fin 3, lam i • X i = 0 := by
        let φ : (Fin 3 → ZMod 2) →ₗ[ZMod 2] W :=
          { toFun := fun lam => ⟨∑ i : Fin 3, lam i • X i,
              Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
            map_add' := fun l₁ l₂ => by apply Subtype.ext; ext t; simp [add_smul, Finset.sum_add_distrib]
            map_smul' := fun c l => by apply Subtype.ext; ext t; simp [Finset.smul_sum, mul_smul] }
        have hker_pos : 0 < finrank (ZMod 2) (LinearMap.ker φ) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          have hdom : finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := by rw [Module.finrank_pi_fintype]; simp
          have hle : finrank (ZMod 2) (LinearMap.range φ) ≤ finrank (ZMod 2) W := Submodule.finrank_le _
          omega
        have hker_ne : LinearMap.ker φ ≠ ⊥ := by
          intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
        obtain ⟨lam, hlam_ker, hlam_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        exact ⟨lam, hlam_ne, congrArg Subtype.val hlam_ker⟩
      obtain ⟨lam, hlam_ne, hlam_sum⟩ := hdep
      have hex_i : ∃ i₀ : Fin 3, lam i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hlam_ne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex_i
      have h0 : ∑ i : Fin 3, lam i * (X * Y.transpose) i i₀ = 0 := by
        have hdot : dotProduct (∑ i : Fin 3, lam i • X i) (Y i₀) = 0 := by
          rw [hlam_sum, zero_dotProduct]
        rw [sum_dotProduct] at hdot
        calc ∑ i : Fin 3, lam i * (X * Y.transpose) i i₀
            = ∑ i : Fin 3, lam i • dotProduct (X i) (Y i₀) := by
                refine Finset.sum_congr rfl fun i _ => ?_; rw [Matrix.mul_apply, smul_eq_mul]; rfl
          _ = ∑ i : Fin 3, dotProduct (lam i • X i) (Y i₀) := by
                refine Finset.sum_congr rfl fun i _ => (smul_dotProduct (lam i) (X i) (Y i₀)).symm
          _ = 0 := hdot
      rw [hXY] at h0
      have h1 : ∑ i : Fin 3, lam i * (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i i₀ = lam i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hne; simp [Matrix.one_apply_ne hne]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [h1] at h0
      exact hi₀ h0
    · have hinf_pos : 1 ≤ finrank (ZMod 2) ↥(W ⊓ P2) := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq W P2
        have hdim_sup : finrank (ZMod 2) ↥(W ⊔ P2) ≤ finrank (ZMod 2) U :=
          Submodule.finrank_mono (sup_le hW_le_U hP2_le_U)
        omega
      have hinf_ne : W ⊓ P2 ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hinf_pos; omega
      obtain ⟨z, ⟨hzW, hzP2⟩, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
      have hz_form : ∃ a c : ZMod 2, a • e0 + c • e1 = z := by
        change z ∈ Submodule.span (ZMod 2) ({e0, e1} : Set (Fin 5 → ZMod 2)) at hzP2
        rw [Submodule.mem_span_pair] at hzP2
        exact hzP2
      obtain ⟨a, c, rfl⟩ := hz_form
      have hhit : ∃ j₀ : Fin 3, n j₀ ∈ W := by
        fin_cases a <;> fin_cases c
        · exfalso; apply hz_ne; simp only [Fin.zero_eta, Fin.isValue]
          change (0 : ZMod 2) • e0 + (0 : ZMod 2) • e1 = 0
          simp
        · refine ⟨1, ?_⟩
          change (0 : ZMod 2) • e0 + (1 : ZMod 2) • e1 ∈ W at hzW
          simpa [n, e1] using hzW
        · refine ⟨0, ?_⟩
          change (1 : ZMod 2) • e0 + (0 : ZMod 2) • e1 ∈ W at hzW
          simpa [n, e0] using hzW
        · refine ⟨2, ?_⟩
          change (1 : ZMod 2) • e0 + (1 : ZMod 2) • e1 ∈ W at hzW
          simpa [n, e0, e1] using hzW
      obtain ⟨j₀, hj₀W⟩ := hhit
      rw [Submodule.mem_span_range_iff_exists_fun] at hj₀W
      obtain ⟨lam, hlam⟩ := hj₀W
      have hlam_ne : lam ≠ 0 := by
        intro h0; subst h0
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hlam
        fin_cases j₀
        · have h := congrFun hlam 0; simp [n] at h
        · have h := congrFun hlam 1; simp [n] at h
        · have h := congrFun hlam 0; simp [n] at h
      have hex_i : ∃ i₀ : Fin 3, lam i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hlam_ne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex_i
      let T : Matrix (Fin 3) (Fin 3) (ZMod 2) := fun i j => if i = i₀ ∧ j = j₀ then 1 else 0
      obtain ⟨Y, hYV, hXY⟩ := hXall T
      have hzero : ∑ i : Fin 3, lam i * (X * Y.transpose) i j₀ = 0 := by
        have hdot : dotProduct (n j₀) (Y j₀) = 0 := hYV j₀
        rw [← hlam, sum_dotProduct] at hdot
        calc ∑ i : Fin 3, lam i * (X * Y.transpose) i j₀
            = ∑ i : Fin 3, lam i • dotProduct (X i) (Y j₀) := by
                refine Finset.sum_congr rfl fun i _ => ?_; rw [Matrix.mul_apply, smul_eq_mul]; rfl
          _ = ∑ i : Fin 3, dotProduct (lam i • X i) (Y j₀) := by
                refine Finset.sum_congr rfl fun i _ => (smul_dotProduct (lam i) (X i) (Y j₀)).symm
          _ = 0 := hdot
      rw [hXY] at hzero
      have hval : ∑ i : Fin 3, lam i * T i j₀ = lam i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp [T]
        · intro i _ hne; simp [T, hne]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hval] at hzero
      exact hi₀ hzero
  · intro T
    obtain ⟨X, Y, hX, hY, hXY⟩ := adaptive_matrix_surjective_sharp (r := 1) (b := 5) (by omega)
      (fun _ => 0) (fun _ => U) (fun _ => by omega)
      (fun _ => 0) V (fun j => by rw [hV_dim j]) T
    refine ⟨X, Y, ?_, ?_, hXY⟩
    · intro i; simpa using hX i
    · intro j; simpa using hY j

end Walls

/-! ## Section 5 `[ADVANCE 3]`: `2^{r+1}` Encoding-Density & Sheet-Cover Lower Bound -/

section EncodingDensity

/-- Embedding a single left row vector `v : Fin b → ZMod 2` into row `i` of `(X, Y)` (zeros elsewhere). -/
def embedLeftRow {m b : ℕ} (i : Fin m) (v : Fin b → ZMod 2) :
    ((Fin m × Fin b) ⊕ (Fin m × Fin b)) → ZMod 2
  | Sum.inl (i', t) => if i' = i then v t else 0
  | Sum.inr _ => 0

/-- Embedding a single right row vector `v : Fin b → ZMod 2` into row `j` of `(X, Y)` (zeros elsewhere). -/
def embedRightRow {m b : ℕ} (j : Fin m) (v : Fin b → ZMod 2) :
    ((Fin m × Fin b) ⊕ (Fin m × Fin b)) → ZMod 2
  | Sum.inl _ => 0
  | Sum.inr (j', t) => if j' = j then v t else 0

lemma mulVec_embedLeftRow {s m b : ℕ}
    (A : Matrix (Fin s) ((Fin m × Fin b) ⊕ (Fin m × Fin b)) (ZMod 2))
    (i : Fin m) (v : Fin b → ZMod 2) :
    A.mulVec (embedLeftRow i v) = (leftRowBlock A i).mulVec v := by
  ext p
  simp only [Matrix.mulVec, dotProduct, embedLeftRow, leftRowBlock, Fintype.sum_sum_type,
    Fintype.sum_prod_type, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma mulVec_embedRightRow {s m b : ℕ}
    (A : Matrix (Fin s) ((Fin m × Fin b) ⊕ (Fin m × Fin b)) (ZMod 2))
    (j : Fin m) (v : Fin b → ZMod 2) :
    A.mulVec (embedRightRow j v) = (rightRowBlock A j).mulVec v := by
  ext p
  simp only [Matrix.mulVec, dotProduct, embedRightRow, rightRowBlock, Fintype.sum_sum_type,
    Fintype.sum_prod_type, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **`[ADVANCE 3A]` Row-Rank & Boolean-Density Bound for Any Fiber-Avoiding Binary Sheet:**
Let `b ≥ m + 2r`, `K / 𝔽₂` be ANY field extension (e.g. `𝔽₂` or `𝔽₄`), and `T ∈ K^{m × m}` be
ANY target matrix. For ANY nonempty binary affine sheet `W = {(X, Y) | A *ᵥ packMat X Y = c}`
whose `K`-extension avoids the matrix fiber `{X * Yᵀ = T}`:
1. Some individual left or right row block of `A` has `𝔽₂`-rank `≥ r + 1`;
2. The full constraint matrix `A` has `𝔽₂`-rank `≥ r + 1`;
3. The Boolean sheet has cardinality `≤ 2 ^ (2 * m * b - (r + 1))` (density `≤ 2^{-(r+1)}`)! -/
theorem bilinear_ksound_sheet_rank_and_card
    {s m r b : ℕ} (hb : m + 2 * r ≤ b)
    (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (T : Matrix (Fin m) (Fin m) K)
    (A : Matrix (Fin s) ((Fin m × Fin b) ⊕ (Fin m × Fin b)) (ZMod 2))
    (c : Fin s → ZMod 2)
    (hnonempty : ∃ X₀ Y₀ : Matrix (Fin m) (Fin b) (ZMod 2), A.mulVec (packMat X₀ Y₀) = c)
    (havoid : ∀ (X Y : Matrix (Fin m) (Fin b) K),
      (A.map (algebraMap (ZMod 2) K)).mulVec (packMat X Y) =
        (fun p => algebraMap (ZMod 2) K (c p)) →
      X * Y.transpose ≠ T) :
    ((∃ i : Fin m, r + 1 ≤ (leftRowBlock A i).rank) ∨
      (∃ j : Fin m, r + 1 ≤ (rightRowBlock A j).rank)) ∧
    r + 1 ≤ A.rank ∧
    (Finset.univ.filter fun z : ((Fin m × Fin b) ⊕ (Fin m × Fin b)) → ZMod 2 =>
      A.mulVec z = c).card ≤ 2 ^ (2 * m * b - (r + 1)) := by
  obtain ⟨X₀, Y₀, hsol⟩ := hnonempty
  have hblk : (∃ i : Fin m, r + 1 ≤ (leftRowBlock A i).rank) ∨
      (∃ j : Fin m, r + 1 ≤ (rightRowBlock A j).rank) := by
    by_contra hall
    push Not at hall
    have hL : ∀ i : Fin m, (leftRowBlock A i).rank ≤ r := fun i => Nat.lt_succ_iff.mp (hall.1 i)
    have hR : ∀ j : Fin m, (rightRowBlock A j).rank ≤ r := fun j => Nat.lt_succ_iff.mp (hall.2 j)
    obtain ⟨X, Y, hmem, hXY⟩ := f2_global_affine_ext_surjective_sharp hb A c X₀ Y₀ hsol hL hR K T
    exact havoid X Y hmem hXY
  have hrankA : r + 1 ≤ A.rank := by
    rcases hblk with ⟨i, hi⟩ | ⟨j, hj⟩
    · refine hi.trans (Submodule.finrank_mono ?_)
      rintro y ⟨v, rfl⟩
      exact ⟨embedLeftRow i v, mulVec_embedLeftRow A i v⟩
    · refine hj.trans (Submodule.finrank_mono ?_)
      rintro y ⟨v, rfl⟩
      exact ⟨embedRightRow j v, mulVec_embedRightRow A j v⟩
  have hcard : (Finset.univ.filter fun z : ((Fin m × Fin b) ⊕ (Fin m × Fin b)) → ZMod 2 =>
      A.mulVec z = c).card ≤ 2 ^ (2 * m * b - (r + 1)) := by
    classical
    let z₀ := packMat X₀ Y₀
    have hset : (Finset.univ.filter fun z => A.mulVec z = c) =
        (Finset.univ.filter fun v => v ∈ LinearMap.ker A.mulVecLin).image (fun v => z₀ + v) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, LinearMap.mem_ker]
      constructor
      · intro hz
        refine ⟨z - z₀, ?_, add_sub_cancel z₀ z⟩
        change A.mulVec (z - z₀) = 0
        rw [Matrix.mulVec_sub, hz, hsol, sub_self]
      · rintro ⟨v, hv, rfl⟩
        rw [Matrix.mulVec_add, hsol, show A.mulVec v = 0 from hv, add_zero]
    rw [hset, Finset.card_image_of_injective _ (add_right_injective z₀)]
    have h1 : (Finset.univ.filter fun v => v ∈ LinearMap.ker A.mulVecLin).card =
        Fintype.card (LinearMap.ker A.mulVecLin) :=
      (Fintype.card_subtype (fun v => v ∈ LinearMap.ker A.mulVecLin)).symm
    rw [h1]
    have h2 := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker A.mulVecLin)
    rw [h2, ZMod.card]
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hdom : finrank (ZMod 2) (((Fin m × Fin b) ⊕ (Fin m × Fin b)) → ZMod 2) = 2 * m * b := by
      rw [Module.finrank_pi_fintype]
      simp [Fintype.card_sum, Fintype.card_prod]
      ring
    rw [hdom] at hrn
    change A.rank + finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = 2 * m * b at hrn
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨hblk, hrankA, hcard⟩

/-- **`[ADVANCE 3B]` `2^{r + 1}` Boolean-Cube Sheet-Cover Lower Bound (Zero Logarithmic Loss):**
If a finite family of binary affine sheets covers the Boolean cube `((Fin m × Fin b) ⊕ (Fin m × Fin b)) → 𝔽₂`
(with `1 ≤ m` and `b ≥ m + 2r`), and each sheet has cardinality `≤ 2 ^ (2 * m * b - (r + 1))`
(as certified by `bilinear_ksound_sheet_rank_and_card` whenever each sheet avoids some target fiber
over some extension `K_α / 𝔽₂`), then the cover MUST contain **at least `2 ^ (r + 1)` sheets**! -/
theorem bilinear_ksound_cover_card_ge_two_pow
    {m r b : ℕ} (hm : 1 ≤ m) (hb : m + 2 * r ≤ b)
    {ι : Type*} (I : Finset ι)
    (sheetOf : ι → Finset (((Fin m × Fin b) ⊕ (Fin m × Fin b)) → ZMod 2))
    (hsize : ∀ α ∈ I, (sheetOf α).card ≤ 2 ^ (2 * m * b - (r + 1)))
    (hcover : ∀ z : ((Fin m × Fin b) ⊕ (Fin m × Fin b)) → ZMod 2, ∃ α ∈ I, z ∈ sheetOf α) :
    2 ^ (r + 1) ≤ I.card := by
  have htot : (Finset.univ : Finset (((Fin m × Fin b) ⊕ (Fin m × Fin b)) → ZMod 2)).card =
      2 ^ (2 * m * b) := by
    rw [Finset.card_univ, Fintype.card_pi]
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin]
    congr 1; ring
  have hsub : (Finset.univ : Finset (((Fin m × Fin b) ⊕ (Fin m × Fin b)) → ZMod 2)) ⊆
      I.biUnion sheetOf := by
    intro z _
    obtain ⟨α, hα, hz⟩ := hcover z
    exact Finset.mem_biUnion.mpr ⟨α, hα, hz⟩
  have hle1 : 2 ^ (2 * m * b) ≤ ∑ α ∈ I, (sheetOf α).card := by
    rw [← htot]
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hle2 : ∑ α ∈ I, (sheetOf α).card ≤ I.card * 2 ^ (2 * m * b - (r + 1)) := by
    calc ∑ α ∈ I, (sheetOf α).card ≤ ∑ _α ∈ I, 2 ^ (2 * m * b - (r + 1)) := Finset.sum_le_sum hsize
      _ = I.card * 2 ^ (2 * m * b - (r + 1)) := by rw [Finset.sum_const, smul_eq_mul]
  have hr_le : r + 1 ≤ 2 * m * b := by nlinarith
  have hpow : 2 ^ (2 * m * b) = 2 ^ (r + 1) * 2 ^ (2 * m * b - (r + 1)) := by
    rw [← pow_add]; congr 1; omega
  have hmul : 2 ^ (r + 1) * 2 ^ (2 * m * b - (r + 1)) ≤ I.card * 2 ^ (2 * m * b - (r + 1)) := by
    rw [← hpow]; exact hle1.trans hle2
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- **`[ADVANCE 3C]` End-to-End `2^{⌊(b - m)/2⌋ + 1}` Sheet-Cover Theorem:**
Directly combines `bilinear_ksound_sheet_rank_and_card` and `bilinear_ksound_cover_card_ge_two_pow`
for a family of binary affine sheets `(A_α, c_α)` where each sheet `α ∈ I` avoids some
(possibly sheet-dependent) target fiber `T_α` over a fixed extension `K / 𝔽₂` (e.g. `𝔽₄`,
for `m ≥ 1`). -/
theorem bilinear_ksound_affine_cover_lower_bound
    {m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b)
    (K : Type*) [Field K] [Algebra (ZMod 2) K]
    {ι : Type*} (I : Finset ι)
    (sOf : ι → ℕ)
    (AOf : ∀ α, Matrix (Fin (sOf α)) ((Fin m × Fin b) ⊕ (Fin m × Fin b)) (ZMod 2))
    (cOf : ∀ α, Fin (sOf α) → ZMod 2)
    (TOf : ι → Matrix (Fin m) (Fin m) K)
    (hnonempty : ∀ α ∈ I, ∃ X₀ Y₀ : Matrix (Fin m) (Fin b) (ZMod 2),
      (AOf α).mulVec (packMat X₀ Y₀) = cOf α)
    (havoid : ∀ α ∈ I, ∀ (X Y : Matrix (Fin m) (Fin b) K),
      ((AOf α).map (algebraMap (ZMod 2) K)).mulVec (packMat X Y) =
        (fun p => algebraMap (ZMod 2) K (cOf α p)) →
      X * Y.transpose ≠ TOf α)
    (hcover : ∀ z : ((Fin m × Fin b) ⊕ (Fin m × Fin b)) → ZMod 2,
      ∃ α ∈ I, (AOf α).mulVec z = cOf α) :
    2 ^ ((b - m) / 2 + 1) ≤ I.card := by
  let r := (b - m) / 2
  have hb : m + 2 * r ≤ b := by omega
  apply bilinear_ksound_cover_card_ge_two_pow hm hb I
    (fun α => Finset.univ.filter fun z => (AOf α).mulVec z = cOf α)
  · intro α hα
    exact (bilinear_ksound_sheet_rank_and_card hb K (TOf α) (AOf α) (cOf α)
      (hnonempty α hα) (havoid α hα)).2.2
  · intro z
    obtain ⟨α, hα, hz⟩ := hcover z
    exact ⟨α, hα, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩

end EncodingDensity

end RhoFloor.Frontier.Track10
