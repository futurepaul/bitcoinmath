module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic
public import RhoFloor.Frontier.Track23

/-!
# Track 30: Beyond the Track 23 `MM_n` Frontier — Coset Dickson (`d_mix`), Off-Diagonal & Coupled Diagonal Compression Beyond `h = n²` (`f2MatSq`), Tight Rank-`r` Affine Degree-4 Peeling, & Exact Rim Walls

Self-contained Lean 4 formalization importing strictly `Mathlib.*` and `RhoFloor.Frontier.Track23`
(zero Era-1/2 shards; standard Lean logic only).

## Overview
1. **Section 1 — Coset Dickson Cross-Polar Rank & Affine-Shifted Bridges:**
   - `coset_dickson_cross_polar_rank_le_two`: On any coupled split `(p₁, p₂)` (`Λ ≠ 0` allowed),
     every quarter-weight `f(A, B) = g(A, B) + h(B)` (`IsDegLe 2 g`, arbitrary-degree `h(B)`) has
     cross-polar `𝔽₂` rank `≤ 2` with zero cuts (`r + rank(ψ) ≤ 1 ⇒ rank(φ) ≤ 2r + rank(ψ) ≤ 2`).
   - `pureB_cross_polar_zero` / `aff_mul_pureB_cross_polar_rank_le_one` (and `A`-anchored duals):
     `Pure_B` has cross-polar rank `0`; individual `Aff · Pure_B` gates have cross-polar rank `≤ 1`.
   - `cross_polar_rect_tensor_rank_le_B` / `_A`, `separable_polarForm_affine_tensor_rank_le`.
2. **Section 2 — Front A (`d_mix` Sharpening & Explicit Separation):**
   - `track30_pureB_prep_mc_f2mm` & `track30_pureA_prep_mc_f2mm`: One-sided arbitrary-degree `Pure_B`
     (resp. `Pure_A`) preprocessing + individual `Aff · Pure_B` (resp. `Aff · Pure_A`) + deg-3 gates
     with deg-`≤ 3` operands yield `n - Nat.sqrt (mixedCubicSpanDimB/A C.program)` (individual
     `Aff · Pure_B` gates have rank-`≤ 1` cross-polar form, though mixed terms like `a₀ b₀ b₁` may
     still enter `mixedCubicSpanDimB`).
   - `track30_deg3_mc_f2mm_d_mix`: For all deg-`≤ 3` circuits computing `f2MM n`,
     `f2MMTensorRank (n - Nat.sqrt (d_mix C.program)) ≤ 3150 * C.mcSize`.
   - `track30_pureB_separation_exceeds_nsq`: Explicit deg-3 circuit (`n ≥ 2`, `n²` pure-`B` cubic
     preprocessing wires unused by outputs) with `cubicSpanDim ≥ n²` vs `d_mix = 0`.
3. **Section 3 — Front A Rim Walls (`30A`, `30B`, `30C`):**
   - `wall30A_coupling_asymmetry_pureA` (`a₀ a₂ (a₁ + a₃)`, `wt = 32/256`, `rk ≥ 6`) &
     `wall30A_coupling_asymmetry_quadA_linB` (`(a₀ a₁ + a₂ a₃) b₀`, `wt = 48/256`, `rk ≥ 4`) at `Λ = I`.
   - `wall30B_product_subspace_uncoupled_cut`: Quarter-weight `(a₀ + b₀) ∑_{i=1}^k a_i b_i` collapses
     in 1 coupled cut, while every single uncoupled hyperplane leaves cross-polar rank `≥ k - 1`.
   - `wall30C_linear_span_trap_affA_quadB`: Quarter-weight `b₀ ∑_{i=1}^k a_i b_i` has cross-polar rank `k`.
4. **Section 4 — Front B1 (Asymmetric `(h_A, h_B)`, Off-Diagonal `5/4 n²` & Block-Orthogonal `7/6 n²`
   Diagonal Compression, `f2MatSq`, & Wall `30D`):**
   - `asymmetric_rect_extraction_sharp` / `_square_`: Exact condition `⌊h_A / D⌋ + ⌊h_B / D⌋ < D`;
     `wall30D_balanced_product_annihilation` at `h_A = h_B = n² / 2`.
   - `offdiag_diagonal_extraction_beyond_nsq` (`J(A, B) = [[0, A], [B, 0]]` + Track 23): Extracts
     `MM_{n / 2 - Nat.sqrt h₀}` (`c > 0 ↔ h₀ < (n / 2)^2`, diagonal codim `n² + codim U` up to `5/4 n²`).
   - `coupled_diagonal_extraction_beyond_nsq`: Companion `P * T = 0` extraction of
     `MM_{n / 2 - Nat.sqrt (3 * h₀ / 2)}` (`c > 0 ↔ 3 * h₀ < 2 * (n / 2)^2`, up to `7/6 n²`).
   - `wall30D_diagonal_nilpotent_annihilation`: Nilpotent block wall at `codim = ⌈3n²/4⌉`.
   - `track30_deg3_matsq_sharp_quarter_nsq` & `track30_deg3_matsq_beyond_nsq`: Deg-3 `f2MatSq n` bounds.
5. **Section 5 — Front B2 (Tight Rank-`r` Affine Degree-4 Peeling & Wall `30E`):**
   - `radical_free_quad_affine_const_codim_le` & `tight_symp_half_rank_affine_collapse`: Radical-free
     quadratics of half-rank `≤ r` (both Arf `0` and `1`) collapse to constant on an affine subspace
     of codim `≤ r`, and `HasTightSympHalfRankLe r` is invariant under affine restrictions.
   - `track30_tight_rank_bounded_deg4_beyond_track23` & `track30_rank2_quad_factor_deg4_zero_d3_penalty`:
     Codimension budget `d₂ + (r - 1) d₃` (zero `d₃` penalty at `r = 1`), compared with Track 23
     (`d₂ + r d₃` on a broader factor class) and Track 12 (`2 d₂ + (r - 1) d₃` with multiplier `2`).
   - `wall30E_deg4_quarter_weight_dichotomy`: `f_k = (∑_{i=1}^k a_i b_i)(∑_{i=1}^k c_i d_i)` has
     sub-quarter weight, resists every affine codim-`< k` subspace from `IsDegLe 3`, and has
     `polarForm` separable rank `≥ k²`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track30

open scoped BigOperators Matrix
open Module Submodule
open RhoFloor.Frontier.Track23

/-! ## Section 1: Coset Dickson Cross-Polar Rank Theorem & Affine-Shifted Cross-Polar Bridges -/

section CosetDicksonAndBridges

/-- Cardinality of any finite-dimensional `𝔽₂`-vector space equals `2 ^ finrank`. -/
lemma card_eq_two_pow_finrank (E : Type*) [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] [Fintype E] :
    Fintype.card E = 2 ^ finrank (ZMod 2) E := by
  let b := Module.finBasis (ZMod 2) E
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Any bilinear map `φ : E₂ →ₗ (E₁ →ₗ 𝔽₂)` with `finrank (range φ) ≤ R` has separable rank `≤ R`. -/
lemma bilinear_hetero_separable_of_finrank_range_le
    {E₁ E₂ : Type*} [AddCommGroup E₁] [Module (ZMod 2) E₁] [FiniteDimensional (ZMod 2) E₁]
    [AddCommGroup E₂] [Module (ZMod 2) E₂] [FiniteDimensional (ZMod 2) E₂]
    {R : ℕ} (φ : E₂ →ₗ[ZMod 2] (E₁ →ₗ[ZMod 2] ZMod 2))
    (hrk : finrank (ZMod 2) (LinearMap.range φ) ≤ R) :
    ∃ (u : Fin R → E₁ → ZMod 2) (v : Fin R → E₂ → ZMod 2),
      ∀ x y, φ y x = ∑ i : Fin R, u i x * v i y := by
  set r := finrank (ZMod 2) (LinearMap.range φ)
  have : Module.Free (ZMod 2) (LinearMap.range φ) :=
    Module.Free.of_divisionRing (ZMod 2) (LinearMap.range φ)
  let b : Module.Basis (Fin r) (ZMod 2) (LinearMap.range φ) := Module.finBasis (ZMod 2) _
  let u : Fin R → E₁ → ZMod 2 := fun i x =>
    if h : i.1 < r then (b ⟨i.1, h⟩).1 x else 0
  let v : Fin R → E₂ → ZMod 2 := fun i y =>
    if h : i.1 < r then b.repr ⟨φ y, ⟨y, rfl⟩⟩ ⟨i.1, h⟩ else 0
  refine ⟨u, v, fun x y => ?_⟩
  have hrepr : (⟨φ y, ⟨y, rfl⟩⟩ : LinearMap.range φ) =
      ∑ j : Fin r, b.repr ⟨φ y, ⟨y, rfl⟩⟩ j • b j := (b.sum_repr _).symm
  have hφy : φ y = ∑ j : Fin r, b.repr ⟨φ y, ⟨y, rfl⟩⟩ j • (b j).1 := by
    have := congrArg Subtype.val hrepr
    simpa only [Submodule.coe_sum, SetLike.val_smul] using this
  have hφyx : φ y x = ∑ j : Fin r, (b j).1 x * b.repr ⟨φ y, ⟨y, rfl⟩⟩ j := by
    conv_lhs => rw [hφy]
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_apply, smul_eq_mul, mul_comm]
  rw [hφyx]
  symm
  calc ∑ i : Fin R, u i x * v i y
      = ∑ i ∈ Finset.univ.filter (fun i : Fin R => i.1 < r), u i x * v i y := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [u, hi]
    _ = ∑ j : Fin r, (b j).1 x * b.repr ⟨φ y, ⟨y, rfl⟩⟩ j := by
        refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j _; exact ⟨⟨j.1, lt_of_lt_of_le j.isLt hrk⟩, by simp [j.isLt], Fin.ext rfl⟩
        · intro i hi; have hlt : i.1 < r := (Finset.mem_filter.mp hi).2; simp [u, v, hlt]

/-- Restriction of dual functionals from `E` to a subspace `K ≤ E` is surjective over a field. -/
lemma dual_restrict_surjective {K_f E : Type*} [Field K_f] [AddCommGroup E] [Module K_f E]
    (K : Submodule K_f E) :
    Function.Surjective
      ({ toFun := fun (α : E →ₗ[K_f] K_f) => α.comp K.subtype
         map_add' := fun _ _ => LinearMap.ext fun _ => rfl
         map_smul' := fun _ _ => LinearMap.ext fun _ => rfl } :
        (E →ₗ[K_f] K_f) →ₗ[K_f] (K →ₗ[K_f] K_f)) := by
  intro α
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl K
  refine ⟨α.comp (Submodule.projectionOnto K C hC), ?_⟩
  ext x
  change α (Submodule.projectionOnto K C hC x.1) = α x
  rw [Submodule.projectionOnto_apply_left hC x]

/-- **`[FLAGSHIP — COSET DICKSON CROSS-POLAR RANK THEOREM]`:**
Let `E₁, E₂` be finite-dimensional `𝔽₂`-vector spaces, and let `F : E₁ × E₂ → ZMod 2` satisfy
quarter-weight `4 * wtZ2 F ≤ Fintype.card (E₁ × E₂)` and `F (x, y) = G (x, y) + H y` where
`IsDegLe 2 G` and `H : E₂ → ZMod 2` is an **arbitrary-degree** pure-`E₂` function.
Then the cross-polar form `(x, y) ↦ polarForm F (x, 0) (0, y)` has `𝔽₂` bilinear rank `≤ 2`
(with ZERO cuts!).

Proof core: On each `y`-coset, `walshZ2(f_y)² = 2^{d₁} ∑_{a ∈ ker B_q} (-1)^{ℓ_q(a) + ψ(y)(a)}`,
which equals `2^{2 d₁ - 2 r}` on the affine fiber `S = {y | ψ y = ℓ_q}` and `0` off `S`.
Quarter-weight forces `2^{d₁ + d₂ - 1} ≤ |S| · 2^{d₁ - r} ≤ 2^{d₂ - rk(ψ) + d₁ - r}`, hence
`r + rk(ψ) ≤ 1`, and therefore `rk(φ) ≤ 2 r + rk(ψ) ≤ 2`! -/
theorem coset_dickson_cross_polar_rank_le_two
    {E₁ E₂ : Type*} [AddCommGroup E₁] [Module (ZMod 2) E₁] [FiniteDimensional (ZMod 2) E₁] [Fintype E₁]
    [AddCommGroup E₂] [Module (ZMod 2) E₂] [FiniteDimensional (ZMod 2) E₂] [Fintype E₂]
    {F G : E₁ × E₂ → ZMod 2} {H : E₂ → ZMod 2}
    (hG : IsDegLe 2 G)
    (hF : ∀ x y, F (x, y) = G (x, y) + H y)
    (hwt : 4 * wtZ2 F ≤ Fintype.card (E₁ × E₂)) :
    ∃ (u : Fin 2 → E₁ → ZMod 2) (v : Fin 2 → E₂ → ZMod 2),
      ∀ x y, polarForm F (x, 0) (0, y) = ∑ r : Fin 2, u r x * v r y := by
  classical
  set d₁ : ℕ := finrank (ZMod 2) E₁
  set d₂ : ℕ := finrank (ZMod 2) E₂
  have hcard1 : Fintype.card E₁ = 2 ^ d₁ := card_eq_two_pow_finrank E₁
  have hcard2 : Fintype.card E₂ = 2 ^ d₂ := card_eq_two_pow_finrank E₂
  obtain ⟨BG, hBG⟩ := polarForm_bilinear hG
  -- Cross-polar bilinear map `φ : E₂ →ₗ (E₁ →ₗ 𝔽₂)` and quadratic slice `q(x) = G(x, 0)`.
  let φ : E₂ →ₗ[ZMod 2] (E₁ →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun y =>
        { toFun := fun x => BG (x, 0) (0, y)
          map_add' := fun x₁ x₂ => by
            have h := map_add BG (x₁, (0 : E₂)) (x₂, (0 : E₂))
            simpa [Prod.mk_add_mk] using LinearMap.congr_fun h (0, y)
          map_smul' := fun c x => by
            have h := map_smul BG c (x, (0 : E₂))
            simpa [Prod.smul_mk] using LinearMap.congr_fun h (0, y) }
      map_add' := fun y₁ y₂ => LinearMap.ext fun x => by
        have h := map_add (BG (x, (0 : E₂))) (0, y₁) (0, y₂)
        simpa [Prod.mk_add_mk] using h
      map_smul' := fun c y => LinearMap.ext fun x => by
        have h := map_smul (BG (x, (0 : E₂))) c (0, y)
        simpa [Prod.smul_mk] using h }
  have hpfF_eq_φ : ∀ x y, polarForm F (x, 0) (0, y) = φ y x := fun x y => by
    change F ((x, 0) + (0, y)) + F (x, 0) + F (0, y) + F (0, 0) = BG (x, 0) (0, y)
    rw [hBG (x, 0) (0, y)]
    simp only [Prod.mk_add_mk, add_zero, zero_add, polarForm, hF]
    calc G (x, y) + H y + (G (x, 0) + H 0) + (G (0, y) + H y) + (G (0, 0) + H 0)
        = G (x, y) + G (x, 0) + G (0, y) + G (0, 0) + (H y + H y) + (H 0 + H 0) := by ring
      _ = G (x, y) + G (x, 0) + G (0, y) + G (0, 0) := by
            rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  -- Quadratic polar form `Bq` on `E₁` for `q(x) := G (x, 0)`.
  let q : E₁ → ZMod 2 := fun x => G (x, 0)
  let Bq : E₁ →ₗ[ZMod 2] (E₁ →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun a =>
        { toFun := fun x => BG (a, 0) (x, 0)
          map_add' := fun x₁ x₂ => by
            have h := map_add (BG (a, (0 : E₂))) (x₁, (0 : E₂)) (x₂, (0 : E₂))
            simpa [Prod.mk_add_mk] using h
          map_smul' := fun c x => by
            have h := map_smul (BG (a, (0 : E₂))) c (x, (0 : E₂))
            simpa [Prod.smul_mk] using h }
      map_add' := fun a₁ a₂ => LinearMap.ext fun x => by
        have h := map_add BG (a₁, (0 : E₂)) (a₂, (0 : E₂))
        simpa [Prod.mk_add_mk] using LinearMap.congr_fun h (x, 0)
      map_smul' := fun c a => LinearMap.ext fun x => by
        have h := map_smul BG c (a, (0 : E₂))
        simpa [Prod.smul_mk] using LinearMap.congr_fun h (x, 0) }
  have hBq_pf : ∀ a x, Bq a x = polarForm q a x := fun a x => by
    change BG (a, 0) (x, 0) = _
    rw [hBG (a, 0) (x, 0)]
    simp [polarForm, q]; rfl
  have hBq_alt : ∀ a, Bq a a = 0 := fun a => by rw [hBq_pf, polarForm_self]
  have hBq_even : Even (finrank (ZMod 2) (LinearMap.range Bq)) :=
    even_finrank_range_alternating d₁ rfl Bq hBq_alt
  rcases hBq_even with ⟨r, hr_eq⟩
  let K : Submodule (ZMod 2) E₁ := LinearMap.ker Bq
  have hrn_Bq := LinearMap.finrank_range_add_finrank_ker Bq
  have hK_dim : finrank (ZMod 2) K = d₁ - 2 * r := by
    change finrank (ZMod 2) (LinearMap.range Bq) + finrank (ZMod 2) K = d₁ at hrn_Bq
    omega
  have hr_le : 2 * r ≤ d₁ := by omega
  -- Linear functional `ℓq : K →ₗ 𝔽₂` given by `a ↦ q a + q 0`.
  let ℓq : K →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun a => q a.1 + q 0
      map_add' := fun a b => by
        have h0 : Bq a.1 b.1 = 0 := LinearMap.congr_fun a.2 b.1
        rw [hBq_pf] at h0
        unfold polarForm at h0
        calc q (a.1 + b.1) + q 0
            = (q (a.1 + b.1) + q a.1 + q b.1 + q 0) + (q a.1 + q 0) + (q b.1 + q 0) := by
                calc q (a.1 + b.1) + q 0
                    = q (a.1 + b.1) + q 0 + (q a.1 + q a.1) + (q b.1 + q b.1) + (q 0 + q 0) := by
                        simp [zmod2_add_self]
                  _ = _ := by ring
          _ = (q a.1 + q 0) + (q b.1 + q 0) := by rw [h0, zero_add]
      map_smul' := fun c a => by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp [zmod2_add_self]
        · simp }
  let res : (E₁ →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun α => α.comp K.subtype
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  let ψ : E₂ →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) := res.comp φ
  -- Coset Walsh evaluation: for every `y : E₂`, compute `(walshZ2 (fun x => F (x, y))) ^ 2`.
  have hcoset_sq : ∀ y : E₂,
      (walshZ2 (fun x : E₁ => F (x, y))) ^ 2 =
        (2 ^ d₁ : ℤ) * ∑ a : K, z2Sign (ℓq a + ψ y a) := by
    intro y
    rw [walshZ2_sq_eq_sum_deriv]
    have hderiv : ∀ a x : E₁, f2Deriv a (fun z => F (z, y)) x = (q a + q 0 + φ y a) + Bq a x := by
      intro a x
      have hG_xy : ∀ z : E₁, G (z, y) = q z + φ y z + G (0, y) + G (0, 0) := fun z => by
        have h := hBG (z, 0) (0, y)
        simp only [polarForm, Prod.mk_add_mk, add_zero, zero_add] at h
        have hφ : φ y z = G (z, y) + G (z, 0) + G (0, y) + G (0, 0) := by
          change BG (z, 0) (0, y) = G (z, y) + G (z, 0) + G (0, y) + G (0, 0)
          exact h
        calc G (z, y) = (G (z, y) + G (z, 0) + G (0, y) + G (0, 0)) + G (z, 0) + G (0, y) + G (0, 0) := by
              calc G (z, y) = G (z, y) + (G (z, 0) + G (z, 0)) + (G (0, y) + G (0, y)) + (G (0, 0) + G (0, 0)) := by
                      simp [zmod2_add_self]
                _ = _ := by ring
          _ = q z + φ y z + G (0, y) + G (0, 0) := by rw [← hφ]; dsimp only [q]; ring
      dsimp only [f2Deriv]
      rw [hF (x + a) y, hF x y, hG_xy (x + a), hG_xy x, map_add (φ y) x a, hBq_pf a x, polarForm_symm]
      unfold polarForm
      calc q (x + a) + (φ y x + φ y a) + G (0, y) + G (0, 0) + H y +
            (q x + φ y x + G (0, y) + G (0, 0) + H y)
          = q (x + a) + q x + φ y a +
            (φ y x + φ y x) + (G (0, y) + G (0, y)) + (G (0, 0) + G (0, 0)) + (H y + H y) := by ring
        _ = q (x + a) + q x + φ y a := by simp [zmod2_add_self]
        _ = q (x + a) + q x + φ y a + (q a + q a) + (q 0 + q 0) := by simp [zmod2_add_self]
        _ = (q a + q 0 + φ y a) + (q (x + a) + q x + q a + q 0) := by ring
    have hterm : ∀ a : E₁, walshZ2 (f2Deriv a (fun z => F (z, y))) =
        if a ∈ K then (2 ^ d₁ : ℤ) * z2Sign (q a + q 0 + φ y a) else 0 := by
      intro a
      have hfact : walshZ2 (f2Deriv a (fun z => F (z, y))) =
          z2Sign (q a + q 0 + φ y a) * ∑ x : E₁, z2Sign (Bq a x) := by
        unfold walshZ2
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hderiv a x, z2Sign_add]
      rw [hfact]
      by_cases ha : a ∈ K
      · simp only [ha, ↓reduceIte]
        have hBa : Bq a = 0 := ha
        have hsum : ∑ x : E₁, z2Sign (Bq a x) = (2 ^ d₁ : ℤ) := by
          simp [hBa, z2Sign_zero, hcard1]
        rw [hsum, mul_comm]
      · simp only [ha, ↓reduceIte]
        have hne : Bq a ≠ 0 := ha
        rw [sum_z2Sign_linear_eq_zero (Bq a) hne, mul_zero]
    calc ∑ a : E₁, walshZ2 (f2Deriv a (fun z => F (z, y)))
        = ∑ a : E₁, (if a ∈ K then (2 ^ d₁ : ℤ) * z2Sign (q a + q 0 + φ y a) else 0) :=
            Finset.sum_congr rfl fun a _ => hterm a
      _ = ∑ a ∈ Finset.univ.filter (fun a : E₁ => a ∈ K), (2 ^ d₁ : ℤ) * z2Sign (q a + q 0 + φ y a) := by
            rw [Finset.sum_filter]
      _ = ∑ a : K, (2 ^ d₁ : ℤ) * z2Sign (ℓq a + ψ y a) := by
            refine Finset.sum_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a₁ _ a₂ _ h; exact congrArg Subtype.val h
            · intro a _; exact ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩
            · intro a _; rfl
      _ = (2 ^ d₁ : ℤ) * ∑ a : K, z2Sign (ℓq a + ψ y a) := by rw [Finset.mul_sum]
  -- Define the affine fiber `S = {y | ψ y = ℓq}`.
  let S : Finset E₂ := Finset.univ.filter (fun y : E₂ => ψ y = ℓq)
  have hcoset_le : ∀ y : E₂,
      walshZ2 (fun x : E₁ => F (x, y)) ≤ if y ∈ S then (2 ^ (d₁ - r) : ℤ) else 0 := by
    intro y
    have hsq := hcoset_sq y
    by_cases hy : y ∈ S
    · simp only [hy, ↓reduceIte]
      have hψy : ψ y = ℓq := (Finset.mem_filter.mp hy).2
      have hsumK : ∑ a : K, z2Sign (ℓq a + ψ y a) = (2 ^ (d₁ - 2 * r) : ℤ) := by
        have hpt : ∀ a : K, z2Sign (ℓq a + ψ y a) = 1 := fun a => by
          rw [hψy, zmod2_add_self]; rfl
        rw [Finset.sum_congr rfl fun a _ => hpt a, Finset.sum_const, Finset.card_univ,
          card_submodule_zmod2 K, hK_dim, nsmul_eq_mul, mul_one]
        push_cast; rfl
      rw [hsumK] at hsq
      have hsq_eq : (walshZ2 (fun x : E₁ => F (x, y))) ^ 2 = ((2 ^ (d₁ - r) : ℤ)) ^ 2 := by
        rw [hsq, ← pow_add, sq, ← pow_add]
        congr 1; omega
      have hnn : (0 : ℤ) ≤ (2 ^ (d₁ - r) : ℤ) := by positivity
      nlinarith
    · simp only [hy, ↓reduceIte]
      have hne : ψ y ≠ ℓq := fun heq => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      have hLne : ℓq + ψ y ≠ 0 := by
        intro h0
        apply hne; ext a
        have ha : ℓq a + ψ y a = 0 := LinearMap.congr_fun h0 a
        calc ψ y a = (ℓq a + ψ y a) + ℓq a := by
              calc ψ y a = ψ y a + (ℓq a + ℓq a) := by rw [zmod2_add_self, add_zero]
                _ = _ := by ring
          _ = ℓq a := by rw [ha, zero_add]
      have hsum0 : ∑ a : K, z2Sign (ℓq a + ψ y a) = 0 :=
        sum_z2Sign_linear_eq_zero (ℓq + ψ y) hLne
      rw [hsum0, mul_zero] at hsq
      have hw0 : walshZ2 (fun x : E₁ => F (x, y)) = 0 := sq_eq_zero_iff.mp hsq
      omega
  -- Sum over `y : E₂` to upper-bound `walshZ2 F`.
  have hwalsh_le : walshZ2 F ≤ (S.card : ℤ) * (2 ^ (d₁ - r) : ℤ) := by
    have hsplit : walshZ2 F = ∑ y : E₂, walshZ2 (fun x : E₁ => F (x, y)) := by
      unfold walshZ2
      rw [Fintype.sum_prod_type_right]
    rw [hsplit]
    calc ∑ y : E₂, walshZ2 (fun x : E₁ => F (x, y))
        ≤ ∑ y : E₂, (if y ∈ S then (2 ^ (d₁ - r) : ℤ) else 0) :=
          Finset.sum_le_sum fun y _ => hcoset_le y
      _ = (S.card : ℤ) * (2 ^ (d₁ - r) : ℤ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have : (Finset.univ.filter (fun y : E₂ => y ∈ S)) = S := by ext y; simp
          rw [this]
  -- Lower-bound `2 * walshZ2 F ≥ 2 ^ (d₁ + d₂)` from quarter-weight.
  have hwalsh_ge : (2 ^ (d₁ + d₂) : ℤ) ≤ 2 * walshZ2 F := by
    have hweq := walshZ2_eq_card_sub_two_wt F
    have hcard_prod : Fintype.card (E₁ × E₂) = 2 ^ (d₁ + d₂) := by
      rw [Fintype.card_prod, hcard1, hcard2, ← pow_add]
    rw [hcard_prod] at hweq hwt
    have hwtZ : 4 * (wtZ2 F : ℤ) ≤ (2 ^ (d₁ + d₂) : ℤ) := by exact_mod_cast hwt
    have hweq' : walshZ2 F = (2 ^ (d₁ + d₂) : ℤ) - 2 * (wtZ2 F : ℤ) := by exact_mod_cast hweq
    omega
  -- Hence `S` is nonempty, and `|S| ≤ |ker ψ| = 2 ^ (d₂ - finrank (range ψ))`!
  have hS_pos : 0 < S.card := by
    by_contra h0
    have hSc : S.card = 0 := by omega
    rw [hSc] at hwalsh_le
    simp only [Nat.cast_zero, zero_mul] at hwalsh_le
    have hpos : (0 : ℤ) < (2 ^ (d₁ + d₂) : ℤ) := by positivity
    omega
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hS_pos
  have hy₀_eq : ψ y₀ = ℓq := (Finset.mem_filter.mp hy₀).2
  have hS_le_ker : S.card ≤ 2 ^ finrank (ZMod 2) (LinearMap.ker ψ) := by
    rw [← card_submodule_zmod2 (LinearMap.ker ψ)]
    let f_inj : { y : E₂ // y ∈ S } → LinearMap.ker ψ := fun y =>
      ⟨y.1 + y₀, by
        change ψ (y.1 + y₀) = 0
        rw [map_add, (Finset.mem_filter.mp y.2).2, hy₀_eq]
        ext a; exact zmod2_add_self (ℓq a)⟩
    have hf_inj : Function.Injective f_inj := by
      intro y₁ y₂ h
      have hval : y₁.1 + y₀ = y₂.1 + y₀ := congrArg Subtype.val h
      exact Subtype.ext (add_right_cancel hval)
    have hcard_le := Fintype.card_le_of_injective f_inj hf_inj
    simpa [Fintype.card_coe] using hcard_le
  set s : ℕ := finrank (ZMod 2) (LinearMap.ker ψ)
  set t : ℕ := finrank (ZMod 2) (LinearMap.range ψ)
  have hrn_ψ : t + s = d₂ := LinearMap.finrank_range_add_finrank_ker ψ
  -- Power-of-2 comparison yields `r + t ≤ 1`!
  have hrt_le : r + t ≤ 1 := by
    have h2_le : (2 ^ (d₁ + d₂) : ℤ) ≤ (2 ^ (1 + s + (d₁ - r)) : ℤ) := by
      have hSZ : (S.card : ℤ) ≤ (2 ^ s : ℤ) := by exact_mod_cast hS_le_ker
      calc (2 ^ (d₁ + d₂) : ℤ)
          ≤ 2 * ((S.card : ℤ) * (2 ^ (d₁ - r) : ℤ)) := by omega
        _ ≤ 2 * ((2 ^ s : ℤ) * (2 ^ (d₁ - r) : ℤ)) := by
              have hnn : (0 : ℤ) ≤ (2 ^ (d₁ - r) : ℤ) := by positivity
              nlinarith
        _ = (2 ^ (1 + s + (d₁ - r)) : ℤ) := by
              rw [pow_add, pow_add, pow_one]; ring
    have h2_nat : 2 ^ (d₁ + d₂) ≤ 2 ^ (1 + s + (d₁ - r)) := by exact_mod_cast h2_le
    have hexp : d₁ + d₂ ≤ 1 + s + (d₁ - r) :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2_nat
    omega
  -- Rank-nullity on `res` restricted to `range φ` yields `finrank (range φ) ≤ 2 * r + t ≤ 2`!
  have hrk_φ : finrank (ZMod 2) (LinearMap.range φ) ≤ 2 := by
    have : Module.Free (ZMod 2) (LinearMap.range φ) :=
      Module.Free.of_divisionRing (ZMod 2) (LinearMap.range φ)
    let eS := (Module.finBasis (ZMod 2) (LinearMap.range φ)).equivFun
    let res_on : (Fin (finrank (ZMod 2) (LinearMap.range φ)) → ZMod 2) →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) :=
      res.comp ((LinearMap.range φ).subtype.comp eS.symm.toLinearMap)
    have hrn_on := LinearMap.finrank_range_add_finrank_ker res_on
    rw [Module.finrank_fin_fun] at hrn_on
    have hrg_on : LinearMap.range res_on ≤ LinearMap.range ψ := by
      rintro α ⟨v, rfl⟩
      rcases (eS.symm v).2 with ⟨y, hy⟩
      exact ⟨y, by change res (φ y) = res (eS.symm v).1; rw [hy]⟩
    have hrg_le : finrank (ZMod 2) (LinearMap.range res_on) ≤ t := Submodule.finrank_mono hrg_on
    -- `ker res_on` injects into `ker res`, and `finrank (ker res) = 2 * r`!
    let inclKer : LinearMap.ker res_on →ₗ[ZMod 2] LinearMap.ker res :=
      { toFun := fun x => ⟨(eS.symm x.1).1, x.2⟩
        map_add' := fun x₁ x₂ => Subtype.ext (by simp [map_add])
        map_smul' := fun c x => Subtype.ext (by simp [map_smul]) }
    have hincl_inj : Function.Injective inclKer := fun x₁ x₂ h => by
      have h1 : (eS.symm x₁.1).1 = (eS.symm x₂.1).1 :=
        congrArg (Subtype.val : LinearMap.ker res → (E₁ →ₗ[ZMod 2] ZMod 2)) h
      exact Subtype.ext (eS.symm.injective (Subtype.ext h1))
    have hker_le : finrank (ZMod 2) (LinearMap.ker res_on) ≤ finrank (ZMod 2) (LinearMap.ker res) :=
      LinearMap.finrank_le_finrank_of_injective hincl_inj
    have hres_surj : Function.Surjective res := dual_restrict_surjective K
    have hrn_res := LinearMap.finrank_range_add_finrank_ker res
    rw [LinearMap.range_eq_top.mpr hres_surj, finrank_top,
      Subspace.dual_finrank_eq, Subspace.dual_finrank_eq, hK_dim] at hrn_res
    have hker_res : finrank (ZMod 2) (LinearMap.ker res) = 2 * r := by omega
    omega
  obtain ⟨u, v, huv⟩ := bilinear_hetero_separable_of_finrank_range_le φ hrk_φ
  exact ⟨u, v, fun x y => by rw [hpfF_eq_φ x y, huv x y]⟩

/-- Symmetric `A`-anchored Rank-Nullity split over EVERY field `K`:
`finrank V_A' + finrank V_B' = finrank V`, `(A, Λ' A) ∈ V`, and `(0, B) ∈ V`. -/
theorem polarized_rank_nullity_split_A {K : Type*} [Field K] {n : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K)) :
    ∃ (V_A' V_B' : Submodule K (Matrix (Fin n) (Fin n) K))
      (Λ' : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K),
      finrank K V_A' + finrank K V_B' = finrank K V ∧
      (∀ A ∈ V_A', (A, Λ' A) ∈ V) ∧
      (∀ B ∈ V_B', ((0 : Matrix (Fin n) (Fin n) K), B) ∈ V) := by
  let swap : (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) ≃ₗ[K]
      (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
    LinearEquiv.prodComm K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)
  let V' := V.map swap.toLinearMap
  obtain ⟨V_B', V_A', Λ', hsum, hVB', hVA'⟩ := polarized_rank_nullity_split V'
  rw [swap.finrank_map_eq] at hsum
  refine ⟨V_A', V_B', Λ', by omega, fun A hA => ?_, fun B hB => ?_⟩
  · rcases hVA' A hA with ⟨p, hp, hpeq⟩
    have h1 : p.2 = Λ' A := congrArg Prod.fst hpeq
    have h2 : p.1 = A := congrArg Prod.snd hpeq
    have hp_eq : p = (A, Λ' A) := Prod.ext h2 h1
    rwa [← hp_eq]
  · rcases hVB' B hB with ⟨p, hp, hpeq⟩
    have h1 : p.2 = B := congrArg Prod.fst hpeq
    have h2 : p.1 = 0 := congrArg Prod.snd hpeq
    have hp_eq : p = (0, B) := Prod.ext h2 h1
    rwa [← hp_eq]

/-- A function `f : V → ZMod 2` on a subspace `V ≤ Mat_n(𝔽₂)²` (packed as `Fin (n² + n²) → 𝔽₂`)
is **Pure-`B`** if it depends only on the `B`-matrix coordinate (`(packMatPair n).symm z.1).2`). -/
def IsPureB {n : ℕ} (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (f : V → ZMod 2) : Prop :=
  ∃ h : Matrix (Fin n) (Fin n) (ZMod 2) → ZMod 2,
    ∀ z : V, f z = h ((packMatPair n).symm z.1).2

/-- Symmetric **Pure-`A`** predicate: depends only on the `A`-matrix coordinate. -/
def IsPureA {n : ℕ} (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (f : V → ZMod 2) : Prop :=
  ∃ h : Matrix (Fin n) (Fin n) (ZMod 2) → ZMod 2,
    ∀ z : V, f z = h ((packMatPair n).symm z.1).1

/-- Submodule of pure-`B` functions `V → ZMod 2`. -/
def pureBSubmodule {n : ℕ} (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) :
    Submodule (ZMod 2) (V → ZMod 2) where
  carrier := { f | IsPureB V f }
  zero_mem' := ⟨fun _ => 0, fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf, hfeq⟩ ⟨hg, hgeq⟩
    exact ⟨fun B => hf B + hg B, fun z => by simp [Pi.add_apply, hfeq z, hgeq z]⟩
  smul_mem' := by
    rintro c f ⟨hf, hfeq⟩
    exact ⟨fun B => c * hf B, fun z => by simp [Pi.smul_apply, smul_eq_mul, hfeq z]⟩

/-- Submodule of pure-`A` functions `V → ZMod 2`. -/
def pureASubmodule {n : ℕ} (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) :
    Submodule (ZMod 2) (V → ZMod 2) where
  carrier := { f | IsPureA V f }
  zero_mem' := ⟨fun _ => 0, fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf, hfeq⟩ ⟨hg, hgeq⟩
    exact ⟨fun A => hf A + hg A, fun z => by simp [Pi.add_apply, hfeq z, hgeq z]⟩
  smul_mem' := by
    rintro c f ⟨hf, hfeq⟩
    exact ⟨fun A => c * hf A, fun z => by simp [Pi.smul_apply, smul_eq_mul, hfeq z]⟩

/-- **`[COSET DICKSON ON COUPLED SUBSPACE — B-ANCHORED]`:**
For ANY subspace `V ≤ 𝔽₂^{2n²}` with ANY `B`-anchored coupled Rank-Nullity split `(V_A, V_B, Λ)`
(`p₁(A₁) = (A₁, 0)`, `p₂(B₂) = (Λ B₂, B₂)`, arbitrary `Λ ≠ 0`), EVERY quarter-weight function
`f ∈ degLeSubmodule V 2 ⊔ pureBSubmodule V` has cross-polar rank `≤ 2` on `V_A × V_B` with ZERO cuts! -/
theorem coset_dickson_coupled_B {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) [Fintype V]
    (V_A V_B : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hsum : finrank (ZMod 2) V_A + finrank (ZMod 2) V_B = finrank (ZMod 2) V)
    (hVA : ∀ A ∈ V_A, packMatPair n (A, 0) ∈ V)
    (hVB : ∀ B ∈ V_B, packMatPair n (Λ B, B) ∈ V)
    {f : V → ZMod 2}
    (hf_mem : f ∈ degLeSubmodule V 2 ⊔ pureBSubmodule V)
    (hwt : 4 * wtZ2 f ≤ Fintype.card V) :
    ∃ (u : Fin 2 → V_A → ZMod 2) (v : Fin 2 → V_B → ZMod 2),
      ∀ (A : V_A) (B : V_B),
        polarForm f ⟨packMatPair n (A.1, 0), hVA A.1 A.2⟩
          ⟨packMatPair n (Λ B.1, B.1), hVB B.1 B.2⟩ =
        ∑ r : Fin 2, u r A * v r B := by
  classical
  -- Linear isomorphism `e : V_A × V_B ≃ₗ[ZMod 2] V` sending `(A, B) ↦ (A + Λ B, B)`.
  let eFun : (V_A × V_B) →ₗ[ZMod 2] V :=
    { toFun := fun p => ⟨packMatPair n (p.1.1 + Λ p.2.1, p.2.1), by
        have h1 := hVA p.1.1 p.1.2
        have h2 := hVB p.2.1 p.2.2
        have hadd := V.add_mem h1 h2
        have heq : packMatPair n (p.1.1, 0) + packMatPair n (Λ p.2.1, p.2.1) =
            packMatPair n (p.1.1 + Λ p.2.1, p.2.1) := by
          rw [← map_add]; simp
        rwa [← heq]⟩
      map_add' := fun p q => Subtype.ext (by
        change packMatPair n ((p.1.1 + q.1.1) + Λ (p.2.1 + q.2.1), p.2.1 + q.2.1) =
          packMatPair n (p.1.1 + Λ p.2.1, p.2.1) + packMatPair n (q.1.1 + Λ q.2.1, q.2.1)
        rw [← map_add, map_add Λ]; congr 1; simp only [Prod.mk_add_mk]; apply Prod.ext <;> abel_nf)
      map_smul' := fun c p => Subtype.ext (by
        change packMatPair n (c • p.1.1 + Λ (c • p.2.1), c • p.2.1) =
          c • packMatPair n (p.1.1 + Λ p.2.1, p.2.1)
        rw [← map_smul, map_smul Λ, Prod.smul_mk, smul_add]) }
  have heInj : Function.Injective eFun := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hval : packMatPair n (p.1.1 + Λ p.2.1, p.2.1) = 0 := congrArg Subtype.val hp
    have hpair : (p.1.1 + Λ p.2.1, p.2.1) = (0, 0) :=
      (packMatPair n).injective (hval.trans (map_zero (packMatPair n)).symm)
    have hB0 : p.2.1 = 0 := congrArg Prod.snd hpair
    have hA0 : p.1.1 = 0 := by
      have h1 : p.1.1 + Λ p.2.1 = 0 := congrArg Prod.fst hpair
      rw [hB0, map_zero, add_zero] at h1; exact h1
    exact Prod.ext (Subtype.ext hA0) (Subtype.ext hB0)
  have heDim : finrank (ZMod 2) (V_A × V_B) = finrank (ZMod 2) V := by
    rw [Module.finrank_prod]; exact hsum
  let e : (V_A × V_B) ≃ₗ[ZMod 2] V :=
    LinearEquiv.ofBijective eFun ⟨heInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heDim).mp heInj⟩
  rcases Submodule.mem_sup.mp hf_mem with ⟨g, hg, hb, ⟨hB_fn, hB_eq⟩, hfg⟩
  let F : V_A × V_B → ZMod 2 := fun p => f (e p)
  let G : V_A × V_B → ZMod 2 := fun p => g (e p)
  let H : V_B → ZMod 2 := fun B => hB_fn B.1
  have hG_deg : IsDegLe 2 G := isDegLe_comp_linear e.toLinearMap hg
  have hF_eq : ∀ (A : V_A) (B : V_B), F (A, B) = G (A, B) + H B := fun A B => by
    have hpt : f (e (A, B)) = g (e (A, B)) + hb (e (A, B)) := by
      rw [← hfg]; rfl
    rw [show F (A, B) = f (e (A, B)) from rfl, hpt, hB_eq (e (A, B))]
    have hsnd : ((packMatPair n).symm (e (A, B)).1).2 = B.1 := by
      change ((packMatPair n).symm (packMatPair n (A.1 + Λ B.1, B.1))).2 = B.1
      rw [LinearEquiv.symm_apply_apply]
    rw [hsnd]
  have hwt_F : 4 * wtZ2 F ≤ Fintype.card (V_A × V_B) := by
    have hcard_eq : Fintype.card (V_A × V_B) = Fintype.card V := Fintype.card_congr e.toEquiv
    have hwt_eq : wtZ2 F = wtZ2 f := by
      unfold wtZ2
      refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h; exact e.injective h
      · intro z hz; refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        change f (e (e.symm z)) = 1; rwa [e.apply_symm_apply]
    rw [hwt_eq, hcard_eq]; exact hwt
  obtain ⟨u, v, huv⟩ := coset_dickson_cross_polar_rank_le_two hG_deg hF_eq hwt_F
  refine ⟨u, v, fun A B => ?_⟩
  have heA : e (A, 0) = ⟨packMatPair n (A.1, 0), hVA A.1 A.2⟩ := by
    apply Subtype.ext; change packMatPair n (A.1 + Λ 0, 0) = packMatPair n (A.1, 0)
    rw [map_zero, add_zero]
  have heB : e (0, B) = ⟨packMatPair n (Λ B.1, B.1), hVB B.1 B.2⟩ := by
    apply Subtype.ext; change packMatPair n (0 + Λ B.1, B.1) = packMatPair n (Λ B.1, B.1)
    rw [zero_add]
  have hpf_eq : polarForm F (A, 0) (0, B) =
      polarForm f ⟨packMatPair n (A.1, 0), hVA A.1 A.2⟩ ⟨packMatPair n (Λ B.1, B.1), hVB B.1 B.2⟩ := by
    unfold polarForm
    change f (e ((A, 0) + (0, B))) + f (e (A, 0)) + f (e (0, B)) + f (e 0) = _
    rw [map_add e, map_zero e, heA, heB]
  rw [← hpf_eq]; exact huv A B

/-- **`[COSET DICKSON ON COUPLED SUBSPACE — A-ANCHORED SYMMETRIC]`:**
Symmetric `A`-anchored version: for ANY subspace `V ≤ 𝔽₂^{2n²}` with ANY `A`-anchored split
`(V_A', V_B', Λ')` (`(A, Λ' A) ∈ V`, `(0, B) ∈ V`), EVERY quarter-weight function
`f ∈ degLeSubmodule V 2 ⊔ pureASubmodule V` has cross-polar rank `≤ 2` on `V_A' × V_B'` with ZERO cuts! -/
theorem coset_dickson_coupled_A {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) [Fintype V]
    (V_A' V_B' : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hsum : finrank (ZMod 2) V_A' + finrank (ZMod 2) V_B' = finrank (ZMod 2) V)
    (hVA' : ∀ A ∈ V_A', packMatPair n (A, Λ' A) ∈ V)
    (hVB' : ∀ B ∈ V_B', packMatPair n (0, B) ∈ V)
    {f : V → ZMod 2}
    (hf_mem : f ∈ degLeSubmodule V 2 ⊔ pureASubmodule V)
    (hwt : 4 * wtZ2 f ≤ Fintype.card V) :
    ∃ (u : Fin 2 → V_A' → ZMod 2) (v : Fin 2 → V_B' → ZMod 2),
      ∀ (A : V_A') (B : V_B'),
        polarForm f ⟨packMatPair n (A.1, Λ' A.1), hVA' A.1 A.2⟩
          ⟨packMatPair n (0, B.1), hVB' B.1 B.2⟩ =
        ∑ r : Fin 2, u r A * v r B := by
  classical
  -- Linear isomorphism `e : V_B' × V_A' ≃ₗ[ZMod 2] V` sending `(B, A) ↦ (A, B + Λ' A)`.
  let eFun : (V_B' × V_A') →ₗ[ZMod 2] V :=
    { toFun := fun p => ⟨packMatPair n (p.2.1, p.1.1 + Λ' p.2.1), by
        have h1 := hVB' p.1.1 p.1.2
        have h2 := hVA' p.2.1 p.2.2
        have hadd := V.add_mem h1 h2
        have heq : packMatPair n (0, p.1.1) + packMatPair n (p.2.1, Λ' p.2.1) =
            packMatPair n (p.2.1, p.1.1 + Λ' p.2.1) := by
          rw [← map_add]; simp
        rwa [← heq]⟩
      map_add' := fun p q => Subtype.ext (by
        change packMatPair n (p.2.1 + q.2.1, (p.1.1 + q.1.1) + Λ' (p.2.1 + q.2.1)) =
          packMatPair n (p.2.1, p.1.1 + Λ' p.2.1) + packMatPair n (q.2.1, q.1.1 + Λ' q.2.1)
        rw [← map_add, map_add Λ']; congr 1; simp only [Prod.mk_add_mk]; apply Prod.ext <;> abel_nf)
      map_smul' := fun c p => Subtype.ext (by
        change packMatPair n (c • p.2.1, c • p.1.1 + Λ' (c • p.2.1)) =
          c • packMatPair n (p.2.1, p.1.1 + Λ' p.2.1)
        rw [← map_smul, map_smul Λ', Prod.smul_mk, smul_add]) }
  have heInj : Function.Injective eFun := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hval : packMatPair n (p.2.1, p.1.1 + Λ' p.2.1) = 0 := congrArg Subtype.val hp
    have hpair : (p.2.1, p.1.1 + Λ' p.2.1) = (0, 0) :=
      (packMatPair n).injective (hval.trans (map_zero (packMatPair n)).symm)
    have hA0 : p.2.1 = 0 := congrArg Prod.fst hpair
    have hB0 : p.1.1 = 0 := by
      have h1 : p.1.1 + Λ' p.2.1 = 0 := congrArg Prod.snd hpair
      rw [hA0, map_zero, add_zero] at h1; exact h1
    exact Prod.ext (Subtype.ext hB0) (Subtype.ext hA0)
  have heDim : finrank (ZMod 2) (V_B' × V_A') = finrank (ZMod 2) V := by
    rw [Module.finrank_prod]; omega
  let e : (V_B' × V_A') ≃ₗ[ZMod 2] V :=
    LinearEquiv.ofBijective eFun ⟨heInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heDim).mp heInj⟩
  rcases Submodule.mem_sup.mp hf_mem with ⟨g, hg, ha, ⟨hA_fn, hA_eq⟩, hfg⟩
  let F : V_B' × V_A' → ZMod 2 := fun p => f (e p)
  let G : V_B' × V_A' → ZMod 2 := fun p => g (e p)
  let H : V_A' → ZMod 2 := fun A => hA_fn A.1
  have hG_deg : IsDegLe 2 G := isDegLe_comp_linear e.toLinearMap hg
  have hF_eq : ∀ (B : V_B') (A : V_A'), F (B, A) = G (B, A) + H A := fun B A => by
    have hpt : f (e (B, A)) = g (e (B, A)) + ha (e (B, A)) := by
      rw [← hfg]; rfl
    rw [show F (B, A) = f (e (B, A)) from rfl, hpt, hA_eq (e (B, A))]
    have hfst : ((packMatPair n).symm (e (B, A)).1).1 = A.1 := by
      change ((packMatPair n).symm (packMatPair n (A.1, B.1 + Λ' A.1))).1 = A.1
      rw [LinearEquiv.symm_apply_apply]
    rw [hfst]
  have hwt_F : 4 * wtZ2 F ≤ Fintype.card (V_B' × V_A') := by
    have hcard_eq : Fintype.card (V_B' × V_A') = Fintype.card V := Fintype.card_congr e.toEquiv
    have hwt_eq : wtZ2 F = wtZ2 f := by
      unfold wtZ2
      refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h; exact e.injective h
      · intro z hz; refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        change f (e (e.symm z)) = 1; rwa [e.apply_symm_apply]
    rw [hwt_eq, hcard_eq]; exact hwt
  obtain ⟨v, u, hvu⟩ := coset_dickson_cross_polar_rank_le_two hG_deg hF_eq hwt_F
  refine ⟨u, v, fun A B => ?_⟩
  have heB : e (B, 0) = ⟨packMatPair n (0, B.1), hVB' B.1 B.2⟩ := by
    apply Subtype.ext; change packMatPair n (0, B.1 + Λ' 0) = packMatPair n (0, B.1)
    rw [map_zero, add_zero]
  have heA : e (0, A) = ⟨packMatPair n (A.1, Λ' A.1), hVA' A.1 A.2⟩ := by
    apply Subtype.ext; change packMatPair n (A.1, 0 + Λ' A.1) = packMatPair n (A.1, Λ' A.1)
    rw [zero_add]
  have hpf_eq : polarForm F (B, 0) (0, A) =
      polarForm f ⟨packMatPair n (A.1, Λ' A.1), hVA' A.1 A.2⟩ ⟨packMatPair n (0, B.1), hVB' B.1 B.2⟩ := by
    rw [polarForm_symm f]
    unfold polarForm
    change f (e ((B, 0) + (0, A))) + f (e (B, 0)) + f (e (0, A)) + f (e 0) = _
    rw [map_add e, map_zero e, heB, heA]
  rw [← hpf_eq, hvu B A]
  refine Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- **Zero-Cut Pure-`B` Cross-Polar Vanishing (Arbitrary Degree, Arbitrary Coupling `Λ`):**
Every arbitrary-degree pure-`B` function has cross-polar form identically `0` on `((A₁, 0), (Λ B₂, B₂))`. -/
theorem pureB_cross_polar_zero {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    {f : V → ZMod 2} (hf : IsPureB V f)
    {A₁ B₂ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : packMatPair n (A₁, 0) ∈ V) (hB : packMatPair n (Λ B₂, B₂) ∈ V) :
    polarForm f ⟨packMatPair n (A₁, 0), hA⟩ ⟨packMatPair n (Λ B₂, B₂), hB⟩ = 0 := by
  rcases hf with ⟨h, heq⟩
  unfold polarForm
  have hadd : (⟨packMatPair n (A₁, 0), hA⟩ + ⟨packMatPair n (Λ B₂, B₂), hB⟩ : V).1 =
      packMatPair n (A₁ + Λ B₂, B₂) := by
    change packMatPair n (A₁, 0) + packMatPair n (Λ B₂, B₂) = _
    rw [← map_add]; simp
  have h0 : ((0 : V).1) = packMatPair n (0, 0) := (map_zero _).symm
  rw [heq, heq, heq, heq, hadd, h0]
  simp only [LinearEquiv.symm_apply_apply]
  calc h B₂ + h 0 + h B₂ + h 0 = (h B₂ + h B₂) + (h 0 + h 0) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

/-- **Zero-Cut Pure-`A` Cross-Polar Vanishing (Arbitrary Degree, Arbitrary `A`-Coupling `Λ'`):** -/
theorem pureA_cross_polar_zero {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    {f : V → ZMod 2} (hf : IsPureA V f)
    {A₁ B₂ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : packMatPair n (A₁, Λ' A₁) ∈ V) (hB : packMatPair n (0, B₂) ∈ V) :
    polarForm f ⟨packMatPair n (A₁, Λ' A₁), hA⟩ ⟨packMatPair n (0, B₂), hB⟩ = 0 := by
  rcases hf with ⟨h, heq⟩
  unfold polarForm
  have hadd : (⟨packMatPair n (A₁, Λ' A₁), hA⟩ + ⟨packMatPair n (0, B₂), hB⟩ : V).1 =
      packMatPair n (A₁, Λ' A₁ + B₂) := by
    change packMatPair n (A₁, Λ' A₁) + packMatPair n (0, B₂) = _
    rw [← map_add]; simp
  have h0 : ((0 : V).1) = packMatPair n (0, 0) := (map_zero _).symm
  rw [heq, heq, heq, heq, hadd, h0]
  simp only [LinearEquiv.symm_apply_apply]
  calc h A₁ + h A₁ + h 0 + h 0 = (h A₁ + h A₁) + (h 0 + h 0) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

/-- **Zero-Cut Rank-`≤ 1` Bound for Individual `Aff(A, B) · Pure_B` Gates (Arbitrary Degree `g(B)`, Arbitrary `Λ`):**
For ANY affine function `u : V → 𝔽₂` (`IsDegLe 1 u`, in particular any `ℓ(A)`) and ANY arbitrary-degree
pure-`B` function `v` (`IsPureB V v`), the single product gate `u * v` has cross-polar rank `≤ 1`
on `((A₁, 0), (Λ B₂, B₂))` with ZERO cuts! -/
theorem aff_mul_pureB_cross_polar_rank_le_one {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (V_A V_B : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hVA : ∀ A ∈ V_A, packMatPair n (A, 0) ∈ V)
    (hVB : ∀ B ∈ V_B, packMatPair n (Λ B, B) ∈ V)
    {u v : V → ZMod 2} (hu : IsDegLe 1 u) (hv : IsPureB V v) :
    ∃ (G : V_A → ZMod 2) (H : V_B → ZMod 2),
      ∀ (A : V_A) (B : V_B),
        polarForm (fun z => u z * v z)
          ⟨packMatPair n (A.1, 0), hVA A.1 A.2⟩
          ⟨packMatPair n (Λ B.1, B.1), hVB B.1 B.2⟩ = G A * H B := by
  obtain ⟨L, c, haff⟩ := (isDegLe_one_iff_affine u).mp hu
  rcases hv with ⟨h, hveq⟩
  refine ⟨fun A => L ⟨packMatPair n (A.1, 0), hVA A.1 A.2⟩, fun B => h B.1 + h 0, fun A B => ?_⟩
  let pA : V := ⟨packMatPair n (A.1, 0), hVA A.1 A.2⟩
  let pB : V := ⟨packMatPair n (Λ B.1, B.1), hVB B.1 B.2⟩
  have hadd : (pA + pB).1 = packMatPair n (A.1 + Λ B.1, B.1) := by
    change packMatPair n (A.1, 0) + packMatPair n (Λ B.1, B.1) = _
    rw [← map_add]; simp
  have h0 : ((0 : V).1) = packMatPair n (0, 0) := (map_zero _).symm
  have hv_add : v (pA + pB) = h B.1 := by rw [hveq, hadd, LinearEquiv.symm_apply_apply]
  have hv_A : v pA = h 0 := by rw [hveq]; simp [pA]
  have hv_B : v pB = h B.1 := by rw [hveq]; simp [pB]
  have hv_0 : v 0 = h 0 := by rw [hveq, h0, LinearEquiv.symm_apply_apply]
  change u (pA + pB) * v (pA + pB) + u pA * v pA + u pB * v pB + u 0 * v 0 = L pA * (h B.1 + h 0)
  rw [hv_add, hv_A, hv_B, hv_0, haff, haff, haff, haff, map_add, map_zero, zero_add]
  calc (L pA + L pB + c) * h B.1 + (L pA + c) * h 0 + (L pB + c) * h B.1 + c * h 0
      = L pA * (h B.1 + h 0) + ((L pB + c) * h B.1 + (L pB + c) * h B.1) + (c * h 0 + c * h 0) := by ring
    _ = L pA * (h B.1 + h 0) := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]

/-- Symmetric `A`-anchored zero-cut rank-`≤ 1` bound for individual `Aff(A, B) · Pure_A` gates. -/
theorem aff_mul_pureA_cross_polar_rank_le_one {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (V_A' V_B' : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hVA' : ∀ A ∈ V_A', packMatPair n (A, Λ' A) ∈ V)
    (hVB' : ∀ B ∈ V_B', packMatPair n (0, B) ∈ V)
    {u v : V → ZMod 2} (hu : IsDegLe 1 u) (hv : IsPureA V v) :
    ∃ (G : V_A' → ZMod 2) (H : V_B' → ZMod 2),
      ∀ (A : V_A') (B : V_B'),
        polarForm (fun z => u z * v z)
          ⟨packMatPair n (A.1, Λ' A.1), hVA' A.1 A.2⟩
          ⟨packMatPair n (0, B.1), hVB' B.1 B.2⟩ = G A * H B := by
  obtain ⟨L, c, haff⟩ := (isDegLe_one_iff_affine u).mp hu
  rcases hv with ⟨h, hveq⟩
  refine ⟨fun A => h A.1 + h 0, fun B => L ⟨packMatPair n (0, B.1), hVB' B.1 B.2⟩, fun A B => ?_⟩
  let pA : V := ⟨packMatPair n (A.1, Λ' A.1), hVA' A.1 A.2⟩
  let pB : V := ⟨packMatPair n (0, B.1), hVB' B.1 B.2⟩
  have hadd : (pA + pB).1 = packMatPair n (A.1, Λ' A.1 + B.1) := by
    change packMatPair n (A.1, Λ' A.1) + packMatPair n (0, B.1) = _
    rw [← map_add]; simp
  have h0 : ((0 : V).1) = packMatPair n (0, 0) := (map_zero _).symm
  have hv_add : v (pA + pB) = h A.1 := by rw [hveq, hadd, LinearEquiv.symm_apply_apply]
  have hv_A : v pA = h A.1 := by rw [hveq]; simp [pA]
  have hv_B : v pB = h 0 := by rw [hveq]; simp [pB]
  have hv_0 : v 0 = h 0 := by rw [hveq, h0, LinearEquiv.symm_apply_apply]
  change u (pA + pB) * v (pA + pB) + u pA * v pA + u pB * v pB + u 0 * v 0 = (h A.1 + h 0) * L pB
  rw [hv_add, hv_A, hv_B, hv_0, haff, haff, haff, haff, map_add, map_zero, zero_add]
  calc (L pA + L pB + c) * h A.1 + (L pA + c) * h A.1 + (L pB + c) * h 0 + c * h 0
      = (h A.1 + h 0) * L pB + ((L pA + c) * h A.1 + (L pA + c) * h A.1) + (c * h 0 + c * h 0) := by ring
    _ = (h A.1 + h 0) * L pB := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]

/-- **Affine-Shifted `B`-Anchored Cross-Polar Bridge (Rectangular `MM_{p, k, q}`):**
Given any affine subspace `V + s` and ANY `B`-anchored coupled extraction
`(ΦA, ΦB, Λ, P, Q)` embedding `MM_{p, k, q}` inside `Vmat = V.comap (packMatPair n)`,
if every wire's shifted cross-polar form on `(ΦA X, 0)` and `(Λ (ΦB Y), ΦB Y)` lies in a
separable span of dimension `R`, then `mmRectTensorRank (ZMod 2) p k q ≤ R`!
Notice the affine shift `s = (A₀, B₀)` cancels identically in `polarForm`! -/
theorem cross_polar_rect_tensor_rank_le_B {n p k q R : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (s : Fin (n * n + n * n) → ZMod 2)
    (ΦA : Matrix (Fin p) (Fin k) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (ΦB : Matrix (Fin k) (Fin q) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (P : Matrix (Fin p) (Fin n) (ZMod 2))
    (Q : Matrix (Fin n) (Fin q) (ZMod 2))
    (hA_in : ∀ X, packMatPair n (ΦA X, 0) ∈ V)
    (hB_in : ∀ Y, packMatPair n (Λ (ΦB Y), ΦB Y) ∈ V)
    (hEx : ∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y)
    (G : Fin R → Matrix (Fin p) (Fin k) (ZMod 2) → ZMod 2)
    (H : Fin R → Matrix (Fin k) (Fin q) (ZMod 2) → ZMod 2)
    (hspan : ∀ w : Fin (n * n + n * n + C.mcSize), ∃ coeff : Fin R → ZMod 2,
      ∀ X Y,
        polarForm (fun z : V => C.program.wireZ2 w (z.1 + s))
          ⟨packMatPair n (ΦA X, 0), hA_in X⟩
          ⟨packMatPair n (Λ (ΦB Y), ΦB Y), hB_in Y⟩ =
        ∑ r : Fin R, coeff r * (G r X * H r Y)) :
    mmRectTensorRank (ZMod 2) p k q ≤ R := by
  classical
  choose coeff hcoeff using hspan
  let outCoeff : Fin n → Fin n → Fin R → ZMod 2 := fun i j r =>
    ∑ w : Fin (n * n + n * n + C.mcSize),
      boolToZ2 ((C.outputs (matIdx i j)).mask w) * coeff w r
  let p₁ : Matrix (Fin p) (Fin k) (ZMod 2) → V := fun X => ⟨packMatPair n (ΦA X, 0), hA_in X⟩
  let p₂ : Matrix (Fin k) (Fin q) (ZMod 2) → V := fun Y => ⟨packMatPair n (Λ (ΦB Y), ΦB Y), hB_in Y⟩
  have hout_pf : ∀ (i j : Fin n) X Y,
      polarForm (fun z : V => (((packMatPair n).symm (z.1 + s)).1 *
          ((packMatPair n).symm (z.1 + s)).2) i j) (p₁ X) (p₂ Y) =
        ∑ r : Fin R, outCoeff i j r * (G r X * H r Y) := by
    intro i j X Y
    have hfun : (fun z : V => (((packMatPair n).symm (z.1 + s)).1 *
          ((packMatPair n).symm (z.1 + s)).2) i j) =
        fun z : V => boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w (z.1 + s) := by
      funext z
      have h1 := boolToZ2_f2MM_packMatPair ((packMatPair n).symm (z.1 + s)).1
        ((packMatPair n).symm (z.1 + s)).2 i j
      rw [LinearEquiv.apply_symm_apply] at h1
      rw [← h1]
      have h2 := congrFun (hcomp (fun t => z2ToBool ((z.1 + s) t))) (matIdx i j)
      rw [← h2]
      change boolToZ2 ((C.outputs (matIdx i j)).eval
        (C.program.allWires (fun t => z2ToBool ((z.1 + s) t)))) = _
      simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
    rw [hfun]
    have hsplit : (fun z : V => boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w (z.1 + s)) =
        (fun _ : V => boolToZ2 (C.outputs (matIdx i j)).const) +
        (fun z : V => ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w (z.1 + s)) := rfl
    rw [hsplit, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
    calc ∑ w : Fin (n * n + n * n + C.mcSize),
            polarForm (fun z : V => boolToZ2 ((C.outputs (matIdx i j)).mask w) *
              C.program.wireZ2 w (z.1 + s)) (p₁ X) (p₂ Y)
        = ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * ∑ r : Fin R, coeff w r * (G r X * H r Y) :=
            Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hcoeff w X Y]
      _ = ∑ r : Fin R, outCoeff i j r * (G r X * H r Y) := by
            dsimp only [outCoeff]
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
  -- Affine shift `s = (A₀, B₀)` cancels identically in `polarForm (A * B)`!
  set A₀ : Matrix (Fin n) (Fin n) (ZMod 2) := ((packMatPair n).symm s).1
  set B₀ : Matrix (Fin n) (Fin n) (ZMod 2) := ((packMatPair n).symm s).2
  have hpf_entry : ∀ (u t : Fin n) X Y,
      polarForm (fun z : V => (((packMatPair n).symm (z.1 + s)).1 *
          ((packMatPair n).symm (z.1 + s)).2) u t) (p₁ X) (p₂ Y) = (ΦA X * ΦB Y) u t := by
    intro u t X Y
    have hs_eq : (packMatPair n).symm s = (A₀, B₀) := rfl
    have h1 : (packMatPair n).symm ((p₁ X + p₂ Y).1 + s) = (ΦA X + Λ (ΦB Y) + A₀, ΦB Y + B₀) := by
      rw [map_add, hs_eq]
      have hadd : (p₁ X + p₂ Y).1 = packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y) := by
        change packMatPair n (ΦA X, 0) + packMatPair n (Λ (ΦB Y), ΦB Y) = _
        rw [← map_add]; simp
      rw [hadd, LinearEquiv.symm_apply_apply]; rfl
    have h2 : (packMatPair n).symm ((p₁ X).1 + s) = (ΦA X + A₀, B₀) := by
      rw [map_add, hs_eq]; change (packMatPair n).symm (packMatPair n (ΦA X, 0)) + (A₀, B₀) = _
      rw [LinearEquiv.symm_apply_apply]; simp
    have h3 : (packMatPair n).symm ((p₂ Y).1 + s) = (Λ (ΦB Y) + A₀, ΦB Y + B₀) := by
      rw [map_add, hs_eq]; change (packMatPair n).symm (packMatPair n (Λ (ΦB Y), ΦB Y)) + (A₀, B₀) = _
      rw [LinearEquiv.symm_apply_apply]; rfl
    have h4 : (packMatPair n).symm ((0 : V).1 + s) = (A₀, B₀) := by
      change (packMatPair n).symm (0 + s) = (A₀, B₀); rw [zero_add]
    dsimp only [polarForm]
    rw [h1, h2, h3, h4]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply]
    set M1 := (ΦA X * ΦB Y) u t
    set M2 := (ΦA X * B₀) u t
    set M3 := (Λ (ΦB Y) * ΦB Y) u t
    set M4 := (Λ (ΦB Y) * B₀) u t
    set M5 := (A₀ * ΦB Y) u t
    set M6 := (A₀ * B₀) u t
    calc (M1 + M3 + M5 + (M2 + M4 + M6)) + (M2 + M6) + (M3 + M5 + (M4 + M6)) + M6
        = M1 + (M2 + M2) + (M3 + M3) + (M4 + M4) + (M5 + M5) + (M6 + M6) + (M6 + M6) := by ring
      _ = M1 := by simp [zmod2_add_self]
  exact mmRectTensorRank_le_of_decomp
    { U := fun r a b => G r (Matrix.single a b 1)
      V := fun r c' d => H r (Matrix.single c' d 1)
      W := fun r i j => ∑ u : Fin n, ∑ t : Fin n, P i u * outCoeff u t r * Q t j
      spec := fun i j a b c' d => by
        let X : Matrix (Fin p) (Fin k) (ZMod 2) := Matrix.single a b 1
        let Y : Matrix (Fin k) (Fin q) (ZMod 2) := Matrix.single c' d 1
        have hLHS : ∑ r : Fin R, G r X * H r Y *
              (∑ u : Fin n, ∑ t : Fin n, P i u * outCoeff u t r * Q t j) =
            (P * (ΦA X * ΦB Y) * Q) i j := by
          calc ∑ r : Fin R, G r X * H r Y *
                (∑ u : Fin n, ∑ t : Fin n, P i u * outCoeff u t r * Q t j)
              = ∑ u : Fin n, ∑ t : Fin n, P i u *
                  (∑ r : Fin R, outCoeff u t r * (G r X * H r Y)) * Q t j := by
                  simp_rw [Finset.mul_sum, Finset.sum_mul]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun u _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun t _ => ?_
                  refine Finset.sum_congr rfl fun r _ => by ring
            _ = ∑ u : Fin n, ∑ t : Fin n, P i u * (ΦA X * ΦB Y) u t * Q t j := by
                  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
                  rw [← hout_pf u t X Y, hpf_entry u t X Y]
            _ = (P * (ΦA X * ΦB Y) * Q) i j := by
                  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
                  rw [Finset.sum_comm]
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

/-- **Affine-Shifted `A`-Anchored Cross-Polar Bridge (Square `MM_c`):**
Symmetric `A`-anchored version with `p₁(X) = (ΦA X, Λ' (ΦA X))` and `p₂(Y) = (0, ΦB Y)`. -/
theorem cross_polar_rect_tensor_rank_le_A {n p k q R : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (s : Fin (n * n + n * n) → ZMod 2)
    (ΦA : Matrix (Fin p) (Fin k) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (ΦB : Matrix (Fin k) (Fin q) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (P : Matrix (Fin p) (Fin n) (ZMod 2))
    (Q : Matrix (Fin n) (Fin q) (ZMod 2))
    (hA_in : ∀ X, packMatPair n (ΦA X, Λ' (ΦA X)) ∈ V)
    (hB_in : ∀ Y, packMatPair n (0, ΦB Y) ∈ V)
    (hEx : ∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y)
    (G : Fin R → Matrix (Fin p) (Fin k) (ZMod 2) → ZMod 2)
    (H : Fin R → Matrix (Fin k) (Fin q) (ZMod 2) → ZMod 2)
    (hspan : ∀ w : Fin (n * n + n * n + C.mcSize), ∃ coeff : Fin R → ZMod 2,
      ∀ X Y,
        polarForm (fun z : V => C.program.wireZ2 w (z.1 + s))
          ⟨packMatPair n (ΦA X, Λ' (ΦA X)), hA_in X⟩
          ⟨packMatPair n (0, ΦB Y), hB_in Y⟩ =
        ∑ r : Fin R, coeff r * (G r X * H r Y)) :
    mmRectTensorRank (ZMod 2) p k q ≤ R := by
  classical
  choose coeff hcoeff using hspan
  let outCoeff : Fin n → Fin n → Fin R → ZMod 2 := fun i j r =>
    ∑ w : Fin (n * n + n * n + C.mcSize),
      boolToZ2 ((C.outputs (matIdx i j)).mask w) * coeff w r
  let p₁ : Matrix (Fin p) (Fin k) (ZMod 2) → V := fun X => ⟨packMatPair n (ΦA X, Λ' (ΦA X)), hA_in X⟩
  let p₂ : Matrix (Fin k) (Fin q) (ZMod 2) → V := fun Y => ⟨packMatPair n (0, ΦB Y), hB_in Y⟩
  have hout_pf : ∀ (i j : Fin n) X Y,
      polarForm (fun z : V => (((packMatPair n).symm (z.1 + s)).1 *
          ((packMatPair n).symm (z.1 + s)).2) i j) (p₁ X) (p₂ Y) =
        ∑ r : Fin R, outCoeff i j r * (G r X * H r Y) := by
    intro i j X Y
    have hfun : (fun z : V => (((packMatPair n).symm (z.1 + s)).1 *
          ((packMatPair n).symm (z.1 + s)).2) i j) =
        fun z : V => boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w (z.1 + s) := by
      funext z
      have h1 := boolToZ2_f2MM_packMatPair ((packMatPair n).symm (z.1 + s)).1
        ((packMatPair n).symm (z.1 + s)).2 i j
      rw [LinearEquiv.apply_symm_apply] at h1
      rw [← h1]
      have h2 := congrFun (hcomp (fun t => z2ToBool ((z.1 + s) t))) (matIdx i j)
      rw [← h2]
      change boolToZ2 ((C.outputs (matIdx i j)).eval
        (C.program.allWires (fun t => z2ToBool ((z.1 + s) t)))) = _
      simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
    rw [hfun]
    have hsplit : (fun z : V => boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w (z.1 + s)) =
        (fun _ : V => boolToZ2 (C.outputs (matIdx i j)).const) +
        (fun z : V => ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w (z.1 + s)) := rfl
    rw [hsplit, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
    calc ∑ w : Fin (n * n + n * n + C.mcSize),
            polarForm (fun z : V => boolToZ2 ((C.outputs (matIdx i j)).mask w) *
              C.program.wireZ2 w (z.1 + s)) (p₁ X) (p₂ Y)
        = ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * ∑ r : Fin R, coeff w r * (G r X * H r Y) :=
            Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hcoeff w X Y]
      _ = ∑ r : Fin R, outCoeff i j r * (G r X * H r Y) := by
            dsimp only [outCoeff]
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
  set A₀ : Matrix (Fin n) (Fin n) (ZMod 2) := ((packMatPair n).symm s).1
  set B₀ : Matrix (Fin n) (Fin n) (ZMod 2) := ((packMatPair n).symm s).2
  have hpf_entry : ∀ (u t : Fin n) X Y,
      polarForm (fun z : V => (((packMatPair n).symm (z.1 + s)).1 *
          ((packMatPair n).symm (z.1 + s)).2) u t) (p₁ X) (p₂ Y) = (ΦA X * ΦB Y) u t := by
    intro u t X Y
    have hs_eq : (packMatPair n).symm s = (A₀, B₀) := rfl
    have h1 : (packMatPair n).symm ((p₁ X + p₂ Y).1 + s) = (ΦA X + A₀, Λ' (ΦA X) + ΦB Y + B₀) := by
      rw [map_add, hs_eq]
      have hadd : (p₁ X + p₂ Y).1 = packMatPair n (ΦA X, Λ' (ΦA X) + ΦB Y) := by
        change packMatPair n (ΦA X, Λ' (ΦA X)) + packMatPair n (0, ΦB Y) = _
        rw [← map_add]; simp
      rw [hadd, LinearEquiv.symm_apply_apply]; rfl
    have h2 : (packMatPair n).symm ((p₁ X).1 + s) = (ΦA X + A₀, Λ' (ΦA X) + B₀) := by
      rw [map_add, hs_eq]; change (packMatPair n).symm (packMatPair n (ΦA X, Λ' (ΦA X))) + (A₀, B₀) = _
      rw [LinearEquiv.symm_apply_apply]; rfl
    have h3 : (packMatPair n).symm ((p₂ Y).1 + s) = (A₀, ΦB Y + B₀) := by
      rw [map_add, hs_eq]; change (packMatPair n).symm (packMatPair n (0, ΦB Y)) + (A₀, B₀) = _
      rw [LinearEquiv.symm_apply_apply]; simp
    have h4 : (packMatPair n).symm ((0 : V).1 + s) = (A₀, B₀) := by
      change (packMatPair n).symm (0 + s) = (A₀, B₀); rw [zero_add]
    dsimp only [polarForm]
    rw [h1, h2, h3, h4]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply]
    set M1 := (ΦA X * ΦB Y) u t
    set M2 := (ΦA X * Λ' (ΦA X)) u t
    set M3 := (ΦA X * B₀) u t
    set M4 := (A₀ * Λ' (ΦA X)) u t
    set M5 := (A₀ * ΦB Y) u t
    set M6 := (A₀ * B₀) u t
    calc (M2 + M4 + (M1 + M5) + (M3 + M6)) + (M2 + M4 + (M3 + M6)) + (M5 + M6) + M6
        = M1 + (M2 + M2) + (M3 + M3) + (M4 + M4) + (M5 + M5) + (M6 + M6) + (M6 + M6) := by ring
      _ = M1 := by simp [zmod2_add_self]
  exact mmRectTensorRank_le_of_decomp
    { U := fun r a b => G r (Matrix.single a b 1)
      V := fun r c' d => H r (Matrix.single c' d 1)
      W := fun r i j => ∑ u : Fin n, ∑ t : Fin n, P i u * outCoeff u t r * Q t j
      spec := fun i j a b c' d => by
        let X : Matrix (Fin p) (Fin k) (ZMod 2) := Matrix.single a b 1
        let Y : Matrix (Fin k) (Fin q) (ZMod 2) := Matrix.single c' d 1
        have hLHS : ∑ r : Fin R, G r X * H r Y *
              (∑ u : Fin n, ∑ t : Fin n, P i u * outCoeff u t r * Q t j) =
            (P * (ΦA X * ΦB Y) * Q) i j := by
          calc ∑ r : Fin R, G r X * H r Y *
                (∑ u : Fin n, ∑ t : Fin n, P i u * outCoeff u t r * Q t j)
              = ∑ u : Fin n, ∑ t : Fin n, P i u *
                  (∑ r : Fin R, outCoeff u t r * (G r X * H r Y)) * Q t j := by
                  simp_rw [Finset.mul_sum, Finset.sum_mul]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun u _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun t _ => ?_
                  refine Finset.sum_congr rfl fun r _ => by ring
            _ = ∑ u : Fin n, ∑ t : Fin n, P i u * (ΦA X * ΦB Y) u t * Q t j := by
                  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
                  rw [← hout_pf u t X Y, hpf_entry u t X Y]
            _ = (P * (ΦA X * ΦB Y) * Q) i j := by
                  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
                  rw [Finset.sum_comm]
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

/-- **`[AFFINE-SHIFTED UNIVERSAL SEPARABLE POLAR-FORM BRIDGE]`:**
Extends Track 23's `separable_polarForm_span_tensor_rank_le` to arbitrary affine subspaces `V + s`! -/
theorem separable_polarForm_affine_tensor_rank_le {n h R : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (s : Fin (n * n + n * n) → ZMod 2)
    (hcodim : (n * n + n * n) - finrank (ZMod 2) V ≤ h)
    (G H : Fin R → V → ZMod 2)
    (hspan : ∀ w : Fin (n * n + n * n + C.mcSize), ∃ coeff : Fin R → ZMod 2,
      ∀ x y : V, polarForm (fun z : V => C.program.wireZ2 w (z.1 + s)) x y =
        ∑ r : Fin R, coeff r * (G r x * H r y)) :
    f2MMTensorRank (n - Nat.sqrt h) ≤ R := by
  let Vmat : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    V.comap (packMatPair n).toLinearMap
  have hVmat_dim : finrank (ZMod 2) Vmat = finrank (ZMod 2) V := by
    have heq : Vmat.map (packMatPair n).toLinearMap = V := by
      ext z; simp only [Submodule.mem_map, Vmat, Submodule.mem_comap]
      exact ⟨fun ⟨p, hp, hpz⟩ => hpz ▸ hp, fun hz => ⟨(packMatPair n).symm z, by simpa using hz, by simp⟩⟩
    rw [← heq, (packMatPair n).finrank_map_eq]
  have hcodim_mat : (n * n + n * n) - finrank (ZMod 2) Vmat ≤ h := by rw [hVmat_dim]; exact hcodim
  obtain ⟨ΦA, ΦB, Λ, P, Q, hMem, hEx⟩ := polarized_sharp_square_extraction Vmat hcodim_mat
  have hA_in : ∀ X, packMatPair n (ΦA X, 0) ∈ V := fun X => by
    have h : (ΦA X, (0 : Matrix (Fin n) (Fin n) (ZMod 2))) ∈ Vmat := by simpa [map_zero] using hMem X 0
    exact h
  have hB_in : ∀ Y, packMatPair n (Λ (ΦB Y), ΦB Y) ∈ V := fun Y => by
    have h : (Λ (ΦB Y), ΦB Y) ∈ Vmat := by simpa [map_zero] using hMem 0 Y
    exact h
  exact cross_polar_rect_tensor_rank_le_B C hcomp V s ΦA ΦB Λ P Q hA_in hB_in hEx
    (fun r X => G r ⟨packMatPair n (ΦA X, 0), hA_in X⟩)
    (fun r Y => H r ⟨packMatPair n (Λ (ΦB Y), ΦB Y), hB_in Y⟩)
    (fun w => by
      obtain ⟨coeff, hc⟩ := hspan w
      exact ⟨coeff, fun X Y => hc _ _⟩)

/-- Exact `A`-anchored square polarized extraction over EVERY field `K` (from transpose swap!). -/
theorem polarized_sharp_square_extraction_A {K : Type*} [Field K] {n h : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hcodim : (n * n + n * n) - finrank K V ≤ h) :
    let c := n - Nat.sqrt h
    ∃ (ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (Λ' : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin c) (Fin n) K)
      (Q : Matrix (Fin n) (Fin c) K),
      (∀ X, (ΦA X, Λ' (ΦA X)) ∈ V) ∧
      (∀ Y, ((0 : Matrix (Fin n) (Fin n) K), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  intro c
  let tswap : (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) ≃ₗ[K]
      (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
    { toFun := fun p => (p.2ᵀ, p.1ᵀ)
      invFun := fun p => (p.2ᵀ, p.1ᵀ)
      map_add' := fun _ _ => Prod.ext (Matrix.transpose_add _ _) (Matrix.transpose_add _ _)
      map_smul' := fun _ _ => Prod.ext (Matrix.transpose_smul _ _) (Matrix.transpose_smul _ _)
      left_inv := fun _ => Prod.ext (Matrix.transpose_transpose _) (Matrix.transpose_transpose _)
      right_inv := fun _ => Prod.ext (Matrix.transpose_transpose _) (Matrix.transpose_transpose _) }
  let V' := V.map tswap.toLinearMap
  have hcodim' : (n * n + n * n) - finrank K V' ≤ h := by
    rw [tswap.finrank_map_eq]; exact hcodim
  obtain ⟨ΨA, ΨB, Λ, P', Q', hMem', hEx'⟩ := polarized_sharp_square_extraction V' hcodim'
  let ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => (ΨB Xᵀ)ᵀ
      map_add' := fun _ _ => by rw [Matrix.transpose_add, map_add, Matrix.transpose_add]
      map_smul' := fun _ _ => by rw [Matrix.transpose_smul, map_smul, Matrix.transpose_smul]; rfl }
  let ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun Y => (ΨA Yᵀ)ᵀ
      map_add' := fun _ _ => by rw [Matrix.transpose_add, map_add, Matrix.transpose_add]
      map_smul' := fun _ _ => by rw [Matrix.transpose_smul, map_smul, Matrix.transpose_smul]; rfl }
  let Λ' : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun A => (Λ Aᵀ)ᵀ
      map_add' := fun _ _ => by rw [Matrix.transpose_add, map_add, Matrix.transpose_add]
      map_smul' := fun _ _ => by rw [Matrix.transpose_smul, map_smul, Matrix.transpose_smul]; rfl }
  refine ⟨ΦA, ΦB, Λ', Q'ᵀ, P'ᵀ, fun X => ?_, fun Y => ?_, fun X Y => ?_⟩
  · have h := hMem' 0 Xᵀ
    simp only [map_zero, zero_add] at h
    rcases h with ⟨p, hp, hpeq⟩
    have hp1 : p.2ᵀ = Λ (ΨB Xᵀ) := congrArg Prod.fst hpeq
    have hp2 : p.1ᵀ = ΨB Xᵀ := congrArg Prod.snd hpeq
    have hpeq' : p = (ΦA X, Λ' (ΦA X)) := Prod.ext
      (by calc p.1 = (p.1ᵀ)ᵀ := (Matrix.transpose_transpose _).symm
            _ = (ΨB Xᵀ)ᵀ := by rw [hp2])
      (by calc p.2 = (p.2ᵀ)ᵀ := (Matrix.transpose_transpose _).symm
            _ = (Λ (ΨB Xᵀ))ᵀ := by rw [hp1]
            _ = (Λ ((ΨB Xᵀ)ᵀ)ᵀ)ᵀ := by rw [Matrix.transpose_transpose])
    rwa [← hpeq']
  · have h := hMem' Yᵀ 0
    simp only [map_zero, add_zero] at h
    rcases h with ⟨p, hp, hpeq⟩
    have hp1 : p.2ᵀ = ΨA Yᵀ := congrArg Prod.fst hpeq
    have hp2 : p.1ᵀ = 0 := congrArg Prod.snd hpeq
    have hpeq' : p = (0, ΦB Y) := Prod.ext
      (by calc p.1 = (p.1ᵀ)ᵀ := (Matrix.transpose_transpose _).symm
            _ = (0 : Matrix (Fin n) (Fin n) K)ᵀ := by rw [hp2]
            _ = 0 := Matrix.transpose_zero)
      (by calc p.2 = (p.2ᵀ)ᵀ := (Matrix.transpose_transpose _).symm
            _ = (ΨA Yᵀ)ᵀ := by rw [hp1])
    rwa [← hpeq']
  · calc Q'ᵀ * (ΦA X * ΦB Y) * P'ᵀ
        = Q'ᵀ * ((ΨB Xᵀ)ᵀ * (ΨA Yᵀ)ᵀ) * P'ᵀ := rfl
      _ = (P' * (ΨA Yᵀ * ΨB Xᵀ) * Q')ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (Yᵀ * Xᵀ)ᵀ := by rw [hEx' Yᵀ Xᵀ]
      _ = X * Y := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]

end CosetDicksonAndBridges

/-! ## Section 2: Front A — End-to-End `d_mix` Sharpening, Arbitrary-Degree `Pure_B` Preprocessing, & Explicit `≥ n²` Separation Circuit -/

section FrontADMix

open Module

/-- Submodule `Deg_≤2(V) + Pure_B(V)` on a subspace `V ≤ 𝔽₂^{2n²}`. -/
def deg2PureBSubmodule {n : ℕ} (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) :
    Submodule (ZMod 2) (V → ZMod 2) :=
  degLeSubmodule V 2 ⊔ pureBSubmodule V

/-- Submodule `Deg_≤2(V) + Pure_A(V)` on a subspace `V ≤ 𝔽₂^{2n²}`. -/
def deg2PureASubmodule {n : ℕ} (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) :
    Submodule (ZMod 2) (V → ZMod 2) :=
  degLeSubmodule V 2 ⊔ pureASubmodule V

/-- Wire-span quotient dimension on `V` modulo `Deg_≤2(V) + Pure_B(V)`. -/
noncomputable def mixedCubicSpanDimOnB {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2)
      (Set.range fun i : Fin (n * n + n * n + m) =>
        Submodule.Quotient.mk (p := deg2PureBSubmodule V) (fun x : V => P.wireZ2 i x.1)))

/-- Wire-span quotient dimension on `V` modulo `Deg_≤2(V) + Pure_A(V)`. -/
noncomputable def mixedCubicSpanDimOnA {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2)
      (Set.range fun i : Fin (n * n + n * n + m) =>
        Submodule.Quotient.mk (p := deg2PureASubmodule V) (fun x : V => P.wireZ2 i x.1)))

/-- Global `B`-anchored mixed cubic span dimension: `dim(Wires / (Deg_≤2 + Pure_B))`. -/
noncomputable def mixedCubicSpanDimB {n m : ℕ} (P : MCProgram (n * n + n * n) m) : ℕ :=
  mixedCubicSpanDimOnB P ⊤

/-- Global `A`-anchored mixed cubic span dimension: `dim(Wires / (Deg_≤2 + Pure_A))`. -/
noncomputable def mixedCubicSpanDimA {n m : ℕ} (P : MCProgram (n * n + n * n) m) : ℕ :=
  mixedCubicSpanDimOnA P ⊤

/-- Two-sided optimal one-sided mixed cubic span dimension `d_mix(P) = min(d_B(P), d_A(P))`. -/
noncomputable def d_mix {n m : ℕ} (P : MCProgram (n * n + n * n) m) : ℕ :=
  min (mixedCubicSpanDimB P) (mixedCubicSpanDimA P)

lemma mixedCubicSpanDimB_le_cubicSpanDim {n m : ℕ} (P : MCProgram (n * n + n * n) m) :
    mixedCubicSpanDimB P ≤ cubicSpanDim P := by
  let V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2) := ⊤
  let S2 := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (n * n + n * n + m) =>
      Submodule.Quotient.mk (p := degLeSubmodule V 2) (fun x : V => P.wireZ2 i x.1))
  let SB := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (n * n + n * n + m) =>
      Submodule.Quotient.mk (p := deg2PureBSubmodule V) (fun x : V => P.wireZ2 i x.1))
  let qmap : ((V → ZMod 2) ⧸ degLeSubmodule V 2) →ₗ[ZMod 2] ((V → ZMod 2) ⧸ deg2PureBSubmodule V) :=
    Submodule.mapQ (degLeSubmodule V 2) (deg2PureBSubmodule V) LinearMap.id
      (fun f hf => Submodule.mem_sup_left hf)
  have hmap_eq : S2.map qmap = SB := by
    dsimp only [S2, SB]
    rw [Submodule.map_span]
    congr 1; ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rfl
  change finrank (ZMod 2) SB ≤ finrank (ZMod 2) S2
  rw [← hmap_eq]
  exact Submodule.finrank_map_le qmap S2

lemma d_mix_le_cubicSpanDim {n m : ℕ} (P : MCProgram (n * n + n * n) m) :
    d_mix P ≤ cubicSpanDim P :=
  le_trans (Nat.min_le_left _ _) (mixedCubicSpanDimB_le_cubicSpanDim P)

lemma mixedCubicSpanDimOnB_strict_drop_span {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    {V₁ V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)} (hle : V₁ ≤ V)
    (f : V → ZMod 2)
    (hmem : Submodule.Quotient.mk (p := deg2PureBSubmodule V) f ∈
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin (n * n + n * n + m) =>
          Submodule.Quotient.mk (p := deg2PureBSubmodule V) (fun x : V => P.wireZ2 i x.1)))
    (hnot : f ∉ deg2PureBSubmodule V)
    (hyes : (fun x : V₁ => f (Submodule.inclusion hle x)) ∈ deg2PureBSubmodule V₁) :
    mixedCubicSpanDimOnB P V₁ + 1 ≤ mixedCubicSpanDimOnB P V := by
  let S_V := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (n * n + n * n + m) =>
      Submodule.Quotient.mk (p := deg2PureBSubmodule V) (fun x : V => P.wireZ2 i x.1))
  let S_V₁ := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (n * n + n * n + m) =>
      Submodule.Quotient.mk (p := deg2PureBSubmodule V₁) (fun x : V₁ => P.wireZ2 i x.1))
  let res : (V → ZMod 2) →ₗ[ZMod 2] (V₁ → ZMod 2) :=
    { toFun := fun g x => g (Submodule.inclusion hle x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_le : deg2PureBSubmodule V ≤ (deg2PureBSubmodule V₁).comap res := by
    intro g hg
    rcases Submodule.mem_sup.mp hg with ⟨g1, hg1, g2, ⟨h2, hg2⟩, rfl⟩
    refine Submodule.add_mem _ (Submodule.mem_sup_left (isDegLe_comp_linear (Submodule.inclusion hle) hg1))
      (Submodule.mem_sup_right ⟨h2, fun x => hg2 (Submodule.inclusion hle x)⟩)
  let qmap : ((V → ZMod 2) ⧸ deg2PureBSubmodule V) →ₗ[ZMod 2]
      ((V₁ → ZMod 2) ⧸ deg2PureBSubmodule V₁) :=
    Submodule.mapQ (deg2PureBSubmodule V) (deg2PureBSubmodule V₁) res hres_le
  have hmap_eq : S_V.map qmap = S_V₁ := by
    dsimp only [S_V, S_V₁]
    rw [Submodule.map_span]
    congr 1; ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rfl
  let φ : S_V →ₗ[ZMod 2] ((V₁ → ZMod 2) ⧸ deg2PureBSubmodule V₁) := qmap.comp S_V.subtype
  have hrg : LinearMap.range φ = S_V₁ := by
    rw [← hmap_eq]; ext y; simp [φ, LinearMap.mem_range, Submodule.mem_map]
  let qf : S_V := ⟨Submodule.Quotient.mk (p := deg2PureBSubmodule V) f, hmem⟩
  have hqf_ne : qf ≠ 0 := by
    intro h0
    have hval : Submodule.Quotient.mk (p := deg2PureBSubmodule V) f = 0 := congrArg Subtype.val h0
    rw [Submodule.Quotient.mk_eq_zero] at hval
    exact hnot hval
  have hqf_ker : qf ∈ LinearMap.ker φ := by
    change qmap (Submodule.Quotient.mk (p := deg2PureBSubmodule V) f) = 0
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hyes
  have hker_pos : 1 ≤ finrank (ZMod 2) (LinearMap.ker φ) := by
    have hne_bot : LinearMap.ker φ ≠ ⊥ := by
      intro hbot; rw [hbot] at hqf_ker; exact hqf_ne hqf_ker
    have h0 : finrank (ZMod 2) (LinearMap.ker φ) ≠ 0 := fun hz =>
      hne_bot (Submodule.finrank_eq_zero.mp hz)
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrg] at hrn
  change finrank (ZMod 2) S_V₁ + 1 ≤ finrank (ZMod 2) S_V
  omega

lemma mixedCubicSpanDimOnA_strict_drop_span {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    {V₁ V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)} (hle : V₁ ≤ V)
    (f : V → ZMod 2)
    (hmem : Submodule.Quotient.mk (p := deg2PureASubmodule V) f ∈
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin (n * n + n * n + m) =>
          Submodule.Quotient.mk (p := deg2PureASubmodule V) (fun x : V => P.wireZ2 i x.1)))
    (hnot : f ∉ deg2PureASubmodule V)
    (hyes : (fun x : V₁ => f (Submodule.inclusion hle x)) ∈ deg2PureASubmodule V₁) :
    mixedCubicSpanDimOnA P V₁ + 1 ≤ mixedCubicSpanDimOnA P V := by
  let S_V := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (n * n + n * n + m) =>
      Submodule.Quotient.mk (p := deg2PureASubmodule V) (fun x : V => P.wireZ2 i x.1))
  let S_V₁ := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (n * n + n * n + m) =>
      Submodule.Quotient.mk (p := deg2PureASubmodule V₁) (fun x : V₁ => P.wireZ2 i x.1))
  let res : (V → ZMod 2) →ₗ[ZMod 2] (V₁ → ZMod 2) :=
    { toFun := fun g x => g (Submodule.inclusion hle x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_le : deg2PureASubmodule V ≤ (deg2PureASubmodule V₁).comap res := by
    intro g hg
    rcases Submodule.mem_sup.mp hg with ⟨g1, hg1, g2, ⟨h2, hg2⟩, rfl⟩
    refine Submodule.add_mem _ (Submodule.mem_sup_left (isDegLe_comp_linear (Submodule.inclusion hle) hg1))
      (Submodule.mem_sup_right ⟨h2, fun x => hg2 (Submodule.inclusion hle x)⟩)
  let qmap : ((V → ZMod 2) ⧸ deg2PureASubmodule V) →ₗ[ZMod 2]
      ((V₁ → ZMod 2) ⧸ deg2PureASubmodule V₁) :=
    Submodule.mapQ (deg2PureASubmodule V) (deg2PureASubmodule V₁) res hres_le
  have hmap_eq : S_V.map qmap = S_V₁ := by
    dsimp only [S_V, S_V₁]
    rw [Submodule.map_span]
    congr 1; ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rfl
  let φ : S_V →ₗ[ZMod 2] ((V₁ → ZMod 2) ⧸ deg2PureASubmodule V₁) := qmap.comp S_V.subtype
  have hrg : LinearMap.range φ = S_V₁ := by
    rw [← hmap_eq]; ext y; simp [φ, LinearMap.mem_range, Submodule.mem_map]
  let qf : S_V := ⟨Submodule.Quotient.mk (p := deg2PureASubmodule V) f, hmem⟩
  have hqf_ne : qf ≠ 0 := by
    intro h0
    have hval : Submodule.Quotient.mk (p := deg2PureASubmodule V) f = 0 := congrArg Subtype.val h0
    rw [Submodule.Quotient.mk_eq_zero] at hval
    exact hnot hval
  have hqf_ker : qf ∈ LinearMap.ker φ := by
    change qmap (Submodule.Quotient.mk (p := deg2PureASubmodule V) f) = 0
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hyes
  have hker_pos : 1 ≤ finrank (ZMod 2) (LinearMap.ker φ) := by
    have hne_bot : LinearMap.ker φ ≠ ⊥ := by
      intro hbot; rw [hbot] at hqf_ker; exact hqf_ne hqf_ker
    have h0 : finrank (ZMod 2) (LinearMap.ker φ) ≠ 0 := fun hz =>
      hne_bot (Submodule.finrank_eq_zero.mp hz)
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrg] at hrn
  change finrank (ZMod 2) S_V₁ + 1 ≤ finrank (ZMod 2) S_V
  omega

lemma affine_wire_comb_mem_mixedQuotB_span {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (c : ZMod 2) (coeff : Fin (n * n + n * n + m) → ZMod 2) :
    Submodule.Quotient.mk (p := deg2PureBSubmodule V)
        (fun x : V => c + ∑ j : Fin (n * n + n * n + m), coeff j * P.wireZ2 j x.1) ∈
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin (n * n + n * n + m) =>
          Submodule.Quotient.mk (p := deg2PureBSubmodule V) (fun x : V => P.wireZ2 i x.1)) := by
  have hsplit : (fun x : V => c + ∑ j : Fin (n * n + n * n + m), coeff j * P.wireZ2 j x.1) =
      (fun _ : V => c) + ∑ j : Fin (n * n + n * n + m), coeff j • (fun x : V => P.wireZ2 j x.1) := by
    funext x; simp [Finset.sum_apply, smul_eq_mul]
  rw [hsplit, Submodule.Quotient.mk_add]
  have hc0 : Submodule.Quotient.mk (p := deg2PureBSubmodule V) (fun _ : V => c) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left (isDegLe_const 2 c))
  rw [hc0, zero_add]
  change (deg2PureBSubmodule V).mkQ (∑ j, coeff j • (fun x : V => P.wireZ2 j x.1)) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

lemma affine_wire_comb_mem_mixedQuotA_span {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (c : ZMod 2) (coeff : Fin (n * n + n * n + m) → ZMod 2) :
    Submodule.Quotient.mk (p := deg2PureASubmodule V)
        (fun x : V => c + ∑ j : Fin (n * n + n * n + m), coeff j * P.wireZ2 j x.1) ∈
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin (n * n + n * n + m) =>
          Submodule.Quotient.mk (p := deg2PureASubmodule V) (fun x : V => P.wireZ2 i x.1)) := by
  have hsplit : (fun x : V => c + ∑ j : Fin (n * n + n * n + m), coeff j * P.wireZ2 j x.1) =
      (fun _ : V => c) + ∑ j : Fin (n * n + n * n + m), coeff j • (fun x : V => P.wireZ2 j x.1) := by
    funext x; simp [Finset.sum_apply, smul_eq_mul]
  rw [hsplit, Submodule.Quotient.mk_add]
  have hc0 : Submodule.Quotient.mk (p := deg2PureASubmodule V) (fun _ : V => c) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left (isDegLe_const 2 c))
  rw [hc0, zero_add]
  change (deg2PureASubmodule V).mkQ (∑ j, coeff j • (fun x : V => P.wireZ2 j x.1)) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Gate-Level One-Sided Arbitrary-Degree Pure-`B` Preprocessing Predicate (`IsDeg3OrPureBPrep`):**
Every gate `g < m` of `P` is EITHER:
1. An **arbitrary-degree** pure-`B` wire (`IsPureB`), OR
2. An individual **`Aff(A, B) · Pure_B`** gate (`u * v` with `IsDegLe 1 u` and arbitrary-degree `IsPureB v`), OR
3. A **degree-`≤ 3` gate** whose wire and operands (via an equivalent affine combination of earlier wires)
   are `IsDegLe 3` on `V`!
Every `IsDegLeProgram 3 P` automatically satisfies `IsDeg3OrPureBPrep P` via branch (3). -/
def IsDeg3OrPureBPrepOn {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) : Prop :=
  ∀ g : Fin m,
    IsPureB V (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∨
    (∃ (u v : V → ZMod 2),
      (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 = u x * v x) ∧
      IsDegLe 1 u ∧ IsPureB V v) ∨
    (∃ (L₁ L₂ : MCAffine (n * n + n * n + g.1)),
      (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 =
        (boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1),
          boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
        (boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1),
          boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      IsDegLe 3 (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∧
      IsDegLe 3 (fun x : V => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1),
        boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
      IsDegLe 3 (fun x : V => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1),
        boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1))

/-- Symmetric `A`-side gate-level preprocessing predicate (`IsDeg3OrPureAPrepOn`). -/
def IsDeg3OrPureAPrepOn {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) : Prop :=
  ∀ g : Fin m,
    IsPureA V (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∨
    (∃ (u v : V → ZMod 2),
      (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 = u x * v x) ∧
      IsDegLe 1 u ∧ IsPureA V v) ∨
    (∃ (L₁ L₂ : MCAffine (n * n + n * n + g.1)),
      (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 =
        (boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1),
          boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
        (boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1),
          boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      IsDegLe 3 (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∧
      IsDegLe 3 (fun x : V => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1),
        boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
      IsDegLe 3 (fun x : V => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1),
        boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1))

abbrev IsDeg3OrPureBPrep {n m : ℕ} (P : MCProgram (n * n + n * n) m) : Prop :=
  IsDeg3OrPureBPrepOn P ⊤

abbrev IsDeg3OrPureAPrep {n m : ℕ} (P : MCProgram (n * n + n * n) m) : Prop :=
  IsDeg3OrPureAPrepOn P ⊤

private lemma isDegLe_restrict_fast {N d : ℕ}
    {V₁ V : Submodule (ZMod 2) (Fin N → ZMod 2)} (hle : V₁ ≤ V)
    (g : (Fin N → ZMod 2) → ZMod 2) (hg : IsDegLe d (fun x : V => g x.1)) :
    IsDegLe d (fun x : V₁ => g x.1) := fun dirs x => by
  have h := f2DerivIter_comp_linear (Submodule.inclusion hle) dirs (fun y : V => g y.1) x
  change f2DerivIter dirs (fun z : V₁ => g (Submodule.inclusion hle z).1) x = 0
  rw [h]; exact hg _ _

lemma isDeg3OrPureBPrepOn_restrict {n m : ℕ} {P : MCProgram (n * n + n * n) m}
    {V₁ V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)} (hle : V₁ ≤ V)
    (h : IsDeg3OrPureBPrepOn P V) : IsDeg3OrPureBPrepOn P V₁ := by
  intro g
  rcases h g with ⟨hB, heq⟩ | ⟨u, v, huv, hu1, ⟨hB, hvB⟩⟩ | ⟨L₁, L₂, hgate, hw3, hu3, hv3⟩
  · exact Or.inl ⟨hB, fun x => heq (Submodule.inclusion hle x)⟩
  · exact Or.inr (Or.inl ⟨fun x => u (Submodule.inclusion hle x), fun x => v (Submodule.inclusion hle x),
      fun x => huv (Submodule.inclusion hle x),
      isDegLe_comp_linear (Submodule.inclusion hle) hu1,
      ⟨hB, fun x => hvB (Submodule.inclusion hle x)⟩⟩)
  · refine Or.inr (Or.inr ⟨L₁, L₂, fun x => hgate (Submodule.inclusion hle x), ?_, ?_, ?_⟩)
    · exact isDegLe_restrict_fast hle (fun z => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ z) hw3
    · exact isDegLe_restrict_fast hle
        (fun z => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1),
          boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z) hu3
    · exact isDegLe_restrict_fast hle
        (fun z => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1),
          boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z) hv3

lemma isDeg3OrPureAPrepOn_restrict {n m : ℕ} {P : MCProgram (n * n + n * n) m}
    {V₁ V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)} (hle : V₁ ≤ V)
    (h : IsDeg3OrPureAPrepOn P V) : IsDeg3OrPureAPrepOn P V₁ := by
  intro g
  rcases h g with ⟨hA, heq⟩ | ⟨u, v, huv, hu1, ⟨hA, hvA⟩⟩ | ⟨L₁, L₂, hgate, hw3, hu3, hv3⟩
  · exact Or.inl ⟨hA, fun x => heq (Submodule.inclusion hle x)⟩
  · exact Or.inr (Or.inl ⟨fun x => u (Submodule.inclusion hle x), fun x => v (Submodule.inclusion hle x),
      fun x => huv (Submodule.inclusion hle x),
      isDegLe_comp_linear (Submodule.inclusion hle) hu1,
      ⟨hA, fun x => hvA (Submodule.inclusion hle x)⟩⟩)
  · refine Or.inr (Or.inr ⟨L₁, L₂, fun x => hgate (Submodule.inclusion hle x), ?_, ?_, ?_⟩)
    · exact isDegLe_restrict_fast hle (fun z => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ z) hw3
    · exact isDegLe_restrict_fast hle
        (fun z => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1),
          boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z) hu3
    · exact isDegLe_restrict_fast hle
        (fun z => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1),
          boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z) hv3

lemma isDeg3OrPureBPrep_of_isDegLeProgram {n m : ℕ} {P : MCProgram (n * n + n * n) m}
    (hdeg3 : IsDegLeProgram 3 P) : IsDeg3OrPureBPrep P := by
  intro g
  obtain ⟨L₁, L₂, hgate⟩ := mcProgram_gate_wire_eq_mul P g.1 g.isLt
  have hall : ∀ i : Fin (n * n + n * n + m),
      IsDegLe 3 (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => P.wireZ2 i x.1) :=
    fun i => isDegLe_comp_linear (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)).subtype (hdeg3 i)
  refine Or.inr (Or.inr ⟨L₁, L₂, fun x => hgate x.1, hall ⟨n * n + n * n + g.1, by omega⟩, ?_, ?_⟩)
  · exact isDegLe_affine_wire_comb P ⊤ (boolToZ2 L₁.const) (n * n + n * n + g.1) (by omega)
      (fun j => boolToZ2 (L₁.mask j)) (fun j => hall ⟨j.1, by omega⟩)
  · exact isDegLe_affine_wire_comb P ⊤ (boolToZ2 L₂.const) (n * n + n * n + g.1) (by omega)
      (fun j => boolToZ2 (L₂.mask j)) (fun j => hall ⟨j.1, by omega⟩)

lemma isDeg3OrPureAPrep_of_isDegLeProgram {n m : ℕ} {P : MCProgram (n * n + n * n) m}
    (hdeg3 : IsDegLeProgram 3 P) : IsDeg3OrPureAPrep P := by
  intro g
  obtain ⟨L₁, L₂, hgate⟩ := mcProgram_gate_wire_eq_mul P g.1 g.isLt
  have hall : ∀ i : Fin (n * n + n * n + m),
      IsDegLe 3 (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => P.wireZ2 i x.1) :=
    fun i => isDegLe_comp_linear (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)).subtype (hdeg3 i)
  refine Or.inr (Or.inr ⟨L₁, L₂, fun x => hgate x.1, hall ⟨n * n + n * n + g.1, by omega⟩, ?_, ?_⟩)
  · exact isDegLe_affine_wire_comb P ⊤ (boolToZ2 L₁.const) (n * n + n * n + g.1) (by omega)
      (fun j => boolToZ2 (L₁.mask j)) (fun j => hall ⟨j.1, by omega⟩)
  · exact isDegLe_affine_wire_comb P ⊤ (boolToZ2 L₂.const) (n * n + n * n + g.1) (by omega)
      (fun j => boolToZ2 (L₂.mask j)) (fun j => hall ⟨j.1, by omega⟩)

/-- Helper: pad a rank-`≤ 2` (or `≤ 1`) separable cross-polar decomposition to `Fin 3150`. -/
private lemma pad_separable_to_3150 {α β : Type*} {k : ℕ} (hk : k ≤ 3150)
    (u : Fin k → α → ZMod 2) (v : Fin k → β → ZMod 2) :
    ∃ (G : Fin 3150 → α → ZMod 2) (H : Fin 3150 → β → ZMod 2),
      ∀ x y, ∑ r : Fin 3150, G r x * H r y = ∑ j : Fin k, u j x * v j y := by
  let G : Fin 3150 → α → ZMod 2 := fun r x => if h : r.1 < k then u ⟨r.1, h⟩ x else 0
  let H : Fin 3150 → β → ZMod 2 := fun r y => if h : r.1 < k then v ⟨r.1, h⟩ y else 0
  refine ⟨G, H, fun x y => ?_⟩
  calc ∑ r : Fin 3150, G r x * H r y
      = ∑ r ∈ Finset.univ.filter (fun r : Fin 3150 => r.1 < k), G r x * H r y := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp [G, hr]
    _ = ∑ j : Fin k, u j x * v j y := by
        refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r₁ _ r₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j _; exact ⟨⟨j.1, lt_of_lt_of_le j.isLt hk⟩, by simp [j.isLt], Fin.ext rfl⟩
        · intro r hr; have hlt : r.1 < k := (Finset.mem_filter.mp hr).2; simp [G, H, hlt]

/-- **`[COSET DICKSON ONE-CUT PEELING — B-ANCHORED]`:**
On ANY subspace `V ≤ 𝔽₂^{2n²}` where `IsDeg3OrPureBPrepOn P V` holds, there exists `W ≤ V` with
`finrank V - finrank W ≤ mixedCubicSpanDimOnB P V` such that for ANY `B`-anchored coupled split
`(W_A, W_B, Λ)` of `W`, EVERY wire's cross-polar form on `W_A × W_B` lies in a `3150 * m`-dimensional
separable span! -/
theorem deg3_pureB_coset_dickson_peeling {n m : ℕ} (P : MCProgram (n * n + n * n) m) :
    ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)),
      mixedCubicSpanDimOnB P V = k →
      IsDeg3OrPureBPrepOn P V →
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
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro V hk hprep
      by_cases hcut : ∃ V₁ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2), V₁ ≤ V ∧
          finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 ∧
          mixedCubicSpanDimOnB P V₁ + 1 ≤ mixedCubicSpanDimOnB P V
      · obtain ⟨V₁, hle1, hcodim1, hdrop⟩ := hcut
        obtain ⟨W, hleW, hcodimW, hsplit⟩ :=
          ih (mixedCubicSpanDimOnB P V₁) (by omega) V₁ rfl (isDeg3OrPureBPrepOn_restrict hle1 hprep)
        have hV1_le : finrank (ZMod 2) V₁ ≤ finrank (ZMod 2) V := Submodule.finrank_mono hle1
        have hW_le : finrank (ZMod 2) W ≤ finrank (ZMod 2) V₁ := Submodule.finrank_mono hleW
        exact ⟨W, le_trans hleW hle1, by omega, hsplit⟩
      · -- No 1-cut drops `mixedCubicSpanDimOnB`: assemble `3150 * m` cross-polar factors on `V`!
        refine ⟨V, le_refl V, by omega, ?_⟩
        intro W_A W_B Λ hsum hWA hWB
        classical
        set d := finrank (ZMod 2) V
        let eV : V ≃ₗ[ZMod 2] (Fin d → ZMod 2) := (Module.finBasis (ZMod 2) V).equivFun
        let N := n * n + n * n
        -- For every gate `g : Fin m`, produce either a direct rank-≤ 3150 cross-polar decomposition
        -- (for `Pure_B` or `Aff · Pure_B`) OR a shifted fiber `(u + a)(v + b)` with rank ≤ 3150!
        have hgate_choice : ∀ g : Fin m,
            (∃ (Gg : Fin 3150 → W_A → ZMod 2) (Hg : Fin 3150 → W_B → ZMod 2),
              ∀ (A : W_A) (B : W_B),
                polarForm (fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1)
                  ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                  ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
                ∑ q : Fin 3150, Gg q A * Hg q B) ∨
            (∃ (L₁ L₂ : MCAffine (N + g.1)) (a b : ZMod 2)
              (Gg : Fin 3150 → W_A → ZMod 2) (Hg : Fin 3150 → W_B → ZMod 2),
              (∀ x : V, P.wireZ2 ⟨N + g.1, by omega⟩ x.1 =
                (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
                (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
              (∀ (A : W_A) (B : W_B),
                polarForm (fun z : V =>
                  ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
                  ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b))
                  ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                  ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
                ∑ q : Fin 3150, Gg q A * Hg q B)) := by
          intro g
          rcases hprep g with hpureB | ⟨u, v, huv, hu1, hvB⟩ | ⟨L₁, L₂, hgate, hw3, hu3, hv3⟩
          · left
            refine ⟨fun _ _ => 0, fun _ _ => 0, fun A B => ?_⟩
            rw [pureB_cross_polar_zero V Λ hpureB (hWA A.1 A.2) (hWB B.1 B.2)]
            simp
          · left
            obtain ⟨G1, H1, hGH1⟩ := aff_mul_pureB_cross_polar_rank_le_one V W_A W_B Λ hWA hWB hu1 hvB
            obtain ⟨Gg, Hg, hpad⟩ := pad_separable_to_3150 (by omega : 1 ≤ 3150) (fun _ => G1) (fun _ => H1)
            refine ⟨Gg, Hg, fun A B => ?_⟩
            have hfn : (fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1) = fun z => u z * v z :=
              funext huv
            rw [hfn, hGH1 A B, hpad A B]; simp
          · right
            let u : V → ZMod 2 := fun z =>
              boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
            let v : V → ZMod 2 := fun z =>
              boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
            obtain ⟨a, b, hwt'⟩ := exists_quarter_weight_fiber (fun t => u (eV.symm t)) (fun t => v (eV.symm t))
            let f : V → ZMod 2 := fun z => (u z + a) * (v z + b)
            let f' : (Fin d → ZMod 2) → ZMod 2 := fun t => (u (eV.symm t) + a) * (v (eV.symm t) + b)
            have hf_eq_f' : ∀ z : V, f z = f' (eV z) := fun z => by
              change (u z + a) * (v z + b) = (u (eV.symm (eV z)) + a) * (v (eV.symm (eV z)) + b)
              rw [eV.symm_apply_apply]
            have hwt_V : 4 * wtZ2 f ≤ Fintype.card V := by
              have hcard_eq : Fintype.card V = 2 ^ d := by
                rw [Fintype.card_congr eV.toEquiv, card_fin_fun_zmod2]
              have hwt_eq : wtZ2 f = wtZ2 f' := by
                unfold wtZ2
                refine Finset.card_bij (fun z _ => eV z) ?_ ?_ ?_
                · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
                  rwa [← hf_eq_f' z]
                · intro z₁ _ z₂ _ h; exact eV.injective h
                · intro t ht; refine ⟨eV.symm t, ?_, eV.apply_symm_apply t⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                  rw [hf_eq_f', eV.apply_symm_apply]; exact ht
              rw [hwt_eq, hcard_eq]; exact hwt'
            by_cases hf_in : f ∈ deg2PureBSubmodule V
            · -- Coset Dickson gives cross-polar rank ≤ 2 ≤ 3150 with ZERO cuts!
              obtain ⟨G2, H2, hGH2⟩ := coset_dickson_coupled_B V W_A W_B Λ hsum hWA hWB hf_in hwt_V
              obtain ⟨Gg, Hg, hpad⟩ := pad_separable_to_3150 (by omega : 2 ≤ 3150) G2 H2
              exact ⟨L₁, L₂, a, b, Gg, Hg, hgate, fun A B => by rw [hpad A B, ← hGH2 A B]⟩
            · -- `f ∉ Deg_≤2 + Pure_B`: `f'` is `IsDegLe 3` + quarter-weight -> apply `rm3_quarter_weight_dichotomy`!
              have hf_expand : ∀ z : V, f z = P.wireZ2 ⟨N + g.1, by omega⟩ z.1 + b * u z + a * v z + a * b := fun z => by
                change (u z + a) * (v z + b) = _
                rw [hgate z]; change (u z + a) * (v z + b) = u z * v z + b * u z + a * v z + a * b; ring
              have hf_deg3 : IsDegLe 3 f := by
                have hfn : f = fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1 + b * u z + a * v z + a * b :=
                  funext hf_expand
                rw [hfn]
                exact isDegLe_add_fun (isDegLe_add_fun (isDegLe_add_fun hw3
                  (isDegLe_smul b hu3)) (isDegLe_smul a hv3)) (isDegLe_const 3 (a * b))
              have hf'_deg3 : IsDegLe 3 f' := fun dirs x => by
                have h := f2DerivIter_comp_linear eV.symm.toLinearMap dirs f x
                change f2DerivIter dirs f' x = f2DerivIter (fun i => eV.symm (dirs i)) f (eV.symm x) at h
                rw [h]; exact hf_deg3 _ _
              rcases rm3_quarter_weight_dichotomy hf'_deg3 hwt' with ⟨L', hL'⟩ | ⟨G', H', hGH'⟩
              · -- Contradicts `hcut`!
                exfalso; apply hcut
                let L_V : V →ₗ[ZMod 2] ZMod 2 := L'.comp eV.toLinearMap
                let V₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := (LinearMap.ker L_V).map V.subtype
                have hle : V₁ ≤ V := by rintro _ ⟨z, _, rfl⟩; exact z.2
                have hcodim1 : finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 := by
                  have hdim_eq : finrank (ZMod 2) V₁ = finrank (ZMod 2) (LinearMap.ker L_V) :=
                    Submodule.finrank_map_subtype_eq V (LinearMap.ker L_V)
                  have hrn := LinearMap.finrank_range_add_finrank_ker L_V
                  have hrg_le : finrank (ZMod 2) (LinearMap.range L_V) ≤ 1 := by
                    have := Submodule.finrank_le (LinearMap.range L_V)
                    rwa [Module.finrank_self] at this
                  omega
                have hf_on_V1 : (fun x : V₁ => f (Submodule.inclusion hle x)) ∈ deg2PureBSubmodule V₁ := by
                  refine Submodule.mem_sup_left ?_
                  let φ : V₁ →ₗ[ZMod 2] LinearMap.ker L' :=
                    { toFun := fun x => ⟨eV (Submodule.inclusion hle x), by
                        rcases x.2 with ⟨z, hz, hzx⟩
                        have hzeq : Submodule.inclusion hle x = z := Subtype.ext hzx.symm
                        rw [hzeq]; exact hz⟩
                      map_add' := fun _ _ => Subtype.ext (by simp [map_add])
                      map_smul' := fun _ _ => Subtype.ext (by simp [map_smul]) }
                  intro dirs x
                  have hfun : (fun z : V₁ => f (Submodule.inclusion hle z)) =
                      fun z => (fun y : LinearMap.ker L' => f' y.1) (φ z) := by
                    funext z; exact hf_eq_f' (Submodule.inclusion hle z)
                  rw [hfun, f2DerivIter_comp_linear φ dirs (fun y : LinearMap.ker L' => f' y.1) x]
                  exact hL' _ _
                have hf_mem : Submodule.Quotient.mk (p := deg2PureBSubmodule V) f ∈
                    Submodule.span (ZMod 2)
                      (Set.range fun i : Fin (N + m) =>
                        Submodule.Quotient.mk (p := deg2PureBSubmodule V) (fun x : V => P.wireZ2 i x.1)) := by
                  let c0 : ZMod 2 := b * boolToZ2 L₁.const + a * boolToZ2 L₂.const + a * b
                  let coeff : Fin (N + m) → ZMod 2 := fun i =>
                    (if i.1 = N + g.1 then (1 : ZMod 2) else 0) +
                    (if h : i.1 < N + g.1 then b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0)
                  have hcomb : f = fun z : V => c0 + ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 := by
                    funext z; rw [hf_expand z]
                    have hsum_split : ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 =
                        P.wireZ2 ⟨N + g.1, by omega⟩ z.1 +
                        (b * ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 +
                         a * ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := by
                      have h1 : ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 =
                          (∑ i : Fin (N + m), (if i.1 = N + g.1 then (1 : ZMod 2) else 0) * P.wireZ2 i z.1) +
                          (∑ i : Fin (N + m), (if h : i.1 < N + g.1 then
                            b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1) := by
                        rw [← Finset.sum_add_distrib]
                        refine Finset.sum_congr rfl fun i _ => by simp only [coeff]; ring
                      rw [h1]
                      have hleft : ∑ i : Fin (N + m), (if i.1 = N + g.1 then (1 : ZMod 2) else 0) * P.wireZ2 i z.1 =
                          P.wireZ2 ⟨N + g.1, by omega⟩ z.1 := by
                        have heq : ∀ i : Fin (N + m), (if i.1 = N + g.1 then (1 : ZMod 2) else 0) * P.wireZ2 i z.1 =
                            if i = ⟨N + g.1, by omega⟩ then P.wireZ2 i z.1 else 0 := fun i => by
                          by_cases hi : i = ⟨N + g.1, by omega⟩
                          · subst hi; simp
                          · have hne : i.1 ≠ N + g.1 := fun h => hi (Fin.ext h); simp [hi, hne]
                        simp_rw [heq]; simp
                      have hright : ∑ i : Fin (N + m), (if h : i.1 < N + g.1 then
                            b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1 =
                          b * ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 +
                          a * ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
                        calc ∑ i : Fin (N + m), (if h : i.1 < N + g.1 then
                                b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1
                            = ∑ i ∈ Finset.univ.filter (fun i : Fin (N + m) => i.1 < N + g.1),
                                (if h : i.1 < N + g.1 then
                                  b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1 := by
                              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
                              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
                          _ = ∑ j : Fin (N + g.1),
                                (b * boolToZ2 (L₁.mask j) + a * boolToZ2 (L₂.mask j)) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
                              refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
                              · intro _ _; exact Finset.mem_univ _
                              · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                              · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
                              · intro i hi; have hlt : i.1 < N + g.1 := (Finset.mem_filter.mp hi).2; simp [hlt]
                          _ = b * ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 +
                              a * ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
                              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                              refine Finset.sum_congr rfl fun j _ => by ring
                      rw [hleft, hright]
                    rw [hsum_split]; dsimp only [c0, u, v]; ring
                  rw [hcomb]; exact affine_wire_comb_mem_mixedQuotB_span P V c0 coeff
                exact ⟨V₁, hle, hcodim1, mixedCubicSpanDimOnB_strict_drop_span P hle f hf_mem hf_in hf_on_V1⟩
              · refine ⟨L₁, L₂, a, b,
                  fun r A => G' r (eV ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩),
                  fun r B => H' r (eV ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩),
                  hgate, fun A B => ?_⟩
                have hpf : polarForm f ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                    ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
                    polarForm f' (eV ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩)
                      (eV ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩) := by
                  simp only [polarForm, hf_eq_f', map_add, map_zero]
                change polarForm f _ _ = _
                rw [hpf, hGH']
        -- Extract uniform `(Gg, Hg)` per gate `g : Fin m` and pack into `Fin (3150 * m)`!
        have hgate_pack : ∀ g : Fin m,
            ∃ (Gg : Fin 3150 → W_A → ZMod 2) (Hg : Fin 3150 → W_B → ZMod 2),
              (∀ (A : W_A) (B : W_B),
                polarForm (fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1)
                  ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                  ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
                ∑ q : Fin 3150, Gg q A * Hg q B) ∨
              (∃ (L₁ L₂ : MCAffine (N + g.1)) (a b : ZMod 2),
                (∀ x : V, P.wireZ2 ⟨N + g.1, by omega⟩ x.1 =
                  (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
                  (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
                (∀ (A : W_A) (B : W_B),
                  polarForm (fun z : V =>
                    ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
                    ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b))
                    ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                    ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
                  ∑ q : Fin 3150, Gg q A * Hg q B)) := fun g => by
          rcases hgate_choice g with ⟨Gg, Hg, hdir⟩ | ⟨L₁, L₂, a, b, Gg, Hg, hgt, hpf⟩
          · exact ⟨Gg, Hg, Or.inl hdir⟩
          · exact ⟨Gg, Hg, Or.inr ⟨L₁, L₂, a, b, hgt, hpf⟩⟩
        choose Gg Hg hspec using hgate_pack
        let eIdx : Fin 3150 × Fin m ≃ Fin (3150 * m) := finProdFinEquiv
        let G : Fin (3150 * m) → W_A → ZMod 2 := fun r => Gg (eIdx.symm r).2 (eIdx.symm r).1
        let H : Fin (3150 * m) → W_B → ZMod 2 := fun r => Hg (eIdx.symm r).2 (eIdx.symm r).1
        refine ⟨G, H, ?_⟩
        -- Strong induction on wire index `idx < N + m`!
        have hwire_span : ∀ idx : ℕ, (hidx : idx < N + m) →
            ∃ coeff : Fin (3150 * m) → ZMod 2,
              ∀ (A : W_A) (B : W_B),
                polarForm (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1)
                  ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                  ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
                ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) := by
          intro idx
          induction idx using Nat.strong_induction_on with
          | ind idx ih_w =>
              intro hidx
              by_cases hin : idx < N
              · refine ⟨fun _ => 0, fun A B => ?_⟩
                have hlin : (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) =
                    fun z => (coordLin ⟨idx, hin⟩).comp V.subtype z := by
                  funext z; exact mcProgram_input_wire_eq P ⟨idx, hin⟩ z.1
                rw [hlin, polarForm_linear]; simp
              · let g : Fin m := ⟨idx - N, by omega⟩
                have hg_eq : N + g.1 = idx := by dsimp only [g]; omega
                let c_f : Fin (3150 * m) → ZMod 2 := fun r => if (eIdx.symm r).2 = g then 1 else 0
                have hcf_sum : ∀ (A : W_A) (B : W_B),
                    ∑ r : Fin (3150 * m), c_f r * (G r A * H r B) = ∑ q : Fin 3150, Gg g q A * Hg g q B := by
                  intro A B
                  rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
                  calc ∑ q : Fin 3150, ∑ g' : Fin m,
                          c_f (eIdx (q, g')) * (G (eIdx (q, g')) A * H (eIdx (q, g')) B)
                      = ∑ q : Fin 3150, ∑ g' : Fin m,
                          (if g' = g then (1 : ZMod 2) else 0) * (Gg g' q A * Hg g' q B) :=
                        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun g' _ => by simp [c_f, G, H]
                    _ = ∑ q : Fin 3150, Gg g q A * Hg g q B := by
                        refine Finset.sum_congr rfl fun q _ => ?_
                        have : ∀ g' : Fin m, (if g' = g then (1 : ZMod 2) else 0) * (Gg g' q A * Hg g' q B) =
                            if g' = g then Gg g' q A * Hg g' q B else 0 := fun g' => by split_ifs <;> simp
                        simp_rw [this]; simp
                rcases hspec g with hdir | ⟨L₁, L₂, a, b, hgt, hpf⟩
                · refine ⟨c_f, fun A B => ?_⟩
                  have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g.1, by omega⟩ := Fin.ext hg_eq.symm
                  rw [hidx_eq, hdir A B, ← hcf_sum A B]
                · have hprev : ∀ j : Fin (N + g.1), ∃ c : Fin (3150 * m) → ZMod 2,
                      ∀ (A : W_A) (B : W_B),
                        polarForm (fun z : V => P.wireZ2 ⟨j.1, by omega⟩ z.1)
                          ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                          ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
                        ∑ r : Fin (3150 * m), c r * (G r A * H r B) := fun j =>
                    ih_w j.1 (by omega) (by omega)
                  choose cprev hcprev using hprev
                  let c_u : Fin (3150 * m) → ZMod 2 := fun r =>
                    ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * cprev j r
                  let c_v : Fin (3150 * m) → ZMod 2 := fun r =>
                    ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * cprev j r
                  refine ⟨fun r => c_f r + b * c_u r + a * c_v r, fun A B => ?_⟩
                  let pA : V := ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                  let pB : V := ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩
                  let u_g : V → ZMod 2 := fun z =>
                    boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
                  let v_g : V → ZMod 2 := fun z =>
                    boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
                  let f_g : V → ZMod 2 := fun z => (u_g z + a) * (v_g z + b)
                  have hpf_u : polarForm u_g pA pB = ∑ r : Fin (3150 * m), c_u r * (G r A * H r B) := by
                    have hsp : u_g = (fun _ : V => boolToZ2 L₁.const) +
                        (fun z : V => ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := rfl
                    rw [hsp, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
                    calc ∑ j : Fin (N + g.1),
                            polarForm (fun z : V => boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) pA pB
                        = ∑ j : Fin (N + g.1),
                            boolToZ2 (L₁.mask j) * ∑ r : Fin (3150 * m), cprev j r * (G r A * H r B) :=
                          Finset.sum_congr rfl fun j _ => by rw [polarForm_smul_fn, hcprev j A B]
                      _ = ∑ r : Fin (3150 * m), c_u r * (G r A * H r B) := by
                          dsimp only [c_u]; simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
                  have hpf_v : polarForm v_g pA pB = ∑ r : Fin (3150 * m), c_v r * (G r A * H r B) := by
                    have hsp : v_g = (fun _ : V => boolToZ2 L₂.const) +
                        (fun z : V => ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := rfl
                    rw [hsp, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
                    calc ∑ j : Fin (N + g.1),
                            polarForm (fun z : V => boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) pA pB
                        = ∑ j : Fin (N + g.1),
                            boolToZ2 (L₂.mask j) * ∑ r : Fin (3150 * m), cprev j r * (G r A * H r B) :=
                          Finset.sum_congr rfl fun j _ => by rw [polarForm_smul_fn, hcprev j A B]
                      _ = ∑ r : Fin (3150 * m), c_v r * (G r A * H r B) := by
                          dsimp only [c_v]; simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
                  have hpf_f : polarForm f_g pA pB = ∑ r : Fin (3150 * m), c_f r * (G r A * H r B) := by
                    rw [hcf_sum A B]; exact hpf A B
                  have hw_eq : (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) =
                      fun z : V => f_g z + b * u_g z + a * v_g z + a * b := by
                    funext z
                    have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g.1, by omega⟩ := Fin.ext hg_eq.symm
                    rw [hidx_eq, hgt z]
                    dsimp only [f_g, u_g, v_g]
                    have hmul : (u_g z + a) * (v_g z + b) = u_g z * v_g z + b * u_g z + a * v_g z + a * b := by ring
                    rw [hmul]
                    calc u_g z * v_g z
                        = u_g z * v_g z + (b * u_g z + b * u_g z) + (a * v_g z + a * v_g z) + (a * b + a * b) := by
                          simp [zmod2_add_self]
                      _ = _ := by ring
                  rw [hw_eq]
                  have hsp1 : (fun z : V => f_g z + b * u_g z + a * v_g z + a * b) =
                      ((f_g + fun z => b * u_g z) + fun z => a * v_g z) + fun _ => a * b := rfl
                  rw [hsp1, polarForm_add_fn, polarForm_const, add_zero, polarForm_add_fn, polarForm_add_fn,
                    polarForm_smul_fn, polarForm_smul_fn, hpf_f, hpf_u, hpf_v]
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun r _ => by ring
        exact fun w => hwire_span w.1 w.2

/-- Symmetric `A`-anchored Coset Dickson one-cut peeling (`deg3_pureA_coset_dickson_peeling`). -/
theorem deg3_pureA_coset_dickson_peeling {n m : ℕ} (P : MCProgram (n * n + n * n) m) :
    ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)),
      mixedCubicSpanDimOnA P V = k →
      IsDeg3OrPureAPrepOn P V →
      ∃ (W : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)), W ≤ V ∧
        finrank (ZMod 2) V - finrank (ZMod 2) W ≤ k ∧
        ∀ (W_A' W_B' : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
          (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)),
          finrank (ZMod 2) W_A' + finrank (ZMod 2) W_B' = finrank (ZMod 2) W →
          (hWA' : ∀ A ∈ W_A', packMatPair n (A, Λ' A) ∈ W) →
          (hWB' : ∀ B ∈ W_B', packMatPair n (0, B) ∈ W) →
          ∃ (G : Fin (3150 * m) → W_A' → ZMod 2) (H : Fin (3150 * m) → W_B' → ZMod 2),
            ∀ w : Fin (n * n + n * n + m), ∃ coeff : Fin (3150 * m) → ZMod 2,
              ∀ (A : W_A') (B : W_B'),
                polarForm (fun z : W => P.wireZ2 w z.1)
                  ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩
                  ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩ =
                ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro V hk hprep
      by_cases hcut : ∃ V₁ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2), V₁ ≤ V ∧
          finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 ∧
          mixedCubicSpanDimOnA P V₁ + 1 ≤ mixedCubicSpanDimOnA P V
      · obtain ⟨V₁, hle1, hcodim1, hdrop⟩ := hcut
        obtain ⟨W, hleW, hcodimW, hsplit⟩ :=
          ih (mixedCubicSpanDimOnA P V₁) (by omega) V₁ rfl (isDeg3OrPureAPrepOn_restrict hle1 hprep)
        have hV1_le : finrank (ZMod 2) V₁ ≤ finrank (ZMod 2) V := Submodule.finrank_mono hle1
        have hW_le : finrank (ZMod 2) W ≤ finrank (ZMod 2) V₁ := Submodule.finrank_mono hleW
        exact ⟨W, le_trans hleW hle1, by omega, hsplit⟩
      · refine ⟨V, le_refl V, by omega, ?_⟩
        intro W_A' W_B' Λ' hsum hWA' hWB'
        classical
        set d := finrank (ZMod 2) V
        let eV : V ≃ₗ[ZMod 2] (Fin d → ZMod 2) := (Module.finBasis (ZMod 2) V).equivFun
        let N := n * n + n * n
        have hgate_choice : ∀ g : Fin m,
            (∃ (Gg : Fin 3150 → W_A' → ZMod 2) (Hg : Fin 3150 → W_B' → ZMod 2),
              ∀ (A : W_A') (B : W_B'),
                polarForm (fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1)
                  ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩
                  ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩ =
                ∑ q : Fin 3150, Gg q A * Hg q B) ∨
            (∃ (L₁ L₂ : MCAffine (N + g.1)) (a b : ZMod 2)
              (Gg : Fin 3150 → W_A' → ZMod 2) (Hg : Fin 3150 → W_B' → ZMod 2),
              (∀ x : V, P.wireZ2 ⟨N + g.1, by omega⟩ x.1 =
                (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
                (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
              (∀ (A : W_A') (B : W_B'),
                polarForm (fun z : V =>
                  ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
                  ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b))
                  ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩
                  ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩ =
                ∑ q : Fin 3150, Gg q A * Hg q B)) := by
          intro g
          rcases hprep g with hpureA | ⟨u, v, huv, hu1, hvA⟩ | ⟨L₁, L₂, hgate, hw3, hu3, hv3⟩
          · left
            refine ⟨fun _ _ => 0, fun _ _ => 0, fun A B => ?_⟩
            rw [pureA_cross_polar_zero V Λ' hpureA (hWA' A.1 A.2) (hWB' B.1 B.2)]
            simp
          · left
            obtain ⟨G1, H1, hGH1⟩ := aff_mul_pureA_cross_polar_rank_le_one V W_A' W_B' Λ' hWA' hWB' hu1 hvA
            obtain ⟨Gg, Hg, hpad⟩ := pad_separable_to_3150 (by omega : 1 ≤ 3150) (fun _ => G1) (fun _ => H1)
            refine ⟨Gg, Hg, fun A B => ?_⟩
            have hfn : (fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1) = fun z => u z * v z :=
              funext huv
            rw [hfn, hGH1 A B, hpad A B]; simp
          · right
            let u : V → ZMod 2 := fun z =>
              boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
            let v : V → ZMod 2 := fun z =>
              boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
            obtain ⟨a, b, hwt'⟩ := exists_quarter_weight_fiber (fun t => u (eV.symm t)) (fun t => v (eV.symm t))
            let f : V → ZMod 2 := fun z => (u z + a) * (v z + b)
            let f' : (Fin d → ZMod 2) → ZMod 2 := fun t => (u (eV.symm t) + a) * (v (eV.symm t) + b)
            have hf_eq_f' : ∀ z : V, f z = f' (eV z) := fun z => by
              change (u z + a) * (v z + b) = (u (eV.symm (eV z)) + a) * (v (eV.symm (eV z)) + b)
              rw [eV.symm_apply_apply]
            have hwt_V : 4 * wtZ2 f ≤ Fintype.card V := by
              have hcard_eq : Fintype.card V = 2 ^ d := by
                rw [Fintype.card_congr eV.toEquiv, card_fin_fun_zmod2]
              have hwt_eq : wtZ2 f = wtZ2 f' := by
                unfold wtZ2
                refine Finset.card_bij (fun z _ => eV z) ?_ ?_ ?_
                · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
                  rwa [← hf_eq_f' z]
                · intro z₁ _ z₂ _ h; exact eV.injective h
                · intro t ht; refine ⟨eV.symm t, ?_, eV.apply_symm_apply t⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                  rw [hf_eq_f', eV.apply_symm_apply]; exact ht
              rw [hwt_eq, hcard_eq]; exact hwt'
            by_cases hf_in : f ∈ deg2PureASubmodule V
            · obtain ⟨G2, H2, hGH2⟩ := coset_dickson_coupled_A V W_A' W_B' Λ' hsum hWA' hWB' hf_in hwt_V
              obtain ⟨Gg, Hg, hpad⟩ := pad_separable_to_3150 (by omega : 2 ≤ 3150) G2 H2
              exact ⟨L₁, L₂, a, b, Gg, Hg, hgate, fun A B => by rw [hpad A B, ← hGH2 A B]⟩
            · have hf_expand : ∀ z : V, f z = P.wireZ2 ⟨N + g.1, by omega⟩ z.1 + b * u z + a * v z + a * b := fun z => by
                change (u z + a) * (v z + b) = _
                rw [hgate z]; change (u z + a) * (v z + b) = u z * v z + b * u z + a * v z + a * b; ring
              have hf_deg3 : IsDegLe 3 f := by
                have hfn : f = fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1 + b * u z + a * v z + a * b :=
                  funext hf_expand
                rw [hfn]
                exact isDegLe_add_fun (isDegLe_add_fun (isDegLe_add_fun hw3
                  (isDegLe_smul b hu3)) (isDegLe_smul a hv3)) (isDegLe_const 3 (a * b))
              have hf'_deg3 : IsDegLe 3 f' := fun dirs x => by
                have h := f2DerivIter_comp_linear eV.symm.toLinearMap dirs f x
                change f2DerivIter dirs f' x = f2DerivIter (fun i => eV.symm (dirs i)) f (eV.symm x) at h
                rw [h]; exact hf_deg3 _ _
              rcases rm3_quarter_weight_dichotomy hf'_deg3 hwt' with ⟨L', hL'⟩ | ⟨G', H', hGH'⟩
              · exfalso; apply hcut
                let L_V : V →ₗ[ZMod 2] ZMod 2 := L'.comp eV.toLinearMap
                let V₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := (LinearMap.ker L_V).map V.subtype
                have hle : V₁ ≤ V := by rintro _ ⟨z, _, rfl⟩; exact z.2
                have hcodim1 : finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 := by
                  have hdim_eq : finrank (ZMod 2) V₁ = finrank (ZMod 2) (LinearMap.ker L_V) :=
                    Submodule.finrank_map_subtype_eq V (LinearMap.ker L_V)
                  have hrn := LinearMap.finrank_range_add_finrank_ker L_V
                  have hrg_le : finrank (ZMod 2) (LinearMap.range L_V) ≤ 1 := by
                    have := Submodule.finrank_le (LinearMap.range L_V)
                    rwa [Module.finrank_self] at this
                  omega
                have hf_on_V1 : (fun x : V₁ => f (Submodule.inclusion hle x)) ∈ deg2PureASubmodule V₁ := by
                  refine Submodule.mem_sup_left ?_
                  let φ : V₁ →ₗ[ZMod 2] LinearMap.ker L' :=
                    { toFun := fun x => ⟨eV (Submodule.inclusion hle x), by
                        rcases x.2 with ⟨z, hz, hzx⟩
                        have hzeq : Submodule.inclusion hle x = z := Subtype.ext hzx.symm
                        rw [hzeq]; exact hz⟩
                      map_add' := fun _ _ => Subtype.ext (by simp [map_add])
                      map_smul' := fun _ _ => Subtype.ext (by simp [map_smul]) }
                  intro dirs x
                  have hfun : (fun z : V₁ => f (Submodule.inclusion hle z)) =
                      fun z => (fun y : LinearMap.ker L' => f' y.1) (φ z) := by
                    funext z; exact hf_eq_f' (Submodule.inclusion hle z)
                  rw [hfun, f2DerivIter_comp_linear φ dirs (fun y : LinearMap.ker L' => f' y.1) x]
                  exact hL' _ _
                have hf_mem : Submodule.Quotient.mk (p := deg2PureASubmodule V) f ∈
                    Submodule.span (ZMod 2)
                      (Set.range fun i : Fin (N + m) =>
                        Submodule.Quotient.mk (p := deg2PureASubmodule V) (fun x : V => P.wireZ2 i x.1)) := by
                  let c0 : ZMod 2 := b * boolToZ2 L₁.const + a * boolToZ2 L₂.const + a * b
                  let coeff : Fin (N + m) → ZMod 2 := fun i =>
                    (if i.1 = N + g.1 then (1 : ZMod 2) else 0) +
                    (if h : i.1 < N + g.1 then b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0)
                  have hcomb : f = fun z : V => c0 + ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 := by
                    funext z; rw [hf_expand z]
                    have hsum_split : ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 =
                        P.wireZ2 ⟨N + g.1, by omega⟩ z.1 +
                        (b * ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 +
                         a * ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := by
                      have h1 : ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 =
                          (∑ i : Fin (N + m), (if i.1 = N + g.1 then (1 : ZMod 2) else 0) * P.wireZ2 i z.1) +
                          (∑ i : Fin (N + m), (if h : i.1 < N + g.1 then
                            b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1) := by
                        rw [← Finset.sum_add_distrib]
                        refine Finset.sum_congr rfl fun i _ => by simp only [coeff]; ring
                      rw [h1]
                      have hleft : ∑ i : Fin (N + m), (if i.1 = N + g.1 then (1 : ZMod 2) else 0) * P.wireZ2 i z.1 =
                          P.wireZ2 ⟨N + g.1, by omega⟩ z.1 := by
                        have heq : ∀ i : Fin (N + m), (if i.1 = N + g.1 then (1 : ZMod 2) else 0) * P.wireZ2 i z.1 =
                            if i = ⟨N + g.1, by omega⟩ then P.wireZ2 i z.1 else 0 := fun i => by
                          by_cases hi : i = ⟨N + g.1, by omega⟩
                          · subst hi; simp
                          · have hne : i.1 ≠ N + g.1 := fun h => hi (Fin.ext h); simp [hi, hne]
                        simp_rw [heq]; simp
                      have hright : ∑ i : Fin (N + m), (if h : i.1 < N + g.1 then
                            b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1 =
                          b * ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 +
                          a * ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
                        calc ∑ i : Fin (N + m), (if h : i.1 < N + g.1 then
                                b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1
                            = ∑ i ∈ Finset.univ.filter (fun i : Fin (N + m) => i.1 < N + g.1),
                                (if h : i.1 < N + g.1 then
                                  b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1 := by
                              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
                              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
                          _ = ∑ j : Fin (N + g.1),
                                (b * boolToZ2 (L₁.mask j) + a * boolToZ2 (L₂.mask j)) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
                              refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
                              · intro _ _; exact Finset.mem_univ _
                              · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                              · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
                              · intro i hi; have hlt : i.1 < N + g.1 := (Finset.mem_filter.mp hi).2; simp [hlt]
                          _ = b * ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 +
                              a * ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
                              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                              refine Finset.sum_congr rfl fun j _ => by ring
                      rw [hleft, hright]
                    rw [hsum_split]; dsimp only [c0, u, v]; ring
                  rw [hcomb]; exact affine_wire_comb_mem_mixedQuotA_span P V c0 coeff
                exact ⟨V₁, hle, hcodim1, mixedCubicSpanDimOnA_strict_drop_span P hle f hf_mem hf_in hf_on_V1⟩
              · refine ⟨L₁, L₂, a, b,
                  fun r A => G' r (eV ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩),
                  fun r B => H' r (eV ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩),
                  hgate, fun A B => ?_⟩
                have hpf : polarForm f ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩
                    ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩ =
                    polarForm f' (eV ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩)
                      (eV ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩) := by
                  simp only [polarForm, hf_eq_f', map_add, map_zero]
                change polarForm f _ _ = _
                rw [hpf, hGH']
        have hgate_pack : ∀ g : Fin m,
            ∃ (Gg : Fin 3150 → W_A' → ZMod 2) (Hg : Fin 3150 → W_B' → ZMod 2),
              (∀ (A : W_A') (B : W_B'),
                polarForm (fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1)
                  ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩
                  ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩ =
                ∑ q : Fin 3150, Gg q A * Hg q B) ∨
              (∃ (L₁ L₂ : MCAffine (N + g.1)) (a b : ZMod 2),
                (∀ x : V, P.wireZ2 ⟨N + g.1, by omega⟩ x.1 =
                  (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
                  (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
                (∀ (A : W_A') (B : W_B'),
                  polarForm (fun z : V =>
                    ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
                    ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b))
                    ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩
                    ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩ =
                  ∑ q : Fin 3150, Gg q A * Hg q B)) := fun g => by
          rcases hgate_choice g with ⟨Gg, Hg, hdir⟩ | ⟨L₁, L₂, a, b, Gg, Hg, hgt, hpf⟩
          · exact ⟨Gg, Hg, Or.inl hdir⟩
          · exact ⟨Gg, Hg, Or.inr ⟨L₁, L₂, a, b, hgt, hpf⟩⟩
        choose Gg Hg hspec using hgate_pack
        let eIdx : Fin 3150 × Fin m ≃ Fin (3150 * m) := finProdFinEquiv
        let G : Fin (3150 * m) → W_A' → ZMod 2 := fun r => Gg (eIdx.symm r).2 (eIdx.symm r).1
        let H : Fin (3150 * m) → W_B' → ZMod 2 := fun r => Hg (eIdx.symm r).2 (eIdx.symm r).1
        refine ⟨G, H, ?_⟩
        have hwire_span : ∀ idx : ℕ, (hidx : idx < N + m) →
            ∃ coeff : Fin (3150 * m) → ZMod 2,
              ∀ (A : W_A') (B : W_B'),
                polarForm (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1)
                  ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩
                  ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩ =
                ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) := by
          intro idx
          induction idx using Nat.strong_induction_on with
          | ind idx ih_w =>
              intro hidx
              by_cases hin : idx < N
              · refine ⟨fun _ => 0, fun A B => ?_⟩
                have hlin : (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) =
                    fun z => (coordLin ⟨idx, hin⟩).comp V.subtype z := by
                  funext z; exact mcProgram_input_wire_eq P ⟨idx, hin⟩ z.1
                rw [hlin, polarForm_linear]; simp
              · let g : Fin m := ⟨idx - N, by omega⟩
                have hg_eq : N + g.1 = idx := by dsimp only [g]; omega
                let c_f : Fin (3150 * m) → ZMod 2 := fun r => if (eIdx.symm r).2 = g then 1 else 0
                have hcf_sum : ∀ (A : W_A') (B : W_B'),
                    ∑ r : Fin (3150 * m), c_f r * (G r A * H r B) = ∑ q : Fin 3150, Gg g q A * Hg g q B := by
                  intro A B
                  rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
                  calc ∑ q : Fin 3150, ∑ g' : Fin m,
                          c_f (eIdx (q, g')) * (G (eIdx (q, g')) A * H (eIdx (q, g')) B)
                      = ∑ q : Fin 3150, ∑ g' : Fin m,
                          (if g' = g then (1 : ZMod 2) else 0) * (Gg g' q A * Hg g' q B) :=
                        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun g' _ => by simp [c_f, G, H]
                    _ = ∑ q : Fin 3150, Gg g q A * Hg g q B := by
                        refine Finset.sum_congr rfl fun q _ => ?_
                        have : ∀ g' : Fin m, (if g' = g then (1 : ZMod 2) else 0) * (Gg g' q A * Hg g' q B) =
                            if g' = g then Gg g' q A * Hg g' q B else 0 := fun g' => by split_ifs <;> simp
                        simp_rw [this]; simp
                rcases hspec g with hdir | ⟨L₁, L₂, a, b, hgt, hpf⟩
                · refine ⟨c_f, fun A B => ?_⟩
                  have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g.1, by omega⟩ := Fin.ext hg_eq.symm
                  rw [hidx_eq, hdir A B, ← hcf_sum A B]
                · have hprev : ∀ j : Fin (N + g.1), ∃ c : Fin (3150 * m) → ZMod 2,
                      ∀ (A : W_A') (B : W_B'),
                        polarForm (fun z : V => P.wireZ2 ⟨j.1, by omega⟩ z.1)
                          ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩
                          ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩ =
                        ∑ r : Fin (3150 * m), c r * (G r A * H r B) := fun j =>
                    ih_w j.1 (by omega) (by omega)
                  choose cprev hcprev using hprev
                  let c_u : Fin (3150 * m) → ZMod 2 := fun r =>
                    ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * cprev j r
                  let c_v : Fin (3150 * m) → ZMod 2 := fun r =>
                    ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * cprev j r
                  refine ⟨fun r => c_f r + b * c_u r + a * c_v r, fun A B => ?_⟩
                  let pA : V := ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩
                  let pB : V := ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩
                  let u_g : V → ZMod 2 := fun z =>
                    boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
                  let v_g : V → ZMod 2 := fun z =>
                    boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
                  let f_g : V → ZMod 2 := fun z => (u_g z + a) * (v_g z + b)
                  have hpf_u : polarForm u_g pA pB = ∑ r : Fin (3150 * m), c_u r * (G r A * H r B) := by
                    have hsp : u_g = (fun _ : V => boolToZ2 L₁.const) +
                        (fun z : V => ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := rfl
                    rw [hsp, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
                    calc ∑ j : Fin (N + g.1),
                            polarForm (fun z : V => boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) pA pB
                        = ∑ j : Fin (N + g.1),
                            boolToZ2 (L₁.mask j) * ∑ r : Fin (3150 * m), cprev j r * (G r A * H r B) :=
                          Finset.sum_congr rfl fun j _ => by rw [polarForm_smul_fn, hcprev j A B]
                      _ = ∑ r : Fin (3150 * m), c_u r * (G r A * H r B) := by
                          dsimp only [c_u]; simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
                  have hpf_v : polarForm v_g pA pB = ∑ r : Fin (3150 * m), c_v r * (G r A * H r B) := by
                    have hsp : v_g = (fun _ : V => boolToZ2 L₂.const) +
                        (fun z : V => ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := rfl
                    rw [hsp, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
                    calc ∑ j : Fin (N + g.1),
                            polarForm (fun z : V => boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) pA pB
                        = ∑ j : Fin (N + g.1),
                            boolToZ2 (L₂.mask j) * ∑ r : Fin (3150 * m), cprev j r * (G r A * H r B) :=
                          Finset.sum_congr rfl fun j _ => by rw [polarForm_smul_fn, hcprev j A B]
                      _ = ∑ r : Fin (3150 * m), c_v r * (G r A * H r B) := by
                          dsimp only [c_v]; simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
                  have hpf_f : polarForm f_g pA pB = ∑ r : Fin (3150 * m), c_f r * (G r A * H r B) := by
                    rw [hcf_sum A B]; exact hpf A B
                  have hw_eq : (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) =
                      fun z : V => f_g z + b * u_g z + a * v_g z + a * b := by
                    funext z
                    have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g.1, by omega⟩ := Fin.ext hg_eq.symm
                    rw [hidx_eq, hgt z]
                    dsimp only [f_g, u_g, v_g]
                    have hmul : (u_g z + a) * (v_g z + b) = u_g z * v_g z + b * u_g z + a * v_g z + a * b := by ring
                    rw [hmul]
                    calc u_g z * v_g z
                        = u_g z * v_g z + (b * u_g z + b * u_g z) + (a * v_g z + a * v_g z) + (a * b + a * b) := by
                          simp [zmod2_add_self]
                      _ = _ := by ring
                  rw [hw_eq]
                  have hsp1 : (fun z : V => f_g z + b * u_g z + a * v_g z + a * b) =
                      ((f_g + fun z => b * u_g z) + fun z => a * v_g z) + fun _ => a * b := rfl
                  rw [hsp1, polarForm_add_fn, polarForm_const, add_zero, polarForm_add_fn, polarForm_add_fn,
                    polarForm_smul_fn, polarForm_smul_fn, hpf_f, hpf_u, hpf_v]
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun r _ => by ring
        exact fun w => hwire_span w.1 w.2

/-- Canonical `B`-anchored Rank-Nullity split exposing exact membership characterizations for `V_A` and `V_B`. -/
lemma polarized_rank_nullity_split_canonical {K : Type*} [Field K] {n : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K)) :
    ∃ (V_A V_B : Submodule K (Matrix (Fin n) (Fin n) K))
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K),
      finrank K V_A + finrank K V_B = finrank K V ∧
      (∀ A, A ∈ V_A ↔ (A, (0 : Matrix (Fin n) (Fin n) K)) ∈ V) ∧
      (∀ B, B ∈ V_B ↔ ∃ A, (A, B) ∈ V) ∧
      (∀ B ∈ V_B, (Λ B, B) ∈ V) := by
  let φ₂ : V →ₗ[K] Matrix (Fin n) (Fin n) K :=
    (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)).comp V.subtype
  let V_B : Submodule K (Matrix (Fin n) (Fin n) K) := LinearMap.range φ₂
  let V_A : Submodule K (Matrix (Fin n) (Fin n) K) :=
    V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))
  let eKer : V_A ≃ₗ[K] LinearMap.ker φ₂ :=
    { toFun := fun A => ⟨⟨(A.1, 0), A.2⟩, rfl⟩
      invFun := fun x => ⟨x.1.1.1, by
        change (x.1.1.1, (0 : Matrix (Fin n) (Fin n) K)) ∈ V
        have h0 : x.1.1.2 = 0 := x.2
        have hx : (x.1.1.1, x.1.1.2) ∈ V := x.1.2
        rwa [h0] at hx⟩
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (Prod.ext rfl (add_zero _).symm))
      map_smul' := fun c _ => Subtype.ext (Subtype.ext (Prod.ext rfl (smul_zero c).symm))
      left_inv := fun _ => rfl
      right_inv := fun x => Subtype.ext (Subtype.ext (Prod.ext rfl x.2.symm)) }
  have hsum : finrank K V_A + finrank K V_B = finrank K V := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ₂
    rw [← eKer.finrank_eq] at hrn
    change finrank K V_B + finrank K V_A = finrank K V at hrn
    omega
  have hφ₂_surj : Function.Surjective φ₂.rangeRestrict := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  obtain ⟨secB, hsecB⟩ := LinearMap.exists_rightInverse_of_surjective φ₂.rangeRestrict
    (LinearMap.range_eq_top.mpr hφ₂_surj)
  let Λsub : V_B →ₗ[K] Matrix (Fin n) (Fin n) K :=
    (LinearMap.fst K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)).comp
      (V.subtype.comp secB)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl V_B
  let Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    Λsub.comp (Submodule.projectionOnto V_B C hC)
  refine ⟨V_A, V_B, Λ, hsum, fun A => Iff.rfl, fun B => ?_, fun B hB => ?_⟩
  · constructor
    · rintro ⟨⟨⟨A, B'⟩, hmem⟩, rfl⟩; exact ⟨A, hmem⟩
    · rintro ⟨A, hmem⟩; exact ⟨⟨(A, B), hmem⟩, rfl⟩
  · have hproj : Submodule.projectionOnto V_B C hC B = ⟨B, hB⟩ :=
      Submodule.projectionOnto_apply_left hC ⟨B, hB⟩
    have hΛB : Λ B = (secB ⟨B, hB⟩).1.1 := by
      change Λsub (Submodule.projectionOnto V_B C hC B) = (secB ⟨B, hB⟩).1.1
      rw [hproj]; rfl
    have hsec_snd : (secB ⟨B, hB⟩).1.2 = B :=
      congrArg Subtype.val (LinearMap.congr_fun hsecB ⟨B, hB⟩)
    have hmem : ((secB ⟨B, hB⟩).1.1, (secB ⟨B, hB⟩).1.2) ∈ V := (secB ⟨B, hB⟩).2
    rwa [← hΛB, hsec_snd] at hmem

/-- Canonical `A`-anchored Rank-Nullity split exposing exact membership characterizations for `V_A'` and `V_B'`. -/
lemma polarized_rank_nullity_split_canonical_A {K : Type*} [Field K] {n : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K)) :
    ∃ (V_A' V_B' : Submodule K (Matrix (Fin n) (Fin n) K))
      (Λ' : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K),
      finrank K V_A' + finrank K V_B' = finrank K V ∧
      (∀ A, A ∈ V_A' ↔ ∃ B, (A, B) ∈ V) ∧
      (∀ B, B ∈ V_B' ↔ ((0 : Matrix (Fin n) (Fin n) K), B) ∈ V) ∧
      (∀ A ∈ V_A', (A, Λ' A) ∈ V) := by
  let swap : (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) ≃ₗ[K]
      (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
    LinearEquiv.prodComm K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)
  let V' := V.map swap.toLinearMap
  obtain ⟨V_B', V_A', Λ', hsum, hVB', hVA', hΛ'⟩ := polarized_rank_nullity_split_canonical V'
  rw [swap.finrank_map_eq] at hsum
  refine ⟨V_A', V_B', Λ', by omega, fun A => ?_, fun B => ?_, fun A hA => ?_⟩
  · rw [hVA']; constructor
    · rintro ⟨B, ⟨p, hp, hpeq⟩⟩
      have h1 : p.2 = B := congrArg Prod.fst hpeq
      have h2 : p.1 = A := congrArg Prod.snd hpeq
      have hpeq' : p = (A, B) := Prod.ext h2 h1
      exact ⟨B, by rwa [← hpeq']⟩
    · rintro ⟨B, hAB⟩; exact ⟨B, ⟨(A, B), hAB, rfl⟩⟩
  · rw [hVB']; constructor
    · rintro ⟨p, hp, hpeq⟩
      have h1 : p.2 = B := congrArg Prod.fst hpeq
      have h2 : p.1 = 0 := congrArg Prod.snd hpeq
      have hpeq' : p = (0, B) := Prod.ext h2 h1
      rwa [← hpeq']
    · intro h0B; exact ⟨(0, B), h0B, rfl⟩
  · rcases hΛ' A hA with ⟨p, hp, hpeq⟩
    have h1 : p.2 = Λ' A := congrArg Prod.fst hpeq
    have h2 : p.1 = A := congrArg Prod.snd hpeq
    have hpeq' : p = (A, Λ' A) := Prod.ext h2 h1
    rwa [← hpeq']

/-- **`[FRONT A HEADLINE 1 — ONE-SIDED ARBITRARY-DEGREE PURE-B PREPROCESSING + AFF·PURE_B + DEG-3]`:**
For EVERY `n : ℕ` and EVERY `MCCircuit C` computing `f2MM n` satisfying `IsDeg3OrPureBPrep C.program`
(allowing arbitrarily many arbitrary-degree pure-`B` preprocessing gates, individual `Aff(A, B) · Pure_B`
gates with zero-cut rank-`≤ 1` cross-polar decompositions, and deg-3 gates with deg-`≤ 3` operands;
note mixed `Aff · Pure_B` wires such as `a₀ b₀ b₁` may still contribute to `mixedCubicSpanDimB`):
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{\mathrm{mixedCubicSpanDimB}(C)} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C). $$ -/
theorem track30_pureB_prep_mc_f2mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hprep : IsDeg3OrPureBPrep C.program) :
    f2MMTensorRank (n - Nat.sqrt (mixedCubicSpanDimB C.program)) ≤ 3150 * C.mcSize := by
  obtain ⟨W, _, hcodimW, hsplit⟩ :=
    deg3_pureB_coset_dickson_peeling C.program (mixedCubicSpanDimB C.program) ⊤ rfl hprep
  rw [finrank_top, Module.finrank_fin_fun] at hcodimW
  let Wmat : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    W.comap (packMatPair n).toLinearMap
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
  have hΦA_in : ∀ X, ΦA X ∈ W_A := fun X =>
    (hWA_iff (ΦA X)).mpr (by simpa [map_zero] using hMem X 0)
  have hΦB_in : ∀ Y, ΦB Y ∈ W_B := fun Y =>
    (hWB_iff (ΦB Y)).mpr ⟨Λ_ex (ΦB Y), by simpa [map_zero] using hMem 0 Y⟩
  have hA_W : ∀ X, packMatPair n (ΦA X, 0) ∈ W := fun X => hWA_mem (ΦA X) (hΦA_in X)
  have hB_W : ∀ Y, packMatPair n (Λ_rn (ΦB Y), ΦB Y) ∈ W := fun Y => hWB_mem (ΦB Y) (hΦB_in Y)
  exact cross_polar_rect_tensor_rank_le_B C hcomp W 0 ΦA ΦB Λ_rn P Q hA_W hB_W hEx
    (fun r X => G r ⟨ΦA X, hΦA_in X⟩)
    (fun r Y => H r ⟨ΦB Y, hΦB_in Y⟩)
    (fun w => by
      obtain ⟨coeff, hc⟩ := hspan w
      refine ⟨coeff, fun X Y => ?_⟩
      simpa only [add_zero] using hc ⟨ΦA X, hΦA_in X⟩ ⟨ΦB Y, hΦB_in Y⟩)

/-- Symmetric `A`-side headline theorem (`IsDeg3OrPureAPrep`). -/
theorem track30_pureA_prep_mc_f2mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hprep : IsDeg3OrPureAPrep C.program) :
    f2MMTensorRank (n - Nat.sqrt (mixedCubicSpanDimA C.program)) ≤ 3150 * C.mcSize := by
  obtain ⟨W, _, hcodimW, hsplit⟩ :=
    deg3_pureA_coset_dickson_peeling C.program (mixedCubicSpanDimA C.program) ⊤ rfl hprep
  rw [finrank_top, Module.finrank_fin_fun] at hcodimW
  let Wmat : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    W.comap (packMatPair n).toLinearMap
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
  have hA_W : ∀ X, packMatPair n (ΦA X, Λ_rn' (ΦA X)) ∈ W := fun X => hWA_mem (ΦA X) (hΦA_in X)
  have hB_W : ∀ Y, packMatPair n (0, ΦB Y) ∈ W := fun Y => hWB_mem (ΦB Y) (hΦB_in Y)
  exact cross_polar_rect_tensor_rank_le_A C hcomp W 0 ΦA ΦB Λ_rn' P Q hA_W hB_W hEx
    (fun r X => G r ⟨ΦA X, hΦA_in X⟩)
    (fun r Y => H r ⟨ΦB Y, hΦB_in Y⟩)
    (fun w => by
      obtain ⟨coeff, hc⟩ := hspan w
      refine ⟨coeff, fun X Y => ?_⟩
      simpa only [add_zero] using hc ⟨ΦA X, hΦA_in X⟩ ⟨ΦB Y, hΦB_in Y⟩)

/-- **`[FRONT A HEADLINE 2 — SHARPENED TRACK 23 WITH d_mix = min(d_B, d_A)]`:**
Unconditionally for EVERY `n : ℕ` and EVERY arbitrary-depth degree-3 circuit `C` computing `f2MM n`:
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_{\mathrm{mix}}(C)} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C), $$
preserving BOTH the full `1/2 → 1` ceiling AND the constant `3150`, while strictly sharpening
`cubicSpanDim C.program` to `d_mix C.program = min(mixedCubicSpanDimB, mixedCubicSpanDimA)`! -/
theorem track30_deg3_mc_f2mm_d_mix {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hdeg3 : IsDegLeProgram 3 C.program) :
    f2MMTensorRank (n - Nat.sqrt (d_mix C.program)) ≤ 3150 * C.mcSize := by
  unfold d_mix
  rcases le_total (mixedCubicSpanDimB C.program) (mixedCubicSpanDimA C.program) with hle | hle
  · rw [min_eq_left hle]
    exact track30_pureB_prep_mc_f2mm C hcomp (isDeg3OrPureBPrep_of_isDegLeProgram hdeg3)
  · rw [min_eq_right hle]
    exact track30_pureA_prep_mc_f2mm C hcomp (isDeg3OrPureAPrep_of_isDegLeProgram hdeg3)

/-! ### 2.1 Concrete Separation Corollary: `cubicSpanDim ≥ n²` (Track 23 Collapses to `0`) vs `d_mix = 0` (Track 30 Zero Cut Loss!) -/

/-- Helper: append `k` generated gates to an `MCProgram N g₀`. -/
def buildGates {N : ℕ} :
    ∀ {g₀ : ℕ}, MCProgram N g₀ → (k : ℕ) → ((t : ℕ) → MCGate N (g₀ + t)) →
      MCProgram N (g₀ + k)
  | _, P, 0, _ => P
  | _, P, k + 1, mkGate => MCProgram.gate (buildGates P k mkGate) (mkGate k)

lemma buildGates_wireZ2_lt {N g₀ : ℕ} (P : MCProgram N g₀)
    (mkGate : (t : ℕ) → MCGate N (g₀ + t)) :
    ∀ (k : ℕ) (i : Fin (N + g₀)) (x : Fin N → ZMod 2),
      (buildGates P k mkGate).wireZ2 ⟨i.1, by omega⟩ x = P.wireZ2 i x
  | 0, i, x => rfl
  | k + 1, i, x => by
      have hcast : (⟨i.1, by omega⟩ : Fin (N + (g₀ + (k + 1)))) =
          (⟨i.1, by omega⟩ : Fin (N + (g₀ + k))).castSucc := Fin.ext rfl
      rw [buildGates, hcast, mcProgram_wireZ2_castSucc]
      exact buildGates_wireZ2_lt P mkGate k i x

lemma buildGates_wireZ2_step {N g₀ : ℕ} (P : MCProgram N g₀)
    (mkGate : (t : ℕ) → MCGate N (g₀ + t)) :
    ∀ (k : ℕ) (t : ℕ) (ht : t < k) (x : Fin N → ZMod 2),
      (buildGates P k mkGate).wireZ2 ⟨N + g₀ + t, by omega⟩ x =
        (boolToZ2 (mkGate t).lhs.const + ∑ j : Fin (N + (g₀ + t)),
          boolToZ2 ((mkGate t).lhs.mask j) * (buildGates P t mkGate).wireZ2 j x) *
        (boolToZ2 (mkGate t).rhs.const + ∑ j : Fin (N + (g₀ + t)),
          boolToZ2 ((mkGate t).rhs.mask j) * (buildGates P t mkGate).wireZ2 j x)
  | 0, _, ht, _ => absurd ht (Nat.not_lt_zero _)
  | k + 1, t, ht, x => by
      by_cases htk : t = k
      · subst htk
        have hlast : (⟨N + g₀ + t, by omega⟩ : Fin (N + (g₀ + (t + 1)))) = Fin.last (N + (g₀ + t)) :=
          Fin.ext (by simp; omega)
        change (MCProgram.gate (buildGates P t mkGate) (mkGate t)).wireZ2 ⟨N + g₀ + t, by omega⟩ x = _
        rw [hlast]
        exact mcProgram_wireZ2_last (buildGates P t mkGate) (mkGate t) x
      · have hcast : (⟨N + g₀ + t, by omega⟩ : Fin (N + (g₀ + (k + 1)))) =
            (⟨N + g₀ + t, by omega⟩ : Fin (N + (g₀ + k))).castSucc := Fin.ext rfl
        rw [buildGates, hcast, mcProgram_wireZ2_castSucc]
        exact buildGates_wireZ2_step P mkGate k t (by omega) x

/-- Helper: single-wire `MCAffine` selecting wire `idx` with `const = false`. -/
def mcWireAff {k : ℕ} (idx : Fin k) : MCAffine k where
  const := false
  mask := fun j => decide (j = idx)

lemma mcWireAff_sum {N g : ℕ} (P : MCProgram N g) (idx : Fin (N + g)) (x : Fin N → ZMod 2) :
    boolToZ2 (mcWireAff idx).const +
      ∑ j : Fin (N + g), boolToZ2 ((mcWireAff idx).mask j) * P.wireZ2 j x =
    P.wireZ2 idx x := by
  have h0 : boolToZ2 (mcWireAff idx).const = 0 := rfl
  rw [h0, zero_add]
  have hterm : ∀ j : Fin (N + g), boolToZ2 ((mcWireAff idx).mask j) * P.wireZ2 j x =
      if j = idx then P.wireZ2 j x else 0 := fun j => by
    by_cases hj : j = idx
    · subst hj; simp [mcWireAff, boolToZ2]
    · simp [mcWireAff, hj, boolToZ2]
  simp_rw [hterm]; simp

/-- Explicit degree-3 separation program for every `n ≥ 2`:
- Phase 1 (`2 * n²` gates): computes all `n²` pure-`B` cyclic degree-3 monomials `b_t * b_{(t+1)%M} * b_{(t+2)%M}` (`M = n²`).
- Phase 2 (`n³` gates): computes all `n³` schoolbook products `A_{i,r} * B_{r,j}`. -/
def pureBSeparationProg (n : ℕ) : MCProgram (n * n + n * n) (2 * (n * n) + n * n * n) :=
  let M := n * n
  let N := M + M
  let mkPhase1 : (s : ℕ) → MCGate N (0 + s) := fun s =>
    let t := s / 2
    if hM : 0 < M then
      if hs : s % 2 = 0 then
        { lhs := mcWireAff ⟨M + t % M, by have := Nat.mod_lt t hM; omega⟩
          rhs := mcWireAff ⟨M + (t + 1) % M, by have := Nat.mod_lt (t + 1) hM; omega⟩ }
      else
        { lhs := mcWireAff ⟨N + (s - 1), by omega⟩
          rhs := mcWireAff ⟨M + (t + 2) % M, by have := Nat.mod_lt (t + 2) hM; omega⟩ }
    else
      { lhs := { const := false, mask := fun _ => false }
        rhs := { const := false, mask := fun _ => false } }
  let P1 : MCProgram N (2 * M) :=
    cast (congrArg (MCProgram N) (zero_add (2 * M))) (buildGates (MCProgram.empty (n := N)) (2 * M) mkPhase1)
  let mkPhase2 : (u : ℕ) → MCGate N (2 * M + u) := fun u =>
    if hn : 0 < n then
      let i := (u / (n * n)) % n
      let j := (u / n) % n
      let r := u % n
      have hi : i < n := Nat.mod_lt _ hn
      have hj : j < n := Nat.mod_lt _ hn
      have hr : r < n := Nat.mod_lt _ hn
      have hir : i * n + r < M :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr (i * n))
          (Nat.succ_mul i n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi))
      have hrj : r * n + j < M :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (r * n))
          (Nat.succ_mul r n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt hr))
      { lhs := mcWireAff ⟨i * n + r, by omega⟩
        rhs := mcWireAff ⟨M + (r * n + j), by omega⟩ }
    else
      { lhs := { const := false, mask := fun _ => false }
        rhs := { const := false, mask := fun _ => false } }
  buildGates P1 (n * n * n) mkPhase2

/-- Explicit degree-3 `MCCircuit` computing `f2MM n` with `cubicSpanDim ≥ n²` and `d_mix = 0`! -/
def pureBSeparationCircuit (n : ℕ) : MCCircuit (n * n + n * n) (n * n) where
  mcSize := 2 * (n * n) + n * n * n
  program := pureBSeparationProg n
  outputs := fun outIdx =>
    let N := n * n + n * n
    let g0 := 2 * (n * n)
    { const := false
      mask := fun w =>
        decide (N + g0 ≤ w.1 ∧ (w.1 - (N + g0)) / n = outIdx.1) }

lemma wireZ2_cast {N g₁ g₂ : ℕ} (h : g₁ = g₂) (P : MCProgram N g₁) (i : ℕ)
    (hi : i < N + g₂) (x : Fin N → ZMod 2) :
    (cast (congrArg (MCProgram N) h) P).wireZ2 ⟨i, hi⟩ x = P.wireZ2 ⟨i, by omega⟩ x := by
  subst h; rfl

/-- Helper: 3rd-order discrete derivative of a degree-3 monomial `x_a * x_b * x_c` along
3 distinct coordinate basis vectors `e_p, e_q, e_r` equals `1` iff `{p, q, r} = {a, b, c}`! -/
lemma f2DerivIter_triple_monomial {N : ℕ} (a b c p q r : Fin N)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    f2DerivIter ![Pi.single p (1 : ZMod 2), Pi.single q (1 : ZMod 2), Pi.single r (1 : ZMod 2)]
      (fun x : Fin N → ZMod 2 => x a * x b * x c) 0 =
    if (a = p ∨ a = q ∨ a = r) ∧ (b = p ∨ b = q ∨ b = r) ∧ (c = p ∨ c = q ∨ c = r) ∧
       a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0 := by
  let ep : Fin N → ZMod 2 := Pi.single p 1
  let eq_ : Fin N → ZMod 2 := Pi.single q 1
  let er : Fin N → ZMod 2 := Pi.single r 1
  let m : (Fin N → ZMod 2) → ZMod 2 := fun x => x a * x b * x c
  have hexp : f2DerivIter ![ep, eq_, er] m 0 =
      m (ep + eq_ + er) + m (ep + eq_) + m (ep + er) + m ep +
      m (eq_ + er) + m eq_ + m er + m 0 := by
    simp only [f2DerivIter, f2Deriv, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, zero_add]
    ring
  change f2DerivIter ![ep, eq_, er] m 0 = _
  rw [hexp]
  -- Evaluate coordinate `k` on any sum of `ep, eq_, er`: if `k ∉ {p, q, r}`, it is 0!
  have hzero_of_not : ∀ k : Fin N, ¬ (k = p ∨ k = q ∨ k = r) →
      ep k = 0 ∧ eq_ k = 0 ∧ er k = 0 := fun k hk => by
    push Not at hk
    exact ⟨Pi.single_eq_of_ne hk.1 1, Pi.single_eq_of_ne hk.2.1 1, Pi.single_eq_of_ne hk.2.2 1⟩
  by_cases ha : a = p ∨ a = q ∨ a = r
  · by_cases hb : b = p ∨ b = q ∨ b = r
    · by_cases hc : c = p ∨ c = q ∨ c = r
      · -- Only 27 cases: `a, b, c ∈ {p, q, r}`!
        have hp_ep : ep p = 1 := Pi.single_eq_same p 1
        have hp_eq : eq_ p = 0 := Pi.single_eq_of_ne hpq 1
        have hp_er : er p = 0 := Pi.single_eq_of_ne hpr 1
        have hq_ep : ep q = 0 := Pi.single_eq_of_ne hpq.symm 1
        have hq_eq : eq_ q = 1 := Pi.single_eq_same q 1
        have hq_er : er q = 0 := Pi.single_eq_of_ne hqr 1
        have hr_ep : ep r = 0 := Pi.single_eq_of_ne hpr.symm 1
        have hr_eq : eq_ r = 0 := Pi.single_eq_of_ne hqr.symm 1
        have hr_er : er r = 1 := Pi.single_eq_same r 1
        rcases ha with rfl | rfl | rfl <;>
          rcases hb with rfl | rfl | rfl <;>
          rcases hc with rfl | rfl | rfl <;>
          simp [m, hp_ep, hp_eq, hp_er, hq_ep, hq_eq, hq_er, hr_ep, hr_eq, hr_er,
            hpq, hpr, hqr, hpq.symm, hpr.symm, hqr.symm] <;>
          decide
      · obtain ⟨hc1, hc2, hc3⟩ := hzero_of_not c hc
        simp [m, hc, hc1, hc2, hc3]
    · obtain ⟨hb1, hb2, hb3⟩ := hzero_of_not b hb
      simp [m, hb, hb1, hb2, hb3]
  · obtain ⟨ha1, ha2, ha3⟩ := hzero_of_not a ha
    simp [m, ha, ha1, ha2, ha3]

private lemma pureBSeparationProg_wires {n : ℕ} (hn : 2 ≤ n) :
    let M := n * n
    let N := M + M
    (∀ (t : ℕ) (ht : t < M) (x : Fin N → ZMod 2),
      (pureBSeparationProg n).wireZ2 ⟨N + 2 * t, by omega⟩ x =
        x ⟨M + t, by omega⟩ * x ⟨M + (t + 1) % M, by have := Nat.mod_lt (t + 1) (by nlinarith : 0 < M); omega⟩) ∧
    (∀ (t : ℕ) (ht : t < M) (x : Fin N → ZMod 2),
      (pureBSeparationProg n).wireZ2 ⟨N + (2 * t + 1), by omega⟩ x =
        x ⟨M + t, by omega⟩ *
        x ⟨M + (t + 1) % M, by have := Nat.mod_lt (t + 1) (by nlinarith : 0 < M); omega⟩ *
        x ⟨M + (t + 2) % M, by have := Nat.mod_lt (t + 2) (by nlinarith : 0 < M); omega⟩) ∧
    (∀ (u : ℕ) (hu : u < n * n * n) (x : Fin N → ZMod 2),
      let i := (u / (n * n)) % n
      let j := (u / n) % n
      let r := u % n
      (pureBSeparationProg n).wireZ2 ⟨N + 2 * M + u, by omega⟩ x =
        x ⟨i * n + r, by
          have hi : i < n := Nat.mod_lt _ (by omega)
          have hr : r < n := Nat.mod_lt _ (by omega)
          have : i * n + r < M := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr (i * n))
            (Nat.succ_mul i n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi))
          omega⟩ *
        x ⟨M + (r * n + j), by
          have hj : j < n := Nat.mod_lt _ (by omega)
          have hr : r < n := Nat.mod_lt _ (by omega)
          have : r * n + j < M := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (r * n))
            (Nat.succ_mul r n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt hr))
          omega⟩) := by
  let M : ℕ := n * n
  let N : ℕ := M + M
  have hn_pos : 0 < n := by omega
  have hM_pos : 0 < M := Nat.mul_pos hn_pos hn_pos
  let mkPhase1 : (s : ℕ) → MCGate N (0 + s) := fun s =>
    let t := s / 2
    if hM : 0 < M then
      if hs : s % 2 = 0 then
        { lhs := mcWireAff ⟨M + t % M, by have := Nat.mod_lt t hM; omega⟩
          rhs := mcWireAff ⟨M + (t + 1) % M, by have := Nat.mod_lt (t + 1) hM; omega⟩ }
      else
        { lhs := mcWireAff ⟨N + (s - 1), by omega⟩
          rhs := mcWireAff ⟨M + (t + 2) % M, by have := Nat.mod_lt (t + 2) hM; omega⟩ }
    else
      { lhs := { const := false, mask := fun _ => false }
        rhs := { const := false, mask := fun _ => false } }
  let P1_raw : MCProgram N (0 + 2 * M) := buildGates (MCProgram.empty (n := N)) (2 * M) mkPhase1
  let P1 : MCProgram N (2 * M) := cast (congrArg (MCProgram N) (zero_add (2 * M))) P1_raw
  let mkPhase2 : (u : ℕ) → MCGate N (2 * M + u) := fun u =>
    if hn' : 0 < n then
      let i := (u / (n * n)) % n
      let j := (u / n) % n
      let r := u % n
      have hi : i < n := Nat.mod_lt _ hn'
      have hj : j < n := Nat.mod_lt _ hn'
      have hr : r < n := Nat.mod_lt _ hn'
      have hir : i * n + r < M :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr (i * n))
          (Nat.succ_mul i n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi))
      have hrj : r * n + j < M :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (r * n))
          (Nat.succ_mul r n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt hr))
      { lhs := mcWireAff ⟨i * n + r, by omega⟩
        rhs := mcWireAff ⟨M + (r * n + j), by omega⟩ }
    else
      { lhs := { const := false, mask := fun _ => false }
        rhs := { const := false, mask := fun _ => false } }
  have hP1_wire : ∀ (idx : ℕ) (hidx : idx < N + 2 * M) (x : Fin N → ZMod 2),
      P1.wireZ2 ⟨idx, hidx⟩ x = P1_raw.wireZ2 ⟨idx, by omega⟩ x := fun idx hidx x =>
    wireZ2_cast (zero_add (2 * M)) P1_raw idx hidx x
  refine ⟨?_, ?_, ?_⟩
  · intro t ht x
    change (buildGates P1 (n * n * n) mkPhase2).wireZ2 ⟨N + 2 * t, by omega⟩ x = _
    rw [buildGates_wireZ2_lt P1 mkPhase2 (n * n * n) ⟨N + 2 * t, by omega⟩ x,
      hP1_wire (N + 2 * t) (by omega) x]
    have hstep := buildGates_wireZ2_step (MCProgram.empty (n := N)) mkPhase1 (2 * M) (2 * t) (by omega) x
    have hidx_eq : (⟨N + 2 * t, by omega⟩ : Fin (N + (0 + 2 * M))) = ⟨N + 0 + 2 * t, by omega⟩ :=
      Fin.ext (by simp)
    rw [hidx_eq, hstep]
    have hdiv : (2 * t) / 2 = t := by omega
    have hmod : (2 * t) % 2 = 0 := by omega
    have htm : t % M = t := Nat.mod_eq_of_lt ht
    have hmk : mkPhase1 (2 * t) =
        { lhs := mcWireAff ⟨M + t % M, by have := Nat.mod_lt t hM_pos; omega⟩
          rhs := mcWireAff ⟨M + (t + 1) % M, by have := Nat.mod_lt (t + 1) hM_pos; omega⟩ } := by
      simp only [mkPhase1, hM_pos, ↓reduceDIte, hdiv, hmod]
    rw [hmk, mcWireAff_sum, mcWireAff_sum]
    have hidx1 : (⟨M + t % M, by have := Nat.mod_lt t hM_pos; omega⟩ : Fin (N + (0 + 2 * t))) =
        ⟨M + t, by omega⟩ := Fin.ext (by simp [htm])
    rw [hidx1]
    exact congrArg₂ (· * ·) (mcProgram_input_wire_eq _ ⟨M + t, by omega⟩ x)
      (mcProgram_input_wire_eq _ ⟨M + (t + 1) % M, by have := Nat.mod_lt (t + 1) hM_pos; omega⟩ x)
  · intro t ht x
    change (buildGates P1 (n * n * n) mkPhase2).wireZ2 ⟨N + (2 * t + 1), by omega⟩ x = _
    rw [buildGates_wireZ2_lt P1 mkPhase2 (n * n * n) ⟨N + (2 * t + 1), by omega⟩ x,
      hP1_wire (N + (2 * t + 1)) (by omega) x]
    have hstep := buildGates_wireZ2_step (MCProgram.empty (n := N)) mkPhase1 (2 * M) (2 * t + 1) (by omega) x
    have hidx_eq : (⟨N + (2 * t + 1), by omega⟩ : Fin (N + (0 + 2 * M))) = ⟨N + 0 + (2 * t + 1), by omega⟩ :=
      Fin.ext (by simp)
    rw [hidx_eq, hstep]
    have hdiv : (2 * t + 1) / 2 = t := by omega
    have hmod : (2 * t + 1) % 2 ≠ 0 := by omega
    have hmk1 : mkPhase1 (2 * t + 1) =
        { lhs := mcWireAff ⟨N + 2 * t, by omega⟩
          rhs := mcWireAff ⟨M + (t + 2) % M, by have := Nat.mod_lt (t + 2) hM_pos; omega⟩ } := by
      simp only [mkPhase1, hM_pos, ↓reduceDIte, hdiv, hmod, Nat.add_sub_cancel]
    rw [hmk1, mcWireAff_sum, mcWireAff_sum]
    refine congrArg₂ (· * ·) ?_
      (mcProgram_input_wire_eq _ ⟨M + (t + 2) % M, by have := Nat.mod_lt (t + 2) hM_pos; omega⟩ x)
    have hstep0 := buildGates_wireZ2_step (MCProgram.empty (n := N)) mkPhase1 (2 * t + 1) (2 * t) (by omega) x
    have hidx0 : (⟨N + 2 * t, by omega⟩ : Fin (N + (0 + (2 * t + 1)))) = ⟨N + 0 + 2 * t, by omega⟩ :=
      Fin.ext (by simp)
    rw [hidx0, hstep0]
    have hdiv0 : (2 * t) / 2 = t := by omega
    have hmod0 : (2 * t) % 2 = 0 := by omega
    have htm : t % M = t := Nat.mod_eq_of_lt ht
    have hmk0 : mkPhase1 (2 * t) =
        { lhs := mcWireAff ⟨M + t % M, by have := Nat.mod_lt t hM_pos; omega⟩
          rhs := mcWireAff ⟨M + (t + 1) % M, by have := Nat.mod_lt (t + 1) hM_pos; omega⟩ } := by
      simp only [mkPhase1, hM_pos, ↓reduceDIte, hdiv0, hmod0]
    rw [hmk0, mcWireAff_sum, mcWireAff_sum]
    have hidx1 : (⟨M + t % M, by have := Nat.mod_lt t hM_pos; omega⟩ : Fin (N + (0 + 2 * t))) =
        ⟨M + t, by omega⟩ := Fin.ext (by simp [htm])
    rw [hidx1]
    exact congrArg₂ (· * ·) (mcProgram_input_wire_eq _ ⟨M + t, by omega⟩ x)
      (mcProgram_input_wire_eq _ ⟨M + (t + 1) % M, by have := Nat.mod_lt (t + 1) hM_pos; omega⟩ x)
  · intro u hu x
    change (buildGates P1 (n * n * n) mkPhase2).wireZ2 ⟨N + 2 * M + u, by omega⟩ x = _
    rw [buildGates_wireZ2_step P1 mkPhase2 (n * n * n) u hu x]
    simp only [mkPhase2, hn_pos, ↓reduceDIte]
    rw [mcWireAff_sum, mcWireAff_sum]
    exact congrArg₂ (· * ·)
      (mcProgram_input_wire_eq _ ⟨(u / (n * n)) % n * n + u % n, by
        have hi := Nat.mod_lt (u / (n * n)) hn_pos
        have hr := Nat.mod_lt u hn_pos
        have : (u / (n * n)) % n * n + u % n < M :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _)
            (Nat.succ_mul _ n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi))
        omega⟩ x)
      (mcProgram_input_wire_eq _ ⟨M + (u % n * n + (u / n) % n), by
        have hj := Nat.mod_lt (u / n) hn_pos
        have hr := Nat.mod_lt u hn_pos
        have : u % n * n + (u / n) % n < M :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
            (Nat.succ_mul _ n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt hr))
        omega⟩ x)

private lemma pureBSeparationCircuit_computes {n : ℕ} (hn : 2 ≤ n) :
    (pureBSeparationCircuit n).computes (f2MM n) := by
  let M : ℕ := n * n
  let N : ℕ := M + M
  let C := pureBSeparationCircuit n
  have hn_pos : 0 < n := by omega
  have hM_pos : 0 < M := Nat.mul_pos hn_pos hn_pos
  obtain ⟨_, _, hP2_wire⟩ := pureBSeparationProg_wires hn
  intro xb
  funext outIdx
  apply (show Function.Injective boolToZ2 from fun a b h => by cases a <;> cases b <;> simp_all [boolToZ2])
  let x : Fin N → ZMod 2 := fun k => boolToZ2 (xb k)
  have hxb : (fun k => z2ToBool (x k)) = xb := funext fun k => z2ToBool_boolToZ2 (xb k)
  let AB := (packMatPair n).symm x
  have hAB_pack : packMatPair n AB = x := (packMatPair n).apply_symm_apply x
  let i : Fin n := ⟨outIdx.1 / n, Nat.div_lt_of_lt_mul outIdx.isLt⟩
  let j : Fin n := ⟨outIdx.1 % n, Nat.mod_lt _ hn_pos⟩
  have hout_eq : outIdx = matIdx i j := Fin.ext (by
    have hval : (matIdx i j).1 = i.1 * n + j.1 := matRectIdx_val i j
    rw [hval]; dsimp only [i, j]; rw [mul_comm (outIdx.1 / n) n]; exact (Nat.div_add_mod outIdx.1 n).symm)
  rw [hout_eq]
  have hRHS : boolToZ2 (f2MM n xb (matIdx i j)) = (AB.1 * AB.2) i j := by
    have h1 := boolToZ2_f2MM_packMatPair AB.1 AB.2 i j
    rw [hAB_pack, hxb] at h1; exact h1
  rw [hRHS, Matrix.mul_apply]
  change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires xb)) = _
  simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2]
  have h0 : boolToZ2 (C.outputs (matIdx i j)).const = 0 := rfl
  rw [h0, zero_add]
  have hwire_xb : ∀ w : Fin (N + C.mcSize), boolToZ2 (C.program.allWires xb w) = C.program.wireZ2 w x := fun w => by
    unfold MCProgram.wireZ2; rw [hxb]
  simp_rw [hwire_xb]
  let S_out : Finset (Fin (N + C.mcSize)) :=
    Finset.univ.filter (fun w => N + 2 * M ≤ w.1 ∧ (w.1 - (N + 2 * M)) / n = (matIdx i j).1)
  have hsum_filt : ∑ w : Fin (N + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x =
      ∑ w ∈ S_out, C.program.wireZ2 w x := by
    calc ∑ w : Fin (N + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x
        = ∑ w : Fin (N + C.mcSize), if w ∈ S_out then C.program.wireZ2 w x else 0 := by
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hw : w ∈ S_out
            · have hcond : N + 2 * M ≤ w.1 ∧ (w.1 - (N + 2 * M)) / n = (matIdx i j).1 :=
                (Finset.mem_filter.mp hw).2
              simp only [hw, ↓reduceIte]
              change boolToZ2 (decide (N + 2 * M ≤ w.1 ∧ (w.1 - (N + 2 * M)) / n = (matIdx i j).1)) *
                C.program.wireZ2 w x = C.program.wireZ2 w x
              simp [hcond, boolToZ2]
            · have hcond : ¬ (N + 2 * M ≤ w.1 ∧ (w.1 - (N + 2 * M)) / n = (matIdx i j).1) := fun h =>
                hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp only [hw, ↓reduceIte]
              change boolToZ2 (decide (N + 2 * M ≤ w.1 ∧ (w.1 - (N + 2 * M)) / n = (matIdx i j).1)) *
                C.program.wireZ2 w x = 0
              simp [hcond, boolToZ2]
      _ = ∑ w ∈ S_out, C.program.wireZ2 w x := by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]; simp
  rw [hsum_filt]
  symm
  refine Finset.sum_bij (fun (r : Fin n) _ =>
      ⟨N + 2 * M + ((matIdx i j).1 * n + r.1), by
        have hlt : (matIdx i j).1 * n + r.1 < n * n * n :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _)
            (Nat.succ_mul (matIdx i j).1 n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt (matIdx i j).isLt))
        change N + 2 * M + ((matIdx i j).1 * n + r.1) < N + (2 * M + n * n * n)
        omega⟩) ?_ ?_ ?_ ?_
  · intro r _
    simp only [S_out, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by omega, ?_⟩
    rw [Nat.add_sub_cancel_left, mul_comm (matIdx i j).1 n, Nat.mul_add_div hn_pos,
      Nat.div_eq_of_lt r.isLt, add_zero]
  · intro r₁ _ r₂ _ h
    have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
  · intro w hw
    have hcond := (Finset.mem_filter.mp hw).2
    let u := w.1 - (N + 2 * M)
    refine ⟨⟨u % n, Nat.mod_lt _ hn_pos⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp only
    have hdiv : u / n = (matIdx i j).1 := hcond.2
    have hmod_add : u / n * n + u % n = u := by rw [mul_comm]; exact Nat.div_add_mod u n
    rw [← hdiv, hmod_add]; omega
  · intro r _
    let u := (matIdx i j).1 * n + r.1
    have hu : u < n * n * n :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _)
        (Nat.succ_mul (matIdx i j).1 n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt (matIdx i j).isLt))
    have hwp : C.program.wireZ2 ⟨N + 2 * M + u, by
          change N + 2 * M + u < N + (2 * M + n * n * n); omega⟩ x =
        x ⟨(u / (n * n)) % n * n + u % n, by
          have hi' := Nat.mod_lt (u / (n * n)) hn_pos
          have hr' := Nat.mod_lt u hn_pos
          have : (u / (n * n)) % n * n + u % n < M :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr' _)
              (Nat.succ_mul _ n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi'))
          omega⟩ *
        x ⟨M + (u % n * n + (u / n) % n), by
          have hj' := Nat.mod_lt (u / n) hn_pos
          have hr' := Nat.mod_lt u hn_pos
          have : u % n * n + (u / n) % n < M :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj' _)
              (Nat.succ_mul _ n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt hr'))
          omega⟩ := hP2_wire u hu x
    have hval_ij : (matIdx i j).1 = i.1 * n + j.1 := matRectIdx_val i j
    have hdivM : u / (n * n) = i.1 := by
      dsimp only [u]; rw [hval_ij]
      have heq : (i.1 * n + j.1) * n + r.1 = (n * n) * i.1 + (j.1 * n + r.1) := by ring
      have hrem : j.1 * n + r.1 < n * n :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _)
          (Nat.succ_mul j.1 n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt j.isLt))
      rw [heq, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hrem, add_zero]
    have hdivn : u / n = i.1 * n + j.1 := by
      dsimp only [u]; rw [hval_ij, mul_comm (i.1 * n + j.1) n, Nat.mul_add_div hn_pos,
        Nat.div_eq_of_lt r.isLt, add_zero]
    have hmodn : u % n = r.1 := by
      dsimp only [u]; rw [mul_comm (matIdx i j).1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hmod_i : (u / (n * n)) % n = i.1 := by rw [hdivM, Nat.mod_eq_of_lt i.isLt]
    have hmod_j : (u / n) % n = j.1 := by
      rw [hdivn, mul_comm i.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    change AB.1 i r * AB.2 r j = C.program.wireZ2 ⟨N + 2 * M + u, _⟩ x
    rw [hwp]
    have hxA : x ⟨(u / (n * n)) % n * n + u % n, by
        have hi' := Nat.mod_lt (u / (n * n)) hn_pos
        have hr' := Nat.mod_lt u hn_pos
        have : (u / (n * n)) % n * n + u % n < M :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr' _)
            (Nat.succ_mul _ n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi'))
        omega⟩ = AB.1 i r := by
      have hidx : (⟨(u / (n * n)) % n * n + u % n, by
          have hi' := Nat.mod_lt (u / (n * n)) hn_pos
          have hr' := Nat.mod_lt u hn_pos
          have : (u / (n * n)) % n * n + u % n < M :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr' _)
              (Nat.succ_mul _ n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi'))
          omega⟩ : Fin N) = Fin.castAdd M (matRectIdx i r) :=
        Fin.ext (by simp [hmod_i, hmodn, matRectIdx_val])
      rw [hidx, ← hAB_pack]
      change (if h : (Fin.castAdd M (matRectIdx i r)).1 < M then
        matRectFlattenEquivK (ZMod 2) n n AB.1 ⟨(Fin.castAdd M (matRectIdx i r)).1, h⟩ else _) = AB.1 i r
      have hlt : (Fin.castAdd M (matRectIdx i r)).1 < M := (matRectIdx i r).isLt
      simp only [hlt, ↓reduceDIte]
      exact matRectFlattenEquivK_apply AB.1 i r
    have hxB : x ⟨M + (u % n * n + (u / n) % n), by
        have hj' := Nat.mod_lt (u / n) hn_pos
        have hr' := Nat.mod_lt u hn_pos
        have : u % n * n + (u / n) % n < M :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj' _)
            (Nat.succ_mul _ n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt hr'))
        omega⟩ = AB.2 r j := by
      have hidx : (⟨M + (u % n * n + (u / n) % n), by
          have hj' := Nat.mod_lt (u / n) hn_pos
          have hr' := Nat.mod_lt u hn_pos
          have : u % n * n + (u / n) % n < M :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj' _)
              (Nat.succ_mul _ n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt hr'))
          omega⟩ : Fin N) = Fin.natAdd M (matRectIdx r j) :=
        Fin.ext (by simp [hmod_j, hmodn, matRectIdx_val])
      rw [hidx, ← hAB_pack]
      change (if h : (Fin.natAdd M (matRectIdx r j)).1 < M then _ else
        matRectFlattenEquivK (ZMod 2) n n AB.2 ⟨(Fin.natAdd M (matRectIdx r j)).1 - M, by omega⟩) = AB.2 r j
      have hge : ¬ (M + (matRectIdx r j).1 < M) := by omega
      simp only [Fin.val_natAdd, hge, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      exact matRectFlattenEquivK_apply AB.2 r j
    rw [hxA, hxB]

private lemma pureBSeparationCircuit_deg3_and_dmix {n : ℕ} (hn : 2 ≤ n) :
    IsDegLeProgram 3 (pureBSeparationCircuit n).program ∧
    d_mix (pureBSeparationCircuit n).program = 0 := by
  let M : ℕ := n * n
  let N : ℕ := M + M
  let C := pureBSeparationCircuit n
  have hn_pos : 0 < n := by omega
  have hM_pos : 0 < M := Nat.mul_pos hn_pos hn_pos
  obtain ⟨hP1_even_raw, hP1_odd_raw, hP2_wire_raw⟩ := pureBSeparationProg_wires hn
  have hP1_even : ∀ (t : ℕ) (ht : t < M) (x : Fin N → ZMod 2),
      C.program.wireZ2 ⟨N + 2 * t, by change N + 2 * t < N + (2 * M + n * n * n); omega⟩ x =
        x ⟨M + t, by omega⟩ * x ⟨M + (t + 1) % M, by have := Nat.mod_lt (t + 1) hM_pos; omega⟩ :=
    hP1_even_raw
  have hP1_odd : ∀ (t : ℕ) (ht : t < M) (x : Fin N → ZMod 2),
      C.program.wireZ2 ⟨N + (2 * t + 1), by change N + (2 * t + 1) < N + (2 * M + n * n * n); omega⟩ x =
        x ⟨M + t, by omega⟩ * x ⟨M + (t + 1) % M, by have := Nat.mod_lt (t + 1) hM_pos; omega⟩ *
        x ⟨M + (t + 2) % M, by have := Nat.mod_lt (t + 2) hM_pos; omega⟩ :=
    hP1_odd_raw
  have hP2_wire : ∀ (u : ℕ) (hu : u < n * n * n) (x : Fin N → ZMod 2),
      C.program.wireZ2 ⟨N + 2 * M + u, by change N + 2 * M + u < N + (2 * M + n * n * n); omega⟩ x =
        x ⟨(u / (n * n)) % n * n + u % n, by
          have hi' := Nat.mod_lt (u / (n * n)) hn_pos
          have hr' := Nat.mod_lt u hn_pos
          have : (u / (n * n)) % n * n + u % n < M :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr' _)
              (Nat.succ_mul _ n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi'))
          omega⟩ *
        x ⟨M + (u % n * n + (u / n) % n), by
          have hj' := Nat.mod_lt (u / n) hn_pos
          have hr' := Nat.mod_lt u hn_pos
          have : u % n * n + (u / n) % n < M :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj' _)
              (Nat.succ_mul _ n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt hr'))
          omega⟩ :=
    hP2_wire_raw
  have hcoord1 : ∀ k : Fin N, IsDegLe 1 (fun x : Fin N → ZMod 2 => x k) := fun k =>
    isDegLe_linear 1 (le_refl 1) (coordLin k)
  have hcoordB : ∀ (k : Fin M), IsPureB (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2))
      (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => x.1 ⟨M + k.1, by omega⟩) := fun k => by
    refine ⟨fun B => matRectFlattenEquivK (ZMod 2) n n B k, fun x => ?_⟩
    have hpack := (packMatPair n).apply_symm_apply x.1
    have h1 := congrFun hpack ⟨M + k.1, by omega⟩
    have hge : ¬ (M + k.1 < M) := by omega
    change x.1 ⟨M + k.1, by omega⟩ = matRectFlattenEquivK (ZMod 2) n n ((packMatPair n).symm x.1).2 k
    rw [← h1]
    change (if h : M + k.1 < M then _ else
      matRectFlattenEquivK (ZMod 2) n n ((packMatPair n).symm x.1).2 ⟨M + k.1 - M, by omega⟩) = _
    simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  have hdeg3 : IsDegLeProgram 3 C.program := by
    intro w
    by_cases hwN : w.1 < N
    · have hfn : C.program.wireZ2 w = fun x => x ⟨w.1, hwN⟩ := funext fun x =>
        mcProgram_input_wire_eq C.program ⟨w.1, hwN⟩ x
      rw [hfn]; exact isDegLe_mono (by omega) (hcoord1 ⟨w.1, hwN⟩)
    · by_cases hwP1 : w.1 < N + 2 * M
      · let s := w.1 - N
        let t := s / 2
        have ht : t < M := by omega
        by_cases hev : s % 2 = 0
        · have hw_eq : w = ⟨N + 2 * t, by omega⟩ := Fin.ext (by dsimp only [s, t]; omega)
          rw [hw_eq, funext (hP1_even t ht)]
          exact isDegLe_mono (by omega) (isDegLe_mul (hcoord1 _) (hcoord1 _))
        · have hw_eq : w = ⟨N + (2 * t + 1), by omega⟩ := Fin.ext (by dsimp only [s, t]; omega)
          rw [hw_eq, funext (hP1_odd t ht)]
          exact isDegLe_mul (isDegLe_mul (hcoord1 _) (hcoord1 _)) (hcoord1 _)
      · let u := w.1 - (N + 2 * M)
        have hu : u < n * n * n := by
          have := w.isLt; change w.1 < N + (2 * M + n * n * n) at this; omega
        have hw_eq : w = ⟨N + 2 * M + u, by omega⟩ := Fin.ext (by dsimp only [u]; omega)
        rw [hw_eq, funext (hP2_wire u hu)]
        exact isDegLe_mono (by omega) (isDegLe_mul (hcoord1 _) (hcoord1 _))
  have hdmix0 : d_mix C.program = 0 := by
    have hB0 : mixedCubicSpanDimB C.program = 0 := by
      unfold mixedCubicSpanDimB mixedCubicSpanDimOnB
      have hspan_bot : Submodule.span (ZMod 2)
          (Set.range fun i : Fin (N + C.mcSize) =>
            Submodule.Quotient.mk (p := deg2PureBSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)))
              (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => C.program.wireZ2 i x.1)) = ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro _ ⟨w, rfl⟩
        rw [Submodule.Quotient.mk_eq_zero]
        by_cases hwN : w.1 < N
        · refine Submodule.mem_sup_left ?_
          have hfn : (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => C.program.wireZ2 w x.1) =
              fun x => x.1 ⟨w.1, hwN⟩ := funext fun x => mcProgram_input_wire_eq C.program ⟨w.1, hwN⟩ x.1
          rw [hfn]
          exact isDegLe_comp_linear (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)).subtype
            (isDegLe_mono (by omega) (hcoord1 ⟨w.1, hwN⟩))
        · by_cases hwP1 : w.1 < N + 2 * M
          · refine Submodule.mem_sup_right ?_
            let s := w.1 - N
            let t := s / 2
            have ht : t < M := by omega
            by_cases hev : s % 2 = 0
            · have hw_eq : w = ⟨N + 2 * t, by omega⟩ := Fin.ext (by dsimp only [s, t]; omega)
              rw [hw_eq]
              obtain ⟨h1, hh1⟩ := hcoordB ⟨t, ht⟩
              obtain ⟨h2, hh2⟩ := hcoordB ⟨(t + 1) % M, Nat.mod_lt _ hM_pos⟩
              exact ⟨fun B => h1 B * h2 B, fun x => by
                dsimp only; rw [hP1_even t ht x.1]
                exact congrArg₂ (· * ·) (hh1 x) (hh2 x)⟩
            · have hw_eq : w = ⟨N + (2 * t + 1), by omega⟩ := Fin.ext (by dsimp only [s, t]; omega)
              rw [hw_eq]
              obtain ⟨h1, hh1⟩ := hcoordB ⟨t, ht⟩
              obtain ⟨h2, hh2⟩ := hcoordB ⟨(t + 1) % M, Nat.mod_lt _ hM_pos⟩
              obtain ⟨h3, hh3⟩ := hcoordB ⟨(t + 2) % M, Nat.mod_lt _ hM_pos⟩
              exact ⟨fun B => h1 B * h2 B * h3 B, fun x => by
                dsimp only; rw [hP1_odd t ht x.1]
                exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (hh1 x) (hh2 x)) (hh3 x)⟩
          · refine Submodule.mem_sup_left ?_
            let u := w.1 - (N + 2 * M)
            have hu : u < n * n * n := by
              have := w.isLt; change w.1 < N + (2 * M + n * n * n) at this; omega
            have hw_eq : w = ⟨N + 2 * M + u, by omega⟩ := Fin.ext (by dsimp only [u]; omega)
            rw [hw_eq]
            refine isDegLe_comp_linear (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)).subtype ?_
            rw [funext (hP2_wire u hu)]
            exact isDegLe_mul (hcoord1 _) (hcoord1 _)
      rw [hspan_bot, finrank_bot]
    unfold d_mix; rw [hB0]; simp
  exact ⟨hdeg3, hdmix0⟩

private lemma pureBSeparationCircuit_cubicSpanDim_ge {n : ℕ} (hn : 2 ≤ n) :
    n * n ≤ cubicSpanDim (pureBSeparationCircuit n).program := by
  let M : ℕ := n * n
  let N : ℕ := M + M
  let C := pureBSeparationCircuit n
  have hM_ge4 : 4 ≤ M := Nat.mul_le_mul hn hn
  have hM_pos : 0 < M := by omega
  obtain ⟨_, hP1_odd, _⟩ := pureBSeparationProg_wires hn
  let T_top : Submodule (ZMod 2) (Fin N → ZMod 2) := ⊤
  let S := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (N + C.mcSize) =>
      Submodule.Quotient.mk (p := degLeSubmodule T_top 2) (fun x : T_top => C.program.wireZ2 i x.1))
  let idx0 : Fin M → Fin N := fun t => ⟨M + t.1, by omega⟩
  let idx1 : Fin M → Fin N := fun t => ⟨M + (t.1 + 1) % M, by have := Nat.mod_lt (t.1 + 1) hM_pos; omega⟩
  let idx2 : Fin M → Fin N := fun t => ⟨M + (t.1 + 2) % M, by have := Nat.mod_lt (t.1 + 2) hM_pos; omega⟩
  let dirs : Fin M → Fin 3 → T_top := fun t =>
    ![⟨Pi.single (idx0 t) 1, trivial⟩, ⟨Pi.single (idx1 t) 1, trivial⟩, ⟨Pi.single (idx2 t) 1, trivial⟩]
  let evalD : (T_top → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2) :=
    { toFun := fun f t => f2DerivIter (dirs t) f 0
      map_add' := fun f g => funext fun t => by rw [f2DerivIter_add]; rfl
      map_smul' := fun c f => funext fun t => by
        change f2DerivIter (dirs t) (fun x => c * f x) 0 = c * f2DerivIter (dirs t) f 0
        rw [f2DerivIter_smul] }
  have hker_le : degLeSubmodule T_top 2 ≤ LinearMap.ker evalD := fun f hf =>
    funext fun t => hf (dirs t) 0
  let evalQ : ((T_top → ZMod 2) ⧸ degLeSubmodule T_top 2) →ₗ[ZMod 2] (Fin M → ZMod 2) :=
    Submodule.liftQ (degLeSubmodule T_top 2) evalD hker_le
  let φ : S →ₗ[ZMod 2] (Fin M → ZMod 2) := evalQ.comp S.subtype
  have hhit : ∀ s : Fin M,
      evalQ (Submodule.Quotient.mk (p := degLeSubmodule T_top 2)
        (fun x : T_top => C.program.wireZ2 ⟨N + (2 * s.1 + 1), by change N + (2 * s.1 + 1) < N + (2 * M + n * n * n); omega⟩ x.1)) =
      Pi.single s 1 := by
    intro s
    funext t
    change f2DerivIter (dirs t) (fun x : T_top => C.program.wireZ2 ⟨N + (2 * s.1 + 1), _⟩ x.1) 0 =
      (Pi.single s (1 : ZMod 2) : Fin M → ZMod 2) t
    have hfn : (fun x : T_top => C.program.wireZ2 ⟨N + (2 * s.1 + 1), by change N + (2 * s.1 + 1) < N + (2 * M + n * n * n); omega⟩ x.1) =
        fun x : T_top => (fun z : Fin N → ZMod 2 => z (idx0 s) * z (idx1 s) * z (idx2 s)) (T_top.subtype x) :=
      funext fun x => hP1_odd s.1 s.isLt x.1
    have hcomp_lin := f2DerivIter_comp_linear T_top.subtype (dirs t)
      (fun z : Fin N → ZMod 2 => z (idx0 s) * z (idx1 s) * z (idx2 s)) 0
    rw [hfn, hcomp_lin]
    have hdirs_val : (fun i : Fin 3 => T_top.subtype (dirs t i)) =
        ![Pi.single (idx0 t) (1 : ZMod 2), Pi.single (idx1 t) (1 : ZMod 2), Pi.single (idx2 t) (1 : ZMod 2)] := by
      funext i; fin_cases i <;> rfl
    rw [hdirs_val]
    have h01 : idx0 t ≠ idx1 t := fun h => by
      have hv : t.1 = (t.1 + 1) % M := by have := congrArg Fin.val h; dsimp only [idx0, idx1] at this; omega
      by_cases hlt : t.1 + 1 < M
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have heq : t.1 + 1 = M := by omega
        rw [heq, Nat.mod_self] at hv; omega
    have h02 : idx0 t ≠ idx2 t := fun h => by
      have hv : t.1 = (t.1 + 2) % M := by have := congrArg Fin.val h; dsimp only [idx0, idx2] at this; omega
      by_cases hlt : t.1 + 2 < M
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hsub : (t.1 + 2) % M = t.1 + 2 - M := by
          have h1 : t.1 + 2 - M < M := by omega
          have h2 : t.1 + 2 = M + (t.1 + 2 - M) := by omega
          calc (t.1 + 2) % M = (M + (t.1 + 2 - M)) % M := congrArg (· % M) h2
            _ = (t.1 + 2 - M) % M := Nat.add_mod_left _ _
            _ = t.1 + 2 - M := Nat.mod_eq_of_lt h1
        rw [hsub] at hv; omega
    have h12 : idx1 t ≠ idx2 t := fun h => by
      have hv : (t.1 + 1) % M = (t.1 + 2) % M := by have := congrArg Fin.val h; dsimp only [idx1, idx2] at this; omega
      by_cases hlt1 : t.1 + 1 < M
      · rw [Nat.mod_eq_of_lt hlt1] at hv
        by_cases hlt2 : t.1 + 2 < M
        · rw [Nat.mod_eq_of_lt hlt2] at hv; omega
        · have heq : t.1 + 2 = M := by omega
          rw [heq, Nat.mod_self] at hv; omega
      · have heq : t.1 + 1 = M := by omega
        rw [heq, Nat.mod_self] at hv
        have heq2 : t.1 + 2 = M + 1 := by omega
        rw [heq2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < M)] at hv; omega
    have hzero : T_top.subtype 0 = (0 : Fin N → ZMod 2) := rfl
    rw [hzero, f2DerivIter_triple_monomial (idx0 s) (idx1 s) (idx2 s) (idx0 t) (idx1 t) (idx2 t) h01 h02 h12]
    have hiff : ((idx0 s = idx0 t ∨ idx0 s = idx1 t ∨ idx0 s = idx2 t) ∧
        (idx1 s = idx0 t ∨ idx1 s = idx1 t ∨ idx1 s = idx2 t) ∧
        (idx2 s = idx0 t ∨ idx2 s = idx1 t ∨ idx2 s = idx2 t) ∧
        idx0 s ≠ idx1 s ∧ idx0 s ≠ idx2 s ∧ idx1 s ≠ idx2 s) ↔ t = s := by
      constructor
      · rintro ⟨hA, hB, hC, _, _, _⟩
        have hfin_val : ∀ {a b : Fin N}, a = b → a.1 = b.1 := fun h => congrArg Fin.val h
        have hs0 : s.1 = t.1 ∨ s.1 = (t.1 + 1) % M ∨ s.1 = (t.1 + 2) % M := by
          rcases hA with h | h | h
          · left; have := hfin_val h; dsimp only [idx0] at this; omega
          · right; left; have := hfin_val h; dsimp only [idx0, idx1] at this; omega
          · right; right; have := hfin_val h; dsimp only [idx0, idx2] at this; omega
        have hs1 : (s.1 + 1) % M = t.1 ∨ (s.1 + 1) % M = (t.1 + 1) % M ∨ (s.1 + 1) % M = (t.1 + 2) % M := by
          rcases hB with h | h | h
          · left; have := hfin_val h; dsimp only [idx1, idx0] at this; omega
          · right; left; have := hfin_val h; dsimp only [idx1] at this; omega
          · right; right; have := hfin_val h; dsimp only [idx1, idx2] at this; omega
        have hs2 : (s.1 + 2) % M = t.1 ∨ (s.1 + 2) % M = (t.1 + 1) % M ∨ (s.1 + 2) % M = (t.1 + 2) % M := by
          rcases hC with h | h | h
          · left; have := hfin_val h; dsimp only [idx2, idx0] at this; omega
          · right; left; have := hfin_val h; dsimp only [idx2, idx1] at this; omega
          · right; right; have := hfin_val h; dsimp only [idx2] at this; omega
        have hmod3_ne : ∀ k : ℕ, k < 3 → (t.1 + 3) % M ≠ (t.1 + k) % M := fun k hk h => by
          have hmod_le : ∀ a : ℕ, a < 2 * M → a % M = if a < M then a else a - M := fun a ha => by
            by_cases hlt : a < M
            · simp [hlt, Nat.mod_eq_of_lt hlt]
            · simp only [hlt, ↓reduceIte]
              have h1 : a = M + (a - M) := by omega
              calc a % M = (M + (a - M)) % M := congrArg (· % M) h1
                _ = (a - M) % M := Nat.add_mod_left M (a - M)
                _ = a - M := Nat.mod_eq_of_lt (by omega)
          rw [hmod_le (t.1 + 3) (by omega), hmod_le (t.1 + k) (by omega)] at h
          split_ifs at h <;> omega
        rcases hs0 with h0 | h1 | h2
        · exact Fin.ext h0.symm
        · exfalso
          have h3 : (s.1 + 2) % M = (t.1 + 3) % M := by
            rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h3] at hs2
          rcases hs2 with hc | hc | hc
          · exact hmod3_ne 0 (by omega) (by simpa [Nat.mod_eq_of_lt t.isLt] using hc)
          · exact hmod3_ne 1 (by omega) hc
          · exact hmod3_ne 2 (by omega) hc
        · exfalso
          have h3 : (s.1 + 1) % M = (t.1 + 3) % M := by
            rw [h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h3] at hs1
          rcases hs1 with hc | hc | hc
          · exact hmod3_ne 0 (by omega) (by simpa [Nat.mod_eq_of_lt t.isLt] using hc)
          · exact hmod3_ne 1 (by omega) hc
          · exact hmod3_ne 2 (by omega) hc
      · rintro rfl
        exact ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), h01, h02, h12⟩
    simp only [hiff, Pi.single_apply]
  have hsurj : Function.Surjective φ := fun v => by
    let u : S := ∑ s : Fin M, v s •
      ⟨Submodule.Quotient.mk (p := degLeSubmodule T_top 2)
        (fun x : T_top => C.program.wireZ2 ⟨N + (2 * s.1 + 1), by change N + (2 * s.1 + 1) < N + (2 * M + n * n * n); omega⟩ x.1),
       Submodule.subset_span ⟨⟨N + (2 * s.1 + 1), by change N + (2 * s.1 + 1) < N + (2 * M + n * n * n); omega⟩, rfl⟩⟩
    refine ⟨u, ?_⟩
    rw [map_sum]
    funext t
    rw [Finset.sum_apply]
    have hterm : ∀ s : Fin M,
        φ (v s • ⟨Submodule.Quotient.mk (p := degLeSubmodule T_top 2)
          (fun x : T_top => C.program.wireZ2 ⟨N + (2 * s.1 + 1), by change N + (2 * s.1 + 1) < N + (2 * M + n * n * n); omega⟩ x.1),
          Submodule.subset_span ⟨⟨N + (2 * s.1 + 1), by change N + (2 * s.1 + 1) < N + (2 * M + n * n * n); omega⟩, rfl⟩⟩) t =
        if t = s then v s else 0 := fun s => by
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      change v s * evalQ (Submodule.Quotient.mk (p := degLeSubmodule T_top 2)
        (fun x : T_top => C.program.wireZ2 ⟨N + (2 * s.1 + 1), _⟩ x.1)) t = _
      rw [hhit s, Pi.single_apply]; split_ifs <;> simp
    simp_rw [hterm]; simp
  have hfin_le : finrank (ZMod 2) (Fin M → ZMod 2) ≤ finrank (ZMod 2) S := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h1
    omega
  rw [Module.finrank_fin_fun] at hfin_le
  exact hfin_le

/-- **`[FRONT A SEPARATION COROLLARY — SHATTERING cubicSpanDim ≥ n² AT ZERO CUT LOSS]`:**
For EVERY `n ≥ 2`, `pureBSeparationCircuit n` is an explicit degree-3 circuit computing `f2MM n`
(whose `n²` pure-`B` cubic preprocessing wires are unused by the outputs, demonstrating that
`cubicSpanDim` is fooled by dead/pure-side cubic preprocessing whereas `d_mix` ignores it) such that:
1. `cubicSpanDim ≥ n * n` (so Track 23's extraction size `n - Nat.sqrt (cubicSpanDim)` collapses to **`0`**!),
2. `d_mix = 0` (so Track 30's extraction size `n - Nat.sqrt (d_mix)` retains the **FULL `n`** with ZERO cut loss!), and
3. `f2MMTensorRank n ≤ 3150 * (pureBSeparationCircuit n).mcSize`! -/
theorem track30_pureB_separation_exceeds_nsq {n : ℕ} (hn : 2 ≤ n) :
    (pureBSeparationCircuit n).computes (f2MM n) ∧
    IsDegLeProgram 3 (pureBSeparationCircuit n).program ∧
    n * n ≤ cubicSpanDim (pureBSeparationCircuit n).program ∧
    n - Nat.sqrt (cubicSpanDim (pureBSeparationCircuit n).program) = 0 ∧
    d_mix (pureBSeparationCircuit n).program = 0 ∧
    f2MMTensorRank n ≤ 3150 * (pureBSeparationCircuit n).mcSize := by
  have hcomp := pureBSeparationCircuit_computes hn
  obtain ⟨hdeg3, hdmix0⟩ := pureBSeparationCircuit_deg3_and_dmix hn
  have hcubic_ge := pureBSeparationCircuit_cubicSpanDim_ge hn
  have hcollapse : n - Nat.sqrt (cubicSpanDim (pureBSeparationCircuit n).program) = 0 := by
    have hle : n ≤ Nat.sqrt (cubicSpanDim (pureBSeparationCircuit n).program) := by
      calc n = Nat.sqrt (n * n) := (Nat.sqrt_eq n).symm
        _ ≤ Nat.sqrt (cubicSpanDim (pureBSeparationCircuit n).program) := Nat.sqrt_le_sqrt hcubic_ge
    omega
  have htr : f2MMTensorRank n ≤ 3150 * (pureBSeparationCircuit n).mcSize := by
    have h := track30_deg3_mc_f2mm_d_mix (pureBSeparationCircuit n) hcomp hdeg3
    rw [hdmix0, Nat.sqrt_zero, Nat.sub_zero] at h
    exact h
  exact ⟨hcomp, hdeg3, hcubic_ge, hcollapse, hdmix0, htr⟩

end FrontADMix

/-! ## Section 3: Front A Exact Rim Walls (`Wall 30A`, `Wall 30B`, `Wall 30C`) -/

section FrontARimWalls

open Module

/-- **Universal Matrix-Factorization Separable-Rank Lower Bound:**
If `M : α → β → ZMod 2` has a separable decomposition of length `R`, and there exist `k`
points `xs : Fin k → α`, `ys : Fin k → β`, and a right-inverse matrix `N : Matrix (Fin k) (Fin k) (ZMod 2)`
such that `(Matrix.of fun i j => M (xs i) (ys j)) * N = 1`, then `k ≤ R`! -/
lemma separable_rank_ge_of_invertible_submatrix {α β : Type*} {R k : ℕ}
    {M : α → β → ZMod 2} {G : Fin R → α → ZMod 2} {H : Fin R → β → ZMod 2}
    (hGH : ∀ x y, M x y = ∑ r : Fin R, G r x * H r y)
    (xs : Fin k → α) (ys : Fin k → β)
    (N : Matrix (Fin k) (Fin k) (ZMod 2))
    (hinv : (Matrix.of fun i j => M (xs i) (ys j)) * N = 1) :
    k ≤ R := by
  let A : Matrix (Fin k) (Fin R) (ZMod 2) := Matrix.of fun i r => G r (xs i)
  let B : Matrix (Fin R) (Fin k) (ZMod 2) := Matrix.of fun r j => H r (ys j)
  have hAB : A * B = Matrix.of fun i j => M (xs i) (ys j) := by
    ext i j; rw [Matrix.mul_apply]; exact (hGH (xs i) (ys j)).symm
  have hright : A * (B * N) = 1 := by rw [← Matrix.mul_assoc, hAB, hinv]
  have hsurj : Function.Surjective (Matrix.toLin' A) := fun v => by
    refine ⟨Matrix.toLin' (B * N) v, ?_⟩
    have hcomp := LinearMap.congr_fun (Matrix.toLin'_mul A (B * N)) v
    change Matrix.toLin' (A * (B * N)) v = Matrix.toLin' A (Matrix.toLin' (B * N) v) at hcomp
    rw [← hcomp, hright, Matrix.toLin'_one]; rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
  omega

/-- Special case: an explicit `k × k` identity submatrix forces separable rank `≥ k`. -/
lemma separable_rank_ge_of_identity_submatrix {α β : Type*} {R k : ℕ}
    {M : α → β → ZMod 2} {G : Fin R → α → ZMod 2} {H : Fin R → β → ZMod 2}
    (hGH : ∀ x y, M x y = ∑ r : Fin R, G r x * H r y)
    (xs : Fin k → α) (ys : Fin k → β)
    (hid : ∀ i j : Fin k, M (xs i) (ys j) = if i = j then 1 else 0) :
    k ≤ R := by
  refine separable_rank_ge_of_invertible_submatrix hGH xs ys 1 ?_
  rw [Matrix.mul_one]
  ext i j; simp [Matrix.one_apply, hid i j]

/-- Bit-unpacking helper `Nat → (Fin d → ZMod 2)` for compact finite witnesses. -/
def natBits (d : ℕ) (m : ℕ) : Fin d → ZMod 2 := fun i =>
  if (m / 2 ^ i.1) % 2 = 1 then 1 else 0

/-- **`[WALL 30A (Part 1) — COUPLING ASYMMETRY Λ ≠ 0 ON PURE-A CUBIC]`:**
At `n_A = n_B = 4` with `Λ = I`, the quarter-weight pure-`A` `(3, 0)` cubic
`f_A(a, b) = a₀ (a₁ a₂ + a₂ a₃)` has `wt = 32 ≤ 64 = 2^8 / 4`, yet its cross-polar form on
`((a, 0), (b, b))` has `𝔽₂` separable rank `≥ 6` (strictly `> 2`, failing Coset Dickson on the
wrong side of the coupling!). -/
theorem wall30A_coupling_asymmetry_pureA :
    let fA : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) → ZMod 2 :=
      fun p => p.1 0 * (p.1 1 * p.1 2 + p.1 2 * p.1 3)
    4 * wtZ2 fA ≤ Fintype.card ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) ∧
    ∀ {R : ℕ} (G H : Fin R → (Fin 4 → ZMod 2) → ZMod 2),
      (∀ a b, polarForm fA (a, 0) (b, b) = ∑ r : Fin R, G r a * H r b) → 6 ≤ R := by
  intro fA
  constructor
  · -- `fA` depends only on `a ∈ Fin 4 → ZMod 2`, and `fA(a, b) = 1` iff `a₀ = 1, a₂ = 1, a₁ + a₃ = 1` (2 of 16 `a`s -> 32/256)
    have hcard_prod : Fintype.card ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) = 256 := by
      rw [Fintype.card_prod, card_fin_fun_zmod2]; norm_num
    rw [hcard_prod]
    -- Count `wtZ2 fA` via exact fiber over `a`!
    have hwt : wtZ2 fA = 32 := by
      unfold wtZ2
      have hfilt : (Finset.univ.filter fun p : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) => fA p = 1) =
          (Finset.univ.filter fun a : Fin 4 → ZMod 2 => a 0 * (a 1 * a 2 + a 2 * a 3) = 1) ×ˢ
          (Finset.univ : Finset (Fin 4 → ZMod 2)) := by
        ext p; simp [fA]
      rw [hfilt, Finset.card_product, Finset.card_univ, card_fin_fun_zmod2]
      have ha : (Finset.univ.filter fun a : Fin 4 → ZMod 2 => a 0 * (a 1 * a 2 + a 2 * a 3) = 1).card = 2 := by
        let s : Finset (Fin 4 → ZMod 2) := {![1, 1, 1, 0], ![1, 0, 1, 1]}
        have heq : (Finset.univ.filter fun a : Fin 4 → ZMod 2 => a 0 * (a 1 * a 2 + a 2 * a 3) = 1) = s := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro h
            have h0 : a 0 = 1 := by
              rcases zmod2_eq_zero_or_one (a 0) with h0 | h0
              · rw [h0, zero_mul] at h; exact absurd h (by decide)
              · exact h0
            have h2 : a 2 = 1 := by
              rcases zmod2_eq_zero_or_one (a 2) with h2 | h2
              · simp [h2] at h
              · exact h2
            rw [h0, h2] at h
            rcases zmod2_eq_zero_or_one (a 1) with h1 | h1 <;>
              rcases zmod2_eq_zero_or_one (a 3) with h3 | h3
            · simp [h1, h3] at h
            · right; funext i; fin_cases i <;> simp [h0, h1, h2, h3]
            · left; funext i; fin_cases i <;> simp [h0, h1, h2, h3]
            · simp [h1, h3, zmod2_add_self] at h
          · rintro (rfl | rfl) <;> decide
        rw [heq, Finset.card_pair]
        intro h
        have := congrFun h 1
        exact absurd this (by decide)
      rw [ha]; norm_num
    omega
  · intro R G H hGH
    let xs : Fin 6 → (Fin 4 → ZMod 2) := ![natBits 4 1, natBits 4 2, natBits 4 3, natBits 4 4, natBits 4 5, natBits 4 6]
    let ys : Fin 6 → (Fin 4 → ZMod 2) := ![natBits 4 6, natBits 4 5, natBits 4 4, natBits 4 3, natBits 4 2, natBits 4 1]
    refine separable_rank_ge_of_identity_submatrix hGH xs ys fun i j => ?_
    fin_cases i <;> fin_cases j <;> decide

/-- **`[WALL 30A (Part 2) — COUPLING ASYMMETRY Λ ≠ 0 ON SINGLE q(A)·ℓ(B) GATE]`:**
At `n_A = n_B = 4` with `Λ = I`, the quarter-weight single `q(A)·ℓ(B)` gate
`f_{qℓ}(a, b) = (a₀ a₁ + a₂ a₃) b₀` has `wt = 48 ≤ 64 = 2^8 / 4`, yet its cross-polar form on
`((a, 0), (b, b))` has `𝔽₂` separable rank `≥ 4` (`> 2`!). -/
theorem wall30A_coupling_asymmetry_quadA_linB :
    let fql : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) → ZMod 2 :=
      fun p => (p.1 0 * p.1 1 + p.1 2 * p.1 3) * p.2 0
    4 * wtZ2 fql ≤ Fintype.card ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) ∧
    ∀ {R : ℕ} (G H : Fin R → (Fin 4 → ZMod 2) → ZMod 2),
      (∀ a b, polarForm fql (a, 0) (b, b) = ∑ r : Fin R, G r a * H r b) → 4 ≤ R := by
  intro fql
  constructor
  · have hcard_prod : Fintype.card ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) = 256 := by
      rw [Fintype.card_prod, card_fin_fun_zmod2]; norm_num
    rw [hcard_prod]
    have hwt : wtZ2 fql = 48 := by
      unfold wtZ2
      have hfilt : (Finset.univ.filter fun p : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) => fql p = 1) =
          (Finset.univ.filter fun a : Fin 4 → ZMod 2 => a 0 * a 1 + a 2 * a 3 = 1) ×ˢ
          (Finset.univ.filter fun b : Fin 4 → ZMod 2 => b 0 = 1) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, fql]
        rcases zmod2_eq_zero_or_one (p.1 0 * p.1 1 + p.1 2 * p.1 3) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (p.2 0) with h2 | h2 <;> simp [h1, h2]
      rw [hfilt, Finset.card_product]
      have ha : (Finset.univ.filter fun a : Fin 4 → ZMod 2 => a 0 * a 1 + a 2 * a 3 = 1).card = 6 := by
        -- Count via `walshZ2` of `a 0 * a 1 + a 2 * a 3` = `4` -> `wt = (16 - 4)/2 = 6`!
        let q : (Fin 4 → ZMod 2) → ZMod 2 := fun a => a 0 * a 1 + a 2 * a 3
        have hw : walshZ2 q = 4 := by
          let e : (Fin 4 → ZMod 2) ≃ (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) :=
            { toFun := fun a => ((a 0, a 1), (a 2, a 3))
              invFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
              left_inv := fun a => by funext i; fin_cases i <;> rfl
              right_inv := fun p => by rfl }
          unfold walshZ2
          rw [← Equiv.sum_comp e.symm]
          decide
        have hweq := walshZ2_eq_card_sub_two_wt q
        rw [card_fin_fun_zmod2, hw] at hweq
        have hq : wtZ2 q = (Finset.univ.filter fun a : Fin 4 → ZMod 2 => a 0 * a 1 + a 2 * a 3 = 1).card := rfl
        omega
      have hb : (Finset.univ.filter fun b : Fin 4 → ZMod 2 => b 0 = 1).card = 8 := by
        let e : { b : Fin 4 → ZMod 2 // b 0 = 1 } ≃ (Fin 3 → ZMod 2) :=
          { toFun := fun b i => b.1 i.succ
            invFun := fun v => ⟨Fin.cons 1 v, rfl⟩
            left_inv := fun b => Subtype.ext (by funext i; cases i using Fin.cases with | zero => exact b.2.symm | succ j => rfl)
            right_inv := fun v => by funext i; rfl }
        have hsub : (Finset.univ.filter fun b : Fin 4 → ZMod 2 => b 0 = 1).card =
            Fintype.card { b : Fin 4 → ZMod 2 // b 0 = 1 } :=
          (Fintype.card_of_subtype (Finset.univ.filter fun b : Fin 4 → ZMod 2 => b 0 = 1) (by simp)).symm
        rw [hsub, Fintype.card_congr e, card_fin_fun_zmod2]
        norm_num
      rw [ha, hb]
    omega
  · intro R G H hGH
    let xs : Fin 4 → (Fin 4 → ZMod 2) := ![natBits 4 1, natBits 4 2, natBits 4 4, natBits 4 8]
    let ys : Fin 4 → (Fin 4 → ZMod 2) := ![natBits 4 1, natBits 4 3, natBits 4 5, natBits 4 9]
    let N : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
      !![1, 1, 1, 1; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
    refine separable_rank_ge_of_invertible_submatrix hGH xs ys N ?_
    ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Exact Hamming weight of the inner product `⟨a, b⟩` on `𝔽₂^k × 𝔽₂^k`: `2 * wt = 2^(2k) - 2^k`. -/
lemma two_mul_wtZ2_dotProduct (k : ℕ) :
    2 * wtZ2 (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => dotProduct p.1 p.2) + 2 ^ k = 2 ^ (2 * k) := by
  have hw : walshZ2 (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => dotProduct p.1 p.2) = (2 ^ k : ℤ) := by
    unfold walshZ2
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin k → ZMod 2, ∑ b : Fin k → ZMod 2, z2Sign (dotProduct a b) =
        if a = 0 then (2 ^ k : ℤ) else 0 := fun a => by
      have h := sum_z2Sign_dotProduct a
      simpa only [dotProduct_comm] using h
    simp_rw [hinner]; simp
  have hweq := walshZ2_eq_card_sub_two_wt (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => dotProduct p.1 p.2)
  have hcard : Fintype.card ((Fin k → ZMod 2) × (Fin k → ZMod 2)) = 2 ^ (2 * k) := by
    rw [Fintype.card_prod, card_fin_fun_zmod2, ← pow_add, two_mul]
  rw [hw, hcard] at hweq
  have hZ : (2 * (wtZ2 (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => dotProduct p.1 p.2) : ℤ) + (2 ^ k : ℤ)) =
      (2 ^ (2 * k) : ℤ) := by push_cast at hweq ⊢; omega
  exact_mod_cast hZ

/-- Linear-algebra helper: any `m` linearly independent vectors `v : Fin m → (Fin k → 𝔽₂)` possess
dual biorthogonal vectors `w : Fin m → (Fin k → 𝔽₂)` with `dotProduct (v i) (w j) = if i = j then 1 else 0`. -/
lemma exists_dual_dotProduct_of_linearIndependent {m k : ℕ}
    (v : Fin m → (Fin k → ZMod 2)) (hv : LinearIndependent (ZMod 2) v) :
    ∃ w : Fin m → (Fin k → ZMod 2),
      ∀ i j : Fin m, dotProduct (v i) (w j) = if i = j then 1 else 0 := by
  let S : Submodule (ZMod 2) (Fin k → ZMod 2) := Submodule.span (ZMod 2) (Set.range v)
  let bS : Module.Basis (Fin m) (ZMod 2) S := Module.Basis.span hv
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
  let proj : (Fin k → ZMod 2) →ₗ[ZMod 2] S := Submodule.projectionOnto S C hC
  let w : Fin m → (Fin k → ZMod 2) := fun j t => bS.coord j (proj (Pi.single t 1))
  refine ⟨w, fun i j => ?_⟩
  have hdot : ∀ u : Fin k → ZMod 2, dotProduct u (w j) = bS.coord j (proj u) := fun u => by
    have hu : u = ∑ t : Fin k, u t • Pi.single t (1 : ZMod 2) := by
      ext t'; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hu, map_sum, map_sum]
    simp only [dotProduct, w, map_smul, smul_eq_mul]
  rw [hdot (v i)]
  have hvi_S : v i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have hproj_vi : proj (v i) = ⟨v i, hvi_S⟩ := Submodule.projectionOnto_apply_left hC ⟨v i, hvi_S⟩
  rw [hproj_vi]
  have hb_eq : (⟨v i, hvi_S⟩ : S) = bS i := (Module.Basis.span_apply hv i).symm
  rw [hb_eq, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- **`[WALL 30B — PRODUCT-SUBSPACE WALL (Λ = 0)]`:**
For EVERY `k : ℕ`, the quarter-weight cubic `g_k(a, b) = (a₀ + b₀) · ∑_{i=1}^k a_i b_i` on
`𝔽₂^{k+1} × 𝔽₂^{k+1}` satisfies:
1. Quarter-weight: `4 * wtZ2 g_k ≤ Fintype.card`,
2. Collapses to `0` on the SINGLE coupled hyperplane `a₀ + b₀ = 0`,
3. Under EVERY single UNCOUPLED hyperplane cut (`L_A(a) = 0` OR `L_B(b) = 0`), the uncoupled
   cross-polar form `polarForm g_k (a, 0) (0, b)` STILL has separable rank `≥ k - 1`! -/
theorem wall30B_product_subspace_uncoupled_cut (k : ℕ) :
    let g_k : (Fin (k + 1) → ZMod 2) × (Fin (k + 1) → ZMod 2) → ZMod 2 :=
      fun p => (p.1 0 + p.2 0) * dotProduct (fun i : Fin k => p.1 i.succ) (fun i : Fin k => p.2 i.succ)
    (4 * wtZ2 g_k ≤ Fintype.card ((Fin (k + 1) → ZMod 2) × (Fin (k + 1) → ZMod 2))) ∧
    (∀ a b, a 0 + b 0 = 0 → g_k (a, b) = 0) ∧
    (∀ (L_A : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2) {R : ℕ}
      (G : Fin R → LinearMap.ker L_A → ZMod 2) (H : Fin R → (Fin (k + 1) → ZMod 2) → ZMod 2),
      (∀ (a : LinearMap.ker L_A) (b : Fin (k + 1) → ZMod 2),
        polarForm g_k (a.1, 0) (0, b) = ∑ r : Fin R, G r a * H r b) → k - 1 ≤ R) ∧
    (∀ (L_B : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2) {R : ℕ}
      (G : Fin R → (Fin (k + 1) → ZMod 2) → ZMod 2) (H : Fin R → LinearMap.ker L_B → ZMod 2),
      (∀ (a : Fin (k + 1) → ZMod 2) (b : LinearMap.ker L_B),
        polarForm g_k (a, 0) (0, b.1) = ∑ r : Fin R, G r a * H r b) → k - 1 ≤ R) := by
  intro g_k
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Quarter weight: `wtZ2 g_k = 2 * wtZ2 dotProduct = 2^(2k) - 2^k`
    let split : ((Fin (k + 1) → ZMod 2) × (Fin (k + 1) → ZMod 2)) ≃
        ((ZMod 2 × ZMod 2) × ((Fin k → ZMod 2) × (Fin k → ZMod 2))) :=
      { toFun := fun p => ((p.1 0, p.2 0), (fun i => p.1 i.succ, fun i => p.2 i.succ))
        invFun := fun q => (Fin.cons q.1.1 q.2.1, Fin.cons q.1.2 q.2.2)
        left_inv := fun p => Prod.ext
          (funext fun i => by cases i using Fin.cases <;> rfl)
          (funext fun i => by cases i using Fin.cases <;> rfl)
        right_inv := fun q => rfl }
    have hwt_eq : wtZ2 g_k =
        (Finset.univ.filter fun ab : ZMod 2 × ZMod 2 => ab.1 + ab.2 = 1).card *
        wtZ2 (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => dotProduct p.1 p.2) := by
      unfold wtZ2
      rw [← Finset.card_product]
      refine Finset.card_bij (fun p _ => split p) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, g_k] at hp ⊢
        change p.1 0 + p.2 0 = 1 ∧ dotProduct (fun i : Fin k => p.1 i.succ) (fun i : Fin k => p.2 i.succ) = 1
        rcases zmod2_eq_zero_or_one (p.1 0 + p.2 0) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (dotProduct (fun i : Fin k => p.1 i.succ) (fun i : Fin k => p.2 i.succ)) with h2 | h2 <;>
          simp_all
      · intro p₁ _ p₂ _ h; exact split.injective h
      · intro q hq
        refine ⟨split.symm q, ?_, split.apply_symm_apply q⟩
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g_k, split]
        change (q.1.1 + q.1.2) * dotProduct q.2.1 q.2.2 = 1
        rw [hq.1, hq.2]; rfl
    have hab : (Finset.univ.filter fun ab : ZMod 2 × ZMod 2 => ab.1 + ab.2 = 1).card = 2 := by decide
    have hdp := two_mul_wtZ2_dotProduct k
    have hdp_le : 2 * wtZ2 (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => dotProduct p.1 p.2) ≤ 2 ^ (2 * k) :=
      Nat.le_of_add_right_le (le_of_eq hdp)
    have hcard : Fintype.card ((Fin (k + 1) → ZMod 2) × (Fin (k + 1) → ZMod 2)) = 4 * 2 ^ (2 * k) := by
      rw [Fintype.card_prod, card_fin_fun_zmod2, ← pow_add]
      have hexp : (k + 1) + (k + 1) = 2 + 2 * k := by omega
      rw [hexp, pow_add]; norm_num
    rw [hwt_eq, hab, hcard]; omega
  · -- 2. Single coupled cut `a₀ + b₀ = 0` annihilates `g_k`!
    intro a b h0; dsimp only [g_k]; rw [h0, zero_mul]
  · -- 3. Any single uncoupled `A`-cut `ker L_A` leaves cross-polar rank `≥ k - 1`!
    intro L_A R G H hGH
    let U : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2) := LinearMap.ker (coordLin 0) ⊓ LinearMap.ker L_A
    have hU_dim : k - 1 ≤ finrank (ZMod 2) U := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (coordLin (N := k + 1) 0)) (LinearMap.ker L_A)
      have hsup_le : finrank (ZMod 2) ↥(LinearMap.ker (coordLin (N := k + 1) 0) ⊔ LinearMap.ker L_A) ≤ k + 1 := by
        have := Submodule.finrank_le (LinearMap.ker (coordLin (N := k + 1) 0) ⊔ LinearMap.ker L_A)
        rwa [Module.finrank_fin_fun] at this
      have h1 : k ≤ finrank (ZMod 2) (LinearMap.ker (coordLin (N := k + 1) 0)) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (coordLin (N := k + 1) 0)
        have hrg : finrank (ZMod 2) (LinearMap.range (coordLin (N := k + 1) 0)) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range (coordLin (N := k + 1) 0))
          rwa [Module.finrank_self] at this
        rw [Module.finrank_fin_fun] at hrn; omega
      have h2 : k ≤ finrank (ZMod 2) (LinearMap.ker L_A) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker L_A
        have hrg : finrank (ZMod 2) (LinearMap.range L_A) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range L_A)
          rwa [Module.finrank_self] at this
        rw [Module.finrank_fin_fun] at hrn; omega
      change k - 1 ≤ finrank (ZMod 2) ↥(LinearMap.ker (coordLin (N := k + 1) 0) ⊓ LinearMap.ker L_A)
      omega
    let bU := Module.finBasis (ZMod 2) U
    let xs : Fin (k - 1) → LinearMap.ker L_A := fun i =>
      let u := bU ⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩
      ⟨u.1, u.2.2⟩
    let v : Fin (k - 1) → (Fin k → ZMod 2) := fun i j => (xs i).1 j.succ
    have hv_indep : LinearIndependent (ZMod 2) v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsumU : ∑ i : Fin (k - 1), c i • bU ⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩ = 0 := by
        apply Subtype.ext; funext idx
        cases idx using Fin.cases with
        | zero =>
            simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
            refine Finset.sum_eq_zero fun i _ => ?_
            have h0 : (bU ⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩).1 0 = 0 :=
              (bU ⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩).2.1
            rw [h0, mul_zero]
        | succ j =>
            have hcj := congrFun hc j
            simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, v, xs] using hcj
      have hind := bU.linearIndependent
      rw [Fintype.linearIndependent_iff] at hind
      let c' : Fin (finrank (ZMod 2) U) → ZMod 2 := fun j => if h : j.1 < k - 1 then c ⟨j.1, h⟩ else 0
      have hc'0 : ∑ j : Fin (finrank (ZMod 2) U), c' j • bU j = 0 := by
        calc ∑ j : Fin (finrank (ZMod 2) U), c' j • bU j
            = ∑ j ∈ Finset.univ.filter (fun j : Fin (finrank (ZMod 2) U) => j.1 < k - 1), c' j • bU j := by
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [c', hj]
          _ = ∑ i : Fin (k - 1), c i • bU ⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩ := by
              refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
              · intro i _; exact ⟨⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩, by simp [i.isLt], Fin.ext rfl⟩
              · intro j hj; have hlt : j.1 < k - 1 := (Finset.mem_filter.mp hj).2; simp [c', hlt]
          _ = 0 := hsumU
      intro i
      have h0 := hind c' hc'0 ⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩
      simpa [c', i.isLt] using h0
    obtain ⟨w, hw⟩ := exists_dual_dotProduct_of_linearIndependent v hv_indep
    let ys : Fin (k - 1) → (Fin (k + 1) → ZMod 2) := fun j => Fin.cons 1 (w j)
    refine separable_rank_ge_of_identity_submatrix hGH xs ys fun i j => ?_
    have hxi0 : (xs i).1 0 = 0 := (bU ⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩).2.1
    simp only [polarForm, Prod.mk_add_mk, add_zero, zero_add, g_k, Prod.fst_zero, Prod.snd_zero,
      Pi.zero_apply, dotProduct, zero_mul, mul_zero, Finset.sum_const_zero]
    have hcons : ∀ t : Fin k, ys j t.succ = w j t := fun t => by simp [ys]
    have hy0 : ys j 0 = 1 := rfl
    simp only [hxi0, hy0, zero_add, one_mul, hcons]
    exact hw i j
  · -- 4. Symmetric: any single uncoupled `B`-cut `ker L_B` leaves cross-polar rank `≥ k - 1`!
    intro L_B R G H hGH
    let U : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2) := LinearMap.ker (coordLin 0) ⊓ LinearMap.ker L_B
    have hU_dim : k - 1 ≤ finrank (ZMod 2) U := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (coordLin (N := k + 1) 0)) (LinearMap.ker L_B)
      have hsup_le : finrank (ZMod 2) ↥(LinearMap.ker (coordLin (N := k + 1) 0) ⊔ LinearMap.ker L_B) ≤ k + 1 := by
        have := Submodule.finrank_le (LinearMap.ker (coordLin (N := k + 1) 0) ⊔ LinearMap.ker L_B)
        rwa [Module.finrank_fin_fun] at this
      have h1 : k ≤ finrank (ZMod 2) (LinearMap.ker (coordLin (N := k + 1) 0)) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (coordLin (N := k + 1) 0)
        have hrg : finrank (ZMod 2) (LinearMap.range (coordLin (N := k + 1) 0)) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range (coordLin (N := k + 1) 0))
          rwa [Module.finrank_self] at this
        rw [Module.finrank_fin_fun] at hrn; omega
      have h2 : k ≤ finrank (ZMod 2) (LinearMap.ker L_B) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker L_B
        have hrg : finrank (ZMod 2) (LinearMap.range L_B) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range L_B)
          rwa [Module.finrank_self] at this
        rw [Module.finrank_fin_fun] at hrn; omega
      change k - 1 ≤ finrank (ZMod 2) ↥(LinearMap.ker (coordLin (N := k + 1) 0) ⊓ LinearMap.ker L_B)
      omega
    let bU := Module.finBasis (ZMod 2) U
    let ys : Fin (k - 1) → LinearMap.ker L_B := fun j =>
      let u := bU ⟨j.1, lt_of_lt_of_le j.isLt hU_dim⟩
      ⟨u.1, u.2.2⟩
    let v : Fin (k - 1) → (Fin k → ZMod 2) := fun j t => (ys j).1 t.succ
    have hv_indep : LinearIndependent (ZMod 2) v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsumU : ∑ j : Fin (k - 1), c j • bU ⟨j.1, lt_of_lt_of_le j.isLt hU_dim⟩ = 0 := by
        apply Subtype.ext; funext idx
        cases idx using Fin.cases with
        | zero =>
            simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
            refine Finset.sum_eq_zero fun j _ => ?_
            have h0 : (bU ⟨j.1, lt_of_lt_of_le j.isLt hU_dim⟩).1 0 = 0 :=
              (bU ⟨j.1, lt_of_lt_of_le j.isLt hU_dim⟩).2.1
            rw [h0, mul_zero]
        | succ t =>
            have hct := congrFun hc t
            simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, v, ys] using hct
      have hind := bU.linearIndependent
      rw [Fintype.linearIndependent_iff] at hind
      let c' : Fin (finrank (ZMod 2) U) → ZMod 2 := fun j => if h : j.1 < k - 1 then c ⟨j.1, h⟩ else 0
      have hc'0 : ∑ j : Fin (finrank (ZMod 2) U), c' j • bU j = 0 := by
        calc ∑ j : Fin (finrank (ZMod 2) U), c' j • bU j
            = ∑ j ∈ Finset.univ.filter (fun j : Fin (finrank (ZMod 2) U) => j.1 < k - 1), c' j • bU j := by
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [c', hj]
          _ = ∑ i : Fin (k - 1), c i • bU ⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩ := by
              refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
              · intro i _; exact ⟨⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩, by simp [i.isLt], Fin.ext rfl⟩
              · intro j hj; have hlt : j.1 < k - 1 := (Finset.mem_filter.mp hj).2; simp [c', hlt]
          _ = 0 := hsumU
      intro i
      have h0 := hind c' hc'0 ⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩
      simpa [c', i.isLt] using h0
    obtain ⟨w, hw⟩ := exists_dual_dotProduct_of_linearIndependent v hv_indep
    let xs : Fin (k - 1) → (Fin (k + 1) → ZMod 2) := fun i => Fin.cons 1 (w i)
    refine separable_rank_ge_of_identity_submatrix hGH xs ys fun i j => ?_
    have hyj0 : (ys j).1 0 = 0 := (bU ⟨j.1, lt_of_lt_of_le j.isLt hU_dim⟩).2.1
    simp only [polarForm, Prod.mk_add_mk, add_zero, zero_add, g_k, Prod.fst_zero, Prod.snd_zero,
      Pi.zero_apply, dotProduct, zero_mul, mul_zero, Finset.sum_const_zero]
    have hcons : ∀ t : Fin k, xs i t.succ = w i t := fun t => by simp [xs]
    have hx0 : xs i 0 = 1 := rfl
    simp only [hyj0, hx0, add_zero, one_mul, hcons]
    have hcomm : ∑ t : Fin k, w i t * (ys j).1 t.succ = dotProduct (v j) (w i) := by
      unfold dotProduct v; refine Finset.sum_congr rfl fun t _ => mul_comm _ _
    rw [hcomm, hw j i]; by_cases hij : i = j <;> simp [hij, eq_comm]

/-- **`[WALL 30C — LINEAR-SPAN TRAP FOR Span(Aff_A · Quad_B)]`:**
For EVERY `k : ℕ`, the quarter-weight function `h_k(a, b) = b₀ · ∑_{i=1}^k a_i b_i` on
`𝔽₂^k × 𝔽₂^{k+1}` lies explicitly in `Span(Aff_A · Quad_B)` (`= ∑_i a_i · (b₀ b_i)`), satisfies
`4 * wtZ2 h_k ≤ Fintype.card`, AND has **exact** cross-polar separable rank `k` (`≥ k` AND `≤ k`)!
Therefore one cannot quotient out `Span(Aff_A · Quad_B)` globally. -/
theorem wall30C_linear_span_trap_affA_quadB (k : ℕ) :
    let h_k : (Fin k → ZMod 2) × (Fin (k + 1) → ZMod 2) → ZMod 2 :=
      fun p => p.2 0 * dotProduct p.1 (fun i : Fin k => p.2 i.succ)
    (4 * wtZ2 h_k ≤ Fintype.card ((Fin k → ZMod 2) × (Fin (k + 1) → ZMod 2))) ∧
    (∃ (G : Fin k → (Fin k → ZMod 2) → ZMod 2) (H : Fin k → (Fin (k + 1) → ZMod 2) → ZMod 2),
      ∀ a b, polarForm h_k (a, 0) (0, b) = ∑ r : Fin k, G r a * H r b) ∧
    (∀ {R : ℕ} (G : Fin R → (Fin k → ZMod 2) → ZMod 2) (H : Fin R → (Fin (k + 1) → ZMod 2) → ZMod 2),
      (∀ a b, polarForm h_k (a, 0) (0, b) = ∑ r : Fin R, G r a * H r b) → k ≤ R) := by
  intro h_k
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Quarter-weight: `wtZ2 h_k = wtZ2 dotProduct = (2^(2k) - 2^k) / 2 ≤ 2^(2k+1) / 4`
    let split : ((Fin k → ZMod 2) × (Fin (k + 1) → ZMod 2)) ≃
        (ZMod 2 × ((Fin k → ZMod 2) × (Fin k → ZMod 2))) :=
      { toFun := fun p => (p.2 0, (p.1, fun i => p.2 i.succ))
        invFun := fun q => (q.2.1, Fin.cons q.1 q.2.2)
        left_inv := fun p => Prod.ext rfl (funext fun i => by cases i using Fin.cases <;> rfl)
        right_inv := fun q => rfl }
    have hwt_eq : wtZ2 h_k =
        wtZ2 (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => dotProduct p.1 p.2) := by
      unfold wtZ2
      refine Finset.card_bij (fun p _ => (split p).2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h_k] at hp ⊢
        change dotProduct p.1 (fun i : Fin k => p.2 i.succ) = 1
        rcases zmod2_eq_zero_or_one (p.2 0) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (dotProduct p.1 (fun i : Fin k => p.2 i.succ)) with h2 | h2 <;>
          simp_all
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h_k] at hp₁ hp₂
        have hb1 : p₁.2 0 = 1 := by
          rcases zmod2_eq_zero_or_one (p₁.2 0) with h0 | h0
          · rw [h0, zero_mul] at hp₁; exact absurd hp₁ (by decide)
          · exact h0
        have hb2 : p₂.2 0 = 1 := by
          rcases zmod2_eq_zero_or_one (p₂.2 0) with h0 | h0
          · rw [h0, zero_mul] at hp₂; exact absurd hp₂ (by decide)
          · exact h0
        exact split.injective (Prod.ext (by change p₁.2 0 = p₂.2 0; rw [hb1, hb2]) h)
      · intro q hq
        refine ⟨split.symm (1, q), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h_k, split]
        change (1 : ZMod 2) * dotProduct q.1 q.2 = 1
        rw [one_mul]; exact hq
    have hdp := two_mul_wtZ2_dotProduct k
    have hdp_le : 2 * wtZ2 (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => dotProduct p.1 p.2) ≤ 2 ^ (2 * k) :=
      Nat.le_of_add_right_le (le_of_eq hdp)
    have hcard : Fintype.card ((Fin k → ZMod 2) × (Fin (k + 1) → ZMod 2)) = 2 * 2 ^ (2 * k) := by
      rw [Fintype.card_prod, card_fin_fun_zmod2, card_fin_fun_zmod2, ← pow_add]
      have hexp : k + (k + 1) = 1 + 2 * k := by omega
      rw [hexp, pow_add, pow_one]
    rw [hwt_eq, hcard]; omega
  · -- 2. Exact upper bound `≤ k` (explicit membership in `Span(Aff_A · Quad_B)`)
    refine ⟨fun r a => a r, fun r b => b 0 * b r.succ, fun a b => ?_⟩
    simp only [polarForm, Prod.mk_add_mk, add_zero, zero_add, h_k, Prod.fst_zero, Prod.snd_zero,
      Pi.zero_apply, dotProduct, zero_mul, mul_zero, Finset.sum_const_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  · -- 3. Exact lower bound `≥ k` via `k × k` identity submatrix `a = e_i`, `b = Fin.cons 1 e_j`!
    intro R G H hGH
    let xs : Fin k → (Fin k → ZMod 2) := fun i => Pi.single i 1
    let ys : Fin k → (Fin (k + 1) → ZMod 2) := fun j => Fin.cons 1 (Pi.single j 1)
    refine separable_rank_ge_of_identity_submatrix hGH xs ys fun i j => ?_
    simp only [polarForm, Prod.mk_add_mk, add_zero, zero_add, h_k, Prod.fst_zero, Prod.snd_zero,
      Pi.zero_apply, dotProduct, zero_mul, mul_zero, Finset.sum_const_zero]
    have hcons : ∀ t : Fin k, ys j t.succ = (Pi.single j (1 : ZMod 2) : Fin k → ZMod 2) t := fun t => by simp [ys]
    have hy0 : ys j 0 = 1 := rfl
    simp only [hy0, one_mul, hcons, xs, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij]
    · intro t _ hti; simp [hti]
    · intro hm; exact absurd (Finset.mem_univ i) hm

end FrontARimWalls

/-!
## Section 4: Front B1 — Asymmetric `(h_A, h_B)` Extraction, Balanced-Cut Wall 30D,
## Off-Diagonal (`5/4 n²`) & Direct Block-Orthogonal (`7/6 n²`) Diagonal Compression Beyond `h = n²`,
## & Degree-3 Matrix Squaring `f2MatSq`

We establish both the exact boundary of worst-case balanced subspaces and two diagonal extraction
theorems breaking past the `h = n²` codimension wall on coupled diagonal subspaces `{(A, A) | A ∈ U}`:

1. **`asymmetric_rect_extraction_sharp` & `asymmetric_square_extraction_sharp`:** Over EVERY field
   `K`, using the canonical polarized split `V_A = {A | (A, 0) ∈ V}`, `V_B = π_B(V)` with
   `h_A = n² - dim V_A`, `h_B = n² - dim V_B`, exact `MM_{p, k, q}` is extracted whenever
   `∃ w ∈ [k..n]` with `h_A < (n - p + 1)(n - w + 1)` and `h_B < (n - q + 1)(w - k + 1)`.
   For square `c` (`D = n - c + 1`), this simplifies to `h_A / D + h_B / D < D`, strictly beating
   `h_A + h_B < D²` up to `h_A + h_B = D² + D - 2` (and reaching `h_A + h_B = n² + n - 2 > n²` at
   `c = 1`, formalized in `asymmetric_square_exceeds_nsq_at_c1`).
2. **`wall30D_balanced_product_annihilation`:** Honest rim wall showing that balancing `h_A, h_B`
   alone CANNOT break the worst-case `h = n²` barrier: for every `n, r ≤ n`, the explicit product
   subspace `V_A × V_B` with `h_A = (n - r) * n`, `h_B = r * n`, `h_A + h_B = n²` (100% balanced
   `h_A = h_B = n² / 2` when `n = 2 m, r = m`) satisfies `A * B = 0` identically over every field `K`.
3. **`offdiag_diagonal_extraction_beyond_nsq` (`5/4 n²`):** Over EVERY field `K`, for ANY `U ≤ Mat_n(K)`
   with `codim U ≤ h₀` (diagonal codimension `n² + codim U ≤ n² + h₀`, strictly `> n²` when `U` is a
   proper subspace), pulling back `U` along the standard off-diagonal embedding `J(A, B) = [[0, A], [B, 0]]`
   (`m = n / 2`) and applying `Track23.polarized_sharp_square_extraction` extracts exact
   `MM_{n / 2 - Nat.sqrt h₀}` via `P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y` — strictly positive
   whenever `h₀ < (n / 2)^2` (asymptotic rate `1/4`, total diagonal codimension up to `(5/4) n²`).
4. **`coupled_diagonal_extraction_beyond_nsq` (`7/6 n²` companion):** Direct two-stage
   block-orthogonal compression (`P * T = 0`) extracting exact `MM_{n / 2 - Nat.sqrt (3 * h₀ / 2)}` —
   strictly positive whenever `3 * h₀ < 2 * (n / 2)^2` (asymptotic rate `1/6`, total diagonal
   codimension up to `(7/6) n²`).
5. **`wall30D_diagonal_nilpotent_annihilation`:** Exact diagonal rim wall over every field `K`: the
   upper-right nilpotent block `U_nil ≤ Mat_n(K)` of codimension `n² - (n / 2) * (n - n / 2)`
   (`⌈3 n² / 4⌉`, total diagonal codimension `≈ (7/4) n²`) satisfies `A₁ * A₂ = 0` and
   `A₁ * A₂ + A₂ * A₁ = 0` identically.
6. **`track30_deg3_matsq_sharp_quarter_nsq` & `track30_deg3_matsq_beyond_nsq`:** Arbitrary-depth
   degree-3 multiplicative-complexity bounds for Matrix Squaring `f2MatSq n` (`A ↦ A²` on `n²` inputs):
   `f2MMTensorRank (n / 2 - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize` (strictly positive
   whenever `cubicSpanDim C.program < (n / 2)^2`) and the companion `3 * cubicSpanDim / 2` bound.
-/

section FrontB1BeyondCodimN2

open Module Submodule

/-- Canonical polarized rank-nullity split over ANY field `K`:
`V_A = V.comap inl`, `V_B = V.map snd`, `dim V_A + dim V_B = dim V`, and a global linear lift `Λ`
with `(Λ B, B) ∈ V` for all `B ∈ V_B`. -/
lemma polarized_rank_nullity_split_field_canonical {K : Type*} [Field K] {n : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K)) :
    let V_A := V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))
    let V_B := V.map (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))
    ∃ Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K,
      finrank K V_A + finrank K V_B = finrank K V ∧
      (∀ A ∈ V_A, (A, (0 : Matrix (Fin n) (Fin n) K)) ∈ V) ∧
      (∀ B ∈ V_B, (Λ B, B) ∈ V) := by
  classical
  intro V_A V_B
  let πB : V →ₗ[K] Matrix (Fin n) (Fin n) K :=
    (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)).comp V.subtype
  have hrg_eq : LinearMap.range πB = V_B := by
    ext B; simp [πB, V_B]
  let eKer : LinearMap.ker πB ≃ₗ[K] V_A :=
    { toFun := fun v => ⟨v.1.1.1, by
        have hB0 : v.1.1.2 = 0 := v.2
        change (v.1.1.1, (0 : Matrix (Fin n) (Fin n) K)) ∈ V
        rw [← hB0]; exact v.1.2⟩
      invFun := fun a => ⟨⟨(a.1, 0), a.2⟩, rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => Subtype.ext (Subtype.ext (Prod.ext rfl v.2.symm))
      right_inv := fun _ => rfl }
  have hsum : finrank K V_A + finrank K V_B = finrank K V := by
    have hrn := LinearMap.finrank_range_add_finrank_ker πB
    rw [hrg_eq, eKer.finrank_eq] at hrn
    omega
  obtain ⟨U, hcompl⟩ := Submodule.exists_isCompl V_B
  let bB := Module.finBasis K V_B
  have hlift : ∀ i : Fin (finrank K V_B), ∃ A : Matrix (Fin n) (Fin n) K, (A, (bB i).1) ∈ V := fun i => by
    rcases (bB i).2 with ⟨⟨A, B⟩, hAB, hBeq⟩
    have hB : B = (bB i).1 := hBeq
    exact ⟨A, hB ▸ hAB⟩
  choose liftA hliftA using hlift
  let Λ_sub : V_B →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun B => ∑ i : Fin (finrank K V_B), bB.repr B i • liftA i
      map_add' := fun B₁ B₂ => by
        simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c B => by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  let projB : Matrix (Fin n) (Fin n) K →ₗ[K] V_B := Submodule.projectionOnto V_B U hcompl
  let Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K := Λ_sub.comp projB
  refine ⟨Λ, hsum, fun A hA => hA, fun B hB => ?_⟩
  have hproj : projB B = ⟨B, hB⟩ := Submodule.projectionOnto_apply_left hcompl ⟨B, hB⟩
  have hB_repr : B = ∑ i : Fin (finrank K V_B), bB.repr ⟨B, hB⟩ i • (bB i).1 := by
    have h1 := congrArg Subtype.val (bB.sum_repr ⟨B, hB⟩).symm
    simpa only [Submodule.coe_sum, SetLike.val_smul] using h1
  have hpair : (Λ B, B) = ∑ i : Fin (finrank K V_B), bB.repr ⟨B, hB⟩ i • (liftA i, (bB i).1) := by
    apply Prod.ext
    · change Λ_sub (projB B) = _
      rw [hproj]
      simp [Λ_sub, Prod.fst_sum]
    · simp only [Prod.snd_sum, Prod.smul_snd]
      exact hB_repr
  rw [hpair]
  exact V.sum_mem fun i _ => V.smul_mem _ (hliftA i)

/-- **`[FRONT B1 — POINTWISE-SHARP ASYMMETRIC RECTANGULAR EXTRACTION OVER EVERY FIELD K]`:**
For any field `K` and any subspace `V ≤ Mat_n(K) × Mat_n(K)` with canonical split codimensions
`h_A = n² - dim {A | (A, 0) ∈ V}` and `h_B = n² - dim π_B(V)`, if there exists an intermediate width
`w` (`1 ≤ k ≤ w ≤ n`, `p ≤ n`, `q ≤ n`) with `h_A < (n - p + 1)(n - w + 1)` and
`h_B < (n - q + 1)(w - k + 1)`, then exact rectangular matrix multiplication `MM_{p, k, q}` is
extracted inside `V`. -/
theorem asymmetric_rect_extraction_sharp {K : Type*} [Field K] {n p k q w : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hk_pos : 1 ≤ k) (hk_le_w : k ≤ w) (hw_le_n : w ≤ n) (hp_le_n : p ≤ n) (hq_le_n : q ≤ n)
    (hA_codim : n * n - finrank K (V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))) <
      (n - p + 1) * (n - w + 1))
    (hB_codim : n * n - finrank K (V.map (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))) <
      (n - q + 1) * (w - k + 1)) :
    ∃ (ΦA : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin k) (Fin q) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin p) (Fin n) K)
      (Q : Matrix (Fin n) (Fin q) K),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  by_cases hp0 : p = 0
  · subst hp0
    exact ⟨0, 0, 0, 0, 0, fun _ _ => by simp only [LinearMap.zero_apply, add_zero]; exact V.zero_mem,
      fun _ _ => by ext i j; exact Fin.elim0 i⟩
  by_cases hq0 : q = 0
  · subst hq0
    exact ⟨0, 0, 0, 0, 0, fun _ _ => by simp only [LinearMap.zero_apply, add_zero]; exact V.zero_mem,
      fun _ _ => by ext i j; exact Fin.elim0 j⟩
  have hp_pos : 1 ≤ p := by omega
  have hw_pos : 1 ≤ w := le_trans hk_pos hk_le_w
  let V_A := V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))
  let V_B := V.map (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))
  obtain ⟨Λ, _, hVA_mem, hVB_mem⟩ := polarized_rank_nullity_split_field_canonical V
  obtain ⟨P, T, Φ_A, hΦA_in, hPΦAT⟩ := rect_row_filtration_sharp hw_pos hw_le_n hp_le_n V_A hA_codim
  let mulT : Matrix (Fin w) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun C => T * C
      map_add' := fun C₁ C₂ => Matrix.mul_add T C₁ C₂
      map_smul' := fun s C => Matrix.mul_smul T s C }
  have hmulT_inj : Function.Injective mulT := by
    rw [injective_iff_map_eq_zero]; intro C hTC; change T * C = 0 at hTC
    ext r j
    let i₀ : Fin p := ⟨0, hp_pos⟩
    let Z : Matrix (Fin p) (Fin w) K := Matrix.single i₀ r (1 : K)
    have hZC0 : Z * C = 0 := by
      calc Z * C = (P * Φ_A Z * T) * C := by rw [hPΦAT Z]
        _ = P * Φ_A Z * (T * C) := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hTC, Matrix.mul_zero]
    have hent : (Z * C) i₀ j = C r j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single r]
      · simp [Z, Matrix.single]
      · intro r' _ hne; simp [Z, Matrix.single, hne.symm]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    rw [← hent, hZC0]; rfl
  let W_C : Submodule K (Matrix (Fin w) (Fin n) K) := V_B.comap mulT
  have hVB_le : finrank K V_B ≤ n * n := by
    have h1 := Submodule.finrank_le V_B; rwa [finrank_matrix_fin] at h1
  have hWC_dim : w * n ≤ finrank K W_C + (n * n - finrank K V_B) := by
    let fWC : W_C →ₗ[K] ↥(V_B ⊓ LinearMap.range mulT) :=
      { toFun := fun C => ⟨mulT C.1, C.2, C.1, rfl⟩
        map_add' := fun _ _ => Subtype.ext (map_add mulT _ _)
        map_smul' := fun s _ => Subtype.ext (map_smul mulT s _) }
    let eWC : W_C ≃ₗ[K] ↥(V_B ⊓ LinearMap.range mulT) :=
      LinearEquiv.ofBijective fWC
        ⟨fun C₁ C₂ h => Subtype.ext (hmulT_inj (congrArg Subtype.val h)),
         fun ⟨M, hMVB, C, hCM⟩ => ⟨⟨C, by change mulT C ∈ V_B; rwa [hCM]⟩, Subtype.ext hCM⟩⟩
    have hrange_dim : finrank K (LinearMap.range mulT) = w * n := by
      rw [LinearMap.finrank_range_of_inj hmulT_inj, finrank_matrix_fin]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq V_B (LinearMap.range mulT)
    have hsup_le : finrank K ↥(V_B ⊔ LinearMap.range mulT) ≤ n * n := by
      have h1 := Submodule.finrank_le (V_B ⊔ LinearMap.range mulT); rwa [finrank_matrix_fin] at h1
    rw [hrange_dim, ← eWC.finrank_eq] at hsup; omega
  let transpEquiv : Matrix (Fin w) (Fin n) K ≃ₗ[K] Matrix (Fin n) (Fin w) K :=
    { toFun := fun C => Cᵀ, invFun := fun M => Mᵀ
      map_add' := fun _ _ => Matrix.transpose_add _ _
      map_smul' := fun _ _ => Matrix.transpose_smul _ _
      left_inv := fun _ => Matrix.transpose_transpose _
      right_inv := fun _ => Matrix.transpose_transpose _ }
  let W_CT : Submodule K (Matrix (Fin n) (Fin w) K) := W_C.map transpEquiv.toLinearMap
  have hWCT_dim : finrank K W_CT = finrank K W_C := transpEquiv.finrank_map_eq W_C
  have hstage2 : n * w - finrank K W_CT < (n - q + 1) * (w - k + 1) := by
    have hcodim_WCT : n * w - finrank K W_CT ≤ n * n - finrank K V_B := by
      rw [hWCT_dim, mul_comm n w]; omega
    exact lt_of_le_of_lt hcodim_WCT hB_codim
  obtain ⟨QT, MLT, Ψ_CT, hΨCT_in, hQTΨMLT⟩ := rect_row_filtration_sharp hk_pos hk_le_w hq_le_n W_CT hstage2
  let Q : Matrix (Fin n) (Fin q) K := QTᵀ
  let M_left : Matrix (Fin k) (Fin w) K := MLTᵀ
  let Ψ_C : Matrix (Fin k) (Fin q) K →ₗ[K] Matrix (Fin w) (Fin n) K :=
    { toFun := fun Y => (Ψ_CT Yᵀ)ᵀ
      map_add' := fun Y₁ Y₂ => by rw [Matrix.transpose_add, map_add, Matrix.transpose_add]
      map_smul' := fun s Y => by rw [Matrix.transpose_smul, map_smul, Matrix.transpose_smul]; rfl }
  have hΨC_in_WC : ∀ Y, Ψ_C Y ∈ W_C := fun Y => by
    rcases hΨCT_in Yᵀ with ⟨C, hC, hCT⟩
    have heq : Ψ_C Y = C := by change (Ψ_CT Yᵀ)ᵀ = C; rw [← hCT]; exact Matrix.transpose_transpose C
    rwa [heq]
  have hMΨQ : ∀ Y, M_left * Ψ_C Y * Q = Y := fun Y => by
    calc M_left * Ψ_C Y * Q = MLTᵀ * (Ψ_CT Yᵀ)ᵀ * QTᵀ := rfl
      _ = (QT * (Ψ_CT Yᵀ * MLT))ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (QT * Ψ_CT Yᵀ * MLT)ᵀ := by rw [Matrix.mul_assoc]
      _ = (Yᵀ)ᵀ := by rw [hQTΨMLT Yᵀ]
      _ = Y := Matrix.transpose_transpose Y
  let ΦA' : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => Φ_A (X * M_left)
      map_add' := fun X₁ X₂ => by rw [Matrix.add_mul, map_add]
      map_smul' := fun s X => by rw [Matrix.smul_mul, map_smul]; rfl }
  let ΦB' : Matrix (Fin k) (Fin q) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun Y => T * Ψ_C Y
      map_add' := fun Y₁ Y₂ => by rw [map_add, Matrix.mul_add]
      map_smul' := fun s Y => by rw [map_smul, Matrix.mul_smul]; rfl }
  refine ⟨ΦA', ΦB', Λ, P, Q, fun X Y => ?_, fun X Y => ?_⟩
  · have hA : (ΦA' X, (0 : Matrix (Fin n) (Fin n) K)) ∈ V := hVA_mem (ΦA' X) (hΦA_in (X * M_left))
    have hB : (Λ (ΦB' Y), ΦB' Y) ∈ V := hVB_mem (ΦB' Y) (hΨC_in_WC Y)
    simpa only [Prod.mk_add_mk, zero_add] using V.add_mem hA hB
  · calc P * (ΦA' X * ΦB' Y) * Q
        = P * (Φ_A (X * M_left) * (T * Ψ_C Y)) * Q := rfl
      _ = (P * Φ_A (X * M_left) * T) * (Ψ_C Y * Q) := by simp [Matrix.mul_assoc]
      _ = (X * M_left) * (Ψ_C Y * Q) := by rw [hPΦAT (X * M_left)]
      _ = X * (M_left * Ψ_C Y * Q) := by simp [Matrix.mul_assoc]
      _ = X * Y := by rw [hMΨQ Y]

/-- **`[FRONT B1 — FLOOR-QUOTIENT ASYMMETRIC SQUARE EXTRACTION]`:**
For any field `K`, any `V ≤ Mat_n(K)²`, and any `c ≤ n` with `D := n - c + 1`, exact square `MM_c`
is extracted whenever `h_A / D + h_B / D < D`. This strictly improves Track 19's `h_A + h_B < D²`
whenever `h_A, h_B` have large remainders mod `D`, reaching `h_A + h_B = D² + D - 2`! -/
theorem asymmetric_square_extraction_sharp {K : Type*} [Field K] {n c : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hc_le : c ≤ n)
    (hfloor :
      (n * n - finrank K (V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)))) /
        (n - c + 1) +
      (n * n - finrank K (V.map (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)))) /
        (n - c + 1) < n - c + 1) :
    ∃ (ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin c) (Fin n) K)
      (Q : Matrix (Fin n) (Fin c) K),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  by_cases hc0 : c = 0
  · subst hc0
    exact ⟨0, 0, 0, 0, 0, fun _ _ => by simp only [LinearMap.zero_apply, add_zero]; exact V.zero_mem,
      fun _ _ => by ext i j; exact Fin.elim0 i⟩
  have hc_pos : 1 ≤ c := by omega
  let D : ℕ := n - c + 1
  have hD_pos : 0 < D := by omega
  set h_A := n * n - finrank K (V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)))
  set h_B := n * n - finrank K (V.map (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)))
  let a : ℕ := h_A / D
  let w : ℕ := n - a
  have hfloor' : a + h_B / D < D := hfloor
  have ha_lt_D : a < D := Nat.lt_of_add_right_lt hfloor'
  have hc_le_w : c ≤ w := by dsimp only [w, D] at ha_lt_D ⊢; omega
  have hw_le_n : w ≤ n := Nat.sub_le n a
  have hA_stage : h_A < (n - c + 1) * (n - w + 1) := by
    have hnw1 : n - w + 1 = a + 1 := by dsimp only [w]; omega
    rw [hnw1]; exact Nat.lt_mul_div_succ h_A hD_pos
  have hB_stage : h_B < (n - c + 1) * (w - c + 1) := by
    have hwc1 : w - c + 1 = D - a := by dsimp only [w, D]; omega
    rw [hwc1]
    have h1 : h_B < D * (h_B / D + 1) := Nat.lt_mul_div_succ h_B hD_pos
    have h2 : h_B / D + 1 ≤ D - a := by omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left D h2)
  exact asymmetric_rect_extraction_sharp V hc_pos hc_le_w hw_le_n hc_le hc_le hA_stage hB_stage

/-- Explicit corollary: at `c = 1`, `asymmetric_square_extraction_sharp` succeeds up to
`h_A = n - 1`, `h_B = n² - 1` (total codimension `h_A + h_B = n² + n - 2 > n²` for `n ≥ 3`). -/
theorem asymmetric_square_exceeds_nsq_at_c1 {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hA_lt : n * n - finrank K (V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))) < n)
    (hB_lt : n * n - finrank K (V.map (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))) < n * n) :
    ∃ (ΦA : Matrix (Fin 1) (Fin 1) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin 1) (Fin 1) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin 1) (Fin n) K)
      (Q : Matrix (Fin n) (Fin 1) K),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  refine asymmetric_square_extraction_sharp V hn ?_
  have hD : n - 1 + 1 = n := by omega
  rw [hD]
  have h1 : (n * n - finrank K (V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)))) / n = 0 :=
    Nat.div_eq_of_lt hA_lt
  have h2 : (n * n - finrank K (V.map (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)))) / n < n :=
    Nat.div_lt_of_lt_mul hB_lt
  omega

/-- **`[WALL 30D (PART 1) — BALANCED-CODIMENSION PRODUCT ANNIHILATION AT h = n²]`:**
Over EVERY field `K` and for EVERY `n, r : ℕ` with `r ≤ n`, the explicit product subspace
`V = V_A × V_B ≤ Mat_n(K)²` (`V_A` zeroing columns `≥ r`, `V_B` zeroing rows `< r`) has exact
split codimensions `h_A = (n - r) * n`, `h_B = r * n`, total codimension `h_A + h_B = n²`
(100% balanced `h_A = h_B = n² / 2` when `n = 2 m, r = m`), and satisfies **`A * B = 0` identically**!
Thus balancing `(h_A, h_B)` alone does NOT break the worst-case `h = n²` annihilation wall. -/
theorem wall30D_balanced_product_annihilation (K : Type*) [Field K] {n r : ℕ} (hr : r ≤ n) :
    ∃ (V_A V_B : Submodule K (Matrix (Fin n) (Fin n) K)),
      n * n - finrank K V_A = (n - r) * n ∧
      n * n - finrank K V_B = r * n ∧
      (n * n + n * n) - finrank K (V_A.prod V_B) = n * n ∧
      ∀ A ∈ V_A, ∀ B ∈ V_B, A * B = 0 := by
  let V_A : Submodule K (Matrix (Fin n) (Fin n) K) :=
    { carrier := {A | ∀ i (j : Fin n), r ≤ j.1 → A i j = 0}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun h1 h2 i j hj => by simp [h1 i j hj, h2 i j hj]
      smul_mem' := fun c _ h1 i j hj => by simp [h1 i j hj] }
  let V_B : Submodule K (Matrix (Fin n) (Fin n) K) :=
    { carrier := {B | ∀ (i : Fin n) j, i.1 < r → B i j = 0}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun h1 h2 i j hi => by simp [h1 i j hi, h2 i j hi]
      smul_mem' := fun c _ h1 i j hi => by simp [h1 i j hi] }
  let eA : V_A ≃ₗ[K] Matrix (Fin n) (Fin r) K :=
    { toFun := fun A i j => A.1 i ⟨j.1, lt_of_lt_of_le j.isLt hr⟩
      invFun := fun M => ⟨fun i j => if h : j.1 < r then M i ⟨j.1, h⟩ else 0,
        fun i j hj => by dsimp only; exact dite_eq_right (by omega)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun A => Subtype.ext (by
        ext i j; by_cases h : j.1 < r
        · simp [h]
        · simp [h, A.2 i j (by omega)])
      right_inv := fun M => by ext i j; simp [j.isLt] }
  let eB : V_B ≃ₗ[K] Matrix (Fin (n - r)) (Fin n) K :=
    { toFun := fun B i j => B.1 ⟨r + i.1, by omega⟩ j
      invFun := fun M => ⟨fun i j => if h : r ≤ i.1 then M ⟨i.1 - r, by omega⟩ j else 0,
        fun i j hi => by dsimp only; exact dite_eq_right (by omega)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun B => Subtype.ext (by
        ext i j; by_cases h : r ≤ i.1
        · have heq : (⟨r + (i.1 - r), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
          simp only [h, ↓reduceDIte, heq]
        · simp [h, B.2 i j (by omega)])
      right_inv := fun M => by
        ext i j
        have hge : r ≤ r + i.1 := Nat.le_add_right r i.1
        simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta] }
  have hdimA : finrank K V_A = n * r := by rw [eA.finrank_eq, finrank_matrix_fin]
  have hdimB : finrank K V_B = (n - r) * n := by rw [eB.finrank_eq, finrank_matrix_fin]
  have hdimProd : finrank K (V_A.prod V_B) = n * r + (n - r) * n := by
    let eP : ↥(V_A.prod V_B) ≃ₗ[K] (V_A × V_B) :=
      { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun y => ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [eP.finrank_eq, Module.finrank_prod, hdimA, hdimB]
  have hsplit : n * r + (n - r) * n = n * n := by
    calc n * r + (n - r) * n = r * n + (n - r) * n := by rw [mul_comm n r]
      _ = (r + (n - r)) * n := by rw [← add_mul]
      _ = n * n := by rw [Nat.add_sub_cancel' hr]
  refine ⟨V_A, V_B, ?_, ?_, ?_, fun A hA B hB => ?_⟩
  · rw [hdimA]; omega
  · rw [hdimB]; have : r * n + (n - r) * n = n * n := by rw [← add_mul, Nat.add_sub_cancel' hr]
    omega
  · rw [hdimProd, hsplit]; omega
  · ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.1 < r
    · rw [hB k j hk, mul_zero]
    · rw [hA i k (by omega), zero_mul]

/-- **`[FRONT B1 COMPANION — DIRECT BLOCK-ORTHOGONAL DIAGONAL EXTRACTION (7/6 n² ASYMPTOTIC)]`:**
Over EVERY field `K`, for ANY `n, h₀ : ℕ` and ANY subspace `U ≤ Mat_n(K)` of codimension `≤ h₀`
(so the coupled diagonal subspace `W_diag = {(A, A) | A ∈ U} ≤ Mat_n(K)²` has total codimension
`n² + codim(U) ≤ n² + h₀`, strictly `> n²` whenever `U` is a proper subspace), direct two-stage
block-orthogonal compression (`P * T = 0`) extracts exact `MM_{n / 2 - ⌊√(3 h₀ / 2)⌋}` via the
anticommutator `P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y` with `Φ₁ X, Φ₂ Y ∈ U`.
The extracted size is strictly positive iff `3 * h₀ < 2 * (n / 2)^2` (asymptotic rate `1/6`,
total diagonal codimension asymptotically up to `(7/6) n²`; see `offdiag_diagonal_extraction_beyond_nsq`
for the sharper `n / 2 - ⌊√h₀⌋` / `(5/4) n²` bound via the off-diagonal squaring embedding). -/
theorem coupled_diagonal_extraction_beyond_nsq {K : Type*} [Field K] {n h₀ : ℕ}
    (U : Submodule K (Matrix (Fin n) (Fin n) K))
    (hcodim : n * n - finrank K U ≤ h₀) :
    let c := n / 2 - Nat.sqrt (3 * h₀ / 2)
    ∃ (Φ₁ Φ₂ : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin c) (Fin n) K)
      (Q : Matrix (Fin n) (Fin c) K),
      (∀ X, Φ₁ X ∈ U) ∧
      (∀ Y, Φ₂ Y ∈ U) ∧
      (∀ X Y, P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y) := by
  classical
  intro c
  by_cases hc0 : c = 0
  · refine ⟨0, 0, 0, 0, fun _ => U.zero_mem, fun _ => U.zero_mem, fun X Y => ?_⟩
    ext i j; exact Fin.elim0 (hc0 ▸ i)
  have hc_pos : 1 ≤ c := by omega
  let r : ℕ := n / 2
  let s : ℕ := n - r
  have hrs : r + s = n := by dsimp only [r, s]; omega
  have hr_le_s : r ≤ s := by dsimp only [r, s]; omega
  have hsqrt_lt_r : Nat.sqrt (3 * h₀ / 2) < r := by dsimp only [c, r] at hc0 ⊢; omega
  let D : ℕ := Nat.sqrt (3 * h₀ / 2) + 1
  have hD_pos : 0 < D := Nat.succ_pos _
  have h3h0_lt : 3 * h₀ < 2 * (D * D) := by
    have hsq : 3 * h₀ / 2 < D * D := Nat.lt_succ_sqrt (3 * h₀ / 2)
    omega
  have hrc1 : r - c + 1 = D := by dsimp only [c, r, D]; omega
  let a : ℕ := h₀ / D
  let w : ℕ := s - a
  have ha_lt_D : a < D := Nat.div_lt_of_lt_mul (by omega : h₀ < D * D)
  have hc_le_w : c ≤ w := by dsimp only [w]; omega
  have hw_pos : 1 ≤ w := le_trans hc_pos hc_le_w
  have hw_le_s : w ≤ s := Nat.sub_le s a
  have hc_le_r : c ≤ r := by dsimp only [c, r]; omega
  have hc_le_n : c ≤ n := by omega
  -- Stage 1: Project `U` onto the top-right `r × s` block `π_UR : Mat_n →ₗ Mat_{r × s}`!
  let π_UR : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin r) (Fin s) K :=
    { toFun := fun A i j => A ⟨i.1, by omega⟩ ⟨r + j.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπ_surj : Function.Surjective π_UR := fun M => by
    refine ⟨Matrix.of fun i j => if h : i.1 < r ∧ r ≤ j.1 then M ⟨i.1, h.1⟩ ⟨j.1 - r, by omega⟩ else 0, ?_⟩
    ext i j
    have hcond : i.1 < r ∧ r ≤ r + j.1 := ⟨i.isLt, Nat.le_add_right r j.1⟩
    change (if h : i.1 < r ∧ r ≤ r + j.1 then M ⟨i.1, h.1⟩ ⟨r + j.1 - r, by omega⟩ else 0) = M i j
    rw [dite_eq_left hcond]
    simp only [Nat.add_sub_cancel_left, Fin.eta]
  let U_UR : Submodule K (Matrix (Fin r) (Fin s) K) := U.map π_UR
  have hUUR_codim : r * s - finrank K U_UR ≤ h₀ := by
    have hrn_all := LinearMap.finrank_range_add_finrank_ker π_UR
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, finrank_matrix_fin, finrank_matrix_fin] at hrn_all
    let π_U : U →ₗ[K] Matrix (Fin r) (Fin s) K := π_UR.comp U.subtype
    have hrgU : LinearMap.range π_U = U_UR := by ext M; simp [π_U, U_UR]
    have hkerU_le : finrank K (LinearMap.ker π_U) ≤ finrank K (LinearMap.ker π_UR) := by
      let fKer : LinearMap.ker π_U →ₗ[K] LinearMap.ker π_UR :=
        { toFun := fun x => ⟨x.1.1, x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective fKer := fun _ _ h =>
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : LinearMap.ker π_UR → Matrix (Fin n) (Fin n) K) h))
      exact LinearMap.finrank_le_finrank_of_injective hinj
    have hrnU := LinearMap.finrank_range_add_finrank_ker π_U
    rw [hrgU] at hrnU
    have hU_le : finrank K U ≤ n * n := by have h := Submodule.finrank_le U; rwa [finrank_matrix_fin] at h
    omega
  have hstage1 : r * s - finrank K U_UR < (r - c + 1) * (s - w + 1) := by
    have hsw1 : s - w + 1 = a + 1 := by dsimp only [w]; omega
    rw [hrc1, hsw1]
    exact lt_of_le_of_lt hUUR_codim (Nat.lt_mul_div_succ h₀ hD_pos)
  obtain ⟨P₀, T₀, Φ₀, hΦ₀_in, hP₀Φ₀T₀⟩ := rect_row_filtration_sharp hw_pos hw_le_s hc_le_r U_UR hstage1
  -- Linear lift `Φ_A : Mat_{c × w} →ₗ Mat_n` into `U` via standard matrix basis!
  have hbasis_lift : ∀ (i : Fin c) (j : Fin w), ∃ A : Matrix (Fin n) (Fin n) K,
      A ∈ U ∧ π_UR A = Φ₀ (Matrix.single i j (1 : K)) := fun i j => hΦ₀_in (Matrix.single i j (1 : K))
  choose liftA hliftA_U hliftA_π using hbasis_lift
  let Φ_A : Matrix (Fin c) (Fin w) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => ∑ i : Fin c, ∑ j : Fin w, X i j • liftA i j
      map_add' := fun X₁ X₂ => by
        simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun t X => by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  have hΦA_in : ∀ X, Φ_A X ∈ U := fun X => by
    change ∑ i : Fin c, ∑ j : Fin w, X i j • liftA i j ∈ U
    exact U.sum_mem fun i _ => U.sum_mem fun j _ => U.smul_mem _ (hliftA_U i j)
  have hΦA_π : ∀ X, π_UR (Φ_A X) = Φ₀ X := fun X => by
    have hX_decomp : X = ∑ i : Fin c, ∑ j : Fin w, X i j • Matrix.single i j (1 : K) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [Matrix.single]
        · intro j' _ hj'; simp [Matrix.single, hj']
        · intro hm; exact absurd (Finset.mem_univ j) hm
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ => ?_
        simp [Matrix.single, hi']
      · intro hm; exact absurd (Finset.mem_univ i) hm
    calc π_UR (Φ_A X) = ∑ i : Fin c, ∑ j : Fin w, X i j • π_UR (liftA i j) := by
            simp only [Φ_A, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
      _ = ∑ i : Fin c, ∑ j : Fin w, X i j • Φ₀ (Matrix.single i j (1 : K)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hliftA_π i j]
      _ = Φ₀ (∑ i : Fin c, ∑ j : Fin w, X i j • Matrix.single i j (1 : K)) := by
            simp only [map_sum, map_smul]
      _ = Φ₀ X := by rw [← hX_decomp]
  -- Pad `P₀` on the left (`cols < r`) and `T₀` on the bottom (`rows ≥ r`), forcing `P * T = 0`!
  let P : Matrix (Fin c) (Fin n) K :=
    Matrix.of fun i k => if h : k.1 < r then P₀ i ⟨k.1, h⟩ else 0
  let T : Matrix (Fin n) (Fin w) K :=
    Matrix.of fun k j => if h : r ≤ k.1 then T₀ ⟨k.1 - r, by omega⟩ j else 0
  have hPT_zero : P * T = 0 := by
    ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.1 < r
    · have hnot : ¬ r ≤ k.1 := by omega
      simp [T, hnot]
    · simp [P, hk]
  have hPAT : ∀ A : Matrix (Fin n) (Fin n) K, P * A * T = P₀ * π_UR A * T₀ := by
    intro A; ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have h1 : ∑ l : Fin n, (P * A) i l * T l j =
        ∑ l' : Fin s, (P * A) i ⟨r + l'.1, by omega⟩ * T₀ l' j := by
      calc ∑ l : Fin n, (P * A) i l * T l j
          = ∑ l ∈ Finset.univ.filter (fun l : Fin n => r ≤ l.1), (P * A) i l * T l j := by
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
              simp [T, hl]
        _ = ∑ l' : Fin s, (P * A) i ⟨r + l'.1, by omega⟩ * T₀ l' j := by
              refine Finset.sum_bij (fun l hl => ⟨l.1 - r, by omega⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro l₁ hl₁ l₂ hl₂ h
                have h1' : r ≤ l₁.1 := (Finset.mem_filter.mp hl₁).2
                have h2' : r ≤ l₂.1 := (Finset.mem_filter.mp hl₂).2
                have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
              · intro l' _; refine ⟨⟨r + l'.1, by omega⟩, by simp, Fin.ext (by simp)⟩
              · intro l hl
                have hge : r ≤ l.1 := (Finset.mem_filter.mp hl).2
                have heq : (⟨r + (l.1 - r), by omega⟩ : Fin n) = l := Fin.ext (by dsimp only; omega)
                simp only [T, Matrix.of_apply, hge, ↓reduceDIte, heq]
    rw [h1]
    refine Finset.sum_congr rfl fun l' _ => congrArg (· * T₀ l' j) ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]
    calc ∑ k : Fin n, P i k * A k ⟨r + l'.1, by omega⟩
        = ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < r), P i k * A k ⟨r + l'.1, by omega⟩ := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            simp [P, hk]
      _ = ∑ k' : Fin r, P₀ i k' * π_UR A k' l' := by
            refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro k' _; refine ⟨⟨k'.1, by omega⟩, by simp [k'.isLt], Fin.ext rfl⟩
            · intro k hk
              have hlt : k.1 < r := (Finset.mem_filter.mp hk).2
              simp only [P, Matrix.of_apply, hlt, ↓reduceDIte]
              rfl
  have hPΦAT : ∀ X : Matrix (Fin c) (Fin w) K, P * Φ_A X * T = X := fun X => by
    rw [hPAT, hΦA_π, hP₀Φ₀T₀]
  -- Stage 2: Pull `U` back along `C ↦ T * C` and extract `Q, M_left, Ψ_C`!
  let mulT : Matrix (Fin w) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun C => T * C
      map_add' := fun C₁ C₂ => Matrix.mul_add T C₁ C₂
      map_smul' := fun t C => Matrix.mul_smul T t C }
  have hmulT_inj : Function.Injective mulT := by
    rw [injective_iff_map_eq_zero]; intro C hTC; change T * C = 0 at hTC
    ext r' j
    let i₀ : Fin c := ⟨0, hc_pos⟩
    let Z : Matrix (Fin c) (Fin w) K := Matrix.single i₀ r' (1 : K)
    have hZC0 : Z * C = 0 := by
      calc Z * C = (P * Φ_A Z * T) * C := by rw [hPΦAT Z]
        _ = P * Φ_A Z * (T * C) := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hTC, Matrix.mul_zero]
    have hent : (Z * C) i₀ j = C r' j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single r']
      · simp [Z, Matrix.single]
      · intro r'' _ hne; simp [Z, Matrix.single, hne.symm]
      · intro hm; exact absurd (Finset.mem_univ r') hm
    rw [← hent, hZC0]; rfl
  let W_C : Submodule K (Matrix (Fin w) (Fin n) K) := U.comap mulT
  have hWC_dim : w * n ≤ finrank K W_C + h₀ := by
    let fWC : W_C →ₗ[K] ↥(U ⊓ LinearMap.range mulT) :=
      { toFun := fun C => ⟨mulT C.1, C.2, C.1, rfl⟩
        map_add' := fun _ _ => Subtype.ext (map_add mulT _ _)
        map_smul' := fun t _ => Subtype.ext (map_smul mulT t _) }
    let eWC : W_C ≃ₗ[K] ↥(U ⊓ LinearMap.range mulT) :=
      LinearEquiv.ofBijective fWC
        ⟨fun C₁ C₂ h => Subtype.ext (hmulT_inj (congrArg Subtype.val h)),
         fun ⟨M, hMU, C, hCM⟩ => ⟨⟨C, by change mulT C ∈ U; rwa [hCM]⟩, Subtype.ext hCM⟩⟩
    have hrange_dim : finrank K (LinearMap.range mulT) = w * n := by
      rw [LinearMap.finrank_range_of_inj hmulT_inj, finrank_matrix_fin]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.range mulT)
    have hsup_le : finrank K ↥(U ⊔ LinearMap.range mulT) ≤ n * n := by
      have h1 := Submodule.finrank_le (U ⊔ LinearMap.range mulT); rwa [finrank_matrix_fin] at h1
    have hU_le : finrank K U ≤ n * n := by have h1 := Submodule.finrank_le U; rwa [finrank_matrix_fin] at h1
    rw [hrange_dim, ← eWC.finrank_eq] at hsup; omega
  let transpEquiv : Matrix (Fin w) (Fin n) K ≃ₗ[K] Matrix (Fin n) (Fin w) K :=
    { toFun := fun C => Cᵀ, invFun := fun M => Mᵀ
      map_add' := fun _ _ => Matrix.transpose_add _ _
      map_smul' := fun _ _ => Matrix.transpose_smul _ _
      left_inv := fun _ => Matrix.transpose_transpose _
      right_inv := fun _ => Matrix.transpose_transpose _ }
  let W_CT : Submodule K (Matrix (Fin n) (Fin w) K) := W_C.map transpEquiv.toLinearMap
  have hWCT_dim : finrank K W_CT = finrank K W_C := transpEquiv.finrank_map_eq W_C
  have hstage2 : n * w - finrank K W_CT < (n - c + 1) * (w - c + 1) := by
    have hcodim_WCT : n * w - finrank K W_CT ≤ h₀ := by rw [hWCT_dim, mul_comm n w]; omega
    have h2D_le : 2 * D ≤ n - c + 1 := by omega
    have hDa_le_wc : D - a ≤ w - c + 1 := by dsimp only [w]; omega
    have hDa_mul : D * a ≤ h₀ := Nat.mul_div_le h₀ D
    have h2Da : 2 * D * a = 2 * (D * a) := by ring
    have h2DD_split : 2 * D * a + 2 * D * (D - a) = 2 * (D * D) := by
      calc 2 * D * a + 2 * D * (D - a) = 2 * D * (a + (D - a)) := by rw [← mul_add]
        _ = 2 * D * D := by rw [Nat.add_sub_cancel' (le_of_lt ha_lt_D)]
        _ = 2 * (D * D) := by ring
    have hh0_lt : h₀ < 2 * D * (D - a) := by omega
    exact lt_of_le_of_lt hcodim_WCT (lt_of_lt_of_le hh0_lt (Nat.mul_le_mul h2D_le hDa_le_wc))
  obtain ⟨QT, MLT, Ψ_CT, hΨCT_in, hQTΨMLT⟩ := rect_row_filtration_sharp hc_pos hc_le_w hc_le_n W_CT hstage2
  let Q : Matrix (Fin n) (Fin c) K := QTᵀ
  let M_left : Matrix (Fin c) (Fin w) K := MLTᵀ
  let Ψ_C : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin w) (Fin n) K :=
    { toFun := fun Y => (Ψ_CT Yᵀ)ᵀ
      map_add' := fun Y₁ Y₂ => by rw [Matrix.transpose_add, map_add, Matrix.transpose_add]
      map_smul' := fun t Y => by rw [Matrix.transpose_smul, map_smul, Matrix.transpose_smul]; rfl }
  have hΨC_in_WC : ∀ Y, Ψ_C Y ∈ W_C := fun Y => by
    rcases hΨCT_in Yᵀ with ⟨C, hC, hCT⟩
    have heq : Ψ_C Y = C := by change (Ψ_CT Yᵀ)ᵀ = C; rw [← hCT]; exact Matrix.transpose_transpose C
    rwa [heq]
  have hMΨQ : ∀ Y, M_left * Ψ_C Y * Q = Y := fun Y => by
    calc M_left * Ψ_C Y * Q = MLTᵀ * (Ψ_CT Yᵀ)ᵀ * QTᵀ := rfl
      _ = (QT * (Ψ_CT Yᵀ * MLT))ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (QT * Ψ_CT Yᵀ * MLT)ᵀ := by rw [Matrix.mul_assoc]
      _ = (Yᵀ)ᵀ := by rw [hQTΨMLT Yᵀ]
      _ = Y := Matrix.transpose_transpose Y
  let Φ₁ : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => Φ_A (X * M_left)
      map_add' := fun X₁ X₂ => by rw [Matrix.add_mul, map_add]
      map_smul' := fun t X => by rw [Matrix.smul_mul, map_smul]; rfl }
  let Φ₂ : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun Y => T * Ψ_C Y
      map_add' := fun Y₁ Y₂ => by rw [map_add, Matrix.mul_add]
      map_smul' := fun t Y => by rw [map_smul, Matrix.mul_smul]; rfl }
  refine ⟨Φ₁, Φ₂, P, Q, fun X => hΦA_in (X * M_left), fun Y => hΨC_in_WC Y, fun X Y => ?_⟩
  have hterm1 : P * (Φ₁ X * Φ₂ Y) * Q = X * Y := by
    calc P * (Φ₁ X * Φ₂ Y) * Q = P * (Φ_A (X * M_left) * (T * Ψ_C Y)) * Q := rfl
      _ = (P * Φ_A (X * M_left) * T) * (Ψ_C Y * Q) := by simp [Matrix.mul_assoc]
      _ = (X * M_left) * (Ψ_C Y * Q) := by rw [hPΦAT (X * M_left)]
      _ = X * (M_left * Ψ_C Y * Q) := by simp [Matrix.mul_assoc]
      _ = X * Y := by rw [hMΨQ Y]
  have hterm2 : P * (Φ₂ Y * Φ₁ X) * Q = 0 := by
    calc P * (Φ₂ Y * Φ₁ X) * Q = P * ((T * Ψ_C Y) * Φ₁ X) * Q := rfl
      _ = (P * T) * (Ψ_C Y * Φ₁ X * Q) := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [hPT_zero, Matrix.zero_mul]
  rw [Matrix.mul_add, Matrix.add_mul, hterm1, hterm2, add_zero]

/-- **`[FRONT B1 UPGRADE — OFF-DIAGONAL DIAGONAL EXTRACTION BEYOND h = n² UP TO (5/4) n²]`:**
Over EVERY field `K`, for ANY `n, h₀ : ℕ` and ANY subspace `U ≤ Mat_n(K)` with `codim U ≤ h₀`
(so the diagonal embedding `W_diag = {(A, A) | A ∈ U} ≤ Mat_n(K)²` has total codimension
`n² + codim U ≤ n² + h₀`, strictly `> n²` whenever `U` is proper), pulling `U` back along the
standard off-diagonal squaring embedding `J(A, B) = [[0, A], [B, 0]]` (`m = n / 2`, zero-padded
for odd `n`) and applying `Track23.polarized_sharp_square_extraction` extracts exact
`MM_{n / 2 - Nat.sqrt h₀}` via `P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y` with `Φ₁ X, Φ₂ Y ∈ U`.
The extracted size is strictly positive iff `h₀ < (n / 2)^2` (asymptotic rate `1/4`, total diagonal
codimension asymptotically up to `(5/4) n²`). -/
theorem offdiag_diagonal_extraction_beyond_nsq {K : Type*} [Field K] {n h₀ : ℕ}
    (U : Submodule K (Matrix (Fin n) (Fin n) K))
    (hcodim : n * n - finrank K U ≤ h₀) :
    let c := n / 2 - Nat.sqrt h₀
    ∃ (Φ₁ Φ₂ : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin c) (Fin n) K)
      (Q : Matrix (Fin n) (Fin c) K),
      (∀ X, Φ₁ X ∈ U) ∧
      (∀ Y, Φ₂ Y ∈ U) ∧
      (∀ X Y, P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y) := by
  intro c
  let m : ℕ := n / 2
  have h2m : m + m ≤ n := by dsimp only [m]; omega
  let J : (Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K) →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun AB => Matrix.of fun i j =>
        if h1 : i.1 < m ∧ m ≤ j.1 ∧ j.1 < m + m then AB.1 ⟨i.1, h1.1⟩ ⟨j.1 - m, by omega⟩
        else if h2 : m ≤ i.1 ∧ i.1 < m + m ∧ j.1 < m then AB.2 ⟨i.1 - m, by omega⟩ ⟨j.1, h2.2.2⟩
        else 0
      map_add' := fun AB₁ AB₂ => by
        ext i j; simp only [Matrix.add_apply, Matrix.of_apply, Prod.fst_add, Prod.snd_add]
        split_ifs <;> simp
      map_smul' := fun s AB => by
        ext i j; simp only [Matrix.smul_apply, Matrix.of_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        split_ifs <;> simp }
  have hJ_ur : ∀ (A B : Matrix (Fin m) (Fin m) K) (i j : Fin m),
      J (A, B) ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩ = A i j := fun A B i j => by
    have hc : i.1 < m ∧ m ≤ m + j.1 ∧ m + j.1 < m + m := ⟨i.isLt, by omega, by omega⟩
    simp only [J, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, dite_eq_left hc, Nat.add_sub_cancel_left, Fin.eta]
  have hJ_ll : ∀ (A B : Matrix (Fin m) (Fin m) K) (i j : Fin m),
      J (A, B) ⟨m + i.1, by omega⟩ ⟨j.1, by omega⟩ = B i j := fun A B i j => by
    have hnc : ¬ (m + i.1 < m ∧ m ≤ j.1 ∧ j.1 < m + m) := by omega
    have hc : m ≤ m + i.1 ∧ m + i.1 < m + m ∧ j.1 < m := ⟨by omega, by omega, j.isLt⟩
    simp only [J, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, dite_eq_right hnc, dite_eq_left hc,
      Nat.add_sub_cancel_left, Fin.eta]
  have hJ_inj : Function.Injective J := by
    rw [injective_iff_map_eq_zero]; rintro ⟨A, B⟩ h0
    apply Prod.ext <;> ext i j
    · simpa [hJ_ur] using congrFun (congrFun h0 ⟨i.1, by omega⟩) ⟨m + j.1, by omega⟩
    · simpa [hJ_ll] using congrFun (congrFun h0 ⟨m + i.1, by omega⟩) ⟨j.1, by omega⟩
  let V : Submodule K (Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K) := U.comap J
  have hcodimV : (m * m + m * m) - finrank K V ≤ h₀ := by
    let eV : V ≃ₗ[K] ↥(U ⊓ LinearMap.range J) := LinearEquiv.ofBijective
      ({ toFun := fun x => ⟨J x.1, x.2, x.1, rfl⟩
         map_add' := fun _ _ => Subtype.ext (map_add J _ _)
         map_smul' := fun s _ => Subtype.ext (map_smul J s _) } : V →ₗ[K] ↥(U ⊓ LinearMap.range J))
      ⟨fun _ _ h => Subtype.ext (hJ_inj (congrArg Subtype.val h)),
       fun ⟨M, hMU, AB, hAB⟩ => ⟨⟨AB, by change J AB ∈ U; rwa [hAB]⟩, Subtype.ext hAB⟩⟩
    have hrg : finrank K (LinearMap.range J) = m * m + m * m := by
      rw [LinearMap.finrank_range_of_inj hJ_inj, Module.finrank_prod, finrank_matrix_fin]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.range J)
    have hsup_le : finrank K ↥(U ⊔ LinearMap.range J) ≤ n * n := by
      have h := Submodule.finrank_le (U ⊔ LinearMap.range J); rwa [finrank_matrix_fin] at h
    have hU_le : finrank K U ≤ n * n := by have h := Submodule.finrank_le U; rwa [finrank_matrix_fin] at h
    rw [hrg, ← eV.finrank_eq] at hsup; omega
  obtain ⟨ΦA, ΦB, Λ, P₀, Q₀, hMem, hEx⟩ := polarized_sharp_square_extraction V hcodimV
  let Φ₁ : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    J.comp ((LinearMap.inl K (Matrix (Fin m) (Fin m) K) (Matrix (Fin m) (Fin m) K)).comp ΦA)
  let Φ₂ : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    J.comp (LinearMap.prod (Λ.comp ΦB) ΦB)
  let P : Matrix (Fin c) (Fin n) K := Matrix.of fun i k => if h : k.1 < m then P₀ i ⟨k.1, h⟩ else 0
  let Q : Matrix (Fin n) (Fin c) K := Matrix.of fun k j => if h : k.1 < m then Q₀ ⟨k.1, h⟩ j else 0
  refine ⟨Φ₁, Φ₂, P, Q, fun X => by simpa [Φ₁, V] using hMem X 0,
    fun Y => by simpa [Φ₂, V] using hMem 0 Y, fun X Y => ?_⟩
  have hsum_lt : ∀ (f : Fin n → K), (∀ k : Fin n, ¬ k.1 < m → f k = 0) →
      ∑ k : Fin n, f k = ∑ k : Fin m, f ⟨k.1, by omega⟩ := fun f hf => by
    rw [← Finset.sum_subset (Finset.filter_subset (fun k : Fin n => k.1 < m) Finset.univ)
      (fun k _ hk => hf k (by simpa using hk))]
    exact Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun k' _ => ⟨⟨k'.1, by omega⟩, by simp [k'.isLt], Fin.ext rfl⟩) (fun _ _ => rfl)
  have hsum_mid : ∀ (f : Fin n → K), (∀ k : Fin n, ¬ (m ≤ k.1 ∧ k.1 < m + m) → f k = 0) →
      ∑ k : Fin n, f k = ∑ r : Fin m, f ⟨m + r.1, by omega⟩ := fun f hf => by
    rw [← Finset.sum_subset (Finset.filter_subset (fun k : Fin n => m ≤ k.1 ∧ k.1 < m + m) Finset.univ)
      (fun k _ hk => hf k (by simpa using hk))]
    exact Finset.sum_bij (fun k hk => ⟨k.1 - m, by have := (Finset.mem_filter.mp hk).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ h => by
        have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2
        have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))
      (fun r _ => ⟨⟨m + r.1, by omega⟩, by simp [r.isLt], Fin.ext (by simp)⟩)
      (fun k hk => by
        have hkr := (Finset.mem_filter.mp hk).2
        congr 1; exact Fin.ext (by dsimp only; omega))
  have hTL_mul : ∀ (A C B : Matrix (Fin m) (Fin m) K) (i j : Fin m),
      (J (A, 0) * J (C, B)) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = (A * B) i j := fun A C B i j => by
    rw [Matrix.mul_apply, Matrix.mul_apply, hsum_mid]
    · exact Finset.sum_congr rfl fun r _ => by rw [hJ_ur, hJ_ll]
    · intro k hk
      have h1 : ¬ (i.1 < m ∧ m ≤ k.1 ∧ k.1 < m + m) := fun h => hk h.2
      have h2 : ¬ (m ≤ i.1 ∧ i.1 < m + m ∧ k.1 < m) := by omega
      have hJ0 : J (A, 0) ⟨i.1, by omega⟩ k = 0 := by
        simp only [J, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, dite_eq_right h1, dite_eq_right h2]
      rw [hJ0, zero_mul]
  have hTL_rev : ∀ (A C B : Matrix (Fin m) (Fin m) K) (i j : Fin m),
      (J (C, B) * J (A, 0)) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = 0 := fun A C B i j => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hnc1 : ¬ (k.1 < m ∧ m ≤ j.1 ∧ j.1 < m + m) := by omega
    have hJ0 : J (A, 0) k ⟨j.1, by omega⟩ = 0 := by
      simp only [J, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, dite_eq_right hnc1]; split_ifs <;> rfl
    rw [hJ0, mul_zero]
  have hPMQ : ∀ M : Matrix (Fin n) (Fin n) K,
      P * M * Q = P₀ * (Matrix.of fun i j : Fin m => M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) * Q₀ := by
    intro M; ext i j; rw [Matrix.mul_apply, Matrix.mul_apply, hsum_lt _ (fun l hl => by simp [Q, hl])]
    refine Finset.sum_congr rfl fun l' _ => ?_
    simp only [Q, Matrix.of_apply, dite_eq_left l'.isLt]
    congr 1; rw [Matrix.mul_apply, Matrix.mul_apply, hsum_lt _ (fun k hk => by simp [P, hk])]
    exact Finset.sum_congr rfl fun k' _ => by simp [P, k'.isLt]
  rw [hPMQ]
  have hblock : (Matrix.of fun i j : Fin m => (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) =
      ΦA X * ΦB Y := by
    ext i j
    change (J (ΦA X, 0) * J (Λ (ΦB Y), ΦB Y)) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ +
      (J (Λ (ΦB Y), ΦB Y) * J (ΦA X, 0)) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = (ΦA X * ΦB Y) i j
    rw [hTL_mul, hTL_rev, add_zero]
  rw [hblock, hEx X Y]

/-- **`[WALL 30D (PART 2) — DIAGONAL NILPOTENT ANNIHILATION AT h₀ = ⌈3 n² / 4⌉]`:**
Over EVERY field `K` and for EVERY `n : ℕ`, the upper-right strictly nilpotent block
`U_nil ≤ Mat_n(K)` has exact codimension `n² - (n / 2) * (n - n / 2)` (`≈ 3 n² / 4`, corresponding
to total diagonal codimension `≈ (7/4) n²` inside `Mat_n(K)²`) and satisfies **`A₁ * A₂ = 0`** and
**`A₁ * A₂ + A₂ * A₁ = 0`** identically for all `A₁, A₂ ∈ U_nil`. -/
theorem wall30D_diagonal_nilpotent_annihilation (K : Type*) [Field K] (n : ℕ) :
    ∃ U_nil : Submodule K (Matrix (Fin n) (Fin n) K),
      n * n - finrank K U_nil = n * n - (n / 2) * (n - n / 2) ∧
      ∀ A₁ ∈ U_nil, ∀ A₂ ∈ U_nil, A₁ * A₂ = 0 ∧ A₁ * A₂ + A₂ * A₁ = 0 := by
  let r := n / 2
  let s := n - r
  let U_nil : Submodule K (Matrix (Fin n) (Fin n) K) :=
    { carrier := {A | ∀ (i j : Fin n), ¬ (i.1 < r ∧ r ≤ j.1) → A i j = 0}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun h1 h2 i j h => by simp [h1 i j h, h2 i j h]
      smul_mem' := fun c _ h1 i j h => by simp [h1 i j h] }
  let eU : U_nil ≃ₗ[K] Matrix (Fin r) (Fin s) K :=
    { toFun := fun A i j => A.1 ⟨i.1, by omega⟩ ⟨r + j.1, by omega⟩
      invFun := fun M => ⟨fun i j => if h : i.1 < r ∧ r ≤ j.1 then M ⟨i.1, h.1⟩ ⟨j.1 - r, by omega⟩ else 0,
        fun i j hnot => by simp [hnot]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun A => Subtype.ext (by
        ext i j; by_cases h : i.1 < r ∧ r ≤ j.1
        · have hj : (⟨r + (j.1 - r), by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
          change (if h' : i.1 < r ∧ r ≤ j.1 then A.1 ⟨i.1, by omega⟩ ⟨r + (j.1 - r), by omega⟩ else 0) = A.1 i j
          rw [dite_eq_left h, hj]
        · simp [h, A.2 i j h])
      right_inv := fun M => by
        ext i j
        have hcond : i.1 < r ∧ r ≤ r + j.1 := ⟨i.isLt, Nat.le_add_right r j.1⟩
        simp only [hcond, and_self, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta] }
  have hdim : finrank K U_nil = r * s := by rw [eU.finrank_eq, finrank_matrix_fin]
  refine ⟨U_nil, by rw [hdim], fun A₁ h1 A₂ h2 => ?_⟩
  have hmul0 : ∀ X ∈ U_nil, ∀ Y ∈ U_nil, X * Y = 0 := fun X hX Y hY => by
    ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.1 < r
    · rw [hX i k (by omega), zero_mul]
    · rw [hY k j (by omega), mul_zero]
  have h12 := hmul0 A₁ h1 A₂ h2
  have h21 := hmul0 A₂ h2 A₁ h1
  exact ⟨h12, by rw [h12, h21, add_zero]⟩

/-- Boolean matrix squaring `f2MatSq n : 𝔽₂^{n²} → 𝔽₂^{n²}`, mapping `A ↦ A * A` over `𝔽₂`. -/
def f2MatSq (n : ℕ) (x : Fin (n * n) → Bool) : Fin (n * n) → Bool :=
  f2MM n (fun idx => if h : idx.1 < n * n then x ⟨idx.1, h⟩ else x ⟨idx.1 - n * n, by omega⟩)

lemma boolToZ2_f2MatSq_flatten {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    boolToZ2 (f2MatSq n (fun k => z2ToBool (matRectFlattenEquivK (ZMod 2) n n A k)) (matIdx i j)) =
      (A * A) i j := by
  have heq : (fun idx : Fin (n * n + n * n) =>
      if h : idx.1 < n * n then z2ToBool (matRectFlattenEquivK (ZMod 2) n n A ⟨idx.1, h⟩)
      else z2ToBool (matRectFlattenEquivK (ZMod 2) n n A ⟨idx.1 - n * n, by omega⟩)) =
      (fun idx => z2ToBool (packMatPair n (A, A) idx)) := by
    funext idx; by_cases h : idx.1 < n * n <;> simp [packMatPair, packMatRectPair, h]
  unfold f2MatSq
  rw [heq]
  exact boolToZ2_f2MM_packMatPair A A i j

/-- Private bridge: any anticommutator `MM_c` extraction on `U ≤ Mat_n(𝔽₂)` (`codim U ≤ cubicSpanDim`)
yields `f2MMTensorRank c ≤ 3150 * C.mcSize` for any degree-3 circuit computing `f2MatSq n`. -/
private lemma matsq_tensor_rank_of_anticomm_extraction {n c : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (hdeg3 : IsDegLeProgram 3 C.program)
    (hextract : ∀ U : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)),
      n * n - finrank (ZMod 2) U ≤ cubicSpanDim C.program →
      ∃ (Φ₁ Φ₂ : Matrix (Fin c) (Fin c) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
        (P : Matrix (Fin c) (Fin n) (ZMod 2))
        (Q : Matrix (Fin n) (Fin c) (ZMod 2)),
        (∀ X, Φ₁ X ∈ U) ∧ (∀ Y, Φ₂ Y ∈ U) ∧
        (∀ X Y, P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y)) :
    f2MMTensorRank c ≤ 3150 * C.mcSize := by
  have hdeg3_top : ∀ i : Fin (n * n + C.mcSize),
      IsDegLe 3 (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n) → ZMod 2)) => C.program.wireZ2 i x.1) :=
    fun i => isDegLe_comp_linear (⊤ : Submodule (ZMod 2) (Fin (n * n) → ZMod 2)).subtype (hdeg3 i)
  obtain ⟨W, _, hcodimW, G, H, hspan⟩ :=
    deg3_non_erasure_one_cut_peeling C.program (cubicSpanDim C.program) ⊤ rfl hdeg3_top
  rw [finrank_top, Module.finrank_fin_fun] at hcodimW
  let eFlat := matRectFlattenEquivK (ZMod 2) n n
  let U : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) := W.comap eFlat.toLinearMap
  have hdimU : finrank (ZMod 2) U = finrank (ZMod 2) W := by
    have hmap : U.map eFlat.toLinearMap = W := Submodule.map_comap_eq_self (by
      rw [LinearMap.range_eq_top.mpr eFlat.surjective]; exact le_top)
    rw [← hmap, eFlat.finrank_map_eq]
  have hcodimU : n * n - finrank (ZMod 2) U ≤ cubicSpanDim C.program := by rw [hdimU]; exact hcodimW
  obtain ⟨Φ₁, Φ₂, P, Q, hΦ₁U, hΦ₂U, hanti⟩ := hextract U hcodimU
  -- For every output coordinate `(i, j)`, express `polarForm (out_{ij})` in the span of `G r · H r`!
  have hout_span : ∀ i j : Fin n, ∃ coeff : Fin (3150 * C.mcSize) → ZMod 2,
      ∀ x y : W, polarForm (fun z : W =>
        boolToZ2 (f2MatSq n (fun k => z2ToBool (z.1 k)) (matIdx i j))) x y =
        ∑ r : Fin (3150 * C.mcSize), coeff r * (G r x * H r y) := by
    intro i j
    choose cW hcW using hspan
    let mask := (C.outputs (matIdx i j)).mask
    refine ⟨fun r => ∑ w : Fin (n * n + C.mcSize), boolToZ2 (mask w) * cW w r, fun x y => ?_⟩
    have hout_eq : (fun z : W => boolToZ2 (f2MatSq n (fun k => z2ToBool (z.1 k)) (matIdx i j))) =
        fun z : W => boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + C.mcSize), boolToZ2 (mask w) * C.program.wireZ2 w z.1 := by
      funext z
      have hc := congrFun (hcomp (fun k => z2ToBool (z.1 k))) (matIdx i j)
      rw [← hc]
      change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (z.1 k)))) = _
      simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2, mask]
    rw [hout_eq]
    have hsplit : (fun z : W => boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + C.mcSize), boolToZ2 (mask w) * C.program.wireZ2 w z.1) =
        (fun _ => boolToZ2 (C.outputs (matIdx i j)).const) +
        (fun z : W => ∑ w : Fin (n * n + C.mcSize), boolToZ2 (mask w) * C.program.wireZ2 w z.1) := rfl
    rw [hsplit, polarForm_add_fn, polarForm_const, zero_add]
    have hsum_pf : polarForm (fun z : W => ∑ w : Fin (n * n + C.mcSize), boolToZ2 (mask w) * C.program.wireZ2 w z.1) x y =
        ∑ w : Fin (n * n + C.mcSize), boolToZ2 (mask w) * polarForm (fun z : W => C.program.wireZ2 w z.1) x y := by
      unfold polarForm
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [hsum_pf]
    calc ∑ w : Fin (n * n + C.mcSize), boolToZ2 (mask w) * polarForm (fun z : W => C.program.wireZ2 w z.1) x y
        = ∑ w : Fin (n * n + C.mcSize), boolToZ2 (mask w) * ∑ r : Fin (3150 * C.mcSize), cW w r * (G r x * H r y) := by
            refine Finset.sum_congr rfl fun w _ => congrArg _ (hcW w x y)
      _ = ∑ w : Fin (n * n + C.mcSize), ∑ r : Fin (3150 * C.mcSize), (boolToZ2 (mask w) * cW w r) * (G r x * H r y) := by
            refine Finset.sum_congr rfl fun w _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r : Fin (3150 * C.mcSize), ∑ w : Fin (n * n + C.mcSize), (boolToZ2 (mask w) * cW w r) * (G r x * H r y) :=
            Finset.sum_comm
      _ = ∑ r : Fin (3150 * C.mcSize), (∑ w : Fin (n * n + C.mcSize), boolToZ2 (mask w) * cW w r) * (G r x * H r y) := by
            refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
  choose coeff hcoeff using hout_span
  -- Assemble exact `MMRectBilinearDecomp (ZMod 2) c c c (3150 * C.mcSize)`!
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
          dsimp only
          rw [hadd, h0]
          change boolToZ2 (f2MatSq n (fun k => z2ToBool (eFlat (Φ₁ E1 + Φ₂ E2) k)) (matIdx p q)) +
            boolToZ2 (f2MatSq n (fun k => z2ToBool (eFlat (Φ₁ E1) k)) (matIdx p q)) +
            boolToZ2 (f2MatSq n (fun k => z2ToBool (eFlat (Φ₂ E2) k)) (matIdx p q)) +
            boolToZ2 (f2MatSq n (fun k => z2ToBool (eFlat 0 k)) (matIdx p q)) = _
          rw [boolToZ2_f2MatSq_flatten, boolToZ2_f2MatSq_flatten, boolToZ2_f2MatSq_flatten,
            boolToZ2_f2MatSq_flatten]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_zero, Matrix.add_apply, Matrix.zero_apply, add_zero]
          set t11 := (Φ₁ E1 * Φ₁ E1) p q
          set t12 := (Φ₁ E1 * Φ₂ E2) p q
          set t21 := (Φ₂ E2 * Φ₁ E1) p q
          set t22 := (Φ₂ E2 * Φ₂ E2) p q
          calc (t11 + t21 + (t12 + t22)) + t11 + t22
              = (t11 + t11) + (t22 + t22) + (t12 + t21) := by ring
            _ = t12 + t21 := by simp [zmod2_add_self]
        have hLHS : ∑ r : Fin (3150 * C.mcSize),
              G r xW * H r yW * (∑ p : Fin n, ∑ q : Fin n, P i p * coeff p q r * Q q j) =
            (P * (Φ₁ E1 * Φ₂ E2 + Φ₂ E2 * Φ₁ E1) * Q) i j := by
          calc ∑ r : Fin (3150 * C.mcSize),
                G r xW * H r yW * (∑ p : Fin n, ∑ q : Fin n, P i p * coeff p q r * Q q j)
              = ∑ r : Fin (3150 * C.mcSize), ∑ p : Fin n, ∑ q : Fin n,
                  P i p * (coeff p q r * (G r xW * H r yW)) * Q q j := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
            _ = ∑ p : Fin n, ∑ q : Fin n, P i p *
                  (∑ r : Fin (3150 * C.mcSize), coeff p q r * (G r xW * H r yW)) * Q q j := by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
            _ = ∑ p : Fin n, ∑ q : Fin n, P i p * (Φ₁ E1 * Φ₂ E2 + Φ₂ E2 * Φ₁ E1) p q * Q q j := by
                  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                  rw [← hcoeff p q xW yW, hpf_entry p q]
            _ = (P * (Φ₁ E1 * Φ₂ E2 + Φ₂ E2 * Φ₁ E1) * Q) i j := by
                  rw [Matrix.mul_apply]
                  simp_rw [Matrix.mul_apply, Finset.sum_mul]
                  exact Finset.sum_comm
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

/-- **`[FRONT B1 HEADLINE — DEGREE-3 MATRIX SQUARING VIA OFF-DIAGONAL EMBEDDING (5/4 n²)]`:**
For EVERY `n : ℕ` and EVERY arbitrary-depth degree-3 multiplicative-complexity circuit
`C : MCCircuit (n * n) (n * n)` computing Matrix Squaring `f2MatSq n` (`A ↦ A²` over `𝔽₂`),
combining Track 23's degree-3 peeling with the standard off-diagonal squaring reduction
`J(A, B) = [[0, A], [B, 0]]` and `Track23.polarized_sharp_square_extraction` yields:
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{\lfloor n / 2 \rfloor - \lfloor \sqrt{\mathrm{cubicSpanDim}(C)} \rfloor}\right)
  \;\le\; 3150 \cdot \mathrm{mcSize}(C). $$
The extracted size is strictly positive iff `cubicSpanDim C.program < (n / 2)^2` (asymptotic rate
`1/4`, total diagonal codimension `n² + codim(U)` asymptotically up to `(5/4) n²`). -/
theorem track30_deg3_matsq_sharp_quarter_nsq {n : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (hdeg3 : IsDegLeProgram 3 C.program) :
    f2MMTensorRank (n / 2 - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize :=
  matsq_tensor_rank_of_anticomm_extraction C hcomp hdeg3
    (fun U hU => offdiag_diagonal_extraction_beyond_nsq U hU)

/-- **`[FRONT B1 COMPANION — DEGREE-3 MATRIX SQUARING VIA DIRECT BLOCK-ORTHOGONAL COMPRESSION]`:**
Companion bound via direct `P * T = 0` block-orthogonal compression (`coupled_diagonal_extraction_beyond_nsq`):
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{\lfloor n / 2 \rfloor - \lfloor \sqrt{3 \cdot \mathrm{cubicSpanDim}(C) / 2} \rfloor}\right)
  \;\le\; 3150 \cdot \mathrm{mcSize}(C), $$
strictly positive iff `3 * cubicSpanDim C.program < 2 * (n / 2)^2` (asymptotic rate `1/6`). -/
theorem track30_deg3_matsq_beyond_nsq {n : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (hdeg3 : IsDegLeProgram 3 C.program) :
    f2MMTensorRank (n / 2 - Nat.sqrt (3 * cubicSpanDim C.program / 2)) ≤ 3150 * C.mcSize :=
  matsq_tensor_rank_of_anticomm_extraction C hcomp hdeg3
    (fun U hU => coupled_diagonal_extraction_beyond_nsq U hU)

end FrontB1BeyondCodimN2

/-!
## Section 5: Front B2 — Tight Rank-`r` Affine Degree-4 Peeling (`d₂ + (r - 1) · d₃`)
## & Exact Degree-4 Quarter-Weight Dichotomy Wall (`Wall 30E`)

We close the gap on bounded-rank degree-4 / higher-degree gates and seal the exact rim wall for
unstructured degree-4 quarter-weight dichotomies:

1. **Affine Program Shifting (`shiftProgram`):** Shifting an `MCProgram` by any vector `s : 𝔽₂^N`
   adds `s i` on input wires (gate wires equal `P.wireZ2 i (x + s)`; input wires equal
   `P.wireZ2 i (x + s) + s i`), matching `degQuotDimOn` and `polarForm` of the translated original
   wires (general cubic `polarForm`s change under translation). This composes affine degree-4
   peeling cleanly with `Track23.deg3_non_erasure_one_cut_peeling` and `separable_polarForm_affine_tensor_rank_le`.
2. **Radical-Free Affine Quadratic Collapse (`radical_free_quad_affine_const_codim_le` &
   `tight_symp_half_rank_affine_collapse`):** Every radical-free quadratic of symplectic half-rank
   `≤ r` (both `Arf = 0` and `Arf = 1`!) collapses to a constant on an **affine** subspace `I + s`
   of codimension `≤ r` (saving a full cut over linear codimension `r + 1`), and the class
   `HasTightSympHalfRankLe r` (`HasSympHalfRankLe (r - 1) ∨ (HasSympHalfRankLe r ∧ IsRadicalFree)`)
   is invariant under arbitrary affine restrictions `V + s₀` via evenness of alternating rank!
3. **`track30_tight_rank_bounded_deg4_beyond_track23`:** For every `n : ℕ`, `1 ≤ r`, and every
   circuit `C` computing `f2MM n` with `IsTightRankBoundedAbove3 r C.program`:
   `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + (r - 1) * degQuotDim C.program 3)) ≤ 3150 * C.mcSize`,
   tightening Track 23 (`d₂ + r d₃`, broader factor class) when `d₃ > 0` and Track 12 (`2 d₂ + (r - 1) d₃`,
   multiplier `2` vs `3150`) when `d₂ > 0`. At `r = 1` (`track30_rank2_quad_factor_deg4_zero_d3_penalty`),
   radical-free rank-2 factors incur **ZERO `d₃` penalty**: `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize`!
4. **`wall30E_deg4_quarter_weight_dichotomy`:** For every `k ≥ 1`, the single-AND-gate degree-4
   product `f_k(a, b, c, d) = (∑_{i=1}^k a_i b_i)(∑_{i=1}^k c_i d_i)` on `4 k` variables has
   `IsDegLe 4 f_k`, strictly sub-quarter weight `4 * wtZ2 f_k < 2^(4k)`, resists EVERY affine
   subspace of codimension `< k` from dropping to `IsDegLe 3`, AND has two-argument `polarForm`
   separable rank `≥ k²`. Thus Track 23's `RM(3)` quarter-weight dichotomy has NO degree-4 analogue!
-/

section FrontB2TightDeg4AndWall30E

open Module Submodule

/-! ### 5.1 Affine Shift of `MCProgram` and Affine Degree Quotient Dimension -/

/-- Shift an `MCAffine (N + g)` by adding constants `s j` to the `N` input wires. -/
def shiftAffine {N g : ℕ} (s : Fin N → ZMod 2) (a : MCAffine (N + g)) : MCAffine (N + g) where
  const := z2ToBool (boolToZ2 a.const + ∑ j : Fin N, boolToZ2 (a.mask ⟨j.1, by omega⟩) * s j)
  mask := a.mask

/-- Shift every gate of an `MCProgram N g` by `s : Fin N → ZMod 2`. -/
def shiftProgram {N : ℕ} (s : Fin N → ZMod 2) : ∀ {g : ℕ}, MCProgram N g → MCProgram N g
  | 0, .empty => .empty
  | _ + 1, .gate prev line =>
      .gate (shiftProgram s prev) { lhs := shiftAffine s line.lhs, rhs := shiftAffine s line.rhs }

lemma shiftProgram_wireZ2 {N : ℕ} (s : Fin N → ZMod 2) :
    ∀ {g : ℕ} (P : MCProgram N g) (x : Fin N → ZMod 2),
      (∀ (i : Fin (N + g)) (hi : i.1 < N),
        (shiftProgram s P).wireZ2 i x = P.wireZ2 i (x + s) + s ⟨i.1, hi⟩) ∧
      (∀ (i : Fin (N + g)), N ≤ i.1 →
        (shiftProgram s P).wireZ2 i x = P.wireZ2 i (x + s)) := by
  intro g P
  induction P with
  | empty =>
      intro x
      refine ⟨fun i hi => ?_, fun i _hi => by omega⟩
      have h1 : (shiftProgram s (MCProgram.empty (n := N))).wireZ2 i x = x ⟨i.1, hi⟩ :=
        mcProgram_input_wire_eq _ ⟨i.1, hi⟩ x
      have h2 : (MCProgram.empty (n := N)).wireZ2 i (x + s) = (x + s) ⟨i.1, hi⟩ :=
        mcProgram_input_wire_eq _ ⟨i.1, hi⟩ (x + s)
      rw [h1, h2, Pi.add_apply, add_assoc, zmod2_add_self]
      exact (add_zero _).symm
  | @gate g prev line ih =>
      intro x
      obtain ⟨ih_in, ih_gate⟩ := ih x
      have heval : ∀ (a : MCAffine (N + g)),
          boolToZ2 (shiftAffine s a).const +
            ∑ j : Fin (N + g), boolToZ2 ((shiftAffine s a).mask j) * (shiftProgram s prev).wireZ2 j x =
          boolToZ2 a.const +
            ∑ j : Fin (N + g), boolToZ2 (a.mask j) * prev.wireZ2 j (x + s) := by
        intro a
        have hconst : boolToZ2 (shiftAffine s a).const =
            boolToZ2 a.const + ∑ j : Fin N, boolToZ2 (a.mask ⟨j.1, by omega⟩) * s j := by
          simp [shiftAffine, boolToZ2_z2ToBool]
        rw [hconst]
        change (boolToZ2 a.const + ∑ j : Fin N, boolToZ2 (a.mask ⟨j.1, by omega⟩) * s j) +
            ∑ j : Fin (N + g), boolToZ2 (a.mask j) * (shiftProgram s prev).wireZ2 j x = _
        have hsum_diff :
            ∑ j : Fin (N + g), boolToZ2 (a.mask j) * (shiftProgram s prev).wireZ2 j x =
            (∑ j : Fin (N + g), boolToZ2 (a.mask j) * prev.wireZ2 j (x + s)) +
            (∑ j : Fin (N + g), if h : j.1 < N then boolToZ2 (a.mask j) * s ⟨j.1, h⟩ else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j.1 < N
          · rw [ih_in j hj, dite_eq_left hj]; ring
          · rw [ih_gate j (by omega), dite_eq_right hj, add_zero]
        have hsum_in :
            (∑ j : Fin (N + g), if h : j.1 < N then boolToZ2 (a.mask j) * s ⟨j.1, h⟩ else 0) =
            ∑ j : Fin N, boolToZ2 (a.mask ⟨j.1, by omega⟩) * s j := by
          calc (∑ j : Fin (N + g), if h : j.1 < N then boolToZ2 (a.mask j) * s ⟨j.1, h⟩ else 0)
              = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + g) => j.1 < N),
                  if h : j.1 < N then boolToZ2 (a.mask j) * s ⟨j.1, h⟩ else 0 := by
                  symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  exact dite_eq_right hj
            _ = ∑ j : Fin N, boolToZ2 (a.mask ⟨j.1, by omega⟩) * s j := by
                  refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
                  · intro _ _; exact Finset.mem_univ _
                  · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                  · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
                  · intro j hj
                    have hlt : j.1 < N := (Finset.mem_filter.mp hj).2
                    exact dite_eq_left hlt
        rw [hsum_diff, hsum_in]
        set c0 := boolToZ2 a.const
        set S1 := ∑ j : Fin N, boolToZ2 (a.mask ⟨j.1, by omega⟩) * s j
        set S2 := ∑ j : Fin (N + g), boolToZ2 (a.mask j) * prev.wireZ2 j (x + s)
        calc (c0 + S1) + (S2 + S1) = c0 + S2 + (S1 + S1) := by ring
          _ = c0 + S2 := by rw [zmod2_add_self, add_zero]
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have h1 := mcProgram_input_wire_eq (shiftProgram s (.gate prev line)) ⟨i.1, hi⟩ x
        have h2 := mcProgram_input_wire_eq (.gate prev line) ⟨i.1, hi⟩ (x + s)
        have hidx : (⟨i.1, by omega⟩ : Fin (N + (g + 1))) = i := Fin.ext rfl
        rw [hidx] at h1 h2
        rw [h1, h2, Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
      · by_cases hlt : i.1 < N + g
        · have hi_eq : i = (⟨i.1, hlt⟩ : Fin (N + g)).castSucc := Fin.ext rfl
          rw [hi_eq]
          change (MCProgram.gate (shiftProgram s prev) _).wireZ2 _ x = (MCProgram.gate prev line).wireZ2 _ (x + s)
          rw [mcProgram_wireZ2_castSucc, mcProgram_wireZ2_castSucc]
          exact ih_gate ⟨i.1, hlt⟩ hi
        · have hi_eq : i = Fin.last (N + g) := Fin.ext (by dsimp only [Fin.val_last]; omega)
          rw [hi_eq]
          change (MCProgram.gate (shiftProgram s prev)
            { lhs := shiftAffine s line.lhs, rhs := shiftAffine s line.rhs }).wireZ2 (Fin.last (N + g)) x =
            (MCProgram.gate prev line).wireZ2 (Fin.last (N + g)) (x + s)
          rw [mcProgram_wireZ2_last, mcProgram_wireZ2_last, heval line.lhs, heval line.rhs]

lemma shiftProgram_wireZ2_diff_const {N g : ℕ} (s : Fin N → ZMod 2) (P : MCProgram N g)
    (i : Fin (N + g)) :
    ∃ c : ZMod 2, ∀ x : Fin N → ZMod 2, (shiftProgram s P).wireZ2 i x = P.wireZ2 i (x + s) + c := by
  by_cases hi : i.1 < N
  · exact ⟨s ⟨i.1, hi⟩, fun x => (shiftProgram_wireZ2 s P x).1 i hi⟩
  · exact ⟨0, fun x => by rw [add_zero]; exact (shiftProgram_wireZ2 s P x).2 i (by omega)⟩

/-- Degree-`> d` wire quotient dimension of `P` on an affine subspace `V + s`. -/
noncomputable def degQuotDimOnAffine {N m : ℕ} (P : MCProgram N m) (d : ℕ)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (s : Fin N → ZMod 2) : ℕ :=
  finrank (ZMod 2) (Submodule.span (ZMod 2)
    (Set.range fun i : Fin (N + m) =>
      Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i (x.1 + s))))

lemma degQuotDimOnAffine_zero {N m : ℕ} (P : MCProgram N m) (d : ℕ)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) :
    degQuotDimOnAffine P d V 0 = degQuotDimOn P d V := by
  have hS : Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i (x.1 + 0))) =
    Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1)) := by
    congr 1; ext q; simp only [add_zero]
  exact congrArg (fun S : Submodule (ZMod 2) ((V → ZMod 2) ⧸ degLeSubmodule V d) => finrank (ZMod 2) S) hS

lemma degQuotDimOn_shiftProgram {N m d : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (s : Fin N → ZMod 2) :
    degQuotDimOn (shiftProgram s P) d V = degQuotDimOnAffine P d V s := by
  have hS : Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => (shiftProgram s P).wireZ2 i x.1)) =
    Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i (x.1 + s))) := by
    congr 1
    ext q
    simp only [Set.mem_range]
    constructor <;> (rintro ⟨i, rfl⟩; refine ⟨i, ?_⟩)
    · obtain ⟨c, hc⟩ := shiftProgram_wireZ2_diff_const s P i
      rw [Submodule.Quotient.eq]
      have hdiff : (fun x : V => P.wireZ2 i (x.1 + s)) - (fun x : V => (shiftProgram s P).wireZ2 i x.1) =
          fun _ => c := by
        funext x
        change P.wireZ2 i (x.1 + s) - (shiftProgram s P).wireZ2 i x.1 = c
        rw [hc x.1, zmod2_sub_eq_add, ← add_assoc, zmod2_add_self, zero_add]
      rw [hdiff]; exact isDegLe_const d c
    · obtain ⟨c, hc⟩ := shiftProgram_wireZ2_diff_const s P i
      rw [Submodule.Quotient.eq]
      have hdiff : (fun x : V => (shiftProgram s P).wireZ2 i x.1) - (fun x : V => P.wireZ2 i (x.1 + s)) =
          fun _ => c := by
        funext x
        change (shiftProgram s P).wireZ2 i x.1 - P.wireZ2 i (x.1 + s) = c
        rw [hc x.1, zmod2_sub_eq_add, add_comm (P.wireZ2 i (x.1 + s)) c, add_assoc, zmod2_add_self, add_zero]
      rw [hdiff]; exact isDegLe_const d c
  exact congrArg (fun S : Submodule (ZMod 2) ((V → ZMod 2) ⧸ degLeSubmodule V d) => finrank (ZMod 2) S) hS

lemma shiftProgram_isDegLe_iff {N m d : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (s : Fin N → ZMod 2) (i : Fin (N + m)) :
    IsDegLe d (fun x : V => (shiftProgram s P).wireZ2 i x.1) ↔
      IsDegLe d (fun x : V => P.wireZ2 i (x.1 + s)) := by
  obtain ⟨c, hc⟩ := shiftProgram_wireZ2_diff_const s P i
  constructor
  · intro h
    have heq : (fun x : V => P.wireZ2 i (x.1 + s)) =
        (fun x : V => (shiftProgram s P).wireZ2 i x.1) + fun _ => c := by
      funext x; change P.wireZ2 i (x.1 + s) = (shiftProgram s P).wireZ2 i x.1 + c
      rw [hc x.1, add_assoc, zmod2_add_self, add_zero]
    rw [heq]; exact isDegLe_add h (isDegLe_const d c)
  · intro h
    have heq : (fun x : V => (shiftProgram s P).wireZ2 i x.1) =
        (fun x : V => P.wireZ2 i (x.1 + s)) + fun _ => c := funext fun x => hc x.1
    rw [heq]; exact isDegLe_add h (isDegLe_const d c)

lemma shiftProgram_polarForm_eq {N m : ℕ} (P : MCProgram N m)
    (W : Submodule (ZMod 2) (Fin N → ZMod 2)) (s : Fin N → ZMod 2) (i : Fin (N + m)) (x y : W) :
    polarForm (fun z : W => (shiftProgram s P).wireZ2 i z.1) x y =
      polarForm (fun z : W => P.wireZ2 i (z.1 + s)) x y := by
  obtain ⟨c, hc⟩ := shiftProgram_wireZ2_diff_const s P i
  have heq : (fun z : W => (shiftProgram s P).wireZ2 i z.1) =
      (fun z : W => P.wireZ2 i (z.1 + s)) + fun _ => c := funext fun z => hc z.1
  rw [heq, polarForm_add_fn, polarForm_const, add_zero]

/-- Strict drop of `degQuotDimOnAffine P d` upon restricting `(V, s)` to an affine subspace `(K, s₁ + s)`. -/
lemma degQuotDimOnAffine_strict_drop_span {N m : ℕ} (P : MCProgram N m) (d : ℕ)
    {K V : Submodule (ZMod 2) (Fin N → ZMod 2)} (hKV : K ≤ V)
    (s : Fin N → ZMod 2) (s₁ : V)
    (f : V → ZMod 2)
    (hf_mem : Submodule.Quotient.mk (p := degLeSubmodule V d) f ∈
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin (N + m) =>
          Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i (x.1 + s))))
    (hf_not : ¬ IsDegLe d f)
    (hf_K : IsDegLe d (fun x : K => f (Submodule.inclusion hKV x + s₁))) :
    degQuotDimOnAffine P d K (s₁.1 + s) + 1 ≤ degQuotDimOnAffine P d V s := by
  let S_V := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (N + m) =>
      Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i (x.1 + s)))
  let S_K := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (N + m) =>
      Submodule.Quotient.mk (p := degLeSubmodule K d) (fun x : K => P.wireZ2 i (x.1 + (s₁.1 + s))))
  let resA : (V → ZMod 2) →ₗ[ZMod 2] (K → ZMod 2) :=
    { toFun := fun g x => g (Submodule.inclusion hKV x + s₁)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_deg : ∀ g : V → ZMod 2, IsDegLe d g → IsDegLe d (resA g) := fun g hg dirs x => by
    have hcomp := f2DerivIter_comp_affine (Submodule.inclusion hKV) s₁ dirs g x
    change f2DerivIter dirs (fun z : K => g (Submodule.inclusion hKV z + s₁)) x = 0
    rw [hcomp]
    exact hg (fun i => Submodule.inclusion hKV (dirs i)) (Submodule.inclusion hKV x + s₁)
  let resQ : ((V → ZMod 2) ⧸ degLeSubmodule V d) →ₗ[ZMod 2] ((K → ZMod 2) ⧸ degLeSubmodule K d) :=
    Submodule.mapQ (degLeSubmodule V d) (degLeSubmodule K d) resA (fun g hg => hres_deg g hg)
  let φ : S_V →ₗ[ZMod 2] ((K → ZMod 2) ⧸ degLeSubmodule K d) := resQ.comp S_V.subtype
  have hS_K_le : S_K ≤ LinearMap.range φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i (x.1 + s)),
      Submodule.subset_span ⟨i, rfl⟩⟩, ?_⟩
    change Submodule.Quotient.mk (p := degLeSubmodule K d)
        (fun x : K => P.wireZ2 i ((Submodule.inclusion hKV x + s₁).1 + s)) =
      Submodule.Quotient.mk (p := degLeSubmodule K d) (fun x : K => P.wireZ2 i (x.1 + (s₁.1 + s)))
    congr 1; funext x; rw [Submodule.coe_add, Submodule.coe_inclusion, add_assoc]
  have hker_pos : 1 ≤ finrank (ZMod 2) (LinearMap.ker φ) := by
    let v0 : S_V := ⟨Submodule.Quotient.mk (p := degLeSubmodule V d) f, hf_mem⟩
    have hv0_ne : v0 ≠ 0 := fun h0 => by
      have hq0 : Submodule.Quotient.mk (p := degLeSubmodule V d) f = 0 := congrArg Subtype.val h0
      exact hf_not ((Submodule.Quotient.mk_eq_zero _).mp hq0)
    have hv0_ker : v0 ∈ LinearMap.ker φ := by
      change Submodule.Quotient.mk (p := degLeSubmodule K d) (resA f) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr hf_K
    have h1 : finrank (ZMod 2) (Submodule.span (ZMod 2) ({v0} : Set S_V)) = 1 :=
      finrank_span_singleton hv0_ne
    have hle : Submodule.span (ZMod 2) ({v0} : Set S_V) ≤ LinearMap.ker φ := by
      rw [Submodule.span_singleton_le_iff_mem]; exact hv0_ker
    have hmono := Submodule.finrank_mono hle
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hrg_ge : finrank (ZMod 2) S_K ≤ finrank (ZMod 2) (LinearMap.range φ) := Submodule.finrank_mono hS_K_le
  change finrank (ZMod 2) S_K + 1 ≤ finrank (ZMod 2) S_V
  omega

/-- Affine combination of wires lies in the degree quotient span on `(V, s)`. -/
lemma affine_wire_comb_mem_degQuotAffine_span {N m d : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (s : Fin N → ZMod 2)
    (c0 : ZMod 2) (coeff : Fin (N + m) → ZMod 2) :
    Submodule.Quotient.mk (p := degLeSubmodule V d)
      (fun x : V => c0 + ∑ i : Fin (N + m), coeff i * P.wireZ2 i (x.1 + s)) ∈
    Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i (x.1 + s))) := by
  let S := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (N + m) =>
      Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i (x.1 + s)))
  have hfn : (fun x : V => c0 + ∑ i : Fin (N + m), coeff i * P.wireZ2 i (x.1 + s)) =
      (fun _ : V => c0) + ∑ i : Fin (N + m), coeff i • (fun x : V => P.wireZ2 i (x.1 + s)) := by
    funext x; simp [Finset.sum_apply]
  rw [hfn, Submodule.Quotient.mk_add]
  have hc0 : Submodule.Quotient.mk (p := degLeSubmodule V d) (fun _ : V => c0) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (isDegLe_const d c0)
  rw [hc0, zero_add]
  change (degLeSubmodule V d).mkQ (∑ i : Fin (N + m), coeff i • (fun x : V => P.wireZ2 i (x.1 + s))) ∈ S
  rw [map_sum]
  exact S.sum_mem fun i _ => by
    rw [map_smul]
    exact S.smul_mem (coeff i) (Submodule.subset_span ⟨i, rfl⟩)

lemma isDegLe_affine_wire_comb_affine {N m d : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (s : Fin N → ZMod 2)
    (c0 : ZMod 2) (k : ℕ) (hk : k ≤ N + m) (coeff : Fin k → ZMod 2)
    (hw : ∀ j : Fin k, IsDegLe d (fun x : V => P.wireZ2 ⟨j.1, by omega⟩ (x.1 + s))) :
    IsDegLe d (fun x : V => c0 + ∑ j : Fin k, coeff j * P.wireZ2 ⟨j.1, by omega⟩ (x.1 + s)) := by
  have hfn : (fun x : V => c0 + ∑ j : Fin k, coeff j * P.wireZ2 ⟨j.1, by omega⟩ (x.1 + s)) =
      (fun _ : V => c0) + fun x : V => ∑ j : Fin k, coeff j * P.wireZ2 ⟨j.1, by omega⟩ (x.1 + s) := rfl
  rw [hfn]
  refine isDegLe_add (isDegLe_const d c0) ?_
  have hsum : ∀ (S : Finset (Fin k)),
      IsDegLe d (fun x : V => ∑ j ∈ S, coeff j * P.wireZ2 ⟨j.1, by omega⟩ (x.1 + s)) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simpa using isDegLe_const d 0
    | @insert a S ha ih =>
        have heq : (fun x : V => ∑ j ∈ insert a S, coeff j * P.wireZ2 ⟨j.1, by omega⟩ (x.1 + s)) =
            (fun x : V => coeff a * P.wireZ2 ⟨a.1, by omega⟩ (x.1 + s)) +
            (fun x : V => ∑ j ∈ S, coeff j * P.wireZ2 ⟨j.1, by omega⟩ (x.1 + s)) := by
          funext x; simp [Finset.sum_insert ha]
        rw [heq]; exact isDegLe_add (isDegLe_smul (coeff a) (hw a)) ih
  exact hsum Finset.univ

/-! ### 5.2 Evenness of Alternating Rank, Radical-Free Affine Collapse, & Tight Rank-`r` Peeling -/

/-- Any alternating bilinear form `B : E →ₗ E →ₗ 𝔽₂` on a finite-dimensional `𝔽₂`-space has even rank. -/
lemma alternating_finrank_range_even :
    ∀ (d : ℕ) {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E],
      finrank (ZMod 2) E = d →
      ∀ (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2), (∀ x, B x x = 0) →
        Even (finrank (ZMod 2) (LinearMap.range B)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro E _ _ _ hd B halt
      by_cases hB0 : B = 0
      · rw [hB0, LinearMap.range_zero, finrank_bot]; exact ⟨0, rfl⟩
      · have hex : ∃ u v : E, B u v = 1 := by
          by_contra hall; push Not at hall
          apply hB0; exact LinearMap.ext fun u => LinearMap.ext fun v => by
            rcases zmod2_eq_zero_or_one (B u v) with h0 | h1
            · exact h0
            · exact absurd h1 (hall u v)
        obtain ⟨u, v, huv⟩ := hex
        have hsymm : ∀ x y, B x y = B y x := fun x y => by
          have h := alternating_skew B halt x y
          rw [zmod2_neg_eq] at h; exact h.symm
        have hvu : B v u = 1 := by rw [hsymm]; exact huv
        let H : Submodule (ZMod 2) E := LinearMap.ker (B u) ⊓ LinearMap.ker (B v)
        let φ : E →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
          { toFun := fun x i => if i = 0 then B u x else B v x
            map_add' := fun _ _ => by funext i; simp only [Pi.add_apply, map_add]; split_ifs <;> rfl
            map_smul' := fun _ _ => by funext i; simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl }
        have hker_φ : LinearMap.ker φ = H := by
          ext x; simp only [LinearMap.mem_ker, H, Submodule.mem_inf]
          constructor
          · intro h; exact ⟨by simpa [φ] using congrFun h 0, by simpa [φ] using congrFun h 1⟩
          · rintro ⟨h1, h2⟩; funext i; fin_cases i <;> simp [φ, h1, h2]
        have hsurj_φ : Function.Surjective φ := fun w => by
          refine ⟨w 1 • u + w 0 • v, ?_⟩
          funext i; fin_cases i
          · change B u (w 1 • u + w 0 • v) = w 0; simp [map_add, map_smul, halt u, huv]
          · change B v (w 1 • u + w 0 • v) = w 1; simp [map_add, map_smul, halt v, hvu]
        have hH_dim : finrank (ZMod 2) H + 2 = finrank (ZMod 2) E := by
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          rw [LinearMap.range_eq_top.mpr hsurj_φ, finrank_top, Module.finrank_fin_fun, hker_φ] at hrn
          omega
        let BH : H →ₗ[ZMod 2] H →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun x => (B x.1).comp H.subtype
            map_add' := fun _ _ => LinearMap.ext fun _ => by change B (_ + _) _ = _; simp [map_add]
            map_smul' := fun _ _ => LinearMap.ext fun _ => by change B (_ • _) _ = _; simp [map_smul] }
        have hker_le_H : LinearMap.ker B ≤ H := fun x hx => by
          refine ⟨by change B u x = 0; rw [hsymm]; exact LinearMap.congr_fun hx u,
                  by change B v x = 0; rw [hsymm]; exact LinearMap.congr_fun hx v⟩
        have hker_eq : ∀ x : H, x ∈ LinearMap.ker BH ↔ x.1 ∈ LinearMap.ker B := fun x => by
          constructor
          · intro hx
            refine LinearMap.ext fun y => ?_
            let h : E := y + B v y • u + B u y • v
            have hh_mem : h ∈ H := by
              constructor
              · change B u (y + B v y • u + B u y • v) = 0
                simp [map_add, map_smul, halt u, huv, zmod2_add_self]
              · change B v (y + B v y • u + B u y • v) = 0
                simp [map_add, map_smul, halt v, hvu, add_right_comm, zmod2_add_self]
            have hy_eq : y = h + B v y • u + B u y • v := by
              dsimp only [h]
              have h2 : ∀ z : E, z + z = 0 := fun z => by
                have := add_smul (1 : ZMod 2) (1 : ZMod 2) z
                have h11 : (1 : ZMod 2) + 1 = 0 := rfl
                rw [h11, zero_smul, one_smul] at this; exact this.symm
              calc y = y + (B v y • u + B v y • u) + (B u y • v + B u y • v) := by rw [h2, h2, add_zero, add_zero]
                _ = (y + B v y • u + B u y • v) + B v y • u + B u y • v := by abel
            change B x.1 y = 0
            rw [hy_eq, map_add, map_add, map_smul, map_smul]
            have hxu : B x.1 u = 0 := by rw [hsymm]; exact x.2.1
            have hxv : B x.1 v = 0 := by rw [hsymm]; exact x.2.2
            have hxh : B x.1 h = 0 := LinearMap.congr_fun hx ⟨h, hh_mem⟩
            rw [hxh, hxu, hxv]; simp
          · intro hx; exact LinearMap.ext fun z => LinearMap.congr_fun hx z.1
        let eKer : LinearMap.ker BH ≃ₗ[ZMod 2] LinearMap.ker B :=
          { toFun := fun x => ⟨x.1.1, (hker_eq x.1).mp x.2⟩
            invFun := fun x => ⟨⟨x.1, hker_le_H x.2⟩, (hker_eq ⟨x.1, hker_le_H x.2⟩).mpr x.2⟩
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have hrk_eq : finrank (ZMod 2) (LinearMap.range B) = finrank (ZMod 2) (LinearMap.range BH) + 2 := by
          have hrnB := LinearMap.finrank_range_add_finrank_ker B
          have hrnBH := LinearMap.finrank_range_add_finrank_ker BH
          rw [eKer.finrank_eq] at hrnBH
          omega
        obtain ⟨k, hk⟩ := ih (finrank (ZMod 2) H) (by omega) rfl BH (fun x => halt x.1)
        exact ⟨k + 1, by omega⟩

/-- A Boolean function `f : E → 𝔽₂` is radical-free (equivalently unbalanced when quadratic,
covering BOTH `Arf = 0` and `Arf = 1`) if `f` is constant on the radical of its polar form. -/
def IsRadicalFree {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (f : E → ZMod 2) : Prop :=
  ∀ x : E, (∀ y : E, polarForm f x y = 0) → f x = f 0

/-- Tight symplectic half-rank `≤ r`: either symplectic half-rank `≤ r - 1` (arbitrary linear part),
or symplectic half-rank `≤ r` and radical-free (both `Arf = 0` and `Arf = 1`!). -/
def HasTightSympHalfRankLe {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (r : ℕ) (f : E → ZMod 2) : Prop :=
  (1 ≤ r ∧ HasSympHalfRankLe (r - 1) f) ∨ (HasSympHalfRankLe r f ∧ IsRadicalFree f)

/-- Existential tight-rank-bounded property above degree 3: every gate wire exceeding degree 3
has an equivalent factorization through earlier wires where at least one factor satisfies
`HasTightSympHalfRankLe r`. -/
def IsTightRankBoundedAbove3 {N m : ℕ} (r : ℕ) (P : MCProgram N m) : Prop :=
  ∀ (g : ℕ) (hg : g < m),
    ¬ IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) →
    ∃ (L₁ L₂ : MCAffine (N + g)),
      (∀ x : Fin N → ZMod 2,
        P.wireZ2 ⟨N + g, by omega⟩ x =
          (boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
          (boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      (HasTightSympHalfRankLe r
          (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∨
       HasTightSympHalfRankLe r
          (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))

/-- **`[FRONT B2 KEY LEMMA — RADICAL-FREE AFFINE QUADRATIC COLLAPSE (ARF 0 & ARF 1)]`:**
Every radical-free quadratic `f : E → 𝔽₂` of symplectic half-rank `≤ r` becomes constant on an
**affine** subspace `I + s` of codimension **`≤ r`** (saving 1 full cut over linear codim `r + 1`)! -/
theorem radical_free_quad_affine_const_codim_le {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {r : ℕ} {f : E → ZMod 2}
    (hf : HasSympHalfRankLe r f) (hrf : IsRadicalFree f) :
    ∃ (I : Submodule (ZMod 2) E) (s : E) (c : ZMod 2),
      finrank (ZMod 2) E - finrank (ZMod 2) I ≤ r ∧ ∀ x ∈ I, f (x + s) = c := by
  classical
  obtain ⟨_, B, hB, hrk⟩ := hf
  have halt : ∀ x, B x x = 0 := fun x => by rw [hB, polarForm_self]
  have hsymm : ∀ x y, B x y = B y x := fun x y => by rw [hB, hB, polarForm_symm]
  obtain ⟨I₀, hI₀_codim, hI₀_iso⟩ := alternating_exists_isotropic_codim_le r B halt hrk
  let I : Submodule (ZMod 2) E := I₀ ⊔ LinearMap.ker B
  have hI_codim : finrank (ZMod 2) E - finrank (ZMod 2) I ≤ r := by
    have hmono : finrank (ZMod 2) I₀ ≤ finrank (ZMod 2) I := Submodule.finrank_mono le_sup_left
    omega
  have hI_iso : ∀ x ∈ I, ∀ y ∈ I, B x y = 0 := by
    intro x hx y hy
    rcases Submodule.mem_sup.mp hx with ⟨a₁, ha₁, k₁, hk₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨a₂, ha₂, k₂, hk₂, rfl⟩
    rw [map_add B, LinearMap.add_apply, map_add, map_add]
    have h11 : B a₁ a₂ = 0 := hI₀_iso a₁ ha₁ a₂ ha₂
    have h12 : B a₁ k₂ = 0 := by rw [hsymm]; exact LinearMap.congr_fun hk₂ a₁
    have h21 : B k₁ a₂ = 0 := LinearMap.congr_fun hk₁ a₂
    have h22 : B k₁ k₂ = 0 := LinearMap.congr_fun hk₁ k₂
    change (B a₁ a₂ + B a₁ k₂) + (B k₁ a₂ + B k₁ k₂) = 0
    rw [h11, h12, h21, h22]; simp
  have hpf0 : ∀ x y : I, polarForm (fun z : I => f z.1) x y = 0 := fun x y => by
    change polarForm f x.1 y.1 = 0
    rw [← hB x.1 y.1]; exact hI_iso x.1 x.2 y.1 y.2
  obtain ⟨L, c0, haff⟩ := (polarForm_eq_zero_iff_affine (fun z : I => f z.1)).mp hpf0
  have hc0_eq : c0 = f 0 := by
    have h0 := haff 0; simp only [map_zero, zero_add] at h0; exact h0.symm
  let K_in_I : Submodule (ZMod 2) I := (LinearMap.ker B).comap I.subtype
  have hL_ker : ∀ x ∈ K_in_I, L x = 0 := fun x hx => by
    have hrad : ∀ y : E, polarForm f x.1 y = 0 := fun y => by
      rw [← hB x.1 y]; exact LinearMap.congr_fun hx y
    have hfx : f x.1 = f 0 := hrf x.1 hrad
    have h1 := haff x
    rw [hc0_eq] at h1
    calc L x = (L x + f 0) + f 0 := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = f x.1 + f 0 := by rw [← h1]
      _ = f 0 + f 0 := by rw [hfx]
      _ = 0 := zmod2_add_self _
  obtain ⟨U_I, hKU⟩ := Submodule.exists_isCompl K_in_I
  let bU := Module.finBasis (ZMod 2) U_I
  let k : ℕ := finrank (ZMod 2) U_I
  let B_u : Fin k → (E →ₗ[ZMod 2] ZMod 2) := fun i => B (bU i).1.1
  have hBu_li : LinearIndependent (ZMod 2) B_u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsumB : B (∑ i : Fin k, g i • (bU i).1.1) = 0 := by
      rw [map_sum]; simp_rw [map_smul]; exact hg
    let v : U_I := ∑ i : Fin k, g i • bU i
    have hv_ker : v.1 ∈ K_in_I := by
      change B v.1.1 = 0
      have hv_val : v.1.1 = ∑ i : Fin k, g i • (bU i).1.1 := by
        simp only [v, Submodule.coe_sum, SetLike.val_smul]
      rw [hv_val]; exact hsumB
    have hv_bot : v.1 ∈ K_in_I ⊓ U_I := ⟨hv_ker, v.2⟩
    rw [hKU.inf_eq_bot, Submodule.mem_bot] at hv_bot
    have hv0 : v = 0 := Subtype.ext hv_bot
    exact Fintype.linearIndependent_iff.mp bU.linearIndependent g hv0
  let ev : E →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun s i => B_u i s
      map_add' := fun _ _ => by funext i; exact map_add (B_u i) _ _
      map_smul' := fun _ _ => by funext i; exact map_smul (B_u i) _ _ }
  have hev_surj : Function.Surjective ev := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hlt : finrank (ZMod 2) (LinearMap.range ev) < k := by
      have hle : finrank (ZMod 2) (LinearMap.range ev) ≤ k := by
        have h := Submodule.finrank_le (LinearMap.range ev); rwa [Module.finrank_fin_fun] at h
      by_contra hge
      exact hne (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))
    have hq_pos : 0 < finrank (ZMod 2) ((Fin k → ZMod 2) ⧸ LinearMap.range ev) := by
      have h := Submodule.finrank_quotient_add_finrank (LinearMap.range ev)
      rw [Module.finrank_fin_fun] at h; omega
    let dQ := finrank (ZMod 2) ((Fin k → ZMod 2) ⧸ LinearMap.range ev)
    let eQ : ((Fin k → ZMod 2) ⧸ LinearMap.range ev) ≃ₗ[ZMod 2] (Fin dQ → ZMod 2) :=
      finEquivOfFinrankEq rfl
    let ψ : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      (coordLin ⟨0, hq_pos⟩).comp (eQ.toLinearMap.comp (LinearMap.range ev).mkQ)
    let w : Fin k → ZMod 2 := fun i => ψ (Pi.single i 1)
    have hψ_eval : ∀ y : Fin k → ZMod 2, ψ y = ∑ i : Fin k, w i * y i := fun y => by
      have hy : y = ∑ i : Fin k, y i • Pi.single i (1 : ZMod 2) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hsum0 : ∑ i : Fin k, w i • B_u i = 0 := by
      ext s
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      have h1 : ψ (ev s) = 0 := by
        have hmk : (LinearMap.range ev).mkQ (ev s) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨s, rfl⟩
        change (eQ ((LinearMap.range ev).mkQ (ev s))) ⟨0, hq_pos⟩ = 0
        rw [hmk, map_zero]; rfl
      rw [hψ_eval (ev s)] at h1; exact h1
    have hw0 : ∀ i : Fin k, w i = 0 := Fintype.linearIndependent_iff.mp hBu_li w hsum0
    have hψ_surj : ∃ y : Fin k → ZMod 2, ψ y = 1 := by
      obtain ⟨y, hy⟩ := (LinearMap.range ev).mkQ_surjective (eQ.symm (Pi.single ⟨0, hq_pos⟩ 1))
      refine ⟨y, ?_⟩
      change (eQ ((LinearMap.range ev).mkQ y)) ⟨0, hq_pos⟩ = 1
      rw [hy, eQ.apply_symm_apply]; simp
    obtain ⟨y, hy1⟩ := hψ_surj
    rw [hψ_eval y] at hy1
    have hy0 : ∑ i : Fin k, w i * y i = 0 := Finset.sum_eq_zero fun i _ => by rw [hw0 i, zero_mul]
    rw [hy0] at hy1; exact absurd hy1 (by decide)
  obtain ⟨s, hs⟩ := hev_surj (fun i => L (bU i).1)
  have hBs_eq_L : ∀ x : I, B s x.1 = L x := by
    intro x
    have hx_mem : x ∈ K_in_I ⊔ U_I := by rw [hKU.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx_mem with ⟨xk, hxk, xu, hxu, rfl⟩
    rw [Submodule.coe_add, map_add, map_add, hL_ker xk hxk, zero_add]
    have hB_xk : B s xk.1 = 0 := by rw [hsymm]; exact LinearMap.congr_fun hxk s
    rw [hB_xk, zero_add]
    have hxu_repr : (⟨xu, hxu⟩ : U_I) = ∑ i : Fin k, bU.repr ⟨xu, hxu⟩ i • bU i := (bU.sum_repr ⟨xu, hxu⟩).symm
    have hxu_val : xu = ∑ i : Fin k, bU.repr ⟨xu, hxu⟩ i • (bU i).1 := by
      have h := congrArg Subtype.val hxu_repr
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h
    rw [hxu_val, Submodule.coe_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [SetLike.val_smul, map_smul]
    congr 1
    rw [hsymm]; exact congrFun hs i
  refine ⟨I, s, f s, hI_codim, fun x hx => ?_⟩
  have hpf := hB s x
  unfold polarForm at hpf
  have hfx := haff ⟨x, hx⟩
  rw [hc0_eq] at hfx
  have hBsx := hBs_eq_L ⟨x, hx⟩
  rw [hBsx] at hpf
  have hadd : f (s + x) = L ⟨x, hx⟩ + f s + f x + f 0 := by
    calc f (s + x) = (f (s + x) + f s + f x + f 0) + f s + f x + f 0 := by
            have h := zmod2_add_self (f s); have h2 := zmod2_add_self (f x); have h3 := zmod2_add_self (f 0)
            calc f (s + x) = f (s + x) + (f s + f s) + (f x + f x) + (f 0 + f 0) := by rw [h, h2, h3]; simp
              _ = (f (s + x) + f s + f x + f 0) + f s + f x + f 0 := by ring
      _ = L ⟨x, hx⟩ + f s + f x + f 0 := by rw [← hpf]
  rw [add_comm x s, hadd, hfx]
  calc L ⟨x, hx⟩ + f s + (L ⟨x, hx⟩ + f 0) + f 0
      = (L ⟨x, hx⟩ + L ⟨x, hx⟩) + (f 0 + f 0) + f s := by ring
    _ = f s := by simp [zmod2_add_self]

/-- **`[FRONT B2 RESTRICTION INVARIANCE MIRACLE]`:**
For EVERY `r ≥ 1`, ANY `HasTightSympHalfRankLe r f` restricted to ANY affine subspace `V + s₀`
collapses to a constant on an affine sub-coset `K_V + (s_V + s₀)` of relative codimension `≤ r`!
(Either the restricted alternating rank drops to `≤ 2(r - 1)` so linear collapse takes `≤ r` cuts,
OR the rank stays `2 r` so `ker(B|_V) ⊆ ker B` preserves radical-freeness and affine collapse
takes `≤ r` cuts!) -/
theorem tight_symp_half_rank_affine_collapse {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {r : ℕ} (hr : 1 ≤ r) {f : E → ZMod 2}
    (hf : HasTightSympHalfRankLe r f) (V : Submodule (ZMod 2) E) (s₀ : E) :
    ∃ (K_V : Submodule (ZMod 2) V) (s_V : V) (c : ZMod 2),
      finrank (ZMod 2) V - finrank (ZMod 2) K_V ≤ r ∧
      ∀ x ∈ K_V, f (x.1 + (s_V.1 + s₀)) = c := by
  let g : V → ZMod 2 := fun z => f (z.1 + s₀)
  have hg_pf : ∀ x y : V, polarForm g x y = polarForm f x.1 y.1 := fun x y => by
    unfold polarForm g
    have h1 : ∀ u v : E, polarForm (fun z => f (z + s₀)) u v = polarForm f u v := fun u v => by
      have hdeg2 : IsDegLe 2 f := by
        rcases hf with ⟨_, h⟩ | ⟨h, _⟩ <;> exact h.1
      have h3 := hdeg2 ![u, v, s₀] 0
      change f2Deriv u (f2Deriv v (f2Deriv s₀ f)) 0 = 0 at h3
      simp only [f2Deriv, zero_add] at h3
      unfold polarForm
      set X := f (u + v + s₀) + f (u + s₀) + f (v + s₀) + f (0 + s₀)
      set Y := f (u + v) + f u + f v + f 0
      have hXY : X + Y = 0 := by
        have hcomm : f (u + (v + s₀)) + f (u + v) + f (u + s₀) + f u +
            (f (v + s₀) + f v + f s₀ + f 0) = 0 := by
          simpa [add_assoc, add_comm, add_left_comm] using h3
        calc X + Y = (f (u + (v + s₀)) + f (u + v) + f (u + s₀) + f u +
              (f (v + s₀) + f v + f s₀ + f 0)) := by
                simp only [X, Y, zero_add, add_assoc]; ring
          _ = 0 := hcomm
      calc X = (X + Y) + Y := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = Y := by rw [hXY, zero_add]
    exact h1 x.1 y.1
  rcases hf with ⟨_, hf_rm1⟩ | ⟨hf_r, hrf⟩
  · -- Case 1: `HasSympHalfRankLe (r - 1) f` → linear collapse of `g` on `V` in `≤ (r - 1) + 1 = r` cuts!
    obtain ⟨hf2, B, hB, hrk⟩ := hf_rm1
    let BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => (B x.1).comp V.subtype
        map_add' := fun _ _ => LinearMap.ext fun _ => by change B (_ + _) _ = _; simp [map_add]
        map_smul' := fun _ _ => LinearMap.ext fun _ => by change B (_ • _) _ = _; simp [map_smul] }
    have hg_deg2 : IsDegLe 2 g := fun dirs z => by
      have hcomp := f2DerivIter_comp_affine V.subtype s₀ dirs f z
      change f2DerivIter dirs (fun w : V => f (V.subtype w + s₀)) z = 0
      rw [hcomp]; exact hf2 (fun i => V.subtype (dirs i)) (V.subtype z + s₀)
    have hBV_rk : finrank (ZMod 2) (LinearMap.range BV) ≤ 2 * (r - 1) := by
      let res : (E →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
        { toFun := fun φ => φ.comp V.subtype, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hrg_le : LinearMap.range BV ≤ (LinearMap.range B).map res := by
        rintro ψ ⟨x, rfl⟩; exact ⟨B x.1, ⟨x.1, rfl⟩, rfl⟩
      exact le_trans (Submodule.finrank_mono hrg_le) (le_trans (Submodule.finrank_map_le res _) hrk)
    have hg_symp : HasSympHalfRankLe (r - 1) g :=
      ⟨hg_deg2, BV, fun x y => by rw [hg_pf x y]; exact hB x.1 y.1, hBV_rk⟩
    obtain ⟨K_V, c, hcodim, hconst⟩ := hasSympHalfRankLe_const_on_codim_le hg_symp
    refine ⟨K_V, 0, c, by omega, fun x hx => ?_⟩
    simpa [g] using hconst x hx
  · -- Case 2: `HasSympHalfRankLe r f ∧ IsRadicalFree f`!
    obtain ⟨hf2, B, hB, hrk⟩ := hf_r
    let BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => (B x.1).comp V.subtype
        map_add' := fun _ _ => LinearMap.ext fun _ => by change B (_ + _) _ = _; simp [map_add]
        map_smul' := fun _ _ => LinearMap.ext fun _ => by change B (_ • _) _ = _; simp [map_smul] }
    have hg_deg2 : IsDegLe 2 g := fun dirs z => by
      have hcomp := f2DerivIter_comp_affine V.subtype s₀ dirs f z
      change f2DerivIter dirs (fun w : V => f (V.subtype w + s₀)) z = 0
      rw [hcomp]; exact hf2 (fun i => V.subtype (dirs i)) (V.subtype z + s₀)
    let res : (E →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun φ => φ.comp V.subtype, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hrg_eq_map : LinearMap.range BV = (LinearMap.range (B.comp V.subtype)).map res := by
      ext ψ; simp only [LinearMap.mem_range, Submodule.mem_map]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨B x.1, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
    have hrg_comp_le : LinearMap.range (B.comp V.subtype) ≤ LinearMap.range B := by
      rintro _ ⟨x, rfl⟩; exact ⟨x.1, rfl⟩
    have hBV_rk_le : finrank (ZMod 2) (LinearMap.range BV) ≤ 2 * r := by
      rw [hrg_eq_map]
      exact le_trans (Submodule.finrank_map_le res _) (le_trans (Submodule.finrank_mono hrg_comp_le) hrk)
    by_cases hlt : finrank (ZMod 2) (LinearMap.range BV) < 2 * r
    · -- Subcase 2a: rank strictly dropped → by evenness `rank BV ≤ 2 * (r - 1)` → linear collapse in `≤ r`!
      have heven := alternating_finrank_range_even (finrank (ZMod 2) V) rfl BV
        (fun x => by change B x.1 x.1 = 0; rw [hB, polarForm_self])
      obtain ⟨k, hk⟩ := heven
      have hle_rm1 : finrank (ZMod 2) (LinearMap.range BV) ≤ 2 * (r - 1) := by omega
      have hg_symp : HasSympHalfRankLe (r - 1) g :=
        ⟨hg_deg2, BV, fun x y => by rw [hg_pf x y]; exact hB x.1 y.1, hle_rm1⟩
      obtain ⟨K_V, c, hcodim, hconst⟩ := hasSympHalfRankLe_const_on_codim_le hg_symp
      refine ⟨K_V, 0, c, by omega, fun x hx => ?_⟩
      simpa [g] using hconst x hx
    · -- Subcase 2b: `rank BV = 2 * r` → `ker BV ⊆ ker B` → `g` is STILL radical-free on `V`!
      have heq_2r : finrank (ZMod 2) (LinearMap.range BV) = 2 * r := by omega
      have hcomp_eq : finrank (ZMod 2) (LinearMap.range (B.comp V.subtype)) = 2 * r := by
        have h1 : 2 * r ≤ finrank (ZMod 2) (LinearMap.range (B.comp V.subtype)) := by
          rw [← heq_2r, hrg_eq_map]; exact Submodule.finrank_map_le res _
        have h2 : finrank (ZMod 2) (LinearMap.range (B.comp V.subtype)) ≤ 2 * r :=
          le_trans (Submodule.finrank_mono hrg_comp_le) hrk
        omega
      let res_on : LinearMap.range (B.comp V.subtype) →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
        res.comp (LinearMap.range (B.comp V.subtype)).subtype
      have hres_on_rg : LinearMap.range res_on = LinearMap.range BV := by
        rw [hrg_eq_map]; ext ψ; simp [res_on]
      have hres_on_inj : LinearMap.ker res_on = ⊥ := by
        have : Module.Free (ZMod 2) (LinearMap.range (B.comp V.subtype)) :=
          Module.Free.of_divisionRing (ZMod 2) (LinearMap.range (B.comp V.subtype))
        let eS := (Module.finBasis (ZMod 2) (LinearMap.range (B.comp V.subtype))).equivFun
        let res_fin : (Fin (finrank (ZMod 2) (LinearMap.range (B.comp V.subtype))) → ZMod 2) →ₗ[ZMod 2]
            (V →ₗ[ZMod 2] ZMod 2) := res_on.comp eS.symm.toLinearMap
        have hrg_fin : LinearMap.range res_fin = LinearMap.range res_on := by
          ext ψ; simp only [LinearMap.mem_range, res_fin, LinearMap.comp_apply]
          constructor
          · rintro ⟨v, rfl⟩; exact ⟨eS.symm v, rfl⟩
          · rintro ⟨u, rfl⟩; exact ⟨eS u, by simp⟩
        have hrn := LinearMap.finrank_range_add_finrank_ker res_fin
        rw [hrg_fin, hres_on_rg, heq_2r, Module.finrank_fin_fun] at hrn
        have hker_fin : LinearMap.ker res_fin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        rw [eq_bot_iff]; intro u hu
        have hmem : eS u ∈ LinearMap.ker res_fin := by
          change res_on (eS.symm (eS u)) = 0
          rw [eS.symm_apply_apply]; exact hu
        rw [hker_fin, Submodule.mem_bot] at hmem
        exact eS.injective (by simpa using hmem)
      have hker_sub : ∀ z : V, (∀ w : V, polarForm g z w = 0) → ∀ y : E, polarForm f z.1 y = 0 := by
        intro z hz y
        have hBVz : BV z = 0 := LinearMap.ext fun w => by
          change B z.1 w.1 = 0; rw [hB, ← hg_pf]; exact hz w
        have hmem_ker : (⟨B z.1, ⟨z, rfl⟩⟩ : LinearMap.range (B.comp V.subtype)) ∈ LinearMap.ker res_on := hBVz
        rw [hres_on_inj, Submodule.mem_bot] at hmem_ker
        have hBz0 : B z.1 = 0 := congrArg Subtype.val hmem_ker
        rw [← hB z.1 y]; exact LinearMap.congr_fun hBz0 y
      have hg_rf : IsRadicalFree g := by
        intro z hz
        have hrad := hker_sub z hz
        have hfz : f z.1 = f 0 := hrf z.1 hrad
        have hpf0 : polarForm f z.1 s₀ = 0 := hrad s₀
        unfold polarForm at hpf0
        change f (z.1 + s₀) = f (0 + s₀)
        rw [zero_add]
        calc f (z.1 + s₀) = (f (z.1 + s₀) + f z.1 + f s₀ + f 0) + f z.1 + f s₀ + f 0 := by
                calc f (z.1 + s₀) = f (z.1 + s₀) + (f z.1 + f z.1) + (f s₀ + f s₀) + (f 0 + f 0) := by
                        simp [zmod2_add_self]
                  _ = (f (z.1 + s₀) + f z.1 + f s₀ + f 0) + f z.1 + f s₀ + f 0 := by ring
          _ = 0 + f 0 + f s₀ + f 0 := by rw [hpf0, hfz]
          _ = (f 0 + f 0) + f s₀ := by ring
          _ = f s₀ := by rw [zmod2_add_self, zero_add]
      have hg_symp : HasSympHalfRankLe r g :=
        ⟨hg_deg2, BV, fun x y => by rw [hg_pf x y]; exact hB x.1 y.1, hBV_rk_le⟩
      obtain ⟨K_V, s_V, c, hcodim, hconst⟩ := radical_free_quad_affine_const_codim_le hg_symp hg_rf
      refine ⟨K_V, s_V, c, hcodim, fun x hx => ?_⟩
      have h := hconst x hx
      change f ((x + s_V).1 + s₀) = c at h
      rwa [Submodule.coe_add, add_assoc] at h

/-- **Tight Two-Level Affine Potential Peeling for `IsTightRankBoundedAbove3 r` (`r ≥ 1`):**
Starting from any affine subspace `(V, s)`, peels ALL gates exceeding degree 3 down to an affine
subspace `(W, s_W)` (`W ≤ V`) on which every shifted wire has `IsDegLe 3`, paying at most
`(d₂(V, s) - d₂(W, s_W)) + (r - 1) * (d₃(V, s) - d₃(W, s_W))` in codimension! -/
private lemma peel_above3_tight_rank_bounded {N m r : ℕ} (hr_pos : 1 ≤ r)
    (P : MCProgram N m) (hr : IsTightRankBoundedAbove3 r P) :
    ∀ (Φ : ℕ) (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (s : Fin N → ZMod 2),
      degQuotDimOnAffine P 2 V s + (r - 1) * degQuotDimOnAffine P 3 V s = Φ →
      ∃ (W : Submodule (ZMod 2) (Fin N → ZMod 2)) (s_W : Fin N → ZMod 2),
        W ≤ V ∧
        finrank (ZMod 2) V - finrank (ZMod 2) W +
          degQuotDimOnAffine P 2 W s_W + (r - 1) * degQuotDimOnAffine P 3 W s_W ≤ Φ ∧
        ∀ i : Fin (N + m), IsDegLe 3 (fun x : W => P.wireZ2 i (x.1 + s_W)) := by
  intro Φ
  induction Φ using Nat.strong_induction_on with
  | ind Φ ih =>
      intro V s hΦ
      by_cases hall : ∀ i : Fin (N + m), IsDegLe 3 (fun x : V => P.wireZ2 i (x.1 + s))
      · exact ⟨V, s, le_refl V, by omega, hall⟩
      · have hex_g : ∃ g : ℕ, ∃ hg : g < m,
            ¬ IsDegLe 3 (fun x : V => P.wireZ2 ⟨N + g, by omega⟩ (x.1 + s)) := by
          push Not at hall
          obtain ⟨i, hi⟩ := hall
          by_cases hin : i.1 < N
          · exfalso; apply hi
            have hlin : (fun x : V => P.wireZ2 i (x.1 + s)) =
                (fun x : V => (coordLin ⟨i.1, hin⟩).comp V.subtype x) + fun _ => s ⟨i.1, hin⟩ := by
              funext x
              have h1 := mcProgram_input_wire_eq P ⟨i.1, hin⟩ (x.1 + s)
              have hidx : (⟨i.1, by omega⟩ : Fin (N + m)) = i := Fin.ext rfl
              rw [hidx] at h1; exact h1
            rw [hlin]; exact isDegLe_add (isDegLe_linear 3 (by omega) _) (isDegLe_const 3 _)
          · exact ⟨i.1 - N, by omega, by
              have heq : (⟨N + (i.1 - N), by omega⟩ : Fin (N + m)) = i := Fin.ext (by dsimp only; omega)
              rwa [heq]⟩
        classical
        let g₀ : ℕ := Nat.find hex_g
        obtain ⟨hg₀, hnot3_V⟩ := Nat.find_spec hex_g
        have hprev_deg3 : ∀ j : Fin (N + g₀),
            IsDegLe 3 (fun x : V => P.wireZ2 ⟨j.1, by omega⟩ (x.1 + s)) := by
          intro j
          by_cases hjn : j.1 < N
          · have hlin : (fun x : V => P.wireZ2 ⟨j.1, by omega⟩ (x.1 + s)) =
                (fun x : V => (coordLin ⟨j.1, hjn⟩).comp V.subtype x) + fun _ => s ⟨j.1, hjn⟩ := by
              funext x; exact mcProgram_input_wire_eq P ⟨j.1, hjn⟩ (x.1 + s)
            rw [hlin]; exact isDegLe_add (isDegLe_linear 3 (by omega) _) (isDegLe_const 3 _)
          · by_contra hnot
            have hlt : j.1 - N < g₀ := by omega
            have hmem : ∃ hg : j.1 - N < m,
                ¬ IsDegLe 3 (fun x : V => P.wireZ2 ⟨N + (j.1 - N), by omega⟩ (x.1 + s)) :=
              ⟨by omega, by
                have heq : (⟨N + (j.1 - N), by omega⟩ : Fin (N + m)) = ⟨j.1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rwa [heq]⟩
            exact Nat.find_min hex_g hlt hmem
        have hnot3_glob : ¬ IsDegLe 3 (P.wireZ2 ⟨N + g₀, by omega⟩) := fun h3 => by
          apply hnot3_V
          intro dirs x
          have hcomp := f2DerivIter_comp_affine V.subtype s dirs (P.wireZ2 ⟨N + g₀, by omega⟩) x
          change f2DerivIter dirs (fun z : V => P.wireZ2 ⟨N + g₀, by omega⟩ (V.subtype z + s)) x = 0
          rw [hcomp]; exact h3 (fun i => V.subtype (dirs i)) (V.subtype x + s)
        obtain ⟨L₁, L₂, hgate, hsymp⟩ := hr g₀ hg₀ hnot3_glob
        have hex_cut : ∃ (K : Submodule (ZMod 2) (Fin N → ZMod 2)) (s₁ : V) (c : ZMod 2)
            (L_other : MCAffine (N + g₀)),
            K ≤ V ∧ finrank (ZMod 2) V - finrank (ZMod 2) K ≤ r ∧
            ∀ x : K, P.wireZ2 ⟨N + g₀, by omega⟩ (x.1 + (s₁.1 + s)) =
              c * (boolToZ2 L_other.const +
                ∑ j : Fin (N + g₀), boolToZ2 (L_other.mask j) * P.wireZ2 ⟨j.1, by omega⟩ (x.1 + (s₁.1 + s))) := by
          rcases hsymp with h1 | h2
          · obtain ⟨K_V, s₁, c, hcodimK, hconst⟩ := tight_symp_half_rank_affine_collapse hr_pos h1 V s
            let K : Submodule (ZMod 2) (Fin N → ZMod 2) := K_V.map V.subtype
            refine ⟨K, s₁, c, L₂, by rintro _ ⟨z, _, rfl⟩; exact z.2, ?_, fun x => ?_⟩
            · rw [Submodule.finrank_map_subtype_eq]; exact hcodimK
            · rcases x.2 with ⟨z, hz, hzx⟩
              have hzx' : z.1 = x.1 := hzx
              rw [← hzx', hgate (z.1 + (s₁.1 + s)), hconst z hz]
          · obtain ⟨K_V, s₁, c, hcodimK, hconst⟩ := tight_symp_half_rank_affine_collapse hr_pos h2 V s
            let K : Submodule (ZMod 2) (Fin N → ZMod 2) := K_V.map V.subtype
            refine ⟨K, s₁, c, L₁, by rintro _ ⟨z, _, rfl⟩; exact z.2, ?_, fun x => ?_⟩
            · rw [Submodule.finrank_map_subtype_eq]; exact hcodimK
            · rcases x.2 with ⟨z, hz, hzx⟩
              have hzx' : z.1 = x.1 := hzx
              rw [← hzx', hgate (z.1 + (s₁.1 + s)), hconst z hz, mul_comm]
        obtain ⟨K, s₁, c, L_other, hleK, hcodimK, hwg_K⟩ := hex_cut
        let s' : Fin N → ZMod 2 := s₁.1 + s
        let v_op : V → ZMod 2 := fun z =>
          boolToZ2 L_other.const + ∑ j : Fin (N + g₀), boolToZ2 (L_other.mask j) * P.wireZ2 ⟨j.1, by omega⟩ (z.1 + s)
        have hv_deg3 : IsDegLe 3 v_op :=
          isDegLe_affine_wire_comb_affine P V s (boolToZ2 L_other.const) (N + g₀) (by omega)
            (fun j => boolToZ2 (L_other.mask j)) hprev_deg3
        -- Drop #1: `degQuotDimOnAffine P 3 K s' + 1 ≤ degQuotDimOnAffine P 3 V s` via `w_{g₀}`!
        have hdrop3 : degQuotDimOnAffine P 3 K s' + 1 ≤ degQuotDimOnAffine P 3 V s := by
          refine degQuotDimOnAffine_strict_drop_span P 3 hleK s s₁
            (fun z : V => P.wireZ2 ⟨N + g₀, by omega⟩ (z.1 + s))
            (Submodule.subset_span ⟨⟨N + g₀, by omega⟩, rfl⟩) hnot3_V ?_
          have hfn : (fun x : K => P.wireZ2 ⟨N + g₀, by omega⟩ ((Submodule.inclusion hleK x + s₁).1 + s)) =
              fun x : K => c * v_op (Submodule.inclusion hleK x + s₁) := by
            funext x
            have heq : (Submodule.inclusion hleK x + s₁).1 + s = x.1 + (s₁.1 + s) := by
              rw [Submodule.coe_add, Submodule.coe_inclusion, add_assoc]
            dsimp only [v_op]
            rw [heq]; exact hwg_K x
          rw [hfn]
          refine isDegLe_smul c (fun dirs x => ?_)
          have hcomp := f2DerivIter_comp_affine (Submodule.inclusion hleK) s₁ dirs v_op x
          change f2DerivIter dirs (fun z : K => v_op (Submodule.inclusion hleK z + s₁)) x = 0
          rw [hcomp]; exact hv_deg3 (fun i => Submodule.inclusion hleK (dirs i)) (Submodule.inclusion hleK x + s₁)
        -- Drop #2: `degQuotDimOnAffine P 2 K s' + 1 ≤ degQuotDimOnAffine P 2 V s` via `h := w_{g₀} + c * v_op`!
        let h_diff : V → ZMod 2 := fun z => P.wireZ2 ⟨N + g₀, by omega⟩ (z.1 + s) + c * v_op z
        have hh_not2 : ¬ IsDegLe 2 h_diff := by
          intro hh2; apply hnot3_V
          have heq : (fun z : V => P.wireZ2 ⟨N + g₀, by omega⟩ (z.1 + s)) = fun z => h_diff z + c * v_op z := by
            funext z; dsimp only [h_diff]; rw [add_assoc, zmod2_add_self, add_zero]
          rw [heq]; exact isDegLe_add (isDegLe_mono (by omega) hh2) (isDegLe_smul c hv_deg3)
        have hh_zero_K : IsDegLe 2 (fun x : K => h_diff (Submodule.inclusion hleK x + s₁)) := by
          have h0 : (fun x : K => h_diff (Submodule.inclusion hleK x + s₁)) = fun _ => 0 := by
            funext x; dsimp only [h_diff, v_op]
            have heq : (Submodule.inclusion hleK x + s₁).1 + s = x.1 + (s₁.1 + s) := by
              rw [Submodule.coe_add, Submodule.coe_inclusion, add_assoc]
            rw [heq, hwg_K x]; exact zmod2_add_self _
          rw [h0]; exact isDegLe_const 2 0
        have hh_mem2 : Submodule.Quotient.mk (p := degLeSubmodule V 2) h_diff ∈
            Submodule.span (ZMod 2)
              (Set.range fun i : Fin (N + m) =>
                Submodule.Quotient.mk (p := degLeSubmodule V 2) (fun x : V => P.wireZ2 i (x.1 + s))) := by
          let c0 : ZMod 2 := c * boolToZ2 L_other.const
          let coeff : Fin (N + m) → ZMod 2 := fun i =>
            (if i.1 = N + g₀ then (1 : ZMod 2) else 0) +
            (if h : i.1 < N + g₀ then c * boolToZ2 (L_other.mask ⟨i.1, h⟩) else 0)
          have hcomb : h_diff = fun z : V => c0 + ∑ i : Fin (N + m), coeff i * P.wireZ2 i (z.1 + s) := by
            funext z; dsimp only [h_diff, v_op, c0]
            have h1 : ∑ i : Fin (N + m), coeff i * P.wireZ2 i (z.1 + s) =
                (∑ i : Fin (N + m), (if i.1 = N + g₀ then (1 : ZMod 2) else 0) * P.wireZ2 i (z.1 + s)) +
                (∑ i : Fin (N + m), (if h : i.1 < N + g₀ then c * boolToZ2 (L_other.mask ⟨i.1, h⟩) else 0) *
                  P.wireZ2 i (z.1 + s)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by simp only [coeff]; ring
            rw [h1]
            have hleft : ∑ i : Fin (N + m), (if i.1 = N + g₀ then (1 : ZMod 2) else 0) * P.wireZ2 i (z.1 + s) =
                P.wireZ2 ⟨N + g₀, by omega⟩ (z.1 + s) := by
              have heq : ∀ i : Fin (N + m),
                  (if i.1 = N + g₀ then (1 : ZMod 2) else 0) * P.wireZ2 i (z.1 + s) =
                  if i = ⟨N + g₀, by omega⟩ then P.wireZ2 i (z.1 + s) else 0 := fun i => by
                by_cases hi : i = ⟨N + g₀, by omega⟩
                · subst hi; simp
                · have hne : i.1 ≠ N + g₀ := fun h => hi (Fin.ext h)
                  simp [hi, hne]
              simp_rw [heq]; simp
            have hright : ∑ i : Fin (N + m),
                  (if h : i.1 < N + g₀ then c * boolToZ2 (L_other.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i (z.1 + s) =
                c * ∑ j : Fin (N + g₀), boolToZ2 (L_other.mask j) * P.wireZ2 ⟨j.1, by omega⟩ (z.1 + s) := by
              calc ∑ i : Fin (N + m),
                    (if h : i.1 < N + g₀ then c * boolToZ2 (L_other.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i (z.1 + s)
                  = ∑ i ∈ Finset.univ.filter (fun i : Fin (N + m) => i.1 < N + g₀),
                      (if h : i.1 < N + g₀ then c * boolToZ2 (L_other.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i (z.1 + s) := by
                      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
                _ = ∑ j : Fin (N + g₀), (c * boolToZ2 (L_other.mask j)) * P.wireZ2 ⟨j.1, by omega⟩ (z.1 + s) := by
                      refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
                      · intro _ _; exact Finset.mem_univ _
                      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                      · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
                      · intro i hi; have hlt : i.1 < N + g₀ := (Finset.mem_filter.mp hi).2; simp [hlt]
                _ = c * ∑ j : Fin (N + g₀), boolToZ2 (L_other.mask j) * P.wireZ2 ⟨j.1, by omega⟩ (z.1 + s) := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            rw [hleft, hright]; ring
          rw [hcomb]
          exact affine_wire_comb_mem_degQuotAffine_span P V s c0 coeff
        have hdrop2 : degQuotDimOnAffine P 2 K s' + 1 ≤ degQuotDimOnAffine P 2 V s :=
          degQuotDimOnAffine_strict_drop_span P 2 hleK s s₁ h_diff hh_mem2 hh_not2 hh_zero_K
        have hΦ_drop : degQuotDimOnAffine P 2 K s' + (r - 1) * degQuotDimOnAffine P 3 K s' + r ≤ Φ := by
          have hr_mul : (r - 1) * (degQuotDimOnAffine P 3 K s' + 1) ≤ (r - 1) * degQuotDimOnAffine P 3 V s :=
            Nat.mul_le_mul_left (r - 1) hdrop3
          have hr_eq : (r - 1) * (degQuotDimOnAffine P 3 K s' + 1) =
              (r - 1) * degQuotDimOnAffine P 3 K s' + (r - 1) := by ring
          omega
        obtain ⟨W, s_W, hleW, hcodimW, hallW⟩ :=
          ih (degQuotDimOnAffine P 2 K s' + (r - 1) * degQuotDimOnAffine P 3 K s') (by omega) K s' rfl
        have hK_le : finrank (ZMod 2) K ≤ finrank (ZMod 2) V := Submodule.finrank_mono hleK
        have hW_le : finrank (ZMod 2) W ≤ finrank (ZMod 2) K := Submodule.finrank_mono hleW
        exact ⟨W, s_W, le_trans hleW hleK, by omega, hallW⟩

/-- **`[FRONT B2 HEADLINE — TIGHT RADICAL-FREE RANK-r DEGREE-4 PEELING (d₂ + (r - 1) · d₃)]`:**
For EVERY `n : ℕ`, EVERY `r ≥ 1`, and EVERY unbounded-degree circuit `C` computing `f2MM n`
satisfying `IsTightRankBoundedAbove3 r C.program` (every gate exceeding degree 3 factors with a
quadratic of symplectic half-rank `≤ r - 1` or a **radical-free** quadratic of half-rank `≤ r`,
i.e., whose linear part vanishes on the radical — covering both `Arf = 0` and `Arf = 1` classes,
though NOT all homogeneous quadratics such as `x y + x z + y z` or arbitrary rank-2 quadratics
such as `x y + z`):
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_2(C) + (r - 1) \cdot d_3(C)} \rfloor}\right)
  \;\le\; 3150 \cdot \mathrm{mcSize}(C). $$
On this factor class, the codimension budget `d₂ + (r - 1) d₃` sharpens Track 23's `d₂ + r d₃`
whenever `d₃ > 0` (at the same multiplier `3150`; Track 23 accepts a broader factor class without
radical-freeness) and sharpens Track 12's `2 d₂ + (r - 1) d₃` whenever `d₂ > 0` (at rank multiplier
`3150` vs Track 12's `2`). -/
theorem track30_tight_rank_bounded_deg4_beyond_track23 {n r : ℕ} (hr_pos : 1 ≤ r)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hr : IsTightRankBoundedAbove3 r C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + (r - 1) * degQuotDim C.program 3)) ≤
      3150 * C.mcSize := by
  have hΦ0 : degQuotDimOnAffine C.program 2 ⊤ 0 + (r - 1) * degQuotDimOnAffine C.program 3 ⊤ 0 =
      degQuotDim C.program 2 + (r - 1) * degQuotDim C.program 3 := by
    rw [degQuotDimOnAffine_zero, degQuotDimOnAffine_zero]; rfl
  obtain ⟨V_mid, s_mid, _, hpot, hall3_aff⟩ :=
    peel_above3_tight_rank_bounded hr_pos C.program hr
      (degQuotDim C.program 2 + (r - 1) * degQuotDim C.program 3) ⊤ 0 hΦ0
  let P_sh := shiftProgram s_mid C.program
  have hall3_sh : ∀ i : Fin (n * n + n * n + C.mcSize),
      IsDegLe 3 (fun x : V_mid => P_sh.wireZ2 i x.1) := fun i =>
    (shiftProgram_isDegLe_iff C.program V_mid s_mid i).mpr (hall3_aff i)
  obtain ⟨W, hleW, hcodimW, G, H, hspan_sh⟩ :=
    deg3_non_erasure_one_cut_peeling P_sh (degQuotDimOn P_sh 2 V_mid) V_mid rfl hall3_sh
  have hd2_eq : degQuotDimOn P_sh 2 V_mid = degQuotDimOnAffine C.program 2 V_mid s_mid :=
    degQuotDimOn_shiftProgram C.program V_mid s_mid
  have htop_dim : finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) =
      n * n + n * n := by rw [finrank_top, Module.finrank_fin_fun]
  have hVmid_le : finrank (ZMod 2) V_mid ≤ n * n + n * n := by
    have h := Submodule.finrank_le V_mid; rwa [Module.finrank_fin_fun] at h
  have hW_le : finrank (ZMod 2) W ≤ finrank (ZMod 2) V_mid := Submodule.finrank_mono hleW
  have hcodim_tot : (n * n + n * n) - finrank (ZMod 2) W ≤
      degQuotDim C.program 2 + (r - 1) * degQuotDim C.program 3 := by
    rw [htop_dim] at hpot
    rw [hd2_eq] at hcodimW
    omega
  have hspan_aff : ∀ w : Fin (n * n + n * n + C.mcSize), ∃ coeff : Fin (3150 * C.mcSize) → ZMod 2,
      ∀ x y : W, polarForm (fun z : W => C.program.wireZ2 w (z.1 + s_mid)) x y =
        ∑ k : Fin (3150 * C.mcSize), coeff k * (G k x * H k y) := fun w => by
    obtain ⟨coeff, hcoeff⟩ := hspan_sh w
    refine ⟨coeff, fun x y => ?_⟩
    rw [← shiftProgram_polarForm_eq C.program W s_mid w x y]
    exact hcoeff x y
  exact separable_polarForm_affine_tensor_rank_le C hcomp W s_mid hcodim_tot G H hspan_aff

/-- **`[COROLLARY — ZERO d₃ PENALTY FOR RANK-2 QUADRATIC FACTORS (r = 1)]`:**
When every gate exceeding degree 3 has a factor that is either affine or a radical-free rank-2
quadratic (`ℓ₁ ℓ₂ + c` or `ℓ₁ ℓ₂ + ℓ₁ + ℓ₂ + c`), ALL degree-4 / higher-degree gates peel with
**ZERO `d₃` penalty**, matching Track 23's exact degree-3 bound:
`f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize`! -/
theorem track30_rank2_quad_factor_deg4_zero_d3_penalty {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hr1 : IsTightRankBoundedAbove3 1 C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize := by
  simpa using track30_tight_rank_bounded_deg4_beyond_track23 (le_refl 1) C hcomp hr1

/-! ### 5.3 Wall 30E: Exact Degree-4 Quarter-Weight Dichotomy Wall -/

/-- The `k`-pair degree-4 product `f_k((a, b), (c, d)) = (a · b)(c · d)` on `4 k` variables. -/
def deg4WallFn (k : ℕ) :
    ((Fin k → ZMod 2) × (Fin k → ZMod 2)) × ((Fin k → ZMod 2) × (Fin k → ZMod 2)) → ZMod 2 :=
  fun p => dotProduct p.1.1 p.1.2 * dotProduct p.2.1 p.2.2

/-- Nondegenerate symplectic form `B(u, v) = u.1 · v.2 + u.2 · v.1` on `𝔽₂^k × 𝔽₂^k`:
any subspace of dimension `> k` is non-isotropic! -/
private lemma symp_non_isotropic_of_dim_gt {k : ℕ}
    (W : Submodule (ZMod 2) ((Fin k → ZMod 2) × (Fin k → ZMod 2)))
    (hdim : k < finrank (ZMod 2) W) :
    ∃ u ∈ W, ∃ v ∈ W, dotProduct u.1 v.2 + dotProduct u.2 v.1 = 1 := by
  let B : ((Fin k → ZMod 2) × (Fin k → ZMod 2)) →ₗ[ZMod 2]
      ((Fin k → ZMod 2) × (Fin k → ZMod 2)) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u =>
        { toFun := fun v => dotProduct u.1 v.2 + dotProduct u.2 v.1
          map_add' := fun v₁ v₂ => by
            simp only [Prod.snd_add, Prod.fst_add, dotProduct_add]; ring
          map_smul' := fun c v => by
            simp only [Prod.smul_snd, Prod.smul_fst, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
          add_dotProduct]; ring
      map_smul' := fun c u => LinearMap.ext fun v => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd,
          smul_dotProduct, smul_eq_mul, RingHom.id_apply]; ring }
  have hB_inj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    apply Prod.ext <;> funext i
    · have h0 := LinearMap.congr_fun hu (0, Pi.single i 1)
      simpa [B, dotProduct, Pi.single_apply] using h0
    · have h0 := LinearMap.congr_fun hu (Pi.single i 1, 0)
      simpa [B, dotProduct, Pi.single_apply] using h0
  by_contra hall
  push Not at hall
  have hiso : ∀ u ∈ W, ∀ v ∈ W, B u v = 0 := fun u hu v hv => by
    rcases zmod2_eq_zero_or_one (B u v) with h0 | h1
    · exact h0
    · exact absurd h1 (hall u hu v hv)
  let resW : (((Fin k → ZMod 2) × (Fin k → ZMod 2)) →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun φ => φ.comp W.subtype, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let φW : ((Fin k → ZMod 2) × (Fin k → ZMod 2)) →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2) := resW.comp B
  have hW_le_ker : W ≤ LinearMap.ker φW := fun u hu => LinearMap.ext fun v => hiso u hu v.1 v.2
  have hres_surj : Function.Surjective resW := fun ψ => by
    obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
    exact ⟨ψ.comp (Submodule.projectionOnto W U hWU), LinearMap.ext fun v => by
      change ψ (Submodule.projectionOnto W U hWU v.1) = ψ v
      rw [Submodule.projectionOnto_apply_left hWU v]⟩
  have hdual_dim : ∀ {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [FiniteDimensional (ZMod 2) M],
      finrank (ZMod 2) (M →ₗ[ZMod 2] ZMod 2) = finrank (ZMod 2) M := by
    intro M _ _ _
    let bM := Module.finBasis (ZMod 2) M
    let eD : (M →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] (Fin (finrank (ZMod 2) M) → ZMod 2) :=
      { toFun := fun φ i => φ (bM i)
        invFun := fun v =>
          { toFun := fun x => ∑ i, bM.repr x i * v i
            map_add' := fun x y => by simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c x => by
              simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring }
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        left_inv := fun φ => LinearMap.ext fun x => by
          change ∑ i, bM.repr x i * φ (bM i) = φ x
          conv_rhs => rw [← bM.sum_repr x, map_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
        right_inv := fun v => funext fun i => by
          change ∑ j, bM.repr (bM i) j * v j = v i
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hj, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ i) hm }
    rw [eD.finrank_eq, Module.finrank_fin_fun]
  have hB_surj : Function.Surjective B := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hB_inj, hdual_dim]
  have hφW_surj : Function.Surjective φW := hres_surj.comp hB_surj
  have hrn := LinearMap.finrank_range_add_finrank_ker φW
  rw [LinearMap.range_eq_top.mpr hφW_surj, finrank_top, hdual_dim,
    Module.finrank_prod, Module.finrank_fin_fun] at hrn
  have hW_ker_le : finrank (ZMod 2) W ≤ finrank (ZMod 2) (LinearMap.ker φW) := Submodule.finrank_mono hW_le_ker
  omega

/-- **`[WALL 30E — EXACT DEGREE-4 QUARTER-WEIGHT DICHOTOMY WALL]`:**
For EVERY `k ≥ 1`, the single-AND-gate degree-4 product
`deg4WallFn k ((a, b), (c, d)) = (∑_{i=1}^k a_i b_i)(∑_{i=1}^k c_i d_i)` on `4 k` variables:
1. Has degree `≤ 4` (`IsDegLe 4 (deg4WallFn k)`);
2. Has **strictly sub-quarter weight**: `4 * wtZ2 (deg4WallFn k) < Fintype.card _`;
3. **Resists EVERY affine subspace `W + s` of codimension `< k`** for dropping to `IsDegLe 3`
   (in particular, for `k ≥ 2`, NO single hyperplane cut drops `deg4WallFn k` to `IsDegLe 3`!);
4. Has two-argument `polarForm` separable rank **`≥ k * k`** (arbitrarily large, blowing up quadratically
   in `k`)!
Thus Track 23's `RM(3)` quarter-weight dichotomy ("1 cut to lower degree OR constant polar rank")
has **NO degree-4 analogue**! -/
theorem wall30E_deg4_quarter_weight_dichotomy (k : ℕ) :
    let E := ((Fin k → ZMod 2) × (Fin k → ZMod 2)) × ((Fin k → ZMod 2) × (Fin k → ZMod 2))
    IsDegLe 4 (deg4WallFn k) ∧
    4 * wtZ2 (deg4WallFn k) < Fintype.card E ∧
    (∀ (W : Submodule (ZMod 2) E) (s : E),
      4 * k - finrank (ZMod 2) W < k →
      ¬ IsDegLe 3 (fun z : W => deg4WallFn k (z.1 + s))) ∧
    (∀ {R : ℕ} (G H : Fin R → E → ZMod 2),
      (∀ x y : E, polarForm (deg4WallFn k) x y = ∑ r : Fin R, G r x * H r y) →
      k * k ≤ R) := by
  intro E
  let dp : (Fin k → ZMod 2) × (Fin k → ZMod 2) → ZMod 2 := fun p => dotProduct p.1 p.2
  have hdp_deg2 : IsDegLe 2 dp := by
    have hsum : ∀ (S : Finset (Fin k)),
        IsDegLe 2 (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => ∑ i ∈ S, p.1 i * p.2 i) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simpa using isDegLe_const 2 0
      | @insert a S ha ih =>
          have heq : (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => ∑ i ∈ insert a S, p.1 i * p.2 i) =
              (fun p => p.1 a * p.2 a) + (fun p => ∑ i ∈ S, p.1 i * p.2 i) := by
            funext p; simp [Finset.sum_insert ha]
          rw [heq]
          refine isDegLe_add (isDegLe_mul (d₁ := 1) (d₂ := 1) ?_ ?_) ih
          · exact isDegLe_linear 1 le_rfl ((coordLin a).comp (LinearMap.fst (ZMod 2) (Fin k → ZMod 2) (Fin k → ZMod 2)))
          · exact isDegLe_linear 1 le_rfl ((coordLin a).comp (LinearMap.snd (ZMod 2) (Fin k → ZMod 2) (Fin k → ZMod 2)))
    exact hsum Finset.univ
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. `IsDegLe 4 (deg4WallFn k)`
    exact isDegLe_mul (d₁ := 2) (d₂ := 2)
      (fun dirs x => by
        change f2DerivIter dirs (fun z : E => dp (LinearMap.fst (ZMod 2) ((Fin k → ZMod 2) × (Fin k → ZMod 2))
          ((Fin k → ZMod 2) × (Fin k → ZMod 2)) z)) x = 0
        rw [f2DerivIter_comp_linear (LinearMap.fst (ZMod 2) ((Fin k → ZMod 2) × (Fin k → ZMod 2))
          ((Fin k → ZMod 2) × (Fin k → ZMod 2))) dirs dp x]
        exact hdp_deg2 _ _)
      (fun dirs x => by
        change f2DerivIter dirs (fun z : E => dp (LinearMap.snd (ZMod 2) ((Fin k → ZMod 2) × (Fin k → ZMod 2))
          ((Fin k → ZMod 2) × (Fin k → ZMod 2)) z)) x = 0
        rw [f2DerivIter_comp_linear (LinearMap.snd (ZMod 2) ((Fin k → ZMod 2) × (Fin k → ZMod 2))
          ((Fin k → ZMod 2) × (Fin k → ZMod 2))) dirs dp x]
        exact hdp_deg2 _ _)
  · -- 2. Strictly sub-quarter weight: `wtZ2 (deg4WallFn k) = (wtZ2 dp)^2` and `2 * wtZ2 dp < 2^(2k)`!
    have hwt_prod : wtZ2 (deg4WallFn k) = wtZ2 dp * wtZ2 dp := by
      unfold wtZ2
      have hfilt : Finset.univ.filter (fun p : E => deg4WallFn k p = 1) =
          (Finset.univ.filter (fun u : (Fin k → ZMod 2) × (Fin k → ZMod 2) => dp u = 1)) ×ˢ
          (Finset.univ.filter (fun v : (Fin k → ZMod 2) × (Fin k → ZMod 2) => dp v = 1)) := by
        ext ⟨u, v⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, deg4WallFn, dp]
        constructor
        · intro h
          rcases zmod2_eq_zero_or_one (dotProduct u.1 u.2) with h1 | h1 <;>
            rcases zmod2_eq_zero_or_one (dotProduct v.1 v.2) with h2 | h2 <;> simp_all
        · rintro ⟨h1, h2⟩; rw [h1, h2, mul_one]
      rw [hfilt, Finset.card_product]
    have hdp_wt : 2 * wtZ2 dp + 2 ^ k = 2 ^ (2 * k) := two_mul_wtZ2_dotProduct k
    have h2k_pos : 0 < 2 ^ k := by positivity
    have hlt_dp : 2 * wtZ2 dp < 2 ^ (2 * k) := by omega
    have hcard_E : Fintype.card E = 2 ^ (2 * k) * 2 ^ (2 * k) := by
      simp only [E, Fintype.card_prod, card_fin_fun_zmod2, ← pow_add, two_mul]
    rw [hwt_prod, hcard_E]
    have hsq : (2 * wtZ2 dp) * (2 * wtZ2 dp) < 2 ^ (2 * k) * 2 ^ (2 * k) :=
      Nat.mul_lt_mul'' hlt_dp hlt_dp
    linarith
  · -- 3. Resists EVERY affine subspace `W + s` of codimension `< k` from dropping to `IsDegLe 3`!
    intro W s hcodim hdeg3
    let inlE := LinearMap.inl (ZMod 2) ((Fin k → ZMod 2) × (Fin k → ZMod 2)) ((Fin k → ZMod 2) × (Fin k → ZMod 2))
    let inrE := LinearMap.inr (ZMod 2) ((Fin k → ZMod 2) × (Fin k → ZMod 2)) ((Fin k → ZMod 2) × (Fin k → ZMod 2))
    let W₁ := W.comap inlE
    let W₂ := W.comap inrE
    have hdimE : finrank (ZMod 2) E = 4 * k := by
      simp only [E, Module.finrank_prod, Module.finrank_fin_fun]; omega
    have hdim_half : finrank (ZMod 2) ((Fin k → ZMod 2) × (Fin k → ZMod 2)) = 2 * k := by
      simp only [Module.finrank_prod, Module.finrank_fin_fun]; omega
    have hW₁_gt : k < finrank (ZMod 2) W₁ := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.range inlE)
      have hsup_le : finrank (ZMod 2) ↥(W ⊔ LinearMap.range inlE) ≤ 4 * k := by
        have h := Submodule.finrank_le (W ⊔ LinearMap.range inlE); rwa [hdimE] at h
      have hrg : finrank (ZMod 2) (LinearMap.range inlE) = 2 * k := by
        rw [LinearMap.finrank_range_of_inj (fun _ _ h => congrArg Prod.fst h), hdim_half]
      let e1 : W₁ ≃ₗ[ZMod 2] ↥(W ⊓ LinearMap.range inlE) :=
        { toFun := fun u => ⟨(u.1, 0), u.2, u.1, rfl⟩
          invFun := fun x => ⟨x.1.1, by
            rcases x.2.2 with ⟨u, hu⟩
            have hfst : x.1.1 = u := congrArg Prod.fst hu.symm
            have hsnd : x.1.2 = 0 := congrArg Prod.snd hu.symm
            change (x.1.1, 0) ∈ W
            rw [← hsnd]; exact x.2.1⟩
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun x => Subtype.ext (by
            rcases x.2.2 with ⟨u, hu⟩
            have h2 : (0 : (Fin k → ZMod 2) × (Fin k → ZMod 2)) = x.1.2 := congrArg Prod.snd hu
            exact Prod.ext rfl h2) }
      rw [hrg, ← e1.finrank_eq] at hsup; omega
    have hW₂_gt : k < finrank (ZMod 2) W₂ := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.range inrE)
      have hsup_le : finrank (ZMod 2) ↥(W ⊔ LinearMap.range inrE) ≤ 4 * k := by
        have h := Submodule.finrank_le (W ⊔ LinearMap.range inrE); rwa [hdimE] at h
      have hrg : finrank (ZMod 2) (LinearMap.range inrE) = 2 * k := by
        rw [LinearMap.finrank_range_of_inj (fun _ _ h => congrArg Prod.snd h), hdim_half]
      let e2 : W₂ ≃ₗ[ZMod 2] ↥(W ⊓ LinearMap.range inrE) :=
        { toFun := fun v => ⟨(0, v.1), v.2, v.1, rfl⟩
          invFun := fun x => ⟨x.1.2, by
            rcases x.2.2 with ⟨v, hv⟩
            have hfst : x.1.1 = 0 := congrArg Prod.fst hv.symm
            change (0, x.1.2) ∈ W
            rw [← hfst]; exact x.2.1⟩
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun x => Subtype.ext (by
            rcases x.2.2 with ⟨v, hv⟩
            have h1 : (0 : (Fin k → ZMod 2) × (Fin k → ZMod 2)) = x.1.1 := congrArg Prod.fst hv
            exact Prod.ext h1 rfl) }
      rw [hrg, ← e2.finrank_eq] at hsup; omega
    obtain ⟨d₁, hd₁, d₂, hd₂, hB₁⟩ := symp_non_isotropic_of_dim_gt W₁ hW₁_gt
    obtain ⟨d₃, hd₃, d₄, hd₄, hB₂⟩ := symp_non_isotropic_of_dim_gt W₂ hW₂_gt
    let dirs : Fin 4 → W := ![⟨(d₁, 0), hd₁⟩, ⟨(d₂, 0), hd₂⟩, ⟨(0, d₃), hd₃⟩, ⟨(0, d₄), hd₄⟩]
    have h0 := hdeg3 dirs 0
    have hcomp := f2DerivIter_comp_affine W.subtype s dirs (deg4WallFn k) 0
    change f2DerivIter dirs (fun z : W => deg4WallFn k (W.subtype z + s)) 0 = 0 at h0
    rw [hcomp] at h0
    have hdp_d2 : ∀ (u v x : (Fin k → ZMod 2) × (Fin k → ZMod 2)),
        f2Deriv u (f2Deriv v dp) x = dotProduct u.1 v.2 + dotProduct u.2 v.1 := fun u v x => by
      have h1 : ∀ y : (Fin k → ZMod 2) × (Fin k → ZMod 2),
          f2Deriv v dp y = dotProduct v.1 v.2 + dotProduct v.1 y.2 + dotProduct y.1 v.2 := fun y => by
        simp only [f2Deriv, dp, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]
        set t0 := dotProduct y.1 y.2
        calc (t0 + dotProduct v.1 y.2 + (dotProduct y.1 v.2 + dotProduct v.1 v.2)) + t0
            = (t0 + t0) + (dotProduct v.1 v.2 + dotProduct v.1 y.2 + dotProduct y.1 v.2) := by ring
          _ = dotProduct v.1 v.2 + dotProduct v.1 y.2 + dotProduct y.1 v.2 := by rw [zmod2_add_self, zero_add]
      change f2Deriv v dp (x + u) + f2Deriv v dp x = dotProduct u.1 v.2 + dotProduct u.2 v.1
      rw [h1 (x + u), h1 x]
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]
      set a0 := dotProduct v.1 v.2
      set a1 := dotProduct v.1 x.2
      set a2 := dotProduct x.1 v.2
      calc (a0 + (a1 + dotProduct v.1 u.2) + (a2 + dotProduct u.1 v.2)) + (a0 + a1 + a2)
          = (a0 + a0) + (a1 + a1) + (a2 + a2) + (dotProduct u.1 v.2 + dotProduct v.1 u.2) := by ring
        _ = dotProduct u.1 v.2 + dotProduct u.2 v.1 := by
            simp only [zmod2_add_self, zero_add]
            rw [dotProduct_comm v.1 u.2]
    -- Direct 4th derivative evaluation of product `(u, v) ↦ dp u * dp v` along `((d₁, 0), (d₂, 0), (0, d₃), (0, d₄))`!
    have hstep1 : ∀ p₁ p₂ : (Fin k → ZMod 2) × (Fin k → ZMod 2),
        f2Deriv (0, d₄) (deg4WallFn k) (p₁, p₂) = dp p₁ * f2Deriv d₄ dp p₂ := fun p₁ p₂ => by
      change dp (p₁ + 0) * dp (p₂ + d₄) + dp p₁ * dp p₂ = dp p₁ * (dp (p₂ + d₄) + dp p₂)
      rw [add_zero]; ring
    have hstep2 : ∀ p₁ p₂ : (Fin k → ZMod 2) × (Fin k → ZMod 2),
        f2Deriv (0, d₃) (f2Deriv (0, d₄) (deg4WallFn k)) (p₁, p₂) =
        dp p₁ * f2Deriv d₃ (f2Deriv d₄ dp) p₂ := fun p₁ p₂ => by
      change f2Deriv (0, d₄) (deg4WallFn k) (p₁ + 0, p₂ + d₃) + f2Deriv (0, d₄) (deg4WallFn k) (p₁, p₂) =
        dp p₁ * (f2Deriv d₄ dp (p₂ + d₃) + f2Deriv d₄ dp p₂)
      rw [add_zero, hstep1, hstep1]; ring
    have hstep3 : ∀ p₁ p₂ : (Fin k → ZMod 2) × (Fin k → ZMod 2),
        f2Deriv (d₂, 0) (f2Deriv (0, d₃) (f2Deriv (0, d₄) (deg4WallFn k))) (p₁, p₂) =
        f2Deriv d₂ dp p₁ * f2Deriv d₃ (f2Deriv d₄ dp) p₂ := fun p₁ p₂ => by
      change f2Deriv (0, d₃) (f2Deriv (0, d₄) (deg4WallFn k)) (p₁ + d₂, p₂ + 0) +
        f2Deriv (0, d₃) (f2Deriv (0, d₄) (deg4WallFn k)) (p₁, p₂) =
        (dp (p₁ + d₂) + dp p₁) * f2Deriv d₃ (f2Deriv d₄ dp) p₂
      rw [add_zero, hstep2, hstep2]; ring
    have hstep4 : ∀ p₁ p₂ : (Fin k → ZMod 2) × (Fin k → ZMod 2),
        f2Deriv (d₁, 0) (f2Deriv (d₂, 0) (f2Deriv (0, d₃) (f2Deriv (0, d₄) (deg4WallFn k)))) (p₁, p₂) =
        f2Deriv d₁ (f2Deriv d₂ dp) p₁ * f2Deriv d₃ (f2Deriv d₄ dp) p₂ := fun p₁ p₂ => by
      change f2Deriv (d₂, 0) (f2Deriv (0, d₃) (f2Deriv (0, d₄) (deg4WallFn k))) (p₁ + d₁, p₂ + 0) +
        f2Deriv (d₂, 0) (f2Deriv (0, d₃) (f2Deriv (0, d₄) (deg4WallFn k))) (p₁, p₂) =
        (f2Deriv d₂ dp (p₁ + d₁) + f2Deriv d₂ dp p₁) * f2Deriv d₃ (f2Deriv d₄ dp) p₂
      rw [add_zero, hstep3, hstep3]; ring
    change f2Deriv (d₁, 0) (f2Deriv (d₂, 0) (f2Deriv (0, d₃) (f2Deriv (0, d₄) (deg4WallFn k)))) (0 + s) = 0 at h0
    rw [zero_add] at h0
    rcases s with ⟨s₁, s₂⟩
    rw [hstep4 s₁ s₂, hdp_d2 d₁ d₂, hdp_d2 d₃ d₄, hB₁, hB₂, one_mul] at h0
    exact absurd h0 (by decide)
  · -- 4. Two-argument `polarForm` separable rank `≥ k * k` via exact `(k * k) × (k * k)` identity submatrix!
    intro R G H hGH
    let eIdx : Fin (k * k) ≃ Fin k × Fin k := finProdFinEquiv.symm
    let xs : Fin (k * k) → E := fun idx =>
      ((Pi.single (eIdx idx).1 1, 0), (Pi.single (eIdx idx).2 1, 0))
    let ys : Fin (k * k) → E := fun idx =>
      ((0, Pi.single (eIdx idx).1 1), (0, Pi.single (eIdx idx).2 1))
    refine separable_rank_ge_of_identity_submatrix hGH xs ys fun p q => ?_
    simp only [polarForm, deg4WallFn, xs, ys, Prod.mk_add_mk, add_zero, zero_add,
      Prod.fst_zero, Prod.snd_zero, dotProduct_zero, zero_dotProduct, mul_zero]
    have hdp_single : ∀ i j : Fin k,
        dotProduct (Pi.single i (1 : ZMod 2) : Fin k → ZMod 2) (Pi.single j 1) =
          if i = j then 1 else 0 := fun i j => by
      rw [dotProduct, Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [hij]
      · intro t _ hti; simp [Pi.single_apply, hti]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hdp_single, hdp_single]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : ¬ ((eIdx p).1 = (eIdx q).1 ∧ (eIdx p).2 = (eIdx q).2) := fun ⟨h1, h2⟩ =>
        hpq (eIdx.injective (Prod.ext h1 h2))
      by_cases h1 : (eIdx p).1 = (eIdx q).1
      · have h2 : (eIdx p).2 ≠ (eIdx q).2 := fun h2 => hne ⟨h1, h2⟩
        simp [hpq, h1, h2]
      · simp [hpq, h1]

end FrontB2TightDeg4AndWall30E

end RhoFloor.Frontier.Track30
