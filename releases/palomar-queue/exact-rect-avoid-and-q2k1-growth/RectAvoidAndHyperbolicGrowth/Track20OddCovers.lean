module

public import RectAvoidAndHyperbolicGrowth.Track20Hyperbolic

/-!
# Embedded Spread-Extension Recursion & Odd-`b` Hyperbolic Cover Upper Bounds

Self-contained pure-Mathlib4 constructions for spread-extension recursion over finite fields,
the universal `𝔽_q` odd-`b` cover upper bounds (`91` over `𝔽₃`, `274` over `𝔽₄` at `b = 5`),
and the explicit `𝔽₂` `b = 5` upper-bound witnesses (`ip_f2_b5_cover_le_20` and
`ip_f2_b5_full_cube_cover_le_51`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RectAvoidAndHyperbolicGrowth.Proofs

open scoped BigOperators Matrix
open Module Submodule

section OddHyperbolicCovers

/-! ### 2.3 Unified Spread-Extension Recursion, Universal `𝔽_q` Odd-`b` Covers, & Asymptotically Optimal `(1 + O(2^{-k})) · 2^{2k}` `𝔽₂` Covers -/

/-- Every finite field `K` has a finite field extension `F / K` of arbitrary degree `m ≥ 1`
(realized concretely as the splitting field of `X^(|K|^m) - X` over `K`). -/
private lemma exists_finite_field_extension_finrank.{u} {K : Type u} [Field K] [Fintype K]
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ (F : Type u) (_ : Field F) (_ : Fintype F) (_ : Algebra K F),
      finrank K F = m := by
  classical
  set q := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqm : 2 ≤ q ^ m := by
    calc 2 ≤ q := hq2
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm
  let f : Polynomial K := Polynomial.X ^ (q ^ m) - Polynomial.X
  let F := f.SplittingField
  have _ : FiniteDimensional K F := Polynomial.IsSplittingField.finiteDimensional F f
  have _ : Finite F := Module.finite_of_finite K
  let _ : Fintype F := Fintype.ofFinite F
  refine ⟨F, inferInstance, inferInstance, inferInstance, ?_⟩
  obtain ⟨p, hp_char⟩ := CharP.exists K
  have _ : CharP K p := hp_char
  obtain ⟨n, hp_prime, hq_eq⟩ := FiniteField.card K p
  have _ : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have _ : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  have hq_eq' : q = p ^ (n : ℕ) := hq_eq
  have hqm_pow : q ^ m = p ^ ((n : ℕ) * m) := by rw [hq_eq', ← pow_mul]
  have hf_deg : f.natDegree = q ^ m := by
    have hlt : (Polynomial.X : Polynomial K).natDegree < (Polynomial.X ^ (q ^ m) : Polynomial K).natDegree := by
      simp; omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hf_monic : f.Monic := by
    have hlt : (Polynomial.X : Polynomial K).degree < (Polynomial.X ^ (q ^ m) : Polynomial K).degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_X]; exact_mod_cast (by omega : 1 < q ^ m)
    exact (Polynomial.monic_X_pow (q ^ m)).sub_of_left hlt
  have hq_cast0 : ((q ^ m : ℕ) : K) = 0 := by
    rw [hqm_pow, Nat.cast_pow]
    have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
    rw [hp0, zero_pow (by have := n.2; positivity)]
  have hf_deriv : Polynomial.derivative f = -1 := by
    dsimp only [f]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      hq_cast0, map_zero, zero_mul, zero_sub]
  have hf_sep : f.Separable := by
    rw [Polynomial.Separable, hf_deriv]
    exact ⟨0, -1, by ring⟩
  have hfF_map_sep : (f.map (algebraMap K F)).Separable := hf_sep.map
  have hfF_splits : (f.map (algebraMap K F)).Splits := Polynomial.SplittingField.splits f
  have hroots_nodup : (f.map (algebraMap K F)).roots.Nodup := Polynomial.nodup_roots hfF_map_sep
  have hroots_card : (f.map (algebraMap K F)).roots.card = q ^ m := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hfF_splits,
      Polynomial.natDegree_map_eq_of_injective (algebraMap K F).injective, hf_deg]
  let S : Subalgebra K F :=
    { carrier := { x : F | x ^ (q ^ m) = x }
      mul_mem' := fun {a b} ha hb => by change (a * b) ^ (q ^ m) = a * b; rw [mul_pow, ha, hb]
      one_mem' := by change (1 : F) ^ (q ^ m) = 1; exact one_pow _
      add_mem' := fun {a b} ha hb => by
        change (a + b) ^ (q ^ m) = a + b
        rw [hqm_pow, add_pow_char_pow, ← hqm_pow, ha, hb]
      zero_mem' := by change (0 : F) ^ (q ^ m) = 0; exact zero_pow (by omega)
      algebraMap_mem' := fun c => by
        change (algebraMap K F c) ^ (q ^ m) = algebraMap K F c
        rw [← map_pow]
        congr 1
        have hpow : ∀ k : ℕ, c ^ (q ^ k) = c := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card]
        exact hpow m }
  have hrootSet_le : f.rootSet F ⊆ (S : Set F) := by
    intro x hx
    rw [Polynomial.mem_rootSet_of_ne hf_monic.ne_zero] at hx
    have hx' : x ^ (q ^ m) - x = 0 := by simpa [f, Polynomial.aeval_def] using hx
    exact sub_eq_zero.mp hx'
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← Polynomial.IsSplittingField.adjoin_rootSet F f]
    exact Algebra.adjoin_le hrootSet_le
  have hall_roots : (f.map (algebraMap K F)).roots.toFinset = Finset.univ := by
    ext x
    simp only [Multiset.mem_toFinset, Finset.mem_univ, iff_true]
    rw [Polynomial.mem_roots (hf_monic.map (algebraMap K F)).ne_zero, Polynomial.IsRoot]
    have hxS : x ∈ S := by rw [hS_top]; trivial
    have hx_eq : x ^ (q ^ m) = x := hxS
    simp [f, hx_eq]
  have hcardF : Fintype.card F = q ^ m := by
    rw [← Finset.card_univ, ← hall_roots, Multiset.toFinset_card_of_nodup hroots_nodup, hroots_card]
  have hcard_dim : Fintype.card F = q ^ finrank K F :=
    Module.card_eq_pow_finrank (K := K) (V := F)
  have hpow_eq : q ^ finrank K F = q ^ m := hcard_dim.symm.trans hcardF
  exact Nat.pow_right_injective (by omega : 2 ≤ q) hpow_eq

/-- Standard-form hyperbolic isometry: any disjoint pair `W_A ⊓ W_B = ⊥` of `m`-dimensional
totally singular subspaces of `Q_m⁻¹(0)` is transported to `{y = 0}` and `{x = 0}` by a
hyperbolic linear equivalence `Φ` preserving `Q_m`. -/
private lemma hyperbolic_disjoint_pair_to_coord {K : Type*} [Field K] {m : ℕ}
    (W_A W_B : Submodule K ((Fin m → K) × (Fin m → K)))
    (hdA : finrank K W_A = m) (hdB : finrank K W_B = m)
    (hQA : ∀ w ∈ W_A, hyperbolicQ K m w = 0) (hQB : ∀ w ∈ W_B, hyperbolicQ K m w = 0)
    (hdisj : W_A ⊓ W_B = ⊥) :
    ∃ Φ : ((Fin m → K) × (Fin m → K)) ≃ₗ[K] ((Fin m → K) × (Fin m → K)),
      (∀ z, hyperbolicQ K m (Φ z) = hyperbolicQ K m z) ∧
      (∀ z, z ∈ W_A ↔ (Φ z).2 = 0) ∧
      (∀ z, z ∈ W_B ↔ (Φ z).1 = 0) := by
  classical
  have hisoA : W_A ≤ hypPerp W_A := (hyperbolic_const_sheet_totally_isotropic 0 W_A 0
    (fun w hw => by simpa using hQA w hw)).1
  have hisoB : W_B ≤ hypPerp W_B := (hyperbolic_const_sheet_totally_isotropic 0 W_B 0
    (fun w hw => by simpa using hQB w hw)).1
  have hsup : W_A ⊔ W_B = ⊤ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W_A W_B
    rw [hdisj, finrank_bot, add_zero, hdA, hdB] at h
    exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_prod, Module.finrank_fin_fun]; omega)
  let addMap : (W_A × W_B) →ₗ[K] ((Fin m → K) × (Fin m → K)) :=
    { toFun := fun uv => uv.1.1 + uv.2.1
      map_add' := fun _ _ => by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add] }
  have hadd_inj : Function.Injective addMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ huv
    have hsum0 : u + v = 0 := huv
    have hu_eq : u = -v := eq_neg_of_add_eq_zero_left hsum0
    have hu0 : u = 0 := by
      have : u ∈ W_A ⊓ W_B := ⟨hu, hu_eq ▸ W_B.neg_mem hv⟩
      rwa [hdisj, Submodule.mem_bot] at this
    have hv0 : v = 0 := by rw [hu0, zero_add] at hsum0; exact hsum0
    ext <;> simp [hu0, hv0]
  have hadd_surj : Function.Surjective addMap := fun z => by
    have hz : z ∈ W_A ⊔ W_B := by rw [hsup]; trivial
    rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, hv, rfl⟩
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  let eSplit : ((Fin m → K) × (Fin m → K)) ≃ₗ[K] (W_A × W_B) :=
    (LinearEquiv.ofBijective addMap ⟨hadd_inj, hadd_surj⟩).symm
  have heSplit : ∀ z, (eSplit z).1.1 + (eSplit z).2.1 = z :=
    (LinearEquiv.ofBijective addMap ⟨hadd_inj, hadd_surj⟩).apply_symm_apply
  let bA : Module.Basis (Fin m) K W_A := (Module.finBasis K W_A).reindex (finCongr hdA)
  -- Nondegenerate polar pairing `ψ : W_B →ₗ (Fin m → K)`, `v ↦ (i ↦ ω (bA i) v)`.
  let ψ : W_B →ₗ[K] (Fin m → K) :=
    { toFun := fun v i => hyperbolicPolar K m (bA i).1 v.1
      map_add' := fun _ _ => funext fun i => by simp [map_add]
      map_smul' := fun c _ => funext fun i => by simp [map_smul] }
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hvA : ∀ u ∈ W_A, hyperbolicPolar K m u v.1 = 0 := by
      intro u hu
      have hrep := (bA.sum_repr ⟨u, hu⟩).symm
      have hu' : u = ∑ i : Fin m, bA.repr ⟨u, hu⟩ i • (bA i).1 := by
        have := congrArg Subtype.val hrep; rw [Submodule.coe_sum] at this; exact this
      rw [hu', map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hi := congrFun hv i
      change hyperbolicPolar K m (bA i).1 v.1 = 0 at hi
      rw [hi, mul_zero]
    have hv_all : ∀ z, hyperbolicPolar K m v.1 z = 0 := fun z => by
      rw [← heSplit z, map_add, hyperbolicPolar_symm v.1 (eSplit z).1.1,
        hvA _ (eSplit z).1.2, hisoB v.2 _ (eSplit z).2.2, add_zero]
    exact Subtype.ext (hyperbolicPolar_nondegen v.1 hv_all)
  have hψ_surj : Function.Surjective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hdB, Module.finrank_fin_fun])).mp hψ_inj
  let eB : W_B ≃ₗ[K] (Fin m → K) := LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  let Φ : ((Fin m → K) × (Fin m → K)) ≃ₗ[K] ((Fin m → K) × (Fin m → K)) :=
    eSplit.trans (LinearEquiv.prodCongr bA.equivFun eB)
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro z
    set u := (eSplit z).1
    set v := (eSplit z).2
    have hzu : z = u.1 + v.1 := (heSplit z).symm
    rw [hzu, hyperbolicQ_add, hQA u.1 u.2, hQB v.1 v.2, zero_add, add_zero]
    -- Show `hyperbolicQ (Φ (u + v)) = hyperbolicPolar u v`!
    have hΦ1 : (Φ (u.1 + v.1)).1 = bA.equivFun u := by
      change (bA.equivFun (eSplit (u.1 + v.1)).1) = bA.equivFun u
      congr 1; exact congrArg Prod.fst (eSplit.apply_symm_apply (u, v))
    have hΦ2 : (Φ (u.1 + v.1)).2 = eB v := by
      change (eB (eSplit (u.1 + v.1)).2) = eB v
      congr 1; exact congrArg Prod.snd (eSplit.apply_symm_apply (u, v))
    change dotProduct (Φ (u.1 + v.1)).1 (Φ (u.1 + v.1)).2 = hyperbolicPolar K m u.1 v.1
    rw [hΦ1, hΦ2]
    have hu' : u.1 = ∑ i : Fin m, bA.equivFun u i • (bA i).1 := by
      have := congrArg Subtype.val (bA.sum_repr u).symm
      rw [Submodule.coe_sum] at this; exact this
    conv_rhs => rw [hu', map_sum, LinearMap.sum_apply]
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; rfl
  · intro z
    constructor
    · intro hz
      have hsp : eSplit z = (⟨z, hz⟩, 0) :=
        eSplit.symm.injective (by rw [eSplit.symm_apply_apply]; change z = z + 0; rw [add_zero])
      change eB (eSplit z).2 = 0
      rw [hsp, map_zero]
    · intro h0
      have hv0 : (eSplit z).2 = 0 := eB.injective (by simpa [Φ] using h0)
      have hz_eq : z = (eSplit z).1.1 := by have := heSplit z; rw [hv0, ZeroMemClass.coe_zero, add_zero] at this; exact this.symm
      rw [hz_eq]; exact (eSplit z).1.2
  · intro z
    constructor
    · intro hz
      have hsp : eSplit z = (0, ⟨z, hz⟩) :=
        eSplit.symm.injective (by rw [eSplit.symm_apply_apply]; change z = 0 + z; rw [zero_add])
      change bA.equivFun (eSplit z).1 = 0
      rw [hsp, map_zero]
    · intro h0
      have hu0 : (eSplit z).1 = 0 := bA.equivFun.injective (by simpa [Φ] using h0)
      have hz_eq : z = (eSplit z).2.1 := by have := heSplit z; rw [hu0, ZeroMemClass.coe_zero, zero_add] at this; exact this.symm
      rw [hz_eq]; exact (eSplit z).2.2

/-- **`[HEADLINE B2.3 — UNIFIED ARBITRARY-𝔽_q SPREAD-EXTENSION RECURSION Q_m → Q_{r+m}]`:**
Over **EVERY** finite field `K` (`q = |K|`), given:
- `2 ≤ r ≤ m`, `3 ≤ N`,
- an `r`-dimensional `K`-space `E` with a symmetric nondegenerate bilinear form `β` and a spread
  of `q^{r - 1}` alternating maps `M : A → (E →ₗ E)` (`M α₀ = 0`, `M α₁` injective, covering `y⊥`
  for every `y ≠ 0`),
- a linear `m`-subspace cover of `Q_m⁻¹(0)` of size `N` containing two disjoint sheets `W_A ⊓ W_B = ⊥`,
there exists a linear `(r + m)`-subspace cover of `Q_{r+m}⁻¹(0)` of exact size
**`q^{r + m - 1} + N - 2`** that STILL contains two disjoint `(r + m)`-subspaces! -/
theorem hyperbolic_spread_extension_step {K : Type*} [Field K] [Fintype K]
    {r m N : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m) (hN : 3 ≤ N)
    {E : Type*} [AddCommGroup E] [Module K E] [Fintype E]
    (hdimE : finrank K E = r)
    (β : E →ₗ[K] E →ₗ[K] K)
    (hβ_symm : ∀ x y : E, β x y = β y x)
    (hβ_nd : ∀ x : E, (∀ y : E, β x y = 0) → x = 0)
    {A : Type*} [Fintype A] (hcardA : Fintype.card A = Fintype.card K ^ (r - 1))
    (α₀ α₁ : A) (hα₀₁ : α₀ ≠ α₁)
    (M : A → (E →ₗ[K] E))
    (hM_alt : ∀ α (y : E), β (M α y) y = 0)
    (hM₀ : M α₀ = 0)
    (hM₁_inj : Function.Injective (M α₁))
    (hM_cov : ∀ x y : E, y ≠ 0 → β x y = 0 → ∃ α : A, M α y = x)
    (Wm : Fin N → Submodule K ((Fin m → K) × (Fin m → K)))
    (αA αB : Fin N) (hAB : αA ≠ αB) (hdisj : Wm αA ⊓ Wm αB = ⊥)
    (hWm_dim : ∀ i, finrank K (Wm i) = m)
    (hWm_Q : ∀ i, ∀ w ∈ Wm i, hyperbolicQ K m w = 0)
    (hWm_cov : ∀ z : (Fin m → K) × (Fin m → K), hyperbolicQ K m z = 0 → ∃ i, z ∈ Wm i) :
    ∃ (W : Fin (Fintype.card K ^ (r + m - 1) + N - 2) →
        Submodule K ((Fin (r + m) → K) × (Fin (r + m) → K)))
      (αA' αB' : Fin (Fintype.card K ^ (r + m - 1) + N - 2)),
      αA' ≠ αB' ∧ W αA' ⊓ W αB' = ⊥ ∧
      (∀ i, finrank K (W i) = r + m) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ K (r + m) w = 0) ∧
      (∀ z : (Fin (r + m) → K) × (Fin (r + m) → K), hyperbolicQ K (r + m) z = 0 → ∃ i, z ∈ W i) := by
  classical
  set q := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  -- Step 1: Transport `Wm` so that `Wm' αA = {y = 0}` and `Wm' αB = {x = 0}`!
  obtain ⟨Ψ, hΨ_Q, hΨ_A, hΨ_B⟩ := hyperbolic_disjoint_pair_to_coord (Wm αA) (Wm αB)
    (hWm_dim αA) (hWm_dim αB) (hWm_Q αA) (hWm_Q αB) hdisj
  let Wm' : Fin N → Submodule K ((Fin m → K) × (Fin m → K)) := fun i => (Wm i).map Ψ.toLinearMap
  have hWm'_dim : ∀ i, finrank K (Wm' i) = m := fun i => by
    rw [LinearEquiv.finrank_map_eq, hWm_dim i]
  have hWm'_Q : ∀ i, ∀ w ∈ Wm' i, hyperbolicQ K m w = 0 := fun i w hw => by
    rcases hw with ⟨u, hu, rfl⟩
    change hyperbolicQ K m (Ψ u) = 0
    rw [hΨ_Q]; exact hWm_Q i u hu
  have hWm'_cov : ∀ z, hyperbolicQ K m z = 0 → ∃ i, z ∈ Wm' i := fun z hz => by
    have hinv : hyperbolicQ K m (Ψ.symm z) = 0 := by rw [← hΨ_Q, Ψ.apply_symm_apply]; exact hz
    obtain ⟨i, hi⟩ := hWm_cov (Ψ.symm z) hinv
    exact ⟨i, ⟨Ψ.symm z, hi, Ψ.apply_symm_apply z⟩⟩
  have hWm'_A : ∀ z, z ∈ Wm' αA ↔ z.2 = 0 := fun z => by
    simp only [Wm', Submodule.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact (hΨ_A u).mp hu
    · intro hz; refine ⟨Ψ.symm z, (hΨ_A (Ψ.symm z)).mpr (by simpa using hz), Ψ.apply_symm_apply z⟩
  have hWm'_B : ∀ z, z ∈ Wm' αB ↔ z.1 = 0 := fun z => by
    simp only [Wm', Submodule.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact (hΨ_B u).mp hu
    · intro hz; refine ⟨Ψ.symm z, (hΨ_B (Ψ.symm z)).mpr (by simpa using hz), Ψ.apply_symm_apply z⟩
  -- Step 2: Construct degree-`m` finite field extension `F / K` with nondegenerate trace pairing `Tr(u * v)`!
  obtain ⟨F, _, _, _, hdimF⟩ := exists_finite_field_extension_finrank (K := K) (m := m) (by omega)
  have _ : FiniteDimensional K F := Module.finite_of_finrank_pos (by omega)
  let tr : F →ₗ[K] K := Algebra.trace K F
  have htr_nd : ∀ u : F, (∀ v : F, tr (u * v) = 0) → u = 0 := fun u hu =>
    (traceForm_nondegenerate K F).1 u hu
  have hcardF : Fintype.card F = q ^ m := by
    rw [Module.card_eq_pow_finrank (K := K) (V := F), hdimF]
  -- Build a hyperbolic isometry `Θm : (F × F) ≃ₗ[K] ((Fin m → K) × (Fin m → K))` with `Q_m (Θm (x', y')) = tr (x' * y')`!
  let trBil : F →ₗ[K] F →ₗ[K] K :=
    { toFun := fun u =>
        { toFun := fun v => tr (u * v)
          map_add' := fun v₁ v₂ => by simp [mul_add]
          map_smul' := fun c v => by simp }
      map_add' := fun u₁ u₂ => by apply LinearMap.ext; intro v; simp [add_mul]
      map_smul' := fun c u => by apply LinearMap.ext; intro v; simp }
  have htrBil_inj : Function.Injective trBil := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu; exact htr_nd u fun v => by simpa [trBil] using LinearMap.congr_fun hu v
  have htrBil_surj : Function.Surjective trBil :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_linearMap, Module.finrank_self, mul_one])).mp htrBil_inj
  let trEquiv : F ≃ₗ[K] (F →ₗ[K] K) := LinearEquiv.ofBijective trBil ⟨htrBil_inj, htrBil_surj⟩
  let bF : Module.Basis (Fin m) K F := (Module.finBasis K F).reindex (finCongr hdimF)
  let evalF : (Fin m → K) ≃ₗ[K] (F →ₗ[K] K) :=
    { toFun := fun y =>
        { toFun := fun u => dotProduct (bF.repr u) y
          map_add' := fun _ _ => by simp [add_dotProduct]
          map_smul' := fun _ _ => by simp [smul_dotProduct] }
      invFun := fun ψ i => ψ (bF i)
      left_inv := fun y => by ext i; simp [dotProduct, Finsupp.single_apply]
      right_inv := fun ψ => by
        apply LinearMap.ext; intro u
        have hu := (bF.sum_repr u).symm
        change ∑ i : Fin m, bF.repr u i * ψ (bF i) = ψ u
        conv_rhs => rw [hu, map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul]
      map_add' := fun _ _ => by apply LinearMap.ext; intro u; simp [dotProduct_add]
      map_smul' := fun _ _ => by apply LinearMap.ext; intro u; simp [dotProduct_smul] }
  let ΘmL : F ≃ₗ[K] (Fin m → K) := bF.equivFun
  let ΘmR : F ≃ₗ[K] (Fin m → K) := trEquiv.trans evalF.symm
  let Θm : (F × F) ≃ₗ[K] ((Fin m → K) × (Fin m → K)) := LinearEquiv.prodCongr ΘmL ΘmR
  have hΘm_Q : ∀ p : F × F, hyperbolicQ K m (Θm p) = tr (p.1 * p.2) := fun ⟨u, v⟩ => by
    change dotProduct (bF.equivFun u) (evalF.symm (trEquiv v)) = tr (u * v)
    have h1 : evalF (evalF.symm (trEquiv v)) u = trEquiv v u :=
      LinearMap.congr_fun (evalF.apply_symm_apply (trEquiv v)) u
    have h2 : evalF (evalF.symm (trEquiv v)) u = dotProduct (bF.equivFun u) (evalF.symm (trEquiv v)) := rfl
    rw [← h2, h1]; change tr (v * u) = tr (u * v); rw [mul_comm]
  -- Similarly build a hyperbolic isometry `Φ : ((Fin (r + m) → K)²) ≃ₗ[K] ((E × F) × (E × F))`
  -- with `β (Φ z).1.1 (Φ z).2.1 + tr ((Φ z).1.2 * (Φ z).2.2) = hyperbolicQ K (r + m) z`!
  let EF := E × F
  let βEF : EF →ₗ[K] EF →ₗ[K] K :=
    { toFun := fun p₁ =>
        { toFun := fun p₂ => β p₁.1 p₂.1 + tr (p₁.2 * p₂.2)
          map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
            change β p₁.1 (a₁ + a₂) + tr (p₁.2 * (b₁ + b₂)) =
              (β p₁.1 a₁ + tr (p₁.2 * b₁)) + (β p₁.1 a₂ + tr (p₁.2 * b₂))
            rw [map_add, mul_add, map_add]; ring
          map_smul' := fun c ⟨a, b⟩ => by
            change β p₁.1 (c • a) + tr (p₁.2 * (c • b)) = c * (β p₁.1 a + tr (p₁.2 * b))
            rw [map_smul, mul_smul_comm, map_smul, smul_eq_mul, smul_eq_mul]; ring }
      map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
        apply LinearMap.ext; intro p₂
        change β (a₁ + a₂) p₂.1 + tr ((b₁ + b₂) * p₂.2) =
          (β a₁ p₂.1 + tr (b₁ * p₂.2)) + (β a₂ p₂.1 + tr (b₂ * p₂.2))
        rw [map_add, LinearMap.add_apply, add_mul, map_add]; ring
      map_smul' := fun c ⟨a, b⟩ => by
        apply LinearMap.ext; intro p₂
        change β (c • a) p₂.1 + tr ((c • b) * p₂.2) = c * (β a p₂.1 + tr (b * p₂.2))
        rw [map_smul, LinearMap.smul_apply, smul_mul_assoc, map_smul, smul_eq_mul, smul_eq_mul]; ring }
  have hβEF_symm : ∀ p₁ p₂ : EF, βEF p₁ p₂ = βEF p₂ p₁ := fun p₁ p₂ => by
    change β p₁.1 p₂.1 + tr (p₁.2 * p₂.2) = β p₂.1 p₁.1 + tr (p₂.2 * p₁.2)
    rw [hβ_symm, mul_comm]
  have hβEF_nd : ∀ p : EF, (∀ q : EF, βEF p q = 0) → p = 0 := fun ⟨e, u⟩ h => by
    have he : e = 0 := hβ_nd e fun y => by simpa [βEF] using h (y, 0)
    have hu : u = 0 := htr_nd u fun v => by simpa [βEF] using h (0, v)
    exact Prod.ext he hu
  have hdimEF : finrank K EF = r + m := by rw [Module.finrank_prod, hdimE, hdimF]
  have hβEF_inj : Function.Injective βEF := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp; exact hβEF_nd p fun q => by simpa using LinearMap.congr_fun hp q
  have hβEF_surj : Function.Surjective βEF :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_linearMap, Module.finrank_self, mul_one])).mp hβEF_inj
  let βEFEquiv : EF ≃ₗ[K] (EF →ₗ[K] K) := LinearEquiv.ofBijective βEF ⟨hβEF_inj, hβEF_surj⟩
  let bEF : Module.Basis (Fin (r + m)) K EF := (Module.finBasis K EF).reindex (finCongr hdimEF)
  let evalEF : (Fin (r + m) → K) ≃ₗ[K] (EF →ₗ[K] K) :=
    { toFun := fun y =>
        { toFun := fun p => dotProduct (bEF.repr p) y
          map_add' := fun _ _ => by simp [add_dotProduct]
          map_smul' := fun _ _ => by simp [smul_dotProduct] }
      invFun := fun ψ i => ψ (bEF i)
      left_inv := fun y => by ext i; simp [dotProduct, Finsupp.single_apply]
      right_inv := fun ψ => by
        apply LinearMap.ext; intro p
        have hp := (bEF.sum_repr p).symm
        change ∑ i : Fin (r + m), bEF.repr p i * ψ (bEF i) = ψ p
        conv_rhs => rw [hp, map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul]
      map_add' := fun _ _ => by apply LinearMap.ext; intro p; simp [dotProduct_add]
      map_smul' := fun _ _ => by apply LinearMap.ext; intro p; simp [dotProduct_smul] }
  let Φ : ((Fin (r + m) → K) × (Fin (r + m) → K)) ≃ₗ[K] (EF × EF) :=
    LinearEquiv.prodCongr bEF.equivFun.symm (evalEF.trans βEFEquiv.symm)
  have hΦ_Q : ∀ z, βEF (Φ z).1 (Φ z).2 = hyperbolicQ K (r + m) z := fun ⟨x, y⟩ => by
    change βEF (bEF.equivFun.symm x) (βEFEquiv.symm (evalEF y)) = dotProduct x y
    rw [hβEF_symm]
    have h1 : βEF (βEFEquiv.symm (evalEF y)) (bEF.equivFun.symm x) = evalEF y (bEF.equivFun.symm x) :=
      LinearMap.congr_fun (βEFEquiv.apply_symm_apply (evalEF y)) _
    rw [h1]
    change dotProduct (bEF.repr (bEF.equivFun.symm x)) y = dotProduct x y
    have h2 : bEF.repr (bEF.equivFun.symm x) = x := by
      ext i; exact congrFun (bEF.equivFun.apply_symm_apply x) i
    rw [h2]
  -- Step 3: Build injective `Ω : E →ₗ[K] F` and its `β`/`Tr`-adjoint `Ωstar : F →ₗ[K] E`!
  let bE : Module.Basis (Fin r) K E := (Module.finBasis K E).reindex (finCongr hdimE)
  let Ω : E →ₗ[K] F := bE.constr K (fun i => bF ⟨i.1, lt_of_lt_of_le i.isLt hrm⟩)
  have hΩ_inj : Function.Injective Ω := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro e he
    have hsum : ∑ i : Fin r, bE.repr e i • bF ⟨i.1, lt_of_lt_of_le i.isLt hrm⟩ = 0 := by
      have h1 : Ω e = ∑ i : Fin r, bE.repr e i • bF ⟨i.1, lt_of_lt_of_le i.isLt hrm⟩ := by
        conv_lhs => rw [← bE.sum_repr e, map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [Ω]
      exact h1.symm.trans he
    have h0 : ∀ i : Fin r, bE.repr e i = 0 := fun i => by
      let c : Fin m → K := fun j => if h : j.1 < r then bE.repr e ⟨j.1, h⟩ else 0
      have hcomb : ∑ j : Fin m, c j • bF j = 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j : Fin m => j.1 < r)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ j.1 < r), c j • bF j = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [c, (Finset.mem_filter.mp hj).2]
        rw [hzero, add_zero, ← hsum]
        symm
        refine Finset.sum_nbij (fun i : Fin r => (⟨i.1, lt_of_lt_of_le i.isLt hrm⟩ : Fin m))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
          (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ => by simp [c, i.isLt])
      have hc := Fintype.linearIndependent_iff.mp bF.linearIndependent c hcomb ⟨i.1, lt_of_lt_of_le i.isLt hrm⟩
      simpa [c, i.isLt] using hc
    rw [← bE.sum_repr e]
    exact Finset.sum_eq_zero fun i _ => by rw [h0 i, zero_smul]
  have hβ_inj : Function.Injective β := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro e he; exact hβ_nd e fun y => by simpa using LinearMap.congr_fun he y
  have hβ_surj : Function.Surjective β :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_linearMap, Module.finrank_self, mul_one])).mp hβ_inj
  let βEquiv : E ≃ₗ[K] (E →ₗ[K] K) := LinearEquiv.ofBijective β ⟨hβ_inj, hβ_surj⟩
  let Ωstar : F →ₗ[K] E :=
    { toFun := fun u => βEquiv.symm
        { toFun := fun y => tr (u * Ω y)
          map_add' := fun y₁ y₂ => by simp [mul_add]
          map_smul' := fun c y => by simp }
      map_add' := fun u₁ u₂ => βEquiv.injective (by
        rw [map_add, βEquiv.apply_symm_apply, βEquiv.apply_symm_apply, βEquiv.apply_symm_apply]
        apply LinearMap.ext; intro y
        change tr ((u₁ + u₂) * Ω y) = tr (u₁ * Ω y) + tr (u₂ * Ω y)
        rw [add_mul, map_add])
      map_smul' := fun c u => βEquiv.injective (by
        rw [map_smul, βEquiv.apply_symm_apply, βEquiv.apply_symm_apply]
        apply LinearMap.ext; intro y
        change tr ((c • u) * Ω y) = c * tr (u * Ω y)
        rw [smul_mul_assoc, map_smul, smul_eq_mul]) }
  have hΩ_adj : ∀ (u : F) (y : E), β (Ωstar u) y = tr (u * Ω y) := fun u y =>
    LinearMap.congr_fun (βEquiv.apply_symm_apply _) y
  have hΩstar_mul_surj : ∀ (a : F), a ≠ 0 → Function.Surjective (fun t : F => -(Ωstar (a * t))) := by
    intro a ha
    let φa : F →ₗ[K] E :=
      { toFun := fun t => -(Ωstar (a * t))
        map_add' := fun t₁ t₂ => by
          change -(Ωstar (a * (t₁ + t₂))) = -(Ωstar (a * t₁)) + -(Ωstar (a * t₂))
          rw [mul_add, map_add, neg_add]
        map_smul' := fun c t => by
          change -(Ωstar (a * (c • t))) = c • -(Ωstar (a * t))
          rw [mul_smul_comm, map_smul, smul_neg] }
    change Function.Surjective φa
    rw [← LinearMap.range_eq_top]
    by_contra hne_top
    have hlt : finrank K (LinearMap.range φa) < r := by
      have hle : finrank K (LinearMap.range φa) ≤ r := by rw [← hdimE]; exact Submodule.finrank_le _
      by_contra hge
      exact hne_top (Submodule.eq_top_of_finrank_eq (by rw [hdimE]; omega))
    -- Pick nonzero `y ∈ E` orthogonal to `range φa` under `β`!
    let ψ : E →ₗ[K] (LinearMap.range φa →ₗ[K] K) :=
      { toFun := fun y => (β y).comp (LinearMap.range φa).subtype
        map_add' := fun y₁ y₂ => by apply LinearMap.ext; intro v; simp
        map_smul' := fun c y => by apply LinearMap.ext; intro v; simp }
    have hker_pos : 0 < finrank K (LinearMap.ker ψ) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ψ
      have hrg_le : finrank K (LinearMap.range ψ) ≤ finrank K (LinearMap.range φa) := by
        have h := Submodule.finrank_le (LinearMap.range ψ)
        rwa [Module.finrank_linearMap, Module.finrank_self, mul_one] at h
      rw [hdimE] at hrn; omega
    have hker_ne : LinearMap.ker ψ ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨y, hy_ker, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have htr0 : ∀ t : F, tr ((a * Ω y) * t) = 0 := fun t => by
      have h := LinearMap.congr_fun hy_ker ⟨φa t, ⟨t, rfl⟩⟩
      change β y (-(Ωstar (a * t))) = 0 at h
      rw [map_neg, neg_eq_zero, hβ_symm, hΩ_adj] at h
      have hrew : (a * Ω y) * t = a * t * Ω y := by ring
      rw [hrew]; exact h
    have haΩ : a * Ω y = 0 := htr_nd (a * Ω y) htr0
    have hΩy : Ω y = 0 := (mul_eq_zero.mp haΩ).resolve_left ha
    exact hy_ne (hΩ_inj (by rw [hΩy, map_zero]))
  -- Step 4: Define the `((A \ {α₀}) × F) ⊕ F ⊕ (Fin N \ {αA, αB})` family of linear `(r+m)`-subspaces in `EF × EF`!
  let Anz := { α : A // α ≠ α₀ }
  let Rest := { i : Fin N // i ≠ αA ∧ i ≠ αB }
  let ι := (Anz × F) ⊕ (F ⊕ Rest)
  have hcardAnz : Fintype.card Anz = q ^ (r - 1) - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcardA]
  have hcardRest : Fintype.card Rest = N - 2 := by
    have heq : (Finset.univ.filter fun i : Fin N => i ≠ αA ∧ i ≠ αB) =
        ((Finset.univ : Finset (Fin N)).erase αA).erase αB := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact and_comm
    rw [Fintype.card_subtype, heq,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hAB.symm, Finset.mem_univ αB⟩),
      Finset.card_erase_of_mem (Finset.mem_univ αA), Finset.card_univ, Fintype.card_fin]
    omega
  have hcardι : Fintype.card ι = q ^ (r + m - 1) + N - 2 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_sum, hcardAnz, hcardF, hcardRest]
    have h1 : 1 ≤ q ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
    have hmul : (q ^ (r - 1) - 1) * q ^ m + q ^ m = q ^ (r - 1) * q ^ m := by
      conv_rhs => rw [show q ^ (r - 1) = (q ^ (r - 1) - 1) + 1 by omega, add_mul, one_mul]
    have hpow : q ^ (r - 1) * q ^ m = q ^ (r + m - 1) := by
      rw [← pow_add]; congr 1; omega
    omega
  let eι : ι ≃ Fin (q ^ (r + m - 1) + N - 2) := Fintype.equivFinOfCardEq hcardι
  let subEF : ι → Submodule K (EF × EF)
    | Sum.inl (α, t) =>
        { carrier := { p | p.1.1 = -(Ωstar (p.1.2 * t)) + M α.1 p.2.1 ∧ p.2.2 = Ω p.2.1 * t }
          zero_mem' := by simp
          add_mem' := fun {p₁ p₂} h₁ h₂ => by
            refine ⟨?_, ?_⟩
            · change p₁.1.1 + p₂.1.1 = -(Ωstar ((p₁.1.2 + p₂.1.2) * t)) + M α.1 (p₁.2.1 + p₂.2.1)
              rw [h₁.1, h₂.1, add_mul, map_add, map_add, neg_add]; abel
            · change p₁.2.2 + p₂.2.2 = Ω (p₁.2.1 + p₂.2.1) * t
              rw [h₁.2, h₂.2, map_add, add_mul]
          smul_mem' := fun c {p} hp => by
            refine ⟨?_, ?_⟩
            · change c • p.1.1 = -(Ωstar ((c • p.1.2) * t)) + M α.1 (c • p.2.1)
              rw [hp.1, smul_mul_assoc, map_smul, map_smul, smul_add, smul_neg]
            · change c • p.2.2 = Ω (c • p.2.1) * t
              rw [hp.2, map_smul, smul_mul_assoc] }
    | Sum.inr (Sum.inl s) =>
        { carrier := { p | p.1.1 = -(Ωstar (p.2.2 * s)) ∧ p.1.2 = Ω p.2.1 * s }
          zero_mem' := by simp
          add_mem' := fun {p₁ p₂} h₁ h₂ => by
            refine ⟨?_, ?_⟩
            · change p₁.1.1 + p₂.1.1 = -(Ωstar ((p₁.2.2 + p₂.2.2) * s))
              rw [h₁.1, h₂.1, add_mul, map_add, neg_add]
            · change p₁.1.2 + p₂.1.2 = Ω (p₁.2.1 + p₂.2.1) * s
              rw [h₁.2, h₂.2, map_add, add_mul]
          smul_mem' := fun c {p} hp => by
            refine ⟨?_, ?_⟩
            · change c • p.1.1 = -(Ωstar ((c • p.2.2) * s))
              rw [hp.1, smul_mul_assoc, map_smul, smul_neg]
            · change c • p.1.2 = Ω (c • p.2.1) * s
              rw [hp.2, map_smul, smul_mul_assoc] }
    | Sum.inr (Sum.inr j) =>
        { carrier := { p | p.2.1 = 0 ∧ Θm (p.1.2, p.2.2) ∈ Wm' j.1 }
          zero_mem' := ⟨rfl, by
            change Θm ((0 : F), (0 : F)) ∈ Wm' j.1
            rw [show ((0 : F), (0 : F)) = (0 : F × F) from rfl, map_zero]
            exact (Wm' j.1).zero_mem⟩
          add_mem' := fun {p₁ p₂} h₁ h₂ => by
            refine ⟨?_, ?_⟩
            · change p₁.2.1 + p₂.2.1 = 0; rw [h₁.1, h₂.1, add_zero]
            · change Θm (p₁.1.2 + p₂.1.2, p₁.2.2 + p₂.2.2) ∈ Wm' j.1
              have : (p₁.1.2 + p₂.1.2, p₁.2.2 + p₂.2.2) = (p₁.1.2, p₁.2.2) + (p₂.1.2, p₂.2.2) := rfl
              rw [this, map_add]; exact (Wm' j.1).add_mem h₁.2 h₂.2
          smul_mem' := fun c {p} hp => by
            refine ⟨?_, ?_⟩
            · change c • p.2.1 = 0; rw [hp.1, smul_zero]
            · change Θm (c • p.1.2, c • p.2.2) ∈ Wm' j.1
              have : (c • p.1.2, c • p.2.2) = c • (p.1.2, p.2.2) := rfl
              rw [this, map_smul]; exact (Wm' j.1).smul_mem c hp.2 }
  let W : Fin (q ^ (r + m - 1) + N - 2) → Submodule K ((Fin (r + m) → K) × (Fin (r + m) → K)) :=
    fun idx => (subEF (eι.symm idx)).comap Φ.toLinearMap
  let idxA := eι (Sum.inl (⟨α₁, hα₀₁.symm⟩, 0))
  let idxB := eι (Sum.inr (Sum.inl 0))
  refine ⟨W, idxA, idxB, fun h => Sum.inl_ne_inr (eι.injective h), ?_, ?_, ?_, ?_⟩
  · -- Disjoint pair `G_{α₁, 0} ⊓ L_0 = ⊥`!
    rw [Submodule.eq_bot_iff]
    intro z ⟨hzA, hzB⟩
    simp only [W, idxA, idxB, Equiv.symm_apply_apply] at hzA hzB
    rcases hzA with ⟨hxH_A, hy'_A⟩
    rcases hzB with ⟨hxH_B, hx'_B⟩
    simp only [mul_zero, map_zero, neg_zero, zero_add] at hxH_A hy'_A hxH_B hx'_B
    have hM1y : M α₁ (Φ z).2.1 = 0 := hxH_A.symm.trans hxH_B
    have hyH0 : (Φ z).2.1 = 0 := hM₁_inj (by rw [hM1y, map_zero])
    have hΦ0 : Φ z = 0 := Prod.ext (Prod.ext hxH_B hx'_B) (Prod.ext hyH0 hy'_A)
    exact Φ.injective (by rw [hΦ0, map_zero])
  · -- Every sheet has `finrank = r + m`!
    intro idx
    have hcomap : finrank K (W idx) = finrank K (subEF (eι.symm idx)) := by
      have hmap : (W idx).map Φ.toLinearMap = subEF (eι.symm idx) := by
        ext v; simp only [Submodule.mem_map, W, Submodule.mem_comap]
        exact ⟨fun ⟨u, hu, hvu⟩ => hvu ▸ hu, fun hv => ⟨Φ.symm v, by simpa using hv, Φ.apply_symm_apply v⟩⟩
      rw [← hmap, LinearEquiv.finrank_map_eq]
    rw [hcomap]
    suffices ∀ γ : ι, finrank K (subEF γ) = r + m from this (eι.symm idx)
    intro γ
    rcases γ with ⟨α, t⟩ | s | j
    · let eqv : subEF (Sum.inl (α, t)) ≃ₗ[K] (F × E) :=
        { toFun := fun p => (p.1.1.2, p.1.2.1)
          invFun := fun xy => ⟨((-(Ωstar (xy.1 * t)) + M α.1 xy.2, xy.1), (xy.2, Ω xy.2 * t)), ⟨rfl, rfl⟩⟩
          left_inv := fun p => by
            rcases p with ⟨⟨⟨xH, x'⟩, ⟨yH, y'⟩⟩, hxH, hy'⟩
            exact Subtype.ext (Prod.ext (Prod.ext hxH.symm rfl) (Prod.ext rfl hy'.symm))
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [eqv.finrank_eq, Module.finrank_prod, hdimF, hdimE, add_comm]
    · let eqv : subEF (Sum.inr (Sum.inl s)) ≃ₗ[K] (E × F) :=
        { toFun := fun p => (p.1.2.1, p.1.2.2)
          invFun := fun xy => ⟨((-(Ωstar (xy.2 * s)), Ω xy.1 * s), (xy.1, xy.2)), ⟨rfl, rfl⟩⟩
          left_inv := fun p => by
            rcases p with ⟨⟨⟨xH, x'⟩, ⟨yH, y'⟩⟩, hxH, hx'⟩
            exact Subtype.ext (Prod.ext (Prod.ext hxH.symm hx'.symm) (Prod.ext rfl rfl))
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [eqv.finrank_eq, Module.finrank_prod, hdimE, hdimF]
    · let eqv : subEF (Sum.inr (Sum.inr j)) ≃ₗ[K] (E × Wm' j.1) :=
        { toFun := fun p => (p.1.1.1, ⟨Θm (p.1.1.2, p.1.2.2), p.2.2⟩)
          invFun := fun xw => ⟨((xw.1, (Θm.symm xw.2.1).1), (0, (Θm.symm xw.2.1).2)),
            ⟨rfl, by simp [Prod.mk.eta]⟩⟩
          left_inv := fun p => by
            rcases p with ⟨⟨⟨xH, x'⟩, ⟨yH, y'⟩⟩, hyH, hW⟩
            apply Subtype.ext; apply Prod.ext
            · apply Prod.ext
              · rfl
              · exact congrArg Prod.fst (Θm.symm_apply_apply (x', y'))
            · apply Prod.ext
              · exact hyH.symm
              · change (Θm.symm (Θm (x', y'))).2 = y'
                exact congrArg Prod.snd (Θm.symm_apply_apply (x', y'))
          right_inv := fun xw => by
            rcases xw with ⟨xH, ⟨w, hw⟩⟩
            apply Prod.ext
            · rfl
            · apply Subtype.ext
              change Θm ((Θm.symm w).1, (Θm.symm w).2) = w
              rw [Prod.mk.eta, Θm.apply_symm_apply]
          map_add' := fun p q => by
            apply Prod.ext
            · rfl
            · apply Subtype.ext
              change Θm (p.1.1.2 + q.1.1.2, p.1.2.2 + q.1.2.2) = Θm (p.1.1.2, p.1.2.2) + Θm (q.1.1.2, q.1.2.2)
              rw [← map_add]; rfl
          map_smul' := fun c p => by
            apply Prod.ext
            · rfl
            · apply Subtype.ext
              change Θm (c • p.1.1.2, c • p.1.2.2) = c • Θm (p.1.1.2, p.1.2.2)
              rw [← map_smul]; rfl }
      rw [eqv.finrank_eq, Module.finrank_prod, hdimE, hWm'_dim j.1]
  · -- Every sheet is totally singular (`Q_{r+m} = 0`)!
    intro idx w hw
    rw [← hΦ_Q w]
    change β (Φ w).1.1 (Φ w).2.1 + tr ((Φ w).1.2 * (Φ w).2.2) = 0
    have hw' : Φ w ∈ subEF (eι.symm idx) := hw
    generalize eι.symm idx = γ at hw'
    rcases γ with ⟨α, t⟩ | s | j
    · rcases hw' with ⟨hxH, hy'⟩
      rw [hxH, hy', map_add, LinearMap.add_apply, map_neg, LinearMap.neg_apply,
        hΩ_adj, hM_alt α.1, add_zero]
      have hrew : (Φ w).1.2 * (Ω (Φ w).2.1 * t) = (Φ w).1.2 * t * Ω (Φ w).2.1 := by ring
      rw [hrew, neg_add_cancel]
    · rcases hw' with ⟨hxH, hx'⟩
      rw [hxH, hx', map_neg, LinearMap.neg_apply, hΩ_adj]
      have hrew : Ω (Φ w).2.1 * s * (Φ w).2.2 = (Φ w).2.2 * s * Ω (Φ w).2.1 := by ring
      rw [hrew, neg_add_cancel]
    · rcases hw' with ⟨hyH, hW⟩
      rw [hyH, map_zero, zero_add, ← hΘm_Q ((Φ w).1.2, (Φ w).2.2)]
      exact hWm'_Q j.1 _ hW
  · -- 100% coverage of `Q_{r+m}⁻¹(0)`!
    intro z hQ
    rw [← hΦ_Q z] at hQ
    change β (Φ z).1.1 (Φ z).2.1 + tr ((Φ z).1.2 * (Φ z).2.2) = 0 at hQ
    suffices ∃ γ : ι, Φ z ∈ subEF γ by
      obtain ⟨γ, hγ⟩ := this
      exact ⟨eι γ, by simpa [W] using hγ⟩
    set xH := (Φ z).1.1; set x' := (Φ z).1.2; set yH := (Φ z).2.1; set y' := (Φ z).2.2
    by_cases hyH : yH ≠ 0
    · have hΩy : Ω yH ≠ 0 := fun h0 => hyH (hΩ_inj (by rw [h0, map_zero]))
      let t : F := (Ω yH)⁻¹ * y'
      let s : F := (Ω yH)⁻¹ * x'
      have hxt_eq_ys : x' * t = y' * s := by dsimp only [t, s]; ring
      let xBase : E := -(Ωstar (x' * t))
      have hβ_diff : β (xH - xBase) yH = 0 := by
        rw [map_sub, LinearMap.sub_apply]
        dsimp only [xBase]
        rw [map_neg, LinearMap.neg_apply, sub_neg_eq_add, hΩ_adj]
        have hmul : x' * t * Ω yH = x' * y' := by
          dsimp only [t]
          calc x' * ((Ω yH)⁻¹ * y') * Ω yH = x' * y' * ((Ω yH)⁻¹ * Ω yH) := by ring
            _ = x' * y' := by rw [inv_mul_cancel₀ hΩy, mul_one]
        rw [hmul]; exact hQ
      obtain ⟨α, hα⟩ := hM_cov (xH - xBase) yH hyH hβ_diff
      by_cases hα0 : α = α₀
      · subst hα0
        rw [hM₀, LinearMap.zero_apply] at hα
        have hxH_eq : xH = -(Ωstar (y' * s)) := by
          have : xH = xBase := sub_eq_zero.mp hα.symm
          rw [this]; dsimp only [xBase]; rw [hxt_eq_ys]
        have hx'_eq : x' = Ω yH * s := by
          dsimp only [s]; rw [← mul_assoc, mul_inv_cancel₀ hΩy, one_mul]
        exact ⟨Sum.inr (Sum.inl s), ⟨hxH_eq, hx'_eq⟩⟩
      · refine ⟨Sum.inl (⟨α, hα0⟩, t), ⟨?_, ?_⟩⟩
        · change xH = -(Ωstar (x' * t)) + M α yH
          rw [hα]; dsimp only [xBase]; abel
        · change y' = Ω yH * t
          dsimp only [t]; rw [← mul_assoc, mul_inv_cancel₀ hΩy, one_mul]
    · push Not at hyH
      rw [hyH, map_zero, zero_add] at hQ
      by_cases hy' : y' = 0
      · by_cases hx' : x' = 0
        · -- `((xH, 0), (0, 0))` lies in ANY lifted sheet `j ∈ Rest` (exists since `3 ≤ N`)!
          have hRest_pos : 0 < Fintype.card Rest := by rw [hcardRest]; omega
          obtain ⟨j⟩ := Fintype.card_pos_iff.mp hRest_pos
          refine ⟨Sum.inr (Sum.inr j), ⟨hyH, ?_⟩⟩
          change Θm (x', y') ∈ Wm' j.1
          rw [hx', hy', show ((0 : F), (0 : F)) = (0 : F × F) from rfl, map_zero]
          exact (Wm' j.1).zero_mem
        · -- `yH = 0, y' = 0, x' ≠ 0`: covered by `G_{α₁, t}`!
          obtain ⟨t, ht⟩ := hΩstar_mul_surj x' hx' xH
          refine ⟨Sum.inl (⟨α₁, hα₀₁.symm⟩, t), ⟨?_, ?_⟩⟩
          · change xH = -(Ωstar (x' * t)) + M α₁ yH
            rw [hyH, map_zero, add_zero]; exact ht.symm
          · change y' = Ω yH * t
            rw [hy', hyH, map_zero, zero_mul]
      · by_cases hx' : x' = 0
        · -- `yH = 0, x' = 0, y' ≠ 0`: covered by `L_s`!
          obtain ⟨s, hs⟩ := hΩstar_mul_surj y' hy' xH
          refine ⟨Sum.inr (Sum.inl s), ⟨hs.symm, ?_⟩⟩
          change x' = Ω yH * s
          rw [hx', hyH, map_zero, zero_mul]
        · -- `yH = 0, x' ≠ 0, y' ≠ 0`: `Θm (x', y') ∈ Q_m⁻¹(0)` lies outside `Wm' αA` and `Wm' αB`, hence in `Rest`!
          have hQm : hyperbolicQ K m (Θm (x', y')) = 0 := by rw [hΘm_Q]; exact hQ
          obtain ⟨i, hi⟩ := hWm'_cov (Θm (x', y')) hQm
          have hiA : i ≠ αA := fun hEq => by
            subst hEq
            have h2 := (hWm'_A (Θm (x', y'))).mp hi
            have : y' = 0 := ΘmR.injective (by simpa [Θm] using h2)
            exact hy' this
          have hiB : i ≠ αB := fun hEq => by
            subst hEq
            have h1 := (hWm'_B (Θm (x', y'))).mp hi
            have : x' = 0 := ΘmL.injective (by simpa [Θm] using h1)
            exact hx' this
          exact ⟨Sum.inr (Sum.inr ⟨i, hiA, hiB⟩), ⟨hyH, hi⟩⟩

/-- Exact universal `𝔽_q` odd-`b` (`b = 2k + 1`) upper-bound recurrence (`r = 2` step):
`oddCoverUBFq q 1 = q² + q`, `oddCoverUBFq q (k + 1) = q^{2(k+1)} + oddCoverUBFq q k - 2`. -/
def oddCoverUBFq (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => q ^ 2 + q
  | k + 1 => q ^ (2 * (k + 1)) + oddCoverUBFq q k - 2

private lemma oddCoverUBFq_ge_three {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    3 ≤ oddCoverUBFq q k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      change 3 ≤ q ^ 2 + q
      nlinarith
    | succ k' =>
      change 3 ≤ q ^ (2 * (k' + 2)) + oddCoverUBFq q (k' + 1) - 2
      have h1 := ih (by omega)
      have h2 : 4 ≤ q ^ (2 * (k' + 2)) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
          _ ≤ q ^ (2 * (k' + 2)) := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- **`[HEADLINE B2.4 — UNIVERSAL ALL-ODD-b LINEAR COVER UPPER BOUND OVER EVERY FINITE FIELD 𝔽_q]`:**
Over **EVERY** finite field `K` (`q = |K|`) and EVERY `k ≥ 1` (`b = 2k + 1 ≥ 3`), there exist
**`oddCoverUBFq q k`** linear `(2k + 1)`-dimensional totally singular subspaces covering all of
`Q_{2k+1}⁻¹(0) ⊆ K^{2k+1} × K^{2k+1}` (with a disjoint pair):
- `b = 3` (`k = 1`): **`q² + q`** (EXACT!),
- `b = 5` (`k = 2`): **`q⁴ + q² + q - 2`** (`20` over `𝔽₂`, `91` over `𝔽₃`, `274` over `𝔽₄`),
- General `k ≥ 1`: **`q^{2k} + q^{2k - 2} + … + q² + q - 2(k - 1)`**! -/
theorem hyperbolic_odd_fiber0_cover_ub_fq (K : Type*) [Field K] [Fintype K] {k : ℕ} (hk : 1 ≤ k) :
    ∃ (W : Fin (oddCoverUBFq (Fintype.card K) k) →
        Submodule K ((Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K)))
      (αA αB : Fin (oddCoverUBFq (Fintype.card K) k)),
      αA ≠ αB ∧ W αA ⊓ W αB = ⊥ ∧
      (∀ i, finrank K (W i) = 2 * k + 1) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ K (2 * k + 1) w = 0) ∧
      (∀ z : (Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K),
        hyperbolicQ K (2 * k + 1) z = 0 → ∃ i, z ∈ W i) := by
  classical
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have h1 : oddCoverUBFq (Fintype.card K) 1 = Fintype.card K ^ 2 + Fintype.card K := rfl
      rw [h1]; exact hyperbolic_b3_fiber0_cover_ub_general K
    | succ k' =>
      set m := 2 * (k' + 1) + 1
      obtain ⟨Wm, αA, αB, hAB, hdisj, hdim, hQ, hcov⟩ := ih (by omega)
      -- Apply `hyperbolic_spread_extension_step` with `r = 2`, `E = K × K`, `M α (y₀, y₁) = (α y₁, -(α y₀))`!
      let β2 : (K × K) →ₗ[K] (K × K) →ₗ[K] K :=
        { toFun := fun p =>
            { toFun := fun q => p.1 * q.1 + p.2 * q.2
              map_add' := fun _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring
              map_smul' := fun c _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
          map_add' := fun _ _ => by apply LinearMap.ext; intro q; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add]; ring
          map_smul' := fun c _ => by apply LinearMap.ext; intro q; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
      have hβ2_symm : ∀ x y : K × K, β2 x y = β2 y x := fun x y => by change x.1 * y.1 + x.2 * y.2 = y.1 * x.1 + y.2 * x.2; ring
      have hβ2_nd : ∀ x : K × K, (∀ y : K × K, β2 x y = 0) → x = 0 := fun ⟨a, b⟩ h =>
        Prod.ext (by simpa [β2] using h (1, 0)) (by simpa [β2] using h (0, 1))
      let M2 : K → ((K × K) →ₗ[K] (K × K)) := fun α =>
        { toFun := fun y => (α * y.2, -(α * y.1))
          map_add' := fun _ _ => by apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
          map_smul' := fun c _ => by apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring }
      have hM2_alt : ∀ α (y : K × K), β2 (M2 α y) y = 0 := fun α ⟨y₀, y₁⟩ => by
        change (α * y₁) * y₀ + (-(α * y₀)) * y₁ = 0; ring
      have hM2_0 : M2 0 = 0 := by apply LinearMap.ext; intro y; simp [M2]
      have hM2_1_inj : Function.Injective (M2 1) := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        simp only [M2, LinearMap.coe_mk, AddHom.coe_mk, one_mul, neg_inj] at h1 h2
        exact Prod.ext h2 h1
      have hM2_cov : ∀ x y : K × K, y ≠ 0 → β2 x y = 0 → ∃ α : K, M2 α y = x := fun ⟨x₀, x₁⟩ ⟨y₀, y₁⟩ hy hβ0 => by
        change x₀ * y₀ + x₁ * y₁ = 0 at hβ0
        by_cases hy1 : y₁ ≠ 0
        · refine ⟨x₀ * y₁⁻¹, Prod.ext ?_ ?_⟩
          · change x₀ * y₁⁻¹ * y₁ = x₀; rw [mul_assoc, inv_mul_cancel₀ hy1, mul_one]
          · change -(x₀ * y₁⁻¹ * y₀) = x₁
            have h1 : y₁ * (-(x₀ * y₁⁻¹ * y₀) - x₁) = 0 := by
              have : y₁ * (-(x₀ * y₁⁻¹ * y₀) - x₁) = -(x₀ * y₀ * (y₁ * y₁⁻¹) + x₁ * y₁) := by ring
              rw [this, mul_inv_cancel₀ hy1, mul_one, hβ0, neg_zero]
            exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hy1)
        · push Not at hy1
          have hy0 : y₀ ≠ 0 := fun h0 => hy (Prod.ext h0 hy1)
          rw [hy1, mul_zero, add_zero] at hβ0
          have hx0 : x₀ = 0 := (mul_eq_zero.mp hβ0).resolve_right hy0
          refine ⟨-(x₁ * y₀⁻¹), Prod.ext ?_ ?_⟩
          · change -(x₁ * y₀⁻¹) * y₁ = x₀; rw [hy1, mul_zero, hx0]
          · change -(-(x₁ * y₀⁻¹) * y₀) = x₁; rw [neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
      have hN3 : 3 ≤ oddCoverUBFq (Fintype.card K) (k' + 1) := oddCoverUBFq_ge_three hq2 (by omega)
      have hdimE2 : finrank K (K × K) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
      obtain ⟨W', αA', αB', hAB', hdisj', hdim', hQ', hcov'⟩ :=
        hyperbolic_spread_extension_step (r := 2) (m := m) (N := oddCoverUBFq (Fintype.card K) (k' + 1))
          (le_refl 2) (by dsimp only [m]; omega) hN3 hdimE2 β2 hβ2_symm hβ2_nd
          (by simp) (0 : K) (1 : K) zero_ne_one M2 hM2_alt hM2_0 hM2_1_inj hM2_cov
          Wm αA αB hAB hdisj hdim hQ hcov
      have hdim_eq : 2 + m = 2 * (k' + 2) + 1 := by dsimp only [m]; omega
      have hcard_eq : Fintype.card K ^ (2 + m - 1) + oddCoverUBFq (Fintype.card K) (k' + 1) - 2 =
          oddCoverUBFq (Fintype.card K) (k' + 2) := by
        change Fintype.card K ^ (2 + m - 1) + oddCoverUBFq (Fintype.card K) (k' + 1) - 2 =
          Fintype.card K ^ (2 * (k' + 2)) + oddCoverUBFq (Fintype.card K) (k' + 1) - 2
        congr 3; dsimp only [m]; omega
      -- Transport across `hdim_eq` and `hcard_eq`!
      let eIdx := finCongr hcard_eq
      let eVec : (Fin (2 * (k' + 2) + 1) → K) ≃ₗ[K] (Fin (2 + m) → K) :=
        LinearEquiv.funCongrLeft K K (finCongr hdim_eq)
      let eProd := LinearEquiv.prodCongr eVec eVec
      have heProd_Q : ∀ z, hyperbolicQ K (2 + m) (eProd z) = hyperbolicQ K (2 * (k' + 2) + 1) z := fun ⟨x, y⟩ => by
        change ∑ i : Fin (2 + m), x (finCongr hdim_eq i) * y (finCongr hdim_eq i) =
          ∑ j : Fin (2 * (k' + 2) + 1), x j * y j
        exact Fintype.sum_equiv (finCongr hdim_eq) _ _ fun _ => rfl
      refine ⟨fun i => (W' (eIdx.symm i)).comap eProd.toLinearMap, eIdx αA', eIdx αB',
        fun h => hAB' (eIdx.injective h), ?_, ?_, ?_, ?_⟩
      · simp only [Equiv.symm_apply_apply]
        rw [Submodule.eq_bot_iff]; intro z ⟨hzA, hzB⟩
        have h0 : eProd z ∈ W' αA' ⊓ W' αB' := ⟨hzA, hzB⟩
        rw [hdisj', Submodule.mem_bot] at h0
        exact eProd.injective (by rw [h0, map_zero])
      · intro i
        have hmap : ((W' (eIdx.symm i)).comap eProd.toLinearMap).map eProd.toLinearMap = W' (eIdx.symm i) := by
          ext v; simp only [Submodule.mem_map, Submodule.mem_comap]
          exact ⟨fun ⟨u, hu, hvu⟩ => hvu ▸ hu, fun hv => ⟨eProd.symm v, by simpa using hv, eProd.apply_symm_apply v⟩⟩
        rw [← LinearEquiv.finrank_map_eq eProd, hmap, hdim', hdim_eq]
      · intro i w hw
        rw [← heProd_Q w]; exact hQ' (eIdx.symm i) (eProd w) hw
      · intro z hz
        rw [← heProd_Q z] at hz
        obtain ⟨i, hi⟩ := hcov' (eProd z) hz
        exact ⟨eIdx i, by simpa using hi⟩

/-- Explicit `b = 5` universal `𝔽_q` corollary: **`q⁴ + q² + q - 2`** linear `5`-sheets cover
`Q_5⁻¹(0)` over EVERY finite field `𝔽_q` (`20` over `𝔽₂`, `91` over `𝔽₃`, `274` over `𝔽₄`)! -/
theorem hyperbolic_b5_fiber0_cover_ub_fq (K : Type*) [Field K] [Fintype K] :
    ∃ (W : Fin (Fintype.card K ^ 4 + Fintype.card K ^ 2 + Fintype.card K - 2) →
        Submodule K ((Fin 5 → K) × (Fin 5 → K))),
      (∀ i, finrank K (W i) = 5) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ K 5 w = 0) ∧
      (∀ z : (Fin 5 → K) × (Fin 5 → K), hyperbolicQ K 5 z = 0 → ∃ i, z ∈ W i) := by
  have heq : oddCoverUBFq (Fintype.card K) 2 =
      Fintype.card K ^ 4 + Fintype.card K ^ 2 + Fintype.card K - 2 := by
    simp [oddCoverUBFq, add_assoc]
  obtain ⟨W, _, _, _, _, hdim, hQ, hcov⟩ := hyperbolic_odd_fiber0_cover_ub_fq K (k := 2) (by omega)
  exact ⟨fun i => W (finCongr heq.symm i), fun i => hdim _, fun i => hQ _,
    fun z hz => by obtain ⟨i, hi⟩ := hcov z hz; exact ⟨finCongr heq i, by simpa using hi⟩⟩

/-! ### 2.4 Asymptotically Optimal `(1 + O(2^{-k})) · 2^{2k}` Odd-`b` Hyperbolic Covers Over `𝔽₂` -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide
private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl
private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma trace_sq_galoisField_two {d : ℕ} (x : GaloisField 2 d) :
    Algebra.trace (ZMod 2) (GaloisField 2 d) (x ^ 2) =
      Algebra.trace (ZMod 2) (GaloisField 2 d) x := by
  let F := GaloisField 2 d
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  have hfrob_inj : Function.Injective (fun y : F => y ^ 2) := fun a c hac => by
    dsimp only at hac
    have hsub : (a - c) ^ 2 = 0 := by
      have : (a - c) ^ 2 = a ^ 2 - (2 : F) * a * c + c ^ 2 := by ring
      rw [this, h2, zero_mul, zero_mul, sub_zero, hac]
      have : c ^ 2 + c ^ 2 = (2 : F) * c ^ 2 := by ring
      rw [this, h2, zero_mul]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)
  let fEquiv : F ≃ F := Equiv.ofBijective (fun y : F => y ^ 2) ((Finite.injective_iff_bijective).mp hfrob_inj)
  let e : F ≃ₗ[ZMod 2] F :=
    { toEquiv := fEquiv
      map_add' := fun a c => by
        change (a + c) ^ 2 = a ^ 2 + c ^ 2
        have : (a + c) ^ 2 = a ^ 2 + (2 : F) * a * c + c ^ 2 := by ring
        rw [this, h2, zero_mul, zero_mul, add_zero]
      map_smul' := fun c a => by
        change (c • a) ^ 2 = c • a ^ 2
        rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp }
  have hconj : e.conj (Algebra.lmul (ZMod 2) F x) = Algebra.lmul (ZMod 2) F (x ^ 2) := by
    apply LinearMap.ext; intro y
    change (x * fEquiv.symm y) ^ 2 = x ^ 2 * y
    have hy : (fEquiv.symm y) ^ 2 = y := fEquiv.apply_symm_apply y
    rw [mul_pow, hy]
  calc Algebra.trace (ZMod 2) F (x ^ 2)
      = LinearMap.trace (ZMod 2) F (Algebra.lmul (ZMod 2) F (x ^ 2)) := rfl
    _ = LinearMap.trace (ZMod 2) F (e.conj (Algebra.lmul (ZMod 2) F x)) := by rw [hconj]
    _ = LinearMap.trace (ZMod 2) F (Algebra.lmul (ZMod 2) F x) := LinearMap.trace_conj' _ e
    _ = Algebra.trace (ZMod 2) F x := rfl

private lemma trace_one_galoisField_two_odd {t : ℕ} (ht : 1 ≤ t) :
    Algebra.trace (ZMod 2) (GaloisField 2 (2 * t - 1)) 1 = 1 := by
  have hd : 2 * t - 1 ≠ 0 := by omega
  have h1 := Algebra.trace_algebraMap (R := ZMod 2) (S := GaloisField 2 (2 * t - 1)) (1 : ZMod 2)
  rw [map_one, GaloisField.finrank 2 hd, nsmul_eq_mul, mul_one] at h1
  rw [h1]
  have hodd : (2 * t - 1) % 2 = 1 := by omega
  have hcast : ((2 * t - 1 : ℕ) : ZMod 2) = (((2 * t - 1) % 2 : ℕ) : ZMod 2) := by rw [ZMod.natCast_mod]
  rw [hcast, hodd]; rfl

/-- **`[ADVANCE B2.5 — EVEN-r KERDOCK SPREAD STEP Q_m → Q_{2t+m} OVER 𝔽₂]`:**
For ANY `t ≥ 1` (`r = 2t ≥ 2`) and `m ≥ 2t`, lifting a linear `m`-subspace cover of `Q_m⁻¹(0)`
(size `N ≥ 3`, containing a disjoint pair) via the Kerdock spread over `𝔽_{2^{2t-1}}` produces a
linear `(2t + m)`-subspace cover of `Q_{2t+m}⁻¹(0)` of exact size **`2^{2t + m - 1} + N - 2`**
(with a preserved disjoint pair)! -/
theorem ip_f2_hyperbolic_even_r_step {t m N : ℕ} (ht : 1 ≤ t) (htm : 2 * t ≤ m) (hN : 3 ≤ N)
    (Wm : Fin N → Submodule (ZMod 2) ((Fin m → ZMod 2) × (Fin m → ZMod 2)))
    (αA αB : Fin N) (hAB : αA ≠ αB) (hdisj : Wm αA ⊓ Wm αB = ⊥)
    (hWm_dim : ∀ i, finrank (ZMod 2) (Wm i) = m)
    (hWm_Q : ∀ i, ∀ w ∈ Wm i, hyperbolicQ (ZMod 2) m w = 0)
    (hWm_cov : ∀ z : (Fin m → ZMod 2) × (Fin m → ZMod 2), hyperbolicQ (ZMod 2) m z = 0 → ∃ i, z ∈ Wm i) :
    ∃ (W : Fin (2 ^ (2 * t + m - 1) + N - 2) →
        Submodule (ZMod 2) ((Fin (2 * t + m) → ZMod 2) × (Fin (2 * t + m) → ZMod 2)))
      (αA' αB' : Fin (2 ^ (2 * t + m - 1) + N - 2)),
      αA' ≠ αB' ∧ W αA' ⊓ W αB' = ⊥ ∧
      (∀ i, finrank (ZMod 2) (W i) = 2 * t + m) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) (2 * t + m) w = 0) ∧
      (∀ z : (Fin (2 * t + m) → ZMod 2) × (Fin (2 * t + m) → ZMod 2),
        hyperbolicQ (ZMod 2) (2 * t + m) z = 0 → ∃ i, z ∈ W i) := by
  classical
  let d : ℕ := 2 * t - 1
  have hd : d ≠ 0 := by omega
  let F := GaloisField 2 d
  let _ : Fintype F := Fintype.ofFinite F
  let tr : F →ₗ[ZMod 2] ZMod 2 := Algebra.trace (ZMod 2) F
  have htr1 : tr 1 = 1 := trace_one_galoisField_two_odd ht
  have htr_sq : ∀ x : F, tr (x ^ 2) = tr x := trace_sq_galoisField_two
  have h2F : ∀ x : F, x + x = 0 := fun x => by
    have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
    have : x + x = (2 : F) * x := by ring
    rw [this, h2, zero_mul]
  let E := F × ZMod 2
  let β : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun p₁ =>
        { toFun := fun p₂ => tr (p₁.1 * p₂.1) + p₁.2 * p₂.2
          map_add' := fun ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ => by
            change tr (p₁.1 * (u₁ + u₂)) + p₁.2 * (b₁ + b₂) =
              (tr (p₁.1 * u₁) + p₁.2 * b₁) + (tr (p₁.1 * u₂) + p₁.2 * b₂)
            rw [mul_add, map_add]; ring
          map_smul' := fun c ⟨u, b⟩ => by
            change tr (p₁.1 * (c • u)) + p₁.2 * (c * b) = c * (tr (p₁.1 * u) + p₁.2 * b)
            rw [mul_smul_comm, map_smul, smul_eq_mul]; ring }
      map_add' := fun ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ => by
        apply LinearMap.ext; intro p₂
        change tr ((u₁ + u₂) * p₂.1) + (b₁ + b₂) * p₂.2 =
          (tr (u₁ * p₂.1) + b₁ * p₂.2) + (tr (u₂ * p₂.1) + b₂ * p₂.2)
        rw [add_mul, map_add]; ring
      map_smul' := fun c ⟨u, b⟩ => by
        apply LinearMap.ext; intro p₂
        change tr ((c • u) * p₂.1) + (c * b) * p₂.2 = c * (tr (u * p₂.1) + b * p₂.2)
        rw [smul_mul_assoc, map_smul, smul_eq_mul]; ring }
  have hβ_symm : ∀ p q : E, β p q = β q p := fun p q => by
    simp only [β, LinearMap.coe_mk, AddHom.coe_mk, mul_comm]
  have hβ_nd : ∀ p : E, (∀ q : E, β p q = 0) → p = 0 := fun ⟨u, a⟩ h => by
    have ha : a = 0 := by simpa [β] using h (0, 1)
    have hu : u = 0 := by
      by_contra hu0
      have h1 := h (u⁻¹, 0)
      simp only [β, LinearMap.coe_mk, AddHom.coe_mk, mul_inv_cancel₀ hu0, mul_zero, add_zero, htr1] at h1
      exact one_ne_zero h1
    exact Prod.ext hu ha
  have hdimE : finrank (ZMod 2) E = 2 * t := by
    rw [Module.finrank_prod, GaloisField.finrank 2 hd, Module.finrank_self]; dsimp only [d]; omega
  let M : F → (E →ₗ[ZMod 2] E) := fun α =>
    { toFun := fun p => (tr (α * p.1) • α + α ^ 2 * p.1 + p.2 • α, tr (α * p.1))
      map_add' := fun ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ => by
        apply Prod.ext
        · change tr (α * (u₁ + u₂)) • α + α ^ 2 * (u₁ + u₂) + (a₁ + a₂) • α =
            (tr (α * u₁) • α + α ^ 2 * u₁ + a₁ • α) + (tr (α * u₂) • α + α ^ 2 * u₂ + a₂ • α)
          rw [mul_add, mul_add, map_add, add_smul, add_smul]; abel
        · change tr (α * (u₁ + u₂)) = tr (α * u₁) + tr (α * u₂); rw [mul_add, map_add]
      map_smul' := fun c ⟨u, a⟩ => by
        apply Prod.ext
        · change tr (α * (c • u)) • α + α ^ 2 * (c • u) + (c * a) • α =
            c • (tr (α * u) • α + α ^ 2 * u + a • α)
          rw [mul_smul_comm, mul_smul_comm, map_smul, smul_add, smul_add, smul_assoc, mul_smul]
        · change tr (α * (c • u)) = c * tr (α * u); rw [mul_smul_comm, map_smul, smul_eq_mul] }
  have hM_alt : ∀ (α : F) (y : E), β (M α y) y = 0 := fun α ⟨u, a⟩ => by
    simp only [β, M, LinearMap.coe_mk, AddHom.coe_mk]
    have hmul : (tr (α * u) • α + α ^ 2 * u + a • α) * u =
        tr (α * u) • (α * u) + (α * u) ^ 2 + a • (α * u) := by
      simp only [add_mul, smul_mul_assoc]; ring
    rw [hmul, map_add, map_add, map_smul, map_smul, htr_sq (α * u), smul_eq_mul, smul_eq_mul,
      zmod2_mul_self (tr (α * u)), zmod2_add_self (tr (α * u)), zero_add,
      mul_comm (tr (α * u)) a, zmod2_add_self]
  have hM0 : M 0 = 0 := by
    apply LinearMap.ext; intro ⟨u, a⟩
    apply Prod.ext <;> simp [M]
  have hM_diff_inj : ∀ (α γ : F), α ≠ γ → ∀ y : E, M α y = M γ y → y = 0 := by
    intro α γ hne ⟨u, a⟩ heq
    have h2 : tr (α * u) = tr (γ * u) := congrArg Prod.snd heq
    have h1 : tr (α * u) • α + α ^ 2 * u + a • α = tr (γ * u) • γ + γ ^ 2 * u + a • γ :=
      congrArg Prod.fst heq
    set c : ZMod 2 := tr (α * u)
    have hts_tr : tr ((α + γ) * u) = 0 := by rw [add_mul, map_add, ← h2]; exact zmod2_add_self _
    have hts_ne : α + γ ≠ 0 := fun h0 => hne (by
      have := congrArg (· + γ) h0; rw [add_assoc, h2F γ, add_zero, zero_add] at this; exact this)
    have h1' : (α + γ) ^ 2 * u = (c + a) • (α + γ) := by
      have hsq_sum : (α + γ) ^ 2 = α ^ 2 + γ ^ 2 := by
        have h2zero : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
        have : (α + γ) ^ 2 = α ^ 2 + (2 : F) * α * γ + γ ^ 2 := by ring
        rw [this, h2zero, zero_mul, zero_mul, add_zero]
      rw [hsq_sum, add_mul, add_smul, smul_add, smul_add]
      have h_rhs : c • α + α ^ 2 * u + a • α + (c • γ + γ ^ 2 * u + a • γ) = 0 := by
        rw [show c • α + α ^ 2 * u + a • α = c • γ + γ ^ 2 * u + a • γ by simpa [c, ← h2] using h1]
        exact h2F _
      have h_add : (α ^ 2 * u + γ ^ 2 * u) + (c • α + c • γ + (a • α + a • γ)) = 0 := by
        have hrw : (α ^ 2 * u + γ ^ 2 * u) + (c • α + c • γ + (a • α + a • γ)) =
            c • α + α ^ 2 * u + a • α + (c • γ + γ ^ 2 * u + a • γ) := by abel
        rw [hrw, h_rhs]
      have h_fin := congrArg (· + (c • α + c • γ + (a • α + a • γ))) h_add
      rw [add_assoc, h2F, add_zero, zero_add] at h_fin; exact h_fin
    have hmul_u : (α + γ) * u = (c + a) • (1 : F) := by
      have hdiv : (α + γ) * ((α + γ) * u) = (α + γ) * ((c + a) • (1 : F)) := by
        rw [← mul_assoc, ← sq, h1', mul_smul_comm, mul_one]
      exact mul_left_cancel₀ hts_ne hdiv
    have hca : c + a = 0 := by
      have h := congrArg tr hmul_u
      rw [hts_tr, map_smul, htr1, smul_eq_mul, mul_one] at h; exact h.symm
    have htsu0 : (α + γ) * u = 0 := by rw [hmul_u, hca, zero_smul]
    have hu0 : u = 0 := (mul_eq_zero.mp htsu0).resolve_left hts_ne
    have hc0 : c = 0 := by simp [c, hu0]
    have ha0 : a = 0 := by rw [hc0, zero_add] at hca; exact hca
    exact Prod.ext hu0 ha0
  have hM1_inj : Function.Injective (M 1) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy; exact hM_diff_inj 1 0 one_ne_zero y (by simpa [hM0] using hy)
  have hcardF : Fintype.card F = 2 ^ d := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 d hd]
  have hM_cov : ∀ x y : E, y ≠ 0 → β x y = 0 → ∃ α : F, M α y = x := by
    intro x y hy hβ0
    let perpY : Submodule (ZMod 2) E := LinearMap.ker (β.flip y)
    have hcardPerp : Fintype.card perpY = 2 ^ d := by
      have hsurj : Function.Surjective (β.flip y) := by
        have hne : β.flip y ≠ 0 := fun h0 => hy (hβ_nd y fun q => by
          rw [hβ_symm]; exact LinearMap.congr_fun h0 q)
        obtain ⟨q, hq⟩ : ∃ q : E, β.flip y q ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (LinearMap.ext hall)
        intro c; refine ⟨(c * (β.flip y q)⁻¹) • q, ?_⟩
        rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hq, mul_one]
      have hrn := LinearMap.finrank_range_add_finrank_ker (β.flip y)
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hdimE] at hrn
      change 1 + finrank (ZMod 2) perpY = 2 * t at hrn
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := perpY), ZMod.card]
      congr 1; dsimp only [d]; omega
    let g : F → perpY := fun α => ⟨M α y, hM_alt α y⟩
    have hg_inj : Function.Injective g := fun α γ hαγ => by
      by_contra hne; exact hy (hM_diff_inj α γ hne y (congrArg Subtype.val hαγ))
    have hg_surj : Function.Surjective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcardF.trans hcardPerp.symm⟩ |>.2
    obtain ⟨α, hα⟩ := hg_surj ⟨x, hβ0⟩
    exact ⟨α, congrArg Subtype.val hα⟩
  have hcardF' : Fintype.card F = Fintype.card (ZMod 2) ^ (2 * t - 1) := by
    rw [hcardF, ZMod.card]
  obtain ⟨W', αA', αB', hAB', hdisj', hdim', hQ', hcov'⟩ :=
    hyperbolic_spread_extension_step (K := ZMod 2) (r := 2 * t) (m := m) (N := N)
      (by omega) htm hN hdimE β hβ_symm hβ_nd hcardF' (0 : F) (1 : F) zero_ne_one
      M hM_alt hM0 hM1_inj hM_cov Wm αA αB hAB hdisj hWm_dim hWm_Q hWm_cov
  have hcard_eq : Fintype.card (ZMod 2) ^ (2 * t + m - 1) + N - 2 = 2 ^ (2 * t + m - 1) + N - 2 := by
    rw [ZMod.card]
  let e := finCongr hcard_eq
  refine ⟨fun i => W' (e.symm i), e αA', e αB', fun h => hAB' (e.injective h),
    by simpa using hdisj', fun i => hdim' _, fun i => hQ' _,
    fun z hz => by obtain ⟨i, hi⟩ := hcov' z hz; exact ⟨e i, by simpa using hi⟩⟩

/-- Exact asymptotically optimal `𝔽₂` odd-`b` (`b = 2k + 1`) cover-size recurrence:
- `k = 1` (`b = 3`): `6`
- `k ≥ 2`: `2^{2k} + oddCoverUBF2 (k - k / 2) - 2`
Values: `b=3 → 6`, `b=5 → 20`, `b=7 → 82`, `b=9 → 274`, `b=11 → 1104`, `b=13 → 4176`,
`b=15 → 16656`, `b=17 → 65808` (ratio `→ 1 + O(2^{-k})`)! -/
def oddCoverUBF2 : ℕ → ℕ
  | 0 => 0
  | 1 => 6
  | k + 2 =>
    2 ^ (2 * (k + 2)) + oddCoverUBF2 (k + 2 - (k + 2) / 2) - 2
termination_by k => k
decreasing_by omega

lemma oddCoverUBF2_eval :
    oddCoverUBF2 1 = 6 ∧ oddCoverUBF2 2 = 20 ∧ oddCoverUBF2 3 = 82 ∧
    oddCoverUBF2 4 = 274 ∧ oddCoverUBF2 5 = 1104 ∧ oddCoverUBF2 6 = 4176 := by
  have h1 : oddCoverUBF2 1 = 6 := by simp [oddCoverUBF2]
  have h2 : oddCoverUBF2 2 = 20 := by rw [oddCoverUBF2]; norm_num [h1]
  have h3 : oddCoverUBF2 3 = 82 := by rw [oddCoverUBF2]; norm_num [h2]
  have h4 : oddCoverUBF2 4 = 274 := by rw [oddCoverUBF2]; norm_num [h2]
  have h5 : oddCoverUBF2 5 = 1104 := by rw [oddCoverUBF2]; norm_num [h3]
  have h6 : oddCoverUBF2 6 = 4176 := by rw [oddCoverUBF2]; norm_num [h3]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma oddCoverUBF2_ge_three {k : ℕ} (hk : 1 ≤ k) : 3 ≤ oddCoverUBF2 k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => simp [oddCoverUBF2]
    | k' + 2 =>
      rw [oddCoverUBF2]
      have h1 := ih (k' + 2 - (k' + 2) / 2) (by omega) (by omega)
      have h2 : 4 ≤ 2 ^ (2 * (k' + 2)) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 * (k' + 2)) := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- Quantitative upper bound `oddCoverUBF2 k ≤ 2^{2k} + 3 · 2^k` for ALL `k ≥ 1`
(and `≤ 2^{2k} + 2^{k+1}` for all even `k ≥ 2`). -/
theorem oddCoverUBF2_le_asymptotic_one {k : ℕ} (hk : 1 ≤ k) :
    oddCoverUBF2 k ≤ 2 ^ (2 * k) + 3 * 2 ^ k ∧
    (Even k → 2 ≤ k → oddCoverUBF2 k ≤ 2 ^ (2 * k) + 2 ^ (k + 1)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 =>
      refine ⟨by simp [oddCoverUBF2], fun _ h => by omega⟩
    | 2 =>
      have h20 : oddCoverUBF2 2 = 20 := oddCoverUBF2_eval.2.1
      rw [h20]; refine ⟨by norm_num, fun _ _ => by norm_num⟩
    | 3 =>
      have h82 : oddCoverUBF2 3 = 82 := oddCoverUBF2_eval.2.2.1
      rw [h82]; refine ⟨by norm_num, fun hev _ => by rcases hev with ⟨m, hm⟩; omega⟩
    | k' + 4 =>
      set n := k' + 4
      set t := n / 2
      have ht2 : 2 ≤ t := by dsimp only [t, n]; omega
      have hsub_lt : n - t < n := by dsimp only [t, n]; omega
      have hsub_ge : 1 ≤ n - t := by dsimp only [t, n]; omega
      have hrec : oddCoverUBF2 n = 2 ^ (2 * n) + oddCoverUBF2 (n - t) - 2 := by
        dsimp only [n, t]; rw [oddCoverUBF2]
      have hih := (ih (n - t) hsub_lt hsub_ge).1
      rw [hrec]
      rcases Nat.even_or_odd n with hev | hodd
      · have hnt : n - t = t := by rcases hev with ⟨m, hm⟩; dsimp only [t]; omega
        have hn2t : n = 2 * t := by rcases hev with ⟨m, hm⟩; dsimp only [t]; omega
        rw [hnt] at hih ⊢
        have h3_le : 3 * 2 ^ t ≤ 2 ^ (2 * t) := by
          have h4 : 4 ≤ 2 ^ t := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht2
          have hsq : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [two_mul, pow_add]
          rw [hsq]; nlinarith
        have h2pow : 2 ^ (n + 1) = 2 * 2 ^ (2 * t) := by rw [hn2t, pow_succ']
        have h3pow : 2 ^ (n + 1) ≤ 3 * 2 ^ n := by rw [pow_succ']; omega
        have hle_even : oddCoverUBF2 t ≤ 2 ^ (n + 1) := by rw [h2pow]; omega
        refine ⟨?_, fun _ _ => ?_⟩
        · exact le_trans (Nat.sub_le _ _) (Nat.add_le_add_left (le_trans hle_even h3pow) _)
        · exact le_trans (Nat.sub_le _ _) (Nat.add_le_add_left hle_even _)
      · have hnt : n - t = t + 1 := by rcases hodd with ⟨m, hm⟩; dsimp only [t]; omega
        have hn2t : n = 2 * t + 1 := by rcases hodd with ⟨m, hm⟩; dsimp only [t]; omega
        rw [hnt] at hih ⊢
        have h3_le : 3 * 2 ^ (t + 1) ≤ 2 * 2 ^ (2 * t) := by
          have h4 : 4 ≤ 2 ^ t := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht2
          have hsq : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [two_mul, pow_add]
          have hpow1 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
          rw [hsq, hpow1]; nlinarith
        have h1 : 2 ^ (2 * (t + 1)) = 4 * 2 ^ (2 * t) := by
          rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add]; ring
        have h2 : 3 * 2 ^ n = 6 * 2 ^ (2 * t) := by
          rw [hn2t, pow_succ']; ring
        have hle_odd : oddCoverUBF2 (t + 1) ≤ 3 * 2 ^ n := by rw [h2]; omega
        refine ⟨le_trans (Nat.sub_le _ _) (Nat.add_le_add_left hle_odd _),
          fun hev _ => absurd hev (Nat.not_even_iff_odd.mpr hodd)⟩

/-- **`[HEADLINE B2.5 — ASYMPTOTICALLY OPTIMAL (1 + O(2^{-k})) · 2^{2k} ODD-b COVER OVER 𝔽₂]`:**
For **EVERY** `k ≥ 1` (`b = 2k + 1 ≥ 3`), there exists an explicit linear `(2k + 1)`-subspace
cover of `Q_{2k+1}⁻¹(0) ⊆ 𝔽₂^{2(2k+1)}` of exact size **`oddCoverUBF2 k`** (with a disjoint pair),
satisfying **`oddCoverUBF2 k ≤ 2^{2k} + 3 · 2^k`** (and `≤ 2^{2k} + 2^{k+1}` for even `k ≥ 2`)!
This closes Track 17's asymptotic ratio `3/2` all the way down to **`1 + O(2^{-k}) → 1`**! -/
theorem ip_f2_odd_fiber0_cover_ub_asymptotic_one {k : ℕ} (hk : 1 ≤ k) :
    ∃ (W : Fin (oddCoverUBF2 k) →
        Submodule (ZMod 2) ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2)))
      (αA αB : Fin (oddCoverUBF2 k)),
      oddCoverUBF2 k ≤ 2 ^ (2 * k) + 3 * 2 ^ k ∧
      αA ≠ αB ∧ W αA ⊓ W αB = ⊥ ∧
      (∀ i, finrank (ZMod 2) (W i) = 2 * k + 1) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) (2 * k + 1) w = 0) ∧
      (∀ z : (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2),
        hyperbolicQ (ZMod 2) (2 * k + 1) z = 0 → ∃ i, z ∈ W i) := by
  classical
  suffices ∃ (W : Fin (oddCoverUBF2 k) →
      Submodule (ZMod 2) ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2)))
      (αA αB : Fin (oddCoverUBF2 k)),
      αA ≠ αB ∧ W αA ⊓ W αB = ⊥ ∧
      (∀ i, finrank (ZMod 2) (W i) = 2 * k + 1) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) (2 * k + 1) w = 0) ∧
      (∀ z : (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2),
        hyperbolicQ (ZMod 2) (2 * k + 1) z = 0 → ∃ i, z ∈ W i) by
    obtain ⟨W, αA, αB, h1, h2, h3, h4, h5⟩ := this
    exact ⟨W, αA, αB, (oddCoverUBF2_le_asymptotic_one hk).1, h1, h2, h3, h4, h5⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 =>
      have h6 : Fintype.card (ZMod 2) ^ 2 + Fintype.card (ZMod 2) = oddCoverUBF2 1 := by
        simp [ZMod.card, oddCoverUBF2]
      obtain ⟨W, αA, αB, hAB, hdisj, hdim, hQ, hcov⟩ := hyperbolic_b3_fiber0_cover_ub_general (ZMod 2)
      let e := finCongr h6
      refine ⟨fun i => W (e.symm i), e αA, e αB, fun h => hAB (e.injective h),
        by simpa using hdisj, fun i => hdim _, fun i => hQ _,
        fun z hz => by obtain ⟨i, hi⟩ := hcov z hz; exact ⟨e i, by simpa using hi⟩⟩
    | k' + 2 =>
      set n := k' + 2
      set t := n / 2
      set k1 := n - t
      have ht : 1 ≤ t := by dsimp only [t, n]; omega
      have hk1_lt : k1 < n := by dsimp only [k1, t, n]; omega
      have hk1_ge : 1 ≤ k1 := by dsimp only [k1, t, n]; omega
      set m := 2 * k1 + 1
      have htm : 2 * t ≤ m := by dsimp only [m, k1, t, n]; omega
      have hN3 : 3 ≤ oddCoverUBF2 k1 := oddCoverUBF2_ge_three hk1_ge
      obtain ⟨Wm, αA, αB, hAB, hdisj, hdim, hQ, hcov⟩ := ih k1 hk1_lt hk1_ge
      obtain ⟨W', αA', αB', hAB', hdisj', hdim', hQ', hcov'⟩ :=
        ip_f2_hyperbolic_even_r_step ht htm hN3 Wm αA αB hAB hdisj hdim hQ hcov
      have hdim_eq : 2 * t + m = 2 * n + 1 := by dsimp only [m, k1, t, n]; omega
      have hcard_eq : 2 ^ (2 * t + m - 1) + oddCoverUBF2 k1 - 2 = oddCoverUBF2 n := by
        have hrec : oddCoverUBF2 n = 2 ^ (2 * n) + oddCoverUBF2 k1 - 2 := by
          dsimp only [n, k1, t]; rw [oddCoverUBF2]
        rw [hrec]; congr 3; omega
      let eIdx := finCongr hcard_eq
      let eVec : (Fin (2 * n + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * t + m) → ZMod 2) :=
        LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hdim_eq)
      let eProd := LinearEquiv.prodCongr eVec eVec
      have heProd_Q : ∀ z, hyperbolicQ (ZMod 2) (2 * t + m) (eProd z) =
          hyperbolicQ (ZMod 2) (2 * n + 1) z := fun ⟨x, y⟩ => by
        change ∑ i : Fin (2 * t + m), x (finCongr hdim_eq i) * y (finCongr hdim_eq i) =
          ∑ j : Fin (2 * n + 1), x j * y j
        exact Fintype.sum_equiv (finCongr hdim_eq) _ _ fun _ => rfl
      refine ⟨fun i => (W' (eIdx.symm i)).comap eProd.toLinearMap, eIdx αA', eIdx αB',
        fun h => hAB' (eIdx.injective h), ?_, ?_, ?_, ?_⟩
      · simp only [Equiv.symm_apply_apply]
        rw [Submodule.eq_bot_iff]; intro z ⟨hzA, hzB⟩
        have h0 : eProd z ∈ W' αA' ⊓ W' αB' := ⟨hzA, hzB⟩
        rw [hdisj', Submodule.mem_bot] at h0
        exact eProd.injective (by rw [h0, map_zero])
      · intro i
        have hmap : ((W' (eIdx.symm i)).comap eProd.toLinearMap).map eProd.toLinearMap = W' (eIdx.symm i) := by
          ext v; simp only [Submodule.mem_map, Submodule.mem_comap]
          exact ⟨fun ⟨u, hu, hvu⟩ => hvu ▸ hu, fun hv => ⟨eProd.symm v, by simpa using hv, eProd.apply_symm_apply v⟩⟩
        rw [← LinearEquiv.finrank_map_eq eProd, hmap, hdim', hdim_eq]
      · intro i w hw
        rw [← heProd_Q w]; exact hQ' (eIdx.symm i) (eProd w) hw
      · intro z hz
        rw [← heProd_Q z] at hz
        obtain ⟨i, hi⟩ := hcov' (eProd z) hz
        exact ⟨eIdx i, by simpa using hi⟩

/-- Explicit `2^b - 1` affine cover of `Q_b⁻¹(1) ⊆ 𝔽₂^{2b}` (all `b ≥ 1`). -/
private lemma ip_f2_fiber1_cover_ub {b : ℕ} (_hb : 1 ≤ b) :
    ∃ (zOf : Fin (2 ^ b - 1) → (Fin b → ZMod 2) × (Fin b → ZMod 2))
      (WOf : Fin (2 ^ b - 1) → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2))),
      (∀ i, ∀ w ∈ WOf i, hyperbolicQ (ZMod 2) b (zOf i + w) = 1) ∧
      (∀ z : (Fin b → ZMod 2) × (Fin b → ZMod 2),
        hyperbolicQ (ZMod 2) b z = 1 → ∃ i, z ∈ affineSheetSet (zOf i) (WOf i)) := by
  classical
  let ι := { y : Fin b → ZMod 2 // y ≠ 0 }
  have hcard : Fintype.card ι = 2 ^ b - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; simp [ZMod.card]
  let e := Fintype.equivFinOfCardEq hcard
  have hex_x : ∀ y : ι, ∃ x : Fin b → ZMod 2, dotProduct x y.1 = 1 := fun y => by
    have hex : ∃ i : Fin b, y.1 i ≠ 0 := by
      by_contra hall; push Not at hall; exact y.2 (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hi1 : y.1 i = 1 := (zmod2_eq_zero_or_one _).resolve_left hi
    exact ⟨Pi.single i 1, by simp [single_dotProduct, hi1]⟩
  choose x0 hx0 using hex_x
  let zRaw : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2) := fun y => (x0 y, y.1)
  let WRaw : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)) := fun y =>
    { carrier := { p | dotProduct p.1 y.1 = 0 ∧ p.2 = 0 }
      zero_mem' := by simp
      add_mem' := fun {p q} hp hq =>
        ⟨by change dotProduct (p.1 + q.1) y.1 = 0; rw [add_dotProduct, hp.1, hq.1, add_zero],
         by change p.2 + q.2 = 0; rw [hp.2, hq.2, add_zero]⟩
      smul_mem' := fun c {p} hp =>
        ⟨by change dotProduct (c • p.1) y.1 = 0; rw [smul_dotProduct, hp.1, smul_zero],
         by change c • p.2 = 0; rw [hp.2, smul_zero]⟩ }
  refine ⟨fun i => zRaw (e.symm i), fun i => WRaw (e.symm i), ?_, ?_⟩
  · intro i w hw
    change dotProduct (x0 (e.symm i) + w.1) ((e.symm i).1 + w.2) = 1
    rw [hw.2, add_zero, add_dotProduct, hx0 (e.symm i), hw.1, add_zero]
  · intro ⟨x, y⟩ hxy
    have hy0 : y ≠ 0 := fun h0 => by subst h0; simp [hyperbolicQ] at hxy
    refine ⟨e ⟨y, hy0⟩, ?_⟩
    simp only [affineSheetSet, Equiv.symm_apply_apply]
    change dotProduct (x - x0 ⟨y, hy0⟩) y = 0 ∧ y - y = 0
    refine ⟨?_, sub_self y⟩
    rw [sub_dotProduct, show dotProduct x y = 1 from hxy, hx0 ⟨y, hy0⟩, sub_self]

/-- **`[HEADLINE B2.6 — CONCRETE BREAKTHROUGH BOUNDS OVER 𝔽₂: Q_5 ≤ 20 (FULL CUBE ≤ 51), Q_7 ≤ 82, Q_9 ≤ 274]`:**
1. `Q_5⁻¹(0) ⊆ 𝔽₂^{10}` is covered by **`20`** explicit linear `5`-subspaces (shattering Track 17's `24`,
   narrowing the exact bracket to **`[18, 20]`**!).
2. Full cube `𝔽₂^{10}` is covered monochromatically for `Q_5` by **`51`** affine sheets (narrowing `[49, 55]`
   to **`[49, 51]`**!).
3. `Q_7⁻¹(0) ⊆ 𝔽₂^{14}` is covered by **`82`** linear `7`-subspaces (vs Track 17's `96`), and
   `Q_9⁻¹(0) ⊆ 𝔽₂^{18}` is covered by **`274`** linear `9`-subspaces (vs Track 17's `384`)! -/
theorem ip_f2_b5_cover_le_20 :
    ∃ (W : Fin 20 → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ i, finrank (ZMod 2) (W i) = 5) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) 5 w = 0) ∧
      (∀ z : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 z = 0 → ∃ i, z ∈ W i) := by
  have h20 : oddCoverUBF2 2 = 20 := oddCoverUBF2_eval.2.1
  obtain ⟨W, _, _, _, _, _, hdim, hQ, hcov⟩ := ip_f2_odd_fiber0_cover_ub_asymptotic_one (k := 2) (by omega)
  exact ⟨fun i => W (finCongr h20.symm i), fun i => hdim _, fun i => hQ _,
    fun z hz => by obtain ⟨i, hi⟩ := hcov z hz; exact ⟨finCongr h20 i, by simpa using hi⟩⟩

theorem ip_f2_b7_cover_le_82 :
    ∃ (W : Fin 82 → Submodule (ZMod 2) ((Fin 7 → ZMod 2) × (Fin 7 → ZMod 2))),
      (∀ i, finrank (ZMod 2) (W i) = 7) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) 7 w = 0) ∧
      (∀ z : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2), hyperbolicQ (ZMod 2) 7 z = 0 → ∃ i, z ∈ W i) := by
  have h82 : oddCoverUBF2 3 = 82 := oddCoverUBF2_eval.2.2.1
  obtain ⟨W, _, _, _, _, _, hdim, hQ, hcov⟩ := ip_f2_odd_fiber0_cover_ub_asymptotic_one (k := 3) (by omega)
  exact ⟨fun i => W (finCongr h82.symm i), fun i => hdim _, fun i => hQ _,
    fun z hz => by obtain ⟨i, hi⟩ := hcov z hz; exact ⟨finCongr h82 i, by simpa using hi⟩⟩

theorem ip_f2_b9_cover_le_274 :
    ∃ (W : Fin 274 → Submodule (ZMod 2) ((Fin 9 → ZMod 2) × (Fin 9 → ZMod 2))),
      (∀ i, finrank (ZMod 2) (W i) = 9) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) 9 w = 0) ∧
      (∀ z : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2), hyperbolicQ (ZMod 2) 9 z = 0 → ∃ i, z ∈ W i) := by
  have h274 : oddCoverUBF2 4 = 274 := oddCoverUBF2_eval.2.2.2.1
  obtain ⟨W, _, _, _, _, _, hdim, hQ, hcov⟩ := ip_f2_odd_fiber0_cover_ub_asymptotic_one (k := 4) (by omega)
  exact ⟨fun i => W (finCongr h274.symm i), fun i => hdim _, fun i => hQ _,
    fun z hz => by obtain ⟨i, hi⟩ := hcov z hz; exact ⟨finCongr h274 i, by simpa using hi⟩⟩

/-- **`[HEADLINE B2.7 — ASYMPTOTICALLY OPTIMAL FULL-CUBE MONOCHROMATIC COVER OVER 𝔽₂: ≤ 3 · 2^{2k} + 3 · 2^k - 1]`:**
For EVERY `k ≥ 1` (`b = 2k + 1 ≥ 3`), the entire Boolean cube `𝔽₂^{2(2k+1)}` is covered by
`oddCoverUBF2 k + (2^{2k+1} - 1) ≤ 3 · 2^{2k} + 3 · 2^k - 1` monochromatic affine sheets for `Q_{2k+1}`
(matching Track 17's lower bound `3 · 2^{2k} + 1` up to `O(2^{-k})` relative error)! -/
theorem ip_f2_odd_full_cube_cover_ub_asymptotic_one {k : ℕ} (hk : 1 ≤ k) :
    ∃ (N : ℕ)
      (zOf : Fin N → (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2))
      (WOf : Fin N → Submodule (ZMod 2) ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2))),
      N = oddCoverUBF2 k + (2 ^ (2 * k + 1) - 1) ∧
      N ≤ 3 * 2 ^ (2 * k) + 3 * 2 ^ k - 1 ∧
      (∀ i, ∃ val : ZMod 2, ∀ w ∈ WOf i, hyperbolicQ (ZMod 2) (2 * k + 1) (zOf i + w) = val) ∧
      (∀ p : (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2),
        ∃ i, p ∈ affineSheetSet (zOf i) (WOf i)) := by
  classical
  obtain ⟨W0, _, _, hbd0, _, _, _, hQ0, hcov0⟩ := ip_f2_odd_fiber0_cover_ub_asymptotic_one hk
  obtain ⟨z1, W1, hQ1, hcov1⟩ := ip_f2_fiber1_cover_ub (b := 2 * k + 1) (by omega)
  let N := oddCoverUBF2 k + (2 ^ (2 * k + 1) - 1)
  have hcard : Fintype.card (Fin (oddCoverUBF2 k) ⊕ Fin (2 ^ (2 * k + 1) - 1)) = N := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  let e := Fintype.equivFinOfCardEq hcard
  let zRaw : Fin (oddCoverUBF2 k) ⊕ Fin (2 ^ (2 * k + 1) - 1) → _
    | Sum.inl _ => 0
    | Sum.inr j => z1 j
  let WRaw : Fin (oddCoverUBF2 k) ⊕ Fin (2 ^ (2 * k + 1) - 1) → _
    | Sum.inl i => W0 i
    | Sum.inr j => W1 j
  have hN_le : N ≤ 3 * 2 ^ (2 * k) + 3 * 2 ^ k - 1 := by
    have hpow : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by rw [pow_succ']
    have hpos : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ 2 (by omega)
    dsimp only [N]; omega
  refine ⟨N, fun i => zRaw (e.symm i), fun i => WRaw (e.symm i), rfl, hN_le, ?_, ?_⟩
  · intro i
    suffices ∀ α, ∃ val : ZMod 2, ∀ w ∈ WRaw α,
        hyperbolicQ (ZMod 2) (2 * k + 1) (zRaw α + w) = val from this (e.symm i)
    intro α
    cases α with
    | inl i0 => exact ⟨0, fun w hw => by simpa [zRaw, WRaw] using hQ0 i0 w hw⟩
    | inr i1 => exact ⟨1, fun w hw => hQ1 i1 w hw⟩
  · intro p
    rcases zmod2_eq_zero_or_one (hyperbolicQ (ZMod 2) (2 * k + 1) p) with h0 | h1
    · obtain ⟨i0, hi0⟩ := hcov0 p h0
      exact ⟨e (Sum.inl i0), by simpa [affineSheetSet, zRaw, WRaw] using hi0⟩
    · obtain ⟨i1, hi1⟩ := hcov1 p h1
      exact ⟨e (Sum.inr i1), by simpa [affineSheetSet, zRaw, WRaw] using hi1⟩

/-- Concrete `b = 5` full-cube corollary: `51` monochromatic affine sheets cover all of `𝔽₂^{10}`
for `Q_5` (bracketing Track 17's `49` lower bound to **`[49, 51]`**)! -/
theorem ip_f2_b5_full_cube_cover_le_51 :
    ∃ (zOf : Fin 51 → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))
      (WOf : Fin 51 → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ i, ∃ val : ZMod 2, ∀ w ∈ WOf i, hyperbolicQ (ZMod 2) 5 (zOf i + w) = val) ∧
      (∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), ∃ i, p ∈ affineSheetSet (zOf i) (WOf i)) := by
  obtain ⟨N, zOf, WOf, hN, _, hmono, hcov⟩ := ip_f2_odd_full_cube_cover_ub_asymptotic_one (k := 2) (by omega)
  have h51 : N = 51 := by rw [hN, oddCoverUBF2_eval.2.1]; norm_num
  exact ⟨fun i => zOf (finCongr h51.symm i), fun i => WOf (finCongr h51.symm i),
    fun i => hmono _, fun p => by obtain ⟨i, hi⟩ := hcov p; exact ⟨finCongr h51 i, by simpa using hi⟩⟩

end OddHyperbolicCovers

end RectAvoidAndHyperbolicGrowth.Proofs
