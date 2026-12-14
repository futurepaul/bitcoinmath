module

public import MMBeyondNSq.MMBase

/-!
# Self-Contained `RM(3, N)` Quarter-Weight Dichotomy, Non-Erasure 1-Cut Peeling, & Isotropic Subspaces

Self-contained pure-Mathlib4 foundation extracted for `MMBeyondNSq`:
1. Alternating rank parity (`even_finrank_range_alternating`), arbitrary-field bounded-slice-rank
   alternating 3-form kernel theorem (`alternating_trilinear_bounded_slice_rank_codim_le`), and
   prefix-telescoping two-argument polar-form rank `≤ 2 d`.
2. Pure-`ℤ` Walsh–Parseval convolution pigeonhole, rank-4 Gram-block lemma, 8-case symmetry
   knockout, and the self-contained `RM(3, N)` quarter-weight dichotomy (`rm3_quarter_weight_dichotomy`).
3. Four-fiber pigeonhole, non-erasure 1-cut peeling for degree-3 programs
   (`deg3_non_erasure_one_cut_peeling`), and pure-induction isotropic subspace existence
   (`alternating_exists_isotropic_codim_le`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MMBeyondNSq.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-! ## Section 4: Alternating Rank Parity, Arbitrary-Field Bounded-Slice-Rank 3-Form Kernel Theorem, & Prefix-Telescoping `polarForm` Rank -/

section AlternatingFormsAndTelescoping

/-- Skew-symmetry of any alternating bilinear map `B : E →ₗ[K] E →ₗ[K] K` over EVERY field `K`. -/
lemma alternating_skew {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (B : E →ₗ[K] E →ₗ[K] K) (halt : ∀ x, B x x = 0) (x y : E) :
    B y x = -(B x y) := by
  have h := halt (x + y)
  simp only [map_add, LinearMap.add_apply, halt x, halt y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Over EVERY field `K`, the rank of an alternating bilinear map `B : E →ₗ[K] E →ₗ[K] K` is ALWAYS even! -/
theorem even_finrank_range_alternating {K : Type*} [Field K] :
    ∀ (d : ℕ) {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
      (_hd : finrank K E = d)
      (B : E →ₗ[K] E →ₗ[K] K) (_halt : ∀ x, B x x = 0),
      Even (finrank K (LinearMap.range B)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro E _ _ _ hd B halt
      by_cases h0 : B = 0
      · subst h0; rw [LinearMap.range_zero, finrank_bot]; exact ⟨0, rfl⟩
      · have hex : ∃ u v : E, B u v ≠ 0 := by
          by_contra hall; push Not at hall
          apply h0; ext u v; exact hall u v
        obtain ⟨u, v, huv⟩ := hex
        -- Orthogonal complement `H = ker (B u) ⊓ ker (B v)` has `finrank H = d - 2`!
        let H : Submodule K E := LinearMap.ker (B u) ⊓ LinearMap.ker (B v)
        let φ : E →ₗ[K] (Fin 2 → K) :=
          { toFun := fun x i => if i = 0 then B u x else B v x
            map_add' := fun x y => by funext i; simp only [Pi.add_apply, map_add]; split_ifs <;> rfl
            map_smul' := fun c x => by funext i; simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl }
        have hker_φ : LinearMap.ker φ = H := by
          ext x; simp only [LinearMap.mem_ker, H, Submodule.mem_inf]
          constructor
          · intro h; exact ⟨by simpa [φ] using congrFun h 0, by simpa [φ] using congrFun h 1⟩
          · rintro ⟨h1, h2⟩; funext i; fin_cases i <;> simp [φ, h1, h2]
        have hsurj_φ : Function.Surjective φ := fun w => by
          let x : E := ((B v u)⁻¹ * w 1) • u + ((B u v)⁻¹ * w 0) • v
          have hvu : B v u ≠ 0 := by rw [alternating_skew B halt]; exact neg_ne_zero.mpr huv
          refine ⟨x, ?_⟩
          funext i; fin_cases i
          · change B u x = w 0
            simp only [x, map_add, map_smul, halt u, smul_eq_mul, mul_zero, zero_add]
            rw [mul_comm _ (w 0), mul_assoc, inv_mul_cancel₀ huv, mul_one]
          · change B v x = w 1
            simp only [x, map_add, map_smul, halt v, smul_eq_mul, mul_zero, add_zero]
            rw [mul_comm _ (w 1), mul_assoc, inv_mul_cancel₀ hvu, mul_one]
        have hH_dim : finrank K H + 2 = d := by
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          rw [LinearMap.range_eq_top.mpr hsurj_φ, finrank_top, Module.finrank_fin_fun, hker_φ, hd] at hrn
          omega
        -- Restrict `B` to `H`: `B_H : H →ₗ H →ₗ K`
        let BH : H →ₗ[K] H →ₗ[K] K :=
          { toFun := fun x => (B x.1).comp H.subtype
            map_add' := fun x y => by ext z; change B (x.1 + y.1) z.1 = B x.1 z.1 + B y.1 z.1; rw [map_add]; rfl
            map_smul' := fun c x => by ext z; change B (c • x.1) z.1 = c * B x.1 z.1; rw [map_smul]; rfl }
        have hBH_alt : ∀ x : H, BH x x = 0 := fun x => halt x.1
        have hBH_even : Even (finrank K (LinearMap.range BH)) :=
          ih (finrank K H) (by omega) rfl BH hBH_alt
        -- Show `ker B ≃ₗ[K] ker BH`, so `finrank (range B) = finrank (range BH) + 2`!
        have hker_le_H : LinearMap.ker B ≤ H := fun x hx => by
          have hBx : B x = 0 := hx
          have hux : B u x = 0 := by rw [alternating_skew B halt, hBx]; simp
          have hvx : B v x = 0 := by rw [alternating_skew B halt, hBx]; simp
          exact ⟨hux, hvx⟩
        have hker_eq : ∀ x : H, x ∈ LinearMap.ker BH ↔ x.1 ∈ LinearMap.ker B := fun x => by
          constructor
          · intro hx
            ext y
            -- Decompose `y = a • u + b • v + h` with `h ∈ H`!
            have hvu : B v u ≠ 0 := by rw [alternating_skew B halt]; exact neg_ne_zero.mpr huv
            let a : K := (B v u)⁻¹ * B v y
            let b : K := (B u v)⁻¹ * B u y
            let h : E := y - (a • u + b • v)
            have hh_mem : h ∈ H := by
              constructor
              · change B u h = 0
                simp only [h, map_sub, map_add, map_smul, halt u, smul_eq_mul, mul_zero, zero_add, b]
                rw [mul_comm _ (B u y), mul_assoc, inv_mul_cancel₀ huv, mul_one, sub_self]
              · change B v h = 0
                simp only [h, map_sub, map_add, map_smul, halt v, smul_eq_mul, mul_zero, add_zero, a]
                rw [mul_comm _ (B v y), mul_assoc, inv_mul_cancel₀ hvu, mul_one, sub_self]
            have hy_eq : y = a • u + b • v + h := by simp [h]
            have hxu : B x.1 u = 0 := by rw [alternating_skew B halt, x.2.1, neg_zero]
            have hxv : B x.1 v = 0 := by rw [alternating_skew B halt, x.2.2, neg_zero]
            have hxh : B x.1 h = 0 := LinearMap.congr_fun hx ⟨h, hh_mem⟩
            rw [hy_eq, map_add, map_add, map_smul, map_smul, hxu, hxv, hxh]; simp
          · intro hx; ext z; exact LinearMap.congr_fun hx z.1
        let eKer : LinearMap.ker BH ≃ₗ[K] LinearMap.ker B :=
          { toFun := fun x => ⟨x.1.1, (hker_eq x.1).mp x.2⟩
            invFun := fun x => ⟨⟨x.1, hker_le_H x.2⟩, (hker_eq ⟨x.1, hker_le_H x.2⟩).mpr x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hrnB := LinearMap.finrank_range_add_finrank_ker B
        have hrnBH := LinearMap.finrank_range_add_finrank_ker BH
        rw [hd] at hrnB
        rw [eKer.finrank_eq] at hrnBH
        have hrk_eq : finrank K (LinearMap.range B) = finrank K (LinearMap.range BH) + 2 := by omega
        rw [hrk_eq]
        rcases hBH_even with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩

/-- **`[ADVANCE — ARBITRARY-FIELD BOUNDED-SLICE-RANK ALTERNATING 3-FORM KERNEL THEOREM]`:**
Over **EVERY field `K`** (finite or infinite, any characteristic), let `T : E →ₗ[K] E →ₗ[K] E →ₗ[K] K`
be an alternating trilinear form (`∀ x y, T x x y = 0` and `∀ x y, T x y y = 0`) on a finite-dimensional
space `E`. If every 2-form slice `T a : E →ₗ[K] E →ₗ[K] K` has `finrank K (LinearMap.range (T a)) ≤ M`,
then the kernel `ker T = { a | T a = 0 }` satisfies:
$$ \operatorname{finrank}_K E - \operatorname{finrank}_K (\ker T) \;\le\; (M + 1) \cdot \left(M + \frac{M (M - 1)}{2}\right). $$
Proved in pure elementary linear algebra via our Schur-complement nondegeneracy argument (zero matrices!). -/
theorem alternating_trilinear_bounded_slice_rank_codim_le {K E : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] {M : ℕ}
    (T : E →ₗ[K] E →ₗ[K] E →ₗ[K] K)
    (halt12 : ∀ x y : E, T x x y = 0)
    (halt23 : ∀ x y : E, T x y y = 0)
    (hrk : ∀ a : E, finrank K (LinearMap.range (T a)) ≤ M) :
    finrank K E - finrank K (LinearMap.ker T) ≤ (M + 1) * (M + M * (M - 1) / 2) := by
  classical
  -- Alternatingness in (1,2) and (2,3) gives skew-symmetry in all pairs!
  have hskew23 : ∀ x y z : E, T x z y = -(T x y z) := fun x y z =>
    alternating_skew (T x) (halt23 x) y z
  have hskew12 : ∀ x y z : E, T y x z = -(T x y z) := fun x y z => by
    have h := halt12 (x + y) z
    simp only [map_add, LinearMap.add_apply, halt12 x z, halt12 y z, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hskew13 : ∀ x y z : E, T z y x = -(T x y z) := fun x y z => by
    calc T z y x = -(T y z x) := hskew12 y z x
      _ = -(-(T y x z)) := by rw [hskew23 y x z]
      _ = T y x z := neg_neg _
      _ = -(T x y z) := hskew12 x y z
  -- Choose `a₀ ∈ E` achieving the maximum slice rank `m ≤ M`!
  have hex_max : ∃ a₀ : E, ∀ b : E, finrank K (LinearMap.range (T b)) ≤ finrank K (LinearMap.range (T a₀)) := by
    let S : Set ℕ := { k | ∃ a : E, finrank K (LinearMap.range (T a)) = k }
    have hne : S.Nonempty := ⟨finrank K (LinearMap.range (T 0)), 0, rfl⟩
    have hbdd : BddAbove S := ⟨M, by rintro k ⟨a, rfl⟩; exact hrk a⟩
    let m₀ := sSup S
    have hm₀_mem : m₀ ∈ S := Nat.sSup_mem hne hbdd
    rcases hm₀_mem with ⟨a₀, ha₀⟩
    refine ⟨a₀, fun b => ?_⟩
    rw [ha₀]
    exact le_csSup hbdd ⟨b, rfl⟩
  obtain ⟨a₀, ha₀_max⟩ := hex_max
  set m : ℕ := finrank K (LinearMap.range (T a₀))
  have hm_le_M : m ≤ M := hrk a₀
  let W : Submodule K E := LinearMap.ker (T a₀)
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  have hUW : IsCompl U W := hWU.symm
  have hU_dim : finrank K U = m := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hUW
    have h2 := LinearMap.finrank_range_add_finrank_ker (T a₀)
    change finrank K U + finrank K W = finrank K E at h1
    change m + finrank K W = finrank K E at h2
    omega
  -- `T a₀` is nondegenerate on `U × U`!
  have hU_nondeg : ∀ u ∈ U, (∀ u' ∈ U, T a₀ u u' = 0) → u = 0 := by
    intro u hu h0
    have huW : u ∈ W := by
      change T a₀ u = 0
      ext x
      have hsup : x ∈ U ⊔ W := by rw [hUW.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hsup with ⟨u', hu', w', hw', rfl⟩
      change T a₀ u (u' + w') = 0
      rw [map_add, h0 u' hu', zero_add]
      have hw0 : T a₀ w' u = 0 := LinearMap.congr_fun hw' u
      rw [hskew23 a₀ u w'] at hw0
      exact neg_eq_zero.mp hw0
    have hbot : u ∈ U ⊓ W := ⟨hu, huW⟩
    rwa [hUW.inf_eq_bot, Submodule.mem_bot] at hbot
  -- Define `W₁ := { w ∈ W | ∀ u₁ ∈ U, ∀ u₂ ∈ U, T w u₁ u₂ = 0 }`!
  let W₁ : Submodule K E :=
    { carrier := { w | w ∈ W ∧ ∀ u₁ ∈ U, ∀ u₂ ∈ U, T w u₁ u₂ = 0 }
      zero_mem' := ⟨W.zero_mem, fun _ _ _ _ => by simp⟩
      add_mem' := fun h1 h2 => ⟨W.add_mem h1.1 h2.1, fun u₁ hu₁ u₂ hu₂ => by
        simp [h1.2 u₁ hu₁ u₂ hu₂, h2.2 u₁ hu₁ u₂ hu₂]⟩
      smul_mem' := fun c _ h => ⟨W.smul_mem c h.1, fun u₁ hu₁ u₂ hu₂ => by
        simp [h.2 u₁ hu₁ u₂ hu₂]⟩ }
  -- Bound `codim_W(W₁) ≤ m * (m - 1) / 2` using a basis of `U` and strictly ordered pairs `i < j`!
  let bU : Module.Basis (Fin m) K U := (Module.finBasis K U).reindex (finCongr hU_dim)
  let Pairs := { p : Fin m × Fin m // p.1.1 < p.2.1 }
  let evPairs : W →ₗ[K] (Pairs → K) :=
    { toFun := fun w p => T w.1 (bU p.1.1).1 (bU p.1.2).1
      map_add' := fun _ _ => by funext p; simp
      map_smul' := fun _ _ => by funext p; simp }
  have hker_evPairs : ∀ w : W, w ∈ LinearMap.ker evPairs ↔ w.1 ∈ W₁ := fun w => by
    constructor
    · intro hw
      refine ⟨w.2, fun u₁ hu₁ u₂ hu₂ => ?_⟩
      -- Expand `u₁, u₂` in basis `bU`!
      have hbasis_zero : ∀ i j : Fin m, T w.1 (bU i).1 (bU j).1 = 0 := fun i j => by
        rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
        · exact congrFun hw ⟨(i, j), hlt⟩
        · have hij : i = j := Fin.ext heq; subst hij; exact halt23 w.1 (bU i).1
        · have hj : T w.1 (bU j).1 (bU i).1 = 0 := congrFun hw ⟨(j, i), hgt⟩
          rw [hskew23 w.1 (bU j).1 (bU i).1, hj, neg_zero]
      have h1 : (⟨u₁, hu₁⟩ : U) = ∑ i : Fin m, bU.repr ⟨u₁, hu₁⟩ i • bU i := (bU.sum_repr ⟨u₁, hu₁⟩).symm
      have h2 : (⟨u₂, hu₂⟩ : U) = ∑ j : Fin m, bU.repr ⟨u₂, hu₂⟩ j • bU j := (bU.sum_repr ⟨u₂, hu₂⟩).symm
      have hu₁_eq : u₁ = ∑ i : Fin m, bU.repr ⟨u₁, hu₁⟩ i • (bU i).1 := by
        have := congrArg Subtype.val h1; simpa only [Submodule.coe_sum, SetLike.val_smul] using this
      have hu₂_eq : u₂ = ∑ j : Fin m, bU.repr ⟨u₂, hu₂⟩ j • (bU j).1 := by
        have := congrArg Subtype.val h2; simpa only [Submodule.coe_sum, SetLike.val_smul] using this
      rw [hu₁_eq, hu₂_eq, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, smul_eq_mul]
      refine mul_eq_zero_of_right _ ?_
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hbasis_zero i j, mul_zero]
    · intro hw; funext p; exact hw.2 (bU p.1.1).1 (bU p.1.1).2 (bU p.1.2).1 (bU p.1.2).2
  have hcard_pairs : Fintype.card Pairs = m * (m - 1) / 2 := by
    have h1 : 2 * Fintype.card Pairs + m = m * m := by
      let S_lt := Finset.univ.filter (fun p : Fin m × Fin m => p.1.1 < p.2.1)
      let S_gt := Finset.univ.filter (fun p : Fin m × Fin m => p.2.1 < p.1.1)
      let S_eq := Finset.univ.filter (fun p : Fin m × Fin m => p.1.1 = p.2.1)
      have hcard_lt : Fintype.card Pairs = S_lt.card := Fintype.card_subtype _
      have hswap : S_gt.card = S_lt.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
          simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      have heq_card : S_eq.card = m := by
        calc S_eq.card = (Finset.univ : Finset (Fin m)).card := by
              refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
              · intro p _; exact Finset.mem_univ _
              · intro p₁ hp₁ p₂ hp₂ h
                simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
                have h12 : p₁.2 = p₂.2 := Fin.ext (by have := congrArg Fin.val h; omega)
                exact Prod.ext h h12
              · intro i _; refine ⟨(i, i), ?_, rfl⟩; simp [S_eq]
          _ = m := by simp
      have hpart : S_lt.card + S_gt.card + S_eq.card = m * m := by
        have hdisj1 : Disjoint S_lt S_gt := Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega
        have hdisj2 : Disjoint (S_lt ∪ S_gt) S_eq :=
          Finset.disjoint_left.mpr fun p hp1 hp2 => by
            simp only [Finset.mem_union, S_lt, S_gt, S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
            omega
        have hunion : S_lt ∪ S_gt ∪ S_eq = Finset.univ := by
          ext p; simp only [Finset.mem_union, S_lt, S_gt, S_eq, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion]
        simp [Fintype.card_prod]
      omega
    have hmul : m * (m - 1) + m = m * m := by
      rcases m with _ | m'
      · simp
      · simp; ring
    omega
  have hW₁_codim : finrank K E - finrank K W₁ ≤ m + m * (m - 1) / 2 := by
    let eW₁ : LinearMap.ker evPairs ≃ₗ[K] W₁ :=
      { toFun := fun w => ⟨w.1.1, (hker_evPairs w.1).mp w.2⟩
        invFun := fun w => ⟨⟨w.1, w.2.1⟩, (hker_evPairs ⟨w.1, w.2.1⟩).mpr w.2⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker evPairs
    have hrg_le : finrank K (LinearMap.range evPairs) ≤ Fintype.card Pairs := by
      have h := Submodule.finrank_le (LinearMap.range evPairs)
      rwa [Module.finrank_pi K] at h
    have hW_dim : finrank K W + m = finrank K E := by
      have h := LinearMap.finrank_range_add_finrank_ker (T a₀)
      change m + finrank K W = finrank K E at h; omega
    rw [eW₁.finrank_eq] at hrn
    omega
  -- **THE 10-LINE SCHUR-COMPLEMENT ORTHOGONALITY LEMMA:**
  -- For every `w ∈ W₁` and every `v₂ ∈ W` with `∀ u ∈ U, T w u v₂ = 0`, we have `∀ v₁ ∈ W, T w v₁ v₂ = 0`!
  have hSchur : ∀ w ∈ W₁, ∀ v₂ ∈ W, (∀ u ∈ U, T w u v₂ = 0) → ∀ v₁ ∈ W, T w v₁ v₂ = 0 := by
    intro w hw v₂ hv₂ horth v₁ hv₁
    by_contra hne
    let B : E →ₗ[K] E →ₗ[K] K := T (a₀ + w)
    have hB_eq : ∀ x y, B x y = T a₀ x y + T w x y := fun x y => by simp [B]
    -- `B` agrees with `T a₀` on `U × U`, hence `ψ : U →ₗ Dual K U` is injective ⇒ bijective!
    let ψ : U →ₗ[K] Module.Dual K U :=
      { toFun := fun u => (B u.1).comp U.subtype
        map_add' := fun _ _ => by ext u'; simp [map_add]
        map_smul' := fun _ _ => by ext u'; simp [map_smul] }
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      apply Subtype.ext
      refine hU_nondeg u.1 u.2 fun u' hu' => ?_
      have h0 : B u.1 u' = 0 := LinearMap.congr_fun hu ⟨u', hu'⟩
      rw [hB_eq, hw.2 u.1 u.2 u' hu', add_zero] at h0
      exact h0
    have hψ_surj : Function.Surjective ψ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ψ
      rw [LinearMap.ker_eq_bot.mpr hψ_inj, finrank_bot, add_zero] at hrn
      have hdual : finrank K (Module.Dual K U) = finrank K U := by
        change finrank K (U →ₗ[K] K) = finrank K U
        rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
      have htop : LinearMap.range ψ = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hdual]; exact hrn)
      exact LinearMap.range_eq_top.mp htop
    -- Choose `u₁ ∈ U` with `∀ u' ∈ U, B u₁ u' = -(B v₁ u')`, set `v₁' := v₁ + u₁`!
    let rhs : Module.Dual K U :=
      { toFun := fun u' => -(B v₁ u'.1)
        map_add' := fun _ _ => by simp [map_add, add_comm]
        map_smul' := fun _ _ => by simp [map_smul] }
    obtain ⟨u₁, hu₁⟩ := hψ_surj rhs
    let v₁' : E := v₁ + u₁.1
    have hBv₂_U : ∀ u ∈ U, B u v₂ = 0 := fun u hu => by
      rw [hB_eq, horth u hu, add_zero]
      have hv₂0 : T a₀ v₂ u = 0 := LinearMap.congr_fun hv₂ u
      rw [hskew23 a₀ u v₂] at hv₂0
      exact neg_eq_zero.mp hv₂0
    have hBv₁'_U : ∀ u ∈ U, B v₁' u = 0 := fun u hu => by
      have h1 : B u₁.1 u = -(B v₁ u) := LinearMap.congr_fun hu₁ ⟨u, hu⟩
      simp only [v₁', map_add, LinearMap.add_apply, h1, add_neg_cancel]
    have hBv₁'_v₂ : B v₁' v₂ ≠ 0 := by
      have h1 : B v₁ v₂ = T w v₁ v₂ := by
        rw [hB_eq]
        have hv₁0 : T a₀ v₁ v₂ = 0 := LinearMap.congr_fun hv₁ v₂
        rw [hv₁0, zero_add]
      have h2 : B u₁.1 v₂ = 0 := hBv₂_U u₁.1 u₁.2
      simp only [v₁', map_add, LinearMap.add_apply, h1, h2, add_zero]
      exact hne
    -- Now `B` is injective on `U ⊔ span {v₁'}`, which has dimension `m + 1 > m`, contradiction!
    have hv₁'_notU : v₁' ∉ U := fun hmem => hBv₁'_v₂ (hBv₂_U v₁' hmem)
    let S_big : Submodule K E := U ⊔ Submodule.span K {v₁'}
    have hS_dim : finrank K S_big = m + 1 := by
      have hinf : U ⊓ Submodule.span K {v₁'} = ⊥ := by
        rw [eq_bot_iff]; rintro x ⟨hxU, hxsp⟩
        change x ∈ Submodule.span K {v₁'} at hxsp
        rw [Submodule.mem_span_singleton] at hxsp; rcases hxsp with ⟨c, rfl⟩
        by_cases hc : c = 0
        · simp [hc]
        · exfalso; apply hv₁'_notU
          have := U.smul_mem c⁻¹ hxU
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span K {v₁'})
      have hv₁'_ne : v₁' ≠ 0 := fun h0 => hv₁'_notU (h0 ▸ U.zero_mem)
      rw [hinf, finrank_bot, add_zero, hU_dim, finrank_span_singleton hv₁'_ne] at hsup
      exact hsup
    let B_big : S_big →ₗ[K] (E →ₗ[K] K) := B.comp S_big.subtype
    have hB_big_inj : Function.Injective B_big := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, hx⟩ hBx
      apply Subtype.ext
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, y, hy, rfl⟩
      rw [Submodule.mem_span_singleton] at hy; rcases hy with ⟨c, rfl⟩
      have hev2 : B (u + c • v₁') v₂ = 0 := LinearMap.congr_fun hBx v₂
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hBv₂_U u hu, zero_add,
        smul_eq_mul] at hev2
      have hc0 : c = 0 := (mul_eq_zero.mp hev2).resolve_right hBv₁'_v₂
      subst hc0; simp only [zero_smul, add_zero] at hBx ⊢
      refine hU_nondeg u hu fun u' hu' => ?_
      have h0 : B u u' = 0 := LinearMap.congr_fun hBx u'
      rw [hB_eq, hw.2 u hu u' hu', add_zero] at h0
      exact h0
    have hrk_ge : m + 1 ≤ finrank K (LinearMap.range B) := by
      have hle : LinearMap.range B_big ≤ LinearMap.range B := by
        rintro φ ⟨x, rfl⟩; exact ⟨x.1, rfl⟩
      calc m + 1 = finrank K S_big := hS_dim.symm
        _ = finrank K (LinearMap.range B_big) := (LinearMap.finrank_range_of_inj hB_big_inj).symm
        _ ≤ finrank K (LinearMap.range B) := Submodule.finrank_mono hle
    have hrk_le : finrank K (LinearMap.range B) ≤ m := ha₀_max (a₀ + w)
    omega
  -- Pick complement `Z₀` of `W₁` inside `W`, then `Z := U ⊔ Z₀`!
  let W₁_in_W : Submodule K W := W₁.comap W.subtype
  obtain ⟨Z₀_in_W, hW₁Z₀⟩ := Submodule.exists_isCompl W₁_in_W
  have hZ₀W : IsCompl Z₀_in_W W₁_in_W := hW₁Z₀.symm
  let Z₀ : Submodule K E := Z₀_in_W.map W.subtype
  let Z : Submodule K E := U ⊔ Z₀
  have hZ_sup : Z ⊔ W₁ = ⊤ := by
    rw [eq_top_iff]; intro x _
    have h1 : x ∈ U ⊔ W := by rw [hUW.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp h1 with ⟨u, hu, w, hw, rfl⟩
    have h2 : (⟨w, hw⟩ : W) ∈ Z₀_in_W ⊔ W₁_in_W := by rw [hZ₀W.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp h2 with ⟨z₀, hz₀, w₁, hw₁, hw_eq⟩
    have hw_val : z₀.1 + w₁.1 = w := congrArg Subtype.val hw_eq
    rw [← hw_val, ← add_assoc]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup hu ⟨z₀, hz₀, rfl⟩) hw₁
  have hZ_dim : finrank K Z ≤ finrank K E - finrank K W₁ := by
    have hZ₀_dim : finrank K Z₀ + finrank K W₁ = finrank K W := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hZ₀W
      have h2 : finrank K W₁_in_W = finrank K W₁ := by
        let e : W₁_in_W ≃ₗ[K] W₁ :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        exact e.finrank_eq
      rw [← Submodule.finrank_map_subtype_eq W Z₀_in_W, h2] at h1
      exact h1
    have hU_W : finrank K U + finrank K W = finrank K E := Submodule.finrank_add_eq_of_isCompl hUW
    have hZ_le : finrank K Z ≤ finrank K U + finrank K Z₀ := by
      change finrank K ↥(U ⊔ Z₀) ≤ _
      have h := Submodule.finrank_sup_add_finrank_inf_eq U Z₀; omega
    omega
  set dZ : ℕ := finrank K Z
  let bZ : Module.Basis (Fin dZ) K Z := Module.finBasis K Z
  let πZ : E →ₗ[K] (Fin dZ → (E →ₗ[K] K)) :=
    { toFun := fun x i => T (bZ i).1 x
      map_add' := fun _ _ => by funext i; exact map_add (T (bZ i).1) _ _
      map_smul' := fun _ _ => by funext i; exact map_smul (T (bZ i).1) _ _ }
  let W₃ : Submodule K E := W₁ ⊓ LinearMap.ker πZ
  have hW₃_ker : W₃ ≤ LinearMap.ker T := by
    intro v₂ hv₂
    have hv₂_W₁ : v₂ ∈ W₁ := hv₂.1
    have hv₂_Z : ∀ z ∈ Z, T z v₂ = 0 := by
      intro z hz
      have hrepr : (⟨z, hz⟩ : Z) = ∑ i : Fin dZ, bZ.repr ⟨z, hz⟩ i • bZ i := (bZ.sum_repr ⟨z, hz⟩).symm
      have hz_eq : z = ∑ i : Fin dZ, bZ.repr ⟨z, hz⟩ i • (bZ i).1 := by
        have := congrArg Subtype.val hrepr; simpa only [Submodule.coe_sum, SetLike.val_smul] using this
      rw [hz_eq, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply]
      have hi0 : T (bZ i).1 v₂ = 0 := congrFun hv₂.2 i
      rw [hi0, smul_zero]
    change T v₂ = 0
    ext x y
    have hx : x ∈ Z ⊔ W₁ := by rw [hZ_sup]; trivial
    have hy : y ∈ Z ⊔ W₁ := by rw [hZ_sup]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨z₁, hz₁, w₁, hw₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨z₂, hz₂, w₂, hw₂, rfl⟩
    have h1 : T v₂ z₁ (z₂ + w₂) = 0 := by
      have hz : T z₁ v₂ (z₂ + w₂) = 0 := LinearMap.congr_fun (hv₂_Z z₁ hz₁) (z₂ + w₂)
      rw [hskew12 v₂ z₁ (z₂ + w₂)] at hz
      exact neg_eq_zero.mp hz
    have h2 : T v₂ w₁ z₂ = 0 := by
      have hsw : T v₂ w₁ z₂ = T z₂ v₂ w₁ := by
        calc T v₂ w₁ z₂ = -(T z₂ w₁ v₂) := hskew13 z₂ w₁ v₂
          _ = -(-(T z₂ v₂ w₁)) := by rw [hskew23 z₂ v₂ w₁]
          _ = T z₂ v₂ w₁ := neg_neg _
      have hz : T z₂ v₂ w₁ = 0 := LinearMap.congr_fun (hv₂_Z z₂ hz₂) w₁
      rw [hsw, hz]
    have h3 : T v₂ w₁ w₂ = 0 := by
      have horth : ∀ u ∈ U, T w₁ u v₂ = 0 := fun u hu => by
        have hsw : T w₁ u v₂ = T u v₂ w₁ := by
          calc T w₁ u v₂ = -(T u w₁ v₂) := hskew12 u w₁ v₂
            _ = -(-(T u v₂ w₁)) := by rw [hskew23 u v₂ w₁]
            _ = T u v₂ w₁ := neg_neg _
        have hz : T u v₂ w₁ = 0 := LinearMap.congr_fun (hv₂_Z u (Submodule.mem_sup_left hu)) w₁
        rw [hsw, hz]
      have h0 := hSchur w₁ hw₁ v₂ hv₂_W₁.1 horth w₂ hw₂.1
      have hswap : T v₂ w₁ w₂ = T w₁ w₂ v₂ := by
        calc T v₂ w₁ w₂ = -(T w₁ v₂ w₂) := hskew12 w₁ v₂ w₂
          _ = -(-(T w₁ w₂ v₂)) := by rw [hskew23 w₁ w₂ v₂]
          _ = T w₁ w₂ v₂ := neg_neg _
      rw [hswap]; exact h0
    change T v₂ (z₁ + w₁) (z₂ + w₂) = 0
    rw [map_add (T v₂), LinearMap.add_apply, h1, zero_add, map_add, h2, h3, add_zero]
  have hker_πZ_codim : finrank K E - finrank K (LinearMap.ker πZ) ≤ dZ * m := by
    let imProd : Submodule K (Fin dZ → (E →ₗ[K] K)) :=
      Submodule.pi Set.univ fun i : Fin dZ => LinearMap.range (T (bZ i).1)
    have hrg_le : LinearMap.range πZ ≤ imProd := by
      rintro f ⟨x, rfl⟩ i _; exact ⟨x, rfl⟩
    have hrg_dim : finrank K (LinearMap.range πZ) ≤ dZ * m := by
      calc finrank K (LinearMap.range πZ)
          ≤ finrank K imProd := Submodule.finrank_mono hrg_le
        _ = ∑ i : Fin dZ, finrank K (LinearMap.range (T (bZ i).1)) := by
            let ePi : imProd ≃ₗ[K] (∀ i : Fin dZ, LinearMap.range (T (bZ i).1)) :=
              { toFun := fun f i => ⟨f.1 i, f.2 i trivial⟩
                invFun := fun g => ⟨fun i => (g i).1, fun i _ => (g i).2⟩
                map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
                left_inv := fun _ => rfl, right_inv := fun _ => rfl }
            have : ∀ i : Fin dZ, Module.Free K ↥(LinearMap.range (T (bZ i).1)) :=
              fun i => Module.Free.of_divisionRing K ↥(LinearMap.range (T (bZ i).1))
            rw [ePi.finrank_eq]
            exact Module.finrank_pi_fintype K (M := fun i : Fin dZ => ↥(LinearMap.range (T (bZ i).1)))
        _ ≤ ∑ _i : Fin dZ, m := Finset.sum_le_sum fun i _ => ha₀_max (bZ i).1
        _ = dZ * m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hrn := LinearMap.finrank_range_add_finrank_ker πZ
    omega
  have hW₃_codim : finrank K E - finrank K W₃ ≤ (m + 1) * (m + m * (m - 1) / 2) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W₁ (LinearMap.ker πZ)
    have hsup_le : finrank K ↥(W₁ ⊔ LinearMap.ker πZ) ≤ finrank K E := Submodule.finrank_le _
    have h1 : finrank K E - finrank K W₃ ≤ (finrank K E - finrank K W₁) + (finrank K E - finrank K (LinearMap.ker πZ)) := by
      change finrank K E - finrank K ↥(W₁ ⊓ LinearMap.ker πZ) ≤ _; omega
    have h2 : dZ ≤ m + m * (m - 1) / 2 := le_trans hZ_dim hW₁_codim
    have h3 : dZ * m ≤ (m + m * (m - 1) / 2) * m := Nat.mul_le_mul_right m h2
    have h4 : (m + m * (m - 1) / 2) + (m + m * (m - 1) / 2) * m = (m + 1) * (m + m * (m - 1) / 2) := by ring
    omega
  have hmono_M : (m + 1) * (m + m * (m - 1) / 2) ≤ (M + 1) * (M + M * (M - 1) / 2) := by
    have h1 : m * (m - 1) ≤ M * (M - 1) := Nat.mul_le_mul hm_le_M (Nat.sub_le_sub_right hm_le_M 1)
    have h2 : m * (m - 1) / 2 ≤ M * (M - 1) / 2 := Nat.div_le_div_right h1
    exact Nat.mul_le_mul (by omega) (by omega)
  have hker_ge : finrank K W₃ ≤ finrank K (LinearMap.ker T) := Submodule.finrank_mono hW₃_ker
  omega

/-- Bilinearity of `polarForm q` for any `IsDegLe 2` function `q : E → ZMod 2`. -/
lemma polarForm_bilinear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {q : E → ZMod 2} (hq : IsDegLe 2 q) :
    ∃ B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2, ∀ x y, B x y = polarForm q x y := by
  have hadd_left : ∀ x₁ x₂ y : E, polarForm q (x₁ + x₂) y = polarForm q x₁ y + polarForm q x₂ y := by
    intro x₁ x₂ y
    have h0 := hq ![x₁, x₂, y] 0
    change f2Deriv x₁ (f2Deriv x₂ (f2Deriv y q)) 0 = 0 at h0
    simp only [f2Deriv, zero_add] at h0
    have hcomm : q (x₁ + (x₂ + y)) + q (x₁ + x₂) + q (x₁ + y) + q x₁ +
        (q (x₂ + y) + q x₂ + q y + q 0) = 0 := by
      simpa [add_assoc, add_comm, add_left_comm] using h0
    unfold polarForm
    have hsum : q (x₁ + x₂ + y) + q (x₁ + x₂) + q y + q 0 +
        ((q (x₁ + y) + q x₁ + q y + q 0) + (q (x₂ + y) + q x₂ + q y + q 0)) = 0 := by
      rw [add_assoc x₁ x₂ y]
      calc q (x₁ + (x₂ + y)) + q (x₁ + x₂) + q y + q 0 +
            ((q (x₁ + y) + q x₁ + q y + q 0) + (q (x₂ + y) + q x₂ + q y + q 0))
          = (q (x₁ + (x₂ + y)) + q (x₁ + x₂) + q (x₁ + y) + q x₁ +
              (q (x₂ + y) + q x₂ + q y + q 0)) + (q y + q y) + (q 0 + q 0) := by ring
        _ = 0 := by simp [hcomm, zmod2_add_self]
    set X := q (x₁ + x₂ + y) + q (x₁ + x₂) + q y + q 0
    set Y := (q (x₁ + y) + q x₁ + q y + q 0) + (q (x₂ + y) + q x₂ + q y + q 0)
    calc X = (X + Y) + Y := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = Y := by rw [hsum, zero_add]
  have hadd_right : ∀ x y₁ y₂ : E, polarForm q x (y₁ + y₂) = polarForm q x y₁ + polarForm q x y₂ := by
    intro x y₁ y₂
    rw [polarForm_symm q x (y₁ + y₂), hadd_left, polarForm_symm q y₁ x, polarForm_symm q y₂ x]
  refine ⟨{
    toFun := fun x =>
      { toFun := fun y => polarForm q x y
        map_add' := hadd_right x
        map_smul' := fun c y => by
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · simp [polarForm_zero_right]
          · simp }
    map_add' := fun x₁ x₂ => by ext y; exact hadd_left x₁ x₂ y
    map_smul' := fun c x => by
      ext y; rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp [polarForm_zero_left]
      · simp }, fun _ _ => rfl⟩

/-- **Exact Trilinear Alternating Form of a Degree-`≤ 3` Function Over `𝔽₂`:**
For `IsDegLe 3 f`, `T(x, y, z) := f2Deriv x (f2Deriv y (f2Deriv z f)) 0` is trilinear, totally symmetric,
alternating, and equals `polarForm (f2Deriv a f) x y`! -/
lemma deg3_trilinear_form {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {f : E → ZMod 2} (hf : IsDegLe 3 f) :
    ∃ T : E →ₗ[ZMod 2] E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2,
      (∀ x y z, T x y z = f2Deriv x (f2Deriv y (f2Deriv z f)) 0) ∧
      (∀ a x y, T a x y = polarForm (f2Deriv a f) x y) ∧
      (∀ x y, T x x y = 0) ∧
      (∀ x y, T x y y = 0) ∧
      (∀ x y z, T x y z = T y x z) ∧
      (∀ x y z, T x y z = T x z y) := by
  have hval_pf : ∀ a x y : E, f2Deriv a (f2Deriv x (f2Deriv y f)) 0 = polarForm (f2Deriv a f) x y := by
    intro a x y
    rw [f2Deriv_comm a x, f2Deriv_comm a y, f2Deriv_two_eq x y (f2Deriv a f) 0]
    simp only [zero_add, polarForm]
  have hbilin : ∀ a : E, ∃ B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2, ∀ x y, B x y = polarForm (f2Deriv a f) x y :=
    fun a => polarForm_bilinear (isDegLe_deriv hf a)
  choose B hB using hbilin
  have hsymm12 : ∀ a b c : E, B a b c = B b a c := fun a b c => by
    rw [hB, hB, ← hval_pf, ← hval_pf, f2Deriv_comm a b]
  have hsymm23 : ∀ a b c : E, B a b c = B a c b := fun a b c => by
    rw [hB, hB, polarForm_symm]
  have hadd1 : ∀ a₁ a₂ b c : E, B (a₁ + a₂) b c = B a₁ b c + B a₂ b c := fun a₁ a₂ b c => by
    rw [hsymm12 (a₁ + a₂) b c, map_add, LinearMap.add_apply, hsymm12 b a₁ c, hsymm12 b a₂ c]
  have hsmul1 : ∀ (s : ZMod 2) (a b c : E), B (s • a) b c = s * B a b c := fun s a b c => by
    rw [hsymm12 (s • a) b c, map_smul, LinearMap.smul_apply, smul_eq_mul, hsymm12 b a c]
  let T : E →ₗ[ZMod 2] E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2 :=
    { toFun := B
      map_add' := fun a₁ a₂ => by ext b c; exact hadd1 a₁ a₂ b c
      map_smul' := fun s a => by ext b c; exact hsmul1 s a b c }
  refine ⟨T, fun x y z => by change B x y z = _; rw [hB, hval_pf], fun a x y => hB a x y,
    fun x y => by change B x x y = 0; rw [hB, ← hval_pf, f2Deriv_self]; rfl,
    fun x y => by change B x y y = 0; rw [hB, polarForm_self],
    hsymm12, hsymm23⟩

/-- **`[INFRA — 8-LINE PREFIX-TELESCOPING SEPARABLE POLAR-FORM RANK ≤ 2d]`:**
For EVERY `d : ℕ` and EVERY `f : (Fin d → ZMod 2) → ZMod 2` with `IsDegLe 3 f`, there exist
`G, H : Fin (2 * d) → (Fin d → ZMod 2) → ZMod 2` such that for ALL `x, y : Fin d → ZMod 2`:
$$ \operatorname{polarForm} f\; x\; y \;=\; \sum_{k : \operatorname{Fin}(2 * d)} G k x \cdot H k y. $$ -/
theorem deg3_polarForm_separable_rank_le_two_mul_dim {d : ℕ}
    {f : (Fin d → ZMod 2) → ZMod 2} (hf : IsDegLe 3 f) :
    ∃ (G H : Fin (2 * d) → (Fin d → ZMod 2) → ZMod 2),
      ∀ x y : Fin d → ZMod 2, polarForm f x y = ∑ k : Fin (2 * d), G k x * H k y := by
  obtain ⟨T, _, hT_pf, _, _, _, _⟩ := deg3_trilinear_form hf
  -- Prefix vector `pref x r` = coordinates `< r` of `x`, `0` elsewhere
  let pref : (Fin d → ZMod 2) → ℕ → (Fin d → ZMod 2) := fun x r i => if i.1 < r then x i else 0
  let e : Fin d → (Fin d → ZMod 2) := fun k => Pi.single k 1
  have hpref_zero : ∀ x, pref x 0 = 0 := fun x => by funext i; simp [pref]
  have hpref_d : ∀ x, pref x d = x := fun x => by funext i; simp [pref, i.isLt]
  have hpref_step : ∀ (x : Fin d → ZMod 2) (k : Fin d),
      pref x (k.1 + 1) = pref x k.1 + x k • e k := fun x k => by
    funext i; simp only [pref, Pi.add_apply, Pi.smul_apply, e, Pi.single_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik; simp
    · have hne : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
      have hiff : i.1 < k.1 + 1 ↔ i.1 < k.1 := by omega
      simp [hik, hiff]
  -- Telescoping sum for `polarForm f x y`!
  have htel : ∀ x y : Fin d → ZMod 2,
      polarForm f x y = ∑ k : Fin d,
        x k * ((f2Deriv (e k) f y + f2Deriv (e k) f 0) + T (e k) (pref x k.1) y) := by
    intro x y
    -- Show by induction on `r ≤ d` that `polarForm f (pref x r) y = ∑_{k < r} ...`!
    have hind : ∀ r : ℕ, r ≤ d →
        polarForm f (pref x r) y =
          ∑ k ∈ Finset.univ.filter (fun k : Fin d => k.1 < r),
            x k * ((f2Deriv (e k) f y + f2Deriv (e k) f 0) + T (e k) (pref x k.1) y) := by
      intro r; induction r with
      | zero => intro _; rw [hpref_zero, polarForm_zero_left]; simp
      | succ r ih =>
          intro hr
          let k₀ : Fin d := ⟨r, by omega⟩
          have hfilt : Finset.univ.filter (fun k : Fin d => k.1 < r + 1) =
              insert k₀ (Finset.univ.filter (fun k : Fin d => k.1 < r)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro hk; by_cases hlt : k.1 < r
              · exact Or.inr hlt
              · exact Or.inl (Fin.ext (by change k.1 = r; omega))
            · rintro (rfl | hlt)
              · change r < r + 1; omega
              · omega
          have hnot : k₀ ∉ Finset.univ.filter (fun k : Fin d => k.1 < r) := by simp [k₀]
          rw [hfilt, Finset.sum_insert hnot, ← ih (by omega)]
          have hstep_eq : pref x (r + 1) = pref x r + x k₀ • e k₀ := hpref_step x k₀
          rw [hstep_eq]
          rcases zmod2_eq_zero_or_one (x k₀) with hx0 | hx1
          · rw [hx0, zero_smul, add_zero, zero_mul, zero_add]
          · rw [hx1, one_smul, one_mul, hT_pf]
            simp only [polarForm, f2Deriv]
            have hadd_comm : pref x r + e k₀ + y = pref x r + y + e k₀ := by abel
            rw [hadd_comm]
            set LHS := f (pref x r + y + e k₀) + f (pref x r + e k₀) + f y + f 0
            set RHS := (f (y + e k₀) + f y + (f (0 + e k₀) + f 0) +
              (f (pref x r + y + e k₀) + f (pref x r + y) +
                (f (pref x r + e k₀) + f (pref x r)) +
                (f (y + e k₀) + f y) + (f (0 + e k₀) + f 0))) +
              (f (pref x r + y) + f (pref x r) + f y + f 0)
            have hsum0 : LHS + RHS = 0 := by
              set A := f (pref x r + y + e k₀)
              set B := f (pref x r + e k₀)
              set C := f (pref x r + y)
              set D := f (pref x r)
              set P := f (y + e k₀)
              set Q := f y
              set R := f (0 + e k₀)
              set S := f 0
              calc (A + B + Q + S) + ((P + Q + (R + S) + (A + C + (B + D) + (P + Q) + (R + S))) + (C + D + Q + S))
                  = (A + A) + (B + B) + (C + C) + (D + D) + (P + P) + (Q + Q) + (Q + Q) + (R + R) + (S + S) + (S + S) := by ring
                _ = 0 := by simp [zmod2_add_self]
            change LHS = RHS
            calc LHS = (LHS + RHS) + RHS := by rw [add_assoc, zmod2_add_self, add_zero]
              _ = RHS := by rw [hsum0, zero_add]
    have h := hind d (le_refl d)
    have hall : Finset.univ.filter (fun k : Fin d => k.1 < d) = Finset.univ := by ext k; simp
    rwa [hpref_d, hall] at h
  -- Expand `y = ∑ j : Fin d, y j • e j` inside `T (e k) (pref x k) y`!
  let G : Fin (2 * d) → (Fin d → ZMod 2) → ZMod 2 := fun idx x =>
    if h : idx.1 < d then x ⟨idx.1, h⟩
    else ∑ k : Fin d, x k * T (e k) (pref x k.1) (e ⟨idx.1 - d, by omega⟩)
  let H : Fin (2 * d) → (Fin d → ZMod 2) → ZMod 2 := fun idx y =>
    if h : idx.1 < d then f2Deriv (e ⟨idx.1, h⟩) f y + f2Deriv (e ⟨idx.1, h⟩) f 0
    else y ⟨idx.1 - d, by omega⟩
  refine ⟨G, H, fun x y => ?_⟩
  rw [htel x y]
  have hy_exp : y = ∑ j : Fin d, y j • e j := by
    ext i; simp [Finset.sum_apply, e, Pi.single_apply]
  -- Split `∑ idx : Fin (2 * d)` into `0..d-1` and `d..2d-1`
  let splitEquiv : Fin d ⊕ Fin d ≃ Fin (2 * d) :=
    { toFun := fun s => match s with
        | Sum.inl k => ⟨k.1, by omega⟩
        | Sum.inr j => ⟨d + j.1, by omega⟩
      invFun := fun idx => if h : idx.1 < d then Sum.inl ⟨idx.1, h⟩ else Sum.inr ⟨idx.1 - d, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl k => simp [k.isLt]
        | inr j =>
            dsimp only
            have hge : ¬ (d + j.1 < d) := by omega
            simp only [hge, ↓reduceDIte]
            congr 1; exact Fin.ext (by change d + j.1 - d = j.1; omega)
      right_inv := fun idx => by
        by_cases h : idx.1 < d
        · simp [h]
        · dsimp only; simp only [h, ↓reduceDIte]
          exact Fin.ext (by change d + (idx.1 - d) = idx.1; omega) }
  rw [← Equiv.sum_comp splitEquiv, Fintype.sum_sum_type]
  have hleft : ∑ k : Fin d, G (splitEquiv (Sum.inl k)) x * H (splitEquiv (Sum.inl k)) y =
      ∑ k : Fin d, x k * (f2Deriv (e k) f y + f2Deriv (e k) f 0) :=
    Finset.sum_congr rfl fun k _ => by
      dsimp only [splitEquiv, G, H, Equiv.coe_fn_mk]
      simp [k.isLt]
  have hright : ∑ j : Fin d, G (splitEquiv (Sum.inr j)) x * H (splitEquiv (Sum.inr j)) y =
      ∑ k : Fin d, x k * T (e k) (pref x k.1) y := by
    have h1 : ∑ j : Fin d, G (splitEquiv (Sum.inr j)) x * H (splitEquiv (Sum.inr j)) y =
        ∑ j : Fin d, (∑ k : Fin d, x k * T (e k) (pref x k.1) (e j)) * y j :=
      Finset.sum_congr rfl fun j _ => by
        dsimp only [splitEquiv, G, H, Equiv.coe_fn_mk]
        have hge : ¬ (d + j.1 < d) := by omega
        simp [hge]
    rw [h1]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs => rw [hy_exp, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]; ring
  rw [hleft, hright, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

end AlternatingFormsAndTelescoping

/-!
## Section 5: The RM(3, N) Quarter-Weight Dichotomy (Self-Contained Proof)

In this section we prove our central Boolean-function theorem `rm3_quarter_weight_dichotomy`:
for **every** `N : ℕ` and **every** `f : (Fin N → ZMod 2) → ZMod 2` with `IsDegLe 3 f` and
`4 * wtZ2 f ≤ 2 ^ N`:
- **Either** `f` collapses to `IsDegLe 2` on a single hyperplane `LinearMap.ker L` (1-cut),
- **Or** `polarForm f` has separable rank `≤ 3150` (a universal constant independent of `N`!).

Zero prior theorems (no Kasami–Tokura citation, no Dickson classification library) are imported:
everything is proved from scratch in pure elementary `ℤ`-Walsh sums, Parseval convolution, and the
Section 4 bounded-slice-rank alternating 3-form kernel theorem.
-/

section RM3QuarterWeightDichotomy

open Module

/-- Total sign sum (zero-frequency Walsh coefficient) `∑ x, (-1)^(f x)` in `ℤ`. -/
lemma walshZ2_eq_card_sub_two_wt {E : Type*} [Fintype E] (f : E → ZMod 2) :
    walshZ2 f = (Fintype.card E : ℤ) - 2 * (wtZ2 f : ℤ) := by
  have hpt : ∀ x : E, z2Sign (f x) = (1 : ℤ) - 2 * (if f x = 1 then (1 : ℤ) else 0) := by
    intro x; rcases zmod2_eq_zero_or_one (f x) with h | h <;> simp [h, z2Sign]
  calc walshZ2 f = ∑ x : E, ((1 : ℤ) - 2 * (if f x = 1 then (1 : ℤ) else 0)) :=
        Finset.sum_congr rfl fun x _ => hpt x
    _ = (∑ _x : E, (1 : ℤ)) - 2 * ∑ x : E, (if f x = 1 then (1 : ℤ) else 0) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (Fintype.card E : ℤ) - 2 * (wtZ2 f : ℤ) := by
        simp [wtZ2, Finset.sum_boole]

lemma walshZ2_sq_eq_sum_deriv {E : Type*} [AddCommGroup E] [Fintype E] (f : E → ZMod 2) :
    (walshZ2 f) ^ 2 = ∑ a : E, walshZ2 (f2Deriv a f) := by
  calc (walshZ2 f) ^ 2
      = (∑ x : E, z2Sign (f x)) * (∑ y : E, z2Sign (f y)) := sq _
    _ = ∑ x : E, ∑ y : E, z2Sign (f x) * z2Sign (f y) := Finset.sum_mul_sum _ _ _ _
    _ = ∑ x : E, ∑ a : E, z2Sign (f x) * z2Sign (f (x + a)) :=
        Finset.sum_congr rfl fun x _ =>
          (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl).symm
    _ = ∑ a : E, ∑ x : E, z2Sign (f2Deriv a f x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
        rw [← z2Sign_add, add_comm (f x) (f (x + a))]; rfl

lemma card_submodule_zmod2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (S : Submodule (ZMod 2) E) [Fintype S] :
    Fintype.card S = 2 ^ finrank (ZMod 2) S := by
  let b := Module.finBasis (ZMod 2) S
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

lemma card_fin_fun_zmod2 (d : ℕ) : Fintype.card (Fin d → ZMod 2) = 2 ^ d := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

lemma walshZ2_sq_le_card_mul_card_ker {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] {q : E → ZMod 2}
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (hB : ∀ x y : E, B x y = polarForm q x y)
    [Fintype (LinearMap.ker B)] :
    (walshZ2 q) ^ 2 ≤ (Fintype.card E : ℤ) * (Fintype.card (LinearMap.ker B) : ℤ) := by
  classical
  rw [walshZ2_sq_eq_sum_deriv]
  have hderiv_eq : ∀ a x : E, f2Deriv a q x = f2Deriv a q 0 + B a x := by
    intro a x
    rw [hB a x]
    unfold f2Deriv polarForm
    have hcomm : x + a = a + x := add_comm x a
    rw [hcomm, zero_add]
    have h1 : (q a + q 0) + (q (a + x) + q a + q x + q 0) =
        q (a + x) + q x + (q a + q a) + (q 0 + q 0) := by ring
    rw [h1, zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  have hterm : ∀ a : E, walshZ2 (f2Deriv a q) ≤
      (if a ∈ LinearMap.ker B then (Fintype.card E : ℤ) else 0) := by
    intro a
    have hfact : walshZ2 (f2Deriv a q) = z2Sign (f2Deriv a q 0) * ∑ x : E, z2Sign (B a x) := by
      unfold walshZ2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hderiv_eq a x, z2Sign_add]
    rw [hfact]
    by_cases ha : a ∈ LinearMap.ker B
    · simp only [ha, ↓reduceIte]
      have hBa : B a = 0 := ha
      have hsum : ∑ x : E, z2Sign (B a x) = (Fintype.card E : ℤ) := by
        simp [hBa, z2Sign_zero]
      rw [hsum]
      have hle1 : z2Sign (f2Deriv a q 0) ≤ 1 := by
        rcases zmod2_eq_zero_or_one (f2Deriv a q 0) with h | h <;> simp [h, z2Sign]
      have hnn : (0 : ℤ) ≤ (Fintype.card E : ℤ) := Nat.cast_nonneg _
      nlinarith
    · simp only [ha, ↓reduceIte]
      have hne : B a ≠ 0 := ha
      rw [sum_z2Sign_linear_eq_zero (B a) hne, mul_zero]
  refine le_trans (Finset.sum_le_sum fun a _ => hterm a) ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : (Finset.univ.filter (fun a : E => a ∈ LinearMap.ker B)).card =
      Fintype.card (LinearMap.ker B) := by
    rw [Fintype.card_of_subtype (Finset.univ.filter (fun a : E => a ∈ LinearMap.ker B)) (by simp)]
  rw [hcard]

lemma walshZ2_deg2_bound_of_rank_ge {d k : ℕ} {q : (Fin d → ZMod 2) → ZMod 2}
    (B : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hB : ∀ x y, B x y = polarForm q x y)
    (hrk : 2 * k ≤ finrank (ZMod 2) (LinearMap.range B)) :
    (2 ^ k : ℤ) * walshZ2 q ≤ (2 ^ d : ℤ) := by
  classical
  have hsq := walshZ2_sq_le_card_mul_card_ker B hB
  rw [card_fin_fun_zmod2, card_submodule_zmod2 (LinearMap.ker B)] at hsq
  have hrn := LinearMap.finrank_range_add_finrank_ker B
  rw [Module.finrank_fin_fun] at hrn
  have hexp : 2 * k + finrank (ZMod 2) (LinearMap.ker B) ≤ d := by omega
  have hpow : (2 : ℤ) ^ (2 * k) * (2 : ℤ) ^ finrank (ZMod 2) (LinearMap.ker B) ≤ (2 : ℤ) ^ d := by
    rw [← pow_add]
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hexp
  have hpow_sq : ((2 ^ k : ℤ) * walshZ2 q) ^ 2 ≤ ((2 ^ d : ℤ)) ^ 2 := by
    calc ((2 ^ k : ℤ) * walshZ2 q) ^ 2
        = (2 : ℤ) ^ (2 * k) * (walshZ2 q) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm k 2]
      _ ≤ (2 : ℤ) ^ (2 * k) * ((2 ^ d : ℤ) * (2 : ℤ) ^ finrank (ZMod 2) (LinearMap.ker B)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast hsq
      _ = (2 ^ d : ℤ) * ((2 : ℤ) ^ (2 * k) * (2 : ℤ) ^ finrank (ZMod 2) (LinearMap.ker B)) := by ring
      _ ≤ (2 ^ d : ℤ) * (2 ^ d : ℤ) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((2 ^ d : ℤ)) ^ 2 := (sq _).symm
  have hd_nn : (0 : ℤ) ≤ (2 ^ d : ℤ) := by positivity
  nlinarith

/-- Any bilinear form over `𝔽₂` with `finrank (range B) ≤ R` has a separable decomposition
of length `R`. -/
lemma bilinear_separable_of_finrank_range_le {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {R : ℕ}
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (hrk : finrank (ZMod 2) (LinearMap.range B) ≤ R) :
    ∃ (G H : Fin R → E → ZMod 2), ∀ x y : E, B x y = ∑ i : Fin R, G i x * H i y := by
  set r := finrank (ZMod 2) (LinearMap.range B)
  have : Module.Free (ZMod 2) (LinearMap.range B) :=
    Module.Free.of_divisionRing (ZMod 2) (LinearMap.range B)
  let b : Module.Basis (Fin r) (ZMod 2) (LinearMap.range B) := Module.finBasis (ZMod 2) _
  let G : Fin R → E → ZMod 2 := fun i x =>
    if h : i.1 < r then b.repr ⟨B x, ⟨x, rfl⟩⟩ ⟨i.1, h⟩ else 0
  let H : Fin R → E → ZMod 2 := fun i y =>
    if h : i.1 < r then (b ⟨i.1, h⟩).1 y else 0
  refine ⟨G, H, fun x y => ?_⟩
  have hrepr : (⟨B x, ⟨x, rfl⟩⟩ : LinearMap.range B) =
      ∑ j : Fin r, b.repr ⟨B x, ⟨x, rfl⟩⟩ j • b j := (b.sum_repr _).symm
  have hBx : B x = ∑ j : Fin r, b.repr ⟨B x, ⟨x, rfl⟩⟩ j • (b j).1 := by
    have := congrArg Subtype.val hrepr
    simpa only [Submodule.coe_sum, SetLike.val_smul] using this
  have hBxy : B x y = ∑ j : Fin r, b.repr ⟨B x, ⟨x, rfl⟩⟩ j * (b j).1 y := by
    conv_lhs => rw [hBx]
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_apply, smul_eq_mul]
  rw [hBxy]
  symm
  calc ∑ i : Fin R, G i x * H i y
      = ∑ i ∈ Finset.univ.filter (fun i : Fin R => i.1 < r), G i x * H i y := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [G, hi]
    _ = ∑ j : Fin r, b.repr ⟨B x, ⟨x, rfl⟩⟩ j * (b j).1 y := by
        refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j _; exact ⟨⟨j.1, lt_of_lt_of_le j.isLt hrk⟩, by simp [j.isLt], Fin.ext rfl⟩
        · intro i hi; have hlt : i.1 < r := (Finset.mem_filter.mp hi).2; simp [G, H, hlt]

/-- **Light Degree-`≤ 2` Polar-Form Rank Bound:**
Any quadratic function `q : (Fin d → ZMod 2) → ZMod 2` with `4 * wtZ2 q ≤ 2 ^ d` has alternating
bilinear form of rank `≤ 2`, hence `polarForm q` has separable rank `≤ 2`. -/
lemma light_deg2_polarForm_rank_le_two {d : ℕ} {q : (Fin d → ZMod 2) → ZMod 2}
    (hq : IsDegLe 2 q) (hwt : 4 * wtZ2 q ≤ 2 ^ d) :
    ∃ (G H : Fin 2 → (Fin d → ZMod 2) → ZMod 2),
      ∀ x y : Fin d → ZMod 2, polarForm q x y = ∑ i : Fin 2, G i x * H i y := by
  obtain ⟨B, hB⟩ := polarForm_bilinear hq
  have halt : ∀ x, B x x = 0 := fun x => by rw [hB, polarForm_self]
  have heven : Even (finrank (ZMod 2) (LinearMap.range B)) :=
    even_finrank_range_alternating d (Module.finrank_fin_fun (ZMod 2)) B halt
  have hrk_le : finrank (ZMod 2) (LinearMap.range B) ≤ 2 := by
    by_contra hgt
    have hge4 : 2 * 2 ≤ finrank (ZMod 2) (LinearMap.range B) := by
      rcases heven with ⟨t, ht⟩; omega
    have hbd := walshZ2_deg2_bound_of_rank_ge B hB hge4
    have hw_eq := walshZ2_eq_card_sub_two_wt q
    rw [card_fin_fun_zmod2] at hw_eq
    push_cast at hw_eq
    have hwtZ : 4 * (wtZ2 q : ℤ) ≤ (2 ^ d : ℤ) := by exact_mod_cast hwt
    have h2d_pos : (0 : ℤ) < (2 ^ d : ℤ) := by positivity
    norm_num at hbd
    omega
  obtain ⟨G, H, hGH⟩ := bilinear_separable_of_finrank_range_le B hrk_le
  exact ⟨G, H, fun x y => by rw [← hB x y]; exact hGH x y⟩

/-- First-order Walsh transform of a finite set `X ⊆ 𝔽₂^d` at character `u ∈ 𝔽₂^d`. -/
def walsh1 {d : ℕ} (X : Finset (Fin d → ZMod 2)) (u : Fin d → ZMod 2) : ℤ :=
  ∑ x ∈ X, z2Sign (dotProduct u x)

lemma sum_z2Sign_dotProduct {d : ℕ} (v : Fin d → ZMod 2) :
    ∑ u : Fin d → ZMod 2, z2Sign (dotProduct u v) = if v = 0 then (2 ^ d : ℤ) else 0 := by
  by_cases hv : v = 0
  · subst hv
    simp [dotProduct, z2Sign_zero]
  · simp only [hv, ↓reduceIte]
    let L : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun u => dotProduct u v
        map_add' := fun u₁ u₂ => add_dotProduct u₁ u₂ v
        map_smul' := fun c u => by simp [smul_dotProduct] }
    have hL : L ≠ 0 := by
      intro h0
      apply hv; funext i
      have hi : L (Pi.single i 1) = 0 := LinearMap.congr_fun h0 (Pi.single i 1)
      simpa [L, dotProduct, Pi.single_apply] using hi
    exact sum_z2Sign_linear_eq_zero L hL

lemma sum_walsh1_sq {d : ℕ} (S : Finset (Fin d → ZMod 2)) :
    ∑ u : Fin d → ZMod 2, (walsh1 S u) ^ 2 = (2 ^ d : ℤ) * (S.card : ℤ) := by
  calc ∑ u : Fin d → ZMod 2, (walsh1 S u) ^ 2
      = ∑ u : Fin d → ZMod 2, ∑ x ∈ S, ∑ y ∈ S, z2Sign (dotProduct u (x + y)) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [sq, walsh1, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [← z2Sign_add, dotProduct_add]
    _ = ∑ x ∈ S, ∑ y ∈ S, ∑ u : Fin d → ZMod 2, z2Sign (dotProduct u (x + y)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x ∈ S, ∑ y ∈ S, (if x + y = 0 then (2 ^ d : ℤ) else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => sum_z2Sign_dotProduct (x + y)
    _ = ∑ x ∈ S, (2 ^ d : ℤ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have heq : ∀ y : Fin d → ZMod 2, (x + y = 0) ↔ (y = x) := fun y => by
          constructor
          · intro h; funext i
            have hi := congrFun h i
            simp only [Pi.add_apply, Pi.zero_apply] at hi
            rcases zmod2_eq_zero_or_one (x i) with hx0 | hx1 <;>
              rcases zmod2_eq_zero_or_one (y i) with hy0 | hy1 <;> simp_all
          · rintro rfl; funext i; simp [zmod2_add_self]
        simp_rw [heq]
        simp [hx]
    _ = (2 ^ d : ℤ) * (S.card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma sum_walsh1_sq_mul {d : ℕ} (S A : Finset (Fin d → ZMod 2))
    (hsum : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ A) :
    ∑ u : Fin d → ZMod 2, (walsh1 S u) ^ 2 * walsh1 A u = (2 ^ d : ℤ) * (S.card : ℤ) ^ 2 := by
  calc ∑ u : Fin d → ZMod 2, (walsh1 S u) ^ 2 * walsh1 A u
      = ∑ u : Fin d → ZMod 2, ∑ x ∈ S, ∑ y ∈ S, ∑ a ∈ A, z2Sign (dotProduct u (x + y + a)) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [sq, walsh1, walsh1, Finset.sum_mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← z2Sign_add, ← z2Sign_add, dotProduct_add, dotProduct_add]
    _ = ∑ x ∈ S, ∑ y ∈ S, ∑ a ∈ A, ∑ u : Fin d → ZMod 2, z2Sign (dotProduct u (x + y + a)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ x ∈ S, ∑ y ∈ S, ∑ a ∈ A, (if x + y + a = 0 then (2 ^ d : ℤ) else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun a _ => sum_z2Sign_dotProduct (x + y + a)
    _ = ∑ x ∈ S, ∑ _y ∈ S, (2 ^ d : ℤ) := by
        refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
        have heq : ∀ a : Fin d → ZMod 2, (x + y + a = 0) ↔ (a = x + y) := fun a => by
          constructor
          · intro h; funext i
            have hi := congrFun h i
            simp only [Pi.add_apply, Pi.zero_apply] at hi
            rcases zmod2_eq_zero_or_one (x i + y i) with hxy0 | hxy1 <;>
              rcases zmod2_eq_zero_or_one (a i) with ha0 | ha1 <;> simp_all
          · rintro rfl; funext i; simp [zmod2_add_self]
        simp_rw [heq]
        simp [hsum x hx y hy]
    _ = (2 ^ d : ℤ) * (S.card : ℤ) ^ 2 := by
        simp [Finset.sum_const]; ring

/-- **Walsh–Parseval Convolution Pigeonhole:**
If `S + S ⊆ A`, `2 * |A| ≤ 2 ^ d`, and `0 < |S| < 2 ^ d`, then there exists a nonzero character
`u₀ ≠ 0` whose Fourier bias on `A` satisfies `2 * (2 ^ d - |S|) * walsh1 A u₀ ≥ 2 ^ d * |S|`. -/
lemma walsh1_conv_exists_large_character {d : ℕ} (S A : Finset (Fin d → ZMod 2))
    (hsum : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ A)
    (hA : 2 * A.card ≤ 2 ^ d) (hS_pos : 0 < S.card) (hS_lt : S.card < 2 ^ d) :
    ∃ u₀ : Fin d → ZMod 2, u₀ ≠ 0 ∧
      (2 ^ d : ℤ) * (S.card : ℤ) ≤ 2 * ((2 ^ d : ℤ) - (S.card : ℤ)) * walsh1 A u₀ := by
  have hS0 : walsh1 S 0 = (S.card : ℤ) := by simp [walsh1, dotProduct, z2Sign_zero]
  have hA0 : walsh1 A 0 = (A.card : ℤ) := by simp [walsh1, dotProduct, z2Sign_zero]
  let U0 := (Finset.univ : Finset (Fin d → ZMod 2)).erase 0
  have hsum_sq : ∑ u ∈ U0, (walsh1 S u) ^ 2 = ((2 ^ d : ℤ) - (S.card : ℤ)) * (S.card : ℤ) := by
    have h := sum_walsh1_sq S
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d → ZMod 2)), hS0] at h
    change (S.card : ℤ) ^ 2 + ∑ u ∈ U0, (walsh1 S u) ^ 2 = (2 ^ d : ℤ) * (S.card : ℤ) at h
    nlinarith
  have hsum_conv : ∑ u ∈ U0, (walsh1 S u) ^ 2 * walsh1 A u =
      ((2 ^ d : ℤ) - (A.card : ℤ)) * (S.card : ℤ) ^ 2 := by
    have h := sum_walsh1_sq_mul S A hsum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d → ZMod 2)), hS0, hA0] at h
    change (S.card : ℤ) ^ 2 * (A.card : ℤ) + ∑ u ∈ U0, (walsh1 S u) ^ 2 * walsh1 A u =
      (2 ^ d : ℤ) * (S.card : ℤ) ^ 2 at h
    nlinarith
  by_contra hall
  push Not at hall
  have hpos_sum : 0 < ∑ u ∈ U0, (walsh1 S u) ^ 2 := by
    rw [hsum_sq]
    have h1 : (0 : ℤ) < (S.card : ℤ) := by exact_mod_cast hS_pos
    have h2 : (0 : ℤ) < (2 ^ d : ℤ) - (S.card : ℤ) := by
      have : (S.card : ℤ) < (2 ^ d : ℤ) := by exact_mod_cast hS_lt
      omega
    positivity
  have hex_pos : ∃ u ∈ U0, (0 : ℤ) < (walsh1 S u) ^ 2 := by
    by_contra hnone; push Not at hnone
    have hle : ∑ u ∈ U0, (walsh1 S u) ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun u hu => hnone u hu
    omega
  obtain ⟨u₁, hu₁_mem, hu₁_pos⟩ := hex_pos
  have hlt : ∑ u ∈ U0, (walsh1 S u) ^ 2 * (2 * ((2 ^ d : ℤ) - (S.card : ℤ)) * walsh1 A u) <
      ∑ u ∈ U0, (walsh1 S u) ^ 2 * ((2 ^ d : ℤ) * (S.card : ℤ)) := by
    refine Finset.sum_lt_sum ?_ ⟨u₁, hu₁_mem, ?_⟩
    · intro u hu
      have hu_ne : u ≠ 0 := (Finset.mem_erase.mp hu).1
      exact mul_le_mul_of_nonneg_left (le_of_lt (hall u hu_ne)) (sq_nonneg _)
    · have hu₁_ne : u₁ ≠ 0 := (Finset.mem_erase.mp hu₁_mem).1
      exact mul_lt_mul_of_pos_left (hall u₁ hu₁_ne) hu₁_pos
  have hlhs : ∑ u ∈ U0, (walsh1 S u) ^ 2 * (2 * ((2 ^ d : ℤ) - (S.card : ℤ)) * walsh1 A u) =
      2 * ((2 ^ d : ℤ) - (S.card : ℤ)) * (((2 ^ d : ℤ) - (A.card : ℤ)) * (S.card : ℤ) ^ 2) := by
    rw [← hsum_conv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  have hrhs : ∑ u ∈ U0, (walsh1 S u) ^ 2 * ((2 ^ d : ℤ) * (S.card : ℤ)) =
      ((2 ^ d : ℤ) - (S.card : ℤ)) * (2 ^ d : ℤ) * (S.card : ℤ) ^ 2 := by
    rw [← Finset.sum_mul, hsum_sq]; ring
  rw [hlhs, hrhs] at hlt
  have hA_Z : 2 * (A.card : ℤ) ≤ (2 ^ d : ℤ) := by exact_mod_cast hA
  have h1 : (0 : ℤ) ≤ ((2 ^ d : ℤ) - (S.card : ℤ)) := by
    have : (S.card : ℤ) < (2 ^ d : ℤ) := by exact_mod_cast hS_lt
    omega
  have h2 : (0 : ℤ) ≤ (S.card : ℤ) ^ 2 := sq_nonneg _
  have hge : ((2 ^ d : ℤ) - (S.card : ℤ)) * (2 ^ d : ℤ) * (S.card : ℤ) ^ 2 ≤
      2 * ((2 ^ d : ℤ) - (S.card : ℤ)) * (((2 ^ d : ℤ) - (A.card : ℤ)) * (S.card : ℤ) ^ 2) := by
    have hmid : (2 ^ d : ℤ) ≤ 2 * ((2 ^ d : ℤ) - (A.card : ℤ)) := by omega
    have hprod := mul_le_mul_of_nonneg_left hmid h1
    have hprod2 := mul_le_mul_of_nonneg_right hprod h2
    linarith
  omega

/-- Subadditivity of `finrank (range (A + B))` for linear maps. -/
lemma finrank_range_add_le {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K E] [FiniteDimensional K F]
    (A B : E →ₗ[K] F) :
    finrank K (LinearMap.range (A + B)) ≤
      finrank K (LinearMap.range A) + finrank K (LinearMap.range B) := by
  have hle : LinearMap.range (A + B) ≤ LinearMap.range A ⊔ LinearMap.range B := by
    rintro y ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have h1 : finrank K (LinearMap.range (A + B)) ≤ finrank K ↥(LinearMap.range A ⊔ LinearMap.range B) :=
    Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A) (LinearMap.range B)
  omega

/-- Majority-zero lemma: a linear functional over `𝔽₂` that is nonzero on strictly fewer than half
of a finite vector space must be identically zero. -/
lemma linear_eq_zero_of_two_mul_support_lt {K : Type*} [AddCommGroup K] [Module (ZMod 2) K]
    [Fintype K] (φ : K →ₗ[ZMod 2] ZMod 2) [DecidablePred (fun x : K => φ x ≠ 0)]
    (hlt : 2 * (Finset.univ.filter (fun x : K => φ x ≠ 0)).card < Fintype.card K) :
    φ = 0 := by
  by_contra hne
  have hsum := sum_z2Sign_linear_eq_zero φ hne
  have hwt := walshZ2_eq_card_sub_two_wt (fun x : K => φ x)
  have heq_filt : Finset.univ.filter (fun x : K => φ x = 1) =
      Finset.univ.filter (fun x : K => φ x ≠ 0) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (φ x) with h | h <;> simp [h]
  have hwt_eq : wtZ2 (fun x : K => φ x) = (Finset.univ.filter (fun x : K => φ x ≠ 0)).card := by
    simp [wtZ2, heq_filt]
  have hw0 : walshZ2 (fun x : K => φ x) = 0 := hsum
  rw [hw0, hwt_eq] at hwt
  omega

/-- Rank-4 contradiction helper: if `B = T h` pairs `(aStar, e₁) ↦ 1` and `(x, y) ↦ 1` while
`aStar` is orthogonal to `x, y`, then `finrank (range (T h)) ≥ 4`. -/
private lemma rank4_of_symp_pair_and_perp {d : ℕ}
    (T : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (halt23 : ∀ x y, T x y y = 0) (hsymm23 : ∀ x y z, T x y z = T x z y)
    (h aStar e₁ x y : Fin d → ZMod 2)
    (hTae1 : T h aStar e₁ = 1) (hTax : T h aStar x = 0) (hTay : T h aStar y = 0)
    (hTxy : T h x y = 1) :
    4 ≤ finrank (ZMod 2) (LinearMap.range (T h)) := by
  let x' : Fin d → ZMod 2 := x + (T h e₁ x) • aStar
  let y' : Fin d → ZMod 2 := y + (T h e₁ y) • aStar
  let v : Fin 4 → (Fin d → ZMod 2) := ![aStar, e₁, x', y']
  have hv01 : T h (v 0) (v 1) = 1 := hTae1
  have hv02 : T h (v 0) (v 2) = 0 := by
    change T h aStar (x + (T h e₁ x) • aStar) = 0
    rw [map_add, map_smul, hTax, halt23, smul_zero, add_zero]
  have hv03 : T h (v 0) (v 3) = 0 := by
    change T h aStar (y + (T h e₁ y) • aStar) = 0
    rw [map_add, map_smul, hTay, halt23, smul_zero, add_zero]
  have hv12 : T h (v 1) (v 2) = 0 := by
    change T h e₁ (x + (T h e₁ x) • aStar) = 0
    rw [map_add, map_smul, hsymm23 h e₁ aStar, hTae1, smul_eq_mul, mul_one, zmod2_add_self]
  have hv13 : T h (v 1) (v 3) = 0 := by
    change T h e₁ (y + (T h e₁ y) • aStar) = 0
    rw [map_add, map_smul, hsymm23 h e₁ aStar, hTae1, smul_eq_mul, mul_one, zmod2_add_self]
  have hv23 : T h (v 2) (v 3) = 1 := by
    change T h (x + (T h e₁ x) • aStar) (y + (T h e₁ y) • aStar) = 1
    rw [map_add (T h), map_smul (T h), LinearMap.add_apply, LinearMap.smul_apply,
      map_add, map_add, map_smul, map_smul, hTxy, hsymm23 h x aStar, hTax, hTay, halt23]
    simp
  let Ψ : (Fin 4 → ZMod 2) →ₗ[ZMod 2] LinearMap.range (T h) :=
    { toFun := fun c => ⟨T h (∑ i : Fin 4, c i • v i), ⟨∑ i : Fin 4, c i • v i, rfl⟩⟩
      map_add' := fun c₁ c₂ => by
        apply Subtype.ext; change T h _ = T h _ + T h _
        rw [← map_add]; congr 1; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, add_smul]
      map_smul' := fun s c => by
        apply Subtype.ext; change T h _ = s • T h _
        rw [← map_smul]; congr 1; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, smul_smul] }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hc0 : ∀ z, T h (∑ i : Fin 4, c i • v i) z = 0 := fun z =>
      LinearMap.congr_fun (congrArg Subtype.val hc) z
    have hexp : ∀ z, c 0 * T h (v 0) z + c 1 * T h (v 1) z +
        c 2 * T h (v 2) z + c 3 * T h (v 3) z = 0 := fun z => by
      have hz := hc0 z
      rw [map_sum, LinearMap.sum_apply, Fin.sum_univ_four] at hz
      simpa [map_smul, LinearMap.smul_apply, smul_eq_mul, add_assoc] using hz
    funext i; fin_cases i
    · have h0 := hexp (v 1)
      rw [hv01, halt23, hsymm23 h (v 2) (v 1), hv12, hsymm23 h (v 3) (v 1), hv13] at h0
      simpa using h0
    · have h0 := hexp (v 0)
      rw [halt23, hsymm23 h (v 1) (v 0), hv01, hsymm23 h (v 2) (v 0), hv02,
        hsymm23 h (v 3) (v 0), hv03] at h0
      simpa using h0
    · have h0 := hexp (v 3)
      rw [hv03, hv13, hv23, halt23] at h0; simpa using h0
    · have h0 := hexp (v 2)
      rw [hv02, hv12, halt23, hsymm23 h (v 3) (v 2), hv23] at h0; simpa using h0
  calc 4 = finrank (ZMod 2) (Fin 4 → ZMod 2) := (Module.finrank_fin_fun (ZMod 2)).symm
    _ = finrank (ZMod 2) (LinearMap.range Ψ) := (LinearMap.finrank_range_of_inj hΨ_inj).symm
    _ ≤ finrank (ZMod 2) (LinearMap.range (T h)) := Submodule.finrank_le _

/-- 8-case symmetry knockout: if a totally symmetric alternating trilinear form `T` on `H`
vanishes whenever `B h x = 0` and `B h y = 0` (for an alternating symmetric bilinear form `B` on `H`),
then `T` vanishes identically on `H`. -/
private lemma alternating_trilinear_eight_case_knockout {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    (T : H →ₗ[ZMod 2] H →ₗ[ZMod 2] H →ₗ[ZMod 2] ZMod 2)
    (halt12 : ∀ x y, T x x y = 0)
    (hsymm12 : ∀ x y z, T x y z = T y x z) (hsymm23 : ∀ x y z, T x y z = T x z y)
    (B : H →ₗ[ZMod 2] H →ₗ[ZMod 2] ZMod 2)
    (hB_symm : ∀ x y, B x y = B y x) (hB_alt : ∀ x, B x x = 0)
    (hKill : ∀ h x y : H, B h x = 0 → B h y = 0 → T h x y = 0) :
    ∀ h x y : H, T h x y = 0 := by
  intro h x y
  rcases zmod2_eq_zero_or_one (B h x) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (B h y) with h2 | h2 <;>
    rcases zmod2_eq_zero_or_one (B x y) with h3 | h3
  · exact hKill h x y h1 h2
  · exact hKill h x y h1 h2
  · rw [hsymm12]
    exact hKill x h y (by rw [hB_symm]; exact h1) h3
  · have h0 := hKill (h + x) x y
      (by rw [map_add, LinearMap.add_apply, h1, hB_alt, add_zero])
      (by rw [map_add, LinearMap.add_apply, h2, h3, zmod2_add_self])
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, halt12, add_zero] at h0
    exact h0
  · have h0 := hKill y h x (by rw [hB_symm]; exact h2) (by rw [hB_symm]; exact h3)
    rw [hsymm12 h x y, hsymm23 x h y, hsymm12 x y h, hsymm23 y x h]
    exact h0
  · have h0 := hKill (h + y) x y
      (by rw [map_add, LinearMap.add_apply, h1, hB_symm y x, h3, zmod2_add_self])
      (by rw [map_add, LinearMap.add_apply, h2, hB_alt, add_zero])
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hsymm23 y x y, halt12, add_zero] at h0
    exact h0
  · have h0 := hKill (x + y) h x
      (by rw [map_add, LinearMap.add_apply, hB_symm x h, h1, hB_symm y h, h2, zmod2_add_self])
      (by rw [map_add, LinearMap.add_apply, hB_alt, hB_symm y x, h3, add_zero])
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hsymm23 x h x, halt12, zero_add] at h0
    rw [hsymm12 h x y, hsymm23 x h y, hsymm12 x y h, hsymm23 y x h]
    exact h0
  · have h0 := hKill (h + x + y) h x
      (by rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        hB_alt, hB_symm x h, h1, hB_symm y h, h2, zero_add, zmod2_add_self])
      (by rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        h1, hB_alt, hB_symm y x, h3, add_zero, zmod2_add_self])
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.add_apply, halt12, zero_add, hsymm23 x h x, halt12, zero_add] at h0
    rw [hsymm12 h x y, hsymm23 x h y, hsymm12 x y h, hsymm23 y x h]
    exact h0

open scoped Classical in
/-- Majority-zero orthogonality killer on a hyperplane `H`: if `S ∩ H` has density `≥ 649/702`
and `ker B_H` has density `≤ 1/65536` inside `H`, and every `u ∈ (S ∩ H) \ ker B_H` kills `T u x y`
when `B_H u x = B_H u y = 0`, then EVERY `h ∈ H` with `B_H h x = B_H h y = 0` kills `T h x y`. -/
private lemma rm3_majority_kill_on_hyperplane {d : ℕ}
    (T : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (aStar : Fin d → ZMod 2)
    (H : Submodule (ZMod 2) (Fin d → ZMod 2))
    (S : Finset (Fin d → ZMod 2))
    (B_H : H →ₗ[ZMod 2] H →ₗ[ZMod 2] ZMod 2)
    (hB_H_def : ∀ h₁ h₂ : H, B_H h₁ h₂ = T aStar h₁.1 h₂.1)
    (hB_H_symm : ∀ h₁ h₂ : H, B_H h₁ h₂ = B_H h₂ h₁)
    (hSH_density : 649 * Fintype.card H ≤ 702 * (S.filter (fun x => x ∈ H)).card)
    (hker_BH_card : 65536 * Fintype.card (LinearMap.ker B_H) ≤ Fintype.card H)
    (hRank4 : ∀ h x y : H, h.1 ∈ S → h ∉ LinearMap.ker B_H →
      B_H h x = 0 → B_H h y = 0 → T h.1 x.1 y.1 = 0) :
    ∀ h x y : H, B_H h x = 0 → B_H h y = 0 → T h.1 x.1 y.1 = 0 := by
  intro h x y hBx hBy
  let SH := S.filter (fun u => u ∈ H)
  -- Single-level submodule of `Fin d → ZMod 2` (avoids nested-submodule typeclass overhead)!
  let Kxy : Submodule (ZMod 2) (Fin d → ZMod 2) :=
    H ⊓ LinearMap.ker (T aStar x.1) ⊓ LinearMap.ker (T aStar y.1)
  let πxy : H →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun u i => if i = 0 then B_H x u else B_H y u
      map_add' := fun u₁ u₂ => by funext i; simp only [Pi.add_apply, map_add]; split_ifs <;> rfl
      map_smul' := fun c u => by funext i; simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl }
  have hker_map : (LinearMap.ker πxy).map H.subtype = Kxy := by
    ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, Kxy, Submodule.mem_inf]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h1 : B_H x u = 0 := by simpa [πxy] using congrFun hu 0
      have h2 : B_H y u = 0 := by simpa [πxy] using congrFun hu 1
      rw [hB_H_def] at h1 h2
      exact ⟨⟨u.2, h1⟩, h2⟩
    · rintro ⟨⟨hvH, hvx⟩, hvy⟩
      refine ⟨⟨v, hvH⟩, ?_, rfl⟩
      funext i; fin_cases i
      · change B_H x ⟨v, hvH⟩ = 0; rw [hB_H_def]; exact hvx
      · change B_H y ⟨v, hvH⟩ = 0; rw [hB_H_def]; exact hvy
  have hKxy_card : Fintype.card H ≤ 4 * Fintype.card Kxy := by
    have hrn := LinearMap.finrank_range_add_finrank_ker πxy
    have hrg_le : finrank (ZMod 2) (LinearMap.range πxy) ≤ 2 := by
      have := Submodule.finrank_le (LinearMap.range πxy)
      rwa [Module.finrank_fin_fun] at this
    have hdim_eq : finrank (ZMod 2) Kxy = finrank (ZMod 2) (LinearMap.ker πxy) := by
      rw [← hker_map, Submodule.finrank_map_subtype_eq]
    rw [card_submodule_zmod2 H, card_submodule_zmod2 Kxy]
    calc 2 ^ finrank (ZMod 2) H
        ≤ 2 ^ (2 + finrank (ZMod 2) Kxy) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 4 * 2 ^ finrank (ZMod 2) Kxy := by rw [pow_add]; norm_num
  let φ : Kxy →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u => T u.1 x.1 y.1
      map_add' := fun u₁ u₂ => by change T (u₁.1 + u₂.1) x.1 y.1 = _; simp [map_add]
      map_smul' := fun c u => by change T (c • u.1) x.1 y.1 = _; simp [map_smul] }
  have hbad_le : (Finset.univ.filter (fun u : Kxy => φ u ≠ 0)).card ≤
      (Fintype.card H - SH.card) + Fintype.card (LinearMap.ker B_H) := by
    let Bad := Finset.univ.filter (fun u : Kxy => φ u ≠ 0)
    let Bad1 := Bad.filter (fun u => u.1 ∉ S)
    let Bad2 := Bad.filter (fun u => (⟨u.1, u.2.1.1⟩ : H) ∈ LinearMap.ker B_H)
    have hsub : Bad ⊆ Bad1 ∪ Bad2 := by
      intro u hu
      rw [Finset.mem_union]
      by_cases huS : u.1 ∈ S
      · right
        have hker : (⟨u.1, u.2.1.1⟩ : H) ∈ LinearMap.ker B_H := by
          by_contra hnk
          have hBxu : B_H ⟨u.1, u.2.1.1⟩ x = 0 := by rw [hB_H_symm, hB_H_def]; exact u.2.1.2
          have hByu : B_H ⟨u.1, u.2.1.1⟩ y = 0 := by rw [hB_H_symm, hB_H_def]; exact u.2.2
          exact (Finset.mem_filter.mp hu).2 (hRank4 ⟨u.1, u.2.1.1⟩ x y huS hnk hBxu hByu)
        exact Finset.mem_filter.mpr ⟨hu, hker⟩
      · left; exact Finset.mem_filter.mpr ⟨hu, huS⟩
    have hBad1_le : Bad1.card ≤ Fintype.card H - SH.card := by
      let H_not_S := (Finset.univ : Finset H).filter (fun u => u.1 ∉ S)
      have hinj : Bad1.card ≤ H_not_S.card :=
        Finset.card_le_card_of_injOn (fun u : Kxy => (⟨u.1, u.2.1.1⟩ : H))
          (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
          (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : H → Fin d → ZMod 2) h))
      have hSH_le : SH.card ≤ ((Finset.univ : Finset H).filter (fun u => u.1 ∈ S)).card :=
        Finset.card_le_card_of_injOn (fun v => if hv : v ∈ H then (⟨v, hv⟩ : H) else 0)
          (fun v hv => by
            rcases Finset.mem_filter.mp hv with ⟨hvS, hvH⟩
            simp [hvH, hvS])
          (fun v₁ hv₁ v₂ hv₂ heq => by
            have h1 : v₁ ∈ H := (Finset.mem_filter.mp hv₁).2
            have h2 : v₂ ∈ H := (Finset.mem_filter.mp hv₂).2
            simp only [h1, h2, ↓reduceDIte] at heq
            exact congrArg Subtype.val heq)
      have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset H))
        (p := fun u : H => u.1 ∈ S)
      rw [Finset.card_univ] at hsplit
      change ((Finset.univ : Finset H).filter (fun u => u.1 ∈ S)).card + H_not_S.card = Fintype.card H at hsplit
      omega
    have hBad2_le : Bad2.card ≤ Fintype.card (LinearMap.ker B_H) := by
      rw [Fintype.card_of_subtype (Finset.univ.filter (fun v : H => v ∈ LinearMap.ker B_H)) (by simp)]
      exact Finset.card_le_card_of_injOn (fun u : Kxy => (⟨u.1, u.2.1.1⟩ : H))
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : H → Fin d → ZMod 2) h))
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hBad1_le hBad2_le))
  have hlt : 2 * (Finset.univ.filter (fun u : Kxy => φ u ≠ 0)).card < Fintype.card Kxy := by
    have hH_pos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
    change 649 * Fintype.card H ≤ 702 * SH.card at hSH_density
    omega
  have hφ0 : φ = 0 := linear_eq_zero_of_two_mul_support_lt φ hlt
  have hh_mem : h.1 ∈ Kxy := by
    refine ⟨⟨h.2, ?_⟩, ?_⟩
    · change T aStar x.1 h.1 = 0; rw [← hB_H_def, hB_H_symm]; exact hBx
    · change T aStar y.1 h.1 = 0; rw [← hB_H_def, hB_H_symm]; exact hBy
  have h0 := LinearMap.congr_fun hφ0 ⟨h.1, hh_mem⟩
  rw [LinearMap.zero_apply] at h0
  exact h0

/-- Pullback of `IsDegLe 2` along a linear map `π : E₁ →ₗ E₂` restricted to `ker (L₂ ∘ π)`. -/
private lemma isDegLe_pullback_ker {E₁ E₂ : Type*} [AddCommGroup E₁] [Module (ZMod 2) E₁]
    [AddCommGroup E₂] [Module (ZMod 2) E₂]
    (π : E₁ →ₗ[ZMod 2] E₂) (f₁ : E₁ → ZMod 2) (f₂ : E₂ → ZMod 2)
    (hfac : ∀ x, f₁ x = f₂ (π x)) (L₂ : E₂ →ₗ[ZMod 2] ZMod 2)
    (hL₂ : IsDegLe 2 (fun y : LinearMap.ker L₂ => f₂ y.1)) :
    IsDegLe 2 (fun x : LinearMap.ker (L₂.comp π) => f₁ x.1) := by
  let π_ker : LinearMap.ker (L₂.comp π) →ₗ[ZMod 2] LinearMap.ker L₂ :=
    { toFun := fun x => ⟨π x.1, x.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add π _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul π _ _) }
  intro dirs x
  have h : (fun z : LinearMap.ker (L₂.comp π) => f₁ z.1) =
      fun z => (fun y : LinearMap.ker L₂ => f₂ y.1) (π_ker z) := by
    funext z; exact hfac z.1
  rw [h, f2DerivIter_comp_linear π_ker dirs (fun y : LinearMap.ker L₂ => f₂ y.1) x]
  exact hL₂ (fun i => π_ker (dirs i)) (π_ker x)

/-- **Core Quarter-Weight Dichotomy (Nondegenerate Trilinear Kernel Case `ker T = ⊥`):**
If `IsDegLe 3 f`, `4 * wtZ2 f ≤ 2 ^ d`, and the alternating trilinear form `T` of `f` has `ker T = ⊥`,
then either `f` drops to `IsDegLe 2` on a hyperplane `ker L`, or `polarForm f` has separable rank
`≤ 3150`. -/
lemma rm3_quarter_weight_dichotomy_ker_bot {d : ℕ} {f : (Fin d → ZMod 2) → ZMod 2}
    (hf : IsDegLe 3 f) (hwt : 4 * wtZ2 f ≤ 2 ^ d)
    (T : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hT_val : ∀ x y z, T x y z = f2Deriv x (f2Deriv y (f2Deriv z f)) 0)
    (hT_pf : ∀ a x y, T a x y = polarForm (f2Deriv a f) x y)
    (halt12 : ∀ x y, T x x y = 0) (halt23 : ∀ x y, T x y y = 0)
    (hsymm12 : ∀ x y z, T x y z = T y x z) (hsymm23 : ∀ x y z, T x y z = T x z y)
    (hker_bot : LinearMap.ker T = ⊥) :
    (∃ L : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      IsDegLe 2 (fun x : LinearMap.ker L => f x.1)) ∨
    (∃ (G H : Fin 3150 → (Fin d → ZMod 2) → ZMod 2),
      ∀ x y : Fin d → ZMod 2, polarForm f x y = ∑ k : Fin 3150, G k x * H k y) := by
  classical
  -- Split on whether all slice ranks are `≤ 14` (Branch 1) or some `a*` has slice rank `≥ 16` (Branch 2)!
  by_cases hbdd : ∀ a : Fin d → ZMod 2, finrank (ZMod 2) (LinearMap.range (T a)) ≤ 14
  · -- **BRANCH 1:** All slice ranks `≤ 14` ⇒ `d ≤ 15 * 105 = 1575` ⇒ `polarForm` rank `≤ 2d ≤ 3150`!
    right
    have hcodim := alternating_trilinear_bounded_slice_rank_codim_le T halt12 halt23 hbdd
    rw [Module.finrank_fin_fun, hker_bot, finrank_bot, Nat.sub_zero] at hcodim
    have hd_le : d ≤ 1575 := by omega
    obtain ⟨G0, H0, hGH0⟩ := deg3_polarForm_separable_rank_le_two_mul_dim hf
    let G : Fin 3150 → (Fin d → ZMod 2) → ZMod 2 := fun k x =>
      if h : k.1 < 2 * d then G0 ⟨k.1, h⟩ x else 0
    let H : Fin 3150 → (Fin d → ZMod 2) → ZMod 2 := fun k y =>
      if h : k.1 < 2 * d then H0 ⟨k.1, h⟩ y else 0
    refine ⟨G, H, fun x y => ?_⟩
    rw [hGH0 x y]
    symm
    calc ∑ k : Fin 3150, G k x * H k y
        = ∑ k ∈ Finset.univ.filter (fun k : Fin 3150 => k.1 < 2 * d), G k x * H k y := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp [G, hk]
      _ = ∑ j : Fin (2 * d), G0 j x * H0 j y := by
          refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
          · intro k hk; have hlt : k.1 < 2 * d := (Finset.mem_filter.mp hk).2; simp [G, H, hlt]
  · -- **BRANCH 2:** Some `a*` has slice rank `≥ 16` ⇒ Walsh + Parseval + 8-case knockout yields 1-cut!
    left
    push Not at hbdd
    obtain ⟨aStar, haStar_gt⟩ := hbdd
    have hrk_even : ∀ a : Fin d → ZMod 2, Even (finrank (ZMod 2) (LinearMap.range (T a))) := fun a =>
      even_finrank_range_alternating d (Module.finrank_fin_fun (ZMod 2)) (T a) (halt23 a)
    have haStar_ge16 : 16 ≤ finrank (ZMod 2) (LinearMap.range (T aStar)) := by
      rcases hrk_even aStar with ⟨t, ht⟩; omega
    have hd_ge16 : 16 ≤ d := by
      have hle : finrank (ZMod 2) (LinearMap.range (T aStar)) ≤ d := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (T aStar)
        rw [Module.finrank_fin_fun] at hrn; omega
      omega
    -- Subadditivity of slice ranks over `ZMod 2`
    have hrk_add : ∀ x y : Fin d → ZMod 2,
        finrank (ZMod 2) (LinearMap.range (T (x + y))) ≤
          finrank (ZMod 2) (LinearMap.range (T x)) + finrank (ZMod 2) (LinearMap.range (T y)) :=
      fun x y => by rw [map_add]; exact finrank_range_add_le (T x) (T y)
    have hrk_shift : ∀ w : Fin d → ZMod 2,
        finrank (ZMod 2) (LinearMap.range (T aStar)) ≤
          finrank (ZMod 2) (LinearMap.range (T (aStar + w))) + finrank (ZMod 2) (LinearMap.range (T w)) := by
      intro w
      have hxeq : aStar = (aStar + w) + w := by
        funext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
      conv_lhs => rw [hxeq]
      exact hrk_add (aStar + w) w
    have hrk_zero_iff : ∀ a : Fin d → ZMod 2,
        finrank (ZMod 2) (LinearMap.range (T a)) = 0 ↔ a = 0 := fun a => by
      constructor
      · intro h0
        have hrg : LinearMap.range (T a) = ⊥ := Submodule.finrank_eq_zero.mp h0
        have hTa : T a = 0 := LinearMap.range_eq_bot.mp hrg
        have hmem : a ∈ LinearMap.ker T := hTa
        rwa [hker_bot, Submodule.mem_bot] at hmem
      · rintro rfl; rw [map_zero, LinearMap.range_zero, finrank_bot]
    -- Define sets `A` (rank ≤ 4), `S` (rank = 2), `B4` (rank = 4) and their `a*`-translates!
    let A : Finset (Fin d → ZMod 2) :=
      Finset.univ.filter (fun w => finrank (ZMod 2) (LinearMap.range (T w)) ≤ 4)
    let S : Finset (Fin d → ZMod 2) :=
      Finset.univ.filter (fun w => finrank (ZMod 2) (LinearMap.range (T w)) = 2)
    let B4 : Finset (Fin d → ZMod 2) :=
      Finset.univ.filter (fun w => finrank (ZMod 2) (LinearMap.range (T w)) = 4)
    let A04 : Finset (Fin d → ZMod 2) := insert 0 B4
    let aA : Finset (Fin d → ZMod 2) := A.image (fun w => aStar + w)
    let aS : Finset (Fin d → ZMod 2) := S.image (fun w => aStar + w)
    let aA04 : Finset (Fin d → ZMod 2) := A04.image (fun w => aStar + w)
    have hshift_inj : Function.Injective (fun w : Fin d → ZMod 2 => aStar + w) := add_right_injective aStar
    have haA_card : aA.card = A.card := Finset.card_image_of_injective A hshift_inj
    have haS_card : aS.card = S.card := Finset.card_image_of_injective S hshift_inj
    have haA04_card : aA04.card = A04.card := Finset.card_image_of_injective A04 hshift_inj
    have h0_not_B4 : (0 : Fin d → ZMod 2) ∉ B4 := by
      simp only [B4, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [(hrk_zero_iff 0).mpr rfl]; omega
    have hA04_card : A04.card = B4.card + 1 := Finset.card_insert_of_notMem h0_not_B4
    have hA_card_split : A.card = 1 + S.card + B4.card := by
      have hdisj1 : Disjoint S B4 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have h0_not_SB : (0 : Fin d → ZMod 2) ∉ S ∪ B4 := by
        simp only [Finset.mem_union, S, B4, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [(hrk_zero_iff 0).mpr rfl]; omega
      have hA_eq : A = insert 0 (S ∪ B4) := by
        ext w; simp only [A, Finset.mem_insert, Finset.mem_union, S, B4, Finset.mem_filter,
          Finset.mem_univ, true_and]
        rcases hrk_even w with ⟨t, ht⟩
        constructor
        · intro hle
          have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
          rcases this with rfl | rfl | rfl
          · left; exact (hrk_zero_iff w).mp (by omega)
          · right; left; omega
          · right; right; omega
        · rintro (rfl | h2 | h4)
          · rw [(hrk_zero_iff 0).mpr rfl]; omega
          · omega
          · omega
      rw [hA_eq, Finset.card_insert_of_notMem h0_not_SB, Finset.card_union_of_disjoint hdisj1]
      omega
    have hA_disj_aA : Disjoint A aA := by
      refine Finset.disjoint_left.mpr fun a ha ha' => ?_
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rcases Finset.mem_image.mp ha' with ⟨w, hw, rfl⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hsh := hrk_shift w
      omega
    have h2A_le : 2 * A.card ≤ 2 ^ d := by
      have hunion : (A ∪ aA).card ≤ (Finset.univ : Finset (Fin d → ZMod 2)).card :=
        Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hA_disj_aA, haA_card, Finset.card_univ, card_fin_fun_zmod2] at hunion
      omega
    -- Pointwise Walsh bound for `128 * walshZ2 (f2Deriv a f)`!
    have hpt_walsh : ∀ a : Fin d → ZMod 2,
        128 * walshZ2 (f2Deriv a f) ≤ (2 ^ d : ℤ) * (16
          + (if a = 0 then (112 : ℤ) else 0)
          + (if a ∈ S then (48 : ℤ) else 0)
          + (if a ∈ B4 then (16 : ℤ) else 0)
          - (if a ∈ aS then (15 : ℤ) else 0)
          - (if a ∈ aA04 then (14 : ℤ) else 0)) := by
      intro a
      have hB_a : ∀ x y, T a x y = polarForm (f2Deriv a f) x y := hT_pf a
      have hnot_aA_of_A : a ∈ A → a ∉ aS ∧ a ∉ aA04 := fun ha => by
        have hna : a ∉ aA := Finset.disjoint_left.mp hA_disj_aA ha
        refine ⟨fun h => hna ?_, fun h => hna ?_⟩
        · rcases Finset.mem_image.mp h with ⟨w, hw, rfl⟩
          exact Finset.mem_image_of_mem _ (by simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; omega)
        · rcases Finset.mem_image.mp h with ⟨w, hw, rfl⟩
          refine Finset.mem_image_of_mem _ ?_
          simp only [A04, Finset.mem_insert, B4, A, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          rcases hw with rfl | h4
          · rw [(hrk_zero_iff 0).mpr rfl]; omega
          · omega
      by_cases ha0 : a = 0
      · subst ha0
        have haA : (0 : Fin d → ZMod 2) ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(hrk_zero_iff 0).mpr rfl]; omega
        obtain ⟨hn1, hn2⟩ := hnot_aA_of_A haA
        have h0_not_S : (0 : Fin d → ZMod 2) ∉ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(hrk_zero_iff 0).mpr rfl]; omega
        simp only [↓reduceIte, h0_not_S, h0_not_B4, hn1, hn2]
        have hw0 : walshZ2 (f2Deriv 0 f) = (2 ^ d : ℤ) := by
          have : ∀ x, f2Deriv 0 f x = 0 := fun x => by simp [f2Deriv, zmod2_add_self]
          simp [walshZ2, this, z2Sign_zero]
        rw [hw0]; linarith
      · by_cases haS : a ∈ S
        · have haA : a ∈ A := by
            simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and] at haS ⊢; omega
          obtain ⟨hn1, hn2⟩ := hnot_aA_of_A haA
          have hnB4 : a ∉ B4 := by
            simp only [S, B4, Finset.mem_filter, Finset.mem_univ, true_and] at haS ⊢; omega
          simp only [ha0, haS, hnB4, hn1, hn2, ↓reduceIte]
          have hbd := walshZ2_deg2_bound_of_rank_ge (k := 1) (T a) hB_a (by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at haS; omega)
          norm_num at hbd; linarith
        · by_cases haB4 : a ∈ B4
          · have haA : a ∈ A := by
              simp only [A, B4, Finset.mem_filter, Finset.mem_univ, true_and] at haB4 ⊢; omega
            obtain ⟨hn1, hn2⟩ := hnot_aA_of_A haA
            simp only [ha0, haS, haB4, hn1, hn2, ↓reduceIte]
            have hbd := walshZ2_deg2_bound_of_rank_ge (k := 2) (T a) hB_a (by
              simp only [B4, Finset.mem_filter, Finset.mem_univ, true_and] at haB4; omega)
            norm_num at hbd; linarith
          · by_cases haaS : a ∈ aS
            · have hnaA04 : a ∉ aA04 := by
                intro hmem
                rcases Finset.mem_image.mp haaS with ⟨w₁, hw₁, heq1⟩
                rcases Finset.mem_image.mp hmem with ⟨w₂, hw₂, heq2⟩
                have hw_eq : w₁ = w₂ := hshift_inj (heq1.trans heq2.symm)
                subst hw_eq
                simp only [S, A04, Finset.mem_insert, B4, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
                rcases hw₂ with rfl | h4
                · rw [(hrk_zero_iff 0).mpr rfl] at hw₁; omega
                · omega
              simp only [ha0, haS, haB4, haaS, hnaA04, ↓reduceIte]
              rcases Finset.mem_image.mp haaS with ⟨w, hw, rfl⟩
              have hsh := hrk_shift w
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
              have hbd := walshZ2_deg2_bound_of_rank_ge (k := 7) (T (aStar + w)) hB_a (by omega)
              norm_num at hbd; linarith
            · by_cases haa04 : a ∈ aA04
              · simp only [ha0, haS, haB4, haaS, haa04, ↓reduceIte]
                rcases Finset.mem_image.mp haa04 with ⟨w, hw, rfl⟩
                have hsh := hrk_shift w
                have hw_le4 : finrank (ZMod 2) (LinearMap.range (T w)) ≤ 4 := by
                  simp only [A04, Finset.mem_insert, B4, Finset.mem_filter, Finset.mem_univ, true_and] at hw
                  rcases hw with rfl | h4
                  · rw [(hrk_zero_iff 0).mpr rfl]; omega
                  · omega
                have hbd := walshZ2_deg2_bound_of_rank_ge (k := 6) (T (aStar + w)) hB_a (by omega)
                norm_num at hbd; linarith
              · simp only [ha0, haS, haB4, haaS, haa04, ↓reduceIte]
                have hge6 : 2 * 3 ≤ finrank (ZMod 2) (LinearMap.range (T a)) := by
                  rcases hrk_even a with ⟨t, ht⟩
                  have hne0 : finrank (ZMod 2) (LinearMap.range (T a)) ≠ 0 :=
                    fun h => ha0 ((hrk_zero_iff a).mp h)
                  have hne2 : finrank (ZMod 2) (LinearMap.range (T a)) ≠ 2 := by
                    simpa [S] using haS
                  have hne4 : finrank (ZMod 2) (LinearMap.range (T a)) ≠ 4 := by
                    simpa [B4] using haB4
                  omega
                have hbd := walshZ2_deg2_bound_of_rank_ge (k := 3) (T a) hB_a hge6
                norm_num at hbd; linarith
    -- Sum the pointwise Walsh bound over all `a` to get `25 * 2^d ≤ 52 * S.card`!
    have hS_lower : 25 * 2 ^ d ≤ 52 * S.card := by
      have hsum_le := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hpt_walsh a
      rw [← Finset.mul_sum, ← walshZ2_sq_eq_sum_deriv, ← Finset.mul_sum] at hsum_le
      have hrhs_eval : ∑ a : Fin d → ZMod 2, ((16 : ℤ)
            + (if a = 0 then (112 : ℤ) else 0)
            + (if a ∈ S then (48 : ℤ) else 0)
            + (if a ∈ B4 then (16 : ℤ) else 0)
            - (if a ∈ aS then (15 : ℤ) else 0)
            - (if a ∈ aA04 then (14 : ℤ) else 0))
          = 16 * (2 ^ d : ℤ) + 112 + 48 * (S.card : ℤ) + 16 * (B4.card : ℤ)
            - 15 * (aS.card : ℤ) - 14 * (aA04.card : ℤ) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, card_fin_fun_zmod2, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter]
        push_cast; ring
      rw [hrhs_eval, haS_card, haA04_card, hA04_card] at hsum_le
      push_cast at hsum_le
      have hwt_sq : 32 * ((2 ^ d : ℤ) * (2 ^ d : ℤ)) ≤ 128 * (walshZ2 f) ^ 2 := by
        have hw := walshZ2_eq_card_sub_two_wt f
        rw [card_fin_fun_zmod2] at hw
        push_cast at hw
        have hwtZ : 4 * (wtZ2 f : ℤ) ≤ (2 ^ d : ℤ) := by exact_mod_cast hwt
        have h2w : (2 ^ d : ℤ) ≤ 2 * walshZ2 f := by omega
        nlinarith
      have h2d_pos : (0 : ℤ) < (2 ^ d : ℤ) := by positivity
      have h15 : 15 * (2 ^ d : ℤ) ≤ 96 + 31 * (S.card : ℤ) := by
        have h2AZ : 2 * (A.card : ℤ) ≤ (2 ^ d : ℤ) := by exact_mod_cast h2A_le
        have hAspl : (A.card : ℤ) = 1 + (S.card : ℤ) + (B4.card : ℤ) := by exact_mod_cast hA_card_split
        have hcomb : 32 * (2 ^ d : ℤ) ≤ 16 * (2 ^ d : ℤ) + 112 + 48 * (S.card : ℤ) +
            16 * (B4.card : ℤ) - 15 * (S.card : ℤ) - 14 * ((B4.card : ℤ) + 1) := by
          nlinarith
        omega
      have h2d_ge : (65536 : ℤ) ≤ (2 ^ d : ℤ) := by
        have : 2 ^ 16 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd_ge16
        exact_mod_cast this
      have h25Z : 25 * (2 ^ d : ℤ) ≤ 52 * (S.card : ℤ) := by omega
      exact_mod_cast h25Z
    -- Apply Walsh–Parseval convolution pigeonhole to `S + S ⊆ A`!
    have hSS_sub_A : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ A := by
      intro x hx y hy
      simp only [S, A, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
      have h := hrk_add x y; omega
    have hS_pos : 0 < S.card := by
      have : 0 < 2 ^ d := by positivity
      omega
    have hS_lt : S.card < 2 ^ d := by omega
    obtain ⟨u₀, hu₀_ne, hu₀_bias⟩ :=
      walsh1_conv_exists_large_character S A hSS_sub_A h2A_le hS_pos hS_lt
    -- Deduce `25 * 2^d ≤ 54 * walsh1 A u₀`!
    have h54_bias : 25 * (2 ^ d : ℤ) ≤ 54 * walsh1 A u₀ := by
      have hS_loZ : 25 * (2 ^ d : ℤ) ≤ 52 * (S.card : ℤ) := by exact_mod_cast hS_lower
      have hdiff_pos : (0 : ℤ) < (2 ^ d : ℤ) - (S.card : ℤ) := by
        have hltZ : (S.card : ℤ) < (2 ^ d : ℤ) := by exact_mod_cast hS_lt
        omega
      have h2d_pos : (0 : ℤ) < (2 ^ d : ℤ) := by positivity
      nlinarith
    -- Define hyperplane `H = ker L_E` where `L_E x = dotProduct u₀ x`!
    let L_E : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => dotProduct u₀ x
        map_add' := fun x y => dotProduct_add u₀ x y
        map_smul' := fun c x => by simp [dotProduct_smul] }
    have hL_E_ne : L_E ≠ 0 := by
      intro h0
      apply hu₀_ne; funext i
      have hi : L_E (Pi.single i 1) = 0 := LinearMap.congr_fun h0 (Pi.single i 1)
      simpa [L_E, dotProduct, Pi.single_apply] using hi
    let H : Submodule (ZMod 2) (Fin d → ZMod 2) := LinearMap.ker L_E
    have hH_dim : finrank (ZMod 2) H + 1 = d := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L_E
      rw [Module.finrank_fin_fun] at hrn
      have hrg1 : finrank (ZMod 2) (LinearMap.range L_E) = 1 := by
        have hne_bot : LinearMap.range L_E ≠ ⊥ := fun h => hL_E_ne (LinearMap.range_eq_bot.mp h)
        have hle : finrank (ZMod 2) (LinearMap.range L_E) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range L_E)
          rwa [Module.finrank_self] at this
        have hne0 : finrank (ZMod 2) (LinearMap.range L_E) ≠ 0 := fun h =>
          hne_bot (Submodule.finrank_eq_zero.mp h)
        omega
      change finrank (ZMod 2) (LinearMap.range L_E) + finrank (ZMod 2) H = d at hrn
      omega
    have hH_card : 2 * Fintype.card H = 2 ^ d := by
      rw [card_submodule_zmod2 H]
      calc 2 * 2 ^ finrank (ZMod 2) H = 2 ^ (finrank (ZMod 2) H + 1) := by rw [pow_succ, mul_comm]
        _ = 2 ^ d := by rw [hH_dim]
    -- Bound `|S ∩ H|` from below: `649 * |H| ≤ 702 * |S ∩ H|`!
    let SH : Finset (Fin d → ZMod 2) := S.filter (fun x => x ∈ H)
    have hSH_density : 649 * Fintype.card H ≤ 702 * SH.card := by
      let A_in := A.filter (fun x => x ∈ H)
      let A_out := A.filter (fun x => x ∉ H)
      have hA_walsh : walsh1 A u₀ = (A_in.card : ℤ) - (A_out.card : ℤ) := by
        unfold walsh1
        have hpt : ∀ x : Fin d → ZMod 2,
            z2Sign (dotProduct u₀ x) = (if x ∈ H then (1 : ℤ) else 0) - (if x ∉ H then (1 : ℤ) else 0) := by
          intro x
          by_cases hx : x ∈ H
          · have h0 : dotProduct u₀ x = 0 := hx
            simp [hx, h0, z2Sign_zero]
          · have h1 : dotProduct u₀ x = 1 := by
              rcases zmod2_eq_zero_or_one (dotProduct u₀ x) with h0 | h1
              · exact absurd h0 hx
              · exact h1
            simp [hx, h1, z2Sign_one]
        calc ∑ x ∈ A, z2Sign (dotProduct u₀ x)
            = ∑ x ∈ A, ((if x ∈ H then (1 : ℤ) else 0) - (if x ∉ H then (1 : ℤ) else 0)) :=
              Finset.sum_congr rfl fun x _ => hpt x
          _ = (∑ x ∈ A, if x ∈ H then (1 : ℤ) else 0) - (∑ x ∈ A, if x ∉ H then (1 : ℤ) else 0) :=
              Finset.sum_sub_distrib _ _
          _ = (A_in.card : ℤ) - (A_out.card : ℤ) := by
              rw [Finset.sum_boole, Finset.sum_boole]
      have hA_split : A_in.card + A_out.card = A.card := Finset.card_filter_add_card_filter_not _
      have h54_out : 54 * A_out.card ≤ 2 ^ d := by
        have h2out : 2 * (A_out.card : ℤ) = (A.card : ℤ) - walsh1 A u₀ := by omega
        have h2AZ : 2 * (A.card : ℤ) ≤ (2 ^ d : ℤ) := by exact_mod_cast h2A_le
        have : 54 * (A_out.card : ℤ) ≤ (2 ^ d : ℤ) := by omega
        exact_mod_cast this
      let S_out := S.filter (fun x => x ∉ H)
      have hS_out_le : S_out.card ≤ A_out.card := by
        refine Finset.card_le_card fun x hx => ?_
        simp only [S_out, A_out, S, A, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨by omega, hx.2⟩
      have hS_split : SH.card + S_out.card = S.card := Finset.card_filter_add_card_filter_not _
      omega
    -- Show `aStar ∉ H`!
    have haStar_notH : aStar ∉ H := by
      intro haH
      let aSH : Finset (Fin d → ZMod 2) := SH.image (fun s => aStar + s)
      have haSH_card : aSH.card = SH.card := Finset.card_image_of_injective SH hshift_inj
      have hdisj : Disjoint SH aSH := by
        refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
        simp only [SH, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
        rcases Finset.mem_image.mp hx2 with ⟨s, hs, rfl⟩
        simp only [SH, S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hsh := hrk_shift s; omega
      have hsub_H : ∀ x ∈ SH ∪ aSH, x ∈ H := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact (Finset.mem_filter.mp hx1).2
        · rcases Finset.mem_image.mp hx2 with ⟨s, hs, rfl⟩
          exact H.add_mem haH (Finset.mem_filter.mp hs).2
      have hcard_le : (SH ∪ aSH).card ≤ Fintype.card H := by
        rw [Fintype.card_of_subtype (Finset.univ.filter (fun x : Fin d → ZMod 2 => x ∈ H)) (by simp)]
        exact Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub_H x hx⟩
      rw [Finset.card_union_of_disjoint hdisj, haSH_card] at hcard_le
      have hH_pos : 0 < Fintype.card H := by omega
      omega
    -- Restrict `T aStar` to `H`: `B_H : H →ₗ H →ₗ ZMod 2` has `2^16 * |ker B_H| ≤ |H|`!
    let B_H : H →ₗ[ZMod 2] H →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun h => (T aStar h.1).comp H.subtype
        map_add' := fun h₁ h₂ => by ext h₃; change T aStar (h₁.1 + h₂.1) h₃.1 = _; simp [map_add]
        map_smul' := fun c h₁ => by ext h₃; change T aStar (c • h₁.1) h₃.1 = _; simp [map_smul] }
    have hB_H_symm : ∀ h₁ h₂ : H, B_H h₁ h₂ = B_H h₂ h₁ := fun h₁ h₂ => hsymm23 aStar h₁.1 h₂.1
    have hB_H_alt : ∀ h : H, B_H h h = 0 := fun h => halt23 aStar h.1
    have hker_BH_card : 65536 * Fintype.card (LinearMap.ker B_H) ≤ Fintype.card H := by
      have hmap_le : (LinearMap.ker B_H).map H.subtype ≤ LinearMap.ker (T aStar) := by
        rintro x ⟨h, hh, rfl⟩
        change T aStar h.1 = 0
        refine LinearMap.ext fun y => ?_
        have hLa : L_E aStar = 1 := by
          rcases zmod2_eq_zero_or_one (L_E aStar) with h0 | h1
          · exact absurd h0 haStar_notH
          · exact h1
        let yH : Fin d → ZMod 2 := y + L_E y • aStar
        have hyH_mem : yH ∈ H := by
          change L_E (y + L_E y • aStar) = 0
          rw [map_add, map_smul, hLa, smul_eq_mul, mul_one, zmod2_add_self]
        have hy_eq : y = yH + L_E y • aStar := by
          dsimp only [yH]; funext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
        change T aStar h.1 y = 0
        rw [hy_eq, map_add, map_smul, smul_eq_mul]
        have h1 : T aStar h.1 yH = 0 := LinearMap.congr_fun hh ⟨yH, hyH_mem⟩
        have h2 : T aStar h.1 aStar = 0 := by rw [hsymm23, halt12]
        rw [h1, h2, mul_zero, add_zero]
      have haStar_ker : aStar ∈ LinearMap.ker (T aStar) := by
        change T aStar aStar = 0; exact LinearMap.ext fun y => halt12 aStar y
      have haStar_not_map : aStar ∉ (LinearMap.ker B_H).map H.subtype := by
        rintro ⟨h, _, heq⟩; exact haStar_notH (heq ▸ h.2)
      have hsup_le : (LinearMap.ker B_H).map H.subtype ⊔ Submodule.span (ZMod 2) {aStar} ≤
          LinearMap.ker (T aStar) :=
        sup_le hmap_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr haStar_ker))
      have hinf_bot : (LinearMap.ker B_H).map H.subtype ⊓ Submodule.span (ZMod 2) {aStar} = ⊥ := by
        rw [eq_bot_iff]; rintro x ⟨hx1, hx2⟩
        change x ∈ Submodule.span (ZMod 2) {aStar} at hx2
        rw [Submodule.mem_span_singleton] at hx2; rcases hx2 with ⟨c, rfl⟩
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp
        · simp only [one_smul] at hx1; exact absurd hx1 haStar_not_map
      have haStar_ne0 : aStar ≠ 0 := fun h0 => haStar_notH (h0 ▸ H.zero_mem)
      have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq
        ((LinearMap.ker B_H).map H.subtype) (Submodule.span (ZMod 2) {aStar})
      rw [hinf_bot, finrank_bot, add_zero, Submodule.finrank_map_subtype_eq,
        finrank_span_singleton haStar_ne0] at hdim_sup
      have hker_le_ker : finrank (ZMod 2) (LinearMap.ker B_H) + 1 ≤
          finrank (ZMod 2) (LinearMap.ker (T aStar)) := by
        have := Submodule.finrank_mono hsup_le; omega
      have hrn := LinearMap.finrank_range_add_finrank_ker (T aStar)
      rw [Module.finrank_fin_fun] at hrn
      have hdim_le : 16 + finrank (ZMod 2) (LinearMap.ker B_H) ≤ finrank (ZMod 2) H := by omega
      rw [card_submodule_zmod2 (LinearMap.ker B_H), card_submodule_zmod2 H]
      calc 65536 * 2 ^ finrank (ZMod 2) (LinearMap.ker B_H)
          = 2 ^ (16 + finrank (ZMod 2) (LinearMap.ker B_H)) := by rw [pow_add]; norm_num
        _ ≤ 2 ^ finrank (ZMod 2) H := Nat.pow_le_pow_right (by norm_num) hdim_le
    -- Apply `rank4_of_symp_pair_and_perp`!
    have hRank4 : ∀ h x y : H, h.1 ∈ S → h ∉ LinearMap.ker B_H →
        B_H h x = 0 → B_H h y = 0 → T h.1 x.1 y.1 = 0 := by
      intro h x y hhS hhNotKer hBx hBy
      by_contra hne
      have hTxy : T h.1 x.1 y.1 = 1 := by
        rcases zmod2_eq_zero_or_one (T h.1 x.1 y.1) with h0 | h1
        · exact absurd h0 hne
        · exact h1
      have hex_e1 : ∃ e₁ : H, B_H h e₁ = 1 := by
        by_contra hnone; push Not at hnone
        apply hhNotKer; exact LinearMap.ext fun e₁ => by
          rcases zmod2_eq_zero_or_one (B_H h e₁) with h0 | h1
          · exact h0
          · exact absurd h1 (hnone e₁)
      obtain ⟨e₁, he₁⟩ := hex_e1
      have hrk4 := rank4_of_symp_pair_and_perp T halt23 hsymm23 h.1 aStar e₁.1 x.1 y.1
        (by rw [hsymm12]; exact he₁) (by rw [hsymm12]; exact hBx) (by rw [hsymm12]; exact hBy) hTxy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hhS
      omega
    -- **Majority-Zero Step:** Apply `rm3_majority_kill_on_hyperplane`!
    have hKill : ∀ h x y : H, B_H h x = 0 → B_H h y = 0 → T h.1 x.1 y.1 = 0 :=
      rm3_majority_kill_on_hyperplane T aStar H S B_H (fun _ _ => rfl) hB_H_symm hSH_density hker_BH_card hRank4
    -- Apply `alternating_trilinear_eight_case_knockout` on `H`!
    let T_H : H →ₗ[ZMod 2] H →ₗ[ZMod 2] H →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun u =>
          { toFun := fun v => (T u.1 v.1).comp H.subtype
            map_add' := fun _ _ => LinearMap.ext fun _ => by change T _ (_ + _) _ = _; simp [map_add]
            map_smul' := fun _ _ => LinearMap.ext fun _ => by change T _ (_ • _) _ = _; simp [map_smul] }
        map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by
          change T (_ + _) _ _ = _; simp [map_add]
        map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by
          change T (_ • _) _ _ = _; simp [map_smul] }
    have hT_zero_H : ∀ h x y : H, T h.1 x.1 y.1 = 0 :=
      alternating_trilinear_eight_case_knockout T_H
        (fun x y => halt12 x.1 y.1) (fun x y z => hsymm12 x.1 y.1 z.1) (fun x y z => hsymm23 x.1 y.1 z.1)
        B_H hB_H_symm hB_H_alt hKill
    -- Conclude `IsDegLe 2 (fun v : H => f v.1)`!
    refine ⟨L_E, fun v x => ?_⟩
    have hcomp := f2DerivIter_comp_linear H.subtype v f x
    change f2DerivIter v (fun u : H => f (H.subtype u)) x = 0
    rw [hcomp]
    -- `f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f))` is `IsDegLe 0`, hence constant!
    have hdeg0 : IsDegLe 0 (f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f))) :=
      isDegLe_deriv (isDegLe_deriv (isDegLe_deriv hf (v 2).1) (v 1).1) (v 0).1
    have hconst : ∀ z, f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f)) z =
        f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f)) 0 := fun z => by
      have hz := hdeg0 ![z] 0
      change f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f)) (0 + z) +
          f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f)) 0 = 0 at hz
      rw [zero_add] at hz
      calc f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f)) z
          = (f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f)) z +
              f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f)) 0) +
              f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f)) 0 := by
            rw [add_assoc, zmod2_add_self, add_zero]
        _ = f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f)) 0 := by rw [hz, zero_add]
    change f2Deriv (v 0).1 (f2Deriv (v 1).1 (f2Deriv (v 2).1 f)) x.1 = 0
    rw [hconst x.1, ← hT_val (v 0).1 (v 1).1 (v 2).1]
    exact hT_zero_H (v 0) (v 1) (v 2)

/-- Case 2a of `rm3_quarter_weight_dichotomy`: a direction `a` has nonzero affine derivative `f2Deriv a f`. -/
private lemma rm3_quarter_weight_case_nonper {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2}
    (hf : IsDegLe 3 f) (hwt : 4 * wtZ2 f ≤ 2 ^ N)
    (a : Fin N → ZMod 2) (hpf0 : ∀ x y, polarForm (f2Deriv a f) x y = 0)
    (hda_ne : f2Deriv a f ≠ 0) :
    ∃ L : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      IsDegLe 2 (fun x : LinearMap.ker L => f x.1) := by
  classical
  obtain ⟨L, c, haff⟩ := (polarForm_eq_zero_iff_affine (f2Deriv a f)).mp hpf0
  have hLa : L a = 0 := by
    have hself : f2Deriv a (f2Deriv a f) 0 = 0 := congrFun (f2Deriv_self a f) 0
    change f2Deriv a f (0 + a) + f2Deriv a f 0 = 0 at hself
    rw [zero_add, haff a, haff 0, map_zero, zero_add] at hself
    calc L a = (L a + c) + c := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = 0 := hself
  by_cases hL0 : L = 0
  · exfalso
    have hc1 : c = 1 := by
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · exfalso; apply hda_ne; funext x; rw [haff x, hL0]; simp
      · rfl
    have hflip : ∀ x, f (x + a) = f x + 1 := fun x => by
      have h := haff x
      rw [hL0, LinearMap.zero_apply, zero_add, hc1] at h
      unfold f2Deriv at h
      calc f (x + a) = (f (x + a) + f x) + f x := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = 1 + f x := by rw [h]
        _ = f x + 1 := add_comm _ _
    let S1 := Finset.univ.filter (fun x : Fin N → ZMod 2 => f x = 1)
    let S0 := Finset.univ.filter (fun x : Fin N → ZMod 2 => f x ≠ 1)
    have hcard_eq : S1.card = S0.card := by
      refine Finset.card_bij (fun x _ => x + a) ?_ ?_ ?_
      · intro x hx
        simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [hflip x, hx, zmod2_add_self]; decide
      · intro x₁ _ x₂ _ h; exact add_right_cancel h
      · intro y hy
        refine ⟨y + a, ?_, by funext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]⟩
        simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rcases zmod2_eq_zero_or_one (f y) with h0 | h1
        · rw [hflip y, h0, zero_add]
        · exact absurd h1 hy
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun x : Fin N → ZMod 2 => f x = 1)
    rw [Finset.card_univ, card_fin_fun_zmod2] at htot
    change S1.card + S0.card = 2 ^ N at htot
    have h2N_pos : 0 < 2 ^ N := by positivity
    change 4 * S1.card ≤ 2 ^ N at hwt
    omega
  · have hex_v : ∃ v : Fin N → ZMod 2, L v = 1 := by
      by_contra hnone; push Not at hnone
      apply hL0; exact LinearMap.ext fun x => by
        rcases zmod2_eq_zero_or_one (L x) with h0 | h1
        · exact h0
        · exact absurd h1 (hnone x)
    obtain ⟨v, hv⟩ := hex_v
    let C1 := Finset.univ.filter (fun x : Fin N → ZMod 2 => L x + c = 1)
    let C0 := Finset.univ.filter (fun x : Fin N → ZMod 2 => L x + c ≠ 1)
    have hC_eq : C1.card = C0.card := by
      refine Finset.card_bij (fun x _ => x + v) ?_ ?_ ?_
      · intro x hx
        simp only [C1, C0, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [map_add, hv, add_right_comm, hx, zmod2_add_self]; decide
      · intro x₁ _ x₂ _ h; exact add_right_cancel h
      · intro y hy
        refine ⟨y + v, ?_, by funext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]⟩
        simp only [C1, C0, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rcases zmod2_eq_zero_or_one (L y + c) with h0 | h1
        · rw [map_add, hv, add_right_comm, h0, zero_add]
        · exact absurd h1 hy
    have hC_tot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun x : Fin N → ZMod 2 => L x + c = 1)
    rw [Finset.card_univ, card_fin_fun_zmod2] at hC_tot
    change C1.card + C0.card = 2 ^ N at hC_tot
    let C1_1 := C1.filter (fun x => f x = 1)
    let C1_0 := C1.filter (fun x => f x ≠ 1)
    have hC1_eq : C1_1.card = C1_0.card := by
      refine Finset.card_bij (fun x _ => x + a) ?_ ?_ ?_
      · intro x hx
        simp only [C1_1, C1_0, C1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have hLx : L (x + a) + c = 1 := by rw [map_add, hLa, add_zero]; exact hx.1
        have hfx : f (x + a) = 0 := by
          have hd := haff x; rw [hx.1] at hd; unfold f2Deriv at hd
          rw [hx.2] at hd
          rcases zmod2_eq_zero_or_one (f (x + a)) with h0 | h1
          · exact h0
          · rw [h1, zmod2_add_self] at hd; exact absurd hd (by decide)
        exact ⟨hLx, by rw [hfx]; decide⟩
      · intro x₁ _ x₂ _ h; exact add_right_cancel h
      · intro y hy
        refine ⟨y + a, ?_, by funext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]⟩
        simp only [C1_1, C1_0, C1, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have hLy : L (y + a) + c = 1 := by rw [map_add, hLa, add_zero]; exact hy.1
        have hfy0 : f y = 0 := by
          rcases zmod2_eq_zero_or_one (f y) with h0 | h1
          · exact h0
          · exact absurd h1 hy.2
        have hfya : f (y + a) = 1 := by
          have hd := haff y; rw [hy.1] at hd; unfold f2Deriv at hd
          rw [hfy0, add_zero] at hd; exact hd
        exact ⟨hLy, hfya⟩
    have hC1_tot := Finset.card_filter_add_card_filter_not (s := C1) (p := fun x => f x = 1)
    change C1_1.card + C1_0.card = C1.card at hC1_tot
    let C0_1 := C0.filter (fun x => f x = 1)
    have hwt_split : C1_1.card + C0_1.card = wtZ2 f := by
      have hdisj : Disjoint C1_1 C0_1 := Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [C1_1, C0_1, C1, C0, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h2.1 h1.1
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext x
      simp only [Finset.mem_union, C1_1, C0_1, C1, C0, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hC0_empty : C0_1.card = 0 := by omega
    have hf_zero_C0 : ∀ x, L x + c = 0 → f x = 0 := by
      intro x hx
      by_contra hne
      have hfx1 : f x = 1 := by
        rcases zmod2_eq_zero_or_one (f x) with h0 | h1
        · exact absurd h0 hne
        · exact h1
      have hmem : x ∈ C0_1 := by
        simp only [C0_1, C0, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [hx]; decide, hfx1⟩
      have hpos : 0 < C0_1.card := Finset.card_pos.mpr ⟨x, hmem⟩
      omega
    refine ⟨L, ?_⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · have hf0 : (fun x : LinearMap.ker L => f x.1) = fun _ => 0 := by
        funext x; exact hf_zero_C0 x.1 (by rw [x.2, add_zero])
      rw [hf0]; exact isDegLe_const 2 0
    · have hf_eq : (fun x : LinearMap.ker L => f x.1) = fun x => f2Deriv v f x.1 := by
        funext x
        have hxv : f (x.1 + v) = 0 := hf_zero_C0 (x.1 + v) (by
          rw [map_add, x.2, hv, zero_add, zmod2_add_self])
        unfold f2Deriv; rw [hxv, zero_add]
      rw [hf_eq]
      exact isDegLe_comp_linear (LinearMap.ker L).subtype (isDegLe_deriv hf v)

/-- Case 2b of `rm3_quarter_weight_dichotomy`: `f` is periodic on `ker T`, factoring through a complement `E`. -/
private lemma rm3_quarter_weight_case_per {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2}
    (hf : IsDegLe 3 f) (hwt : 4 * wtZ2 f ≤ 2 ^ N)
    (T : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hT_val : ∀ x y z, T x y z = f2Deriv x (f2Deriv y (f2Deriv z f)) 0)
    (hper : ∀ a ∈ LinearMap.ker T, ∀ x, f (x + a) = f x) :
    (∃ L : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      IsDegLe 2 (fun x : LinearMap.ker L => f x.1)) ∨
    (∃ (G H : Fin 3150 → (Fin N → ZMod 2) → ZMod 2),
      ∀ x y : Fin N → ZMod 2, polarForm f x y = ∑ k : Fin 3150, G k x * H k y) := by
  classical
  let K₀ : Submodule (ZMod 2) (Fin N → ZMod 2) := LinearMap.ker T
  obtain ⟨E, hKE⟩ := Submodule.exists_isCompl K₀
  have hEK : IsCompl E K₀ := hKE.symm
  set d := finrank (ZMod 2) E
  let bE : Module.Basis (Fin d) (ZMod 2) E := Module.finBasis (ZMod 2) E
  let eE : E ≃ₗ[ZMod 2] (Fin d → ZMod 2) := bE.equivFun
  let π₀ : (Fin N → ZMod 2) →ₗ[ZMod 2] E := E.projectionOnto K₀ hEK
  let π : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) := eE.toLinearMap.comp π₀
  let ι : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) := E.subtype.comp eE.symm.toLinearMap
  have hπ_ι : ∀ z, π (ι z) = z := fun z => by
    change eE (π₀ (eE.symm z).1) = z
    rw [Submodule.projectionOnto_apply_left hEK (eE.symm z)]
    exact eE.apply_symm_apply z
  have hker_diff : ∀ x, x + (π₀ x).1 ∈ K₀ := fun x => by
    have hsup : x ∈ E ⊔ K₀ := by rw [hEK.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hsup with ⟨e, he, k, hk, rfl⟩
    have hproj : π₀ (e + k) = ⟨e, he⟩ := by
      rw [map_add, Submodule.projectionOnto_apply_left hEK ⟨e, he⟩,
        Submodule.projectionOnto_apply_right hEK ⟨k, hk⟩, add_zero]
    rw [hproj]
    have heq : (e + k) + e = k := by
      funext i; simp only [Pi.add_apply]; rw [add_comm (e i), add_assoc, zmod2_add_self, add_zero]
    rw [heq]; exact hk
  let fE : (Fin d → ZMod 2) → ZMod 2 := fun z => f (ι z)
  have hf_factor : ∀ x, f x = fE (π x) := fun x => by
    have hk := hker_diff x
    have hx : x = (π₀ x).1 + (x + (π₀ x).1) := by
      funext i; simp only [Pi.add_apply]; rw [add_left_comm, zmod2_add_self, add_zero]
    conv_lhs => rw [hx]
    rw [hper (x + (π₀ x).1) hk (π₀ x).1]
    change f (π₀ x).1 = f (eE.symm (eE (π₀ x))).1
    rw [eE.symm_apply_apply]
  have hfE_deg : IsDegLe 3 fE := isDegLe_comp_linear ι hf
  have hfE_wt : 4 * wtZ2 fE ≤ 2 ^ d := by
    let φ : (Fin N → ZMod 2) ≃ (Fin d → ZMod 2) × K₀ :=
      { toFun := fun x => (π x, ⟨x + (π₀ x).1, hker_diff x⟩)
        invFun := fun p => ι p.1 + p.2.1
        left_inv := fun x => by
          change (eE.symm (eE (π₀ x))).1 + (x + (π₀ x).1) = x
          rw [eE.symm_apply_apply]
          funext i; simp only [Pi.add_apply]; rw [add_left_comm, zmod2_add_self, add_zero]
        right_inv := fun p => by
          apply Prod.ext
          · change π (ι p.1 + p.2.1) = p.1
            rw [map_add, hπ_ι]
            have h0 : π p.2.1 = 0 := by
              change eE (π₀ p.2.1) = 0
              rw [Submodule.projectionOnto_apply_right hEK p.2, map_zero]
            rw [h0, add_zero]
          · apply Subtype.ext
            change (ι p.1 + p.2.1) + (π₀ (ι p.1 + p.2.1)).1 = p.2.1
            have hproj : π₀ (ι p.1 + p.2.1) = eE.symm p.1 := by
              rw [map_add]
              change E.projectionOnto K₀ hEK (eE.symm p.1).1 + E.projectionOnto K₀ hEK p.2.1 = eE.symm p.1
              rw [Submodule.projectionOnto_apply_left hEK (eE.symm p.1),
                Submodule.projectionOnto_apply_right hEK p.2, add_zero]
            rw [hproj]
            funext i; simp only [Pi.add_apply]
            change (eE.symm p.1).1 i + p.2.1 i + (eE.symm p.1).1 i = p.2.1 i
            rw [add_right_comm, zmod2_add_self, zero_add] }
    have hcard_prod : 2 ^ N = 2 ^ d * Fintype.card K₀ := by
      rw [← card_fin_fun_zmod2 N, Fintype.card_congr φ, Fintype.card_prod, card_fin_fun_zmod2 d]
    have hwt_prod : wtZ2 f = wtZ2 fE * Fintype.card K₀ := by
      unfold wtZ2
      rw [← Finset.card_univ (α := K₀), ← Finset.card_product]
      refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change fE (π x) = 1; rwa [← hf_factor x]
      · intro x₁ _ x₂ _ h; exact φ.injective h
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1
        refine ⟨φ.symm p, ?_, φ.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hf_factor (φ.symm p)]
        have hπp : π (φ.symm p) = p.1 := congrArg Prod.fst (φ.apply_symm_apply p)
        rwa [hπp]
    have hK_pos : 0 < Fintype.card K₀ := Fintype.card_pos_iff.mpr ⟨0⟩
    rw [hwt_prod, hcard_prod] at hwt
    exact Nat.le_of_mul_le_mul_right (by linarith) hK_pos
  obtain ⟨T_E, hTE_val, hTE_pf, hTE_alt12, hTE_alt23, hTE_symm12, hTE_symm23⟩ :=
    deg3_trilinear_form hfE_deg
  have hTE_ker_bot : LinearMap.ker T_E = ⊥ := by
    rw [eq_bot_iff]; intro z hz
    have hT_ιz : T (ι z) = 0 := LinearMap.ext fun x => LinearMap.ext fun y => by
      change T (ι z) x y = 0
      rw [hT_val (ι z) x y]
      have hfac : ∀ a b c : Fin N → ZMod 2,
          f2Deriv a (f2Deriv b (f2Deriv c f)) 0 =
            f2Deriv (π a) (f2Deriv (π b) (f2Deriv (π c) fE)) 0 := fun a b c => by
        simp only [f2Deriv, hf_factor, map_add, map_zero]
      rw [hfac (ι z) x y, hπ_ι z, ← hTE_val z (π x) (π y)]
      exact LinearMap.congr_fun (LinearMap.congr_fun hz (π x)) (π y)
    have hmemK : ι z ∈ K₀ := hT_ιz
    have hmemE : ι z ∈ E := (eE.symm z).2
    have hbot : ι z ∈ E ⊓ K₀ := ⟨hmemE, hmemK⟩
    rw [hEK.inf_eq_bot, Submodule.mem_bot] at hbot
    have h0 : eE.symm z = 0 := Subtype.ext hbot
    have hz0 : z = 0 := by
      calc z = eE (eE.symm z) := (eE.apply_symm_apply z).symm
        _ = 0 := by rw [h0, map_zero]
    rw [hz0]; exact Submodule.zero_mem ⊥
  rcases rm3_quarter_weight_dichotomy_ker_bot hfE_deg hfE_wt T_E hTE_val hTE_pf
      hTE_alt12 hTE_alt23 hTE_symm12 hTE_symm23 hTE_ker_bot with
    ⟨L_E, hL_E⟩ | ⟨G_E, H_E, hGH_E⟩
  · left
    exact ⟨L_E.comp π, isDegLe_pullback_ker π f fE hf_factor L_E hL_E⟩
  · right
    refine ⟨fun k x => G_E k (π x), fun k y => H_E k (π y), fun x y => ?_⟩
    have hpf_eq : polarForm f x y = polarForm fE (π x) (π y) := by
      simp only [polarForm, hf_factor, map_add, map_zero]
    rw [hpf_eq, hGH_E (π x) (π y)]

/-- **`[MAIN STRUCTURE THEOREM — RM(3, N) QUARTER-WEIGHT DICHOTOMY]`:**
For EVERY `N : ℕ` and EVERY cubic Boolean function `f : (Fin N → ZMod 2) → ZMod 2` (`IsDegLe 3 f`)
of weight at most a quarter (`4 * wtZ2 f ≤ 2 ^ N`):
- **Either** `f` drops to `IsDegLe 2` on a single linear hyperplane `LinearMap.ker L` (`1`-cut),
- **Or** the two-argument `polarForm f` has a separable decomposition of universal constant rank `≤ 3150`.

This is the exact non-erasure engine that breaks Track 12 + Track 19's `liminf t / n² = 1/2` barrier! -/
theorem rm3_quarter_weight_dichotomy {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2}
    (hf : IsDegLe 3 f) (hwt : 4 * wtZ2 f ≤ 2 ^ N) :
    (∃ L : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      IsDegLe 2 (fun x : LinearMap.ker L => f x.1)) ∨
    (∃ (G H : Fin 3150 → (Fin N → ZMod 2) → ZMod 2),
      ∀ x y : Fin N → ZMod 2, polarForm f x y = ∑ k : Fin 3150, G k x * H k y) := by
  classical
  obtain ⟨T, hT_val, hT_pf, _, _, _, _⟩ := deg3_trilinear_form hf
  by_cases hnonper : ∃ a ∈ LinearMap.ker T, f2Deriv a f ≠ 0
  · obtain ⟨a, haK, hda_ne⟩ := hnonper
    have hpf0 : ∀ x y, polarForm (f2Deriv a f) x y = 0 := fun x y => by
      rw [← hT_pf a x y]; exact LinearMap.congr_fun (LinearMap.congr_fun haK x) y
    exact Or.inl (rm3_quarter_weight_case_nonper hf hwt a hpf0 hda_ne)
  · push Not at hnonper
    have hper : ∀ a ∈ LinearMap.ker T, ∀ x, f (x + a) = f x := fun a ha x => by
      have h0 : f (x + a) + f x = 0 := congrFun (hnonper a ha) x
      calc f (x + a) = (f (x + a) + f x) + f x := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = f x := by rw [h0, zero_add]
    exact rm3_quarter_weight_case_per hf hwt T hT_val hper

end RM3QuarterWeightDichotomy


section Degree3BeyondHalf

open Module

/-- **Four-Fiber Pigeonhole:** For any two Boolean functions `u, v : (Fin d → ZMod 2) → ZMod 2`,
at least one of the 4 shifted products `(u + a) * (v + b)` has Hamming weight at most `2^d / 4`. -/
lemma exists_quarter_weight_fiber {d : ℕ} (u v : (Fin d → ZMod 2) → ZMod 2) :
    ∃ a b : ZMod 2, 4 * wtZ2 (fun x => (u x + a) * (v x + b)) ≤ 2 ^ d := by
  let F : ZMod 2 → ZMod 2 → Finset (Fin d → ZMod 2) := fun a b =>
    Finset.univ.filter (fun x => (u x + a) * (v x + b) = 1)
  have hmem : ∀ a b x, x ∈ F a b ↔ u x = a + 1 ∧ v x = b + 1 := fun a b x => by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (u x) with hu | hu <;>
      rcases zmod2_eq_zero_or_one (v x) with hv | hv <;>
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      simp [hu, hv, zmod2_add_self]
  have hdisj : ∀ a₁ b₁ a₂ b₂ : ZMod 2, (a₁, b₁) ≠ (a₂, b₂) → Disjoint (F a₁ b₁) (F a₂ b₂) := by
    intro a₁ b₁ a₂ b₂ hne
    refine Finset.disjoint_left.mpr fun x h1 h2 => hne ?_
    rw [hmem] at h1 h2
    have ha : a₁ = a₂ := by
      have h : a₁ + 1 = a₂ + 1 := h1.1.symm.trans h2.1
      calc a₁ = (a₁ + 1) + 1 := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = (a₂ + 1) + 1 := by rw [h]
        _ = a₂ := by rw [add_assoc, zmod2_add_self, add_zero]
    have hb : b₁ = b₂ := by
      have h : b₁ + 1 = b₂ + 1 := h1.2.symm.trans h2.2
      calc b₁ = (b₁ + 1) + 1 := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = (b₂ + 1) + 1 := by rw [h]
        _ = b₂ := by rw [add_assoc, zmod2_add_self, add_zero]
    exact Prod.ext ha hb
  have hsum_le : (F 0 0).card + (F 0 1).card + (F 1 0).card + (F 1 1).card ≤ 2 ^ d := by
    have hd1 : Disjoint (F 0 0) (F 0 1) := hdisj 0 0 0 1 (by decide)
    have hd2 : Disjoint (F 0 0 ∪ F 0 1) (F 1 0) :=
      Finset.disjoint_union_left.mpr ⟨hdisj 0 0 1 0 (by decide), hdisj 0 1 1 0 (by decide)⟩
    have hd3 : Disjoint ((F 0 0 ∪ F 0 1) ∪ F 1 0) (F 1 1) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hdisj 0 0 1 1 (by decide), hdisj 0 1 1 1 (by decide)⟩,
          hdisj 1 0 1 1 (by decide)⟩
    have hcard := Finset.card_le_univ (((F 0 0 ∪ F 0 1) ∪ F 1 0) ∪ F 1 1)
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, card_fin_fun_zmod2] at hcard
    exact hcard
  by_contra hall
  push Not at hall
  have h00 : 2 ^ d < 4 * (F 0 0).card := hall 0 0
  have h01 : 2 ^ d < 4 * (F 0 1).card := hall 0 1
  have h10 : 2 ^ d < 4 * (F 1 0).card := hall 1 0
  have h11 : 2 ^ d < 4 * (F 1 1).card := hall 1 1
  omega

/-- Helper: any affine combination of wires of `P` restricted to `V` lies in the span of wire
classes modulo `degLeSubmodule V d`. -/
lemma affine_wire_comb_mem_degQuot_span {N m d : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2))
    (c : ZMod 2) (coeff : Fin (N + m) → ZMod 2) :
    Submodule.Quotient.mk (p := degLeSubmodule V d)
        (fun x : V => c + ∑ j : Fin (N + m), coeff j * P.wireZ2 j x.1) ∈
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin (N + m) =>
          Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1)) := by
  have hsplit : (fun x : V => c + ∑ j : Fin (N + m), coeff j * P.wireZ2 j x.1) =
      (fun _ : V => c) + ∑ j : Fin (N + m), coeff j • (fun x : V => P.wireZ2 j x.1) := by
    funext x; simp [Finset.sum_apply, smul_eq_mul]
  rw [hsplit, Submodule.Quotient.mk_add]
  have hc0 : Submodule.Quotient.mk (p := degLeSubmodule V d) (fun _ : V => c) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (isDegLe_const d c)
  rw [hc0, zero_add]
  change (degLeSubmodule V d).mkQ (∑ j : Fin (N + m), coeff j • (fun x : V => P.wireZ2 j x.1)) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Pointwise-lambda form of `isDegLe_add` (syntactically matches `fun x => f x + g x` with zero unfolding). -/
lemma isDegLe_add_fun {E : Type*} [AddCommGroup E] {d : ℕ} {f g : E → ZMod 2}
    (hf : IsDegLe d f) (hg : IsDegLe d g) : IsDegLe d (fun x => f x + g x) :=
  fun dirs x => by
    have h := congrFun (f2DerivIter_add dirs f g) x
    change f2DerivIter dirs (fun z => f z + g z) x = f2DerivIter dirs f x + f2DerivIter dirs g x at h
    rw [h, hf dirs x, hg dirs x, add_zero]

/-- General affine combination of `IsDegLe d` functions on any `AddCommGroup E`. -/
lemma isDegLe_affine_comb {E : Type*} [AddCommGroup E] {d k : ℕ}
    (c : ZMod 2) (mask : Fin k → ZMod 2) (F : Fin k → E → ZMod 2)
    (hdeg : ∀ j : Fin k, IsDegLe d (F j)) :
    IsDegLe d (fun x : E => c + ∑ j : Fin k, mask j * F j x) :=
  isDegLe_add_fun (isDegLe_const d c)
    (isDegLe_sum Finset.univ (fun j x => mask j * F j x)
      fun j _ => isDegLe_smul (mask j) (hdeg j))

/-- Helper: any affine combination of wires of `P` restricted to `V` is `IsDegLe d` if all
participating wires are `IsDegLe d` on `V`. -/
lemma isDegLe_affine_wire_comb {N m d : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2))
    (c : ZMod 2) (k : ℕ) (hk : k ≤ N + m) (mask : Fin k → ZMod 2)
    (hdeg : ∀ j : Fin k, IsDegLe d (fun x : V => P.wireZ2 ⟨j.1, by omega⟩ x.1)) :
    IsDegLe d (fun x : V => c + ∑ j : Fin k, mask j * P.wireZ2 ⟨j.1, by omega⟩ x.1) :=
  isDegLe_affine_comb (E := V) c mask (fun j x => P.wireZ2 ⟨j.1, by omega⟩ x.1) hdeg

/-- Fast restriction of `IsDegLe d` to a smaller submodule `V₁ ≤ V` without higher-order unification. -/
private lemma isDegLe_restrict_le {N d : ℕ} {V₁ V : Submodule (ZMod 2) (Fin N → ZMod 2)} (hle : V₁ ≤ V)
    (g : (Fin N → ZMod 2) → ZMod 2) (hg : IsDegLe d (fun x : V => g x.1)) :
    IsDegLe d (fun x : V₁ => g x.1) := fun dirs x => by
  have h := f2DerivIter_comp_linear (Submodule.inclusion hle) dirs (fun y : V => g y.1) x
  change f2DerivIter dirs (fun z : V₁ => g (Submodule.inclusion hle z).1) x = 0
  rw [h]; exact hg _ _

/-- **Single-Gate Non-Erasure Dichotomy on a Subspace `V`:**
Given `P : MCProgram N m` whose wires are all `IsDegLe 3` on `V`, and any gate `g : Fin m` with
operands `u, v` (`wireZ2 (N + g) = u * v`):
- **Either** there exists a single-cut subspace `V₁ ≤ V` (`finrank V - finrank V₁ ≤ 1`) strictly
  dropping `degQuotDimOn P 2` (`degQuotDimOn P 2 V₁ + 1 ≤ degQuotDimOn P 2 V`),
- **Or** some fiber `(u + a) * (v + b)` has `polarForm` separable rank `≤ 3150` on `V`. -/
private lemma gate_fiber_dichotomy_on_subspace {N m : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hdeg3 : ∀ i : Fin (N + m), IsDegLe 3 (fun x : V => P.wireZ2 i x.1))
    (g : Fin m) (L₁ L₂ : MCAffine (N + g.1))
    (hgate : ∀ x : Fin N → ZMod 2,
      P.wireZ2 ⟨N + g.1, by omega⟩ x =
        (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) :
    (∃ V₁ : Submodule (ZMod 2) (Fin N → ZMod 2), V₁ ≤ V ∧
      finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 ∧
      degQuotDimOn P 2 V₁ + 1 ≤ degQuotDimOn P 2 V) ∨
    (∃ (a b : ZMod 2) (G H : Fin 3150 → V → ZMod 2),
      ∀ x y : V,
        polarForm (fun z : V =>
          ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
          ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b)) x y =
        ∑ r : Fin 3150, G r x * H r y) := by
  classical
  let u : V → ZMod 2 := fun z =>
    boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
  let v : V → ZMod 2 := fun z =>
    boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
  set d := finrank (ZMod 2) V
  let eV : V ≃ₗ[ZMod 2] (Fin d → ZMod 2) := (Module.finBasis (ZMod 2) V).equivFun
  let u' : (Fin d → ZMod 2) → ZMod 2 := fun t => u (eV.symm t)
  let v' : (Fin d → ZMod 2) → ZMod 2 := fun t => v (eV.symm t)
  obtain ⟨a, b, hwt⟩ := exists_quarter_weight_fiber u' v'
  let f : V → ZMod 2 := fun z => (u z + a) * (v z + b)
  let f' : (Fin d → ZMod 2) → ZMod 2 := fun t => (u' t + a) * (v' t + b)
  have hf_eq_f' : ∀ z : V, f z = f' (eV z) := fun z => by
    change (u z + a) * (v z + b) = (u (eV.symm (eV z)) + a) * (v (eV.symm (eV z)) + b)
    rw [eV.symm_apply_apply]
  have hf_expand : ∀ z : V, f z = P.wireZ2 ⟨N + g.1, by omega⟩ z.1 + b * u z + a * v z + a * b := fun z => by
    change (u z + a) * (v z + b) = _
    rw [hgate z.1]; change (u z + a) * (v z + b) = u z * v z + b * u z + a * v z + a * b; ring
  have hu_deg3 : IsDegLe 3 u :=
    isDegLe_affine_wire_comb P V (boolToZ2 L₁.const) (N + g.1) (by omega)
      (fun j => boolToZ2 (L₁.mask j)) (fun j => hdeg3 ⟨j.1, by omega⟩)
  have hv_deg3 : IsDegLe 3 v :=
    isDegLe_affine_wire_comb P V (boolToZ2 L₂.const) (N + g.1) (by omega)
      (fun j => boolToZ2 (L₂.mask j)) (fun j => hdeg3 ⟨j.1, by omega⟩)
  have hf_deg3 : IsDegLe 3 f := by
    have hfn : f = fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1 + b * u z + a * v z + a * b :=
      funext hf_expand
    rw [hfn]
    exact isDegLe_add_fun (isDegLe_add_fun (isDegLe_add_fun (hdeg3 ⟨N + g.1, by omega⟩)
      (isDegLe_smul b hu_deg3)) (isDegLe_smul a hv_deg3)) (isDegLe_const 3 (a * b))
  have hf'_deg3 : IsDegLe 3 f' := fun dirs x => by
    have h := f2DerivIter_comp_linear eV.symm.toLinearMap dirs f x
    change f2DerivIter dirs f' x = f2DerivIter (fun i => eV.symm (dirs i)) f (eV.symm x) at h
    rw [h]; exact hf_deg3 _ _
  -- First check if `f'` is ALREADY `IsDegLe 2`: if so, `light_deg2_polarForm_rank_le_two` gives rank ≤ 2 ≤ 3150!
  by_cases hf2 : IsDegLe 2 f'
  · right
    obtain ⟨G2, H2, hGH2⟩ := light_deg2_polarForm_rank_le_two hf2 hwt
    let G : Fin 3150 → V → ZMod 2 := fun r z => if h : r.1 < 2 then G2 ⟨r.1, h⟩ (eV z) else 0
    let H : Fin 3150 → V → ZMod 2 := fun r z => if h : r.1 < 2 then H2 ⟨r.1, h⟩ (eV z) else 0
    refine ⟨a, b, G, H, fun x y => ?_⟩
    have hpf : polarForm f x y = polarForm f' (eV x) (eV y) := by
      simp only [polarForm, hf_eq_f', map_add, map_zero]
    change polarForm f x y = _
    rw [hpf, hGH2 (eV x) (eV y)]
    symm
    calc ∑ r : Fin 3150, G r x * H r y
        = ∑ r ∈ Finset.univ.filter (fun r : Fin 3150 => r.1 < 2), G r x * H r y := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          dsimp only [G, H]; simp only [hr, ↓reduceDIte, zero_mul]
      _ = ∑ j : Fin 2, G2 j (eV x) * H2 j (eV y) := by
          refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro r₁ _ r₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
          · intro r hr; have hlt : r.1 < 2 := (Finset.mem_filter.mp hr).2; dsimp only [G, H]; simp only [hlt, ↓reduceDIte]
  · -- `¬ IsDegLe 2 f'`: invoke `rm3_quarter_weight_dichotomy`!
    rcases rm3_quarter_weight_dichotomy hf'_deg3 hwt with ⟨L', hL'⟩ | ⟨G', H', hGH'⟩
    · left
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
      have hf_not2 : ¬ IsDegLe 2 f := fun h2 => hf2 fun dirs x => by
        have h := f2DerivIter_comp_linear eV.symm.toLinearMap dirs f x
        change f2DerivIter dirs f' x = f2DerivIter (fun i => eV.symm (dirs i)) f (eV.symm x) at h
        rw [h]; exact h2 _ _
      have hf_on_V1 : IsDegLe 2 (fun x : V₁ => f (Submodule.inclusion hle x)) := by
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
      -- Show `f` is an affine combination of wires of `P`, hence in `span{wireZ2 i|_V}` mod `degLeSubmodule V 2`!
      have hf_mem : Submodule.Quotient.mk (p := degLeSubmodule V 2) f ∈
          Submodule.span (ZMod 2)
            (Set.range fun i : Fin (N + m) =>
              Submodule.Quotient.mk (p := degLeSubmodule V 2) (fun x : V => P.wireZ2 i x.1)) := by
        let c0 : ZMod 2 := b * boolToZ2 L₁.const + a * boolToZ2 L₂.const + a * b
        let coeff : Fin (N + m) → ZMod 2 := fun i =>
          (if i.1 = N + g.1 then (1 : ZMod 2) else 0) +
          (if h : i.1 < N + g.1 then b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0)
        have hcomb : f = fun z : V => c0 + ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 := by
          funext z
          rw [hf_expand z]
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
                · have hne : i.1 ≠ N + g.1 := fun h => hi (Fin.ext h)
                  simp [hi, hne]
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
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                    simp [hi]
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
          rw [hsum_split]
          dsimp only [c0, u, v]; ring
        rw [hcomb]
        exact affine_wire_comb_mem_degQuot_span P V c0 coeff
      have hdrop := degQuotDimOn_strict_drop_span P 2 hle f hf_mem hf_not2 hf_on_V1
      exact ⟨V₁, hle, hcodim1, hdrop⟩
    · right
      refine ⟨a, b, fun r z => G' r (eV z), fun r z => H' r (eV z), fun x y => ?_⟩
      have hpf : polarForm f x y = polarForm f' (eV x) (eV y) := by
        simp only [polarForm, hf_eq_f', map_add, map_zero]
      change polarForm f x y = _
      rw [hpf, hGH' (eV x) (eV y)]

/-- **`[KEY PEELING THEOREM — NON-ERASURE 1-CUT PEELING FOR DEGREE-3 CIRCUITS]`:**
On ANY subspace `V ≤ 𝔽₂^N` where every wire of `P : MCProgram N m` has `IsDegLe 3`, there exist
a subspace `W ≤ V` with `finrank V - finrank W ≤ degQuotDimOn P 2 V` (at most **1 cut per cubic
quotient dimension**, beating the sharp `2`-cut erasure wall!) and `3150 * m` separable factors
`G, H : Fin (3150 * m) → W → ZMod 2` spanning the `polarForm` of EVERY wire of `P` on `W`. -/
theorem deg3_non_erasure_one_cut_peeling {N m : ℕ} (P : MCProgram N m) :
    ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin N → ZMod 2)),
      degQuotDimOn P 2 V = k →
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : V => P.wireZ2 i x.1)) →
      ∃ (W : Submodule (ZMod 2) (Fin N → ZMod 2)), W ≤ V ∧
        finrank (ZMod 2) V - finrank (ZMod 2) W ≤ k ∧
        ∃ (G H : Fin (3150 * m) → W → ZMod 2),
          ∀ w : Fin (N + m), ∃ coeff : Fin (3150 * m) → ZMod 2,
            ∀ x y : W, polarForm (fun z : W => P.wireZ2 w z.1) x y =
              ∑ r : Fin (3150 * m), coeff r * (G r x * H r y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro V hk hdeg3
      by_cases hcut : ∃ V₁ : Submodule (ZMod 2) (Fin N → ZMod 2), V₁ ≤ V ∧
          finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 ∧
          degQuotDimOn P 2 V₁ + 1 ≤ degQuotDimOn P 2 V
      · obtain ⟨V₁, hle1, hcodim1, hdrop⟩ := hcut
        have hdeg3_V1 : ∀ i : Fin (N + m), IsDegLe 3 (fun x : V₁ => P.wireZ2 i x.1) := fun i =>
          isDegLe_restrict_le hle1 (P.wireZ2 i) (hdeg3 i)
        obtain ⟨W, hleW, hcodimW, G, H, hspan⟩ :=
          ih (degQuotDimOn P 2 V₁) (by omega) V₁ rfl hdeg3_V1
        have hle_tot : W ≤ V := le_trans hleW hle1
        have hV1_le : finrank (ZMod 2) V₁ ≤ finrank (ZMod 2) V := Submodule.finrank_mono hle1
        have hW_le : finrank (ZMod 2) W ≤ finrank (ZMod 2) V₁ := Submodule.finrank_mono hleW
        exact ⟨W, hle_tot, by omega, G, H, hspan⟩
      · -- No gate triggers a 1-cut: EVERY gate `g : Fin m` has a fiber of `polarForm` rank `≤ 3150` on `V`!
        have hgate_data : ∀ g : Fin m,
            ∃ (L₁ L₂ : MCAffine (N + g.1)) (a b : ZMod 2) (G_g H_g : Fin 3150 → V → ZMod 2),
              (∀ x : Fin N → ZMod 2,
                P.wireZ2 ⟨N + g.1, by omega⟩ x =
                  (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
                  (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
              (∀ x y : V,
                polarForm (fun z : V =>
                  ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
                  ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b)) x y =
                ∑ r : Fin 3150, G_g r x * H_g r y) := by
          intro g
          obtain ⟨L₁, L₂, hgate⟩ := mcProgram_gate_wire_eq_mul P g.1 g.isLt
          rcases gate_fiber_dichotomy_on_subspace P V hdeg3 g L₁ L₂ hgate with hc | hsep
          · exact absurd hc hcut
          · obtain ⟨a, b, G_g, H_g, hpf⟩ := hsep
            exact ⟨L₁, L₂, a, b, G_g, H_g, hgate, hpf⟩
        choose L₁ L₂ a b Gg Hg hgate hpf using hgate_data
        -- Pack `(Gg, Hg)` across `g : Fin m` into `G, H : Fin (3150 * m) → V → ZMod 2` via `finProdFinEquiv`!
        let eIdx : Fin 3150 × Fin m ≃ Fin (3150 * m) := finProdFinEquiv
        let G : Fin (3150 * m) → V → ZMod 2 := fun r => Gg (eIdx.symm r).2 (eIdx.symm r).1
        let H : Fin (3150 * m) → V → ZMod 2 := fun r => Hg (eIdx.symm r).2 (eIdx.symm r).1
        refine ⟨V, le_refl V, by omega, G, H, ?_⟩
        -- Strong induction on wire index `idx < N + m`!
        have hwire_span : ∀ idx : ℕ, (hidx : idx < N + m) →
            ∃ coeff : Fin (3150 * m) → ZMod 2,
              ∀ x y : V, polarForm (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) x y =
                ∑ r : Fin (3150 * m), coeff r * (G r x * H r y) := by
          intro idx
          induction idx using Nat.strong_induction_on with
          | ind idx ih_w =>
              intro hidx
              by_cases hin : idx < N
              · -- Input wire: linear, so `polarForm = 0`!
                refine ⟨fun _ => 0, fun x y => ?_⟩
                have hlin : (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) =
                    fun z => (coordLin ⟨idx, hin⟩).comp V.subtype z := by
                  funext z; exact mcProgram_input_wire_eq P ⟨idx, hin⟩ z.1
                rw [hlin, polarForm_linear]; simp
              · -- Gate wire `idx = N + g`!
                let g : Fin m := ⟨idx - N, by omega⟩
                have hg_eq : N + g.1 = idx := by dsimp only [g]; omega
                have hprev : ∀ j : Fin (N + g.1), ∃ c : Fin (3150 * m) → ZMod 2,
                    ∀ x y : V, polarForm (fun z : V => P.wireZ2 ⟨j.1, by omega⟩ z.1) x y =
                      ∑ r : Fin (3150 * m), c r * (G r x * H r y) := fun j =>
                  ih_w j.1 (by omega) (by omega)
                choose cprev hcprev using hprev
                let c_u : Fin (3150 * m) → ZMod 2 := fun r =>
                  ∑ j : Fin (N + g.1), boolToZ2 ((L₁ g).mask j) * cprev j r
                let c_v : Fin (3150 * m) → ZMod 2 := fun r =>
                  ∑ j : Fin (N + g.1), boolToZ2 ((L₂ g).mask j) * cprev j r
                let c_f : Fin (3150 * m) → ZMod 2 := fun r =>
                  if (eIdx.symm r).2 = g then 1 else 0
                let coeff : Fin (3150 * m) → ZMod 2 := fun r =>
                  c_f r + b g * c_u r + a g * c_v r
                refine ⟨coeff, fun x y => ?_⟩
                let u_g : V → ZMod 2 := fun z =>
                  boolToZ2 (L₁ g).const + ∑ j : Fin (N + g.1), boolToZ2 ((L₁ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
                let v_g : V → ZMod 2 := fun z =>
                  boolToZ2 (L₂ g).const + ∑ j : Fin (N + g.1), boolToZ2 ((L₂ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
                let f_g : V → ZMod 2 := fun z => (u_g z + a g) * (v_g z + b g)
                have hpf_u : polarForm u_g x y = ∑ r : Fin (3150 * m), c_u r * (G r x * H r y) := by
                  have hsp : u_g = (fun _ : V => boolToZ2 (L₁ g).const) +
                      (fun z : V => ∑ j : Fin (N + g.1), boolToZ2 ((L₁ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := rfl
                  rw [hsp, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
                  calc ∑ j : Fin (N + g.1),
                          polarForm (fun z : V => boolToZ2 ((L₁ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) x y
                      = ∑ j : Fin (N + g.1),
                          boolToZ2 ((L₁ g).mask j) * ∑ r : Fin (3150 * m), cprev j r * (G r x * H r y) :=
                        Finset.sum_congr rfl fun j _ => by rw [polarForm_smul_fn, hcprev j x y]
                    _ = ∑ r : Fin (3150 * m), c_u r * (G r x * H r y) := by
                        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun r _ => ?_
                        dsimp only [c_u]; rw [Finset.sum_mul]
                        refine Finset.sum_congr rfl fun j _ => by ring
                have hpf_v : polarForm v_g x y = ∑ r : Fin (3150 * m), c_v r * (G r x * H r y) := by
                  have hsp : v_g = (fun _ : V => boolToZ2 (L₂ g).const) +
                      (fun z : V => ∑ j : Fin (N + g.1), boolToZ2 ((L₂ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := rfl
                  rw [hsp, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
                  calc ∑ j : Fin (N + g.1),
                          polarForm (fun z : V => boolToZ2 ((L₂ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) x y
                      = ∑ j : Fin (N + g.1),
                          boolToZ2 ((L₂ g).mask j) * ∑ r : Fin (3150 * m), cprev j r * (G r x * H r y) :=
                        Finset.sum_congr rfl fun j _ => by rw [polarForm_smul_fn, hcprev j x y]
                    _ = ∑ r : Fin (3150 * m), c_v r * (G r x * H r y) := by
                        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun r _ => ?_
                        dsimp only [c_v]; rw [Finset.sum_mul]
                        refine Finset.sum_congr rfl fun j _ => by ring
                have hpf_f : polarForm f_g x y = ∑ r : Fin (3150 * m), c_f r * (G r x * H r y) := by
                  rw [hpf g x y, ← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
                  symm
                  calc ∑ q : Fin 3150, ∑ g' : Fin m,
                          c_f (eIdx (q, g')) * (G (eIdx (q, g')) x * H (eIdx (q, g')) y)
                      = ∑ q : Fin 3150, ∑ g' : Fin m,
                          (if g' = g then (1 : ZMod 2) else 0) * (Gg g' q x * Hg g' q y) := by
                        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun g' _ => ?_
                        simp [c_f, G, H]
                    _ = ∑ q : Fin 3150, Gg g q x * Hg g q y := by
                        refine Finset.sum_congr rfl fun q _ => ?_
                        have : ∀ g' : Fin m, (if g' = g then (1 : ZMod 2) else 0) * (Gg g' q x * Hg g' q y) =
                            if g' = g then Gg g' q x * Hg g' q y else 0 := fun g' => by split_ifs <;> simp
                        simp_rw [this]; simp
                have hw_eq : (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) =
                    fun z : V => f_g z + b g * u_g z + a g * v_g z + a g * b g := by
                  funext z
                  have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g.1, by omega⟩ := Fin.ext hg_eq.symm
                  rw [hidx_eq, hgate g z.1]
                  dsimp only [f_g, u_g, v_g]
                  have hmul : (u_g z + a g) * (v_g z + b g) =
                      u_g z * v_g z + b g * u_g z + a g * v_g z + a g * b g := by ring
                  rw [hmul]
                  calc u_g z * v_g z
                      = u_g z * v_g z + (b g * u_g z + b g * u_g z) + (a g * v_g z + a g * v_g z) +
                        (a g * b g + a g * b g) := by simp [zmod2_add_self]
                    _ = u_g z * v_g z + b g * u_g z + a g * v_g z + a g * b g + b g * u_g z + a g * v_g z + a g * b g := by ring
                rw [hw_eq]
                have hsp1 : (fun z : V => f_g z + b g * u_g z + a g * v_g z + a g * b g) =
                    ((f_g + fun z => b g * u_g z) + fun z => a g * v_g z) + fun _ => a g * b g := rfl
                rw [hsp1, polarForm_add_fn, polarForm_const, add_zero, polarForm_add_fn, polarForm_add_fn,
                  polarForm_smul_fn, polarForm_smul_fn, hpf_f, hpf_u, hpf_v]
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun r _ => by dsimp only [coeff]; ring
        exact fun w => hwire_span w.1 w.2

end Degree3BeyondHalf

section IsotropicSubspace

open Module

/-- **Isotropic Subspace Existence (Pure Induction on `r`):**
Any alternating bilinear form `B : E →ₗ E →ₗ 𝔽₂` of rank `≤ 2 * r` vanishes identically on a
subspace `I ≤ E` of codimension `≤ r`. -/
theorem alternating_exists_isotropic_codim_le :
    ∀ (r : ℕ) {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
      (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (_halt : ∀ x, B x x = 0)
      (_hrk : finrank (ZMod 2) (LinearMap.range B) ≤ 2 * r),
      ∃ I : Submodule (ZMod 2) E,
        finrank (ZMod 2) E - finrank (ZMod 2) I ≤ r ∧ ∀ x ∈ I, ∀ y ∈ I, B x y = 0 := by
  intro r
  induction r with
  | zero =>
      intro E _ _ _ B _ hrk
      have hrg : LinearMap.range B = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have hB0 : B = 0 := LinearMap.range_eq_bot.mp hrg
      refine ⟨⊤, by rw [finrank_top]; omega, fun x _ y _ => by simp [hB0]⟩
  | succ r ih =>
      intro E _ _ _ B halt hrk
      by_cases hB0 : B = 0
      · refine ⟨⊤, by rw [finrank_top]; omega, fun x _ y _ => by simp [hB0]⟩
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
          · change B u (w 1 • u + w 0 • v) = w 0
            simp [map_add, map_smul, halt u, huv]
          · change B v (w 1 • u + w 0 • v) = w 1
            simp [map_add, map_smul, halt v, hvu]
        have hH_dim : finrank (ZMod 2) H + 2 = finrank (ZMod 2) E := by
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          rw [LinearMap.range_eq_top.mpr hsurj_φ, finrank_top, Module.finrank_fin_fun, hker_φ] at hrn
          omega
        let BH : H →ₗ[ZMod 2] H →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun x => (B x.1).comp H.subtype
            map_add' := fun _ _ => LinearMap.ext fun _ => by change B (_ + _) _ = _; simp [map_add]
            map_smul' := fun _ _ => LinearMap.ext fun _ => by change B (_ • _) _ = _; simp [map_smul] }
        have hBH_alt : ∀ x : H, BH x x = 0 := fun x => halt x.1
        have hker_le_H : LinearMap.ker B ≤ H := fun x hx => by
          have hBx : B x = 0 := hx
          refine ⟨?_, ?_⟩
          · change B u x = 0; rw [hsymm]; exact LinearMap.congr_fun hBx u
          · change B v x = 0; rw [hsymm]; exact LinearMap.congr_fun hBx v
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
        have hBH_rk : finrank (ZMod 2) (LinearMap.range BH) ≤ 2 * r := by
          have hrnB := LinearMap.finrank_range_add_finrank_ker B
          have hrnBH := LinearMap.finrank_range_add_finrank_ker BH
          rw [eKer.finrank_eq] at hrnBH
          omega
        obtain ⟨I_H, hIH_codim, hIH_iso⟩ := ih BH hBH_alt hBH_rk
        let I : Submodule (ZMod 2) E := I_H.map H.subtype ⊔ Submodule.span (ZMod 2) {u}
        have hu_not_H : u ∉ H := fun huH => by
          have : B v u = 0 := huH.2
          rw [hvu] at this; exact absurd this (by decide)
        have hu_not_map : u ∉ I_H.map H.subtype := fun hmem => by
          rcases hmem with ⟨z, _, hzu⟩; exact hu_not_H (hzu ▸ z.2)
        have hu_ne0 : u ≠ 0 := fun h0 => hu_not_H (h0 ▸ H.zero_mem)
        have hinf_bot : I_H.map H.subtype ⊓ Submodule.span (ZMod 2) {u} = ⊥ := by
          rw [eq_bot_iff]; rintro x ⟨hx1, hx2⟩
          change x ∈ Submodule.span (ZMod 2) {u} at hx2
          rw [Submodule.mem_span_singleton] at hx2; rcases hx2 with ⟨c, rfl⟩
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · simp
          · simp only [one_smul] at hx1; exact absurd hx1 hu_not_map
        have hI_dim : finrank (ZMod 2) I = finrank (ZMod 2) I_H + 1 := by
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq (I_H.map H.subtype) (Submodule.span (ZMod 2) {u})
          rw [hinf_bot, finrank_bot, add_zero, Submodule.finrank_map_subtype_eq,
            finrank_span_singleton hu_ne0] at hsup
          exact hsup
        refine ⟨I, by omega, fun x hx y hy => ?_⟩
        rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
        rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
        rcases hx₁ with ⟨hx1, hx1_mem, rfl⟩
        rcases hy₁ with ⟨hy1, hy1_mem, rfl⟩
        rw [Submodule.mem_span_singleton] at hx₂ hy₂
        rcases hx₂ with ⟨cx, rfl⟩
        rcases hy₂ with ⟨cy, rfl⟩
        rw [map_add B, map_smul B, LinearMap.add_apply, LinearMap.smul_apply,
          map_add, map_add, map_smul, map_smul]
        have h11 : B hx1.1 hy1.1 = 0 := hIH_iso hx1 hx1_mem hy1 hy1_mem
        have h12 : B hx1.1 u = 0 := by rw [hsymm]; exact hx1.2.1
        have h21 : B u hy1.1 = 0 := hy1.2.1
        have h22 : B u u = 0 := halt u
        change (B hx1.1 hy1.1 + cy • B hx1.1 u) + cx • (B u hy1.1 + cy • B u u) = 0
        rw [h11, h12, h21, h22]; simp


/-- A quadratic function of symplectic half-rank `≤ r` becomes constant on a subspace of
codimension `≤ r + 1`. -/
lemma hasSympHalfRankLe_const_on_codim_le {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {r : ℕ} {f : E → ZMod 2}
    (hf : HasSympHalfRankLe r f) :
    ∃ (K : Submodule (ZMod 2) E) (c : ZMod 2),
      finrank (ZMod 2) E - finrank (ZMod 2) K ≤ r + 1 ∧ ∀ x ∈ K, f x = c := by
  obtain ⟨_, B, hB, hrk⟩ := hf
  have halt : ∀ x, B x x = 0 := fun x => by rw [hB, polarForm_self]
  obtain ⟨I, hI_codim, hI_iso⟩ := alternating_exists_isotropic_codim_le r B halt hrk
  have hpf0 : ∀ x y : I, polarForm (fun z : I => f z.1) x y = 0 := fun x y => by
    change polarForm f x.1 y.1 = 0
    rw [← hB x.1 y.1]
    exact hI_iso x.1 x.2 y.1 y.2
  obtain ⟨L, c, haff⟩ := (polarForm_eq_zero_iff_affine (fun z : I => f z.1)).mp hpf0
  let K : Submodule (ZMod 2) E := (LinearMap.ker L).map I.subtype
  have hK_dim : finrank (ZMod 2) I - finrank (ZMod 2) K ≤ 1 := by
    have hdim := Submodule.finrank_map_subtype_eq I (LinearMap.ker L)
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hrg : finrank (ZMod 2) (LinearMap.range L) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range L)
      rwa [Module.finrank_self] at this
    change finrank (ZMod 2) K = finrank (ZMod 2) (LinearMap.ker L) at hdim
    omega
  have hI_le : finrank (ZMod 2) I ≤ finrank (ZMod 2) E := Submodule.finrank_le I
  have hK_le : finrank (ZMod 2) K ≤ finrank (ZMod 2) I := by
    rw [Submodule.finrank_map_subtype_eq]; exact Submodule.finrank_le _
  refine ⟨K, c, by omega, fun x hx => ?_⟩
  rcases hx with ⟨z, hz, rfl⟩
  have hz0 : L z = 0 := hz
  have h := haff z
  rw [hz0, zero_add] at h
  exact h

/-- Restriction of `HasSympHalfRankLe r` to any linear subspace `V` preserves symplectic half-rank `≤ r`. -/
lemma hasSympHalfRankLe_restrict {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {r : ℕ} {f : E → ZMod 2}
    (hf : HasSympHalfRankLe r f) (V : Submodule (ZMod 2) E) :
    HasSympHalfRankLe r (fun z : V => f z.1) := by
  obtain ⟨hf2, B, hB, hrk⟩ := hf
  let BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => (B x.1).comp V.subtype
      map_add' := fun _ _ => LinearMap.ext fun _ => by change B (_ + _) _ = _; simp [map_add]
      map_smul' := fun _ _ => LinearMap.ext fun _ => by change B (_ • _) _ = _; simp [map_smul] }
  refine ⟨isDegLe_comp_linear V.subtype hf2, BV, fun x y => hB x.1 y.1, ?_⟩
  -- `range BV` is a linear image of `(B.comp V.subtype).range ≤ B.range`, so `finrank (range BV) ≤ finrank (range B)`!
  let res : (E →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun φ => φ.comp V.subtype
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  have hrg_le : LinearMap.range BV ≤ (LinearMap.range B).map res := by
    rintro ψ ⟨x, rfl⟩
    exact ⟨B x.1, ⟨x.1, rfl⟩, rfl⟩
  have hmap_le : finrank (ZMod 2) ((LinearMap.range B).map res) ≤ finrank (ZMod 2) (LinearMap.range B) :=
    Submodule.finrank_map_le res (LinearMap.range B)
  exact le_trans (Submodule.finrank_mono hrg_le) (le_trans hmap_le hrk)


end IsotropicSubspace

end MMBeyondNSq.Proofs
