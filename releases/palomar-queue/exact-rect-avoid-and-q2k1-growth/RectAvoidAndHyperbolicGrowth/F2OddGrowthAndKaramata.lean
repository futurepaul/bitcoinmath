module

public import RectAvoidAndHyperbolicGrowth.FqQ5WStar

/-!
# Universal `𝔽₂` Affine Maximal Extension, Corrádi Incidence Engine, Super-Constant Odd-`b`
# Growth (`2^{2k} < 10 s³`), Karamata–Corrádi Upgrades (`Q_7`, `Q_9`), `Q_5` Window, & `Q_3` `[WALL]`

Self-contained pure-Mathlib4 proofs of:
- `hyperbolic_f2_affine_sheet_extends_to_dim_b` (universal `𝔽₂` affine sheet extension to dim `b`)
- `corradi_subset_bounds` (Quadratic & Linear Corrádi incidence inequalities over `ℤ`)
- `ip_f2_odd_affine_cover_cube_lb` (`2^{2k} < 10 (|I| - 2^{2k})³` for all `k ≥ 2`)
- `ip_f2_b7_affine_cover_ge_68` & `ip_f2_b7_full_cube_cover_ge_195` (`Q_7` upgrades)
- `ip_f2_b9_affine_cover_ge_261` & `ip_f2_b9_full_cube_cover_ge_772` (`Q_9` upgrades)
- `ip_f2_b5_affine19_mult_window` (`≤ 18` unconditional; `≥ 6` for dim-5 sheets)
- `q3_f2_nonlinear_cover_6_wall` (kernel-verified 6-sheet dim-3 `Q_3` cover with multiplicity `≤ 3`)
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RectAvoidAndHyperbolicGrowth.Proofs

open scoped BigOperators Matrix
open Module Submodule


section Section2F2OddGrowth

/-! ### 2.2 `𝔽₂` Affine Maximal Extension, Corrádi Incidence Engine, & Universal `2^{2k} < 10 s³` -/

/-- Over `𝔽₂`, any `b`-dim affine sheet `p + Wref ⊆ Q_b⁻¹(0)` induces a linear automorphism
`Φ : V ≃ₗ V` with `Q_b(p + Φ w) = Q_b(w)`. -/
private lemma exists_shift_equiv_f2 {b : ℕ}
    (p : (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (Wref : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hd : finrank (ZMod 2) Wref = b)
    (hQ : ∀ w ∈ Wref, hyperbolicQ (ZMod 2) b (p + w) = 0) :
    ∃ Φ : ((Fin b → ZMod 2) × (Fin b → ZMod 2)) ≃ₗ[ZMod 2] ((Fin b → ZMod 2) × (Fin b → ZMod 2)),
      ∀ w, hyperbolicQ (ZMod 2) b (p + Φ w) = hyperbolicQ (ZMod 2) b w := by
  classical
  have hQp : hyperbolicQ (ZMod 2) b p = 0 := by simpa using hQ 0 Wref.zero_mem
  have hiso : Wref ≤ hypPerp Wref := (hyperbolic_const_sheet_totally_isotropic p Wref 0 hQ).1
  have hperp : hypPerp Wref = Wref :=
    (Submodule.eq_of_le_of_finrank_eq hiso (by have := finrank_add_finrank_hypPerp Wref; omega)).symm
  let eBas := Module.finBasisOfFinrankEq (ZMod 2) Wref hd
  let e : Fin b → (Fin b → ZMod 2) × (Fin b → ZMod 2) := fun i => (eBas i).1
  have he_mem : ∀ i, e i ∈ Wref := fun i => (eBas i).2
  let Ψ : ((Fin b → ZMod 2) × (Fin b → ZMod 2)) →ₗ[ZMod 2] (Fin b → ZMod 2) :=
    { toFun := fun v i => hyperbolicPolar (ZMod 2) b (e i) v
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => by simp [map_smul] }
  have hkerΨ : LinearMap.ker Ψ = Wref := by
    rw [← hperp]; ext v; simp only [LinearMap.mem_ker, Ψ, funext_iff, Pi.zero_apply]; constructor
    · intro h w hw
      have hw_val : w = ∑ i : Fin b, eBas.repr ⟨w, hw⟩ i • e i := by
        have h' := congrArg Subtype.val (eBas.sum_repr ⟨w, hw⟩); rw [Submodule.coe_sum] at h'; exact h'.symm
      rw [hw_val, hyperbolicPolar_symm, map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun i _ => by
        have hi : hyperbolicPolar (ZMod 2) b (e i) v = 0 := h i
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hi, mul_zero]
    · intro hv i; change hyperbolicPolar (ZMod 2) b (e i) v = 0; rw [hyperbolicPolar_symm]; exact hv (e i) (he_mem i)
  have hΨ_surj : Function.Surjective Ψ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
    have hV : finrank (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)) = 2 * b := by simp; ring
    rw [hkerΨ, hd] at hrn
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))
  choose g hg using fun j : Fin b => hΨ_surj (Pi.single j 1)
  have heg : ∀ i j : Fin b, hyperbolicPolar (ZMod 2) b (e i) (g j) = if i = j then 1 else 0 := fun i j => by
    simpa [Ψ, Pi.single_apply, eq_comm] using congrFun (hg j) i
  let f : Fin b → (Fin b → ZMod 2) × (Fin b → ZMod 2) := fun j =>
    g j + ∑ i ∈ Finset.univ.filter (fun i : Fin b => i < j), hyperbolicPolar (ZMod 2) b (g i) (g j) • e i
  have hef : ∀ k j : Fin b, hyperbolicPolar (ZMod 2) b (e k) (f j) = if k = j then 1 else 0 := fun k j => by
    simp only [f, map_add, map_sum, map_smul, smul_eq_mul, heg]
    rw [Finset.sum_eq_zero fun i _ => by rw [hiso (he_mem k) (e i) (he_mem i), mul_zero], add_zero]
  have hpol_self0 : ∀ v : (Fin b → ZMod 2) × (Fin b → ZMod 2), hyperbolicPolar (ZMod 2) b v v = 0 := fun v => by
    rw [hyperbolicPolar_self, two_mul]; exact f2_add_self _
  have hff : ∀ k j : Fin b, hyperbolicPolar (ZMod 2) b (f k) (f j) = 0 := by
    have hlt : ∀ k j : Fin b, k < j → hyperbolicPolar (ZMod 2) b (f k) (f j) = 0 := fun k j hkj => by
      have hzero : ∀ x : Fin b, ∑ x1 ∈ Finset.univ.filter (fun i : Fin b => i < k),
          hyperbolicPolar (ZMod 2) b (g x1) (g k) * hyperbolicPolar (ZMod 2) b (e x1) (e x) = 0 := fun x =>
        Finset.sum_eq_zero fun x1 _ => by rw [hiso (he_mem x1) (e x) (he_mem x), mul_zero]
      have h1 : hyperbolicPolar (ZMod 2) b (f k) (f j) =
          hyperbolicPolar (ZMod 2) b (g k) (g j) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin b => i < j), hyperbolicPolar (ZMod 2) b (g i) (g j) * hyperbolicPolar (ZMod 2) b (g k) (e i) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin b => i < k), hyperbolicPolar (ZMod 2) b (g i) (g k) * hyperbolicPolar (ZMod 2) b (e i) (g j) := by
        simp only [f, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul, hzero, add_zero]; ring
      rw [h1]
      have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin b => i < j),
          hyperbolicPolar (ZMod 2) b (g i) (g j) * hyperbolicPolar (ZMod 2) b (g k) (e i) =
          hyperbolicPolar (ZMod 2) b (g k) (g j) := by
        rw [Finset.sum_eq_single k]
        · rw [hyperbolicPolar_symm (g k) (e k), heg k k]; simp
        · intro i _ hik; rw [hyperbolicPolar_symm (g k) (e i), heg i k]; simp [hik]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkj⟩) h
      have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin b => i < k),
          hyperbolicPolar (ZMod 2) b (g i) (g k) * hyperbolicPolar (ZMod 2) b (e i) (g j) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hij : i ≠ j := ne_of_lt (lt_trans (Finset.mem_filter.mp hi).2 hkj); rw [heg i j]; simp [hij]
      rw [hs1, hs2, add_zero]; exact f2_add_self _
    intro k j; rcases lt_trichotomy k j with h | rfl | h
    · exact hlt k j h
    · exact hpol_self0 (f k)
    · rw [hyperbolicPolar_symm]; exact hlt j k h
  let f' : Fin b → (Fin b → ZMod 2) × (Fin b → ZMod 2) := fun j => f j + hyperbolicQ (ZMod 2) b (p + f j) • e j
  have hef' : ∀ k j : Fin b, hyperbolicPolar (ZMod 2) b (e k) (f' j) = if k = j then 1 else 0 := fun k j => by
    simp only [f', map_add, map_smul, smul_eq_mul, hef, hiso (he_mem k) (e j) (he_mem j), mul_zero, add_zero]
  have hff' : ∀ k j : Fin b, hyperbolicPolar (ZMod 2) b (f' k) (f' j) = 0 := fun k j => by
    by_cases hkj : k = j
    · subst hkj; exact hpol_self0 (f' k)
    · simp only [f', map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hff k j, hiso (he_mem k) (e j) (he_mem j), hef k j, hkj, ↓reduceIte, mul_zero, add_zero, zero_add]
      rw [hyperbolicPolar_symm, hef j k]; simp [Ne.symm hkj]
  have hQf' : ∀ j : Fin b, hyperbolicQ (ZMod 2) b (p + f' j) = 0 := fun j => by
    let c := hyperbolicQ (ZMod 2) b (p + f j)
    have hpe : hyperbolicPolar (ZMod 2) b p (e j) + hyperbolicQ (ZMod 2) b (e j) = 0 := by
      have h := hQ (e j) (he_mem j); rw [hyperbolicQ_add, hQp, zero_add] at h; exact h
    have hc2 : c * c = c := by rcases zmod2_cases c with h | h <;> rw [h] <;> decide
    rw [show p + f' j = (p + f j) + c • e j by simp only [f', c]; abel,
      hyperbolicQ_add, hyperbolicQ_smul, map_add, LinearMap.add_apply, map_smul, smul_eq_mul,
      map_smul, smul_eq_mul, hyperbolicPolar_symm (f j) (e j), hef j j]
    simp only [↓reduceIte, mul_one, hc2]
    have h1 : c * hyperbolicPolar (ZMod 2) b p (e j) + c * hyperbolicQ (ZMod 2) b (e j) = 0 := by
      rw [← mul_add, hpe, mul_zero]
    linear_combination h1 + f2_add_self c
  let Φlin : ((Fin b → ZMod 2) × (Fin b → ZMod 2)) →ₗ[ZMod 2] ((Fin b → ZMod 2) × (Fin b → ZMod 2)) :=
    { toFun := fun w => ∑ i : Fin b, w.1 i • e i + ∑ j : Fin b, w.2 j • f' j
      map_add' := fun a c => by
        change ∑ i : Fin b, (a.1 i + c.1 i) • e i + ∑ j : Fin b, (a.2 j + c.2 j) • f' j = _
        simp only [add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun c w => by
        change ∑ i : Fin b, (c * w.1 i) • e i + ∑ j : Fin b, (c * w.2 j) • f' j =
          c • (∑ i : Fin b, w.1 i • e i + ∑ j : Fin b, w.2 j • f' j)
        simp only [mul_smul, ← Finset.smul_sum, smul_add] }
  have hΦ_inj : Function.Injective Φlin := by
    rw [injective_iff_map_eq_zero]; intro w hw; apply Prod.ext <;> funext k
    · have h := congrArg (hyperbolicPolar (ZMod 2) b (f' k)) hw
      simp only [Φlin, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, smul_eq_mul,
        map_zero, hff', mul_zero, Finset.sum_const_zero, add_zero] at h
      have hs : ∑ i : Fin b, w.1 i * hyperbolicPolar (ZMod 2) b (f' k) (e i) = w.1 k := by
        rw [Finset.sum_eq_single k]
        · rw [hyperbolicPolar_symm, hef' k k]; simp
        · intro i _ hik; rw [hyperbolicPolar_symm, hef' i k]; simp [hik]
        · intro hm; exact absurd (Finset.mem_univ k) hm
      rwa [hs] at h
    · have h := congrArg (hyperbolicPolar (ZMod 2) b (e k)) hw
      simp only [Φlin, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, smul_eq_mul,
        map_zero, hiso (he_mem k) (e _) (he_mem _), mul_zero, Finset.sum_const_zero, zero_add] at h
      have hs : ∑ j : Fin b, w.2 j * hyperbolicPolar (ZMod 2) b (e k) (f' j) = w.2 k := by
        rw [Finset.sum_eq_single k]
        · rw [hef' k k]; simp
        · intro j _ hjk; rw [hef' k j]; simp [Ne.symm hjk]
        · intro hm; exact absurd (Finset.mem_univ k) hm
      rwa [hs] at h
  let Φ := LinearEquiv.ofBijective Φlin ⟨hΦ_inj, LinearMap.injective_iff_surjective.mp hΦ_inj⟩
  refine ⟨Φ, fun w => ?_⟩
  have hQ_sum_f' : ∀ (S : Finset (Fin b)) (y : Fin b → ZMod 2),
      hyperbolicQ (ZMod 2) b (p + ∑ j ∈ S, y j • f' j) = 0 := fun S y => by
    induction S using Finset.induction_on with
    | empty => simpa using hQp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, show p + (y a • f' a + ∑ j ∈ s, y j • f' j) =
        (p + ∑ j ∈ s, y j • f' j) + y a • f' a by abel, hyperbolicQ_add, ih, zero_add]
      have hpol_s : hyperbolicPolar (ZMod 2) b (p + ∑ j ∈ s, y j • f' j) (y a • f' a) =
          y a * hyperbolicPolar (ZMod 2) b p (f' a) := by
        simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul, hff', mul_zero, Finset.sum_const_zero, add_zero]
      rw [hpol_s, hyperbolicQ_smul]; rcases zmod2_cases (y a) with hy | hy
      · simp [hy]
      · rw [hy, one_mul, one_mul, one_mul]; have h := hQf' a; rw [hyperbolicQ_add, hQp, zero_add] at h; exact h
  let u := ∑ i : Fin b, w.1 i • e i; let v := ∑ j : Fin b, w.2 j • f' j
  have hQu : hyperbolicQ (ZMod 2) b (p + u) = 0 := hQ u (Submodule.sum_mem Wref fun i _ => Wref.smul_mem _ (he_mem i))
  have hQv : hyperbolicQ (ZMod 2) b (p + v) = 0 := hQ_sum_f' Finset.univ w.2
  have hQadd_p : hyperbolicQ (ZMod 2) b (p + (u + v)) =
      hyperbolicQ (ZMod 2) b (p + u) + hyperbolicQ (ZMod 2) b (p + v) +
      hyperbolicQ (ZMod 2) b p + hyperbolicPolar (ZMod 2) b u v := by
    have h1 := hyperbolicQ_add (p + u) v; have h2 := hyperbolicQ_add p v
    rw [show p + (u + v) = (p + u) + v by abel, h1, map_add, LinearMap.add_apply, h2]
    linear_combination -f2_add_self (hyperbolicQ (ZMod 2) b p)
  change hyperbolicQ (ZMod 2) b (p + (u + v)) = dotProduct w.1 w.2
  rw [hQadd_p, hQu, hQv, hQp, zero_add, zero_add, zero_add]
  simp only [u, v, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hef', dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hji; simp [hji]
  · intro hm; exact absurd (Finset.mem_univ i) hm

/-- **`[FRONT A.6]` Universal `𝔽₂` Affine Sheet Maximal Extension (All `b ≥ 1`):**
EVERY affine sheet `z + W ⊆ Q_b⁻¹(0)` over `𝔽₂` extends to a `b`-dimensional maximal affine sheet
`z + W' ⊆ Q_b⁻¹(0)` with `W ≤ W'`! (Eliminates sub-dimensional sheets from all `𝔽₂` cover proofs!) -/
theorem hyperbolic_f2_affine_sheet_extends_to_dim_b {b : ℕ}
    (z : (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (W : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hQ : ∀ w ∈ W, hyperbolicQ (ZMod 2) b (z + w) = 0) :
    ∃ W' : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)),
      finrank (ZMod 2) W' = b ∧ W ≤ W' ∧ ∀ w ∈ W', hyperbolicQ (ZMod 2) b (z + w) = 0 := by
  have hQz : hyperbolicQ (ZMod 2) b z = 0 := by simpa using hQ 0 W.zero_mem
  let U0 := Submodule.span (ZMod 2) ({z} : Set ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
  have hU0 : ∀ u ∈ U0, hyperbolicQ (ZMod 2) b u = 0 := fun u hu => by
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    rw [hyperbolicQ_smul, hQz, mul_zero]
  obtain ⟨Wref, hdref, hle_ref, hQref⟩ := hyperbolic_linear_extends_to_max' U0 hU0
  have hz_ref : z ∈ Wref := hle_ref (Submodule.subset_span (Set.mem_singleton z))
  obtain ⟨Φ, hΦ⟩ := exists_shift_equiv_f2 z Wref hdref fun w hw => hQref (z + w) (Wref.add_mem hz_ref hw)
  let W1 := W.map Φ.symm.toLinearMap
  have hQW1 : ∀ w ∈ W1, hyperbolicQ (ZMod 2) b w = 0 := fun w hw => by
    rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
    change hyperbolicQ (ZMod 2) b (Φ.symm u) = 0
    rw [← hΦ (Φ.symm u), Φ.apply_symm_apply]; exact hQ u hu
  obtain ⟨W2, hd2, hle2, hQW2⟩ := hyperbolic_linear_extends_to_max' W1 hQW1
  refine ⟨W2.map Φ.toLinearMap, by rw [LinearEquiv.finrank_map_eq, hd2], ?_, ?_⟩
  · intro u hu
    have hu1 : Φ.symm u ∈ W2 := hle2 (Submodule.mem_map_of_mem hu)
    exact Submodule.mem_map.mpr ⟨Φ.symm u, hu1, Φ.apply_symm_apply u⟩
  · intro w hw
    rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
    change hyperbolicQ (ZMod 2) b (z + Φ u) = 0
    rw [hΦ u]; exact hQW2 u hu

private lemma exists_shift_parity_f2' {b : ℕ}
    (p : (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (Wref : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hd : finrank (ZMod 2) Wref = b)
    (hQ : ∀ w ∈ Wref, hyperbolicQ (ZMod 2) b (p + w) = 0) :
    ∃ fam : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)) → ℕ,
      ∀ W₁ W₂ : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)),
        finrank (ZMod 2) W₁ = b → finrank (ZMod 2) W₂ = b →
        (∀ w ∈ W₁, hyperbolicQ (ZMod 2) b (p + w) = 0) →
        (∀ w ∈ W₂, hyperbolicQ (ZMod 2) b (p + w) = 0) →
        finrank (ZMod 2) ↥(W₁ ⊓ W₂) % 2 = (b + fam W₁ + fam W₂) % 2 ∧ fam W₁ < 2 ∧ fam W₂ < 2 := by
  obtain ⟨Φ, hΦ⟩ := exists_shift_equiv_f2 p Wref hd hQ
  refine ⟨fun W => finrank (ZMod 2) ↥(W.map Φ.symm.toLinearMap ⊓ stdW0 (ZMod 2) b) % 2, fun W₁ W₂ hd₁ hd₂ hQ₁ hQ₂ => ?_⟩
  have hQ1' : ∀ w ∈ W₁.map Φ.symm.toLinearMap, hyperbolicQ (ZMod 2) b w = 0 := fun w hw => by
    rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
    change hyperbolicQ (ZMod 2) b (Φ.symm u) = 0; rw [← hΦ (Φ.symm u), Φ.apply_symm_apply]; exact hQ₁ u hu
  have hQ2' : ∀ w ∈ W₂.map Φ.symm.toLinearMap, hyperbolicQ (ZMod 2) b w = 0 := fun w hw => by
    rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
    change hyperbolicQ (ZMod 2) b (Φ.symm u) = 0; rw [← hΦ (Φ.symm u), Φ.apply_symm_apply]; exact hQ₂ u hu
  have hpar := hyperbolic_max_ts_inter_parity (W₁.map Φ.symm.toLinearMap) (W₂.map Φ.symm.toLinearMap)
    (by rw [LinearEquiv.finrank_map_eq, hd₁]) (by rw [LinearEquiv.finrank_map_eq, hd₂]) hQ1' hQ2'
  have hinf_eq : finrank (ZMod 2) ↥(W₁.map Φ.symm.toLinearMap ⊓ W₂.map Φ.symm.toLinearMap) = finrank (ZMod 2) ↥(W₁ ⊓ W₂) := by
    have hmap : (W₁ ⊓ W₂).map Φ.symm.toLinearMap = W₁.map Φ.symm.toLinearMap ⊓ W₂.map Φ.symm.toLinearMap := by
      ext x; simp only [Submodule.mem_map, Submodule.mem_inf]; constructor
      · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨u, h1, rfl⟩, ⟨u, h2, rfl⟩⟩
      · rintro ⟨⟨u1, h1, hu1⟩, ⟨u2, h2, hu2⟩⟩
        exact ⟨u1, ⟨h1, by rw [Φ.symm.injective (hu1.trans hu2.symm)]; exact h2⟩, hu1⟩
    rw [← hmap, LinearEquiv.finrank_map_eq]
  rw [hinf_eq] at hpar
  refine ⟨?_, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩
  dsimp only; omega

open Classical in
private lemma hyperbolic_f2_dir_mult_le' {b : ℕ} (hb : 1 ≤ b)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hdim : ∀ α ∈ I, finrank (ZMod 2) (W α) = b)
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (z α + w) = 0)
    (hcov : ∀ p : (Fin b → ZMod 2) × (Fin b → ZMod 2),
      hyperbolicQ (ZMod 2) b p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α))
    (v : (Fin b → ZMod 2) × (Fin b → ZMod 2)) (hv0 : v ≠ 0) :
    2 ^ (b - 1) + (I.filter fun α => v ∈ W α).card ≤ I.card := by
  classical
  let V := (Fin b → ZMod 2) × (Fin b → ZMod 2)
  let Ev : Finset V := Finset.univ.filter fun x =>
    hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = hyperbolicQ (ZMod 2) b v + 1
  have hEv_card : Ev.card = 2 ^ (2 * b - 2) := by
    rcases zmod2_cases (hyperbolicQ (ZMod 2) b v) with hQv | hQv
    · have heq : Ev = Finset.univ.filter fun x => hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x ≠ 0 := by
        ext x; simp only [Ev, hQv, zero_add, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_cases (hyperbolicPolar (ZMod 2) b v x) with h | h <;> simp [h]
      rw [heq]; have h := hyperbolic_outside_perp_card' (K := ZMod 2) hb v hQv hv0; rw [ZMod.card] at h; simpa using h
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have heq : Ev = Finset.univ.filter fun x => hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = 0 := by
        ext x; simp only [Ev, hQv, h11, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [heq]; let H := Finset.univ.filter fun x : V => hyperbolicPolar (ZMod 2) b v x = 0
      let H1 := Finset.univ.filter fun x : V => hyperbolicQ (ZMod 2) b x = 1 ∧ hyperbolicPolar (ZMod 2) b v x = 0
      have hpol_vv : hyperbolicPolar (ZMod 2) b v v = 0 := by rw [hyperbolicPolar_self, two_mul]; exact f2_add_self _
      have hbij : (Finset.univ.filter fun x : V =>
          hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = 0).card = H1.card :=
        Finset.card_bij (fun x _ => x + v)
          (fun x hx => by
            have hx' := (Finset.mem_filter.mp hx).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [hyperbolicQ_add, hx'.1, hQv, hyperbolicPolar_symm, hx'.2]; simp,
              by rw [map_add, hx'.2, hpol_vv, add_zero]⟩)
          (fun _ _ _ _ h => add_right_cancel h)
          (fun y hy => by
            have hy' := (Finset.mem_filter.mp hy).2
            exact ⟨y + v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [hyperbolicQ_add, hy'.1, hQv, hyperbolicPolar_symm, hy'.2, add_zero]; exact h11,
              by rw [map_add, hy'.2, hpol_vv, add_zero]⟩, by rw [add_assoc, f2_add_self v, add_zero]⟩)
      have hpart : (Finset.univ.filter fun x : V =>
          hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = 0).card + H1.card = H.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun x _ h1 h2 => by
          rw [h1.1] at h2; exact absurd h2.1 (by decide))]
        congr 1; ext x; simp only [H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_cases (hyperbolicQ (ZMod 2) b x) with h | h <;> simp [h]
      have hH_card : H.card = 2 ^ (2 * b - 1) := by
        let L : V →ₗ[ZMod 2] ZMod 2 := hyperbolicPolar (ZMod 2) b v
        have hL_ne : L ≠ 0 := fun h0 => hv0 (hyperbolicPolar_nondegen v fun x => congrArg (fun f => f x) h0)
        have hL_surj : Function.Surjective L := by
          have hex : ∃ w, L w ≠ 0 := by by_contra h; push Not at h; exact hL_ne (LinearMap.ext h)
          obtain ⟨w, hw⟩ := hex; intro c; exact ⟨(c * (L w)⁻¹) • w, by simp [mul_assoc, inv_mul_cancel₀ hw]⟩
        have hker : finrank (ZMod 2) (LinearMap.ker L) = 2 * b - 1 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker L
          have hV : finrank (ZMod 2) V = 2 * b := by simp [V]; ring
          rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_self] at hrn; omega
        have h1 : H.card = Fintype.card (LinearMap.ker L) := by
          rw [Fintype.card_subtype]; refine congrArg Finset.card (Finset.ext fun x => ?_)
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker, L]
        rw [h1, Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L), hker, ZMod.card]
      have hpow : 2 ^ (2 * b - 1) = 2 * 2 ^ (2 * b - 2) := by
        conv_lhs => rw [show 2 * b - 1 = (2 * b - 2) + 1 by omega, pow_succ']
      rw [← hbij, hH_card, hpow] at hpart
      have hcard_eq : (Finset.univ.filter fun x : V =>
          hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = 0).card = 2 ^ (2 * b - 2) := by
        omega
      exact hcard_eq
  let Iout : Finset ι := I.filter fun α => v ∉ W α
  have hEv_cov : Ev ⊆ Iout.biUnion fun α => Ev.filter fun x => x ∈ affineSheetSet (z α) (W α) := fun x hx => by
    have hx' := (Finset.mem_filter.mp hx).2; obtain ⟨α, hαI, hxS⟩ := hcov x hx'.1
    have hnot : v ∉ W α := fun hvW => by
      have hxv : (x + v) - z α ∈ W α := by rw [show (x + v) - z α = (x - z α) + v by abel]; exact (W α).add_mem hxS hvW
      have hQxv : hyperbolicQ (ZMod 2) b (x + v) = 0 := by have h := hin α hαI _ hxv; rwa [add_sub_cancel] at h
      rw [hyperbolicQ_add, hx'.1, zero_add, hyperbolicPolar_symm, hx'.2] at hQxv
      exact absurd (show (1 : ZMod 2) = 0 by linear_combination hQxv - f2_add_self (hyperbolicQ (ZMod 2) b v)) (by decide)
    exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_filter.mpr ⟨hαI, hnot⟩, Finset.mem_filter.mpr ⟨hx, hxS⟩⟩
  have hhit_le : ∀ α ∈ Iout, (Ev.filter fun x => x ∈ affineSheetSet (z α) (W α)).card ≤ 2 ^ (b - 1) := fun α hα => by
    have hα' := Finset.mem_filter.mp hα
    have hiso := (hyperbolic_const_sheet_totally_isotropic (z α) (W α) 0 (hin α hα'.1)).1
    have hdb : finrank (ZMod 2) (W α) = b := hdim α hα'.1
    have hperp : hypPerp (W α) = W α :=
      (Submodule.eq_of_le_of_finrank_eq hiso (by have := finrank_add_finrank_hypPerp (W α); omega)).symm
    let L : W α →ₗ[ZMod 2] ZMod 2 := (hyperbolicPolar (ZMod 2) b v).comp (W α).subtype
    have hL_ne : L ≠ 0 := fun h0 => hα'.2 (hperp ▸ fun w hw => congrArg (fun f => f ⟨w, hw⟩) h0)
    have hL_surj : Function.Surjective L := by
      have hex : ∃ w : W α, L w ≠ 0 := by by_contra h; push Not at h; exact hL_ne (LinearMap.ext h)
      obtain ⟨w, hw⟩ := hex; intro c; exact ⟨(c * (L w)⁻¹) • w, by simp [mul_assoc, inv_mul_cancel₀ hw]⟩
    have hker : finrank (ZMod 2) (LinearMap.ker L) = b - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_self, hdb] at hrn; omega
    let c0 : ZMod 2 := hyperbolicQ (ZMod 2) b v + 1 - hyperbolicPolar (ZMod 2) b v (z α)
    obtain ⟨w₀, hw₀⟩ := hL_surj c0
    have hsub : (Ev.filter fun x => x ∈ affineSheetSet (z α) (W α)).card ≤
        (Finset.univ.filter fun w : W α => L w = c0).card :=
      Finset.card_le_card_of_injOn (fun x => if h : x ∈ affineSheetSet (z α) (W α) then ⟨x - z α, h⟩ else (0 : W α))
        (fun x hx => by
          have hx' := Finset.mem_filter.mp hx; have hxE := (Finset.mem_filter.mp hx'.1).2
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hx'.2, ↓reduceDIte]
          change hyperbolicPolar (ZMod 2) b v (x - z α) = c0; rw [map_sub, hxE.2])
        (fun x₁ hx₁ x₂ hx₂ hEq => by
          have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
          simp only [h1, h2, ↓reduceDIte] at hEq; exact sub_left_inj.mp (congrArg Subtype.val hEq))
    have hfib : (Finset.univ.filter fun w : W α => L w = c0).card = 2 ^ (b - 1) := by
      have hbij : (Finset.univ.filter fun w : W α => L w = c0) =
          (Finset.univ.filter fun w : W α => L w = 0).image (fun u => u + w₀) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hw => ⟨w - w₀, by rw [map_sub, hw, hw₀, sub_self], sub_add_cancel w w₀⟩,
          fun ⟨u, hu, hEq⟩ => by rw [← hEq, map_add, hu, zero_add, hw₀]⟩
      have hker_card : (Finset.univ.filter fun w : W α => L w = 0).card = Fintype.card (LinearMap.ker L) := by
        rw [Fintype.card_subtype]; refine congrArg Finset.card (Finset.ext fun w => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker]
      rw [hbij, Finset.card_image_of_injective _ (add_left_injective w₀), hker_card,
        Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L), hker, ZMod.card]
    omega
  have hmul : 2 ^ (2 * b - 2) ≤ Iout.card * 2 ^ (b - 1) := calc
    2 ^ (2 * b - 2) = Ev.card := hEv_card.symm
    _ ≤ (Iout.biUnion fun α => Ev.filter fun x => x ∈ affineSheetSet (z α) (W α)).card := Finset.card_le_card hEv_cov
    _ ≤ ∑ α ∈ Iout, (Ev.filter fun x => x ∈ affineSheetSet (z α) (W α)).card := Finset.card_biUnion_le
    _ ≤ ∑ _α ∈ Iout, 2 ^ (b - 1) := Finset.sum_le_sum hhit_le
    _ = Iout.card * 2 ^ (b - 1) := by simp
  rw [show 2 ^ (2 * b - 2) = 2 ^ (b - 1) * 2 ^ (b - 1) by rw [← pow_add]; congr 1; omega] at hmul
  have hIout_ge := Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hpart := card_filter_add_not' I (fun α => v ∈ W α)
  change (I.filter fun α => v ∈ W α).card + Iout.card = I.card at hpart; omega

private def phiW (m : ℕ) : ℕ :=
  2 * m * (m - 1) - (m / 2) * (m / 2 - 1) - ((m + 1) / 2) * ((m + 1) / 2 - 1)

private def epM (m : ℕ) : ℕ :=
  (m / 2) * (m / 2 - 1) / 2 + ((m + 1) / 2) * ((m + 1) / 2 - 1) / 2

private lemma two_mul_phiW (m : ℕ) : 2 * phiW m = 3 * m * m - 2 * m - m % 2 := by
  unfold phiW; rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : (t + t) / 2 = t := by omega
    have h2 : (t + t + 1) / 2 = t := by omega
    have h3 : (t + t) % 2 = 0 := by omega
    rw [h1, h2, h3]; cases t with | zero => simp | succ x =>
      have hx1 : x + 1 + (x + 1) - 1 = 2 * x + 1 := by omega
      have hZ : ((2 * (2 * (x + 1 + (x + 1)) * (x + 1 + (x + 1) - 1) - (x + 1) * x - (x + 1) * x) : ℕ) : ℤ) =
          ((3 * (x + 1 + (x + 1)) * (x + 1 + (x + 1)) - 2 * (x + 1 + (x + 1)) - 0 : ℕ) : ℤ) := by
        rw [hx1]
        have ha : (x + 1) * x + (x + 1) * x ≤ 2 * (x + 1 + (x + 1)) * (2 * x + 1) := by nlinarith
        have hb : 2 * (x + 1 + (x + 1)) ≤ 3 * (x + 1 + (x + 1)) * (x + 1 + (x + 1)) := by nlinarith
        rw [Nat.sub_sub, Nat.cast_mul, Nat.cast_sub ha, Nat.sub_zero, Nat.cast_sub hb]
        push_cast; ring
      exact_mod_cast hZ
  · have h1 : (2 * t + 1) / 2 = t := by omega
    have h2 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    have h3 : (2 * t + 1) % 2 = 1 := by omega
    rw [h1, h2, h3]; cases t with | zero => simp | succ x =>
      have hx1 : 2 * (x + 1) + 1 - 1 = 2 * x + 2 := by omega
      have hZ : ((2 * (2 * (2 * (x + 1) + 1) * (2 * (x + 1) + 1 - 1) - (x + 1) * x - (x + 2) * (x + 1)) : ℕ) : ℤ) =
          ((3 * (2 * (x + 1) + 1) * (2 * (x + 1) + 1) - 2 * (2 * (x + 1) + 1) - 1 : ℕ) : ℤ) := by
        rw [hx1]
        have ha : (x + 1) * x + (x + 2) * (x + 1) ≤ 2 * (2 * (x + 1) + 1) * (2 * x + 2) := by nlinarith
        have hb : 2 * (2 * (x + 1) + 1) + 1 ≤ 3 * (2 * (x + 1) + 1) * (2 * (x + 1) + 1) := by nlinarith
        rw [Nat.sub_sub, Nat.sub_sub, Nat.cast_mul, Nat.cast_sub ha, Nat.cast_sub hb]
        push_cast; ring
      exact_mod_cast hZ

private lemma phiW_ge_same_opp (g l : ℕ) :
    g * (g - 1) + l * (l - 1) + 2 * (2 * g * l) ≤ phiW (g + l) := by
  have h1 : 2 * (g * (g - 1) + l * (l - 1) + 2 * (2 * g * l)) ≤ 2 * phiW (g + l) := by
    rw [two_mul_phiW]
    have hsub : 2 * (g + l) + (g + l) % 2 ≤ 3 * (g + l) * (g + l) := by
      cases hgl : g + l with | zero => simp | succ x => nlinarith [Nat.mod_lt (x + 1) (by omega : 0 < 2)]
    have hcase : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * (n : ℤ) - (n : ℤ) := fun n => by
      cases n with | zero => simp | succ x => simp [Nat.cast_add]; ring
    have hmod : (((g + l) % 2 : ℕ) : ℤ) ≤ ((g : ℤ) - (l : ℤ)) ^ 2 := by
      by_cases heq : g = l
      · subst heq; simp [show (g + g) % 2 = 0 by omega]
      · have h1 : (1 : ℤ) ≤ ((g : ℤ) - (l : ℤ)) ^ 2 := by
          have : (g : ℤ) - (l : ℤ) ≠ 0 := by omega
          rcases lt_or_gt_of_ne this with h | h <;> nlinarith
        have h2 : (((g + l) % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (by omega : (g + l) % 2 ≤ 1)
        linarith
    have hZ : ((2 * (g * (g - 1) + l * (l - 1) + 2 * (2 * g * l)) : ℕ) : ℤ) ≤
        ((3 * (g + l) * (g + l) - 2 * (g + l) - (g + l) % 2 : ℕ) : ℤ) := by
      rw [Nat.sub_sub, Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_add, Nat.cast_add, hcase g, hcase l, Nat.cast_add]
      have hid : ((3 * (g + l) * (g + l) : ℕ) : ℤ) - ((2 * (g + l) : ℕ) : ℤ) -
          ((2 : ℕ) : ℤ) * (((g : ℤ) * (g : ℤ) - (g : ℤ)) + ((l : ℤ) * (l : ℤ) - (l : ℤ)) +
          ((2 * (2 * g * l) : ℕ) : ℤ)) = ((g : ℤ) - (l : ℤ)) ^ 2 := by push_cast; ring
      linarith
    exact_mod_cast hZ
  omega

private lemma epM_le_same_pairs (g l : ℕ) :
    2 * epM (g + l) ≤ g * (g - 1) + l * (l - 1) := by
  have heven : ∀ t : ℕ, 2 * (t * (t - 1) / 2) = t * (t - 1) := fun t =>
    Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd
  unfold epM; rw [mul_add, heven, heven]
  have hcase : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * (n : ℤ) - (n : ℤ) := fun n => by
    cases n with | zero => simp | succ x => simp [Nat.cast_add]; ring
  have hZ : ((((g + l) / 2) * ((g + l) / 2 - 1) + ((g + l + 1) / 2) * ((g + l + 1) / 2 - 1) : ℕ) : ℤ) ≤
      ((g * (g - 1) + l * (l - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_add, hcase, hcase, hcase g, hcase l]
    have hsum : (((g + l) / 2 : ℕ) : ℤ) + (((g + l + 1) / 2 : ℕ) : ℤ) = (g : ℤ) + (l : ℤ) := by
      exact_mod_cast (by omega : (g + l) / 2 + (g + l + 1) / 2 = g + l)
    have hd1 : (((g + l + 1) / 2 : ℕ) : ℤ) ≤ (((g + l) / 2 : ℕ) : ℤ) + 1 := by
      exact_mod_cast (by omega : (g + l + 1) / 2 ≤ (g + l) / 2 + 1)
    have hd0 : (((g + l) / 2 : ℕ) : ℤ) ≤ (((g + l + 1) / 2 : ℕ) : ℤ) := by
      exact_mod_cast (by omega : (g + l) / 2 ≤ (g + l + 1) / 2)
    by_cases hgl : g = l
    · subst hgl
      have h1 : (g + g) / 2 = g := by omega
      have h2 : (g + g + 1) / 2 = g := by omega
      rw [h1, h2]
    · have hge1 : (1 : ℤ) ≤ ((g : ℤ) - (l : ℤ)) ^ 2 := by
        have : (g : ℤ) - (l : ℤ) ≠ 0 := by omega
        rcases lt_or_gt_of_ne this with h | h <;> nlinarith
      nlinarith
  exact_mod_cast hZ

private lemma four_mul_epM_ge (M : ℕ) : M * (M - 2) ≤ 4 * epM M := by
  have heven : ∀ t : ℕ, 2 * (t * (t - 1) / 2) = t * (t - 1) := fun t =>
    Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd
  have h4 : 4 * epM M = 2 * ((M / 2) * (M / 2 - 1) + ((M + 1) / 2) * ((M + 1) / 2 - 1)) := by
    rw [show 4 * epM M = 2 * (2 * epM M) by ring]; unfold epM; rw [mul_add, heven, heven]
  rw [h4]
  rcases Nat.even_or_odd M with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : (t + t) / 2 = t := by omega
    have h2 : (t + t + 1) / 2 = t := by omega
    rw [h1, h2]; cases t with | zero => simp | succ x =>
      have : (x + 1 + (x + 1)) * (x + 1 + (x + 1) - 2) = 4 * (x + 1) * x := by
        rw [show x + 1 + (x + 1) - 2 = 2 * x by omega]; ring
      rw [this, show x + 1 - 1 = x by omega]; nlinarith
  · have h1 : (2 * t + 1) / 2 = t := by omega
    have h2 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    rw [h1, h2]; cases t with | zero => simp | succ x =>
      have : (2 * (x + 1) + 1) * (2 * (x + 1) + 1 - 2) = (2 * x + 3) * (2 * x + 1) := by
        rw [show 2 * (x + 1) + 1 - 2 = 2 * x + 1 by omega]; ring
      rw [this, show x + 1 - 1 = x by omega, show x + 1 + 1 - 1 = x + 1 by omega]; nlinarith

open Classical in
/-- Canonical extended dim-`b` cover invariants for ANY dim-`b` affine cover of `Q_{2k+1}⁻¹(0)` over `𝔽₂`.
Returns `F0` and `m` existentially so downstream callers treat `F0` as an opaque `Finset` (zero
`Finset.univ` unfolding at concrete `k = 2, 3, 4`). -/
private lemma f2_odd_cover_core {k : ℕ} (hk : 1 ≤ k) {ι : Type*} (I : Finset ι)
    (z : ι → (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2)))
    (hdim : ∀ α ∈ I, finrank (ZMod 2) (W α) = 2 * k + 1)
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) (2 * k + 1) (z α + w) = 0)
    (hcov : ∀ p : (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2),
      hyperbolicQ (ZMod 2) (2 * k + 1) p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    let K2 := 2 ^ (2 * k); let n := I.card; let s := n - K2
    ∃ (F0 : Finset ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2)))
      (m : ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2)) → ℕ),
      (∀ p, p ∈ F0 ↔ hyperbolicQ (ZMod 2) (2 * k + 1) p = 0) ∧
      (∀ p, m p = (I.filter fun α => p ∈ affineSheetSet (z α) (W α)).card) ∧
      K2 + 1 ≤ n ∧
      F0.card = K2 * (2 * K2 + 1) ∧
      (∀ p ∈ F0, 1 ≤ m p) ∧
      (∑ p ∈ F0, m p = n * (2 * K2)) ∧
      (∑ p ∈ F0, (m p - 1) = (2 * s - 1) * K2) ∧
      (2 * n * (n - 1) ≤ ∑ p ∈ F0, phiW (m p)) ∧
      (∀ p₀ ∈ F0, 2 * epM (m p₀) ≤ s * ((2 * s - 1) * K2 - (m p₀ - 1))) ∧
      (∀ p ∈ F0, ∀ q ∈ F0.erase p,
        (I.filter fun α => p ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z α) (W α)).card ≤ s) := by
  classical
  let b := 2 * k + 1; let K2 := 2 ^ (2 * k); let n := I.card; let s := n - K2
  let V := (Fin b → ZMod 2) × (Fin b → ZMod 2)
  let F0 : Finset V := Finset.univ.filter fun p => hyperbolicQ (ZMod 2) b p = 0
  have hF0_mem : ∀ p : V, p ∈ F0 ↔ hyperbolicQ (ZMod 2) b p = 0 := fun p => by
    simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and]
  let m : V → ℕ := fun p => (I.filter fun α => p ∈ affineSheetSet (z α) (W α)).card
  have hF0_card : F0.card = K2 * (2 * K2 + 1) := by
    have h := hyperbolic_fiber0_card_general (K := ZMod 2) (b := b) (by omega)
    rw [ZMod.card, show b - 1 = 2 * k by omega, show 2 ^ b = 2 * K2 by rw [show b = 2 * k + 1 by rfl, pow_succ'],
      show 2 * K2 + 2 - 1 = 2 * K2 + 1 by omega] at h
    rw [← h]; refine congrArg Finset.card (Finset.ext fun p => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hF0_mem p
  have hm_ge1 : ∀ p ∈ F0, 1 ≤ m p := fun p hp => by
    obtain ⟨α, hα, hpα⟩ := hcov p ((hF0_mem p).mp hp)
    exact Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, hpα⟩⟩
  have hsum_m : ∑ p ∈ F0, m p = n * (2 * K2) := by
    rw [sum_mult_eq']
    have heach : ∀ α ∈ I, (F0.filter fun p => p ∈ affineSheetSet (z α) (W α)).card = 2 * K2 := fun α hα => by
      have heq : F0.filter (fun p => p ∈ affineSheetSet (z α) (W α)) =
          Finset.univ.filter (fun p => p ∈ affineSheetSet (z α) (W α)) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF0_mem]
        exact ⟨fun h => h.2, fun hp => ⟨by have := hin α hα (p - z α) hp; rwa [add_sub_cancel] at this, hp⟩⟩
      rw [heq, card_affineSheet', ZMod.card, hdim α hα, pow_succ']
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
  have hK2_pos : 0 < K2 := Nat.pow_pos (by omega)
  have hn_ge : K2 + 1 ≤ n := by
    have h1 : F0.card ≤ ∑ p ∈ F0, m p := by
      rw [show F0.card = ∑ _p ∈ F0, 1 by simp]; exact Finset.sum_le_sum hm_ge1
    rw [hF0_card, hsum_m] at h1
    have h2 : (2 * K2 + 1) * K2 ≤ (2 * n) * K2 := by nlinarith
    have h3 := Nat.le_of_mul_le_mul_right h2 hK2_pos; omega
  have hsum_ex : ∑ p ∈ F0, (m p - 1) = (2 * s - 1) * K2 := by
    have hadd : ∑ p ∈ F0, (m p - 1) + F0.card = ∑ p ∈ F0, m p := by
      rw [show F0.card = ∑ _p ∈ F0, 1 by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (hm_ge1 p hp)
    rw [hF0_card, hsum_m] at hadd
    have hEq : n * (2 * K2) = (2 * s - 1) * K2 + K2 * (2 * K2 + 1) := by
      have hns : n = K2 + s := by omega
      have hs1 : 1 ≤ s := by omega
      have hZ : (((K2 + s) * (2 * K2) : ℕ) : ℤ) = (((2 * s - 1) * K2 + K2 * (2 * K2 + 1) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * s)]; ring
      rw [hns]; exact_mod_cast hZ
    omega
  have hpair_dir : ∀ p ∈ F0, ∀ q ∈ F0.erase p,
      (I.filter fun α => p ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z α) (W α)).card ≤ s := fun p _ q hq => by
    have hne : q - p ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hq)
    have hdir := hyperbolic_f2_dir_mult_le' (by omega) I z W hdim hin hcov (q - p) hne
    rw [show b - 1 = 2 * k by omega] at hdir
    have hsub : (I.filter fun α => p ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z α) (W α)) ⊆
        (I.filter fun α => q - p ∈ W α) := fun α hα => by
      have hα' := Finset.mem_filter.mp hα
      refine Finset.mem_filter.mpr ⟨hα'.1, ?_⟩
      rw [show q - p = (q - z α) - (p - z α) by abel]
      exact (W α).sub_mem hα'.2.2 hα'.2.1
    have hle := Finset.card_le_card hsub; change K2 + (I.filter fun α => q - p ∈ W α).card ≤ n at hdir; omega
  have hphi_lb : 2 * n * (n - 1) ≤ ∑ p ∈ F0, phiW (m p) := by
    let wt : ι → ι → ℕ := fun α β => if finrank (ZMod 2) ↥(W α ⊓ W β) % 2 = 1 then 1 else 2
    have hpair_ge2 : ∀ α ∈ I, ∀ β ∈ I.erase α,
        2 ≤ wt α β * (F0.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)).card := fun α hα β hβ => by
      have hβI := Finset.mem_of_mem_erase hβ
      obtain ⟨p₀, hp₀α, hp₀β⟩ := hyperbolic_dim_b_sheets_nonempty_inter_general (z α) (z β) (W α) (W β)
        (hdim α hα) (hdim β hβI) (hin α hα) (hin β hβI)
      have hinter : (F0.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)).card =
          2 ^ finrank (ZMod 2) ↥(W α ⊓ W β) := by
        have hEq : (F0.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)) =
            Finset.univ.filter fun p => p ∈ affineSheetSet p₀ (W α ⊓ W β) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF0_mem]
          change (hyperbolicQ (ZMod 2) b p = 0 ∧ p - z α ∈ W α ∧ p - z β ∈ W β) ↔
            (p - p₀ ∈ W α ∧ p - p₀ ∈ W β)
          constructor
          · rintro ⟨_, h1, h2⟩
            exact ⟨by rw [show p - p₀ = (p - z α) - (p₀ - z α) by abel]; exact (W α).sub_mem h1 hp₀α,
              by rw [show p - p₀ = (p - z β) - (p₀ - z β) by abel]; exact (W β).sub_mem h2 hp₀β⟩
          · rintro ⟨h1, h2⟩
            have hpα : p - z α ∈ W α := by rw [show p - z α = (p - p₀) + (p₀ - z α) by abel]; exact (W α).add_mem h1 hp₀α
            have hpβ : p - z β ∈ W β := by rw [show p - z β = (p - p₀) + (p₀ - z β) by abel]; exact (W β).add_mem h2 hp₀β
            exact ⟨by have h := hin α hα (p - z α) hpα; rwa [add_sub_cancel] at h, hpα, hpβ⟩
        rw [hEq, card_affineSheet', ZMod.card]
      rw [hinter]; dsimp only [wt]; split_ifs with hodd
      · have h1 : 1 ≤ finrank (ZMod 2) ↥(W α ⊓ W β) := by omega
        have hpow : 2 ^ 1 ≤ 2 ^ finrank (ZMod 2) ↥(W α ⊓ W β) := Nat.pow_le_pow_right (by omega) h1
        omega
      · have hpow : 1 ≤ 2 ^ finrank (ZMod 2) ↥(W α ⊓ W β) := Nat.one_le_pow _ 2 (by omega)
        omega
    have hsum_swap : ∑ α ∈ I, ∑ β ∈ I.erase α,
        wt α β * (F0.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)).card =
        ∑ p ∈ F0, ∑ α ∈ I.filter (fun α => p ∈ affineSheetSet (z α) (W α)),
          ∑ β ∈ (I.filter (fun α => p ∈ affineSheetSet (z α) (W α))).erase α, wt α β := by
      have h1 : ∀ α ∈ I, ∀ β ∈ I.erase α,
          wt α β * (F0.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)).card =
          ∑ p ∈ F0, if p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β) then wt α β else 0 := fun α _ β _ => by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ => h1 α hα β hβ]
      rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      let Ip := I.filter fun α => p ∈ affineSheetSet (z α) (W α)
      have hstep : ∀ α ∈ Ip, ∑ β ∈ I.erase α, (if p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β) then wt α β else 0) =
          ∑ β ∈ Ip.erase α, wt α β := fun α hα => by
        have hαp := (Finset.mem_filter.mp hα).2
        have hfil : (I.erase α).filter (fun β => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)) = Ip.erase α := by
          ext β; simp only [Ip, Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨hne, hβI⟩, _, hβp⟩ => ⟨hne, hβI, hβp⟩, fun ⟨hne, hβI, hβp⟩ => ⟨⟨hne, hβI⟩, hαp, hβp⟩⟩
        rw [← Finset.sum_filter, hfil]
      symm; rw [← Finset.sum_congr rfl hstep]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun α hαI hαnot => ?_
      have hnotp : p ∉ affineSheetSet (z α) (W α) := fun hpα => hαnot (Finset.mem_filter.mpr ⟨hαI, hpα⟩)
      exact Finset.sum_eq_zero fun _ _ => by simp [hnotp]
    have hpt_le : ∀ p ∈ F0,
        ∑ α ∈ I.filter (fun α => p ∈ affineSheetSet (z α) (W α)),
          ∑ β ∈ (I.filter (fun α => p ∈ affineSheetSet (z α) (W α))).erase α, wt α β ≤ phiW (m p) := fun p hp => by
      let Ip := I.filter fun α => p ∈ affineSheetSet (z α) (W α)
      obtain ⟨α₀, hα₀⟩ := Finset.card_pos.mp (hm_ge1 p hp)
      have hα₀' := Finset.mem_filter.mp hα₀
      have hQpW : ∀ α ∈ Ip, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (p + w) = 0 := fun α hα w hw => by
        have hα' := Finset.mem_filter.mp hα
        have h1 : (p - z α) + w ∈ W α := (W α).add_mem hα'.2 hw
        have h2 := hin α hα'.1 _ h1; rwa [show z α + (p - z α + w) = p + w by abel] at h2
      obtain ⟨fam, hfam⟩ := exists_shift_parity_f2' p (W α₀) (hdim α₀ hα₀'.1) (hQpW α₀ hα₀)
      let G := Ip.filter fun α => fam (W α) = 0; let L := Ip.filter fun α => ¬ (fam (W α) = 0)
      have hGL : G.card + L.card = m p := card_filter_add_not' Ip _
      have hwt_val : ∀ α ∈ Ip, ∀ β ∈ Ip.erase α,
          wt α β = if (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) then 1 else 2 := fun α hα β hβ => by
        have hβ' := Finset.mem_of_mem_erase hβ
        have ⟨hmod, hlt1, hlt2⟩ := hfam (W α) (W β) (hdim α (Finset.mem_filter.mp hα).1)
          (hdim β (Finset.mem_filter.mp hβ').1) (hQpW α hα) (hQpW β hβ')
        dsimp only [b] at hmod
        dsimp only [wt]; rw [hmod]; split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; simp only [G, L, Finset.mem_filter]
          by_cases h0 : fam (W α) = 0
          · exact Or.inl ⟨⟨hα, h0⟩, ⟨hβ', by omega⟩⟩
          · exact Or.inr ⟨⟨hα, h0⟩, ⟨hβ', by omega⟩⟩
        · exfalso; apply h1; simp only [G, L, Finset.mem_filter] at h2
          rcases h2 with ⟨⟨_, ha0⟩, ⟨_, hb0⟩⟩ | ⟨⟨_, ha1⟩, ⟨_, hb1⟩⟩ <;> omega
        · rfl
      have hsum_GL : ∑ α ∈ Ip, ∑ β ∈ Ip.erase α, wt α β =
          G.card * (G.card - 1) + L.card * (L.card - 1) + 2 * (2 * G.card * L.card) := by
        rw [Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ => hwt_val α hα β hβ]
        have hsplit : ∑ α ∈ Ip, ∑ β ∈ Ip.erase α, (if (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) then 1 else 2) =
            ∑ α ∈ G, ∑ β ∈ Ip.erase α, (if (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) then 1 else 2) +
            ∑ α ∈ L, ∑ β ∈ Ip.erase α, (if (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) then 1 else 2) := by
          rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
          congr 1; ext α; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hG_part : ∀ α ∈ G, ∑ β ∈ Ip.erase α, (if (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) then 1 else 2) =
            (G.card - 1) + 2 * L.card := fun α hα => by
          have hαnotL : α ∉ L := fun hL => (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hα).2
          have hdisj : Disjoint (G.erase α) L := Finset.disjoint_left.mpr fun x hxG hxL =>
            (Finset.mem_filter.mp hxL).2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxG)).2
          have hunion : Ip.erase α = (G.erase α) ∪ L := by
            ext β; simp only [G, L, Finset.mem_union, Finset.mem_erase, Finset.mem_filter]
            constructor
            · rintro ⟨hne, hβI⟩; by_cases h0 : fam (W β) = 0; exact Or.inl ⟨hne, hβI, h0⟩; exact Or.inr ⟨hβI, h0⟩
            · rintro (⟨hne, hβI, _⟩ | ⟨hβI, hne0⟩)
              · exact ⟨hne, hβI⟩
              · exact ⟨fun hEq => hne0 (hEq ▸ (Finset.mem_filter.mp hα).2), hβI⟩
          have h1 : ∀ β ∈ G.erase α, (if (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) then (1 : ℕ) else 2) = 1 := fun β hβ => by
            have hβG : β ∈ G := Finset.mem_of_mem_erase hβ
            simp only [hα, hβG, and_self, true_or, ↓reduceIte]
          have h2 : ∀ β ∈ L, (if (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) then (1 : ℕ) else 2) = 2 := fun β hβ => by
            have hβnotG : β ∉ G := fun hG => (Finset.mem_filter.mp hβ).2 (Finset.mem_filter.mp hG).2
            simp only [hαnotL, hβnotG, and_false, false_and, or_self, ↓reduceIte]
          rw [hunion, Finset.sum_union hdisj, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
            Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, Finset.card_erase_of_mem hα]; ring
        have hL_part : ∀ α ∈ L, ∑ β ∈ Ip.erase α, (if (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) then 1 else 2) =
            (L.card - 1) + 2 * G.card := fun α hα => by
          have hαnotG : α ∉ G := fun hG => (Finset.mem_filter.mp hα).2 (Finset.mem_filter.mp hG).2
          have hdisj : Disjoint (L.erase α) G := Finset.disjoint_left.mpr fun x hxL hxG =>
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxL)).2 (Finset.mem_filter.mp hxG).2
          have hunion : Ip.erase α = (L.erase α) ∪ G := by
            ext β; simp only [G, L, Finset.mem_union, Finset.mem_erase, Finset.mem_filter]
            constructor
            · rintro ⟨hne, hβI⟩; by_cases h0 : fam (W β) = 0; exact Or.inr ⟨hβI, h0⟩; exact Or.inl ⟨hne, hβI, h0⟩
            · rintro (⟨hne, hβI, _⟩ | ⟨hβI, h0⟩)
              · exact ⟨hne, hβI⟩
              · exact ⟨fun hEq => (Finset.mem_filter.mp hα).2 (hEq ▸ h0), hβI⟩
          have h1 : ∀ β ∈ L.erase α, (if (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) then (1 : ℕ) else 2) = 1 := fun β hβ => by
            have hβL : β ∈ L := Finset.mem_of_mem_erase hβ
            simp only [hα, hβL, and_self, or_true, ↓reduceIte]
          have h2 : ∀ β ∈ G, (if (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) then (1 : ℕ) else 2) = 2 := fun β hβ => by
            have hβnotL : β ∉ L := fun hL => (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hβ).2
            simp only [hαnotG, hβnotL, and_false, false_and, or_self, ↓reduceIte]
          rw [hunion, Finset.sum_union hdisj, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
            Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, Finset.card_erase_of_mem hα]; ring
        rw [hsplit, Finset.sum_congr rfl hG_part, Finset.sum_congr rfl hL_part,
          Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]; ring
      rw [hsum_GL, ← hGL]; exact phiW_ge_same_opp G.card L.card
    calc 2 * n * (n - 1)
        = ∑ α ∈ I, ∑ _β ∈ I.erase α, (2 : ℕ) := by
            rw [Finset.sum_congr rfl fun α hα => by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hα],
              Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ α ∈ I, ∑ β ∈ I.erase α,
            wt α β * (F0.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)).card :=
            Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ => hpair_ge2 α hα β hβ
      _ = ∑ p ∈ F0, ∑ α ∈ I.filter (fun α => p ∈ affineSheetSet (z α) (W α)),
            ∑ β ∈ (I.filter (fun α => p ∈ affineSheetSet (z α) (W α))).erase α, wt α β := hsum_swap
      _ ≤ ∑ p ∈ F0, phiW (m p) := Finset.sum_le_sum hpt_le
  have hep_ub : ∀ p₀ ∈ F0, 2 * epM (m p₀) ≤ s * ((2 * s - 1) * K2 - (m p₀ - 1)) := fun p₀ hp₀ => by
    let Ip0 := I.filter fun α => p₀ ∈ affineSheetSet (z α) (W α)
    obtain ⟨α₀, hα₀⟩ := Finset.card_pos.mp (hm_ge1 p₀ hp₀)
    have hα₀' := Finset.mem_filter.mp hα₀
    have hQpW : ∀ α ∈ Ip0, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (p₀ + w) = 0 := fun α hα w hw => by
      have hα' := Finset.mem_filter.mp hα
      have h1 : (p₀ - z α) + w ∈ W α := (W α).add_mem hα'.2 hw
      have h2 := hin α hα'.1 _ h1; rwa [show z α + (p₀ - z α + w) = p₀ + w by abel] at h2
    obtain ⟨fam, hfam⟩ := exists_shift_parity_f2' p₀ (W α₀) (hdim α₀ hα₀'.1) (hQpW α₀ hα₀)
    let G := Ip0.filter fun α => fam (W α) = 0; let L := Ip0.filter fun α => ¬ (fam (W α) = 0)
    have hGL : G.card + L.card = m p₀ := card_filter_add_not' Ip0 _
    let F0' := F0.erase p₀
    have hsame_ge1 : ∀ α ∈ Ip0, ∀ β ∈ Ip0.erase α,
        (α ∈ G ∧ β ∈ G) ∨ (α ∈ L ∧ β ∈ L) →
        1 ≤ (F0'.filter fun q => q ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z β) (W β)).card := fun α hα β hβ hsame => by
      have hβ' := Finset.mem_of_mem_erase hβ
      have ⟨hmod, hlt1, hlt2⟩ := hfam (W α) (W β) (hdim α (Finset.mem_filter.mp hα).1)
        (hdim β (Finset.mem_filter.mp hβ').1) (hQpW α hα) (hQpW β hβ')
      dsimp only [b] at hmod
      have hd1 : 1 ≤ finrank (ZMod 2) ↥(W α ⊓ W β) := by
        have hodd : finrank (ZMod 2) ↥(W α ⊓ W β) % 2 = 1 := by
          rw [hmod]; simp only [G, L, Finset.mem_filter] at hsame
          rcases hsame with ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ | ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ <;> omega
        omega
      have hEq : (F0'.filter fun q => q ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z β) (W β)) =
          (Finset.univ.filter fun q => q ∈ affineSheetSet p₀ (W α ⊓ W β)).erase p₀ := by
        ext q; simp only [F0', Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, hF0_mem]
        change ((q ≠ p₀ ∧ hyperbolicQ (ZMod 2) b q = 0) ∧ q - z α ∈ W α ∧ q - z β ∈ W β) ↔
          (q ≠ p₀ ∧ q - p₀ ∈ W α ∧ q - p₀ ∈ W β)
        constructor
        · rintro ⟨⟨hne, _⟩, h1, h2⟩
          exact ⟨hne, by rw [show q - p₀ = (q - z α) - (p₀ - z α) by abel]; exact (W α).sub_mem h1 (Finset.mem_filter.mp hα).2,
            by rw [show q - p₀ = (q - z β) - (p₀ - z β) by abel]; exact (W β).sub_mem h2 (Finset.mem_filter.mp hβ').2⟩
        · rintro ⟨hne, h1, h2⟩
          have hqα : q - z α ∈ W α := by rw [show q - z α = (q - p₀) + (p₀ - z α) by abel]; exact (W α).add_mem h1 (Finset.mem_filter.mp hα).2
          have hqβ : q - z β ∈ W β := by rw [show q - z β = (q - p₀) + (p₀ - z β) by abel]; exact (W β).add_mem h2 (Finset.mem_filter.mp hβ').2
          exact ⟨⟨hne, by have h := hin α (Finset.mem_filter.mp hα).1 (q - z α) hqα; rwa [add_sub_cancel] at h⟩, hqα, hqβ⟩
      rw [hEq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [affineSheetSet]⟩),
        card_affineSheet', ZMod.card]
      have hpow : 2 ^ 1 ≤ 2 ^ finrank (ZMod 2) ↥(W α ⊓ W β) := Nat.pow_le_pow_right (by omega) hd1
      omega
    have hGL_lb : G.card * (G.card - 1) + L.card * (L.card - 1) ≤
        ∑ q ∈ F0', (Ip0.filter fun α => q ∈ affineSheetSet (z α) (W α)).card *
          ((Ip0.filter fun α => q ∈ affineSheetSet (z α) (W α)).card - 1) := by
      rw [sum_mult_pair_eq']
      have hsplit : ∑ α ∈ Ip0, ∑ β ∈ Ip0.erase α, (F0'.filter fun q => q ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z β) (W β)).card =
          ∑ α ∈ G, ∑ β ∈ Ip0.erase α, (F0'.filter fun q => q ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z β) (W β)).card +
          ∑ α ∈ L, ∑ β ∈ Ip0.erase α, (F0'.filter fun q => q ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z β) (W β)).card := by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1; ext α; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      rw [hsplit]
      refine Nat.add_le_add ?_ ?_
      · calc G.card * (G.card - 1) = ∑ α ∈ G, ∑ _β ∈ G.erase α, (1 : ℕ) := by
              rw [Finset.sum_congr rfl fun α hα => by rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hα]]; simp
          _ ≤ ∑ α ∈ G, ∑ β ∈ G.erase α, (F0'.filter fun q => q ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z β) (W β)).card :=
              Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ =>
                hsame_ge1 α (Finset.mem_filter.mp hα).1 β (Finset.erase_subset_erase α (Finset.filter_subset _ _) hβ)
                  (Or.inl ⟨hα, Finset.mem_of_mem_erase hβ⟩)
          _ ≤ ∑ α ∈ G, ∑ β ∈ Ip0.erase α, (F0'.filter fun q => q ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z β) (W β)).card :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset (Finset.erase_subset_erase _ (Finset.filter_subset _ _))
      · calc L.card * (L.card - 1) = ∑ α ∈ L, ∑ _β ∈ L.erase α, (1 : ℕ) := by
              rw [Finset.sum_congr rfl fun α hα => by rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hα]]; simp
          _ ≤ ∑ α ∈ L, ∑ β ∈ L.erase α, (F0'.filter fun q => q ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z β) (W β)).card :=
              Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ =>
                hsame_ge1 α (Finset.mem_filter.mp hα).1 β (Finset.erase_subset_erase α (Finset.filter_subset _ _) hβ)
                  (Or.inr ⟨hα, Finset.mem_of_mem_erase hβ⟩)
          _ ≤ ∑ α ∈ L, ∑ β ∈ Ip0.erase α, (F0'.filter fun q => q ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z β) (W β)).card :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset (Finset.erase_subset_erase _ (Finset.filter_subset _ _))
    have hq_ub : ∑ q ∈ F0', (Ip0.filter fun α => q ∈ affineSheetSet (z α) (W α)).card *
        ((Ip0.filter fun α => q ∈ affineSheetSet (z α) (W α)).card - 1) ≤
        s * ((2 * s - 1) * K2 - (m p₀ - 1)) := by
      have hsum_er : ∑ q ∈ F0', (m q - 1) = (2 * s - 1) * K2 - (m p₀ - 1) := by
        have h1 := Finset.add_sum_erase F0 (fun q => m q - 1) hp₀
        rw [hsum_ex] at h1; change (m p₀ - 1) + ∑ q ∈ F0', (m q - 1) = (2 * s - 1) * K2 at h1; omega
      rw [← hsum_er, Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have ht_le_s : (Ip0.filter fun α => q ∈ affineSheetSet (z α) (W α)).card ≤ s := by
        have hEq : (Ip0.filter fun α => q ∈ affineSheetSet (z α) (W α)) =
            I.filter fun α => p₀ ∈ affineSheetSet (z α) (W α) ∧ q ∈ affineSheetSet (z α) (W α) := by
          ext α; simp only [Ip0, Finset.mem_filter]; tauto
        rw [hEq]; exact hpair_dir p₀ hp₀ q hq
      have ht_le_m : (Ip0.filter fun α => q ∈ affineSheetSet (z α) (W α)).card ≤ m q :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      exact Nat.mul_le_mul ht_le_s (Nat.sub_le_sub_right ht_le_m 1)
    have h1 := epM_le_same_pairs G.card L.card
    rw [hGL] at h1; exact (h1.trans hGL_lb).trans hq_ub
  exact ⟨F0, m, hF0_mem, fun _ => rfl, hn_ge, hF0_card, hm_ge1, hsum_m, hsum_ex, hphi_lb, hep_ub, hpair_dir⟩

/-- **`[FRONT A.7]` Corrádi Incidence Inequalities (Quadratic & Linear) for Bounded-Codegree Families:**
Given any incidence relation `R ⊆ H × I` where every pair of distinct points `p ≠ q ∈ H` lies in at
most `s` sheets of `I`, setting `S_H = ∑_{p ∈ H} m(p)`, `h = |H|`, `n = |I|`:
1. **(Quadratic Corrádi):** `S_H² - n S_H ≤ s n h (h - 1)` (over `ℤ`),
2. **(Linear Corrádi):** `2 (S_H - n) ≤ s h (h - 1)` (over `ℤ`). -/
theorem corradi_subset_bounds {α β : Type*} [DecidableEq α] [DecidableEq β]
    (H : Finset α) (I : Finset β) (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    (s : ℕ) (hpair : ∀ p ∈ H, ∀ q ∈ H.erase p, (I.filter fun γ => R p γ ∧ R q γ).card ≤ s) :
    let S_H : ℤ := ∑ p ∈ H, ((I.filter fun γ => R p γ).card : ℤ)
    let n : ℤ := I.card; let h : ℤ := H.card
    S_H ^ 2 - n * S_H ≤ (s : ℤ) * n * h * (h - 1) ∧
    2 * (S_H - n) ≤ (s : ℤ) * h * (h - 1) := by
  let d : β → ℕ := fun γ => (H.filter fun p => R p γ).card
  have hsum_d : ∑ γ ∈ I, d γ = ∑ p ∈ H, (I.filter fun γ => R p γ).card := (sum_mult_eq' H I R).symm
  have hsum_pair : ∑ γ ∈ I, d γ * (d γ - 1) ≤ s * (H.card * (H.card - 1)) := by
    have hsw : ∑ γ ∈ I, d γ * (d γ - 1) =
        ∑ p ∈ H, ∑ q ∈ H.erase p, (I.filter fun γ => R p γ ∧ R q γ).card := by
      simpa only [d, and_comm] using sum_mult_pair_eq' I H (fun γ p => R p γ)
    rw [hsw]
    calc ∑ p ∈ H, ∑ q ∈ H.erase p, (I.filter fun γ => R p γ ∧ R q γ).card
        ≤ ∑ p ∈ H, ∑ _q ∈ H.erase p, s := Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpair p hp q hq
      _ = s * (H.card * (H.card - 1)) := by
          rw [Finset.sum_congr rfl fun p hp => by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hp],
            Finset.sum_const, smul_eq_mul]; ring
  have hcase : ∀ t : ℕ, ((t * (t - 1) : ℕ) : ℤ) = (t : ℤ) * ((t : ℤ) - 1) := fun t => by
    cases t with | zero => simp | succ x => simp [Nat.cast_add]
  have hsum_dZ : (∑ γ ∈ I, (d γ : ℤ)) = ∑ p ∈ H, ((I.filter fun γ => R p γ).card : ℤ) := by
    exact_mod_cast hsum_d
  have hpairZ : (∑ γ ∈ I, (d γ : ℤ) * ((d γ : ℤ) - 1)) ≤ (s : ℤ) * ((H.card : ℤ) * ((H.card : ℤ) - 1)) := by
    have h : ((∑ γ ∈ I, d γ * (d γ - 1) : ℕ) : ℤ) ≤ ((s * (H.card * (H.card - 1)) : ℕ) : ℤ) := by
      exact_mod_cast hsum_pair
    simp only [Nat.cast_sum, Nat.cast_mul, hcase] at h; exact h
  constructor
  · have hcs : (∑ γ ∈ I, (d γ : ℤ)) ^ 2 ≤ (I.card : ℤ) * ∑ γ ∈ I, (d γ : ℤ) ^ 2 := by
      have hnn : (0 : ℤ) ≤ ∑ γ ∈ I, ∑ δ ∈ I, ((d γ : ℤ) - (d δ : ℤ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ γ ∈ I, ∑ δ ∈ I, ((d γ : ℤ) - (d δ : ℤ)) ^ 2 =
          2 * (I.card : ℤ) * (∑ γ ∈ I, (d γ : ℤ) ^ 2) - 2 * (∑ γ ∈ I, (d γ : ℤ)) ^ 2 := by
        have h1 : ∀ γ ∈ I, ∑ δ ∈ I, ((d γ : ℤ) - (d δ : ℤ)) ^ 2 =
            (I.card : ℤ) * (d γ : ℤ) ^ 2 - 2 * (d γ : ℤ) * (∑ δ ∈ I, (d δ : ℤ)) + ∑ δ ∈ I, (d δ : ℤ) ^ 2 := fun γ _ => by
          calc ∑ δ ∈ I, ((d γ : ℤ) - (d δ : ℤ)) ^ 2
              = ∑ δ ∈ I, ((d γ : ℤ) ^ 2 - 2 * (d γ : ℤ) * (d δ : ℤ) + (d δ : ℤ) ^ 2) :=
                Finset.sum_congr rfl fun _ _ => by ring
            _ = (∑ _δ ∈ I, (d γ : ℤ) ^ 2) - (∑ δ ∈ I, 2 * (d γ : ℤ) * (d δ : ℤ)) + ∑ δ ∈ I, (d δ : ℤ) ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            _ = (I.card : ℤ) * (d γ : ℤ) ^ 2 - 2 * (d γ : ℤ) * (∑ δ ∈ I, (d δ : ℤ)) + ∑ δ ∈ I, (d δ : ℤ) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ γ ∈ I, 2 * (d γ : ℤ) = 2 * ∑ γ ∈ I, (d γ : ℤ) := (Finset.mul_sum _ _ _).symm
        rw [h2]; ring
      linarith
    have hsq_eq : ∑ γ ∈ I, (d γ : ℤ) ^ 2 = (∑ γ ∈ I, (d γ : ℤ) * ((d γ : ℤ) - 1)) + ∑ γ ∈ I, (d γ : ℤ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsq_eq, hsum_dZ] at hcs
    have hmul := mul_le_mul_of_nonneg_left hpairZ (Nat.cast_nonneg I.card)
    linarith
  · have hpt : ∀ γ ∈ I, 2 * ((d γ : ℤ) - 1) ≤ (d γ : ℤ) * ((d γ : ℤ) - 1) := fun γ _ => by
      cases d γ with
      | zero => norm_num
      | succ x =>
        have hx : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg x
        cases x with
        | zero => norm_num
        | succ y =>
          have hy : (0 : ℤ) ≤ (y : ℤ) := Nat.cast_nonneg y
          push_cast; nlinarith
    have hsum2 : ∑ γ ∈ I, 2 * ((d γ : ℤ) - 1) ≤ ∑ γ ∈ I, (d γ : ℤ) * ((d γ : ℤ) - 1) :=
      Finset.sum_le_sum hpt
    have hlhs : ∑ γ ∈ I, 2 * ((d γ : ℤ) - 1) = 2 * ((∑ γ ∈ I, (d γ : ℤ)) - (I.card : ℤ)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hlhs, hsum_dZ] at hsum2; linarith

/-- Heavy-point Corrádi threshold: if every `p ∈ H` has `m(p) ≥ B + 1` with `2 s n ≤ (B + 1)²`,
then `∑_{p ∈ H} m(p) ≤ 2 n`! -/
private lemma corradi_heavy_sum_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (H : Finset α) (I : Finset β) (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    (s B : ℕ) (hpair : ∀ p ∈ H, ∀ q ∈ H.erase p, (I.filter fun γ => R p γ ∧ R q γ).card ≤ s)
    (hheavy : ∀ p ∈ H, B + 1 ≤ (I.filter fun γ => R p γ).card)
    (hB : 2 * s * I.card ≤ (B + 1) ^ 2) :
    ∑ p ∈ H, (I.filter fun γ => R p γ).card ≤ 2 * I.card := by
  have hcor := (corradi_subset_bounds H I R s hpair).1
  let S_H := ∑ p ∈ H, (I.filter fun γ => R p γ).card
  have hBh : (B + 1) * H.card ≤ S_H := by
    calc (B + 1) * H.card = ∑ _p ∈ H, (B + 1) := by simp [mul_comm]
      _ ≤ ∑ p ∈ H, (I.filter fun γ => R p γ).card := Finset.sum_le_sum hheavy
  have hBhZ : ((B + 1 : ℕ) : ℤ) * (H.card : ℤ) ≤ (S_H : ℤ) := by exact_mod_cast hBh
  have hBZ : 2 * (s : ℤ) * (I.card : ℤ) ≤ ((B + 1 : ℕ) : ℤ) ^ 2 := by exact_mod_cast hB
  have hSZ : (S_H : ℤ) ^ 2 - (I.card : ℤ) * (S_H : ℤ) ≤ (s : ℤ) * (I.card : ℤ) * (H.card : ℤ) ^ 2 := by
    have hcor' : (S_H : ℤ) ^ 2 - (I.card : ℤ) * (S_H : ℤ) ≤
        (s : ℤ) * (I.card : ℤ) * (H.card : ℤ) * ((H.card : ℤ) - 1) := by
      simpa only [S_H, Nat.cast_sum] using hcor
    have hnn : 0 ≤ (s : ℤ) * (I.card : ℤ) * (H.card : ℤ) := by positivity
    nlinarith
  have hsq : 2 * ((B + 1 : ℕ) : ℤ) ^ 2 * ((S_H : ℤ) ^ 2 - (I.card : ℤ) * (S_H : ℤ)) ≤
      ((B + 1 : ℕ) : ℤ) ^ 2 * (S_H : ℤ) ^ 2 := by
    have h1 : 2 * ((B + 1 : ℕ) : ℤ) ^ 2 * ((S_H : ℤ) ^ 2 - (I.card : ℤ) * (S_H : ℤ)) ≤
        (2 * (s : ℤ) * (I.card : ℤ)) * (((B + 1 : ℕ) : ℤ) * (H.card : ℤ)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hSZ (show (0 : ℤ) ≤ 2 * ((B + 1 : ℕ) : ℤ) ^ 2 by positivity)
      linarith
    have h2 : (((B + 1 : ℕ) : ℤ) * (H.card : ℤ)) ^ 2 ≤ (S_H : ℤ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hBhZ 2
    have h3 : (2 * (s : ℤ) * (I.card : ℤ)) * (((B + 1 : ℕ) : ℤ) * (H.card : ℤ)) ^ 2 ≤
        ((B + 1 : ℕ) : ℤ) ^ 2 * (S_H : ℤ) ^ 2 :=
      mul_le_mul hBZ h2 (by positivity) (by positivity)
    exact h1.trans h3
  have hBpos : (0 : ℤ) < ((B + 1 : ℕ) : ℤ) ^ 2 := by positivity
  have hfin : (S_H : ℤ) ^ 2 ≤ 2 * (I.card : ℤ) * (S_H : ℤ) := by nlinarith
  have hleZ : (S_H : ℤ) ≤ 2 * (I.card : ℤ) := by
    by_cases h0 : S_H = 0
    · simp [h0]
    · have hSpos : (0 : ℤ) < (S_H : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      nlinarith
  exact_mod_cast hleZ

/-- Pure-`ℤ` core polynomial contradiction for `2^{2k} < 10 s³`. -/
private lemma f2_cube_lb_poly_contra (t sZ BZ : ℤ) (hs3 : 3 ≤ sZ) (ht32 : 32 ≤ t)
    (h10 : 10 * sZ ^ 3 ≤ t ^ 2) (hBZ : BZ ^ 2 ≤ 2 * sZ * (t ^ 2 + sZ))
    (hmainZ : 4 * (t ^ 2 + sZ) * (t ^ 2 + sZ - 1) ≤
      12 * sZ * t * (t ^ 2 + sZ) + (3 * BZ + 2) * ((2 * sZ - 1) * t ^ 2))
    (ht64 : 5 ≤ sZ → 64 ≤ t) (ht128 : 8 ≤ sZ → 128 ≤ t) : False := by
  have hpoly_and_pos :
      18 * sZ * (t ^ 2 + sZ) * (2 * sZ - 1) ^ 2 < 16 * (t - 3 * sZ) ^ 2 * t ^ 2 ∧
      0 < 4 * t ^ 4 - 12 * sZ * t ^ 3 := by
    by_cases hs10 : 10 ≤ sZ
    · have ht2_ge100 : (10 * sZ) ^ 2 ≤ t ^ 2 := by
        have h1 : 10 * sZ ^ 2 ≤ sZ ^ 3 := by
          have := mul_le_mul_of_nonneg_right hs10 (sq_nonneg sZ)
          linarith [show sZ * sZ ^ 2 = sZ ^ 3 by ring]
        linarith [show (10 * sZ) ^ 2 = 100 * sZ ^ 2 by ring]
      have ht10s : 10 * sZ ≤ t := by nlinarith
      have h7t : 7 * t ≤ 10 * (t - 3 * sZ) := by linarith
      have hsq : 49 * t ^ 2 ≤ 100 * (t - 3 * sZ) ^ 2 := by
        have h := pow_le_pow_left₀ (by linarith) h7t 2
        linarith [show (7 * t) ^ 2 = 49 * t ^ 2 by ring, show (10 * (t - 3 * sZ)) ^ 2 = 100 * (t - 3 * sZ) ^ 2 by ring]
      have h1600 : 784 * t ^ 4 ≤ 1600 * (t - 3 * sZ) ^ 2 * t ^ 2 := by
        have := mul_le_mul_of_nonneg_right hsq (show 0 ≤ 16 * t ^ 2 by positivity)
        linarith [show 49 * t ^ 2 * (16 * t ^ 2) = 784 * t ^ 4 by ring,
          show 100 * (t - 3 * sZ) ^ 2 * (16 * t ^ 2) = 1600 * (t - 3 * sZ) ^ 2 * t ^ 2 by ring]
      have h1000s : 1000 * sZ ≤ t ^ 2 := by
        have h1 : 100 ≤ sZ ^ 2 := by nlinarith
        have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ sZ)
        linarith [show sZ ^ 2 * sZ = sZ ^ 3 by ring]
      have h1 : (2 * sZ - 1) ^ 2 ≤ 4 * sZ ^ 2 := by nlinarith
      have h2 : 1800 * sZ * (2 * sZ - 1) ^ 2 ≤ 7200 * sZ ^ 3 := by
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1800 * sZ by linarith)
        linarith [show 1800 * sZ * (4 * sZ ^ 2) = 7200 * sZ ^ 3 by ring]
      have h3 : 7200 * sZ ^ 3 ≤ 720 * t ^ 2 := by linarith
      have h4 : 1800 * sZ * (2 * sZ - 1) ^ 2 * (t ^ 2 + sZ) ≤ 720 * t ^ 2 * (t ^ 2 + sZ) :=
        mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity)
      have h5 : 720 * t ^ 2 * (t ^ 2 + sZ) < 784 * t ^ 4 := by
        have hts1 := mul_le_mul_of_nonneg_left h1000s (show 0 ≤ t ^ 2 by positivity)
        have hts2 : 720 * t ^ 2 * sZ ≤ t ^ 2 * (1000 * sZ) := by
          have : 0 ≤ t ^ 2 * sZ := by positivity
          linarith [show t ^ 2 * (1000 * sZ) - 720 * t ^ 2 * sZ = 280 * (t ^ 2 * sZ) by ring]
        have hts : 720 * t ^ 2 * sZ ≤ t ^ 4 := by linarith [show t ^ 2 * t ^ 2 = t ^ 4 by ring]
        have ht4_pos : 0 < t ^ 4 := by positivity
        linarith [show 720 * t ^ 2 * (t ^ 2 + sZ) = 720 * t ^ 4 + 720 * t ^ 2 * sZ by ring]
      have h6 : 100 * (18 * sZ * (t ^ 2 + sZ) * (2 * sZ - 1) ^ 2) < 784 * t ^ 4 := by
        linarith [show 100 * (18 * sZ * (t ^ 2 + sZ) * (2 * sZ - 1) ^ 2) = 1800 * sZ * (2 * sZ - 1) ^ 2 * (t ^ 2 + sZ) by ring]
      have hpos : 0 < 4 * t ^ 4 - 12 * sZ * t ^ 3 := by
        have ht3_pos : 0 < t ^ 3 := by positivity
        have : 0 < 4 * t - 12 * sZ := by linarith
        linarith [mul_pos this ht3_pos, show (4 * t - 12 * sZ) * t ^ 3 = 4 * t ^ 4 - 12 * sZ * t ^ 3 by ring]
      exact ⟨by linarith, hpos⟩
    · have hcase_small : ∀ (T0 : ℤ), T0 ≤ t → 3 * sZ + 1 ≤ T0 →
          18 * sZ * (2 * sZ - 1) ^ 2 * (T0 ^ 2 + sZ) < 16 * (T0 - 3 * sZ) ^ 2 * T0 ^ 2 →
          18 * sZ * (t ^ 2 + sZ) * (2 * sZ - 1) ^ 2 < 16 * (t - 3 * sZ) ^ 2 * t ^ 2 ∧
          0 < 4 * t ^ 4 - 12 * sZ * t ^ 3 := fun T0 hT0 h3 hnum => by
        have hpos : 0 < 4 * t ^ 4 - 12 * sZ * t ^ 3 := by
          have ht3 : 0 < t ^ 3 := by positivity
          have : 0 < 4 * t - 12 * sZ := by linarith
          linarith [mul_pos this ht3, show (4 * t - 12 * sZ) * t ^ 3 = 4 * t ^ 4 - 12 * sZ * t ^ 3 by ring]
        refine ⟨?_, hpos⟩
        have hT0_pos : 0 < T0 := by linarith
        have h1 : (T0 - 3 * sZ) ^ 2 ≤ (t - 3 * sZ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have h2 : 16 * (T0 - 3 * sZ) ^ 2 * t ^ 2 ≤ 16 * (t - 3 * sZ) ^ 2 * t ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (sq_nonneg t)
        have h3' : 18 * sZ * (2 * sZ - 1) ^ 2 * (t ^ 2 + sZ) * T0 ^ 2 ≤
            18 * sZ * (2 * sZ - 1) ^ 2 * (T0 ^ 2 + sZ) * t ^ 2 := by
          have hc1_nn : 0 ≤ 18 * sZ * (2 * sZ - 1) ^ 2 := by positivity
          have ht2_ge_T : T0 ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (le_of_lt hT0_pos) hT0 2
          have hnn : 0 ≤ sZ * (t ^ 2 - T0 ^ 2) := mul_nonneg (by linarith) (by linarith)
          have := mul_le_mul_of_nonneg_left hnn hc1_nn
          linarith [show 18 * sZ * (2 * sZ - 1) ^ 2 * (T0 ^ 2 + sZ) * t ^ 2 -
            18 * sZ * (2 * sZ - 1) ^ 2 * (t ^ 2 + sZ) * T0 ^ 2 =
            18 * sZ * (2 * sZ - 1) ^ 2 * (sZ * (t ^ 2 - T0 ^ 2)) by ring]
        have h4 : 18 * sZ * (2 * sZ - 1) ^ 2 * (T0 ^ 2 + sZ) * t ^ 2 <
            16 * (T0 - 3 * sZ) ^ 2 * T0 ^ 2 * t ^ 2 :=
          mul_lt_mul_of_pos_right hnum (by positivity)
        have hT02_pos : 0 < T0 ^ 2 := by positivity
        have h2' := mul_le_mul_of_nonneg_right h2 (le_of_lt hT02_pos)
        have h5 : 18 * sZ * (t ^ 2 + sZ) * (2 * sZ - 1) ^ 2 * T0 ^ 2 <
            16 * (t - 3 * sZ) ^ 2 * t ^ 2 * T0 ^ 2 := by
          linarith [show 18 * sZ * (t ^ 2 + sZ) * (2 * sZ - 1) ^ 2 = 18 * sZ * (2 * sZ - 1) ^ 2 * (t ^ 2 + sZ) by ring,
            show 16 * (T0 - 3 * sZ) ^ 2 * T0 ^ 2 * t ^ 2 = 16 * (T0 - 3 * sZ) ^ 2 * t ^ 2 * T0 ^ 2 by ring]
        exact lt_of_mul_lt_mul_right h5 (le_of_lt hT02_pos)
      have hs9 : sZ ≤ 9 := by linarith
      interval_cases sZ
      · exact hcase_small 32 ht32 (by norm_num) (by norm_num)
      · exact hcase_small 32 ht32 (by norm_num) (by norm_num)
      · exact hcase_small 64 (ht64 (by norm_num)) (by norm_num) (by norm_num)
      · exact hcase_small 64 (ht64 (by norm_num)) (by norm_num) (by norm_num)
      · exact hcase_small 64 (ht64 (by norm_num)) (by norm_num) (by norm_num)
      · exact hcase_small 128 (ht128 (by norm_num)) (by norm_num) (by norm_num)
      · exact hcase_small 128 (ht128 (by norm_num)) (by norm_num) (by norm_num)
  have ht5s : 5 * sZ ≤ t := by
    have h1 : (5 * sZ) ^ 2 ≤ t ^ 2 := by
      have : 3 * sZ ^ 2 ≤ sZ ^ 3 := by
        have := mul_le_mul_of_nonneg_right hs3 (sq_nonneg sZ)
        linarith [show sZ * sZ ^ 2 = sZ ^ 3 by ring]
      linarith [sq_nonneg sZ, show (5 * sZ) ^ 2 = 25 * sZ ^ 2 by ring]
    nlinarith
  have htail : 0 ≤ (4 * sZ - 2) * t ^ 2 - 12 * sZ ^ 2 * t + 4 * sZ ^ 2 - 4 * sZ := by
    have h1 : 12 * sZ ^ 2 ≤ (4 * sZ - 2) * t := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ t)
    nlinarith [show (4 * sZ - 2) * t * t = (4 * sZ - 2) * t ^ 2 by ring]
  have hid : 4 * (t ^ 2 + sZ) * (t ^ 2 + sZ - 1) - 12 * sZ * t * (t ^ 2 + sZ) - 2 * (2 * sZ - 1) * t ^ 2 =
      (4 * t ^ 4 - 12 * sZ * t ^ 3) + ((4 * sZ - 2) * t ^ 2 - 12 * sZ ^ 2 * t + 4 * sZ ^ 2 - 4 * sZ) := by ring
  have hrem_le : 4 * t ^ 4 - 12 * sZ * t ^ 3 ≤ 3 * BZ * (2 * sZ - 1) * t ^ 2 := by linarith
  have hsq_ge : (4 * t ^ 4 - 12 * sZ * t ^ 3) ^ 2 ≤ 9 * BZ ^ 2 * (2 * sZ - 1) ^ 2 * t ^ 4 := by
    have h := pow_le_pow_left₀ (le_of_lt hpoly_and_pos.2) hrem_le 2
    linarith [show (3 * BZ * (2 * sZ - 1) * t ^ 2) ^ 2 = 9 * BZ ^ 2 * (2 * sZ - 1) ^ 2 * t ^ 4 by ring]
  have hsq_ub : 9 * BZ ^ 2 * (2 * sZ - 1) ^ 2 * t ^ 4 ≤ 18 * sZ * (t ^ 2 + sZ) * (2 * sZ - 1) ^ 2 * t ^ 4 := by
    have := mul_le_mul_of_nonneg_right hBZ (show 0 ≤ 9 * (2 * sZ - 1) ^ 2 * t ^ 4 by positivity)
    linarith
  have hpoly_mul := mul_lt_mul_of_pos_right hpoly_and_pos.1 (show (0 : ℤ) < t ^ 4 by positivity)
  have hid2 : (4 * t ^ 4 - 12 * sZ * t ^ 3) ^ 2 = 16 * (t - 3 * sZ) ^ 2 * t ^ 2 * t ^ 4 := by ring
  linarith

/-- Pure-`ℕ` wrapper calling `f2_cube_lb_poly_contra` for `2^{2k} < 10 s³`. -/
private lemma f2_cube_lb_arith_contra (k s B : ℕ) (_hk : 2 ≤ k) (hs3 : 3 ≤ s)
    (h10 : 10 * s ^ 3 ≤ 2 ^ (2 * k))
    (hB_sq : B ^ 2 ≤ 2 * s * (2 ^ (2 * k) + s))
    (hmain : 4 * (2 ^ (2 * k) + s) * (2 ^ (2 * k) + s - 1) ≤
      12 * s * 2 ^ k * (2 ^ (2 * k) + s) + (3 * B + 2) * ((2 * s - 1) * 2 ^ (2 * k))) : False := by
  have h2k_eq : 2 ^ (2 * k) = (2 ^ k) ^ 2 := by rw [sq, ← pow_add, two_mul]
  have hk5 : 5 ≤ k := by
    by_contra hlt; push Not at hlt
    have h1 : 2 ^ (2 * k) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 27 ≤ s ^ 3 := (by norm_num : 27 = 3 ^ 3) ▸ Nat.pow_le_pow_left hs3 3
    omega
  have ht32_nat : 32 ≤ 2 ^ k := (by norm_num : 32 = 2 ^ 5) ▸ Nat.pow_le_pow_right (by omega) hk5
  have ht2Z : (10 : ℤ) * (s : ℤ) ^ 3 ≤ ((2 ^ k : ℕ) : ℤ) ^ 2 := by
    have : 10 * s ^ 3 ≤ (2 ^ k) ^ 2 := h2k_eq ▸ h10
    exact_mod_cast this
  have hBZ : ((B : ℤ)) ^ 2 ≤ 2 * (s : ℤ) * (((2 ^ k : ℕ) : ℤ) ^ 2 + (s : ℤ)) := by
    have : B ^ 2 ≤ 2 * s * ((2 ^ k) ^ 2 + s) := h2k_eq ▸ hB_sq
    exact_mod_cast this
  have hmainZ : 4 * (((2 ^ k : ℕ) : ℤ) ^ 2 + (s : ℤ)) * (((2 ^ k : ℕ) : ℤ) ^ 2 + (s : ℤ) - 1) ≤
      12 * (s : ℤ) * ((2 ^ k : ℕ) : ℤ) * (((2 ^ k : ℕ) : ℤ) ^ 2 + (s : ℤ)) +
      (3 * (B : ℤ) + 2) * ((2 * (s : ℤ) - 1) * ((2 ^ k : ℕ) : ℤ) ^ 2) := by
    have h1 : ((4 * ((2 ^ k) ^ 2 + s) * ((2 ^ k) ^ 2 + s - 1) : ℕ) : ℤ) ≤
        ((12 * s * 2 ^ k * ((2 ^ k) ^ 2 + s) + (3 * B + 2) * ((2 * s - 1) * (2 ^ k) ^ 2) : ℕ) : ℤ) := by
      exact_mod_cast (h2k_eq ▸ hmain)
    push_cast [Nat.cast_sub (by omega : 1 ≤ (2 ^ k) ^ 2 + s), Nat.cast_sub (by omega : 1 ≤ 2 * s)] at h1
    exact h1
  refine f2_cube_lb_poly_contra ((2 ^ k : ℕ) : ℤ) (s : ℤ) (B : ℤ)
    (by exact_mod_cast hs3) (by exact_mod_cast ht32_nat) ht2Z hBZ hmainZ ?_ ?_
  · intro h5Z
    have h5 : 5 ≤ s := by exact_mod_cast h5Z
    have hk6 : 6 ≤ k := by
      by_contra hlt; push Not at hlt
      have h1 : 2 ^ (2 * k) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 125 ≤ s ^ 3 := (by norm_num : 125 = 5 ^ 3) ▸ Nat.pow_le_pow_left h5 3
      omega
    have : 64 ≤ 2 ^ k := (by norm_num : 64 = 2 ^ 6) ▸ Nat.pow_le_pow_right (by omega) hk6
    exact_mod_cast this
  · intro h8Z
    have h8 : 8 ≤ s := by exact_mod_cast h8Z
    have hk7 : 7 ≤ k := by
      by_contra hlt; push Not at hlt
      have h1 : 2 ^ (2 * k) ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 512 ≤ s ^ 3 := (by norm_num : 512 = 8 ^ 3) ▸ Nat.pow_le_pow_left h8 3
      omega
    have : 128 ≤ 2 ^ k := (by norm_num : 128 = 2 ^ 7) ▸ Nat.pow_le_pow_right (by omega) hk7
    exact_mod_cast this

/-- **`[FRONT A.8]` Super-Constant All-Affine `𝔽₂` Odd-`b` Cover Lower Bound (`2^{2k} < 10 s³`, ALL `k ≥ 2`):**
Every affine sheet cover of `Q_{2k+1}⁻¹(0)` over `𝔽₂` (`k ≥ 2`) satisfies
`2 ^ (2 * k) < 10 * (I.card - 2 ^ (2 * k)) ^ 3`, giving the unconditional asymptotic growth
`cover_affine(Q_{2k+1}⁻¹(0), 𝔽₂) ≥ 2^{2k} + Ω(2^{(2/3) k})` (beating Track 31's `2^{2k} + 3` for all `k ≥ 5`!). -/
theorem ip_f2_odd_affine_cover_cube_lb {k : ℕ} (hk : 2 ≤ k)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) (2 * k + 1) (z α + w) = 0)
    (hcov : ∀ p : (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2),
      hyperbolicQ (ZMod 2) (2 * k + 1) p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    2 ^ (2 * k) < 10 * (I.card - 2 ^ (2 * k)) ^ 3 := by
  classical
  have hge3 := ip_f2_odd_affine_cover_ge_2pow2k_add_3 hk I z W hin hcov
  let b := 2 * k + 1; let K2 := 2 ^ (2 * k); let n := I.card; let s := n - K2
  have hs3 : 3 ≤ s := by omega
  -- Extend every affine sheet to exact dimension b = 2k + 1
  have hext : ∀ α : ι, ∃ W' : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)),
      α ∈ I → finrank (ZMod 2) W' = b ∧ W α ≤ W' ∧ ∀ w ∈ W', hyperbolicQ (ZMod 2) b (z α + w) = 0 := fun α => by
    by_cases hα : α ∈ I
    · obtain ⟨W', hd, hle, hQ'⟩ := hyperbolic_f2_affine_sheet_extends_to_dim_b (z α) (W α) (hin α hα)
      exact ⟨W', fun _ => ⟨hd, hle, hQ'⟩⟩
    · exact ⟨⊥, fun h => absurd h hα⟩
  choose W' hW' using hext
  have hcov' : ∀ p, hyperbolicQ (ZMod 2) b p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W' α) := fun p hp => by
    obtain ⟨α, hα, hpS⟩ := hcov p hp; exact ⟨α, hα, (hW' α hα).2.1 hpS⟩
  obtain ⟨F0, m, _, hm_def, _, _, hm_ge1, _, hsum_ex, hphi_lb, hep_ub, hpair_dir⟩ :=
    f2_odd_cover_core (by omega : 1 ≤ k) I z W' (fun α hα => (hW' α hα).1) (fun α hα => (hW' α hα).2.2) hcov'
  let t := 2 ^ k
  have hK2_eq : K2 = t * t := by dsimp only [K2, t]; rw [← pow_add, two_mul]
  have ht4 : 4 ≤ t := (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by omega) hk
  -- Uniform maximum multiplicity bound: ∀ p ∈ F0, m p ≤ 2 * s * t
  have hm_le_2st : ∀ p ∈ F0, m p ≤ 2 * s * t := fun p hp => by
    have h1 := four_mul_epM_ge (m p)
    have h2 := hep_ub p hp
    have h3 : m p * (m p - 2) ≤ 2 * s * ((2 * s - 1) * K2) := by
      have : (2 * s - 1) * K2 - (m p - 1) ≤ (2 * s - 1) * K2 := Nat.sub_le _ _
      nlinarith
    by_contra hgt; push Not at hgt
    have hge1 : 2 * s * t + 1 ≤ m p := hgt
    have hge2 : 2 * s * t - 1 ≤ m p - 2 := by omega
    have hmul : (2 * s * t + 1) * (2 * s * t - 1) ≤ m p * (m p - 2) := Nat.mul_le_mul hge1 hge2
    have hZ : (((2 * s * t + 1) * (2 * s * t - 1) : ℕ) : ℤ) ≤ ((2 * s * ((2 * s - 1) * (t * t)) : ℕ) : ℤ) := by
      exact_mod_cast (hmul.trans (hK2_eq ▸ h3))
    push_cast [Nat.cast_sub (by nlinarith : 1 ≤ 2 * s * t), Nat.cast_sub (by omega : 1 ≤ 2 * s)] at hZ
    have htZ : (4 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht4
    have hsZ : (3 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs3
    nlinarith
  -- Heavy / light split at B = Nat.sqrt (2 * s * n)
  let B := Nat.sqrt (2 * s * n)
  have hB_sq_le : B ^ 2 ≤ 2 * s * n := by rw [sq]; exact Nat.sqrt_le (2 * s * n)
  have hB_succ_sq : 2 * s * n ≤ (B + 1) ^ 2 := by rw [sq]; exact le_of_lt (Nat.lt_succ_sqrt (2 * s * n))
  let H := F0.filter fun p => B + 1 ≤ m p
  let L := F0.filter fun p => ¬ (B + 1 ≤ m p)
  have hSH_le : ∑ p ∈ H, m p ≤ 2 * n := by
    have hEq : ∑ p ∈ H, m p = ∑ p ∈ H, (I.filter fun α => p ∈ affineSheetSet (z α) (W' α)).card :=
      Finset.sum_congr rfl fun p _ => hm_def p
    rw [hEq]
    exact corradi_heavy_sum_le H I (fun p α => p ∈ affineSheetSet (z α) (W' α)) s B
      (fun p hp q hq => hpair_dir p (Finset.mem_filter.mp hp).1 q
        (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hq, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1⟩))
      (fun p hp => by rw [← hm_def p]; exact (Finset.mem_filter.mp hp).2)
      hB_succ_sq
  have hheavy_ub : ∑ p ∈ H, 2 * phiW (m p) ≤ 12 * s * t * n := by
    calc ∑ p ∈ H, 2 * phiW (m p)
        ≤ ∑ p ∈ H, 3 * (2 * s * t) * m p := Finset.sum_le_sum fun p hp => by
          rw [two_mul_phiW]
          have hmle := hm_le_2st p (Finset.mem_filter.mp hp).1
          have h1 : 3 * m p * m p - 2 * m p - m p % 2 ≤ 3 * m p * m p := Nat.sub_le _ _ |>.trans (Nat.sub_le _ _)
          calc 3 * m p * m p - 2 * m p - m p % 2 ≤ 3 * m p * m p := h1
            _ = 3 * m p * m p := rfl
            _ ≤ 3 * (2 * s * t) * m p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hmle)
      _ = 6 * s * t * ∑ p ∈ H, m p := by rw [← Finset.mul_sum]; ring
      _ ≤ 6 * s * t * (2 * n) := Nat.mul_le_mul_left _ hSH_le
      _ = 12 * s * t * n := by ring
  have hlight_ub : ∑ p ∈ L, 2 * phiW (m p) ≤ (3 * B + 2) * ((2 * s - 1) * K2) := by
    have hpt : ∀ p ∈ L, 2 * phiW (m p) ≤ (3 * B + 2) * (m p - 1) := fun p hp => by
      have hm1 : 1 ≤ m p := hm_ge1 p (Finset.mem_filter.mp hp).1
      have hmB : m p ≤ B := by have := (Finset.mem_filter.mp hp).2; omega
      rw [two_mul_phiW]
      rcases eq_or_lt_of_le hm1 with h1 | h2
      · rw [← h1]; norm_num
      · have hZ : ((3 * m p * m p - 2 * m p - m p % 2 : ℕ) : ℤ) ≤ (((3 * B + 2) * (m p - 1) : ℕ) : ℤ) := by
          have hsub : 2 * m p + m p % 2 ≤ 3 * m p * m p := by nlinarith [Nat.mod_lt (m p) (by omega : 0 < 2)]
          rw [Nat.sub_sub, Nat.cast_sub hsub, Nat.cast_mul (3 * B + 2), Nat.cast_sub hm1]
          have hmBZ : (m p : ℤ) ≤ (B : ℤ) := by exact_mod_cast hmB
          have hm2Z : (2 : ℤ) ≤ (m p : ℤ) := by exact_mod_cast h2
          push_cast; nlinarith [Nat.zero_le (m p % 2)]
        exact_mod_cast hZ
    calc ∑ p ∈ L, 2 * phiW (m p)
        ≤ ∑ p ∈ L, (3 * B + 2) * (m p - 1) := Finset.sum_le_sum hpt
      _ = (3 * B + 2) * ∑ p ∈ L, (m p - 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ (3 * B + 2) * ∑ p ∈ F0, (m p - 1) := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      _ = (3 * B + 2) * ((2 * s - 1) * K2) := by rw [hsum_ex]
  have hmain : 4 * n * (n - 1) ≤ 12 * s * t * n + (3 * B + 2) * ((2 * s - 1) * K2) := by
    have hsplit : ∑ p ∈ F0, 2 * phiW (m p) = (∑ p ∈ H, 2 * phiW (m p)) + ∑ p ∈ L, 2 * phiW (m p) :=
      (Finset.sum_filter_add_sum_filter_not F0 (fun p => B + 1 ≤ m p) (fun p => 2 * phiW (m p))).symm
    have h4 : 4 * n * (n - 1) ≤ ∑ p ∈ F0, 2 * phiW (m p) := by
      rw [← Finset.mul_sum]; linarith
    omega
  by_contra hle; push Not at hle
  have hn_eq : n = 2 ^ (2 * k) + s := by omega
  rw [hn_eq] at hB_sq_le hmain
  exact f2_cube_lb_arith_contra k s B hk hs3 hle hB_sq_le hmain

/-! ### 2.3 Pure-`ℤ` Discrete Karamata, Exact `b = 7` / `b = 9` Upgrades, `Q_5` `19`-Window, & `Q_3` `[WALL]` -/

private def phiDiff (m : ℕ) : ℕ := 3 * m + m % 2

private lemma phiW_succ (m : ℕ) : phiW (m + 1) = phiW m + phiDiff m := by
  have h1 := two_mul_phiW (m + 1)
  have h2 := two_mul_phiW m
  have hsub1 : 2 * (m + 1) + (m + 1) % 2 ≤ 3 * (m + 1) * (m + 1) := by nlinarith [Nat.mod_lt (m + 1) (by omega : 0 < 2)]
  have hsub2 : 2 * m + m % 2 ≤ 3 * m * m := by
    cases m with | zero => simp | succ x => nlinarith [Nat.mod_lt (x + 1) (by omega : 0 < 2)]
  have hZ : ((2 * phiW (m + 1) : ℕ) : ℤ) = ((2 * (phiW m + phiDiff m) : ℕ) : ℤ) := by
    rw [h1, mul_add 2 (phiW m) (phiDiff m), h2, Nat.sub_sub, Nat.sub_sub]
    push_cast [Nat.cast_sub hsub1, Nat.cast_sub hsub2]
    dsimp only [phiDiff]
    have hmod : (((m + 1) % 2 : ℕ) : ℤ) + ((m % 2 : ℕ) : ℤ) = 1 := by exact_mod_cast (by omega : (m + 1) % 2 + m % 2 = 1)
    push_cast at hmod ⊢; linarith
  have hN : 2 * phiW (m + 1) = 2 * (phiW m + phiDiff m) := by exact_mod_cast hZ
  omega

private lemma phiDiff_mono {a b : ℕ} (h : a ≤ b) : phiDiff a ≤ phiDiff b := by
  dsimp only [phiDiff]; omega

private lemma phiW_subgrad (x u : ℕ) :
    (phiDiff x : ℤ) * ((u : ℤ) - (x : ℤ)) ≤ (phiW u : ℤ) - (phiW x : ℤ) := by
  by_cases hxu : x ≤ u
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxu
    clear hxu
    induction d with
    | zero => simp
    | succ d ih =>
      have hsucc : (phiW (x + (d + 1)) : ℤ) = (phiW (x + d) : ℤ) + (phiDiff (x + d) : ℤ) := by
        rw [show x + (d + 1) = (x + d) + 1 by omega, phiW_succ]; push_cast; rfl
      have hmono : (phiDiff x : ℤ) ≤ (phiDiff (x + d) : ℤ) := by exact_mod_cast phiDiff_mono (by omega : x ≤ x + d)
      push_cast at ih ⊢; linarith
  · have hux : u ≤ x := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hux
    clear hxu hux
    induction d with
    | zero => simp
    | succ d ih =>
      have hsucc : (phiW (u + (d + 1)) : ℤ) = (phiW (u + d) : ℤ) + (phiDiff (u + d) : ℤ) := by
        rw [show u + (d + 1) = (u + d) + 1 by omega, phiW_succ]; push_cast; rfl
      have hmono : (phiDiff (u + d) : ℤ) ≤ (phiDiff (u + (d + 1)) : ℤ) := by
        exact_mod_cast phiDiff_mono (by omega : u + d ≤ u + (d + 1))
      have hd_nn : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg d
      have hmonomul : (phiDiff (u + (d + 1)) : ℤ) * (-(d : ℤ)) ≤ (phiDiff (u + d) : ℤ) * (-(d : ℤ)) := by nlinarith
      push_cast at ih hmonomul hsucc ⊢; linarith

/-- Pure-`ℤ` Abel summation on `Fin N`: non-increasing nonnegative weights `c` and nonnegative
prefix sums `P` imply `0 ≤ ∑ i, c i * d i`. -/
private lemma abel_sum_nonneg : ∀ (N : ℕ) (c d : Fin N → ℤ),
    (∀ i : Fin N, 0 ≤ c i) →
    (∀ i j : Fin N, i ≤ j → c j ≤ c i) →
    (∀ k : Fin N, 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), d i) →
    0 ≤ ∑ i : Fin N, c i * d i := by
  intro N
  induction N with
  | zero => intro _ _ _ _ _; simp
  | succ N ih =>
    intro c d hc_nn hc_dec hP
    by_cases hN0 : N = 0
    · subst hN0
      have h0 := hP ⟨0, by omega⟩
      have hfil : Finset.univ.filter (fun i : Fin 1 => i.1 ≤ 0) = Finset.univ := by
        ext i; simp [Fin.eq_zero i]
      rw [hfil, Fin.sum_univ_one] at h0
      rw [Fin.sum_univ_one]; exact mul_nonneg (hc_nn 0) h0
    · let cN := c (Fin.last N)
      let c' : Fin N → ℤ := fun i => c i.castSucc - cN
      let d' : Fin N → ℤ := fun i => d i.castSucc
      have hc'_nn : ∀ i : Fin N, 0 ≤ c' i := fun i => by
        have := hc_dec i.castSucc (Fin.last N) (Fin.le_last _)
        dsimp only [c', cN]; linarith
      have hc'_dec : ∀ i j : Fin N, i ≤ j → c' j ≤ c' i := fun i j hij => by
        have := hc_dec i.castSucc j.castSucc hij
        dsimp only [c']; linarith
      have hP' : ∀ k : Fin N, 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), d' i := fun k => by
        have hk := hP k.castSucc
        have hEq : ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => i.1 ≤ k.castSucc.1), d i =
            ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), d' i := by
          refine (Finset.sum_nbij Fin.castSucc (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
            (fun _ _ _ _ h => Fin.castSucc_injective N h)
            (fun j hj => by
              have hjk : j.1 ≤ k.1 := (Finset.mem_filter.mp hj).2
              refine ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, Fin.ext rfl⟩)
            (fun _ _ => rfl)).symm
        rwa [← hEq]
      have hih := ih c' d' hc'_nn hc'_dec hP'
      have hP_last : 0 ≤ ∑ i : Fin (N + 1), d i := by
        have h := hP (Fin.last N)
        have hfil : Finset.univ.filter (fun i : Fin (N + 1) => i.1 ≤ (Fin.last N).1) = Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.val_last]; omega
        rwa [hfil] at h
      have hdecomp : ∑ i : Fin (N + 1), c i * d i =
          (∑ i : Fin N, c' i * d' i) + cN * (∑ i : Fin (N + 1), d i) := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
        have hsum : (∑ i : Fin N, c' i * d' i) + ∑ i : Fin N, cN * d i.castSucc =
            ∑ i : Fin N, c i.castSucc * d i.castSucc := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [c', d']; ring
        linarith
      rw [hdecomp]
      exact add_nonneg hih (mul_nonneg (hc_nn (Fin.last N)) hP_last)

/-- **Pure-`ℤ` Discrete Weak Karamata Inequality for `phiW`:**
For any non-increasing `x : Fin N → ℕ` and any `u : Fin N → ℕ` whose prefix sums dominate `x`,
`∑ i, phiW (x i) ≤ ∑ i, phiW (u i)`! (Zero `ℚ`, zero division, ~15 lines via subgradient + Abel!) -/
private lemma karamata_phiW_le {N : ℕ} (x u : Fin N → ℕ)
    (hx_dec : ∀ i j : Fin N, i ≤ j → x j ≤ x i)
    (hpref : ∀ k : Fin N,
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), x i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), u i) :
    ∑ i : Fin N, phiW (x i) ≤ ∑ i : Fin N, phiW (u i) := by
  have habel : 0 ≤ ∑ i : Fin N, (phiDiff (x i) : ℤ) * ((u i : ℤ) - (x i : ℤ)) :=
    abel_sum_nonneg N (fun i => (phiDiff (x i) : ℤ)) (fun i => (u i : ℤ) - (x i : ℤ))
      (fun _ => Nat.cast_nonneg _)
      (fun i j hij => by exact_mod_cast phiDiff_mono (hx_dec i j hij))
      (fun k => by
        rw [Finset.sum_sub_distrib]
        have hk : ((∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), x i : ℕ) : ℤ) ≤
            ((∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), u i : ℕ) : ℤ) := by
          exact_mod_cast hpref k
        push_cast at hk; linarith)
  have hsub : ∑ i : Fin N, (phiDiff (x i) : ℤ) * ((u i : ℤ) - (x i : ℤ)) ≤
      ∑ i : Fin N, ((phiW (u i) : ℤ) - (phiW (x i) : ℤ)) :=
    Finset.sum_le_sum fun i _ => phiW_subgrad (x i) (u i)
  rw [Finset.sum_sub_distrib] at hsub
  have hZ : ((∑ i : Fin N, phiW (x i) : ℕ) : ℤ) ≤ ((∑ i : Fin N, phiW (u i) : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast hZ

private lemma list_map_sum_eq_fin_sum {α : Type*} (L : List α) (f : α → ℕ) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i] := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih]
    symm; exact Fin.sum_univ_succ (fun i : Fin (a :: t).length => f (a :: t)[i])

/-- Sort any `Finset` `F` by `m : α → ℕ` in non-increasing order, preserving sums and giving exact
cardinality-`h` prefix subsets `H_h ⊆ F` for Corrádi bounds! -/
private lemma exists_sorted_fin_enum {α : Type*} [DecidableEq α] (F : Finset α) (m : α → ℕ) :
    ∃ pts : Fin F.card → α,
      (∀ i, pts i ∈ F) ∧
      Function.Injective pts ∧
      (∀ i j : Fin F.card, i ≤ j → m (pts j) ≤ m (pts i)) ∧
      (∀ f : α → ℕ, ∑ i : Fin F.card, f (pts i) = ∑ p ∈ F, f p) := by
  let L := F.toList.mergeSort (fun p q => decide (m q ≤ m p))
  have hperm : L.Perm F.toList := List.mergeSort_perm F.toList _
  have hlen : L.length = F.card := by rw [hperm.length_eq, Finset.length_toList]
  have hnodup : L.Nodup := hperm.nodup_iff.mpr F.nodup_toList
  have hpair : L.Pairwise (fun p q => decide (m q ≤ m p) = true) :=
    List.pairwise_mergeSort (le := fun p q => decide (m q ≤ m p))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b => by
        by_cases h : m b ≤ m a
        · simp [h]
        · simp [show m a ≤ m b by omega]) F.toList
  let pts : Fin F.card → α := fun i => L[i.1]'(by omega)
  refine ⟨pts, ?_, ?_, ?_, ?_⟩
  · intro i; exact Finset.mem_toList.mp (hperm.subset (List.getElem_mem _))
  · intro i j hEq
    have h := (List.Nodup.getElem_inj_iff hnodup).mp hEq
    exact Fin.ext h
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have h := List.pairwise_iff_getElem.mp hpair i.1 j.1 (by omega) (by omega) hlt
      simpa only [decide_eq_true_eq] using h
  · intro f
    have h1 : ∑ i : Fin F.card, f (pts i) = (L.map f).sum := by
      rw [list_map_sum_eq_fin_sum]
      refine Finset.sum_nbij (fun i : Fin F.card => (⟨i.1, by omega⟩ : Fin L.length))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
    rw [h1, (hperm.map f).sum_eq]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

/-- Decidable Corrádi prefix cap check: if `B + 1` violates either quadratic or linear Corrádi,
then `S ≤ B`! -/
private lemma corradi_cap_le (S n s h B : ℕ)
    (hQ : (S : ℤ) ^ 2 - (n : ℤ) * (S : ℤ) ≤ (s : ℤ) * (n : ℤ) * (h : ℤ) * ((h : ℤ) - 1))
    (hL : 2 * ((S : ℤ) - (n : ℤ)) ≤ (s : ℤ) * (h : ℤ) * ((h : ℤ) - 1))
    (hcheck : ((B + 1 : ℕ) : ℤ) * ((B + 1 : ℕ) : ℤ) - (n : ℤ) * ((B + 1 : ℕ) : ℤ) >
        (s : ℤ) * (n : ℤ) * (h : ℤ) * ((h : ℤ) - 1) ∨
      2 * (((B + 1 : ℕ) : ℤ) - (n : ℤ)) > (s : ℤ) * (h : ℤ) * ((h : ℤ) - 1))
    (hBn : n ≤ 2 * (B + 1)) : S ≤ B := by
  by_contra hgt; push Not at hgt
  have hge : ((B + 1 : ℕ) : ℤ) ≤ (S : ℤ) := by exact_mod_cast hgt
  rcases hcheck with hq | hl
  · have hBnZ : (n : ℤ) ≤ 2 * ((B + 1 : ℕ) : ℤ) := by exact_mod_cast hBn
    have hdiff : ((S : ℤ) ^ 2 - (n : ℤ) * (S : ℤ)) - (((B + 1 : ℕ) : ℤ) * ((B + 1 : ℕ) : ℤ) - (n : ℤ) * ((B + 1 : ℕ) : ℤ)) =
        ((S : ℤ) - ((B + 1 : ℕ) : ℤ)) * ((S : ℤ) + ((B + 1 : ℕ) : ℤ) - (n : ℤ)) := by ring
    have hnn : 0 ≤ ((S : ℤ) - ((B + 1 : ℕ) : ℤ)) * ((S : ℤ) + ((B + 1 : ℕ) : ℤ) - (n : ℤ)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · linarith

/-- Reusable Karamata-Corrádi contradiction engine for a padded list majorizer `uL : List ℕ`! -/
private lemma karamata_list_contra {N : ℕ} (x : Fin N → ℕ) (n D : ℕ) (uL : List ℕ)
    (hLN : uL.length ≤ N)
    (hx_ge1 : ∀ i, 1 ≤ x i) (hx_dec : ∀ i j : Fin N, i ≤ j → x j ≤ x i)
    (hsum_ex : ∑ i : Fin N, (x i - 1) = D)
    (hphi_lb : 2 * n * (n - 1) ≤ ∑ i : Fin N, phiW (x i))
    (hpref_x : ∀ k : Fin uL.length, k.1 + 1 < uL.length →
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), x i ≤ (uL.take (k.1 + 1)).sum)
    (hu_ge1 : ∀ v ∈ uL, 1 ≤ v)
    (hu_ex : (uL.map (· - 1)).sum = D)
    (hu_phi : (uL.map phiW).sum < 2 * n * (n - 1)) : False := by
  let u : Fin N → ℕ := fun i => if h : i.1 < uL.length then uL[i.1]'h else 1
  have hu_pref_lt : ∀ k : Fin uL.length,
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), u i = (uL.take (k.1 + 1)).sum := fun k => by
    have hlen : (uL.take (k.1 + 1)).length = k.1 + 1 := by rw [List.length_take]; omega
    have hsum_take : (uL.take (k.1 + 1)).sum = ∑ j : Fin (uL.take (k.1 + 1)).length, (uL.take (k.1 + 1))[j] := by
      simpa [List.map_id] using list_map_sum_eq_fin_sum (uL.take (k.1 + 1)) id
    rw [hsum_take]
    symm
    refine Finset.sum_nbij (fun j => (⟨j.1, by omega⟩ : Fin N))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi => ⟨⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => by
        have hj : j.1 < uL.length := by omega
        simp only [u, hj, ↓reduceDIte]; exact List.getElem_take)
  have hsum_u_ex : ∑ i : Fin N, (u i - 1) = D := by
    rw [← hu_ex, list_map_sum_eq_fin_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.1 < uL.length)]
    have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.1 < uL.length), (u i - 1) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hnot : ¬ i.1 < uL.length := (Finset.mem_filter.mp hi).2
        simp [u, hnot]
    rw [htail, add_zero]
    refine (Finset.sum_nbij (fun j : Fin uL.length => (⟨j.1, by omega⟩ : Fin N))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => by simp only [u, j.2, ↓reduceDIte]; rfl)).symm
  have hpref_all : ∀ k : Fin N,
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), x i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ≤ k.1), u i := fun k => by
    by_cases hk : k.1 + 1 < uL.length
    · rw [hu_pref_lt ⟨k.1, by omega⟩]; exact hpref_x ⟨k.1, by omega⟩ hk
    · let S := Finset.univ.filter fun i : Fin N => i.1 ≤ k.1
      have hx_eq : ∑ i ∈ S, x i = (∑ i ∈ S, (x i - 1)) + S.card := by
        rw [show S.card = ∑ _i ∈ S, 1 by simp, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => (Nat.sub_add_cancel (hx_ge1 i)).symm
      have hu_eq : ∑ i ∈ S, u i = (∑ i ∈ S, (u i - 1)) + S.card := by
        rw [show S.card = ∑ _i ∈ S, 1 by simp, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          dsimp only [u]; split_ifs with h
          · exact (Nat.sub_add_cancel (hu_ge1 _ (List.getElem_mem h))).symm
          · omega
      have hu_all : ∑ i ∈ S, (u i - 1) = D := by
        rw [← hsum_u_ex]
        exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
          have hgt : k.1 < i.1 := by
            have : ¬ i.1 ≤ k.1 := fun hle => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
            omega
          have hnot : ¬ i.1 < uL.length := by omega
          simp [u, hnot]
      have hx_le : ∑ i ∈ S, (x i - 1) ≤ D := by
        rw [← hsum_ex]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      change ∑ i ∈ S, x i ≤ ∑ i ∈ S, u i; omega
  have hphi_u : ∑ i : Fin N, phiW (u i) = (uL.map phiW).sum := by
    rw [list_map_sum_eq_fin_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.1 < uL.length)]
    have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.1 < uL.length), phiW (u i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hnot : ¬ i.1 < uL.length := (Finset.mem_filter.mp hi).2
        simp [u, hnot, phiW]
    rw [htail, add_zero]
    refine (Finset.sum_nbij (fun j : Fin uL.length => (⟨j.1, by omega⟩ : Fin N))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => by simp only [u, j.2, ↓reduceDIte]; rfl)).symm
  have hkar := karamata_phiW_le x u hx_dec hpref_all
  rw [hphi_u] at hkar; omega

private lemma pair_phiW_le_3712 (a b : ℕ) (ha : a ≤ 41) (hb : b ≤ a) (hs : a + b ≤ 70) :
    phiW a + phiW b ≤ 3712 := by
  have h1 := two_mul_phiW a; have h2 := two_mul_phiW b
  have hsub0 : 2 * a + a % 2 ≤ 3 * a * a := by
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simp
    · nlinarith [Nat.mod_lt a (by omega : 0 < 2)]
  have hsub1 : 2 * b + b % 2 ≤ 3 * b * b := by
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · simp
    · nlinarith [Nat.mod_lt b (by omega : 0 < 2)]
  have hZ : ((2 * phiW a + 2 * phiW b : ℕ) : ℤ) ≤ 7424 := by
    rw [Nat.cast_add, h1, h2, Nat.sub_sub, Nat.sub_sub, Nat.cast_sub hsub0, Nat.cast_sub hsub1]
    by_cases h41 : a = 41 ∧ b = 29
    · rw [h41.1, h41.2]; norm_num
    · have haZ : (a : ℤ) ≤ 41 := by exact_mod_cast ha
      have hbZ : (b : ℤ) ≤ (a : ℤ) := by exact_mod_cast hb
      have hsZ : (a : ℤ) + (b : ℤ) ≤ 70 := by exact_mod_cast hs
      have h0b : (0 : ℤ) ≤ (b : ℤ) := Nat.cast_nonneg _
      have hmod0 : (0 : ℤ) ≤ ((a % 2 : ℕ) : ℤ) := Nat.cast_nonneg _
      have hmod1 : (0 : ℤ) ≤ ((b % 2 : ℕ) : ℤ) := Nat.cast_nonneg _
      push_cast at hmod0 hmod1 ⊢
      by_cases he : a = 41
      · have hb28 : (b : ℤ) ≤ 28 := by exact_mod_cast (show b ≤ 28 by omega)
        have ha41 : (a : ℤ) = 41 := by exact_mod_cast he
        nlinarith
      · have ha40 : (a : ℤ) ≤ 40 := by exact_mod_cast (show a ≤ 40 by omega)
        by_cases h40 : a + b ≤ 40
        · have hs40 : (a : ℤ) + (b : ℤ) ≤ 40 := by exact_mod_cast h40
          nlinarith
        · have hs40 : (40 : ℤ) ≤ (a : ℤ) + (b : ℤ) := by exact_mod_cast (show 40 ≤ a + b by omega)
          have hprod1 : (0 : ℤ) ≤ (40 - (a : ℤ)) * (40 - (b : ℤ)) := mul_nonneg (by linarith) (by linarith)
          have hprod2 : (0 : ℤ) ≤ (70 - ((a : ℤ) + (b : ℤ))) * ((a : ℤ) + (b : ℤ) - 40) :=
            mul_nonneg (by linarith) (by linarith)
          nlinarith
  have hN : 2 * phiW a + 2 * phiW b ≤ 7424 := by exact_mod_cast hZ
  omega

/-- **`[FRONT A.9]` Upgraded `Q_7⁻¹(0)` All-Affine Cover Over `𝔽₂`: `≥ 68` (`[68, 82]`, Beating Track 31's `67`):** -/
theorem ip_f2_b7_affine_cover_ge_68 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 7 → ZMod 2) × (Fin 7 → ZMod 2)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 7 (z α + w) = 0)
    (hcov : ∀ p : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2),
      hyperbolicQ (ZMod 2) 7 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    68 ≤ I.card := by
  classical
  have hge67 := ip_f2_odd_affine_cover_ge_2pow2k_add_3 (k := 3) (by omega) I z W hin hcov
  norm_num at hge67
  by_contra hlt; push Not at hlt
  have hI67 : I.card = 67 := by omega
  have hext : ∀ α : ι, ∃ W' : Submodule (ZMod 2) ((Fin 7 → ZMod 2) × (Fin 7 → ZMod 2)),
      α ∈ I → finrank (ZMod 2) W' = 7 ∧ W α ≤ W' ∧ ∀ w ∈ W', hyperbolicQ (ZMod 2) 7 (z α + w) = 0 := fun α => by
    by_cases hα : α ∈ I
    · obtain ⟨W', hd, hle, hQ'⟩ := hyperbolic_f2_affine_sheet_extends_to_dim_b (z α) (W α) (hin α hα)
      exact ⟨W', fun _ => ⟨hd, hle, hQ'⟩⟩
    · exact ⟨⊥, fun h => absurd h hα⟩
  choose W' hW' using hext
  have hcov' : ∀ p, hyperbolicQ (ZMod 2) 7 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W' α) := fun p hp => by
    obtain ⟨α, hα, hpS⟩ := hcov p hp; exact ⟨α, hα, (hW' α hα).2.1 hpS⟩
  obtain ⟨F0, m, _, hm_def, _, hF0_card, hm_ge1, _, hsum_ex, hphi_lb, hep_ub, hpair_dir⟩ :=
    f2_odd_cover_core (k := 3) (by omega) I z W' (fun α hα => (hW' α hα).1) (fun α hα => (hW' α hα).2.2) hcov'
  rw [hI67] at hsum_ex hphi_lb hep_ub hpair_dir
  norm_num at hF0_card hsum_ex hphi_lb
  have h64 : 2 ^ (2 * 3) = 64 := by norm_num
  rw [h64] at hep_ub hpair_dir
  obtain ⟨pts, hpts_mem, hpts_inj, hpts_dec, hpts_sum⟩ := exists_sorted_fin_enum F0 m
  let x : Fin F0.card → ℕ := fun i => m (pts i)
  have hx_ge1 : ∀ i, 1 ≤ x i := fun i => hm_ge1 (pts i) (hpts_mem i)
  have hsum_ex_x : ∑ i : Fin F0.card, (x i - 1) = 320 := by rw [hpts_sum (fun p => m p - 1)]; exact hsum_ex
  have hphi_lb_x : 8844 ≤ ∑ i : Fin F0.card, phiW (x i) := by rw [hpts_sum (fun p => phiW (m p))]; exact hphi_lb
  -- Every point has m(p) ≤ 41 (since 2 * epM 42 = 840 > 837 = 3 * (320 - 41))
  have hm_le41 : ∀ i : Fin F0.card, x i ≤ 41 := fun i => by
    have hep := hep_ub (pts i) (hpts_mem i)
    change 2 * epM (x i) ≤ (67 - 64) * ((2 * (67 - 64) - 1) * 64 - (x i - 1)) at hep
    by_contra hgt; push Not at hgt
    have h4 := four_mul_epM_ge (x i)
    have h42 : 42 * 40 ≤ x i * (x i - 2) := Nat.mul_le_mul hgt (by omega)
    omega
  -- Prefix Corrádi helper
  have hpref_cor : ∀ (h : ℕ) (hh : h ≤ F0.card),
      let S := ∑ i ∈ Finset.univ.filter (fun i : Fin F0.card => i.1 < h), x i
      (S : ℤ) ^ 2 - 67 * (S : ℤ) ≤ 3 * 67 * (h : ℤ) * ((h : ℤ) - 1) ∧
      2 * ((S : ℤ) - 67) ≤ 3 * (h : ℤ) * ((h : ℤ) - 1) := fun h hh => by
    let idx := Finset.univ.filter fun i : Fin F0.card => i.1 < h
    let H := idx.image pts
    have hH_card : H.card = h := by
      rw [Finset.card_image_of_injective _ hpts_inj]
      have hbij : idx.card = (Finset.univ : Finset (Fin h)).card :=
        Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ hEq => Fin.ext (by injection hEq))
          (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hSH : ∑ p ∈ H, ((I.filter fun α => p ∈ affineSheetSet (z α) (W' α)).card : ℤ) = ∑ i ∈ idx, (x i : ℤ) := by
      rw [Finset.sum_congr rfl fun p _ => by rw [← hm_def p],
        Finset.sum_image (fun a _ b _ hab => hpts_inj hab)]
    have hcor := corradi_subset_bounds H I (fun p α => p ∈ affineSheetSet (z α) (W' α)) 3
      (fun p hp q hq => by
        rcases Finset.mem_image.mp hp with ⟨ip, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hq) with ⟨iq, _, rfl⟩
        exact hpair_dir (pts ip) (hpts_mem ip) (pts iq)
          (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hq, hpts_mem iq⟩))
    rw [hI67, hH_card] at hcor
    simpa only [idx, hSH, Nat.cast_sum, Nat.cast_ofNat] using hcor
  have hF0_ge3 : 3 ≤ F0.card := by omega
  let i0 : Fin F0.card := ⟨0, by omega⟩
  let i1 : Fin F0.card := ⟨1, by omega⟩
  let i2 : Fin F0.card := ⟨2, by omega⟩
  by_cases hcase : x i0 + x i1 ≤ 63
  · -- Case 1: x 0 + x 1 ≤ 63 → single Karamata majorizer u7_c1!
    let u7 : List ℕ := [41, 22, 18] ++ List.replicate 12 14 ++ List.replicate 7 13 ++ [3]
    have hulen : u7.length = 23 := by decide
    have hcheck_all : ∀ k : Fin u7.length, 2 ≤ k.1 → k.1 + 1 < u7.length →
        let B := (u7.take (k.1 + 1)).sum
        let h := k.1 + 1
        (((B + 1 : ℕ) : ℤ) * ((B + 1 : ℕ) : ℤ) - 67 * ((B + 1 : ℕ) : ℤ) > 3 * 67 * (h : ℤ) * ((h : ℤ) - 1) ∨
         2 * (((B + 1 : ℕ) : ℤ) - 67) > 3 * (h : ℤ) * ((h : ℤ) - 1)) ∧ 67 ≤ 2 * (B + 1) := by decide
    refine karamata_list_contra x 67 320 u7 (by rw [hF0_card]; decide) hx_ge1 hpts_dec hsum_ex_x
      (by simpa using hphi_lb_x) ?_ (by decide) (by decide) (by decide)
    intro k hklt
    have hfil_eq : Finset.univ.filter (fun i : Fin F0.card => i.1 ≤ k.1) =
        Finset.univ.filter (fun i : Fin F0.card => i.1 < k.1 + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfil_eq]
    by_cases hk0 : k.1 = 0
    · have hfil0 : Finset.univ.filter (fun i : Fin F0.card => i.1 < k.1 + 1) = {i0} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, i0]; omega
      rw [hfil0, Finset.sum_singleton, hk0]; exact hm_le41 i0
    · by_cases hk1 : k.1 = 1
      · have hfil1 : Finset.univ.filter (fun i : Fin F0.card => i.1 < k.1 + 1) = {i0, i1} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, i0, i1]; omega
        rw [hfil1, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [i0, i1] at this), hk1]
        exact hcase
      · have hk2 : 2 ≤ k.1 := by omega
        have ⟨hQ, hL⟩ := hpref_cor (k.1 + 1) (by have := k.2; omega)
        have ⟨hchk, hBn⟩ := hcheck_all k hk2 hklt
        exact corradi_cap_le _ 67 3 (k.1 + 1) (u7.take (k.1 + 1)).sum hQ hL hchk hBn
  · -- Case 2: 64 ≤ x 0 + x 1 → linear Corrádi forces x 0 + x 1 ≤ 70 and x 2 ≤ 12!
    have h64 : 64 ≤ x i0 + x i1 := by omega
    have hfil2 : Finset.univ.filter (fun i : Fin F0.card => i.1 < 2) = {i0, i1} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, i0, i1]; omega
    have hfil3 : Finset.univ.filter (fun i : Fin F0.card => i.1 < 3) = {i0, i1, i2} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, i0, i1, i2]; omega
    have hcor2 := (hpref_cor 2 (by omega)).2
    have hcor3 := (hpref_cor 3 (by omega)).2
    rw [hfil2, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [i0, i1] at this)] at hcor2
    have hi01 : i0 ∉ ({i1, i2} : Finset (Fin F0.card)) := by simp [i0, i1, i2, Fin.ext_iff]
    have hi12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
    rw [hfil3, Finset.sum_insert hi01, Finset.sum_pair hi12] at hcor3
    have hsum12_le70 : x i0 + x i1 ≤ 70 := by omega
    have hsum123_le76 : x i0 + x i1 + x i2 ≤ 76 := by omega
    have hx2_le12 : x i2 ≤ 12 := by omega
    have hpair_phi : phiW (x i0) + phiW (x i1) ≤ 3712 :=
      pair_phiW_le_3712 (x i0) (x i1) (hm_le41 i0) (hpts_dec i0 i1 (by simp [Fin.le_def, i0, i1])) hsum12_le70
    have htail_pt : ∀ i : Fin F0.card, 2 ≤ i.1 → 11 * phiW (x i) ≤ 204 * (x i - 1) := fun i hi => by
      have hle12 : x i ≤ 12 := (hpts_dec i2 i (by simp [Fin.le_def, i2]; exact hi)).trans hx2_le12
      have hge1 := hx_ge1 i
      interval_cases h : x i <;> decide
    let S2 : Finset (Fin F0.card) := Finset.univ.filter fun i => 2 ≤ i.1
    have hpart_sum : ∀ f : Fin F0.card → ℕ, ∑ i : Fin F0.card, f i = f i0 + f i1 + ∑ i ∈ S2, f i := fun f => by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin F0.card => i.1 < 2) f]
      have hcomp : Finset.univ.filter (fun i : Fin F0.card => ¬ i.1 < 2) = S2 := by
        ext i; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfil2, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [i0, i1] at this), hcomp]
    have htail_ex : ∑ i ∈ S2, (x i - 1) ≤ 258 := by
      have h := hpart_sum (fun i => x i - 1)
      rw [hsum_ex_x] at h
      have h1 := hx_ge1 i0; have h2 := hx_ge1 i1; omega
    have htail_phi : 11 * ∑ i ∈ S2, phiW (x i) ≤ 204 * 258 := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ S2, 11 * phiW (x i) ≤ ∑ i ∈ S2, 204 * (x i - 1) :=
            Finset.sum_le_sum fun i hi => htail_pt i (Finset.mem_filter.mp hi).2
        _ = 204 * ∑ i ∈ S2, (x i - 1) := (Finset.mul_sum _ _ _).symm
        _ ≤ 204 * 258 := Nat.mul_le_mul_left _ htail_ex
    have htot := hpart_sum (fun i => phiW (x i))
    omega

/-- Symbolic-`b` full-cube monochromatic cover lifting lemma: ANY zero-fiber cover lower bound `L`
on `Q_b⁻¹(0)` over `𝔽₂` lifts unconditionally to `L + (2^b - 1)` on the full `2b`-bit cube! -/
private lemma ip_f2_full_cube_cover_ge_of_zero_fiber {b L : ℕ} {ι : Type*} (hb : 1 ≤ b)
    (hL : ∀ (I0 : Finset ι)
      (z : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2))
      (W : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2))),
      (∀ α ∈ I0, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (z α + w) = 0) →
      (∀ p : (Fin b → ZMod 2) × (Fin b → ZMod 2),
        hyperbolicQ (ZMod 2) b p = 0 → ∃ α ∈ I0, p ∈ affineSheetSet (z α) (W α)) →
      L ≤ I0.card)
    (I : Finset ι)
    (z : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hmono : ∀ α ∈ I, ∃ val : ZMod 2, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (z α + w) = val)
    (hcov : ∀ p : (Fin b → ZMod 2) × (Fin b → ZMod 2), ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    L + (2 ^ b - 1) ≤ I.card := by
  classical
  let V := (Fin b → ZMod 2) × (Fin b → ZMod 2)
  let I0 := I.filter fun α => hyperbolicQ (ZMod 2) b (z α) = 0
  let I1 := I.filter fun α => ¬ (hyperbolicQ (ZMod 2) b (z α) = 0)
  have hpart := card_filter_add_not' I (fun α => hyperbolicQ (ZMod 2) b (z α) = 0)
  have hconst_z : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (z α + w) = hyperbolicQ (ZMod 2) b (z α) := fun α hα w hw => by
    obtain ⟨val, hval⟩ := hmono α hα
    have h0 : hyperbolicQ (ZMod 2) b (z α) = val := by simpa using hval 0 (W α).zero_mem
    rw [hval w hw, h0]
  have hI0_ge : L ≤ I0.card :=
    hL I0 z W
      (fun α hα w hw => by have hα' := Finset.mem_filter.mp hα; rw [hconst_z α hα'.1 w hw, hα'.2])
      (fun p hp => by
        obtain ⟨α, hα, hpS⟩ := hcov p
        have hQα : hyperbolicQ (ZMod 2) b (z α) = 0 := by
          have h := hconst_z α hα (p - z α) hpS; rw [add_sub_cancel] at h; rw [← h, hp]
        exact ⟨α, Finset.mem_filter.mpr ⟨hα, hQα⟩, hpS⟩)
  let F1 : Finset V := Finset.univ.filter fun p => hyperbolicQ (ZMod 2) b p = 1
  have hF1_card : F1.card = 2 ^ (b - 1) * (2 ^ b - 1) := by
    have hF0 := hyperbolic_fiber0_card_general (K := ZMod 2) hb
    rw [ZMod.card] at hF0
    have hF0_eq : (Finset.univ.filter fun p : V => hyperbolicQ (ZMod 2) b p = 0).card =
        2 ^ (b - 1) * (2 ^ b + 2 - 1) := by
      rw [← hF0]; refine congrArg Finset.card (Finset.ext fun p => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have htot := card_filter_add_not' (Finset.univ : Finset V) (fun p => hyperbolicQ (ZMod 2) b p = 0)
    have hF1_eq : Finset.univ.filter (fun p : V => ¬ (hyperbolicQ (ZMod 2) b p = 0)) = F1 := by
      ext p; simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_cases (hyperbolicQ (ZMod 2) b p) with h | h <;> simp [h]
    have hV : (Finset.univ : Finset V).card = 2 ^ (b - 1) * (2 * 2 ^ b) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ZMod.card, ← pow_add,
        show 2 * 2 ^ b = 2 ^ (b + 1) by rw [pow_succ'], ← pow_add]
      congr 1; omega
    rw [hF1_eq, hF0_eq, hV] at htot
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
    have hZ : ((F1.card : ℕ) : ℤ) = ((2 ^ (b - 1) * (2 ^ b - 1) : ℕ) : ℤ) := by
      have htotZ : ((2 ^ (b - 1) * (2 ^ b + 2 - 1) + F1.card : ℕ) : ℤ) =
          ((2 ^ (b - 1) * (2 * 2 ^ b) : ℕ) : ℤ) := by exact_mod_cast htot
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 ^ b + 2), Nat.cast_sub h1] at htotZ ⊢
      linarith
    exact_mod_cast hZ
  have hF1_cov : F1 ⊆ I1.biUnion fun α => Finset.univ.filter fun p => p ∈ affineSheetSet (z α) (W α) := fun p hp => by
    obtain ⟨α, hα, hpS⟩ := hcov p
    have hp1 : hyperbolicQ (ZMod 2) b p = 1 := by simp only [F1, Finset.mem_filter] at hp; exact hp.2
    have hQα : hyperbolicQ (ZMod 2) b (z α) ≠ 0 := by
      have h := hconst_z α hα (p - z α) hpS; rw [add_sub_cancel] at h
      rw [← h, hp1]; exact one_ne_zero
    exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, hQα⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpS⟩⟩
  have hmul : 2 ^ (b - 1) * (2 ^ b - 1) ≤ I1.card * 2 ^ (b - 1) := calc
    2 ^ (b - 1) * (2 ^ b - 1) = F1.card := hF1_card.symm
    _ ≤ (I1.biUnion fun α => Finset.univ.filter fun p => p ∈ affineSheetSet (z α) (W α)).card := Finset.card_le_card hF1_cov
    _ ≤ ∑ α ∈ I1, (Finset.univ.filter fun p => p ∈ affineSheetSet (z α) (W α)).card := Finset.card_biUnion_le
    _ ≤ ∑ _α ∈ I1, 2 ^ (b - 1) := Finset.sum_le_sum fun α hα => by
        have hα' := Finset.mem_filter.mp hα
        have hlt := hyperbolic_no_dim_b_sheet_in_nonzero_fiber (z α) (W α)
          (hyperbolicQ (ZMod 2) b (z α)) hα'.2 (hconst_z α hα'.1)
        rw [card_affineSheet', ZMod.card]
        exact Nat.pow_le_pow_right (by omega) (by omega)
    _ = I1.card * 2 ^ (b - 1) := by simp
  rw [mul_comm (2 ^ (b - 1))] at hmul
  have hI1_ge : 2 ^ b - 1 ≤ I1.card := Nat.le_of_mul_le_mul_right hmul (by positivity)
  change I0.card + I1.card = I.card at hpart; omega

/-- **`[FRONT A.10]` Upgraded Full 14-Bit Cube `Q_7` Monochromatic Cover Over `𝔽₂`: `≥ 195` (`[195, 209]`):** -/
theorem ip_f2_b7_full_cube_cover_ge_195 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 7 → ZMod 2) × (Fin 7 → ZMod 2)))
    (hmono : ∀ α ∈ I, ∃ val : ZMod 2, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 7 (z α + w) = val)
    (hcov : ∀ p : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2), ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    195 ≤ I.card := by
  have h := ip_f2_full_cube_cover_ge_of_zero_fiber (b := 7) (L := 68) (by omega)
    (fun I0 z0 W0 hin0 hcov0 => ip_f2_b7_affine_cover_ge_68 I0 z0 W0 hin0 hcov0) I z W hmono hcov
  norm_num at h; exact h

/-- **`[FRONT A.11]` Upgraded `Q_9⁻¹(0)` All-Affine Cover Over `𝔽₂`: `≥ 261` (`[261, 274]`, Beating Track 31's `259`):** -/
theorem ip_f2_b9_affine_cover_ge_261 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 9 → ZMod 2) × (Fin 9 → ZMod 2)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 9 (z α + w) = 0)
    (hcov : ∀ p : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2),
      hyperbolicQ (ZMod 2) 9 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    261 ≤ I.card := by
  classical
  have hge259 := ip_f2_odd_affine_cover_ge_2pow2k_add_3 (k := 4) (by omega) I z W hin hcov
  norm_num at hge259
  by_contra hlt; push Not at hlt
  have hext : ∀ α : ι, ∃ W' : Submodule (ZMod 2) ((Fin 9 → ZMod 2) × (Fin 9 → ZMod 2)),
      α ∈ I → finrank (ZMod 2) W' = 9 ∧ W α ≤ W' ∧ ∀ w ∈ W', hyperbolicQ (ZMod 2) 9 (z α + w) = 0 := fun α => by
    by_cases hα : α ∈ I
    · obtain ⟨W', hd, hle, hQ'⟩ := hyperbolic_f2_affine_sheet_extends_to_dim_b (z α) (W α) (hin α hα)
      exact ⟨W', fun _ => ⟨hd, hle, hQ'⟩⟩
    · exact ⟨⊥, fun h => absurd h hα⟩
  choose W' hW' using hext
  have hcov' : ∀ p, hyperbolicQ (ZMod 2) 9 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W' α) := fun p hp => by
    obtain ⟨α, hα, hpS⟩ := hcov p hp; exact ⟨α, hα, (hW' α hα).2.1 hpS⟩
  obtain ⟨F0, m, _, hm_def, _, hF0_card, hm_ge1, _, hsum_ex, hphi_lb, hep_ub, hpair_dir⟩ :=
    f2_odd_cover_core (k := 4) (by omega) I z W' (fun α hα => (hW' α hα).1) (fun α hα => (hW' α hα).2.2) hcov'
  norm_num at hF0_card
  have h256 : 2 ^ (2 * 4) = 256 := by norm_num
  rw [h256] at hsum_ex hep_ub hpair_dir
  obtain ⟨pts, hpts_mem, hpts_inj, hpts_dec, hpts_sum⟩ := exists_sorted_fin_enum F0 m
  let x : Fin F0.card → ℕ := fun i => m (pts i)
  have hx_ge1 : ∀ i, 1 ≤ x i := fun i => hm_ge1 (pts i) (hpts_mem i)
  have hcase_elim : ∀ (n s D : ℕ) (uL : List ℕ),
      I.card = n → s = n - 256 → D = (2 * s - 1) * 256 → uL.length ≤ 131328 →
      (∀ i : Fin F0.card, x i ≤ uL.headD 0) →
      (∀ k : Fin uL.length, 1 ≤ k.1 → k.1 + 1 < uL.length →
        let B := (uL.take (k.1 + 1)).sum
        let h := k.1 + 1
        (((B + 1 : ℕ) : ℤ) * ((B + 1 : ℕ) : ℤ) - (n : ℤ) * ((B + 1 : ℕ) : ℤ) >
          (s : ℤ) * (n : ℤ) * (h : ℤ) * ((h : ℤ) - 1) ∨
         2 * (((B + 1 : ℕ) : ℤ) - (n : ℤ)) > (s : ℤ) * (h : ℤ) * ((h : ℤ) - 1)) ∧ n ≤ 2 * (B + 1)) →
      (∀ v ∈ uL, 1 ≤ v) → (uL.map (· - 1)).sum = D → (uL.map phiW).sum < 2 * n * (n - 1) → False := by
    intro n s D uL hIn hs hD hulen hhead hchk hu1 huex huphi
    have hsum_ex_x : ∑ i : Fin F0.card, (x i - 1) = D := by
      rw [hpts_sum (fun p => m p - 1)]; rw [hIn, ← hs, ← hD] at hsum_ex; exact hsum_ex
    have hphi_lb_x : 2 * n * (n - 1) ≤ ∑ i : Fin F0.card, phiW (x i) := by
      rw [hpts_sum (fun p => phiW (m p))]; rw [hIn] at hphi_lb; exact hphi_lb
    refine karamata_list_contra x n D uL (by omega) hx_ge1 hpts_dec hsum_ex_x hphi_lb_x ?_ hu1 huex huphi
    intro k hklt
    have hfil_eq : Finset.univ.filter (fun i : Fin F0.card => i.1 ≤ k.1) =
        Finset.univ.filter (fun i : Fin F0.card => i.1 < k.1 + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfil_eq]
    by_cases hk0 : k.1 = 0
    · have hfil0 : Finset.univ.filter (fun i : Fin F0.card => i.1 < k.1 + 1) = {⟨0, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hfil0, Finset.sum_singleton, hk0]
      cases uL with
      | nil => exact absurd k.2 (by simp)
      | cons a tl => simpa using hhead ⟨0, by omega⟩
    · have hk1 : 1 ≤ k.1 := by omega
      let h := k.1 + 1
      let idx := Finset.univ.filter fun i : Fin F0.card => i.1 < h
      let H := idx.image pts
      have hH_card : H.card = h := by
        rw [Finset.card_image_of_injective _ hpts_inj]
        have hbij : idx.card = (Finset.univ : Finset (Fin h)).card :=
          Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ hEq => Fin.ext (by injection hEq))
            (fun j _ => ⟨⟨j.1, by have := k.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      have hSH : ∑ p ∈ H, ((I.filter fun α => p ∈ affineSheetSet (z α) (W' α)).card : ℤ) = ∑ i ∈ idx, (x i : ℤ) := by
        rw [Finset.sum_congr rfl fun p _ => by rw [← hm_def p],
          Finset.sum_image (fun a _ b _ hab => hpts_inj hab)]
      have hcor := corradi_subset_bounds H I (fun p α => p ∈ affineSheetSet (z α) (W' α)) s
        (fun p hp q hq => by
          rcases Finset.mem_image.mp hp with ⟨ip, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hq) with ⟨iq, _, rfl⟩
          have hd := hpair_dir (pts ip) (hpts_mem ip) (pts iq)
            (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hq, hpts_mem iq⟩)
          rw [hIn, ← hs] at hd; exact hd)
      rw [hIn, hH_card] at hcor
      have hcor' : (∑ i ∈ idx, (x i : ℤ)) ^ 2 - (n : ℤ) * (∑ i ∈ idx, (x i : ℤ)) ≤
          (s : ℤ) * (n : ℤ) * (h : ℤ) * ((h : ℤ) - 1) ∧
          2 * ((∑ i ∈ idx, (x i : ℤ)) - (n : ℤ)) ≤ (s : ℤ) * (h : ℤ) * ((h : ℤ) - 1) := by
        simpa only [hSH] using hcor
      have ⟨hc, hBn⟩ := hchk k hk1 hklt
      exact corradi_cap_le (∑ i ∈ idx, x i) n s h (uL.take (k.1 + 1)).sum
        (by simpa [Nat.cast_sum] using hcor'.1) (by simpa [Nat.cast_sum] using hcor'.2) hc hBn
  have hcases : I.card = 259 ∨ I.card = 260 := by omega
  rcases hcases with h259 | h260
  · let u259 : List ℕ := [132, 132] ++ List.replicate 32 26 ++ List.replicate 9 25 ++ [3]
    refine hcase_elim 259 3 1280 u259 h259 rfl rfl (by decide) ?_ (by decide) (by decide) (by decide) (by decide)
    intro i; change x i ≤ 132
    have hep := hep_ub (pts i) (hpts_mem i); rw [h259] at hep
    change 2 * epM (x i) ≤ (259 - 256) * ((2 * (259 - 256) - 1) * 256 - (x i - 1)) at hep
    by_contra hgt; push Not at hgt
    have h4 := four_mul_epM_ge (x i)
    have h133 : 133 * 131 ≤ x i * (x i - 2) := Nat.mul_le_mul hgt (by omega)
    omega
  · let u260 : List ℕ := [134, 133] ++ List.replicate 30 31 ++ List.replicate 21 30 ++ [19]
    refine hcase_elim 260 4 1792 u260 h260 rfl rfl (by decide) ?_ (by decide) (by decide) (by decide) (by decide)
    intro i; change x i ≤ 134
    have hep := hep_ub (pts i) (hpts_mem i); rw [h260] at hep
    change 2 * epM (x i) ≤ (260 - 256) * ((2 * (260 - 256) - 1) * 256 - (x i - 1)) at hep
    by_contra hgt; push Not at hgt
    have h4 := four_mul_epM_ge (x i)
    have h135 : 135 * 133 ≤ x i * (x i - 2) := Nat.mul_le_mul hgt (by omega)
    omega

/-- **`[FRONT A.12]` Upgraded Full 18-Bit Cube `Q_9` Monochromatic Cover Over `𝔽₂`: `≥ 772` (`[772, 785]`):** -/
theorem ip_f2_b9_full_cube_cover_ge_772 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 9 → ZMod 2) × (Fin 9 → ZMod 2)))
    (hmono : ∀ α ∈ I, ∃ val : ZMod 2, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 9 (z α + w) = val)
    (hcov : ∀ p : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2), ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    772 ≤ I.card := by
  have h := ip_f2_full_cube_cover_ge_of_zero_fiber (b := 9) (L := 261) (by omega)
    (fun I0 z0 W0 hin0 hcov0 => ip_f2_b9_affine_cover_ge_261 I0 z0 W0 hin0 hcov0) I z W hmono hcov
  norm_num at h; exact h

open Classical in
/-- **`[FRONT A.13]` Hypothetical 19-Sheet `Q_5⁻¹(0)` Affine Cover Multiplicity Window (`6 ≤ max_p m(p) ≤ 18`):**
1. **Unconditional upper ceiling (`≤ 18`):** In ANY 19-sheet affine cover of `Q_5⁻¹(0)` over `𝔽₂`,
   NO point lies in all 19 sheets (else a shift-automorphism reduces it to a 19-sheet linear cover,
   contradicting `ip_f2_b5_linear_cover_exact_20`).
2. **Lower ceiling (`≥ 6`):** In ANY 19-sheet dim-5 affine cover of `Q_5⁻¹(0)` over `𝔽₂` (and every
   affine cover extends to dim 5 by `hyperbolic_f2_affine_sheet_extends_to_dim_b`), SOME point in
   `Q_5⁻¹(0)` has multiplicity `≥ 6` (since `∀ m ≤ 5, phiW m ≤ 8 (m - 1)` yields `684 ≤ 640`). -/
theorem ip_f2_b5_affine19_mult_window {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))
    (hcard : I.card = 19)
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2),
      hyperbolicQ (ZMod 2) 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    (∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 p = 0 →
      (I.filter fun α => p ∈ affineSheetSet (z α) (W α)).card ≤ 18) ∧
    ((∀ α ∈ I, finrank (ZMod 2) (W α) = 5) →
      ∃ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 p = 0 ∧
        6 ≤ (I.filter fun α => p ∈ affineSheetSet (z α) (W α)).card) := by
  classical
  constructor
  · intro p hpQ
    by_contra hgt; push Not at hgt
    have hall : ∀ α ∈ I, p ∈ affineSheetSet (z α) (W α) := by
      have hEq : I.filter (fun α => p ∈ affineSheetSet (z α) (W α)) = I :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      intro α hα; rw [← hEq] at hα; exact (Finset.mem_filter.mp hα).2
    let U0 := Submodule.span (ZMod 2) ({p} : Set ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))
    have hU0 : ∀ u ∈ U0, hyperbolicQ (ZMod 2) 5 u = 0 := fun u hu => by
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩; rw [hyperbolicQ_smul, hpQ, mul_zero]
    obtain ⟨Wref, hdref, hle_ref, hQref⟩ := hyperbolic_linear_extends_to_max' U0 hU0
    have hp_ref : p ∈ Wref := hle_ref (Submodule.subset_span (Set.mem_singleton p))
    obtain ⟨Φ, hΦ⟩ := exists_shift_equiv_f2 p Wref hdref fun w hw => hQref (p + w) (Wref.add_mem hp_ref hw)
    have hge20 := ip_f2_b5_linear_cover_exact_20.1 I (fun α => (W α).map Φ.symm.toLinearMap)
      (fun α hα w hw => by
        rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
        change hyperbolicQ (ZMod 2) 5 (Φ.symm u) = 0
        rw [← hΦ (Φ.symm u), Φ.apply_symm_apply]
        have h1 : (p - z α) + u ∈ W α := (W α).add_mem (hall α hα) hu
        have h2 := hin α hα _ h1; rwa [show z α + (p - z α + u) = p + u by abel] at h2)
      (fun q hq => by
        have hQp : hyperbolicQ (ZMod 2) 5 (p + Φ q) = 0 := by rw [hΦ q, hq]
        obtain ⟨α, hα, hmem⟩ := hcov (p + Φ q) hQp
        refine ⟨α, hα, Submodule.mem_map.mpr ⟨Φ q, ?_, Φ.symm_apply_apply q⟩⟩
        have h1 : Φ q = ((p + Φ q) - z α) - (p - z α) := by abel
        rw [h1]; exact (W α).sub_mem hmem (hall α hα))
    omega
  · intro hdim
    obtain ⟨F0, m, hF0_mem, hm_def, _, _, hm_ge1, _, hsum_ex, hphi_lb, _, _⟩ :=
      f2_odd_cover_core (k := 2) (by omega) I z W hdim hin hcov
    rw [hcard] at hsum_ex hphi_lb; norm_num at hsum_ex hphi_lb
    by_contra hall; push Not at hall
    have hle5 : ∀ p ∈ F0, m p ≤ 5 := fun p hp => by
      rw [hm_def p]
      have := hall p ((hF0_mem p).mp hp); omega
    have hpt : ∀ p ∈ F0, phiW (m p) ≤ 8 * (m p - 1) := fun p hp => by
      have h1 := hm_ge1 p hp; have h5 := hle5 p hp
      interval_cases h : m p <;> decide
    have hub : ∑ p ∈ F0, phiW (m p) ≤ 640 := calc
      ∑ p ∈ F0, phiW (m p) ≤ ∑ p ∈ F0, 8 * (m p - 1) := Finset.sum_le_sum hpt
      _ = 8 * ∑ p ∈ F0, (m p - 1) := (Finset.mul_sum _ _ _).symm
      _ = 8 * 80 := by rw [hsum_ex]
      _ = 640 := by norm_num
    omega

/-! #### Explicit Kernel-Verified 6-Sheet Genuinely Non-Linear Affine Cover of `Q_3⁻¹(0)` Over `𝔽₂` (`[WALL]`) -/

private def mkQ3Pt (x0 x1 x2 y0 y1 y2 : ZMod 2) : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) :=
  (![x0, x1, x2], ![y0, y1, y2])

private def q3WallZ : Fin 6 → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)
  | 0 => mkQ3Pt 0 0 0 0 0 0
  | 1 => mkQ3Pt 1 0 1 0 0 0
  | 2 => mkQ3Pt 1 1 1 0 0 0
  | 3 => mkQ3Pt 1 1 0 0 0 0
  | 4 => mkQ3Pt 1 1 0 0 0 0
  | 5 => mkQ3Pt 1 0 1 0 0 0

private def q3WallB : Fin 6 → Fin 3 → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)
  | 0, 0 => mkQ3Pt 1 0 0 0 0 0 | 0, 1 => mkQ3Pt 0 1 0 0 0 0 | 0, 2 => mkQ3Pt 0 0 1 0 0 0
  | 1, 0 => mkQ3Pt 1 0 1 0 1 0 | 1, 1 => mkQ3Pt 0 1 0 0 1 1 | 1, 2 => mkQ3Pt 0 0 0 1 0 1
  | 2, 0 => mkQ3Pt 1 1 0 0 1 0 | 2, 1 => mkQ3Pt 0 0 1 0 0 1 | 2, 2 => mkQ3Pt 0 0 0 1 1 0
  | 3, 0 => mkQ3Pt 1 0 0 1 0 0 | 3, 1 => mkQ3Pt 0 1 0 0 1 0 | 3, 2 => mkQ3Pt 0 0 1 0 0 0
  | 4, 0 => mkQ3Pt 1 0 0 1 0 1 | 4, 1 => mkQ3Pt 0 1 0 0 0 1 | 4, 2 => mkQ3Pt 0 0 1 1 1 0
  | 5, 0 => mkQ3Pt 1 0 0 0 1 0 | 5, 1 => mkQ3Pt 0 1 0 1 0 1 | 5, 2 => mkQ3Pt 0 0 1 0 1 1

private def q3WallLin (i : Fin 6) :
    ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) →ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun v j := hyperbolicPolar (ZMod 2) 3 (q3WallB i j) v
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => by simp [map_smul]

private def q3WallW (i : Fin 6) : Submodule (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :=
  LinearMap.ker (q3WallLin i)

private def q3Decode (n : Fin 64) : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) :=
  (fun i => if (n.1 / 2 ^ i.1) % 2 = 1 then 1 else 0,
   fun i => if (n.1 / 2 ^ (3 + i.1)) % 2 = 1 then 1 else 0)

private def q3Encode (p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) : Fin 64 :=
  ⟨(p.1 0).val + 2 * (p.1 1).val + 4 * (p.1 2).val +
   8 * (p.2 0).val + 16 * (p.2 1).val + 32 * (p.2 2).val, by
    have h0 := (p.1 0).val_lt; have h1 := (p.1 1).val_lt; have h2 := (p.1 2).val_lt
    have h3 := (p.2 0).val_lt; have h4 := (p.2 1).val_lt; have h5 := (p.2 2).val_lt
    omega⟩

private lemma q3Decode_encode (p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :
    q3Decode (q3Encode p) = p := by
  have hall : ∀ (a0 a1 a2 b0 b1 b2 : ZMod 2),
      q3Decode (q3Encode (mkQ3Pt a0 a1 a2 b0 b1 b2)) = mkQ3Pt a0 a1 a2 b0 b1 b2 := by decide
  have hp : p = mkQ3Pt (p.1 0) (p.1 1) (p.1 2) (p.2 0) (p.2 1) (p.2 2) := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  conv_lhs => rw [hp]
  conv_rhs => rw [hp]
  exact hall (p.1 0) (p.1 1) (p.1 2) (p.2 0) (p.2 1) (p.2 2)

private def q3WallCheckBool : Bool :=
  (List.finRange 6).all (fun i =>
    ((List.finRange 64).filter fun n =>
      (List.finRange 3).all fun j => decide (hyperbolicPolar (ZMod 2) 3 (q3WallB i j) (q3Decode n) = 0)).length == 8 &&
    (List.finRange 64).all fun n =>
      let w := q3Decode n
      !((List.finRange 3).all fun j => decide (hyperbolicPolar (ZMod 2) 3 (q3WallB i j) w = 0)) ||
      decide (hyperbolicQ (ZMod 2) 3 (q3WallZ i + w) = 0)) &&
  (List.finRange 64).all (fun n =>
    let p := q3Decode n
    !(decide (hyperbolicQ (ZMod 2) 3 p = 0)) ||
    (let cnt := ((List.finRange 6).filter fun i =>
        (List.finRange 3).all fun j => decide (hyperbolicPolar (ZMod 2) 3 (q3WallB i j) (p - q3WallZ i) = 0)).length;
      decide (1 ≤ cnt ∧ cnt ≤ 3)))

private lemma q3WallCheckBool_eq_true : q3WallCheckBool = true := by decide

open Classical in
/-- **`[FRONT A.14 / WALL]` Explicit Kernel-Verified 6-Sheet Genuinely Non-Linear Affine Cover of `Q_3⁻¹(0)` Over `𝔽₂`:**
There exist 6 maximal (3-dimensional) affine sheets `z_i + W_i ⊆ Q_3⁻¹(0)` covering all 36 points
of `Q_3⁻¹(0)` over `𝔽₂` such that **EVERY point has multiplicity `≤ 3 < 6`** (so NO point lies in all
6 sheets — ruling out any generic "tight `φ(m)` cover must concentrate at a common point" argument!). -/
theorem q3_f2_nonlinear_cover_6_wall :
    ∃ (z : Fin 6 → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))
      (W : Fin 6 → Submodule (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))),
      (∀ i, finrank (ZMod 2) (W i) = 3) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) 3 (z i + w) = 0) ∧
      (∀ p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2), hyperbolicQ (ZMod 2) 3 p = 0 →
        ∃ i, p ∈ affineSheetSet (z i) (W i)) ∧
      (∀ p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2), hyperbolicQ (ZMod 2) 3 p = 0 →
        (Finset.univ.filter fun i : Fin 6 => p ∈ affineSheetSet (z i) (W i)).card ≤ 3) := by
  classical
  have hchk := q3WallCheckBool_eq_true
  simp only [q3WallCheckBool, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, decide_eq_false_iff_not] at hchk
  have hmem_iff : ∀ (i : Fin 6) (v : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)),
      v ∈ q3WallW i ↔ ((List.finRange 3).all fun j => decide (hyperbolicPolar (ZMod 2) 3 (q3WallB i j) v = 0)) = true := fun i v => by
    simp only [q3WallW, LinearMap.mem_ker, q3WallLin, LinearMap.coe_mk, AddHom.coe_mk,
      funext_iff, Pi.zero_apply, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  have hdec_inj : Function.Injective q3Decode := fun a b hEq => by
    have h1 : ∀ n : Fin 64, q3Encode (q3Decode n) = n := by decide
    rw [← h1 a, ← h1 b, hEq]
  refine ⟨q3WallZ, q3WallW, ?_, ?_, ?_, ?_⟩
  · intro i
    have h8 : ((List.finRange 64).filter fun n =>
        (List.finRange 3).all fun j => decide (hyperbolicPolar (ZMod 2) 3 (q3WallB i j) (q3Decode n) = 0)).length = 8 :=
      (hchk.1 i).1
    have hcard_W : (Finset.univ.filter fun v : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) => v ∈ q3WallW i).card = 8 := by
      have hbij : (Finset.univ.filter fun v => v ∈ q3WallW i).card =
          (Finset.univ.filter fun n : Fin 64 =>
            ((List.finRange 3).all fun j => decide (hyperbolicPolar (ZMod 2) 3 (q3WallB i j) (q3Decode n) = 0)) = true).card :=
        Finset.card_bij (fun v _ => q3Encode v)
          (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [q3Decode_encode]; exact (hmem_iff i v).mp (Finset.mem_filter.mp hv).2⟩)
          (fun a _ b _ h => by rw [← q3Decode_encode a, ← q3Decode_encode b, h])
          (fun n hn => ⟨q3Decode n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff i _).mpr (Finset.mem_filter.mp hn).2⟩, by
            have h1 : ∀ m : Fin 64, q3Encode (q3Decode m) = m := by decide
            exact h1 n⟩)
      rw [hbij, ← h8, ← List.toFinset_card_of_nodup ((List.nodup_finRange 64).filter _)]
      congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_filter, List.mem_finRange]
    have hpow : 2 ^ finrank (ZMod 2) (q3WallW i) = 8 := by
      have h1 : (Finset.univ.filter fun v => v ∈ q3WallW i).card = Fintype.card (q3WallW i) :=
        (Fintype.card_subtype (· ∈ q3WallW i)).symm
      rw [h1, Module.card_eq_pow_finrank (K := ZMod 2) (V := q3WallW i), ZMod.card] at hcard_W
      exact hcard_W
    have h23 : 2 ^ finrank (ZMod 2) (q3WallW i) = 2 ^ 3 := by norm_num; exact hpow
    exact Nat.pow_right_injective (by omega : 2 ≤ 2) h23
  · intro i w hw
    have hn := (hchk.1 i).2 (q3Encode w)
    rw [q3Decode_encode] at hn
    rcases hn with hfalse | hQ
    · exact absurd ((hmem_iff i w).mp hw) (by simp [hfalse])
    · exact hQ
  · intro p hpQ
    have hn := hchk.2 (q3Encode p)
    rw [q3Decode_encode] at hn
    rcases hn with hne | hcnt
    · exact absurd hpQ hne
    · have hpos : 0 < ((List.finRange 6).filter fun i =>
          (List.finRange 3).all fun j => decide (hyperbolicPolar (ZMod 2) 3 (q3WallB i j) (p - q3WallZ i) = 0)).length := by omega
      rcases List.length_pos_iff_exists_mem.mp hpos with ⟨i, hi⟩
      rw [List.mem_filter] at hi
      exact ⟨i, (hmem_iff i (p - q3WallZ i)).mpr hi.2⟩
  · intro p hpQ
    have hn := hchk.2 (q3Encode p)
    rw [q3Decode_encode] at hn
    rcases hn with hne | hcnt
    · exact absurd hpQ hne
    · have hcard_eq : (Finset.univ.filter fun i : Fin 6 => p ∈ affineSheetSet (q3WallZ i) (q3WallW i)).card =
          ((List.finRange 6).filter fun i =>
            (List.finRange 3).all fun j => decide (hyperbolicPolar (ZMod 2) 3 (q3WallB i j) (p - q3WallZ i) = 0)).length := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 6).filter _)]
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
          List.mem_finRange]
        exact hmem_iff i (p - q3WallZ i)
      rw [hcard_eq]; exact hcnt.2


end Section2F2OddGrowth

end RectAvoidAndHyperbolicGrowth.Proofs
