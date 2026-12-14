module

public import MultiformCubicKoszul.MultiFormRigidity

/-!
# Front B (Part III): Infinite Multi-Form Galois `det₃` Witness Family & Universal All-`s`
  `6s` Galois Obstruction Family on `(𝔽_{2^{3s}})³ ≅ 𝔽₂^{9s}`

Establishes `galois_det3_multiform_contraction_rank_exact`, `galois_det3_multiform_koszul_rigidity`,
`galois_cubic_obstruction_family_all_s` (exact uniform contraction rank `6s` with a strictly
non-Koszul degree-6 syzygy for every `s ≥ 1`), and the unified bounds summary
`multiform_cubic_koszul_bounds_all_s`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiformCubicKoszul.Proofs

open scoped BigOperators Matrix
open Module Submodule

section FrontBGaloisWitness

/-- Helper: contracting a pulled-back 3-form equals pulling back the contracted 2-form. -/
private lemma contractAlt3_compLinearMap {E E' : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddCommGroup E'] [Module (ZMod 2) E'] (f : E' →ₗ[ZMod 2] E) (τ : AltFormOn E 3) (v : E') :
    (contractAlt3 (τ.compLinearMap f) v).bilin = (pullAlt2 f (contractAlt3 τ (f v))).bilin := by
  ext x y
  change τ (f ∘ ![v, x, y]) = τ ![f v, f x, f y]
  congr 1; funext r; fin_cases r <;> rfl

/-- Alternating 3-form `v ↦ lam (det_L v)` on `(GaloisField 2 m)^3` for any `𝔽₂`-linear functional `lam`. -/
noncomputable def galoisDet3AltForm (m : ℕ) (lam : GaloisField 2 m →ₗ[ZMod 2] ZMod 2) :
    AltFormOn (Fin 3 → GaloisField 2 m) 3 where
  toFun v := lam (Matrix.detRowAlternating v)
  map_update_add' := fun v i x y => by
    have hdec : ‹DecidableEq (Fin 3)› = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec
    rw [Matrix.detRowAlternating.map_update_add, map_add]
  map_update_smul' := fun v i c x => by
    have hdec : ‹DecidableEq (Fin 3)› = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec
    have hsm : (c : ZMod 2) • x = (algebraMap (ZMod 2) (GaloisField 2 m) c) • x :=
      (algebraMap_smul (GaloisField 2 m) c x).symm
    rw [hsm, Matrix.detRowAlternating.map_update_smul, smul_eq_mul, ← Algebra.smul_def, map_smul]; rfl
  map_eq_zero_of_eq' := fun v {i j} heq hne => by
    rw [Matrix.detRowAlternating.map_eq_zero_of_eq v heq hne, map_zero]

/-- Reusable Galois `det₃` exact contraction-rank helper: for ANY `m ≥ 1`, `L = GaloisField 2 m`,
and ANY nonzero `𝔽₂`-linear functional `λ : L →ₗ[ZMod 2] ZMod 2`, the alternating 3-form
`galoisDet3AltForm m λ` on `Fin 3 → L` has exact uniform contraction rank `2 * m`. -/
lemma det3_contraction_rank_exact_of_functional (m : ℕ) (hm : 1 ≤ m)
    (lam : GaloisField 2 m →ₗ[ZMod 2] ZMod 2) (hlam : lam ≠ 0) :
    ∀ v : Fin 3 → GaloisField 2 m, v ≠ 0 →
      finrank (ZMod 2) (LinearMap.range (contractAlt3 (galoisDet3AltForm m lam) v).bilin) = 2 * m := by
  intro v hv
  let L := GaloisField 2 m
  let V := Fin 3 → L
  let τV : AltFormOn V 3 := galoisDet3AltForm m lam
  have hL_dim : finrank (ZMod 2) L = m := GaloisField.finrank 2 (by omega)
  have hV_dim : finrank (ZMod 2) V = 3 * m := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hL_dim]
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : L, lam u₀ = 1 := by
    by_contra hall; push Not at hall
    exact hlam (LinearMap.ext fun x => (zmod2_eq_zero_or_one (lam x)).elim id fun h => absurd h (hall x))
  let detL : V [⋀^Fin 3]→ₗ[L] L := Matrix.detRowAlternating
  let f : L →ₗ[ZMod 2] V :=
    { toFun := fun a => a • v, map_add' := fun a₁ a₂ => add_smul a₁ a₂ v,
      map_smul' := fun c a => funext fun i => by
        change (c • a) * v i = c • (a * v i); rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def] }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]; intro a ha
    by_contra ha0; exact hv (funext fun i => (smul_eq_zero.mp (congrFun ha i)).resolve_left ha0)
  have hline_dim : finrank (ZMod 2) (LinearMap.range f) = m := by rw [LinearMap.finrank_range_of_inj hinj, hL_dim]
  have hker_eq : LinearMap.ker (contractAlt3 τV v).bilin = LinearMap.range f := by
    ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range, f, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro hx; by_contra hnot
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 3, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
      let α : L := x i₀ * (v i₀)⁻¹; let x' : V := x - α • v
      have hx'i : x' i₀ = 0 := by
        change x i₀ - (x i₀ * (v i₀)⁻¹) * v i₀ = 0; rw [mul_assoc, inv_mul_cancel₀ hi₀, mul_one, sub_self]
      have hx'ne : x' ≠ 0 := fun h0 => hnot ⟨α, (sub_eq_zero.mp h0).symm⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j : Fin 3, x' j ≠ 0 := by by_contra h; push Not at h; exact hx'ne (funext h)
      have hij : j₀ ≠ i₀ := fun h => hj₀ (h ▸ hx'i)
      obtain ⟨k₀, hki, hkj⟩ : ∃ k₀ : Fin 3, k₀ ≠ i₀ ∧ k₀ ≠ j₀ := by
        fin_cases i₀ <;> fin_cases j₀ <;> first | contradiction | decide
      let e_k : V := Pi.single k₀ (1 : L)
      have hdet_eq : detL ![v, x, e_k] = detL ![v, x', e_k] := by
        have h1 : x = x' + α • v := by simp [x']
        have hupd := detL.map_update_add ![v, x', e_k] 1 x' (α • v)
        have hsm := detL.map_update_smul ![v, v, e_k] 1 α v
        have hzero : detL ![v, v, e_k] = 0 := detL.map_eq_zero_of_eq ![v, v, e_k] (i := 0) (j := 1) rfl (by decide)
        have h2 : Function.update ![v, x', e_k] 1 (x' + α • v) = ![v, x, e_k] := by ext r; fin_cases r <;> simp [h1]
        have h3 : Function.update ![v, x', e_k] 1 x' = ![v, x', e_k] := by ext r; fin_cases r <;> simp
        have h4 : Function.update ![v, x', e_k] 1 (α • v) = Function.update ![v, v, e_k] 1 (α • v) := by ext r; fin_cases r <;> simp
        have h5 : Function.update ![v, v, e_k] 1 v = ![v, v, e_k] := by ext r; fin_cases r <;> simp
        rw [h2, h3, h4, hsm, h5, hzero, smul_zero, add_zero] at hupd; exact hupd
      have hdet_ne : detL ![v, x, e_k] ≠ 0 := by
        rw [hdet_eq]; change (Matrix.of ![v, x', e_k]).det ≠ 0; rw [Matrix.det_fin_three]
        fin_cases i₀ <;> fin_cases j₀ <;> fin_cases k₀ <;> simp_all [e_k, Matrix.of_apply]
      let y : V := ((detL ![v, x, e_k])⁻¹ * u₀) • e_k
      have hdet_y : detL ![v, x, y] = u₀ := by
        have h1 := detL.map_update_smul ![v, x, e_k] 2 ((detL ![v, x, e_k])⁻¹ * u₀) e_k
        have h2 : Function.update ![v, x, e_k] 2 (((detL ![v, x, e_k])⁻¹ * u₀) • e_k) = ![v, x, y] := by
          ext r; fin_cases r <;> simp [y]
        have h3 : Function.update ![v, x, e_k] 2 e_k = ![v, x, e_k] := by ext r; fin_cases r <;> simp
        rw [h2, h3, smul_eq_mul] at h1; rw [h1]; field_simp
      have h0 := LinearMap.congr_fun hx y; change lam (detL ![v, x, y]) = 0 at h0
      rw [hdet_y, hu₀] at h0; exact one_ne_zero h0
    · rintro ⟨a, rfl⟩; refine LinearMap.ext fun y => ?_
      change lam (detL ![v, a • v, y]) = 0
      have hsm := detL.map_update_smul ![v, v, y] 1 a v
      have hzero : detL ![v, v, y] = 0 := detL.map_eq_zero_of_eq ![v, v, y] (i := 0) (j := 1) rfl (by decide)
      have h1 : Function.update ![v, v, y] 1 (a • v) = ![v, a • v, y] := by ext r; fin_cases r <;> simp
      have h2 : Function.update ![v, v, y] 1 v = ![v, v, y] := by ext r; fin_cases r <;> simp
      rw [h1, h2, hzero, smul_zero] at hsm; rw [hsm, map_zero]
  have hrn := LinearMap.finrank_range_add_finrank_ker (contractAlt3 τV v).bilin
  rw [hker_eq] at hrn
  dsimp only [τV, V, L] at hrn hV_dim hline_dim
  omega

/-- **Infinite Multi-Form Exact Contraction-Rank Realization (`s` Coordinates of `det_{𝔽_{2^m}}`):**
For EVERY `1 ≤ s ≤ m`, taking `s` basis coordinate projections of `det_{𝔽_{2^m}}` on `(𝔽_{2^m})^3 ≅ 𝔽₂^{3m}`
produces `τ : Fin s → AltFormOn (Fin (3 * m) → ZMod 2) 3` where EVERY nonzero `𝔽₂`-combination
`∑ c_i τ_i` has EXACT uniform contraction rank `2 * m` at EVERY nonzero vector `v`! -/
theorem galois_det3_multiform_contraction_rank_exact (s m : ℕ) (hs : 1 ≤ s) (hsm : s ≤ m) :
    ∃ τ : Fin s → AltFormOn (Fin (3 * m) → ZMod 2) 3,
      ∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin) = 2 * m := by
  let L := GaloisField 2 m
  have hL_dim : finrank (ZMod 2) L = m := GaloisField.finrank 2 (by omega)
  let V := Fin 3 → L
  have hV_dim : finrank (ZMod 2) V = 3 * m := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hL_dim]
  let b : Module.Basis (Fin m) (ZMod 2) L := (Module.finBasis (ZMod 2) L).reindex (finCongr hL_dim)
  let τV : Fin s → AltFormOn V 3 := fun i => galoisDet3AltForm m (b.coord ⟨i.1, by omega⟩)
  let eV : V ≃ₗ[ZMod 2] (Fin (3 * m) → ZMod 2) :=
    (Module.finBasis (ZMod 2) V).equivFun.trans (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hV_dim).symm)
  refine ⟨fun i => (τV i).compLinearMap eV.symm.toLinearMap, fun c hc v hv => ?_⟩
  let lam : L →ₗ[ZMod 2] ZMod 2 := ∑ i : Fin s, c i • b.coord ⟨i.1, by omega⟩
  have hlam_ne : lam ≠ 0 := fun h0 => hc (funext fun i => by
    have := LinearMap.congr_fun h0 (b ⟨i.1, by omega⟩)
    simp only [lam, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self] at this
    have hdiag : ∀ j : Fin s, c j * (Finsupp.single (⟨i.1, by omega⟩ : Fin m) (1 : ZMod 2) ⟨j.1, by omega⟩) =
        if j = i then c i else 0 := fun j => by
      by_cases hji : j = i
      · subst hji; simp
      · have hne : (⟨j.1, by omega⟩ : Fin m) ≠ ⟨i.1, by omega⟩ := fun h =>
          hji (Fin.ext (by simpa using congrArg Fin.val h))
        rw [Finsupp.single_eq_of_ne hne, mul_zero]; simp [hji]
    simp_rw [hdiag] at this; simpa using this)
  have hev_ne : eV.symm v ≠ 0 := fun h0 => hv (by rw [← eV.apply_symm_apply v, h0, map_zero])
  let τComb : AltFormOn V 3 := galoisDet3AltForm m lam
  have hsum_form : (∑ i : Fin s, c i • (τV i).compLinearMap eV.symm.toLinearMap) =
      τComb.compLinearMap eV.symm.toLinearMap := by
    ext w; rw [altFormOn_sum_apply]
    change ∑ i : Fin s, c i * b.coord ⟨i.1, by omega⟩ (Matrix.detRowAlternating (eV.symm.toLinearMap ∘ w)) =
      lam (Matrix.detRowAlternating (eV.symm.toLinearMap ∘ w))
    simp only [lam, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hsum_form, contractAlt3_compLinearMap, show eV.symm.toLinearMap v = eV.symm v from rfl]
  let Φ : ((Fin (3 * m) → ZMod 2) →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun f => f.comp eV.toLinearMap, invFun := fun g => g.comp eV.symm.toLinearMap,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun f => LinearMap.ext fun x => by simp, right_inv := fun g => LinearMap.ext fun x => by simp }
  have hmap : (LinearMap.range (pullAlt2 eV.symm.toLinearMap (contractAlt3 τComb (eV.symm v))).bilin).map Φ.toLinearMap =
      LinearMap.range (contractAlt3 τComb (eV.symm v)).bilin := by
    ext f; simp only [Submodule.mem_map, LinearMap.mem_range]
    exact ⟨fun ⟨_, ⟨x, rfl⟩, hfx⟩ => ⟨eV.symm x, by rw [← hfx]; exact LinearMap.ext fun y => by simp [Φ, pullAlt2]⟩,
      fun ⟨x, hfx⟩ => ⟨_, ⟨eV x, rfl⟩, by rw [← hfx]; exact LinearMap.ext fun y => by simp [Φ, pullAlt2]⟩⟩
  rw [← Φ.finrank_map_eq, hmap]
  exact det3_contraction_rank_exact_of_functional m (by omega) lam hlam_ne (eV.symm v) hev_ne

/-- **Infinite Non-Vacuous Multi-Form Rigidity Family for EVERY `s ≥ 1`:**
For EVERY `s ≥ 1` and EVERY `m` with `9 * s ^ 2 + 9 * s + 2 ≤ 2 * m`, produces explicit
`τ : Fin s → AltFormOn (Fin (3 * m) → ZMod 2) 3` with exact uniform contraction rank `2 * m`,
100% Koszul-trivial degree-6 syzygies, and exact kernel dimension `s * (s + 1) / 2`! -/
theorem galois_det3_multiform_koszul_rigidity (s m : ℕ) (hs : 1 ≤ s)
    (hm : 9 * s ^ 2 + 9 * s + 2 ≤ 2 * m) :
    ∃ τ : Fin s → AltFormOn (Fin (3 * m) → ZMod 2) 3,
      (∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin) = 2 * m) ∧
      (∀ u : Fin s → AltFormOn (Fin (3 * m) → ZMod 2) 3, ∑ i : Fin s, wedgeAlt (τ i) (u i) = 0 →
        ∃ c : Fin s → Fin s → ZMod 2, (∀ i j, c i j = c j i) ∧ ∀ i, u i = ∑ j : Fin s, c i j • τ j) ∧
      finrank (ZMod 2) (LinearMap.ker (multiWedgeAlt3 τ)) = s * (s + 1) / 2 := by
  have hsm : s ≤ m := by nlinarith
  obtain ⟨τ, hrk⟩ := galois_det3_multiform_contraction_rank_exact s m hs hsm
  have hτ_ne : τ ≠ 0 := fun h0 => by
    let c0 : Fin s → ZMod 2 := Pi.single ⟨0, hs⟩ (1 : ZMod 2)
    have hc : c0 ≠ 0 := fun h => by have := congrFun h ⟨0, hs⟩; simp [c0] at this
    let v0 : Fin (3 * m) → ZMod 2 := Pi.single ⟨0, by omega⟩ (1 : ZMod 2)
    have hv : v0 ≠ 0 := fun h => by have := congrFun h ⟨0, by omega⟩; simp [v0] at this
    have h1 := hrk c0 hc v0 hv
    have h2 : (contractAlt3 (∑ i : Fin s, c0 i • τ i) v0).bilin = 0 := by
      rw [h0]; simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero]; ext x y; rfl
    rw [h2, LinearMap.range_zero, finrank_bot] at h1; omega
  obtain ⟨h1, h2⟩ := multiform_cubic_wedge_cubic_koszul_rigidity hs τ hτ_ne
    (fun c hc v hv => by rw [hrk c hc v hv]; omega)
  exact ⟨τ, hrk, h1, h2⟩

end FrontBGaloisWitness

/-! ============================================================================
    SECTION 3 (FRONT B — SHARPNESS): UNIVERSAL ALL-`s` GALOIS `6s` OBSTRUCTION
    FAMILY ON `(𝔽_{2^{3s}})³ ≅ (𝔽_{2^s})⁹ ≅ 𝔽₂^{9s}`
    ============================================================================ -/

section FrontBGaloisObstruction6s

/-- Helper: in any commutative ring of characteristic 2, `(-1 : R) = 1`, hence `∑ r : Fin 4, f r * det_3(submatrix) = 0`
whenever `f` is one of the 3 columns of a `4 × 3` matrix! -/
private lemma det4_repeated_col_sum_zero {K : Type*} [CommRing K] [CharP K 2]
    (M : Matrix (Fin 4) (Fin 3) K) (j : Fin 3) :
    ∑ r : Fin 4, M r j * (M.submatrix r.succAbove id).det = 0 := by
  let N : Matrix (Fin 4) (Fin 4) K := fun r c => Fin.cases (M r j) (fun c' => M r c') c
  have hdet0 : N.det = 0 :=
    Matrix.det_zero_of_column_eq (i := 0) (j := j.succ) (Fin.succ_ne_zero j).symm fun r => by simp [N]
  rw [Matrix.det_succ_column_zero] at hdet0
  have hsign : ∀ r : Fin 4, (-1 : K) ^ r.1 = 1 := fun r => by
    have hm1 : (-1 : K) = 1 := by
      have h2 : (1 : K) + 1 = 0 := by
        rw [one_add_one_eq_two]; exact_mod_cast CharP.cast_eq_zero K 2
      calc (-1 : K) = (-1 : K) + (1 + 1) := by rw [h2, add_zero]
        _ = 1 := by ring
    rw [hm1, one_pow]
  rw [← hdet0]; refine Finset.sum_congr rfl fun r _ => ?_
  rw [hsign r, one_mul]; rfl

/-- **FRONT B UNIVERSAL LOWER BOUND — All-`s` Galois `6s` Cubic × Cubic Obstruction Family:**
For EVERY `s ≥ 1`, working on `V = L³ ≅ K⁹ ≅ 𝔽₂^{9s}` where `L = GaloisField 2 (3 * s)` and
`K = {x : L | x^(2^s) = x} ≅ 𝔽_{2^s}` (`[L : K] = 3`), constructs explicit alternating 3-forms
`τ, u : Fin s → AltFormOn (Fin (9 * s) → ZMod 2) 3` satisfying:
1. **Exact uniform contraction rank `6s`:** for EVERY nonzero `c : Fin s → ZMod 2` and EVERY
   nonzero `v : Fin (9 * s) → ZMod 2`, `sympRank(ι_v (∑_i c_i τ_i)) = 6 * s`;
2. **Exact multi-form degree-6 syzygy:** `∑_i τ_i ∧ u_i = 0` in `Λ⁶(𝔽₂^{9s})`;
3. **Strictly non-Koszul:** `¬ ∃ c : Fin s → Fin s → ZMod 2, ∀ i, u i = ∑ j, c i j • τ j`
   (witnessed on Block 0 where EVERY `τ j` vanishes while `u 0` evaluates to `1`).

This proves ANY universal multi-form `Λ³ ∧ Λ³ → Λ⁶` contraction-rank rigidity threshold `R(s)`
MUST satisfy `R(s) > 6 * s` for EVERY `s ≥ 1`! -/
theorem galois_cubic_obstruction_family_all_s (s : ℕ) (hs : 1 ≤ s) :
    ∃ (τ u : Fin s → AltFormOn (Fin (9 * s) → ZMod 2) 3),
      (∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : Fin (9 * s) → ZMod 2, v ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin) = 6 * s) ∧
      (∑ i : Fin s, wedgeAlt (τ i) (u i) = 0) ∧
      ¬ ∃ c : Fin s → Fin s → ZMod 2, ∀ i : Fin s, u i = ∑ j : Fin s, c i j • τ j := by
  let L := GaloisField 2 (3 * s)
  have hL_char2 : CharP L 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) L).injective 2
  have hL_dim : finrank (ZMod 2) L = 3 * s := GaloisField.finrank 2 (by omega)
  let : DecidableEq L := Classical.decEq L
  let : Fintype L := Fintype.ofEquiv (Fin (3 * s) → ZMod 2)
    ((Module.finBasis (ZMod 2) L).reindex (finCongr hL_dim)).equivFun.symm.toEquiv
  have hL_card : Fintype.card L = 2 ^ (3 * s) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (3 * s) (by omega)
  -- Define the subfield K = {x : L | x^(2^s) = x} of cardinality 2^s (so [L : K] = 3)!
  let q : ℕ := 2 ^ s
  have hq_ge2 : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs; simpa [q] using this
  have hq3_gt1 : 1 < q ^ 3 := by
    have : 2 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq_ge2 3; omega
  have hneg_eq : ∀ x : L, -x = x := fun x => by
    have h2 : x + x = 0 := by
      have h11 : (1 : L) + 1 = 0 := by rw [one_add_one_eq_two]; exact_mod_cast CharP.cast_eq_zero L 2
      calc x + x = ((1 : L) + 1) * x := by ring
        _ = 0 := by rw [h11, zero_mul]
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; calc -x + -x = -(x + x) := by ring
      _ = 0 := by rw [h2, neg_zero])
  let K : Subfield L :=
    { carrier := { x : L | x ^ q = x }
      mul_mem' := fun {a b} ha hb => by change (a * b) ^ q = a * b; rw [mul_pow, ha, hb]
      one_mem' := one_pow q
      add_mem' := fun {a b} ha hb => by
        change (a + b) ^ (2 ^ s) = a + b
        rw [add_pow_char_pow (p := 2) a b s, ha, hb]
      zero_mem' := zero_pow (by positivity)
      neg_mem' := fun {a} ha => by change (-a) ^ q = -a; rw [hneg_eq]; exact ha
      inv_mem' := fun {a} ha => by change a⁻¹ ^ q = a⁻¹; rw [inv_pow, ha] }
  have hK_char2 : CharP K 2 := ⟨fun n => by
    rw [← Subtype.coe_inj]; push_cast; exact CharP.cast_eq_zero_iff L 2 n⟩
  let : DecidablePred (· ∈ (K : Set L)) := Classical.decPred _
  -- Prove Fintype.card K = q = 2^s using cyclicity of Lˣ!
  have hK_card : Fintype.card K = q := by
    have hLx_card : Fintype.card Lˣ = q ^ 3 - 1 := by
      rw [Fintype.card_units, hL_card, show q ^ 3 = 2 ^ (3 * s) by dsimp only [q]; rw [← Nat.pow_mul, mul_comm]]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
    have hord_g : orderOf g = q ^ 3 - 1 := by
      rw [← hLx_card, ← Nat.card_eq_fintype_card]; exact orderOf_eq_card_of_forall_mem_zpowers hg
    let m0 : ℕ := q ^ 2 + q + 1
    have hfact : q ^ 3 - 1 = (q - 1) * m0 := by
      have h1 : (q - 1) * (q ^ 2 + q + 1) + 1 = q ^ 3 := by
        zify [show 1 ≤ q by omega]; ring
      dsimp only [m0]; omega
    have hm0_pos : 0 < m0 := by dsimp only [m0]; positivity
    let h : Lˣ := g ^ m0
    have hord_h : orderOf h = q - 1 := by
      rw [orderOf_pow' g (by omega : m0 ≠ 0), hord_g, hfact]
      have hgcd : Nat.gcd ((q - 1) * m0) m0 = m0 := Nat.gcd_eq_right (dvd_mul_left m0 (q - 1))
      rw [hgcd, Nat.mul_div_cancel _ hm0_pos]
    -- Every nonzero x ∈ K corresponds uniquely to h^r for r : Fin (q - 1)!
    let toK : Option (Fin (q - 1)) → K := fun o =>
      match o with
      | none => ⟨0, zero_pow (by positivity)⟩
      | some r => ⟨((h ^ r.1 : Lˣ) : L), by
          change ((h ^ r.1 : Lˣ) : L) ^ q = ((h ^ r.1 : Lˣ) : L)
          have hhq : h ^ (q - 1) = 1 := by rw [← hord_h]; exact pow_orderOf_eq_one h
          have hpow : ∀ n : ℕ, (h ^ n) ^ q = h ^ n := fun n => by
            have hq_eq : q = (q - 1) + 1 := by omega
            conv_lhs => rw [hq_eq, pow_succ, ← pow_mul, mul_comm n (q - 1), pow_mul, hhq, one_pow, one_mul]
          exact_mod_cast congrArg Units.val (hpow r.1)⟩
    have htoK_inj : Function.Injective toK := by
      intro o₁ o₂ heq
      cases o₁ with
      | none =>
        cases o₂ with
        | none => rfl
        | some r₂ =>
          exfalso; have := congrArg Subtype.val heq
          exact (h ^ r₂.1).ne_zero this.symm
      | some r₁ =>
        cases o₂ with
        | none =>
          exfalso; have := congrArg Subtype.val heq
          exact (h ^ r₁.1).ne_zero this
        | some r₂ =>
          congr 1; apply Fin.ext
          have hu : h ^ r₁.1 = h ^ r₂.1 := Units.ext (congrArg Subtype.val heq)
          wlog hle : r₁.1 ≤ r₂.1 generalizing r₁ r₂
          · exact (this r₂ r₁ heq.symm hu.symm (by omega)).symm
          have hsub : h ^ (r₂.1 - r₁.1) = 1 := by
            have h1 : h ^ r₁.1 * h ^ (r₂.1 - r₁.1) = h ^ r₁.1 * 1 := by
              rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hu]
            exact mul_left_cancel h1
          have hdvd : orderOf h ∣ (r₂.1 - r₁.1) := orderOf_dvd_of_pow_eq_one hsub
          rw [hord_h] at hdvd
          have hlt : r₂.1 - r₁.1 < q - 1 := by omega
          have h0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
          omega
    have htoK_surj : Function.Surjective toK := by
      rintro ⟨x, hx⟩
      by_cases hx0 : x = 0
      · exact ⟨none, Subtype.ext hx0.symm⟩
      · let u : Lˣ := Units.mk0 x hx0
        have huq : u ^ (q - 1) = 1 := Units.ext (by
          change x ^ (q - 1) = 1
          have hmul : x ^ (q - 1) * x = 1 * x := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q), one_mul]; exact hx
          exact mul_right_cancel₀ hx0 hmul)
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
        let n0 : ℕ := (n % ((q ^ 3 - 1 : ℕ) : ℤ)).toNat
        have hpos : (0 : ℤ) < ((q ^ 3 - 1 : ℕ) : ℤ) := by omega
        have hn0_lt : n0 < q ^ 3 - 1 := by
          have h1 := Int.emod_nonneg n (ne_of_gt hpos)
          have h2 := Int.emod_lt_of_pos n hpos
          omega
        have hgn0 : g ^ n0 = u := by
          rw [← hn]
          have hdiv : n = ((q ^ 3 - 1 : ℕ) : ℤ) * (n / ((q ^ 3 - 1 : ℕ) : ℤ)) + (n0 : ℤ) := by
            have hnn := Int.emod_nonneg n (ne_of_gt hpos)
            have hmod : (n0 : ℤ) = n % ((q ^ 3 - 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
            rw [hmod]; exact (Int.mul_ediv_add_emod n _).symm
          conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, ← hord_g, pow_orderOf_eq_one, one_zpow, one_mul, zpow_natCast]
        have hdvd_tot : (q - 1) * m0 ∣ n0 * (q - 1) := by
          rw [← hfact, ← hord_g]
          exact orderOf_dvd_of_pow_eq_one (by rw [pow_mul, hgn0, huq])
        have hm0_dvd : m0 ∣ n0 := by
          have hq1_pos : 0 < q - 1 := by omega
          rcases hdvd_tot with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hmul : (q - 1) * n0 = (q - 1) * (m0 * k) := by linarith
          exact Nat.eq_of_mul_eq_mul_left hq1_pos hmul
        rcases hm0_dvd with ⟨r, hr⟩
        have hr_lt : r < q - 1 := by
          have : m0 * r < m0 * (q - 1) := by linarith
          exact Nat.lt_of_mul_lt_mul_left this
        refine ⟨some ⟨r, hr_lt⟩, Subtype.ext ?_⟩
        change ((h ^ r : Lˣ) : L) = x
        have hhr : h ^ r = u := by dsimp only [h]; rw [← pow_mul, ← hr, hgn0]
        rw [hhr]; rfl
    rw [← Fintype.card_congr (Equiv.ofBijective toK ⟨htoK_inj, htoK_surj⟩), Fintype.card_option, Fintype.card_fin]
    omega
  -- Compute finrank (ZMod 2) K = s and finrank K L = 3!
  have hK_dim : finrank (ZMod 2) K = s := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [ZMod.card, hK_card] at hc
    exact Nat.pow_right_injective (by omega : 1 < 2) hc.symm
  have htower : IsScalarTower (ZMod 2) K L := ⟨fun r x y => by
    rcases zmod2_eq_zero_or_one r with rfl | rfl <;> simp⟩
  have hKL_dim : finrank K L = 3 := by
    have hmul := Module.finrank_mul_finrank (ZMod 2) K L
    rw [hK_dim, hL_dim] at hmul
    have : s * finrank K L = s * 3 := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) this
  let V := Fin 3 → L
  have hV_dim : finrank (ZMod 2) V = 9 * s := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hL_dim]; ring
  let bL : Module.Basis (Fin 3) K L := (Module.finBasis K L).reindex (finCongr hKL_dim)
  let bK : Module.Basis (Fin s) (ZMod 2) K := (Module.finBasis (ZMod 2) K).reindex (finCongr hK_dim)
  let lamK : L →ₗ[K] K := bL.coord 0
  let lam0 : K →ₗ[ZMod 2] ZMod 2 := bK.coord ⟨0, hs⟩
  -- K-valued 3-forms Τ(v) = lamK(det_L v) and U(v) = det_K(bL.coord · (v · 0)) on V = Fin 3 → L!
  let detL : V [⋀^Fin 3]→ₗ[L] L := Matrix.detRowAlternating
  let UK : (Fin 3 → V) → K := fun w => Matrix.detRowAlternating (fun i j => bL.coord j (w i 0))
  -- Build ZMod 2 alternating 3-forms τV i (v) = bK.coord i (lamK (detL v)) and uV i (v) = lam0 (bK i * UK v)!
  let lamI : Fin s → L →ₗ[ZMod 2] ZMod 2 := fun i =>
    { toFun := fun x => bK.coord i (lamK x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by rcases zmod2_eq_zero_or_one r with rfl | rfl <;> simp }
  let τV : Fin s → AltFormOn V 3 := fun i => galoisDet3AltForm (3 * s) (lamI i)
  let uV : Fin s → AltFormOn V 3 := fun i =>
    { toFun := fun v => lam0 (bK i * UK v)
      map_update_add' := fun v j x y => by
        have hdec : ‹DecidableEq (Fin 3)› = instDecidableEqFin 3 := Subsingleton.elim _ _
        subst hdec
        have h1 : UK (Function.update v j (x + y)) = UK (Function.update v j x) + UK (Function.update v j y) := by
          dsimp only [UK]
          have hupd := (Matrix.detRowAlternating (R := K) (n := Fin 3)).map_update_add
            (fun r c => bL.coord c (v r 0)) j (fun c => bL.coord c (x 0)) (fun c => bL.coord c (y 0))
          have ha : Function.update (fun r c => bL.coord c (v r 0)) j
              ((fun c => bL.coord c (x 0)) + (fun c => bL.coord c (y 0))) =
              fun r c => bL.coord c (Function.update v j (x + y) r 0) := by
            ext r c; by_cases hr : r = j
            · subst hr; rw [Function.update_self, Function.update_self, Pi.add_apply, Pi.add_apply, map_add]
            · simp [hr]
          have hb : Function.update (fun r c => bL.coord c (v r 0)) j (fun c => bL.coord c (x 0)) =
              fun r c => bL.coord c (Function.update v j x r 0) := by
            ext r c; by_cases hr : r = j <;> simp [hr]
          have hc : Function.update (fun r c => bL.coord c (v r 0)) j (fun c => bL.coord c (y 0)) =
              fun r c => bL.coord c (Function.update v j y r 0) := by
            ext r c; by_cases hr : r = j <;> simp [hr]
          rw [ha, hb, hc] at hupd; exact hupd
        rw [h1, mul_add, map_add]
      map_update_smul' := fun v j c x => by
        have hdec : ‹DecidableEq (Fin 3)› = instDecidableEqFin 3 := Subsingleton.elim _ _
        subst hdec
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp only [zero_smul, RingHom.id_apply]
          have h0 : UK (Function.update v j (0 : V)) = 0 := by
            change (Matrix.of (fun r col => bL.coord col (Function.update v j (0 : V) r 0))).det = 0
            refine Matrix.det_eq_zero_of_row_eq_zero j fun col => by
              simp only [Matrix.of_apply, Function.update_self]
              change bL.coord col (0 : L) = 0; exact map_zero _
          rw [h0, mul_zero, map_zero]
        · simp only [one_smul, RingHom.id_apply]
      map_eq_zero_of_eq' := fun v {j₁ j₂} heq hne => by
        have h0 : UK v = 0 := Matrix.detRowAlternating.map_eq_zero_of_eq _ (i := j₁) (j := j₂)
          (funext fun col => by rw [heq]) hne
        rw [h0, mul_zero, map_zero] }
  -- Key K-valued identity: ∑_{|S|=3} lamK(detL(v ∘ S)) * UK(v ∘ Sᶜ) = 0 in K!
  have hK_syz : ∀ v : Fin 6 → V,
      ∑ S ∈ ((Finset.univ : Finset (Fin 6)).powersetCard 3).attach,
        lamK (detL (fun a => v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 a))) *
        UK (fun b => v (S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 3) (q := 3)
          (Finset.mem_powersetCard.mp S.2).2) b)) = 0 := by
    intro v
    -- Rewrite via cofactor expansion of detL along column 0:
    -- detL ![x₀, x₁, x₂] = x₀ 0 * (x₁ 1 * x₂ 2 + x₁ 2 * x₂ 1) + x₁ 0 * (x₀ 1 * x₂ 2 + x₀ 2 * x₂ 1) + x₂ 0 * (x₀ 1 * x₁ 2 + x₀ 2 * x₁ 1)!
    have hdetL_exp : ∀ (S : Finset (Fin 6)) (hS : S.card = 3),
        detL (fun a => v (S.orderEmbOfFin hS a)) =
        ∑ r : Fin 3, (v (S.orderEmbOfFin hS r) 0) *
          (v (S.orderEmbOfFin hS (r.succAbove 0)) 1 * v (S.orderEmbOfFin hS (r.succAbove 1)) 2 +
           v (S.orderEmbOfFin hS (r.succAbove 0)) 2 * v (S.orderEmbOfFin hS (r.succAbove 1)) 1) := by
      intro S hS
      change (Matrix.of (fun a => v (S.orderEmbOfFin hS a))).det = _
      rw [Matrix.det_fin_three, Fin.sum_univ_three]
      have hsub : ∀ x y : L, x - y = x + y := fun x y => by rw [sub_eq_add_neg, hneg_eq]
      have h00 : (0 : Fin 3).succAbove 0 = 1 := by decide
      have h01 : (0 : Fin 3).succAbove 1 = 2 := by decide
      have h10 : (1 : Fin 3).succAbove 0 = 0 := by decide
      have h11 : (1 : Fin 3).succAbove 1 = 2 := by decide
      have h20 : (2 : Fin 3).succAbove 0 = 0 := by decide
      have h21 : (2 : Fin 3).succAbove 1 = 1 := by decide
      simp only [Matrix.of_apply, hsub, h00, h01, h10, h11, h20, h21]; ring
    -- Swap summation: pair (S, r : Fin 3) ↔ (P : powersetCard 2, i ∈ Pᶜ) via P = S \ {S_r}, i = S_r!
    let P2 := (Finset.univ : Finset (Fin 6)).powersetCard 2
    let cof2 : (P : Finset (Fin 6)) → P.card = 2 → L := fun P hP =>
      v (P.orderEmbOfFin hP 0) 1 * v (P.orderEmbOfFin hP 1) 2 +
      v (P.orderEmbOfFin hP 0) 2 * v (P.orderEmbOfFin hP 1) 1
    let P3 := (Finset.univ : Finset (Fin 6)).powersetCard 3
    have hLHS_rew : (∑ S ∈ P3.attach,
        lamK (detL (fun a => v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 a))) *
        UK (fun b => v (S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 3) (q := 3)
          (Finset.mem_powersetCard.mp S.2).2) b))) =
        ∑ P ∈ P2.attach, ∑ qIdx : Fin 4,
          let hPc : P.1ᶜ.card = 4 := card_compl_of_card_eq (p := 2) (q := 4) (Finset.mem_powersetCard.mp P.2).2
          lamK (v (P.1ᶜ.orderEmbOfFin hPc qIdx) 0 * cof2 P.1 (Finset.mem_powersetCard.mp P.2).2) *
          UK (fun b => v (P.1ᶜ.orderEmbOfFin hPc (qIdx.succAbove b))) := by
      -- Expand detL on LHS and turn into a sum over P3.attach ×ˢ Finset.univ (Fin 3)
      have hL1 : (∑ S ∈ P3.attach,
          lamK (detL (fun a => v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 a))) *
          UK (fun b => v (S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 3) (q := 3)
            (Finset.mem_powersetCard.mp S.2).2) b))) =
          ∑ x ∈ P3.attach ×ˢ (Finset.univ : Finset (Fin 3)),
            let hS := (Finset.mem_powersetCard.mp x.1.2).2
            lamK (v (x.1.1.orderEmbOfFin hS x.2) 0 *
              (v (x.1.1.orderEmbOfFin hS (x.2.succAbove 0)) 1 * v (x.1.1.orderEmbOfFin hS (x.2.succAbove 1)) 2 +
               v (x.1.1.orderEmbOfFin hS (x.2.succAbove 0)) 2 * v (x.1.1.orderEmbOfFin hS (x.2.succAbove 1)) 1)) *
            UK (fun b => v (x.1.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 3) (q := 3) hS) b)) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [hdetL_exp S.1 (Finset.mem_powersetCard.mp S.2).2, map_sum, Finset.sum_mul]
      rw [hL1, ← Finset.sum_product']
      -- Bijection (S, r) ↦ (P = S.erase (S r), qIdx = index of (S r) in Pᶜ)!
      refine Finset.sum_bij
        (fun x _ =>
          let hS := (Finset.mem_powersetCard.mp x.1.2).2
          let elt := x.1.1.orderEmbOfFin hS x.2
          let P := x.1.1.erase elt
          have hP2 : P ∈ P2 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_erase_of_mem (x.1.1.orderEmbOfFin_mem hS x.2), hS]⟩
          have hPc : Pᶜ.card = 4 := card_compl_of_card_eq (p := 2) (q := 4) (Finset.mem_powersetCard.mp hP2).2
          have helt : elt ∈ Pᶜ := by simp [P]
          (⟨P, hP2⟩, (Pᶜ.orderIsoOfFin hPc).symm ⟨elt, helt⟩))
        (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩)
        (fun x₁ _ x₂ _ hEq => by
          have hPeq : x₁.1.1.erase (x₁.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp x₁.1.2).2 x₁.2) =
              x₂.1.1.erase (x₂.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp x₂.1.2).2 x₂.2) :=
            congrArg (fun p => p.1.1) hEq
          have helt_eq : x₁.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp x₁.1.2).2 x₁.2 =
              x₂.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp x₂.1.2).2 x₂.2 := by
            have hq := congrArg Prod.snd hEq
            have h1 := congrArg (fun p : { Q : Finset (Fin 6) // Q ∈ P2 } × Fin 4 =>
              (p.1.1)ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 4) (Finset.mem_powersetCard.mp p.1.2).2) p.2) hEq
            dsimp only at h1
            have hap : ∀ (P : Finset (Fin 6)) (hPc : Pᶜ.card = 4) (e : Fin 6) (he : e ∈ Pᶜ),
                Pᶜ.orderEmbOfFin hPc ((Pᶜ.orderIsoOfFin hPc).symm ⟨e, he⟩) = e := fun P hPc e he =>
              congrArg Subtype.val ((Pᶜ.orderIsoOfFin hPc).apply_symm_apply ⟨e, he⟩)
            rw [hap, hap] at h1; exact h1
          have hSeq : x₁.1.1 = x₂.1.1 := by
            rw [← Finset.insert_erase (x₁.1.1.orderEmbOfFin_mem (Finset.mem_powersetCard.mp x₁.1.2).2 x₁.2),
                ← Finset.insert_erase (x₂.1.1.orderEmbOfFin_mem (Finset.mem_powersetCard.mp x₂.1.2).2 x₂.2),
                hPeq, helt_eq]
          have h1eq : x₁.1 = x₂.1 := Subtype.ext hSeq
          refine Prod.ext h1eq ?_
          have h1 := (x₁.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp x₁.1.2).2).injective
          apply h1; rw [helt_eq]; exact orderEmbOfFin_congr' hSeq.symm _ _ x₂.2)
        (fun y _ => by
          let P := y.1.1
          have hP : P.card = 2 := (Finset.mem_powersetCard.mp y.1.2).2
          have hPc : Pᶜ.card = 4 := card_compl_of_card_eq (p := 2) (q := 4) hP
          let elt := Pᶜ.orderEmbOfFin hPc y.2
          have helt_nmem : elt ∉ P := Finset.mem_compl.mp (Pᶜ.orderEmbOfFin_mem hPc y.2)
          let S := insert elt P
          have hS3 : S ∈ P3 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem helt_nmem, hP]⟩
          have hSc : S.card = 3 := (Finset.mem_powersetCard.mp hS3).2
          let r := (S.orderIsoOfFin hSc).symm ⟨elt, Finset.mem_insert_self elt P⟩
          refine ⟨(⟨S, hS3⟩, r), Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, ?_⟩
          have hSr : S.orderEmbOfFin hSc r = elt :=
            congrArg Subtype.val ((S.orderIsoOfFin hSc).apply_symm_apply ⟨elt, Finset.mem_insert_self elt P⟩)
          have hSer : S.erase (S.orderEmbOfFin hSc r) = P := by rw [hSr]; exact Finset.erase_insert helt_nmem
          refine Prod.ext (Subtype.ext hSer) ?_
          apply (Pᶜ.orderIsoOfFin hPc).injective
          apply Subtype.ext
          have hSer_c : (S.erase (S.orderEmbOfFin hSc r))ᶜ.card = 4 := by rw [hSer]; exact hPc
          have hmem_er : S.orderEmbOfFin hSc r ∈ (S.erase (S.orderEmbOfFin hSc r))ᶜ := by simp
          have h2 : ∀ (Q : Finset (Fin 6)) (hQ : Q.card = 4) (a : Q),
              Q.orderEmbOfFin hQ ((Q.orderIsoOfFin hQ).symm a) = a.1 := fun Q hQ a =>
            congrArg Subtype.val ((Q.orderIsoOfFin hQ).apply_symm_apply a)
          have hL_eq : (Pᶜ.orderEmbOfFin hPc) (((S.erase (S.orderEmbOfFin hSc r))ᶜ.orderIsoOfFin hSer_c).symm ⟨S.orderEmbOfFin hSc r, hmem_er⟩) =
              ((S.erase (S.orderEmbOfFin hSc r))ᶜ.orderEmbOfFin hSer_c) (((S.erase (S.orderEmbOfFin hSc r))ᶜ.orderIsoOfFin hSer_c).symm ⟨S.orderEmbOfFin hSc r, hmem_er⟩) :=
            orderEmbOfFin_congr' (congrArg compl hSer).symm hPc hSer_c _
          change (Pᶜ.orderEmbOfFin hPc) (((S.erase (S.orderEmbOfFin hSc r))ᶜ.orderIsoOfFin hSer_c).symm ⟨S.orderEmbOfFin hSc r, hmem_er⟩) = elt
          rw [hL_eq, h2]; exact hSr)
        (fun x _ => by
          have hS : x.1.1.card = 3 := (Finset.mem_powersetCard.mp x.1.2).2
          let elt := x.1.1.orderEmbOfFin hS x.2
          let P := x.1.1.erase elt
          have hP : P.card = 2 := by rw [Finset.card_erase_of_mem (x.1.1.orderEmbOfFin_mem hS x.2), hS]
          have hPc : Pᶜ.card = 4 := card_compl_of_card_eq (p := 2) (q := 4) hP
          have helt : elt ∈ Pᶜ := by simp [P]
          let qIdx := (Pᶜ.orderIsoOfFin hPc).symm ⟨elt, helt⟩
          have hq_val : Pᶜ.orderEmbOfFin hPc qIdx = elt :=
            congrArg Subtype.val ((Pᶜ.orderIsoOfFin hPc).apply_symm_apply ⟨elt, helt⟩)
          have hP_emb : ∀ j : Fin 2, P.orderEmbOfFin hP j = x.1.1.orderEmbOfFin hS (x.2.succAbove j) := fun j => by
            let fEmb : Fin 2 → Fin 6 := fun t => x.1.1.orderEmbOfFin hS (x.2.succAbove t)
            have hfM : StrictMono fEmb := fun a b hab =>
              (x.1.1.orderEmbOfFin hS).strictMono (x.2.succAbove_lt_succAbove_iff.mpr hab)
            have hmem : ∀ t : Fin 2, fEmb t ∈ P := fun t =>
              Finset.mem_erase.mpr ⟨fun h => (Fin.succAbove_ne x.2 t) ((x.1.1.orderEmbOfFin hS).injective h),
                x.1.1.orderEmbOfFin_mem hS _⟩
            exact orderEmbOfFin_eq_of_strictMono' hP fEmb hfM hmem j
          have hSc_emb : ∀ b : Fin 3, x.1.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 3) (q := 3) hS) b =
              Pᶜ.orderEmbOfFin hPc (qIdx.succAbove b) := fun b => by
            let fEmb : Fin 3 → Fin 6 := fun t => Pᶜ.orderEmbOfFin hPc (qIdx.succAbove t)
            have hfM : StrictMono fEmb := fun a₁ a₂ hab =>
              (Pᶜ.orderEmbOfFin hPc).strictMono (qIdx.succAbove_lt_succAbove_iff.mpr hab)
            have hmem : ∀ t : Fin 3, fEmb t ∈ x.1.1ᶜ := fun t => by
              have h1 := Pᶜ.orderEmbOfFin_mem hPc (qIdx.succAbove t)
              have hne : fEmb t ≠ elt := fun h =>
                (Fin.succAbove_ne qIdx t) ((Pᶜ.orderEmbOfFin hPc).injective (h.trans hq_val.symm))
              simp only [Finset.mem_compl, P, Finset.mem_erase, not_and] at h1 ⊢
              exact h1 hne
            exact orderEmbOfFin_eq_of_strictMono' (card_compl_of_card_eq (p := 3) (q := 3) hS) fEmb hfM hmem b
          dsimp only [cof2]; rw [hq_val, hP_emb 0, hP_emb 1]
          congr 1; exact congrArg UK (funext fun b => congrArg v (hSc_emb b)))
    rw [hLHS_rew]
    refine Finset.sum_eq_zero fun P _ => ?_
    have hPc : P.1ᶜ.card = 4 := card_compl_of_card_eq (p := 2) (q := 4) (Finset.mem_powersetCard.mp P.2).2
    let cP : L := cof2 P.1 (Finset.mem_powersetCard.mp P.2).2
    -- Express `x ↦ lamK(x * cP)` in the K-basis `bL` of `L`: `lamK(x * cP) = ∑ j : Fin 3, lamK(bL j * cP) * bL.coord j x`!
    have hlin : ∀ x : L, lamK (x * cof2 P.1 (Finset.mem_powersetCard.mp P.2).2) =
        ∑ j : Fin 3, lamK (bL j * cP) * bL.coord j x := fun x => by
      have hx : x = ∑ j : Fin 3, bL.coord j x • bL j := (bL.sum_repr x).symm
      change lamK (x * cP) = _
      conv_lhs => rw [hx, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul]; exact mul_comm _ _
    simp_rw [hlin, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have hzero_j : ∑ qIdx : Fin 4, bL.coord j (v (P.1ᶜ.orderEmbOfFin hPc qIdx) 0) *
        UK (fun b => v (P.1ᶜ.orderEmbOfFin hPc (qIdx.succAbove b))) = 0 :=
      det4_repeated_col_sum_zero (fun r col => bL.coord col (v (P.1ᶜ.orderEmbOfFin hPc r) 0)) j
    rw [hzero_j, mul_zero]
  -- Transfer (τV, uV) to Fin (9 * s) → ZMod 2 via eV!
  let eV : V ≃ₗ[ZMod 2] (Fin (9 * s) → ZMod 2) :=
    (Module.finBasis (ZMod 2) V).equivFun.trans (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hV_dim).symm)
  refine ⟨fun i => (τV i).compLinearMap eV.symm.toLinearMap,
          fun i => (uV i).compLinearMap eV.symm.toLinearMap, ?_, ?_, ?_⟩
  · -- 1. Exact uniform contraction rank 6 * s for every c ≠ 0 and v ≠ 0!
    intro c hc v hv
    let lamC : L →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => ∑ i : Fin s, c i * bK.coord i (lamK x)
        map_add' := fun x y => by simp [map_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r x => by rcases zmod2_eq_zero_or_one r with rfl | rfl <;> simp }
    have hlamC_ne : lamC ≠ 0 := fun h0 => hc (funext fun i => by
      have h1 := LinearMap.congr_fun h0 ((bK i) • bL 0)
      have hlam : lamK ((bK i) • bL 0) = bK i := by
        dsimp only [lamK]; rw [map_smul, bL.coord_apply, bL.repr_self]; simp
      simp only [lamC, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, hlam] at h1
      have hdiag : ∀ j : Fin s, c j * bK.coord j (bK i) = if j = i then c i else 0 := fun j => by
        rw [bK.coord_apply, bK.repr_self]
        by_cases hji : j = i
        · subst hji; simp
        · rw [Finsupp.single_eq_of_ne hji, mul_zero]; simp [hji]
      simp_rw [hdiag] at h1; simpa using h1)
    have hev_ne : eV.symm v ≠ 0 := fun h0 => hv (by rw [← eV.apply_symm_apply v, h0, map_zero])
    let τComb : AltFormOn V 3 := galoisDet3AltForm (3 * s) lamC
    have hsum_form : (∑ i : Fin s, c i • (τV i).compLinearMap eV.symm.toLinearMap) =
        τComb.compLinearMap eV.symm.toLinearMap := by
      ext w; rw [altFormOn_sum_apply]
      change ∑ i : Fin s, c i * bK.coord i (lamK (Matrix.detRowAlternating (eV.symm.toLinearMap ∘ w))) =
        lamC (Matrix.detRowAlternating (eV.symm.toLinearMap ∘ w))
      rfl
    rw [hsum_form, contractAlt3_compLinearMap, show eV.symm.toLinearMap v = eV.symm v from rfl]
    let Φ : ((Fin (9 * s) → ZMod 2) →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun f => f.comp eV.toLinearMap, invFun := fun g => g.comp eV.symm.toLinearMap,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
        left_inv := fun f => LinearMap.ext fun x => by simp, right_inv := fun g => LinearMap.ext fun x => by simp }
    have hmap : (LinearMap.range (pullAlt2 eV.symm.toLinearMap (contractAlt3 τComb (eV.symm v))).bilin).map Φ.toLinearMap =
        LinearMap.range (contractAlt3 τComb (eV.symm v)).bilin := by
      ext f; simp only [Submodule.mem_map, LinearMap.mem_range]
      exact ⟨fun ⟨_, ⟨x, rfl⟩, hfx⟩ => ⟨eV.symm x, by rw [← hfx]; exact LinearMap.ext fun y => by simp [Φ, pullAlt2]⟩,
        fun ⟨x, hfx⟩ => ⟨_, ⟨eV x, rfl⟩, by rw [← hfx]; exact LinearMap.ext fun y => by simp [Φ, pullAlt2]⟩⟩
    rw [← Φ.finrank_map_eq, hmap]
    have hr := det3_contraction_rank_exact_of_functional (3 * s) (by omega) lamC hlamC_ne (eV.symm v) hev_ne
    rw [hr]; ring
  · -- 2. Exact multi-form degree-6 syzygy ∑_i τ_i ∧ u_i = 0!
    ext v; rw [altFormOn_sum_apply]; simp only [zero_apply]
    have hpair : ∀ x y : K, ∑ i : Fin s, bK.coord i x * lam0 (bK i * y) = lam0 (x * y) := fun x y => by
      have hx : x = ∑ i : Fin s, bK.coord i x • bK i := (bK.sum_repr x).symm
      conv_rhs => rw [hx, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, map_smul, smul_eq_mul]
    simp_rw [wedgeAlt_apply]
    rw [Finset.sum_comm]
    have hterm : ∀ S ∈ ((Finset.univ : Finset (Fin 6)).powersetCard 3).attach,
        ∑ i : Fin s,
          (τV i).compLinearMap eV.symm.toLinearMap (fun a => v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 a)) *
          (uV i).compLinearMap eV.symm.toLinearMap (fun b => v (S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 3) (q := 3)
            (Finset.mem_powersetCard.mp S.2).2) b)) =
        lam0 (lamK (detL (fun a => eV.symm (v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 a)))) *
              UK (fun b => eV.symm (v (S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 3) (q := 3)
                (Finset.mem_powersetCard.mp S.2).2) b)))) := fun S _ =>
      hpair _ _
    rw [Finset.sum_congr rfl hterm, ← map_sum, hK_syz (fun r => eV.symm (v r)), map_zero]
  · -- 3. Strictly non-Koszul witness on Block 0: w_r = eV (Pi.single 0 (bL r))!
    rintro ⟨c, hc⟩
    let w : Fin 3 → Fin (9 * s) → ZMod 2 := fun r => eV (Pi.single (0 : Fin 3) (bL r))
    have hτ0 : ∀ j : Fin s, ((τV j).compLinearMap eV.symm.toLinearMap) w = 0 := fun j => by
      change bK.coord j (lamK (detL (fun r => eV.symm (w r)))) = 0
      have hdet0 : detL (fun r => eV.symm (w r)) = 0 := by
        change (Matrix.of (fun r => eV.symm (w r))).det = 0
        refine Matrix.det_eq_zero_of_column_eq_zero (1 : Fin 3) fun r => ?_
        simp [w, Matrix.of_apply]
      rw [hdet0, map_zero, map_zero]
    have hu0 : ((uV ⟨0, hs⟩).compLinearMap eV.symm.toLinearMap) w = 1 := by
      change lam0 (bK ⟨0, hs⟩ * UK (fun r => eV.symm (w r))) = 1
      have hU1 : UK (fun r => eV.symm (w r)) = 1 := by
        dsimp only [UK]
        have hmat : Matrix.of (fun (r col : Fin 3) => bL.coord col (eV.symm (w r) 0)) = (1 : Matrix (Fin 3) (Fin 3) K) := by
          ext r col; simp only [w, eV.symm_apply_apply, Pi.single_eq_same, bL.coord_apply, bL.repr_self, Matrix.of_apply, Matrix.one_apply]
          by_cases h : r = col
          · subst h; simp
          · simp [Finsupp.single_eq_of_ne (Ne.symm h), h]
        change (Matrix.of (fun r col => bL.coord col (eV.symm (w r) 0))).det = 1
        rw [hmat, Matrix.det_one]
      rw [hU1, mul_one]; simp [lam0]
    have hcontra := congrArg (fun f : AltFormOn (Fin (9 * s) → ZMod 2) 3 => f w) (hc ⟨0, hs⟩)
    rw [altFormOn_sum_apply, hu0] at hcontra
    simp only [smul_apply, smul_eq_mul, hτ0, mul_zero, Finset.sum_const_zero] at hcontra
    exact one_ne_zero hcontra

/-- **FRONT B UNIFIED THEOREM — Multi-Form `Λ³ ∧ Λ³ → Λ⁶` Rigidity vs Universal `6s` Galois Obstruction:**
Packages:
1. Sharpened `s = 1` rigidity at uniform contraction rank `14` (`cubic_wedge_cubic_koszul_rigidity_14`);
2. Universal all-`s` positive rigidity at `9 s² + 9 s + 2` with exact `dim ker = s(s+1)/2` (`multiform_cubic_wedge_cubic_koszul_rigidity`);
3. Universal all-`s` Galois obstruction family at exact uniform contraction rank `6s` (`galois_cubic_obstruction_family_all_s`). -/
theorem multiform_cubic_koszul_bounds_all_s :
    (∀ (E : Type) [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
      (τ : AltFormOn E 3), τ ≠ 0 →
      (∀ v : E, v ≠ 0 → 14 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin)) →
      (∀ u : AltFormOn E 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
      finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1) ∧
    (∀ (E : Type) [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
      (s : ℕ), 1 ≤ s → ∀ (τ : Fin s → AltFormOn E 3), τ ≠ 0 →
      (∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : E, v ≠ 0 →
        9 * s ^ 2 + 9 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin)) →
      (∀ u : Fin s → AltFormOn E 3, ∑ i : Fin s, wedgeAlt (τ i) (u i) = 0 →
        ∃ c : Fin s → Fin s → ZMod 2, (∀ i j, c i j = c j i) ∧ ∀ i, u i = ∑ j : Fin s, c i j • τ j) ∧
      finrank (ZMod 2) (LinearMap.ker (multiWedgeAlt3 τ)) = s * (s + 1) / 2) ∧
    (∀ (s : ℕ), 1 ≤ s →
      ∃ (τ u : Fin s → AltFormOn (Fin (9 * s) → ZMod 2) 3),
        (∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : Fin (9 * s) → ZMod 2, v ≠ 0 →
          finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin) = 6 * s) ∧
        (∑ i : Fin s, wedgeAlt (τ i) (u i) = 0) ∧
        ¬ ∃ c : Fin s → Fin s → ZMod 2, ∀ i : Fin s, u i = ∑ j : Fin s, c i j • τ j) :=
  ⟨fun _ _ _ _ τ hτ hrk => cubic_wedge_cubic_koszul_rigidity_14 τ hτ hrk,
   fun _ _ _ _ _ hs τ hτ hrk => multiform_cubic_wedge_cubic_koszul_rigidity hs τ hτ hrk,
   fun s hs => galois_cubic_obstruction_family_all_s s hs⟩

end FrontBGaloisObstruction6s


end MultiformCubicKoszul.Proofs
