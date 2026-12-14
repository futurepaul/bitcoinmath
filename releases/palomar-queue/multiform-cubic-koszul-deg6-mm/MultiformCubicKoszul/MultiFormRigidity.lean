module

public import MultiformCubicKoszul.MultiFormHyperplane

/-!
# Front B (Part II): Multi-Form `Λ³ ∧ Λ³ → Λ⁶` Koszul Rigidity (`9 s² + 9 s + 2`)

Formalizes the multi-form peeling budget `B(s, p) = ∑_{q=p+1}^s 3(s + q)`,
hyperplane-drop contradiction, global constancy across `v ≠ 0`, degree-3 symmetry forcing,
and exact kernel dimension `s(s + 1)/2` (`multiform_cubic_wedge_cubic_koszul_rigidity`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiformCubicKoszul.Proofs

open scoped BigOperators Matrix
open Module Submodule

section FrontBMultiFormRigidity

/-- Helper: given a hyperplane `F' = ker p` inside `F ≤ E` where all `k ≥ 1` linearly independent
extra 2-forms `ζ_b` collapse into `span(ω|_F')`, derive a contradiction against high contraction rank
of `σ_0`! -/
private lemma hyperplane_collapse_contra {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (F : Submodule (ZMod 2) E) (p : F →ₗ[ZMod 2] ZMod 2) (hp : p ≠ 0)
    (ω : Fin s → Alt2FormOn F) (ζ : Fin k → Alt2FormOn F)
    (u : Fin s → AltFormOn F 3) (σ : Fin k → AltFormOn E 3)
    (hsyz : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (u i) +
            ∑ b : Fin k, wedgeAlt (alt2ToAltForm (ζ b)) ((σ b).compLinearMap F.subtype) = 0)
    (hζ_indep : ∀ (a : Fin s → ZMod 2) (d : Fin k → ZMod 2),
      (∑ i, a i • (ω i).bilin) + (∑ b, d b • (ζ b).bilin) = 0 → d = 0)
    (hζ_drop : ∀ b : Fin k, ∃ c : Fin s → ZMod 2,
      restrictBilin ((ζ b).bilin + ∑ i, c i • (ω i).bilin) (LinearMap.ker p) = 0)
    (hrk_F' : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      6 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i, c i • ((ω i).restrict (LinearMap.ker p)).bilin)))
    (hrk_σ0 : ∀ w : E, w ≠ 0 →
      2 * (finrank (ZMod 2) E - finrank (ZMod 2) F + 1 + k) + 2 * s + 1 ≤
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (σ ⟨0, hk⟩) w).bilin))
    (hrk_ω_K : 4 * s + 2 + 2 * k ≤ 6 * s + 2 ∨
      ∀ (K : Submodule (ZMod 2) (LinearMap.ker p)),
        finrank (ZMod 2) (LinearMap.ker p) - finrank (ZMod 2) K ≤ k →
        ∀ c : Fin s → ZMod 2, c ≠ 0 →
          4 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i, c i • (((ω i).restrict (LinearMap.ker p)).restrict K).bilin))) :
    False := by
  let F' : Submodule (ZMod 2) F := LinearMap.ker p
  obtain ⟨q, β, hq_li, hsyz4_F'⟩ :=
    hyperplane_collapse_step1_cancel_p hs F p hp ω ζ u σ hsyz hζ_indep hζ_drop hrk_F'
  have hrk_K_hyp : ∀ (K : Submodule (ZMod 2) F'), finrank (ZMod 2) F' - finrank (ZMod 2) K ≤ k →
      ∀ c : Fin s → ZMod 2, c ≠ 0 →
        4 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i, c i • (((ω i).restrict F').restrict K).bilin)) := by
    rcases hrk_ω_K with hle | hK_hyp
    · intro K hK_cod c hc
      have hsum_eq : (∑ i : Fin s, c i • (((ω i).restrict F').restrict K).bilin) =
          restrictBilin (∑ i : Fin s, c i • ((ω i).restrict F').bilin) K := by
        ext x y; simp [Alt2FormOn.restrict, restrictBilin]
      rw [hsum_eq]
      have hdrop := finrank_range_restrict_ge (∑ i : Fin s, c i • ((ω i).restrict F').bilin) K
      have h6 : 6 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i, c i • ((ω i).restrict F').bilin)) := hrk_F' c hc
      omega
    · exact hK_hyp
  obtain ⟨K, wK, hK_cod, hwK_ne, hrk_w_K⟩ :=
    hyperplane_collapse_step2_on_ker hs hk
      (fun i => (ω i).restrict F')
      (fun i => (β i).compLinearMap F'.subtype)
      (fun b => (q b).comp F'.subtype)
      (fun b => ((σ b).compLinearMap F.subtype).compLinearMap F'.subtype)
      hq_li hsyz4_F' hrk_K_hyp
  let b0 : Fin k := ⟨0, hk⟩
  have hwE_ne : wK.1.1.1 ≠ 0 := fun h0 => hwK_ne (Subtype.ext (Subtype.ext (Subtype.ext h0)))
  let KE : Submodule (ZMod 2) E := (K.map F'.subtype).map F.subtype
  have hKE_dim : finrank (ZMod 2) KE = finrank (ZMod 2) K := by
    rw [Submodule.finrank_map_subtype_eq, Submodule.finrank_map_subtype_eq]
  have hF'_cod : finrank (ZMod 2) F - finrank (ZMod 2) F' ≤ 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker p
    have hrg : finrank (ZMod 2) (LinearMap.range p) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range p); rwa [Module.finrank_self] at this
    dsimp only [F']; omega
  have hKE_cod : finrank (ZMod 2) E - finrank (ZMod 2) KE ≤ finrank (ZMod 2) E - finrank (ZMod 2) F + 1 + k := by
    have h1 := Submodule.finrank_le F
    have h2 := Submodule.finrank_le F'
    have h3 := Submodule.finrank_le K
    omega
  let eK : K ≃ₗ[ZMod 2] KE :=
    (Submodule.equivMapOfInjective F'.subtype Subtype.val_injective K).trans
    (Submodule.equivMapOfInjective F.subtype Subtype.val_injective (K.map F'.subtype))
  have hrk_w_KE : finrank (ZMod 2) (LinearMap.range (restrictBilin (contractAlt3 (σ b0) wK.1.1.1).bilin KE)) ≤ 2 * s := by
    let Φ : (KE →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun f => f.comp eK.toLinearMap, invFun := fun g => g.comp eK.symm.toLinearMap,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
        left_inv := fun f => LinearMap.ext fun x => by simp,
        right_inv := fun g => LinearMap.ext fun x => by simp }
    have hmap : (LinearMap.range (restrictBilin (contractAlt3 (σ b0) wK.1.1.1).bilin KE)).map Φ.toLinearMap =
        LinearMap.range (restrictBilin (contractAlt3 (((σ b0).compLinearMap F.subtype).compLinearMap F'.subtype) wK.1).bilin K) := by
      have heq_bilin : ∀ a b : K,
          (restrictBilin (contractAlt3 (((σ b0).compLinearMap F.subtype).compLinearMap F'.subtype) wK.1).bilin K) a b =
          (restrictBilin (contractAlt3 (σ b0) wK.1.1.1).bilin KE) (eK a) (eK b) := fun a b => by
        change σ b0 (F.subtype ∘ F'.subtype ∘ ![wK.1, a.1, b.1]) = σ b0 ![wK.1.1.1, (eK a).1, (eK b).1]
        congr 1; ext i; fin_cases i <;> rfl
      ext f; simp only [Submodule.mem_map, LinearMap.mem_range]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨eK.symm x, LinearMap.ext fun y => ?_⟩
        rw [heq_bilin, eK.apply_symm_apply]; rfl
      · rintro ⟨a, rfl⟩
        refine ⟨restrictBilin (contractAlt3 (σ b0) wK.1.1.1).bilin KE (eK a), ⟨eK a, rfl⟩, LinearMap.ext fun y => ?_⟩
        exact (heq_bilin a y).symm
    rw [← Φ.finrank_map_eq, hmap]; exact hrk_w_K
  have hdrop_w := finrank_range_restrict_ge (contractAlt3 (σ b0) wK.1.1.1).bilin KE
  have hrk_w := hrk_σ0 wK.1.1.1 hwE_ne
  change 2 * (finrank (ZMod 2) E - finrank (ZMod 2) F + 1 + k) + 2 * s + 1 ≤
    finrank (ZMod 2) (LinearMap.range (contractAlt3 (σ b0) wK.1.1.1).bilin) at hrk_w
  omega

/-- Helper: extracting a basis of `span(ω, ζ) / span(ω)` of size `d` on a subspace `W ≤ E`,
rewriting the syzygy `∑ ω_i ∧ u_i + ∑ ζ_b ∧ σ_b = 0` so the new `σ'` remain linearly independent
combinations of `σ`! -/
private lemma reduce_extra_forms_mod_omega {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s p : ℕ}
    (W : Submodule (ZMod 2) E)
    (ω : Fin s → Alt2FormOn W) (ζ : Fin p → Alt2FormOn W)
    (u : Fin s → AltFormOn W 3) (σ : Fin p → AltFormOn E 3)
    (hsyz : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (u i) +
            ∑ b : Fin p, wedgeAlt (alt2ToAltForm (ζ b)) ((σ b).compLinearMap W.subtype) = 0)
    (hσ_li : LinearIndependent (ZMod 2) σ) :
    ∃ (d : ℕ) (_hd : d ≤ p) (ζ' : Fin d → Alt2FormOn W) (u' : Fin s → AltFormOn W 3)
      (σ' : Fin d → AltFormOn E 3),
      (∀ r : Fin d, ∃ b : Fin p, ζ' r = ζ b) ∧
      (∀ c : Fin d → ZMod 2, c ≠ 0 → ∃ c0 : Fin p → ZMod 2, c0 ≠ 0 ∧ ∑ b, c b • σ' b = ∑ a, c0 a • σ a) ∧
      LinearIndependent (ZMod 2) σ' ∧
      (∀ (a : Fin s → ZMod 2) (e : Fin d → ZMod 2),
        (∑ i, a i • (ω i).bilin) + (∑ b, e b • (ζ' b).bilin) = 0 → e = 0) ∧
      (∀ b : Fin p, ∃ (a : Fin s → ZMod 2) (e : Fin d → ZMod 2),
        (ζ b).bilin = (∑ i, a i • (ω i).bilin) + (∑ r, e r • (ζ' r).bilin)) ∧
      (∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (u' i) +
       ∑ b : Fin d, wedgeAlt (alt2ToAltForm (ζ' b)) ((σ' b).compLinearMap W.subtype) = 0) := by
  classical
  -- Induct on `p` by peeling one dependent ζ_b at a time!
  induction p generalizing u with
  | zero =>
    exact ⟨0, le_refl 0, Fin.elim0, u, Fin.elim0, fun r => Fin.elim0 r,
      fun c hc => absurd (Subsingleton.elim c 0) hc,
      linearIndependent_empty_type, fun _ e _ => Subsingleton.elim e 0, fun b => Fin.elim0 b, hsyz⟩
  | succ p ih =>
    by_cases hind : ∀ (a : Fin s → ZMod 2) (e : Fin (p + 1) → ZMod 2),
        (∑ i, a i • (ω i).bilin) + (∑ b, e b • (ζ b).bilin) = 0 → e = 0
    · refine ⟨p + 1, le_refl _, ζ, u, σ, fun r => ⟨r, rfl⟩, fun c hc => ⟨c, hc, rfl⟩, hσ_li, hind, ?_, hsyz⟩
      intro b; exact ⟨0, Pi.single b 1, by simp [Pi.single_apply]⟩
    · push Not at hind
      obtain ⟨a, e, hdep, he_ne⟩ := hind
      obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin (p + 1), e b₀ ≠ 0 := by
        by_contra h; push Not at h; exact he_ne (funext h)
      have hb₀1 : e b₀ = 1 := (zmod2_eq_zero_or_one (e b₀)).resolve_left hb₀
      -- Express ζ b₀ in terms of ω and {ζ (b₀.succAbove r) : r : Fin p}
      let ζ1 : Fin p → Alt2FormOn W := fun r => ζ (b₀.succAbove r)
      let σ1 : Fin p → AltFormOn E 3 := fun r => σ (b₀.succAbove r) + e (b₀.succAbove r) • σ b₀
      let u1 : Fin s → AltFormOn W 3 := fun i => u i + a i • (σ b₀).compLinearMap W.subtype
      have hζb0 : (ζ b₀).bilin = (∑ i, a i • (ω i).bilin) + ∑ r : Fin p, e (b₀.succAbove r) • (ζ1 r).bilin := by
        have hsp : ∑ b : Fin (p + 1), e b • (ζ b).bilin =
            (ζ b₀).bilin + ∑ r : Fin p, e (b₀.succAbove r) • (ζ1 r).bilin := by
          rw [Fin.sum_univ_succAbove _ b₀, hb₀1, one_smul]
        rw [hsp] at hdep
        ext x y
        have hxy := LinearMap.congr_fun (LinearMap.congr_fun hdep x) y
        simp only [LinearMap.add_apply, LinearMap.zero_apply] at hxy ⊢
        have hsolve : ∀ A B C : ZMod 2, A + (B + C) = 0 → B = A + C := fun A B C h => by
          have hAA : A + A = 0 := zmod2_add_self A
          have hCC : C + C = 0 := zmod2_add_self C
          calc B = (A + (B + C)) + (A + C) := by
                  calc B = B + ((A + A) + (C + C)) := by rw [hAA, hCC, add_zero, add_zero]
                    _ = _ := by ring
            _ = A + C := by rw [h, zero_add]
        exact hsolve _ _ _ hxy
      have hsyz1 : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (u1 i) +
          ∑ r : Fin p, wedgeAlt (alt2ToAltForm (ζ1 r)) ((σ1 r).compLinearMap W.subtype) = 0 := by
        have hζb0_alt : alt2ToAltForm (ζ b₀) = (∑ i, a i • alt2ToAltForm (ω i)) +
            ∑ r : Fin p, e (b₀.succAbove r) • alt2ToAltForm (ζ1 r) := by
          ext v; have hv := LinearMap.congr_fun (LinearMap.congr_fun hζb0 (v 0)) (v 1)
          simpa [alt2ToAltForm, altFormOn_sum_apply] using hv
        have h1 : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (u1 i) =
            (∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (u i)) +
            ∑ i : Fin s, a i • wedgeAlt (alt2ToAltForm (ω i)) ((σ b₀).compLinearMap W.subtype) := by
          simp_rw [u1, wedgeAlt_add_right, Finset.sum_add_distrib, wedgeAlt_smul_right]
        have h2 : ∑ r : Fin p, wedgeAlt (alt2ToAltForm (ζ1 r)) ((σ1 r).compLinearMap W.subtype) =
            (∑ r : Fin p, wedgeAlt (alt2ToAltForm (ζ1 r)) ((σ (b₀.succAbove r)).compLinearMap W.subtype)) +
            ∑ r : Fin p, e (b₀.succAbove r) • wedgeAlt (alt2ToAltForm (ζ1 r)) ((σ b₀).compLinearMap W.subtype) := by
          have hσ1c : ∀ r : Fin p, (σ1 r).compLinearMap W.subtype =
              (σ (b₀.succAbove r)).compLinearMap W.subtype + e (b₀.succAbove r) • (σ b₀).compLinearMap W.subtype := fun r => by
            ext v; rfl
          simp_rw [hσ1c, wedgeAlt_add_right, Finset.sum_add_distrib, wedgeAlt_smul_right]
        rw [h1, h2]
        have hsplit : ∑ b : Fin (p + 1), wedgeAlt (alt2ToAltForm (ζ b)) ((σ b).compLinearMap W.subtype) =
            wedgeAlt (alt2ToAltForm (ζ b₀)) ((σ b₀).compLinearMap W.subtype) +
            ∑ r : Fin p, wedgeAlt (alt2ToAltForm (ζ1 r)) ((σ (b₀.succAbove r)).compLinearMap W.subtype) :=
          Fin.sum_univ_succAbove _ b₀
        rw [hζb0_alt, wedgeAlt_add_left, wedgeAlt_sum_left, wedgeAlt_sum_left] at hsplit
        simp_rw [wedgeAlt_smul_left] at hsplit
        rw [hsplit] at hsyz
        ext v; have hv := congrArg (fun f : AltFormOn W 5 => f v) hsyz
        simp only [add_apply, zero_apply] at hv ⊢
        rw [← hv]; ring
      let liftCoeff : (Fin p → ZMod 2) → Fin (p + 1) → ZMod 2 := fun c b =>
        if h : b = b₀ then ∑ r : Fin p, c r * e (b₀.succAbove r)
        else c (Classical.choose (Fin.exists_succAbove_eq h))
      have hlift_b0 : ∀ c, liftCoeff c b₀ = ∑ r : Fin p, c r * e (b₀.succAbove r) := fun c => by
        simp [liftCoeff]
      have hlift_succ : ∀ c (r : Fin p), liftCoeff c (b₀.succAbove r) = c r := fun c r => by
        have hne : b₀.succAbove r ≠ b₀ := Fin.succAbove_ne b₀ r
        dsimp only [liftCoeff]; simp only [hne, ↓reduceDIte]
        have hspec := Classical.choose_spec (Fin.exists_succAbove_eq hne)
        rw [Fin.succAbove_right_injective hspec]
      have hσ1_li : LinearIndependent (ZMod 2) σ1 := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hsum : ∑ b : Fin (p + 1), liftCoeff c b • σ b = 0 := by
          rw [Fin.sum_univ_succAbove _ b₀, hlift_b0]
          simp_rw [hlift_succ]
          rw [← hc]; simp_rw [σ1, smul_add, Finset.sum_add_distrib, smul_smul, Finset.sum_smul]; rw [add_comm]
        have hall0 := Fintype.linearIndependent_iff.mp hσ_li _ hsum
        intro r
        have hr0 := hall0 (b₀.succAbove r)
        rwa [hlift_succ] at hr0
      obtain ⟨d, hd, ζ', u', σ', hζ'_sub, hspan_σ', hli', hind', hgen', hsyz'⟩ := ih ζ1 u1 σ1 hsyz1 hσ1_li
      refine ⟨d, by omega, ζ', u', σ', fun r => let ⟨r1, hr1⟩ := hζ'_sub r; ⟨b₀.succAbove r1, hr1⟩, ?_, hli', hind', ?_, hsyz'⟩
      · intro c hc
        obtain ⟨c1, hc1, hce⟩ := hspan_σ' c hc
        let c0 : Fin (p + 1) → ZMod 2 := liftCoeff c1
        have hc0_ne : c0 ≠ 0 := by
          intro h0; exact hc1 (funext fun r => by
            have := congrFun h0 (b₀.succAbove r)
            dsimp only [c0] at this; rwa [hlift_succ] at this)
        refine ⟨c0, hc0_ne, ?_⟩
        rw [hce, Fin.sum_univ_succAbove (fun b => c0 b • σ b) b₀]
        simp_rw [show c0 b₀ = ∑ r : Fin p, c1 r * e (b₀.succAbove r) from hlift_b0 c1,
                 show ∀ r : Fin p, c0 (b₀.succAbove r) = c1 r from hlift_succ c1,
                 σ1, smul_add, Finset.sum_add_distrib, smul_smul, Finset.sum_smul]
        rw [add_comm]
      · intro b
        by_cases hbb : b = b₀
        · rw [hbb]
          choose ar er her using fun r : Fin p => hgen' r
          refine ⟨fun i => a i + ∑ r : Fin p, e (b₀.succAbove r) * ar r i,
                  fun t => ∑ r : Fin p, e (b₀.succAbove r) * er r t, ?_⟩
          rw [hζb0]; simp_rw [her, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
          ext x y; simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
          simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm (f := fun r i => e (b₀.succAbove r) * (ar r i * (ω i).bilin x y)),
              Finset.sum_comm (f := fun r t => e (b₀.succAbove r) * (er r t * (ζ' t).bilin x y))]
          ring
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hbb
          exact hgen' r

/-- Helper: peeling budget `peelBudget s p = ∑_{q = p + 1}^s 3 * (s + q)` via closed formula. -/
private def peelBudget (s p : ℕ) : ℕ :=
  ∑ q ∈ Finset.Ioc p s, 3 * (s + q)

private lemma peelBudget_self (s : ℕ) : peelBudget s s = 0 := by
  simp [peelBudget]

private lemma peelBudget_step {s p : ℕ} (hp1 : 1 ≤ p) (hps : p ≤ s) :
    peelBudget s p + 3 * (s + p) = peelBudget s (p - 1) := by
  unfold peelBudget
  have hIoc : Finset.Ioc (p - 1) s = insert p (Finset.Ioc p s) := by
    ext q; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [hIoc, Finset.sum_insert (by simp), add_comm]

private lemma peelBudget_mono {s p₁ p₂ : ℕ} (h : p₁ ≤ p₂) :
    peelBudget s p₂ ≤ peelBudget s p₁ :=
  Finset.sum_le_sum_of_subset (Finset.Ioc_subset_Ioc_left h)

private lemma two_mul_peelBudget_zero (s : ℕ) :
    2 * peelBudget s 0 = 9 * s ^ 2 + 3 * s := by
  induction s with
  | zero => simp [peelBudget]
  | succ s ih =>
    have hsplit : peelBudget (s + 1) 0 = peelBudget s 0 + 3 * s + 3 * (2 * s + 2) := by
      unfold peelBudget
      have hIoc : Finset.Ioc 0 (s + 1) = insert (s + 1) (Finset.Ioc 0 s) := by
        ext q; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp)]
      have hshift : ∑ q ∈ Finset.Ioc 0 s, 3 * (s + 1 + q) = (∑ q ∈ Finset.Ioc 0 s, 3 * (s + q)) + 3 * s := by
        have h1 : ∀ q ∈ Finset.Ioc 0 s, 3 * (s + 1 + q) = 3 * (s + q) + 3 := fun q _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, smul_eq_mul]
        simp; ring
      rw [hshift]; ring
    rw [hsplit]; nlinarith

private lemma peelBudget_add_p_le {s p : ℕ} (hp1 : 1 ≤ p) (hps : p ≤ s) :
    peelBudget s (p - 1) + p ≤ peelBudget s 0 + 1 := by
  have hdiff : peelBudget s 0 = peelBudget s (p - 1) + ∑ q ∈ Finset.Ioc 0 (p - 1), 3 * (s + q) := by
    unfold peelBudget
    have hu : Finset.Ioc 0 s = Finset.Ioc (p - 1) s ∪ Finset.Ioc 0 (p - 1) := by
      ext q; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hd : Disjoint (Finset.Ioc (p - 1) s) (Finset.Ioc 0 (p - 1)) :=
      Finset.disjoint_left.mpr fun q h1 h2 => by simp only [Finset.mem_Ioc] at h1 h2; omega
    rw [hu, Finset.sum_union hd]
  have hge : p - 1 ≤ ∑ q ∈ Finset.Ioc 0 (p - 1), 3 * (s + q) := by
    calc p - 1 = ∑ _q ∈ Finset.Ioc 0 (p - 1), 1 := by simp
      _ ≤ ∑ q ∈ Finset.Ioc 0 (p - 1), 3 * (s + q) := Finset.sum_le_sum fun q hq => by
          have := (Finset.mem_Ioc.mp hq).1; omega
  omega

/-- Helper: hyperplane flag walking lemma — if `I ≤ W` has `codim_W(I) = c` and a monotone property
`P` holds at `W` and fails at `I`, then there exists `F ≤ W` and a nonzero `p : F →ₗ ZMod 2` with
`codim_W(ker p) ≤ c`, `P F`, and `¬ P (ker p)`. -/
private lemma exists_hyperplane_drop {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    (P : Submodule (ZMod 2) E → Prop) :
    ∀ (c : ℕ) (W I : Submodule (ZMod 2) E), I ≤ W → finrank (ZMod 2) W - finrank (ZMod 2) I = c →
      P W → ¬ P I →
      ∃ (F : Submodule (ZMod 2) E) (p : F →ₗ[ZMod 2] ZMod 2),
        F ≤ W ∧ p ≠ 0 ∧ finrank (ZMod 2) W - finrank (ZMod 2) ((LinearMap.ker p).map F.subtype) ≤ c ∧
        P F ∧ ¬ P ((LinearMap.ker p).map F.subtype) := by
  intro c; induction c with
  | zero =>
    intro W I hIW hcod hPW hPI
    have hEq : I = W := Submodule.eq_of_le_of_finrank_eq hIW (by have := Submodule.finrank_mono hIW; omega)
    exact absurd (hEq ▸ hPW) hPI
  | succ c ih =>
    intro W I hIW hcod hPW hPI
    -- Pick a hyperplane H inside W containing I (codim_W(H) = 1, codim_H(I) = c)
    let IW : Submodule (ZMod 2) W := I.comap W.subtype
    have hIW_dim : finrank (ZMod 2) IW = finrank (ZMod 2) I := by
      have hmap : IW.map W.subtype = I := Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
      rw [← hmap, Submodule.finrank_map_subtype_eq]
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl IW
    have hC_pos : 0 < finrank (ZMod 2) C := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq IW C
      rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsup
      omega
    let eC := (Module.finBasis (ZMod 2) C).equivFun
    let p : W →ₗ[ZMod 2] ZMod 2 :=
      (LinearMap.proj ⟨0, hC_pos⟩).comp (eC.toLinearMap.comp (Submodule.projectionOnto C IW hC.symm))
    have hp_ne : p ≠ 0 := fun h0 => by
      let v : C := eC.symm (Pi.single ⟨0, hC_pos⟩ 1)
      have hv := LinearMap.congr_fun h0 v.1
      simp only [p, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply, LinearMap.zero_apply] at hv
      have hpr := Submodule.projectionOnto_apply_left hC.symm v
      rw [hpr] at hv; simp [v] at hv
    let H : Submodule (ZMod 2) E := (LinearMap.ker p).map W.subtype
    have hIH : I ≤ H := fun x hx => by
      refine ⟨⟨x, hIW hx⟩, ?_, rfl⟩
      change p ⟨x, hIW hx⟩ = 0
      simp only [p, LinearMap.comp_apply]
      have hpr := Submodule.projectionOnto_apply_right hC.symm (⟨⟨x, hIW hx⟩, hx⟩ : IW)
      rw [hpr, map_zero, map_zero]
    have hHW : H ≤ W := by rintro _ ⟨z, _, rfl⟩; exact z.2
    have hH_dim : finrank (ZMod 2) H + 1 = finrank (ZMod 2) W := by
      rw [Submodule.finrank_map_subtype_eq]
      have hrn := LinearMap.finrank_range_add_finrank_ker p
      have hrg : finrank (ZMod 2) (LinearMap.range p) = 1 := by
        have hle : finrank (ZMod 2) (LinearMap.range p) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range p); rwa [Module.finrank_self] at this
        have hpos : 0 < finrank (ZMod 2) (LinearMap.range p) := by
          by_contra h0; have : LinearMap.range p = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
          exact hp_ne (LinearMap.ext fun x => (Submodule.mem_bot (ZMod 2)).mp (this ▸ ⟨x, rfl⟩))
        omega
      omega
    by_cases hPH : P H
    · obtain ⟨F, q, hFH, hq, hFcod, hPF, hPq⟩ := ih H I hIH (by omega) hPH hPI
      refine ⟨F, q, le_trans hFH hHW, hq, ?_, hPF, hPq⟩
      have h1 := Submodule.finrank_mono (show ((LinearMap.ker q).map F.subtype) ≤ H from
        le_trans (by rintro _ ⟨z, _, rfl⟩; exact z.2) hFH)
      omega
    · exact ⟨W, p, le_refl W, hp_ne, by dsimp only [H] at hH_dim; omega, hPW, hPH⟩

/-- Core peeling induction eliminating any extra 2-forms `ζ_1, …, ζ_p` (`1 ≤ p ≤ s`) outside `span(ω)`
under uniform contraction rank `9 * s^2 + 9 * s + 2`. -/
private lemma multiform_peeling_contra {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ} (hs : 1 ≤ s)
    (τ : Fin s → AltFormOn E 3)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : E, v ≠ 0 →
      9 * s ^ 2 + 9 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin))
    (v : E) (hv : v ≠ 0) :
    ∀ (p : ℕ), 1 ≤ p → p ≤ s →
      ∀ (W : Submodule (ZMod 2) E),
        finrank (ZMod 2) E - finrank (ZMod 2) W ≤ peelBudget s p →
        ∀ (ζ : Fin p → Alt2FormOn W) (u : Fin s → AltFormOn W 3) (σ : Fin p → AltFormOn E 3),
          (∀ c : Fin p → ZMod 2, c ≠ 0 → ∃ c0 : Fin s → ZMod 2, c0 ≠ 0 ∧ ∑ b, c b • σ b = ∑ i, c0 i • τ i) →
          LinearIndependent (ZMod 2) σ →
          (∀ (a : Fin s → ZMod 2) (e : Fin p → ZMod 2),
            (∑ i, a i • ((contractAlt3 (τ i) v).restrict W).bilin) + (∑ b, e b • (ζ b).bilin) = 0 → e = 0) →
          (∑ i : Fin s, wedgeAlt (alt2ToAltForm ((contractAlt3 (τ i) v).restrict W)) (u i) +
           ∑ b : Fin p, wedgeAlt (alt2ToAltForm (ζ b)) ((σ b).compLinearMap W.subtype) = 0) →
          False := by
  intro p; induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp1 hps W hWcod ζ u σ hσ_span hσ_li hζ_indep hsyz
    let ωW : Fin s → Alt2FormOn W := fun i => (contractAlt3 (τ i) v).restrict W
    -- Helper: rank of any nonzero ωW-combination on W is ≥ 9s² + 9s + 2 - 2*peelBudget(s, p) ≥ 6(s + p) + 2!
    have hbudget_gap : 2 * peelBudget s p + (6 * (s + p) + 2) ≤ 9 * s ^ 2 + 9 * s + 2 := by
      have h1 : peelBudget s p + 3 * (s + p) = peelBudget s (p - 1) := peelBudget_step hp1 hps
      have h2 : peelBudget s (p - 1) ≤ peelBudget s 0 := peelBudget_mono (Nat.zero_le _)
      have h3 := two_mul_peelBudget_zero s
      omega
    have hωW_rk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
        6 * (s + p) + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i, c i • (ωW i).bilin)) := by
      intro c hc
      have hsum : (∑ i, c i • (ωW i).bilin) = restrictBilin (contractAlt3 (∑ i, c i • τ i) v).bilin W := by
        ext x y
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, ωW, Alt2FormOn.restrict, restrictBilin,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, Submodule.coe_subtype]
        change _ = (∑ i, c i • τ i) ![v, x.1, y.1]
        rw [altFormOn_sum_apply]; rfl
      rw [hsum]
      have hdrop := finrank_range_restrict_ge (contractAlt3 (∑ i, c i • τ i) v).bilin W
      have hr := hrk c hc v hv
      omega
    -- Split: either ALL nonzero combos of (ωW, ζ) have rank ≥ 6(s+p)+2, OR some combo has rank < 6(s+p)+2!
    let allForms : Fin (s + p) → Alt2FormOn W := fun r =>
      if h : r.1 < s then ωW ⟨r.1, h⟩ else ζ ⟨r.1 - s, by omega⟩
    by_cases hhigh : ∀ c : Fin (s + p) → ZMod 2, c ≠ 0 →
        2 * 3 * (s + p) + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ r, c r • (allForms r).bilin))
    · -- Case A: Apply Track 39 (s + p forms, k = 3) directly on W!
      let allU : Fin (s + p) → AltFormOn W 3 := fun r =>
        if h : r.1 < s then u ⟨r.1, h⟩ else (σ ⟨r.1 - s, by omega⟩).compLinearMap W.subtype
      have hsyz_all : ∑ r : Fin (s + p), wedgeAlt (alt2ToAltForm (allForms r)) (allU r) = 0 := by
        rw [Fin.sum_univ_add]
        have h1 : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (allForms (Fin.castAdd p i))) (allU (Fin.castAdd p i)) =
            ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ωW i)) (u i) :=
          Finset.sum_congr rfl fun i _ => by simp [allForms, allU, i.isLt]
        have h2 : ∑ b : Fin p, wedgeAlt (alt2ToAltForm (allForms (Fin.natAdd s b))) (allU (Fin.natAdd s b)) =
            ∑ b : Fin p, wedgeAlt (alt2ToAltForm (ζ b)) ((σ b).compLinearMap W.subtype) :=
          Finset.sum_congr rfl fun b _ => by
            have hnot : ¬ (s + b.1 < s) := by omega
            simp [allForms, allU, hnot]
        rw [h1, h2]; exact hsyz
      obtain ⟨A, _, hA⟩ := (exterior_kform_koszul_rigidity_all_s_k (s := s + p) (k := 3) (by omega) (by omega)
        allForms hhigh allU hsyz_all).2 (by omega)
      let r0 : Fin (s + p) := ⟨s, by omega⟩
      have hσ0_W : (σ ⟨0, hp1⟩).compLinearMap W.subtype =
          ∑ r : Fin (s + p), wedgeAlt (linToAlt1 (alt1ToLin (A r0 r))) (alt2ToAltForm (allForms r)) := by
        have h := hA r0
        have hr0_eq : allU r0 = (σ ⟨0, hp1⟩).compLinearMap W.subtype := by
          simp [allU, r0]
        rw [hr0_eq] at h
        ext x; have hx := congrArg (fun f : AltFormOn W 3 => f x) h
        simp only [AlternatingMap.domDomCongr_apply, altFormOn_sum_apply] at hx ⊢
        rw [hx]; exact Finset.sum_congr rfl fun r _ => by rw [linToAlt1_alt1ToLin]; rfl
      have hW_dim : 6 * (s + p) + 2 ≤ finrank (ZMod 2) W := by
        let c0 : Fin s → ZMod 2 := Pi.single ⟨0, hs⟩ (1 : ZMod 2)
        have hc : c0 ≠ 0 := fun h => by have := congrFun h ⟨0, hs⟩; simp [c0] at this
        have h1 := hωW_rk c0 hc
        have h2 := LinearMap.finrank_range_add_finrank_ker (∑ i : Fin s, c0 i • (ωW i).bilin)
        omega
      let ℓW : Fin (s + p) → W →ₗ[ZMod 2] ZMod 2 := fun r => alt1ToLin (A r0 r)
      let Wker : Submodule (ZMod 2) W := ⨅ r : Fin (s + p), LinearMap.ker (ℓW r)
      have hker_pos : 0 < finrank (ZMod 2) Wker := by
        have hcod : finrank (ZMod 2) W - finrank (ZMod 2) Wker ≤ s + p := codim_iInf_ker_le ℓW
        omega
      obtain ⟨w, hwne⟩ := Module.finrank_pos_iff_exists_ne_zero (R := ZMod 2) |>.mp hker_pos
      have hwE_ne : w.1.1 ≠ 0 := fun h0 => hwne (Subtype.ext (Subtype.ext h0))
      have hrk_w_W : finrank (ZMod 2) (LinearMap.range (restrictBilin (contractAlt3 (σ ⟨0, hp1⟩) w.1.1).bilin W)) ≤ 2 * (s + p) := by
        have hEq : restrictBilin (contractAlt3 (σ ⟨0, hp1⟩) w.1.1).bilin W =
            (contractAlt3 (∑ r : Fin (s + p), wedgeAlt (linToAlt1 (ℓW r)) (alt2ToAltForm (allForms r))) w.1).bilin := by
          ext a b
          have h := congrArg (fun f : AltFormOn W 3 => f ![w.1, a, b]) hσ0_W
          have hf : (W.subtype ∘ ![w.1, a, b]) = ![w.1.1, a.1, b.1] := by ext i; fin_cases i <;> rfl
          change σ ⟨0, hp1⟩ ![w.1.1, a.1, b.1] = _; rw [← hf]; exact h
        rw [hEq]; exact finrank_range_contract_sum_wedge12_le ℓW allForms w.1 (fun r => (Submodule.mem_iInf _).mp w.2 r)
      have hdrop_w := finrank_range_restrict_ge (contractAlt3 (σ ⟨0, hp1⟩) w.1.1).bilin W
      let c_p : Fin p → ZMod 2 := Pi.single ⟨0, hp1⟩ (1 : ZMod 2)
      obtain ⟨c0, hc0, hσ0_eq⟩ := hσ_span c_p (fun h => by have := congrFun h ⟨0, hp1⟩; simp [c_p] at this)
      have hσ0_single : ∑ b : Fin p, c_p b • σ b = σ ⟨0, hp1⟩ := by simp [c_p, Pi.single_apply]
      rw [hσ0_single] at hσ0_eq
      have hrk_w := hrk c0 hc0 w.1.1 hwE_ne; rw [← hσ0_eq] at hrk_w
      omega
    · -- Case B: Some nonzero combination η' has rank < 6(s + p) + 2!
      push Not at hhigh
      obtain ⟨c, hc_ne, hc_lt⟩ := hhigh
      let a : Fin s → ZMod 2 := fun i => c (Fin.castAdd p i)
      let e : Fin p → ZMod 2 := fun b => c (Fin.natAdd s b)
      have hcomb_eq : (∑ r : Fin (s + p), c r • (allForms r).bilin) =
          (∑ i : Fin s, a i • (ωW i).bilin) + (∑ b : Fin p, e b • (ζ b).bilin) := by
        rw [Fin.sum_univ_add]; congr 1
        · exact Finset.sum_congr rfl fun i _ => by simp [allForms, a, i.isLt]
        · exact Finset.sum_congr rfl fun b _ => by
            have hnot : ¬ (s + b.1 < s) := by omega
            simp [allForms, e, hnot]
      have he_ne : e ≠ 0 := by
        intro he0
        have ha_ne : a ≠ 0 := fun ha0 => hc_ne (funext fun r => by
          by_cases hr : r.1 < s
          · have := congrFun ha0 ⟨r.1, hr⟩; simpa [a, Fin.castAdd] using this
          · have := congrFun he0 ⟨r.1 - s, by omega⟩
            have hreq : Fin.natAdd s (⟨r.1 - s, by omega⟩ : Fin p) = r := Fin.ext (by dsimp; omega)
            simpa [e, hreq] using this)
        have hzero_e : ∑ b : Fin p, e b • (ζ b).bilin = 0 := by
          rw [he0]; exact Finset.sum_eq_zero fun b _ => zero_smul _ _
        rw [hcomb_eq, hzero_e, add_zero] at hc_lt
        have h6 := hωW_rk a ha_ne; omega
      let η : Alt2FormOn W :=
        { bilin := ∑ r : Fin (s + p), c r • (allForms r).bilin
          alt := fun x => by
            simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
            exact Finset.sum_eq_zero fun r _ => by rw [(allForms r).alt, mul_zero] }
      rcases even_finrank_range_alternating (finrank (ZMod 2) W) rfl η.bilin η.alt with ⟨r, hr⟩
      have hr_le : r ≤ 3 * (s + p) := by dsimp only [η] at hr; omega
      obtain ⟨IW, hIW_cod, hIW_iso⟩ := alternating_exists_isotropic_codim_le r η.bilin η.alt (by omega)
      let I : Submodule (ZMod 2) E := IW.map W.subtype
      have hI_le : I ≤ W := by rintro _ ⟨z, _, rfl⟩; exact z.2
      have hI_dim : finrank (ZMod 2) I = finrank (ZMod 2) IW := Submodule.finrank_map_subtype_eq W IW
      have hI_codW : finrank (ZMod 2) W - finrank (ZMod 2) I ≤ 3 * (s + p) := by omega
      have hI_codE : finrank (ZMod 2) E - finrank (ZMod 2) I ≤ peelBudget s (p - 1) := by
        have h1 := Submodule.finrank_le W; have h2 := Submodule.finrank_mono hI_le
        have hstep := peelBudget_step hp1 hps; omega
      -- Restrict syzygy to I and reduce extra forms mod ω|_I!
      let eI : I →ₗ[ZMod 2] W := Submodule.inclusion hI_le
      let ζI : Fin p → Alt2FormOn I := fun b => pullAlt2 eI (ζ b)
      have hsyz_I : ∑ i : Fin s, wedgeAlt (alt2ToAltForm ((contractAlt3 (τ i) v).restrict I)) ((u i).compLinearMap eI) +
          ∑ b : Fin p, wedgeAlt (alt2ToAltForm (ζI b)) ((σ b).compLinearMap I.subtype) = 0 := by
        ext x
        have hx := congrArg (fun f : AltFormOn W 5 => f (eI ∘ x)) hsyz
        simp only [add_apply, altFormOn_sum_apply, zero_apply] at hx ⊢
        rw [← hx]; refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun i _ =>
            (congrArg (fun f : AltFormOn I (2 + 3) => f x) (wedgeAlt_compLinearMap eI (alt2ToAltForm (ωW i)) (u i))).symm
        · refine Finset.sum_congr rfl fun b _ =>
            (congrArg (fun f : AltFormOn I (2 + 3) => f x)
              (wedgeAlt_compLinearMap eI (alt2ToAltForm (ζ b)) ((σ b).compLinearMap W.subtype))).symm
      -- Notice η vanishes on I, so ζI is linearly dependent mod ω|_I!
      have hηI0 : (∑ i : Fin s, a i • ((contractAlt3 (τ i) v).restrict I).bilin) +
          (∑ b : Fin p, e b • (ζI b).bilin) = 0 := by
        ext x y
        have hxIW : eI x ∈ IW := by rcases x.2 with ⟨z, hz, hzx⟩; exact (Subtype.ext hzx : z = eI x) ▸ hz
        have hyIW : eI y ∈ IW := by rcases y.2 with ⟨z, hz, hzy⟩; exact (Subtype.ext hzy : z = eI y) ▸ hz
        have h0 := hIW_iso (eI x) hxIW (eI y) hyIW
        change ((∑ r : Fin (s + p), c r • (allForms r).bilin) (eI x)) (eI y) = 0 at h0
        rw [hcomb_eq] at h0
        simpa [Alt2FormOn.restrict, restrictBilin, pullAlt2, ζI, ωW, eI] using h0
      obtain ⟨d, hd_le, ζ', u', σ', hζ'_sub, hσ'_span_p, hσ'_li, hζ'_indep, hζ'_gen, hsyz'⟩ :=
        reduce_extra_forms_mod_omega I (fun i => (contractAlt3 (τ i) v).restrict I) ζI
          (fun i => (u i).compLinearMap eI) σ hsyz_I hσ_li
      have hd_lt : d < p := by
        by_contra hge
        have hdeq : d = p := by omega
        choose f hf using hζ'_sub
        have hf_inj : Function.Injective f := by
          intro r₁ r₂ hfeq
          by_contra hne
          let e1 : Fin d → ZMod 2 := Pi.single r₁ (1 : ZMod 2)
          let e2 : Fin d → ZMod 2 := Pi.single r₂ (1 : ZMod 2)
          have h0 : (∑ i : Fin s, (0 : ZMod 2) • ((contractAlt3 (τ i) v).restrict I).bilin) +
              (∑ r : Fin d, (e1 r + e2 r) • (ζ' r).bilin) = 0 := by
            simp only [zero_smul, Finset.sum_const_zero, zero_add, add_smul, Finset.sum_add_distrib]
            have h1 : ∑ r : Fin d, e1 r • (ζ' r).bilin = (ζ' r₁).bilin := by simp [e1, Pi.single_apply]
            have h2 : ∑ r : Fin d, e2 r • (ζ' r).bilin = (ζ' r₂).bilin := by simp [e2, Pi.single_apply]
            rw [h1, h2, hf r₁, hf r₂, hfeq]; ext x y; simp only [LinearMap.add_apply, LinearMap.zero_apply]; exact zmod2_add_self _
          have hc0 := congrFun (hζ'_indep 0 (fun r => e1 r + e2 r) h0) r₁
          simp [e1, e2, hne] at hc0
        have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hdeq]⟩
        let eF : Fin d ≃ Fin p := Equiv.ofBijective f hf_bij
        have hdep' : (∑ i : Fin s, a i • ((contractAlt3 (τ i) v).restrict I).bilin) +
            (∑ r : Fin d, e (eF r) • (ζ' r).bilin) = 0 := by
          rw [← hηI0]; congr 1
          exact Fintype.sum_equiv eF _ _ fun r => by simp [eF, hf r]
        have he0 := hζ'_indep a (fun r => e (eF r)) hdep'
        exact he_ne (funext fun b => by
          have := congrFun he0 (eF.symm b); simpa using this)
      by_cases hd0 : d = 0
      · -- Subcase 2: d = 0! Walk hyperplane flag from W down to I!
        let P : Submodule (ZMod 2) E → Prop := fun F =>
          ∃ (hFW : F ≤ W) (b : Fin p), ∀ c : Fin s → ZMod 2,
            restrictBilin ((ζ b).bilin + ∑ i, c i • (ωW i).bilin) (F.comap W.subtype) ≠ 0
        have hPW : P W := by
          refine ⟨le_refl W, ⟨0, hp1⟩, fun c h0 => ?_⟩
          let e0 : Fin p → ZMod 2 := Pi.single ⟨0, hp1⟩ (1 : ZMod 2)
          have hdep0 : (∑ i, c i • (ωW i).bilin) + (∑ b : Fin p, e0 b • (ζ b).bilin) = 0 := by
            ext x y
            have hxy := LinearMap.congr_fun (LinearMap.congr_fun h0 ⟨x, x.2⟩) ⟨y, y.2⟩
            simp only [restrictBilin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, Submodule.coe_subtype,
              LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
              LinearMap.zero_apply, e0, Pi.single_apply] at hxy ⊢
            simpa [add_comm] using hxy
          have := congrFun (hζ_indep c e0 hdep0) ⟨0, hp1⟩
          simp [e0] at this
        have hPI : ¬ P I := by
          rintro ⟨_, b, hb⟩
          obtain ⟨ab, eb, heb⟩ := hζ'_gen b
          have heb0 : ∑ r : Fin d, eb r • (ζ' r).bilin = 0 := by subst hd0; simp
          rw [heb0, add_zero] at heb
          refine hb ab ?_
          ext x y
          have hxy := LinearMap.congr_fun (LinearMap.congr_fun heb ⟨x.1.1, x.2⟩) ⟨y.1.1, y.2⟩
          simp only [ζI, pullAlt2, Alt2FormOn.restrict, restrictBilin, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.sum_apply, LinearMap.smul_apply,
            smul_eq_mul, LinearMap.add_apply, LinearMap.zero_apply, ωW, eI] at hxy ⊢
          have hxy' : (ζ b).bilin x.1 y.1 = ∑ i : Fin s, ab i * (contractAlt3 (τ i) v).bilin x.1.1 y.1.1 := hxy
          rw [hxy', zmod2_add_self]
        obtain ⟨F, qF, hFW, hqF_ne, hF'_codW, hPF, hPF'⟩ :=
          exists_hyperplane_drop P (finrank (ZMod 2) W - finrank (ZMod 2) I) W I hI_le rfl hPW hPI
        let F' : Submodule (ZMod 2) E := (LinearMap.ker qF).map F.subtype
        let eF : F →ₗ[ZMod 2] W := Submodule.inclusion hFW
        let ζF : Fin p → Alt2FormOn F := fun b => pullAlt2 eF (ζ b)
        have hsyz_F : ∑ i : Fin s, wedgeAlt (alt2ToAltForm ((contractAlt3 (τ i) v).restrict F)) ((u i).compLinearMap eF) +
            ∑ b : Fin p, wedgeAlt (alt2ToAltForm (ζF b)) ((σ b).compLinearMap F.subtype) = 0 := by
          ext x
          have hx := congrArg (fun f : AltFormOn W 5 => f (eF ∘ x)) hsyz
          simp only [add_apply, altFormOn_sum_apply, zero_apply] at hx ⊢
          rw [← hx]; refine congrArg₂ (· + ·) ?_ ?_
          · refine Finset.sum_congr rfl fun i _ =>
              (congrArg (fun f : AltFormOn F (2 + 3) => f x) (wedgeAlt_compLinearMap eF (alt2ToAltForm (ωW i)) (u i))).symm
          · refine Finset.sum_congr rfl fun b _ =>
              (congrArg (fun f : AltFormOn F (2 + 3) => f x)
                (wedgeAlt_compLinearMap eF (alt2ToAltForm (ζ b)) ((σ b).compLinearMap W.subtype))).symm
        obtain ⟨k, hk_le, ζFk, uFk, σFk, hζFk_sub, hσFk_span, _, hζFk_indep, hζFk_gen, hsyz_Fk⟩ :=
          reduce_extra_forms_mod_omega F (fun i => (contractAlt3 (τ i) v).restrict F) ζF
            (fun i => (u i).compLinearMap eF) σ hsyz_F hσ_li
        have hk_pos : 1 ≤ k := by
          by_contra hk0; push Not at hk0; have hkeq : k = 0 := by omega
          rcases hPF with ⟨_, b, hb⟩
          obtain ⟨ab, eb, heb⟩ := hζFk_gen b
          have heb0 : ∑ r : Fin k, eb r • (ζFk r).bilin = 0 := by subst hkeq; simp
          rw [heb0, add_zero] at heb
          refine hb ab ?_
          ext x y
          have hxy := LinearMap.congr_fun (LinearMap.congr_fun heb ⟨x.1.1, x.2⟩) ⟨y.1.1, y.2⟩
          simp only [ζF, pullAlt2, Alt2FormOn.restrict, restrictBilin, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.sum_apply, LinearMap.smul_apply,
            smul_eq_mul, LinearMap.add_apply, LinearMap.zero_apply, ωW, eF] at hxy ⊢
          have hxy' : (ζ b).bilin x.1 y.1 = ∑ i : Fin s, ab i * (contractAlt3 (τ i) v).bilin x.1.1 y.1.1 := hxy
          rw [hxy', zmod2_add_self]
        have hF'_all : ∀ r : Fin k, ∃ c : Fin s → ZMod 2,
            restrictBilin ((ζFk r).bilin + ∑ i, c i • ((contractAlt3 (τ i) v).restrict F).bilin) (LinearMap.ker qF) = 0 := by
          intro r
          obtain ⟨b, hrb⟩ := hζFk_sub r
          have hF'_leW : F' ≤ W := le_trans (by rintro _ ⟨z, _, rfl⟩; exact z.2) hFW
          have hnot : ¬ ∀ c : Fin s → ZMod 2,
              restrictBilin ((ζ b).bilin + ∑ i, c i • (ωW i).bilin) (F'.comap W.subtype) ≠ 0 :=
            fun hall => hPF' ⟨hF'_leW, b, hall⟩
          push Not at hnot; obtain ⟨c, hc⟩ := hnot
          refine ⟨c, ?_⟩; rw [hrb]; ext x y
          have hxy := LinearMap.congr_fun (LinearMap.congr_fun hc ⟨eF x.1, ⟨x.1, x.2, rfl⟩⟩) ⟨eF y.1, ⟨y.1, y.2, rfl⟩⟩
          simp only [ζF, pullAlt2, Alt2FormOn.restrict, restrictBilin, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.sum_apply, LinearMap.smul_apply,
            smul_eq_mul, LinearMap.add_apply, LinearMap.zero_apply, ωW, eF] at hxy ⊢
          exact hxy
        -- Verify codimension & rank bounds to call `hyperplane_collapse_contra`!
        have hF'_dim_eq : finrank (ZMod 2) F' = finrank (ZMod 2) (LinearMap.ker qF) :=
          Submodule.finrank_map_subtype_eq F (LinearMap.ker qF)
        have hF'_codE : finrank (ZMod 2) E - finrank (ZMod 2) F' ≤ peelBudget s (p - 1) := by
          have h1 := Submodule.finrank_le W
          have h2 := Submodule.finrank_mono (show F' ≤ W from le_trans (by rintro _ ⟨z, _, rfl⟩; exact z.2) hFW)
          have hstep := peelBudget_step hp1 hps
          dsimp only [F'] at h2 ⊢; omega
        have hF_cod1 : finrank (ZMod 2) E - finrank (ZMod 2) F + 1 = finrank (ZMod 2) E - finrank (ZMod 2) F' := by
          have hrn := LinearMap.finrank_range_add_finrank_ker qF
          have hrg : finrank (ZMod 2) (LinearMap.range qF) = 1 := by
            have hle : finrank (ZMod 2) (LinearMap.range qF) ≤ 1 := by
              have := Submodule.finrank_le (LinearMap.range qF); rwa [Module.finrank_self] at this
            have hpos : 0 < finrank (ZMod 2) (LinearMap.range qF) := by
              by_contra h0; have : LinearMap.range qF = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
              exact hqF_ne (LinearMap.ext fun x => (Submodule.mem_bot (ZMod 2)).mp (this ▸ ⟨x, rfl⟩))
            omega
          have hleF := Submodule.finrank_le F
          omega
        have hrk_kerqF : ∀ c : Fin s → ZMod 2, c ≠ 0 →
            6 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i, c i • (((contractAlt3 (τ i) v).restrict F).restrict (LinearMap.ker qF)).bilin)) := by
          intro c hc
          let eF' : LinearMap.ker qF ≃ₗ[ZMod 2] F' := Submodule.equivMapOfInjective F.subtype Subtype.val_injective (LinearMap.ker qF)
          let Φ : (LinearMap.ker qF →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] (F' →ₗ[ZMod 2] ZMod 2) :=
            { toFun := fun f => f.comp eF'.symm.toLinearMap, invFun := fun g => g.comp eF'.toLinearMap,
              map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
              left_inv := fun f => LinearMap.ext fun x => by simp,
              right_inv := fun g => LinearMap.ext fun x => by simp }
          have hmap : (LinearMap.range (∑ i, c i • (((contractAlt3 (τ i) v).restrict F).restrict (LinearMap.ker qF)).bilin)).map Φ.toLinearMap =
              LinearMap.range (restrictBilin (contractAlt3 (∑ i, c i • τ i) v).bilin F') := by
            have heq : ∀ x y : LinearMap.ker qF,
                (∑ i, c i • (((contractAlt3 (τ i) v).restrict F).restrict (LinearMap.ker qF)).bilin) x y =
                (contractAlt3 (∑ i, c i • τ i) v).bilin (eF' x).1 (eF' y).1 := fun x y => by
              rw [contractAlt3_sum_form]; simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
              exact Finset.sum_congr rfl fun i _ => by rw [contractAlt3_smul_form]; rfl
            ext f; simp only [Submodule.mem_map, LinearMap.mem_range]
            constructor
            · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
              refine ⟨eF' x, LinearMap.ext fun y => ?_⟩
              change (contractAlt3 (∑ i, c i • τ i) v).bilin (eF' x).1 y.1 =
                (∑ i, c i • (((contractAlt3 (τ i) v).restrict F).restrict (LinearMap.ker qF)).bilin) x (eF'.symm y)
              rw [heq x (eF'.symm y), eF'.apply_symm_apply y]
            · rintro ⟨x, rfl⟩
              refine ⟨(∑ i, c i • (((contractAlt3 (τ i) v).restrict F).restrict (LinearMap.ker qF)).bilin) (eF'.symm x),
                ⟨eF'.symm x, rfl⟩, LinearMap.ext fun y => ?_⟩
              change (∑ i, c i • (((contractAlt3 (τ i) v).restrict F).restrict (LinearMap.ker qF)).bilin) (eF'.symm x) (eF'.symm y) =
                (contractAlt3 (∑ i, c i • τ i) v).bilin x.1 y.1
              rw [heq (eF'.symm x) (eF'.symm y), eF'.apply_symm_apply x, eF'.apply_symm_apply y]
          rw [← Φ.finrank_map_eq, hmap]
          have hdrop := finrank_range_restrict_ge (contractAlt3 (∑ i, c i • τ i) v).bilin F'
          have hr := hrk c hc v hv
          have hpb := peelBudget_mono (s := s) (Nat.zero_le (p - 1))
          have h2pb := two_mul_peelBudget_zero s
          omega
        have hrk_σ0_bound : ∀ w : E, w ≠ 0 →
            2 * (finrank (ZMod 2) E - finrank (ZMod 2) F + 1 + k) + 2 * s + 1 ≤
              finrank (ZMod 2) (LinearMap.range (contractAlt3 (σFk ⟨0, hk_pos⟩) w).bilin) := by
          intro w hw
          let e0 : Fin k → ZMod 2 := Pi.single ⟨0, hk_pos⟩ (1 : ZMod 2)
          obtain ⟨c1, hc1, h1⟩ := hσFk_span e0 (fun h => by have := congrFun h ⟨0, hk_pos⟩; simp [e0] at this)
          have hsingle : ∑ b : Fin k, e0 b • σFk b = σFk ⟨0, hk_pos⟩ := by simp [e0, Pi.single_apply]
          rw [hsingle] at h1
          obtain ⟨c0, hc0, h0⟩ := hσ_span c1 hc1
          have hrw := hrk c0 hc0 w hw; rw [← h0, ← h1] at hrw
          have hpb_k : peelBudget s (p - 1) + k ≤ peelBudget s 0 + 1 :=
            le_trans (Nat.add_le_add_left hk_le _) (peelBudget_add_p_le hp1 hps)
          have h2pb := two_mul_peelBudget_zero s
          omega
        have hrk_ω_K : 4 * s + 2 + 2 * k ≤ 6 * s + 2 ∨
            ∀ (K : Submodule (ZMod 2) (LinearMap.ker qF)),
              finrank (ZMod 2) (LinearMap.ker qF) - finrank (ZMod 2) K ≤ k →
              ∀ c : Fin s → ZMod 2, c ≠ 0 →
                4 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i, c i • ((((contractAlt3 (τ i) v).restrict F).restrict (LinearMap.ker qF)).restrict K).bilin)) := by
          left; omega
        exact hyperplane_collapse_contra hs hk_pos F qF hqF_ne
          (fun i => (contractAlt3 (τ i) v).restrict F) ζFk uFk σFk hsyz_Fk hζFk_indep hF'_all
          hrk_kerqF hrk_σ0_bound hrk_ω_K
      · -- Subcase 1: 1 ≤ d < p! Recurse via IH on (d, I)!
        have hσ'_span_s : ∀ c : Fin d → ZMod 2, c ≠ 0 → ∃ c0 : Fin s → ZMod 2, c0 ≠ 0 ∧ ∑ b, c b • σ' b = ∑ i, c0 i • τ i := by
          intro c hc
          obtain ⟨c1, hc1, h1⟩ := hσ'_span_p c hc
          obtain ⟨c0, hc0, h0⟩ := hσ_span c1 hc1
          exact ⟨c0, hc0, h1.trans h0⟩
        have hI_cod_d : finrank (ZMod 2) E - finrank (ZMod 2) I ≤ peelBudget s d :=
          le_trans hI_codE (peelBudget_mono (by omega))
        exact ih d hd_lt (by omega) (by omega) I hI_cod_d ζ' u' σ' hσ'_span_s hσ'_li hζ'_indep hsyz'


private lemma card_upper_tri (s : ℕ) :
    Fintype.card { p : Fin s × Fin s // p.1 ≤ p.2 } = s * (s + 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hcard : Fintype.card { p : Fin (s + 1) × Fin (s + 1) // p.1 ≤ p.2 } =
        Fintype.card { p : Fin s × Fin s // p.1 ≤ p.2 } + (s + 1) := by
      let e : { p : Fin (s + 1) × Fin (s + 1) // p.1 ≤ p.2 } ≃
          Sum { p : Fin s × Fin s // p.1 ≤ p.2 } (Fin (s + 1)) :=
        { toFun := fun ⟨⟨a, b⟩, hab⟩ =>
            if hb : b.1 < s then
              Sum.inl ⟨⟨⟨a.1, lt_of_le_of_lt hab hb⟩, ⟨b.1, hb⟩⟩, hab⟩
            else Sum.inr a
          invFun := fun x => match x with
            | Sum.inl ⟨⟨a, b⟩, hab⟩ => ⟨⟨a.castSucc, b.castSucc⟩, hab⟩
            | Sum.inr a => ⟨⟨a, Fin.last s⟩, Fin.le_last a⟩
          left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
            by_cases hb : b.1 < s
            · simp [hb]
            · have hbs : b = Fin.last s := Fin.ext (by dsimp [Fin.last]; omega)
              simp [hbs]
          right_inv := fun x => match x with
            | Sum.inl ⟨⟨a, b⟩, hab⟩ => by simp [b.isLt]
            | Sum.inr a => by simp [Fin.last] }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
    rw [hcard, ih]
    have heven : 2 ∣ s * (s + 1) := Nat.even_mul_succ_self s |>.two_dvd
    rcases heven with ⟨k, hk⟩
    have h2 : (s + 1) * (s + 1 + 1) = 2 * (k + (s + 1)) := by linarith
    rw [hk, h2]; omega

/-- Exact contraction formula for any pair of 3-forms `(α, β)` over `𝔽₂`:
`(ι_v α ∧ β + ι_v β ∧ α)(w) = (α ∧ β)(Fin.cons v w)`. -/
private lemma contractAlt3_wedge33_apply {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (α β : AltFormOn E 3) (v : E) (w : Fin 5 → E) :
    wedgeAlt (alt2ToAltForm (contractAlt3 α v)) β w +
    wedgeAlt (alt2ToAltForm (contractAlt3 β v)) α w =
      wedgeAlt α β (Fin.cons (α := fun _ => E) v w) := by
  let P6 := (Finset.univ : Finset (Fin 6)).powersetCard 3
  let P5 := (Finset.univ : Finset (Fin 5)).powersetCard 2
  let t6 : Finset (Fin 6) → ZMod 2 := fun S =>
    if h : S.card = 3 then
      α (fun a => Fin.cons (α := fun _ => E) v w (S.orderEmbOfFin h a)) *
      β (fun b => Fin.cons (α := fun _ => E) v w (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 3) (q := 3) h) b))
    else 0
  have hse : ∀ a : Fin 5, Fin.succEmb 5 a = a.succ := fun _ => rfl
  have hnotmem : ∀ T : Finset (Fin 5), (0 : Fin 6) ∉ T.map (Fin.succEmb 5) := fun T h => by
    rcases Finset.mem_map.mp h with ⟨j, _, hj⟩; exact Fin.succ_ne_zero j hj
  have h6 : wedgeAlt α β (Fin.cons (α := fun _ => E) v w) = ∑ S ∈ P6, t6 S := by
    rw [wedgeAlt_apply, ← Finset.sum_attach P6 t6]
    exact Finset.sum_congr rfl fun S _ => by simp only [t6, (Finset.mem_powersetCard.mp S.2).2, ↓reduceDIte]
  have h5a : wedgeAlt (alt2ToAltForm (contractAlt3 α v)) β w =
      ∑ S ∈ P6.filter (fun S => (0 : Fin 6) ∈ S), t6 S := by
    rw [wedgeAlt_apply]
    have hL : (∑ T ∈ P5.attach, (alt2ToAltForm (contractAlt3 α v))
        (fun a => w (T.1.orderEmbOfFin (Finset.mem_powersetCard.mp T.2).2 a)) *
        β (fun b => w (T.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 3)
          (Finset.mem_powersetCard.mp T.2).2) b))) =
        ∑ T ∈ P5, if h : T.card = 2 then
          (alt2ToAltForm (contractAlt3 α v)) (fun a => w (T.orderEmbOfFin h a)) *
          β (fun b => w (Tᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 3) h) b)) else 0 := by
      conv_rhs => rw [← Finset.sum_attach]
      exact Finset.sum_congr rfl fun T _ => by simp only [(Finset.mem_powersetCard.mp T.2).2, ↓reduceDIte]
    rw [hL]
    refine Finset.sum_bij (fun T _ => insert (0 : Fin 6) (T.map (Fin.succEmb 5)))
      (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_insert_of_notMem (hnotmem T), Finset.card_map, (Finset.mem_powersetCard.mp hT).2]⟩,
        Finset.mem_insert_self _ _⟩)
      (fun T₁ _ T₂ _ hEq => by
        ext j; have := congrArg (fun S => j.succ ∈ S) hEq
        simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map, hse, Fin.succ_inj, exists_eq_right] at this
        exact eq_iff_iff.mp this)
      (fun S hS => by
        let T := Finset.univ.filter fun j : Fin 5 => j.succ ∈ S
        have hST : insert (0 : Fin 6) (T.map (Fin.succEmb 5)) = S := by
          ext r; refine Fin.cases ?_ (fun j => ?_) r
          · simp only [Finset.mem_insert, true_or, true_iff]; exact (Finset.mem_filter.mp hS).2
          · simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map, hse, Fin.succ_inj,
              exists_eq_right, T, Finset.mem_filter, Finset.mem_univ, true_and]
        have hTc : T.card = 2 := by
          have := congrArg Finset.card hST
          rw [Finset.card_insert_of_notMem (hnotmem T), Finset.card_map,
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2] at this; omega
        exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTc⟩, hST⟩)
      (fun T hT => by
        have hTc : T.card = 2 := (Finset.mem_powersetCard.mp hT).2
        have hI : (insert (0 : Fin 6) (T.map (Fin.succEmb 5))).card = 3 := by
          rw [Finset.card_insert_of_notMem (hnotmem T), Finset.card_map, hTc]
        have hTcc : Tᶜ.card = 3 := card_compl_of_card_eq (p := 2) (q := 3) hTc
        have hcompl : (insert (0 : Fin 6) (T.map (Fin.succEmb 5)))ᶜ = Tᶜ.map (Fin.succEmb 5) := by
          ext r; refine Fin.cases ?_ (fun j => ?_) r
          · simp [hnotmem]
          · simp [hse]
        have hM : (Tᶜ.map (Fin.succEmb 5)).card = 3 := by rw [Finset.card_map, hTcc]
        simp only [t6, hTc, hI, ↓reduceDIte]
        refine congrArg₂ (· * ·) ?_ ?_
        · let fEmb : Fin 3 → Fin 6 := Fin.cons 0 (Fin.succ ∘ T.orderEmbOfFin hTc)
          have hfM : StrictMono fEmb := fun a b hab => by
            fin_cases a <;> fin_cases b <;>
              first | exact absurd hab (by decide) | exact Fin.succ_pos _
                    | exact Fin.succ_lt_succ_iff.mpr ((T.orderEmbOfFin hTc).strictMono (by decide))
          have hmem : ∀ r : Fin 3, fEmb r ∈ insert (0 : Fin 6) (T.map (Fin.succEmb 5)) := fun r =>
            Fin.cases (Finset.mem_insert_self _ _)
              (fun r' => Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, T.orderEmbOfFin_mem hTc r', rfl⟩)) r
          have harg : (fun a : Fin 3 => Fin.cons (α := fun _ => E) v w
              ((insert 0 (T.map (Fin.succEmb 5))).orderEmbOfFin hI a)) =
              ![v, w (T.orderEmbOfFin hTc 0), w (T.orderEmbOfFin hTc 1)] := by
            funext a; rw [orderEmbOfFin_eq_of_strictMono' hI fEmb hfM hmem a]; fin_cases a <;> rfl
          rw [harg]; rfl
        · refine congrArg β (funext fun b => ?_)
          rw [orderEmbOfFin_congr' hcompl (card_compl_of_card_eq (p := 3) (q := 3) hI) hM b]
          have hfM : StrictMono (Fin.succ ∘ Tᶜ.orderEmbOfFin hTcc) :=
            fun _ _ h => Fin.succ_lt_succ_iff.mpr ((Tᶜ.orderEmbOfFin hTcc).strictMono h)
          have hmem : ∀ r, (Fin.succ ∘ Tᶜ.orderEmbOfFin hTcc) r ∈ Tᶜ.map (Fin.succEmb 5) :=
            fun r => Finset.mem_map.mpr ⟨_, Tᶜ.orderEmbOfFin_mem hTcc r, rfl⟩
          rw [orderEmbOfFin_eq_of_strictMono' hM _ hfM hmem b]; rfl)
  have h5b : wedgeAlt (alt2ToAltForm (contractAlt3 β v)) α w =
      ∑ S ∈ P6.filter (fun S => (0 : Fin 6) ∉ S), t6 S := by
    rw [wedgeAlt_apply]
    have hL : (∑ T ∈ P5.attach, (alt2ToAltForm (contractAlt3 β v))
        (fun a => w (T.1.orderEmbOfFin (Finset.mem_powersetCard.mp T.2).2 a)) *
        α (fun b => w (T.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 3)
          (Finset.mem_powersetCard.mp T.2).2) b))) =
        ∑ T ∈ P5, if h : T.card = 2 then
          (alt2ToAltForm (contractAlt3 β v)) (fun a => w (T.orderEmbOfFin h a)) *
          α (fun b => w (Tᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 3) h) b)) else 0 := by
      conv_rhs => rw [← Finset.sum_attach]
      exact Finset.sum_congr rfl fun T _ => by simp only [(Finset.mem_powersetCard.mp T.2).2, ↓reduceDIte]
    rw [hL]
    refine Finset.sum_bij (fun T _ => Tᶜ.map (Fin.succEmb 5))
      (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_map]; exact card_compl_of_card_eq (p := 2) (q := 3) (Finset.mem_powersetCard.mp hT).2⟩,
        hnotmem Tᶜ⟩)
      (fun T₁ _ T₂ _ hEq => by
        ext j; have := congrArg (fun S => j.succ ∈ S) hEq
        simp only [Finset.mem_map, hse, Fin.succ_inj, exists_eq_right, Finset.mem_compl] at this
        exact not_iff_not.mp (eq_iff_iff.mp this))
      (fun S hS => by
        let T := Finset.univ.filter fun j : Fin 5 => j.succ ∉ S
        have hST : Tᶜ.map (Fin.succEmb 5) = S := by
          ext r; refine Fin.cases ?_ (fun j => ?_) r
          · exact iff_of_false (hnotmem Tᶜ) (Finset.mem_filter.mp hS).2
          · simp only [Finset.mem_map, hse, Fin.succ_inj, exists_eq_right, Finset.mem_compl, T,
              Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        have hTc : T.card = 2 := by
          have h1 := congrArg Finset.card hST
          rw [Finset.card_map, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2] at h1
          have h2 := Finset.card_compl T; rw [Fintype.card_fin] at h2; omega
        exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTc⟩, hST⟩)
      (fun T hT => by
        have hTc : T.card = 2 := (Finset.mem_powersetCard.mp hT).2
        have hTcc : Tᶜ.card = 3 := card_compl_of_card_eq (p := 2) (q := 3) hTc
        have hM : (Tᶜ.map (Fin.succEmb 5)).card = 3 := by rw [Finset.card_map, hTcc]
        have hI : (insert (0 : Fin 6) (T.map (Fin.succEmb 5))).card = 3 := by
          rw [Finset.card_insert_of_notMem (hnotmem T), Finset.card_map, hTc]
        have hcompl : (Tᶜ.map (Fin.succEmb 5))ᶜ = insert (0 : Fin 6) (T.map (Fin.succEmb 5)) := by
          ext r; refine Fin.cases ?_ (fun j => ?_) r
          · simp [hnotmem]
          · simp [hse]
        simp only [t6, hTc, hM, ↓reduceDIte]; rw [mul_comm]
        refine congrArg₂ (· * ·) ?_ ?_
        · refine congrArg α (funext fun b => ?_)
          have hfM : StrictMono (Fin.succ ∘ Tᶜ.orderEmbOfFin hTcc) :=
            fun _ _ h => Fin.succ_lt_succ_iff.mpr ((Tᶜ.orderEmbOfFin hTcc).strictMono h)
          have hmem : ∀ r, (Fin.succ ∘ Tᶜ.orderEmbOfFin hTcc) r ∈ Tᶜ.map (Fin.succEmb 5) :=
            fun r => Finset.mem_map.mpr ⟨_, Tᶜ.orderEmbOfFin_mem hTcc r, rfl⟩
          rw [orderEmbOfFin_eq_of_strictMono' hM _ hfM hmem b]; rfl
        · let fEmb : Fin 3 → Fin 6 := Fin.cons 0 (Fin.succ ∘ T.orderEmbOfFin hTc)
          have hfM : StrictMono fEmb := fun a b hab => by
            fin_cases a <;> fin_cases b <;>
              first | exact absurd hab (by decide) | exact Fin.succ_pos _
                    | exact Fin.succ_lt_succ_iff.mpr ((T.orderEmbOfFin hTc).strictMono (by decide))
          have hmem : ∀ r : Fin 3, fEmb r ∈ insert (0 : Fin 6) (T.map (Fin.succEmb 5)) := fun r =>
            Fin.cases (Finset.mem_insert_self _ _)
              (fun r' => Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, T.orderEmbOfFin_mem hTc r', rfl⟩)) r
          have harg : (fun a : Fin 3 => Fin.cons (α := fun _ => E) v w
              ((Tᶜ.map (Fin.succEmb 5))ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 3) (q := 3) hM) a)) =
              ![v, w (T.orderEmbOfFin hTc 0), w (T.orderEmbOfFin hTc 1)] := by
            funext a
            rw [orderEmbOfFin_congr' hcompl (card_compl_of_card_eq (p := 3) (q := 3) hM) hI a,
                orderEmbOfFin_eq_of_strictMono' hI fEmb hfM hmem a]; fin_cases a <;> rfl
          rw [harg]; rfl)
  have hsplit : P6 = P6.filter (fun S => (0 : Fin 6) ∈ S) ∪ P6.filter (fun S => (0 : Fin 6) ∉ S) := by
    ext S; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (P6.filter fun S => (0 : Fin 6) ∈ S) (P6.filter fun S => (0 : Fin 6) ∉ S) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [h5a, h5b, ← Finset.sum_union hdisj, ← hsplit, ← h6]

/-- Global constancy helper: upgrades pointwise contraction membership `ι_v u_i ∈ span(ι_v τ_j)`
to a single global matrix `C0 : Fin s → Fin s → ZMod 2` with `u_i = ∑_j C0_{ij} • τ_j`. -/
private lemma multiform_cubic_global_constancy {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ} (hs : 1 ≤ s)
    (τ : Fin s → AltFormOn E 3)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : E, v ≠ 0 →
      9 * s ^ 2 + 9 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin))
    (v₀ : E) (hv₀ : v₀ ≠ 0) (hE_ge : 9 * s ^ 2 + 9 * s + 2 ≤ finrank (ZMod 2) E)
    (u : Fin s → AltFormOn E 3)
    (hloc : ∀ v : E, v ≠ 0 → ∃ C : Fin s → Fin s → ZMod 2,
      ∀ i : Fin s, (contractAlt3 (u i) v).bilin = ∑ j : Fin s, C i j • (contractAlt3 (τ j) v).bilin) :
    ∃ C0 : Fin s → Fin s → ZMod 2, ∀ i : Fin s, u i = ∑ j : Fin s, C0 i j • τ j := by
  classical
  choose cV hcV using hloc
  let C0 : Fin s → Fin s → ZMod 2 := cV v₀ hv₀
  let : Fintype E := Fintype.ofEquiv (Fin (finrank (ZMod 2) E) → ZMod 2)
    (Module.finBasis (ZMod 2) E).equivFun.symm.toEquiv
  let B : Finset E := Finset.univ.filter fun w : E =>
    w = 0 ∨ ∃ b : Fin s → ZMod 2, b ≠ 0 ∧ (contractAlt3 (∑ j, b j • τ j) v₀).bilin w = 0
  have hB_card : B.card < 2 ^ (finrank (ZMod 2) E - 1) := by
    have hsub : B ⊆ {0} ∪ ((Finset.univ : Finset (Fin s → ZMod 2)).erase 0).biUnion
        (fun b => Finset.univ.filter fun w : E => w ∈ LinearMap.ker (contractAlt3 (∑ j, b j • τ j) v₀).bilin) := by
      intro w hw
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion]
      rcases hw with rfl | ⟨b, hb, hbw⟩
      · left; rfl
      · right; exact ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbw⟩⟩
    have hker_card : ∀ b : Fin s → ZMod 2, b ≠ 0 →
        (Finset.univ.filter fun w : E => w ∈ LinearMap.ker (contractAlt3 (∑ j, b j • τ j) v₀).bilin).card ≤
        2 ^ (finrank (ZMod 2) E - (9 * s ^ 2 + 9 * s + 2)) := fun b hb => by
      let K := LinearMap.ker (contractAlt3 (∑ j, b j • τ j) v₀).bilin
      have h1 : (Finset.univ.filter fun w : E => w ∈ K).card = 2 ^ finrank (ZMod 2) K := by
        have hc : Fintype.card K = 2 ^ finrank (ZMod 2) K := by
          have := Module.card_eq_pow_finrank (K := ZMod 2) (V := K); rwa [ZMod.card] at this
        rw [← hc, Fintype.card_of_subtype (Finset.univ.filter fun w : E => w ∈ K)
          (fun w => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
      rw [h1]
      have hrn := LinearMap.finrank_range_add_finrank_ker (contractAlt3 (∑ j, b j • τ j) v₀).bilin
      have hr := hrk b hb v₀ hv₀
      have hK_le : finrank (ZMod 2) K ≤ finrank (ZMod 2) E - (9 * s ^ 2 + 9 * s + 2) := by
        dsimp only [K]; omega
      exact Nat.pow_le_pow_right (by omega) hK_le
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ({0} : Finset E)
      (((Finset.univ : Finset (Fin s → ZMod 2)).erase 0).biUnion
        (fun b => Finset.univ.filter fun w : E => w ∈ LinearMap.ker (contractAlt3 (∑ j, b j • τ j) v₀).bilin))
    have h3 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin s → ZMod 2)).erase 0)
      (t := fun b => Finset.univ.filter fun w : E => w ∈ LinearMap.ker (contractAlt3 (∑ j, b j • τ j) v₀).bilin)
    have h4 : ∑ b ∈ (Finset.univ : Finset (Fin s → ZMod 2)).erase 0,
        (Finset.univ.filter fun w : E => w ∈ LinearMap.ker (contractAlt3 (∑ j, b j • τ j) v₀).bilin).card ≤
        (2 ^ s - 1) * 2 ^ (finrank (ZMod 2) E - (9 * s ^ 2 + 9 * s + 2)) := by
      calc _ ≤ ∑ _b ∈ (Finset.univ : Finset (Fin s → ZMod 2)).erase 0,
            2 ^ (finrank (ZMod 2) E - (9 * s ^ 2 + 9 * s + 2)) :=
          Finset.sum_le_sum fun b hb => hker_card b (Finset.mem_erase.mp hb).1
        _ = _ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul]
    have hpow_le : 1 + (2 ^ s - 1) * 2 ^ (finrank (ZMod 2) E - (9 * s ^ 2 + 9 * s + 2)) <
        2 ^ (finrank (ZMod 2) E - 1) := by
      have hpos : 1 ≤ 2 ^ (finrank (ZMod 2) E - (9 * s ^ 2 + 9 * s + 2)) := Nat.one_le_two_pow
      have hmul_le : 1 + (2 ^ s - 1) * 2 ^ (finrank (ZMod 2) E - (9 * s ^ 2 + 9 * s + 2)) ≤
          2 ^ s * 2 ^ (finrank (ZMod 2) E - (9 * s ^ 2 + 9 * s + 2)) := by
        have h1s : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        calc 1 + (2 ^ s - 1) * 2 ^ (finrank (ZMod 2) E - (9 * s ^ 2 + 9 * s + 2))
            ≤ 2 ^ (finrank (ZMod 2) E - (9 * s ^ 2 + 9 * s + 2)) +
              (2 ^ s - 1) * 2 ^ (finrank (ZMod 2) E - (9 * s ^ 2 + 9 * s + 2)) := by omega
          _ = (1 + (2 ^ s - 1)) * 2 ^ (finrank (ZMod 2) E - (9 * s ^ 2 + 9 * s + 2)) := by ring
          _ = _ := by rw [Nat.add_sub_of_le h1s]
      rw [← Nat.pow_add] at hmul_le
      have hlt : s + (finrank (ZMod 2) E - (9 * s ^ 2 + 9 * s + 2)) < finrank (ZMod 2) E - 1 := by
        have : s ≤ s ^ 2 := Nat.le_self_pow (by omega) s; omega
      exact lt_of_le_of_lt hmul_le (Nat.pow_lt_pow_right (by omega) hlt)
    simp only [Finset.card_singleton] at h2
    omega
  have hconst_good : ∀ w : E, w ∉ B → ∀ i : Fin s,
      (contractAlt3 (u i + ∑ j : Fin s, C0 i j • τ j) w).bilin = 0 := by
    intro w hwB i
    have hw0 : w ≠ 0 := fun h => hwB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
    have hwnotker : ∀ b : Fin s → ZMod 2, b ≠ 0 → (contractAlt3 (∑ j, b j • τ j) v₀).bilin w ≠ 0 :=
      fun b hb h0 => hwB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨b, hb, h0⟩⟩)
    have hvw0 : v₀ + w ≠ 0 := by
      intro hsum
      have hwv : w = v₀ := by
        calc w = (v₀ + w) + v₀ := by rw [add_comm v₀ w, add_assoc, mod2_add_self, add_zero]
          _ = v₀ := by rw [hsum, zero_add]
      let c0 : Fin s → ZMod 2 := Pi.single ⟨0, hs⟩ (1 : ZMod 2)
      have hc : c0 ≠ 0 := fun h => by have := congrFun h ⟨0, hs⟩; simp [c0] at this
      refine hwnotker c0 hc (LinearMap.ext fun y => ?_)
      rw [hwv]; change (∑ j, c0 j • τ j) ![v₀, v₀, y] = 0
      exact AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 1) rfl (by decide)
    let a : Fin s → ZMod 2 := fun j => cV (v₀ + w) hvw0 i j + C0 i j
    let b : Fin s → ZMod 2 := fun j => cV (v₀ + w) hvw0 i j + cV w hw0 i j
    have heq_ab : (contractAlt3 (∑ j, a j • τ j) v₀).bilin = (contractAlt3 (∑ j, b j • τ j) w).bilin := by
      have hadd := contractAlt3_add_vec (u i) v₀ w
      rw [hcV (v₀ + w) hvw0 i, hcV v₀ hv₀ i, hcV w hw0 i] at hadd
      simp_rw [contractAlt3_add_vec] at hadd
      ext x y
      have hxy := LinearMap.congr_fun (LinearMap.congr_fun hadd x) y
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.add_apply] at hxy
      rw [contractAlt3_sum_form, contractAlt3_sum_form]
      simp only [LinearMap.sum_apply, contractAlt3_smul_form, LinearMap.smul_apply, smul_eq_mul, a, b]
      have h1 : ∑ j : Fin s, (cV (v₀ + w) hvw0 i j + C0 i j) * (contractAlt3 (τ j) v₀).bilin x y +
          ∑ j : Fin s, (cV (v₀ + w) hvw0 i j + cV w hw0 i j) * (contractAlt3 (τ j) w).bilin x y = 0 := by
        have hrew : (∑ j : Fin s, (cV (v₀ + w) hvw0 i j + C0 i j) * (contractAlt3 (τ j) v₀).bilin x y) +
            (∑ j : Fin s, (cV (v₀ + w) hvw0 i j + cV w hw0 i j) * (contractAlt3 (τ j) w).bilin x y) =
            (∑ j : Fin s, cV (v₀ + w) hvw0 i j * ((contractAlt3 (τ j) v₀).bilin x y + (contractAlt3 (τ j) w).bilin x y)) +
            ((∑ j : Fin s, C0 i j * (contractAlt3 (τ j) v₀).bilin x y) +
             (∑ j : Fin s, cV w hw0 i j * (contractAlt3 (τ j) w).bilin x y)) := by
          simp_rw [add_mul, mul_add, Finset.sum_add_distrib]; ring
        rw [hrew, hxy, zmod2_add_self]
      calc ∑ j, (cV (v₀ + w) hvw0 i j + C0 i j) * (contractAlt3 (τ j) v₀).bilin x y
          = ((∑ j, (cV (v₀ + w) hvw0 i j + C0 i j) * (contractAlt3 (τ j) v₀).bilin x y) +
             (∑ j, (cV (v₀ + w) hvw0 i j + cV w hw0 i j) * (contractAlt3 (τ j) w).bilin x y)) +
             (∑ j, (cV (v₀ + w) hvw0 i j + cV w hw0 i j) * (contractAlt3 (τ j) w).bilin x y) := by
              rw [add_assoc, zmod2_add_self, add_zero]
        _ = _ := by rw [h1, zero_add]
    have hb0 : b = 0 := by
      by_contra hbne
      refine hwnotker b hbne (LinearMap.ext fun y => ?_)
      have h1 := LinearMap.congr_fun (LinearMap.congr_fun heq_ab v₀) y
      have hLHS0 : (contractAlt3 (∑ j, a j • τ j) v₀).bilin v₀ y = 0 :=
        AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 1) rfl (by decide)
      rw [hLHS0] at h1
      change (∑ j, b j • τ j) ![v₀, w, y] = 0
      have hswap : (∑ j, b j • τ j) ![v₀, w, y] = (∑ j, b j • τ j) ![w, v₀, y] := by
        let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
        have harg : ![v₀, w, y] = ![w, v₀, y] ∘ σ := by
          funext r; fin_cases r
          · simp [σ]
          · simp [σ]
          · have h2 : σ 2 = 2 := by decide
            simp [h2]
        rw [harg, alternatingMap_perm_zmod2]
      rw [hswap]; exact h1.symm
    have ha0 : a = 0 := by
      rw [hb0] at heq_ab
      simp only [Pi.zero_apply] at heq_ab
      have h0_rhs : (contractAlt3 (∑ j : Fin s, (0 : ZMod 2) • τ j) w).bilin = 0 := by
        simp only [zero_smul, Finset.sum_const_zero]; ext x y; rfl
      rw [h0_rhs] at heq_ab
      by_contra hane
      have h1 := hrk a hane v₀ hv₀; rw [heq_ab, LinearMap.range_zero, finrank_bot] at h1; omega
    have hcw_eq : ∀ j : Fin s, cV w hw0 i j = C0 i j := fun j => by
      have ha_j : cV (v₀ + w) hvw0 i j + C0 i j = 0 := congrFun ha0 j
      have hb_j : cV (v₀ + w) hvw0 i j + cV w hw0 i j = 0 := congrFun hb0 j
      calc cV w hw0 i j = (cV (v₀ + w) hvw0 i j + cV w hw0 i j) + cV (v₀ + w) hvw0 i j := by
              rw [add_comm (cV (v₀ + w) hvw0 i j), add_assoc, zmod2_add_self, add_zero]
        _ = cV (v₀ + w) hvw0 i j := by rw [hb_j, zero_add]
        _ = (cV (v₀ + w) hvw0 i j + C0 i j) + C0 i j := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = C0 i j := by rw [ha_j, zero_add]
    rw [show (contractAlt3 (u i + ∑ j : Fin s, C0 i j • τ j) w).bilin =
        (contractAlt3 (u i) w).bilin + ∑ j : Fin s, C0 i j • (contractAlt3 (τ j) w).bilin from by
      ext x y; simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      change (u i + ∑ j, C0 i j • τ j) ![w, x, y] = _
      simp only [add_apply, altFormOn_sum_apply, smul_apply, smul_eq_mul]; rfl]
    rw [hcV w hw0 i]; simp_rw [hcw_eq]
    ext x y; simp only [LinearMap.add_apply, LinearMap.zero_apply]; exact zmod2_add_self _
  refine ⟨C0, fun i => ?_⟩
  let Good : Finset E := Finset.univ.filter fun w : E => w ∉ B
  have hGood_card : 2 ^ (finrank (ZMod 2) E - 1) < Good.card := by
    have htot : Good.card + B.card = 2 ^ finrank (ZMod 2) E := by
      have h1 : Good.card + B.card = Fintype.card E := by
        rw [show Good = Bᶜ from by ext w; simp [Good], Finset.card_compl, Nat.sub_add_cancel (Finset.card_le_univ B)]
      have h2 : Fintype.card E = 2 ^ finrank (ZMod 2) E := by
        have := Module.card_eq_pow_finrank (K := ZMod 2) (V := E); rwa [ZMod.card] at this
      omega
    have h2N : 2 ^ finrank (ZMod 2) E = 2 ^ (finrank (ZMod 2) E - 1) + 2 ^ (finrank (ZMod 2) E - 1) := by
      have hN1 : finrank (ZMod 2) E = (finrank (ZMod 2) E - 1) + 1 := by omega
      conv_lhs => rw [hN1, Nat.pow_succ, mul_two]
    omega
  ext w
  let L : E →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => (contractAlt3 (u i + ∑ j : Fin s, C0 i j • τ j) x).bilin (w 1) (w 2)
      map_add' := fun x y => by rw [contractAlt3_add_vec]; rfl
      map_smul' := fun c x => by rw [contractAlt3_smul_vec]; rfl }
  have hL0 : L = 0 := linearMap_eq_zero_of_card_vanish_gt_half L Good hGood_card fun x hx => by
    have hxB : x ∉ B := (Finset.mem_filter.mp hx).2
    exact LinearMap.congr_fun (LinearMap.congr_fun (hconst_good x hxB i) (w 1)) (w 2)
  have hw3 : w = ![w 0, w 1, w 2] := by ext r; fin_cases r <;> rfl
  have h0 : (u i + ∑ j : Fin s, C0 i j • τ j) ![w 0, w 1, w 2] = 0 := LinearMap.congr_fun hL0 (w 0)
  rw [← hw3] at h0; simp only [add_apply] at h0
  calc u i w = (u i w + (∑ j : Fin s, C0 i j • τ j) w) + (∑ j : Fin s, C0 i j • τ j) w := by
          rw [add_assoc, zmod2_add_self, add_zero]
    _ = (∑ j : Fin s, C0 i j • τ j) w := by rw [h0, zero_add]

/-- Symmetry helper: if `∑_i τ_i ∧ (∑_j C0_{ij} • τ_j) = 0` under high uniform contraction rank,
then `C0` is symmetric (`C0 i j = C0 j i`). -/
private lemma multiform_cubic_symm {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ} (hs : 1 ≤ s)
    (τ : Fin s → AltFormOn E 3)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : E, v ≠ 0 →
      9 * s ^ 2 + 9 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin))
    (v₀ : E) (hv₀ : v₀ ≠ 0) (hE_ge : 9 * s ^ 2 + 9 * s + 2 ≤ finrank (ZMod 2) E)
    (C0 : Fin s → Fin s → ZMod 2)
    (hsyz_C : ∑ i : Fin s, ∑ j : Fin s, C0 i j • wedgeAlt (τ i) (τ j) = 0) :
    ∀ i j : Fin s, C0 i j = C0 j i := by
  let D : Fin s → Fin s → ZMod 2 := fun i j => C0 i j + C0 j i
  have hDsym : ∀ i j, D i j = D j i := fun i j => by dsimp only [D]; ring
  have hDdiag : ∀ i, D i i = 0 := fun i => zmod2_add_self _
  have hsyz_D : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (contractAlt3 (τ i) v₀)) (∑ j : Fin s, D i j • τ j) = 0 := by
    have hsyz_D6 : ∑ p ∈ (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 < p.2),
        D p.1 p.2 • wedgeAlt (τ p.1) (τ p.2) = 0 := by
      rw [← Finset.sum_product', Finset.univ_product_univ] at hsyz_C
      have hu : (Finset.univ : Finset (Fin s × Fin s)) =
          (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2) ∪
          ((Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2) ∪
           (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1)) := by
        ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy p.1 p.2 with h | h | h <;> tauto
      have hd1 : Disjoint (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2)
          ((Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2) ∪
           (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h1 h2
        rcases h2 with h | h <;> omega
      have hd2 : Disjoint (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2)
          (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [hu, Finset.sum_union hd1, Finset.sum_union hd2] at hsyz_C
      have hdg : ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 = p.2),
          C0 p.1 p.2 • wedgeAlt (τ p.1) (τ p.2) = 0 :=
        Finset.sum_eq_zero fun p hp => by rw [(Finset.mem_filter.mp hp).2, wedgeAlt_self_three, smul_zero]
      have hsw : ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.2 < p.1),
          C0 p.1 p.2 • wedgeAlt (τ p.1) (τ p.2) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 < p.2),
          C0 p.2 p.1 • wedgeAlt (τ p.1) (τ p.2) :=
        Finset.sum_bij (fun p _ => (p.2, p.1))
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
          (fun p _ => by
            dsimp only
            refine congrArg (C0 p.1 p.2 • ·) ?_
            have hcm := wedgeAlt_comm_eq (τ p.1) (τ p.2)
            ext v; exact congrArg (fun f : AltFormOn E 6 => f v) hcm)
      rw [hdg, zero_add, hsw, ← Finset.sum_add_distrib] at hsyz_C
      rw [← hsyz_C]; exact Finset.sum_congr rfl fun p _ => by dsimp only [D]; rw [add_smul]
    have hrew : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (contractAlt3 (τ i) v₀)) (∑ j : Fin s, D i j • τ j) =
        ∑ p ∈ (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 < p.2),
          D p.1 p.2 • (wedgeAlt (alt2ToAltForm (contractAlt3 (τ p.1) v₀)) (τ p.2) +
                       wedgeAlt (alt2ToAltForm (contractAlt3 (τ p.2) v₀)) (τ p.1)) := by
      simp_rw [wedgeAlt_sum_right, wedgeAlt_smul_right]
      rw [← Finset.sum_product', Finset.univ_product_univ]
      have hu : (Finset.univ : Finset (Fin s × Fin s)) =
          (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2) ∪
          ((Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2) ∪
           (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1)) := by
        ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy p.1 p.2 with h | h | h <;> tauto
      have hd1 : Disjoint (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2)
          ((Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2) ∪
           (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h1 h2
        rcases h2 with h | h <;> omega
      have hd2 : Disjoint (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2)
          (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      conv_lhs => rw [hu]
      rw [Finset.sum_union hd1, Finset.sum_union hd2]
      have hdg : ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 = p.2),
          D p.1 p.2 • wedgeAlt (alt2ToAltForm (contractAlt3 (τ p.1) v₀)) (τ p.2) = 0 :=
        Finset.sum_eq_zero fun p hp => by rw [(Finset.mem_filter.mp hp).2, hDdiag, zero_smul]
      have hsw : ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.2 < p.1),
          D p.1 p.2 • wedgeAlt (alt2ToAltForm (contractAlt3 (τ p.1) v₀)) (τ p.2) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 < p.2),
          D p.1 p.2 • wedgeAlt (alt2ToAltForm (contractAlt3 (τ p.2) v₀)) (τ p.1) :=
        Finset.sum_bij (fun p _ => (p.2, p.1))
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
          (fun p _ => by dsimp only; rw [hDsym p.1 p.2])
      rw [hdg, zero_add, hsw, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by rw [smul_add]
    rw [hrew]
    ext w; rw [altFormOn_sum_apply]
    have h0 := congrArg (fun f : AltFormOn E 6 => f (Fin.cons (α := fun _ => E) v₀ w)) hsyz_D6
    rw [altFormOn_sum_apply] at h0; simp only [zero_apply] at h0 ⊢
    rw [← h0]; refine Finset.sum_congr rfl fun p _ => ?_
    simp only [smul_apply, smul_eq_mul, add_apply, contractAlt3_wedge33_apply]
  have hrk_v0 : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * 3 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (contractAlt3 (τ i) v₀).bilin)) := by
    intro c hc
    have hsum : (∑ i : Fin s, c i • (contractAlt3 (τ i) v₀).bilin) = (contractAlt3 (∑ i, c i • τ i) v₀).bilin := by
      rw [contractAlt3_sum_form]; exact Finset.sum_congr rfl fun i _ => (contractAlt3_smul_form _ _ _).symm
    rw [hsum]; have := hrk c hc v₀ hv₀; omega
  obtain ⟨A, _, hA⟩ := (exterior_kform_koszul_rigidity_all_s_k (k := 3) hs (by omega)
    (fun i => contractAlt3 (τ i) v₀) hrk_v0 (fun i => ∑ j : Fin s, D i j • τ j) hsyz_D).2 (by omega)
  intro i j
  have hD0 : ∀ j' : Fin s, D i j' = 0 := by
    by_contra hne; push Not at hne
    have hDi_ne : D i ≠ 0 := fun h0 => by obtain ⟨j', hj'⟩ := hne; exact hj' (congrFun h0 j')
    let ℓ : Fin s → E →ₗ[ZMod 2] ZMod 2 := fun k => alt1ToLin (A i k)
    have hker_pos : 0 < finrank (ZMod 2) (⨅ k : Fin s, LinearMap.ker (ℓ k) : Submodule (ZMod 2) E) := by
      have := codim_iInf_ker_le ℓ; omega
    obtain ⟨w, hwne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
    have hw_ne : w.1 ≠ 0 := fun h0 => hwne (Subtype.ext h0)
    have hEq : ∑ j' : Fin s, D i j' • τ j' = ∑ k : Fin s, wedgeAlt (linToAlt1 (ℓ k)) (alt2ToAltForm (contractAlt3 (τ k) v₀)) := by
      have h := hA i; ext x; have hx := congrArg (fun f : AltFormOn E 3 => f x) h
      simp only [AlternatingMap.domDomCongr_apply, altFormOn_sum_apply] at hx ⊢
      rw [hx]; exact Finset.sum_congr rfl fun k _ => by rw [linToAlt1_alt1ToLin]; rfl
    have hrk_w := hrk (D i) hDi_ne w.1 hw_ne
    rw [hEq] at hrk_w
    have hle := finrank_range_contract_sum_wedge12_le ℓ (fun k => contractAlt3 (τ k) v₀) w.1
      (fun k => (Submodule.mem_iInf _).mp w.2 k)
    omega
  have hij : C0 i j + C0 j i = 0 := hD0 j
  calc C0 i j = (C0 i j + C0 j i) + C0 j i := by rw [add_assoc, zmod2_add_self, add_zero]
    _ = C0 j i := by rw [hij, zero_add]

/-- **FRONT B FLAGSHIP POSITIVE THEOREM — Universal All-`s` Multi-Form Cubic × Cubic Koszul Rigidity (`Λ³ ∧ Λ³ → Λ⁶`):**
On ANY finite-dimensional `𝔽₂`-space `E` and for EVERY `s ≥ 1`, if `τ : Fin s → Λ³(E)` is nonzero (`τ ≠ 0`) and satisfies the uniform
multi-form contraction-rank bound
`∀ c ≠ 0, ∀ v ≠ 0, 9 * s ^ 2 + 9 * s + 2 ≤ sympRank(ι_v (∑_i c_i τ_i))`,
then:
1. Every multi-form degree-6 syzygy `∑_{i=1}^s τ_i ∧ u_i = 0` in `Λ⁶(E)` is **100% Koszul-trivial**:
   there exists a symmetric scalar matrix `c_{ij} = c_{ji} ∈ 𝔽₂` with `u_i = ∑_j c_{ij} • τ_j`;
2. The kernel dimension is **EXACTLY** `finrank (ker (multiWedgeAlt3 τ)) = s * (s + 1) / 2`!
(Note: at `s = 1`, `cubic_wedge_cubic_koszul_rigidity_14` sharpens the threshold further from `20` to `14`.) -/
theorem multiform_cubic_wedge_cubic_koszul_rigidity {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ} (hs : 1 ≤ s)
    (τ : Fin s → AltFormOn E 3) (hτ : τ ≠ 0)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : E, v ≠ 0 →
      9 * s ^ 2 + 9 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin)) :
    (∀ u : Fin s → AltFormOn E 3, ∑ i : Fin s, wedgeAlt (τ i) (u i) = 0 →
      ∃ c : Fin s → Fin s → ZMod 2, (∀ i j, c i j = c j i) ∧ ∀ i, u i = ∑ j : Fin s, c i j • τ j) ∧
    finrank (ZMod 2) (LinearMap.ker (multiWedgeAlt3 τ)) = s * (s + 1) / 2 := by
  classical
  have : FiniteDimensional (ZMod 2) (AltFormOn E 3) := finiteDimensional_altFormOn 3
  have hex_v0 : ∃ v₀ : E, v₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hτ (funext fun i => by
      ext w; have hw : w = ![0, w 1, w 2] := by ext r; fin_cases r; exact hall (w 0); rfl; rfl
      rw [hw]; exact LinearMap.congr_fun (LinearMap.congr_fun (contractAlt3_zero_vec (τ i)) (w 1)) (w 2))
  obtain ⟨v₀, hv₀⟩ := hex_v0
  have hE_ge : 9 * s ^ 2 + 9 * s + 2 ≤ finrank (ZMod 2) E := by
    let c0 : Fin s → ZMod 2 := Pi.single ⟨0, hs⟩ (1 : ZMod 2)
    have hc : c0 ≠ 0 := fun h => by have := congrFun h ⟨0, hs⟩; simp [c0] at this
    have h1 := hrk c0 hc v₀ hv₀
    have h2 := LinearMap.finrank_range_add_finrank_ker (contractAlt3 (∑ i, c0 i • τ i) v₀).bilin
    omega
  have hτ_li : LinearIndependent (ZMod 2) τ := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    by_contra hne
    have hc_ne : c ≠ 0 := fun h0 => hne (fun i => congrFun h0 i)
    have h1 := hrk c hc_ne v₀ hv₀
    rw [hc] at h1
    have hz : (contractAlt3 (0 : AltFormOn E 3) v₀).bilin = 0 := by ext x y; rfl
    rw [hz, LinearMap.range_zero, finrank_bot] at h1; omega
  have hmain : ∀ u : Fin s → AltFormOn E 3, ∑ i : Fin s, wedgeAlt (τ i) (u i) = 0 →
      ∃ c : Fin s → Fin s → ZMod 2, (∀ i j, c i j = c j i) ∧ ∀ i, u i = ∑ j : Fin s, c i j • τ j := by
    intro u hsyz
    have hloc : ∀ v : E, v ≠ 0 → ∃ C : Fin s → Fin s → ZMod 2,
        ∀ i : Fin s, (contractAlt3 (u i) v).bilin = ∑ j : Fin s, C i j • (contractAlt3 (τ j) v).bilin := by
      intro v hv
      have hsyz5 : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (contractAlt3 (τ i) v)) (u i) +
          ∑ i : Fin s, wedgeAlt (alt2ToAltForm (contractAlt3 (u i) v)) (τ i) = 0 := by
        ext w
        have hev := congrArg (fun f : AltFormOn E 6 => f (Fin.cons (α := fun _ => E) v w)) hsyz
        rw [altFormOn_sum_apply] at hev
        simp only [zero_apply, add_apply, altFormOn_sum_apply] at hev ⊢
        rw [← Finset.sum_add_distrib, ← hev]
        exact Finset.sum_congr rfl fun i _ => contractAlt3_wedge33_apply (τ i) (u i) v w
      have hsyz_top : ∑ i : Fin s, wedgeAlt (alt2ToAltForm ((contractAlt3 (τ i) v).restrict ⊤)) ((u i).compLinearMap (⊤ : Submodule (ZMod 2) E).subtype) +
          ∑ i : Fin s, wedgeAlt (alt2ToAltForm ((contractAlt3 (u i) v).restrict ⊤)) ((τ i).compLinearMap (⊤ : Submodule (ZMod 2) E).subtype) = 0 := by
        ext x
        have hx := congrArg (fun f : AltFormOn E 5 => f ((⊤ : Submodule (ZMod 2) E).subtype ∘ x)) hsyz5
        simp only [add_apply, altFormOn_sum_apply, zero_apply] at hx ⊢
        rw [← hx]; rfl
      obtain ⟨d, hd_le, ζ', u', σ', _, hσ'_span, hσ'_li, hζ'_indep, hζ'_gen, hsyz'⟩ :=
        reduce_extra_forms_mod_omega (⊤ : Submodule (ZMod 2) E)
          (fun i => (contractAlt3 (τ i) v).restrict ⊤)
          (fun i => (contractAlt3 (u i) v).restrict ⊤)
          (fun i => (u i).compLinearMap (⊤ : Submodule (ZMod 2) E).subtype) τ hsyz_top hτ_li
      have hd0 : d = 0 := by
        by_contra hne
        have htop_cod : finrank (ZMod 2) E - finrank (ZMod 2) (⊤ : Submodule (ZMod 2) E) ≤ peelBudget s d := by
          rw [finrank_top, Nat.sub_self]; exact Nat.zero_le _
        exact multiform_peeling_contra hs τ hrk v hv d (by omega) hd_le ⊤ htop_cod ζ' u' σ'
          hσ'_span hσ'_li hζ'_indep hsyz'
      choose aC eC haeC using hζ'_gen
      refine ⟨aC, fun i => ?_⟩
      ext x y
      have hxy := LinearMap.congr_fun (LinearMap.congr_fun (haeC i) ⟨x, trivial⟩) ⟨y, trivial⟩
      have he0 : ∑ r : Fin d, eC i r • (ζ' r).bilin = 0 := by subst hd0; simp
      rw [he0, add_zero] at hxy
      simpa [Alt2FormOn.restrict, restrictBilin] using hxy
    obtain ⟨C0, hu_span⟩ := multiform_cubic_global_constancy hs τ hrk v₀ hv₀ hE_ge u hloc
    have hsyz_C : ∑ i : Fin s, ∑ j : Fin s, C0 i j • wedgeAlt (τ i) (τ j) = 0 := by
      rw [← hsyz]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [hu_span i, wedgeAlt_sum_right]; exact Finset.sum_congr rfl fun j _ => (wedgeAlt_smul_right _ _ _).symm
    exact ⟨C0, multiform_cubic_symm hs τ hrk v₀ hv₀ hE_ge C0 hsyz_C, hu_span⟩
  refine ⟨hmain, ?_⟩
  -- Compute exact finrank (ker (multiWedgeAlt3 τ)) = s * (s + 1) / 2 via linear equivalence with upper-triangular matrices!
  let Φ : ({ p : Fin s × Fin s // p.1 ≤ p.2 } → ZMod 2) →ₗ[ZMod 2] LinearMap.ker (multiWedgeAlt3 τ) :=
    { toFun := fun a =>
        ⟨fun i => ∑ j : Fin s, (if h : i ≤ j then a ⟨(i, j), h⟩ else a ⟨(j, i), le_of_not_ge h⟩) • τ j, by
          change ∑ i : Fin s, wedgeAlt (τ i) (∑ j : Fin s, (if h : i ≤ j then a ⟨(i, j), h⟩ else a ⟨(j, i), le_of_not_ge h⟩) • τ j) = 0
          let c : Fin s → Fin s → ZMod 2 := fun i j => if h : i ≤ j then a ⟨(i, j), h⟩ else a ⟨(j, i), le_of_not_ge h⟩
          have hcsym : ∀ i j, c i j = c j i := fun i j => by
            dsimp only [c]; by_cases hij : i ≤ j
            · by_cases hji : j ≤ i
              · have := le_antisymm hij hji; subst this; simp
              · simp [hij, hji]
            · simp [hij, le_of_not_ge hij]
          simp_rw [wedgeAlt_sum_right, wedgeAlt_smul_right]
          rw [← Finset.sum_product', Finset.univ_product_univ]
          have hu : (Finset.univ : Finset (Fin s × Fin s)) =
              (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2) ∪
              ((Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2) ∪
               (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1)) := by
            ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
            rcases lt_trichotomy p.1 p.2 with h | h | h <;> tauto
          have hd1 : Disjoint (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2)
              ((Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2) ∪
               (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1)) := by
            rw [Finset.disjoint_left]; intro p h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h1 h2
            rcases h2 with h | h <;> omega
          have hd2 : Disjoint (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2)
              (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1) :=
            Finset.disjoint_left.mpr fun _ h1 h2 => lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          conv_lhs => rw [hu]
          rw [Finset.sum_union hd1, Finset.sum_union hd2]
          have hdg : ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 = p.2),
              c p.1 p.2 • wedgeAlt (τ p.1) (τ p.2) = 0 :=
            Finset.sum_eq_zero fun p hp => by rw [(Finset.mem_filter.mp hp).2, wedgeAlt_self_three, smul_zero]
          have hsw : ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.2 < p.1),
              c p.1 p.2 • wedgeAlt (τ p.1) (τ p.2) =
              ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 < p.2),
              c p.1 p.2 • wedgeAlt (τ p.1) (τ p.2) :=
            Finset.sum_bij (fun p _ => (p.2, p.1))
              (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
              (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
              (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
              (fun p _ => by
                dsimp only; rw [hcsym p.1 p.2]
                refine congrArg (c p.2 p.1 • ·) ?_
                have hcm := wedgeAlt_comm_eq (τ p.1) (τ p.2)
                ext v; exact congrArg (fun f : AltFormOn E 6 => f v) hcm)
          rw [hdg, zero_add, hsw]; ext v; simp only [add_apply, zero_apply]; exact zmod2_add_self _⟩
      map_add' := fun a₁ a₂ => Subtype.ext (funext fun i => by
        change ∑ j : Fin s, (if h : i ≤ j then a₁ ⟨(i, j), h⟩ + a₂ ⟨(i, j), h⟩ else a₁ ⟨(j, i), le_of_not_ge h⟩ + a₂ ⟨(j, i), le_of_not_ge h⟩) • τ j =
          (∑ j : Fin s, (if h : i ≤ j then a₁ ⟨(i, j), h⟩ else a₁ ⟨(j, i), le_of_not_ge h⟩) • τ j) +
          (∑ j : Fin s, (if h : i ≤ j then a₂ ⟨(i, j), h⟩ else a₂ ⟨(j, i), le_of_not_ge h⟩) • τ j)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> rw [add_smul])
      map_smul' := fun r a => Subtype.ext (funext fun i => by
        change ∑ j : Fin s, (if h : i ≤ j then r * a ⟨(i, j), h⟩ else r * a ⟨(j, i), le_of_not_ge h⟩) • τ j =
          r • ∑ j : Fin s, (if h : i ≤ j then a ⟨(i, j), h⟩ else a ⟨(j, i), le_of_not_ge h⟩) • τ j
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> rw [mul_smul]) }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro a ha
    ext ⟨⟨i, j⟩, hij⟩
    have hi : ∑ j' : Fin s, (if h : i ≤ j' then a ⟨(i, j'), h⟩ else a ⟨(j', i), le_of_not_ge h⟩) • τ j' = 0 :=
      congrFun (congrArg Subtype.val ha) i
    have hcoeff := Fintype.linearIndependent_iff.mp hτ_li _ hi j
    simpa [hij] using hcoeff
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨u, hu⟩
    obtain ⟨c, hcsym, hcu⟩ := hmain u hu
    refine ⟨fun p => c p.1.1 p.1.2, Subtype.ext (funext fun i => ?_)⟩
    change ∑ j : Fin s, (if h : i ≤ j then c i j else c j i) • τ j = u i
    rw [hcu i]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rfl
    · rw [hcsym j i]
  have heq_dim := (LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).finrank_eq
  rw [← heq_dim, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Module.finrank_self,
      smul_eq_mul, mul_one, card_upper_tri]

end FrontBMultiFormRigidity

end MultiformCubicKoszul.Proofs
