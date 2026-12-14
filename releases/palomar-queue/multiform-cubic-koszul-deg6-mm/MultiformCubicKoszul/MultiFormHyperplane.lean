module

public import MultiformCubicKoszul.SingleForm14

/-!
# Front B (Part I): Exterior Hyperplane Lemmas, Zero-Cut `Λ¹ ∧ Λ³ → Λ⁴` (`2s + 2`),
  Zero-Cut `Λ² ∧ Λ³ → Λ⁵` (`6s + 2`), & Hyperplane Collapse Steps

Establishes coordinate-free exterior hyperplane characterization lemmas,
`multiform_lin_wedge_cubic_rigidity` (`2s + 2`), `multiform_quad_wedge_cubic_rigidity` (`6s + 2`,
zero rank cap on `ω_i`), and the two hyperplane-collapse elimination lemmas used for both
multi-form `Λ³ ∧ Λ³ → Λ⁶` rigidity and hybrid `(1, 3) + (2, 2)` decoupling.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiformCubicKoszul.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-! ============================================================================
    SECTION 2 (FRONT B — POSITIVE): ZERO-CUT `Λ¹ ∧ Λ³ → Λ⁴` (`2s + 2`),
    ZERO-CUT `Λ² ∧ Λ³ → Λ⁵` (`6s + 2`), MULTI-FORM `Λ³ ∧ Λ³ → Λ⁶` RIGIDITY
    AT `9 s² + 9 s + 2`, AND INFINITE MULTI-FORM GALOIS `det₃` FAMILY
    ============================================================================ -/

section FrontBMultiFormPositive

/-- Commutativity of `wedgeAlt` on any finite-dimensional `𝔽₂`-space `E`. -/
lemma wedgeAlt_comm_eq {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {p q : ℕ}
    (α : AltFormOn E p) (β : AltFormOn E q) :
    wedgeAlt α β = (wedgeAlt β α).domDomCongr (finCongr (Nat.add_comm q p)) := by
  let N := finrank (ZMod 2) E
  let e : E ≃ₗ[ZMod 2] (Fin N → ZMod 2) := (Module.finBasis (ZMod 2) E).equivFun
  let αF := α.compLinearMap e.symm.toLinearMap
  let βF := β.compLinearMap e.symm.toLinearMap
  have hF : wedgeAlt αF βF = (wedgeAlt βF αF).domDomCongr (finCongr (Nat.add_comm q p)) := by
    have hE : toExtAlg (wedgeAlt αF βF) = toExtAlg ((wedgeAlt βF αF).domDomCongr (finCongr (Nat.add_comm q p))) := by
      rw [toExtAlg_wedgeAlt, toExtAlg_domDomCongr, toExtAlg_wedgeAlt, ExtAlg.mul_comm']
    rw [← ofExtAlg_toExtAlg (wedgeAlt αF βF), hE, ofExtAlg_toExtAlg]
  ext v
  have h1 := congrArg (fun f : AltFormOn E (p + q) => f v) (wedgeAlt_compLinearMap e.toLinearMap αF βF)
  have h2 := congrArg (fun f : AltFormOn E (q + p) => f (v ∘ finCongr (Nat.add_comm q p)))
    (wedgeAlt_compLinearMap e.toLinearMap βF αF)
  have hα : αF.compLinearMap e.toLinearMap = α := by ext w; simp [αF]
  have hβ : βF.compLinearMap e.toLinearMap = β := by ext w; simp [βF]
  rw [hα, hβ] at h1 h2
  have h3 := congrArg (fun f : AltFormOn (Fin N → ZMod 2) (p + q) => f (e ∘ v)) hF
  simp only [AlternatingMap.domDomCongr_apply] at h3 ⊢
  rw [← h1, ← h2]
  simpa [Function.comp_def] using h3

/-- Associativity of `wedgeAlt` on any finite-dimensional `𝔽₂`-space `E`. -/
lemma wedgeAlt_assoc_eq {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {p q r : ℕ}
    (α : AltFormOn E p) (β : AltFormOn E q) (γ : AltFormOn E r) :
    wedgeAlt (wedgeAlt α β) γ =
      (wedgeAlt α (wedgeAlt β γ)).domDomCongr (finCongr (Nat.add_assoc p q r).symm) := by
  let N := finrank (ZMod 2) E
  let e : E ≃ₗ[ZMod 2] (Fin N → ZMod 2) := (Module.finBasis (ZMod 2) E).equivFun
  let αF := α.compLinearMap e.symm.toLinearMap
  let βF := β.compLinearMap e.symm.toLinearMap
  let γF := γ.compLinearMap e.symm.toLinearMap
  have hF : wedgeAlt (wedgeAlt αF βF) γF =
      (wedgeAlt αF (wedgeAlt βF γF)).domDomCongr (finCongr (Nat.add_assoc p q r).symm) := by
    have hE : toExtAlg (wedgeAlt (wedgeAlt αF βF) γF) =
        toExtAlg ((wedgeAlt αF (wedgeAlt βF γF)).domDomCongr (finCongr (Nat.add_assoc p q r).symm)) := by
      rw [toExtAlg_wedgeAlt, toExtAlg_wedgeAlt, toExtAlg_domDomCongr, toExtAlg_wedgeAlt, toExtAlg_wedgeAlt,
          ExtAlg.mul_assoc']
    rw [← ofExtAlg_toExtAlg (wedgeAlt (wedgeAlt αF βF) γF), hE, ofExtAlg_toExtAlg]
  ext v
  have hα : αF.compLinearMap e.toLinearMap = α := by ext w; simp [αF]
  have hβ : βF.compLinearMap e.toLinearMap = β := by ext w; simp [βF]
  have hγ : γF.compLinearMap e.toLinearMap = γ := by ext w; simp [γF]
  have hL : (wedgeAlt (wedgeAlt αF βF) γF).compLinearMap e.toLinearMap = wedgeAlt (wedgeAlt α β) γ := by
    rw [wedgeAlt_compLinearMap, wedgeAlt_compLinearMap, hα, hβ, hγ]
  have hR : (wedgeAlt αF (wedgeAlt βF γF)).compLinearMap e.toLinearMap = wedgeAlt α (wedgeAlt β γ) := by
    rw [wedgeAlt_compLinearMap, wedgeAlt_compLinearMap, hα, hβ, hγ]
  have h3 := congrArg (fun f : AltFormOn (Fin N → ZMod 2) (p + q + r) => f (e ∘ v)) hF
  simp only [AlternatingMap.domDomCongr_apply] at h3 ⊢
  rw [← hL, ← hR]
  simpa [Function.comp_def] using h3

/-- Self-wedge vanishing `α ∧ α = 0` for any alternating form of positive degree `1 ≤ p` over `𝔽₂`. -/
lemma wedgeAlt_self_eq_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {p : ℕ} (hp : 1 ≤ p) (α : AltFormOn E p) :
    wedgeAlt α α = 0 := by
  let N := finrank (ZMod 2) E
  let e : E ≃ₗ[ZMod 2] (Fin N → ZMod 2) := (Module.finBasis (ZMod 2) E).equivFun
  let αF := α.compLinearMap e.symm.toLinearMap
  have h0 : wedgeAlt αF αF = 0 := by
    have hE : toExtAlg (wedgeAlt αF αF) = 0 := by
      rw [toExtAlg_wedgeAlt]; exact ExtAlg.mul_self_of_isHomog_pos hp (toExtAlg_isHomog αF)
    rw [← ofExtAlg_toExtAlg (wedgeAlt αF αF), hE]; ext v; simp [ofExtAlg]
  ext v
  have h1 := congrArg (fun f : AltFormOn E (p + p) => f v) (wedgeAlt_compLinearMap e.toLinearMap αF αF)
  have hα : αF.compLinearMap e.toLinearMap = α := by ext w; simp [αF]
  rw [hα, h0] at h1; simpa using h1.symm

/-- Dropping slot `i : Fin (1 + m)` produces a strictly monotone embedding `Fin m → Fin (1 + m)`. -/
def finSuccAbove1 {m : ℕ} (i : Fin (1 + m)) (j : Fin m) : Fin (1 + m) :=
  finCongr (Nat.add_comm m 1) ((finCongr (Nat.add_comm 1 m) i).succAbove j)

private lemma finSuccAbove1_strictMono {m : ℕ} (i : Fin (1 + m)) :
    StrictMono (finSuccAbove1 i) := fun a b hab => by
  change ((finCongr (Nat.add_comm 1 m) i).succAbove a).1 < ((finCongr (Nat.add_comm 1 m) i).succAbove b).1
  exact (finCongr (Nat.add_comm 1 m) i).succAbove_lt_succAbove_iff.mpr hab

private lemma finSuccAbove1_ne {m : ℕ} (i : Fin (1 + m)) (j : Fin m) :
    finSuccAbove1 i j ≠ i := fun h => by
  have h1 : (finCongr (Nat.add_comm 1 m) i).succAbove j = finCongr (Nat.add_comm 1 m) i := by
    apply (finCongr (Nat.add_comm m 1)).injective
    simpa [finSuccAbove1] using h
  exact Fin.succAbove_ne _ j h1

private lemma finSuccAbove1_injective {m : ℕ} (i : Fin (1 + m)) :
    Function.Injective (finSuccAbove1 i) :=
  (finSuccAbove1_strictMono i).injective

private lemma finSuccAbove1_zero {m : ℕ} (j : Fin m) :
    finSuccAbove1 (0 : Fin (1 + m)) j = finCongr (Nat.add_comm m 1) j.succ := by
  have h0 : finCongr (Nat.add_comm 1 m) (0 : Fin (1 + m)) = (0 : Fin (m + 1)) := Fin.ext rfl
  simp [finSuccAbove1, h0]

/-- Explicit evaluation of `wedgeAlt (linToAlt1 ℓ) α v` for any 1-form `ℓ` and `m`-form `α`. -/
lemma wedgeAlt_linToAlt1_apply {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {m : ℕ}
    (ℓ : E →ₗ[ZMod 2] ZMod 2) (α : AltFormOn E m) (v : Fin (1 + m) → E) :
    wedgeAlt (linToAlt1 ℓ) α v = ∑ i : Fin (1 + m), ℓ (v i) * α (v ∘ finSuccAbove1 i) := by
  rw [wedgeAlt_apply]
  let P1 := (Finset.univ : Finset (Fin (1 + m))).powersetCard 1
  have hL : (∑ S ∈ P1.attach,
      (linToAlt1 ℓ) (fun a => v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 a)) *
      α (fun b => v (S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 1) (q := m)
        (Finset.mem_powersetCard.mp S.2).2) b))) =
      ∑ S ∈ P1, if h : S.card = 1 then
        ℓ (v (S.orderEmbOfFin h 0)) *
        α (fun b => v (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 1) (q := m) h) b))
      else 0 := by
    conv_rhs => rw [← Finset.sum_attach]
    exact Finset.sum_congr rfl fun S _ => by simp only [(Finset.mem_powersetCard.mp S.2).2, ↓reduceDIte]; rfl
  rw [hL]
  symm
  refine Finset.sum_bij (fun i _ => ({i} : Finset (Fin (1 + m))))
    (fun i _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton i⟩)
    (fun i₁ _ i₂ _ h => Finset.singleton_injective h)
    (fun S hS => by
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
      exact ⟨i, Finset.mem_univ _, rfl⟩)
    (fun i _ => by
      have hc1 : ({i} : Finset (Fin (1 + m))).card = 1 := Finset.card_singleton i
      simp only [hc1, ↓reduceDIte]
      have h0 : ({i} : Finset (Fin (1 + m))).orderEmbOfFin hc1 0 = i := by
        have hmem := ({i} : Finset (Fin (1 + m))).orderEmbOfFin_mem hc1 0
        exact Finset.mem_singleton.mp hmem
      rw [h0]; congr 1
      refine congrArg α (funext fun b => congrArg v ?_)
      have hmem : ∀ r : Fin m, finSuccAbove1 i r ∈ ({i} : Finset (Fin (1 + m)))ᶜ := fun r => by
        simp only [Finset.mem_compl, Finset.mem_singleton]
        exact finSuccAbove1_ne i r
      exact (orderEmbOfFin_eq_of_strictMono' (card_compl_of_card_eq (p := 1) (q := m) hc1)
        (finSuccAbove1 i) (finSuccAbove1_strictMono i) hmem b).symm)

/-- **1-Form Cancellation Lemma:** If `p ≠ 0` and `p ∧ Γ = 0`, then `Γ` vanishes on `ker p`. -/
lemma restrict_ker_zero_of_wedge1_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {m : ℕ}
    (p : E →ₗ[ZMod 2] ZMod 2) (hp : p ≠ 0) (Γ : AltFormOn E m)
    (h0 : wedgeAlt (linToAlt1 p) Γ = 0) :
    Γ.compLinearMap (LinearMap.ker p).subtype = 0 := by
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : E, p e₀ = 1 := by
    by_contra hall; push Not at hall
    exact hp (LinearMap.ext fun x => (zmod2_eq_zero_or_one (p x)).elim id fun h => absurd h (hall x))
  ext y
  have h1 := congrArg (fun f : AltFormOn E (1 + m) =>
    f (Fin.cons (α := fun _ => E) e₀ (fun j : Fin m => (y j).1) ∘ finCongr (Nat.add_comm 1 m))) h0
  rw [wedgeAlt_linToAlt1_apply] at h1
  simp only [zero_apply] at h1
  have hterm : ∀ i : Fin (1 + m), i ≠ 0 →
      p ((Fin.cons (α := fun _ => E) e₀ (fun j : Fin m => (y j).1) ∘ finCongr (Nat.add_comm 1 m)) i) *
      Γ ((Fin.cons (α := fun _ => E) e₀ (fun j : Fin m => (y j).1) ∘ finCongr (Nat.add_comm 1 m)) ∘
        finSuccAbove1 i) = 0 := fun i hi => by
    have hval : (finCongr (Nat.add_comm 1 m) i).1 ≠ 0 := fun h => hi (Fin.ext h)
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero (show finCongr (Nat.add_comm 1 m) i ≠ 0 from fun h => hval (congrArg Fin.val h))
    simp only [Function.comp_apply, ← hj, Fin.cons_succ]
    have hy0 : p (y j).1 = 0 := (y j).2
    rw [hy0, zero_mul]
  rw [Finset.sum_eq_single (0 : Fin (1 + m)) (fun i _ hne => hterm i hne) (fun h => absurd (Finset.mem_univ _) h)] at h1
  have h0eq : (finCongr (Nat.add_comm 1 m) (0 : Fin (1 + m))) = 0 := Fin.ext rfl
  have harg : ((Fin.cons (α := fun _ => E) e₀ (fun j : Fin m => (y j).1) ∘ finCongr (Nat.add_comm 1 m)) ∘
      finSuccAbove1 (0 : Fin (1 + m))) = fun j : Fin m => (y j).1 := by
    funext j
    simp only [Function.comp_apply, finSuccAbove1_zero]
    have hidx : finCongr (Nat.add_comm 1 m) (finCongr (Nat.add_comm m 1) j.succ) = j.succ := Fin.ext rfl
    rw [hidx, Fin.cons_succ]
  simp only [Function.comp_apply, h0eq, Fin.cons_zero, he₀, one_mul] at h1
  rw [harg] at h1
  exact h1

/-- **Multi-1-Form Extraction Lemma:** If `q₁, …, q_k` are linearly independent 1-forms and
`∑_b q_b ∧ Γ_b = 0`, then EVERY `Γ_b` vanishes on `⋂_c ker q_c`. -/
lemma restrict_iInf_ker_zero_of_sum_wedge1_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {k m : ℕ}
    (q : Fin k → E →ₗ[ZMod 2] ZMod 2) (hqli : LinearIndependent (ZMod 2) q)
    (Γ : Fin k → AltFormOn E m)
    (h0 : ∑ b : Fin k, wedgeAlt (linToAlt1 (q b)) (Γ b) = 0) (b₀ : Fin k) :
    (Γ b₀).compLinearMap (⨅ b : Fin k, LinearMap.ker (q b)).subtype = 0 := by
  let φ : E →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun x b => q b x
      map_add' := fun x y => funext fun b => map_add (q b) x y
      map_smul' := fun c x => funext fun b => map_smul (q b) c x }
  have hsurj : Function.Surjective φ := by
    have hrg_top : LinearMap.range φ = ⊤ := by
      by_contra hne
      have hlt : finrank (ZMod 2) (LinearMap.range φ) < k := by
        have hle := Submodule.finrank_le (LinearMap.range φ); rw [Module.finrank_fin_fun] at hle
        exact lt_of_le_of_ne hle fun heq => hne (Submodule.eq_top_of_finrank_eq (by rwa [Module.finrank_fin_fun]))
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range φ)
      have hC_pos : 0 < finrank (ZMod 2) C := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range φ) C
        rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun] at hsup
        omega
      obtain ⟨vC, hvC⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hC_pos
      let eC := (Module.finBasis (ZMod 2) C).equivFun
      have hvC_ne : ∃ i, eC vC i ≠ 0 := by
        by_contra h; push Not at h
        exact hvC (eC.injective (by ext i; rw [h i, map_zero]; rfl))
      obtain ⟨i₀, hi₀⟩ := hvC_ne
      let proj : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        (LinearMap.proj i₀).comp (eC.toLinearMap.comp (Submodule.projectionOnto C (LinearMap.range φ) hC.symm))
      let c : Fin k → ZMod 2 := fun b => proj (Pi.single b 1)
      have hc_ne : c ≠ 0 := fun hc0 => hi₀ (by
        have hpv : proj vC.1 = eC vC i₀ := by
          simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply]
          exact congrFun (congrArg eC (Submodule.projectionOnto_apply_left hC.symm vC)) i₀
        have hdec : vC.1 = ∑ b : Fin k, vC.1 b • Pi.single b (1 : ZMod 2) := by
          ext b; simp [Pi.single_apply]
        have h0 : proj vC.1 = 0 := by
          rw [hdec, map_sum]; refine Finset.sum_eq_zero fun b _ => ?_
          rw [map_smul]; change vC.1 b * c b = 0
          rw [show c b = 0 from congrFun hc0 b, mul_zero]
        rw [hpv] at h0; exact h0)
      have hdep : ∑ b : Fin k, c b • q b = 0 := LinearMap.ext fun x => by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
        have hdec : φ x = ∑ b : Fin k, q b x • Pi.single b (1 : ZMod 2) := by
          ext b; simp [φ, Pi.single_apply]
        have h0 : proj (φ x) = 0 := by
          simp only [proj, LinearMap.comp_apply]
          have hker := Submodule.projectionOnto_apply_right hC.symm ⟨φ x, ⟨x, rfl⟩⟩
          rw [hker, map_zero, map_zero]
        rw [hdec, map_sum] at h0
        simpa [c, mul_comm] using h0
      exact hc_ne (funext fun b => Fintype.linearIndependent_iff.mp hqli c hdep b)
    intro y; exact LinearMap.mem_range.mp (hrg_top ▸ Submodule.mem_top)
  obtain ⟨e₀, he₀⟩ := hsurj (Pi.single b₀ 1)
  have hqb : ∀ b : Fin k, q b e₀ = if b = b₀ then 1 else 0 := fun b => by
    have := congrFun he₀ b; simpa [φ, Pi.single_apply] using this
  ext y
  have h1 := congrArg (fun f : AltFormOn E (1 + m) =>
    f (Fin.cons (α := fun _ => E) e₀ (fun j : Fin m => (y j).1) ∘ finCongr (Nat.add_comm 1 m))) h0
  rw [altFormOn_sum_apply] at h1
  simp only [zero_apply] at h1
  have hterm_b : ∀ b : Fin k,
      wedgeAlt (linToAlt1 (q b)) (Γ b)
        (Fin.cons (α := fun _ => E) e₀ (fun j : Fin m => (y j).1) ∘ finCongr (Nat.add_comm 1 m)) =
      if b = b₀ then Γ b₀ (fun j : Fin m => (y j).1) else 0 := fun b => by
    rw [wedgeAlt_linToAlt1_apply]
    have hother : ∀ i : Fin (1 + m), i ≠ 0 →
        q b ((Fin.cons (α := fun _ => E) e₀ (fun j : Fin m => (y j).1) ∘ finCongr (Nat.add_comm 1 m)) i) *
        Γ b ((Fin.cons (α := fun _ => E) e₀ (fun j : Fin m => (y j).1) ∘ finCongr (Nat.add_comm 1 m)) ∘
          finSuccAbove1 i) = 0 := fun i hi => by
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero (show finCongr (Nat.add_comm 1 m) i ≠ 0 from
        fun h => hi (Fin.ext (by simpa [finCongr] using congrArg Fin.val h)))
      simp only [Function.comp_apply, ← hj, Fin.cons_succ]
      have hy0 : q b (y j).1 = 0 := (Submodule.mem_iInf _).mp (y j).2 b
      rw [hy0, zero_mul]
    rw [Finset.sum_eq_single (0 : Fin (1 + m)) (fun i _ hne => hother i hne) (fun h => absurd (Finset.mem_univ _) h)]
    have h0eq : (finCongr (Nat.add_comm 1 m) (0 : Fin (1 + m))) = 0 := Fin.ext rfl
    have harg : ((Fin.cons (α := fun _ => E) e₀ (fun j : Fin m => (y j).1) ∘ finCongr (Nat.add_comm 1 m)) ∘
        finSuccAbove1 (0 : Fin (1 + m))) = fun j : Fin m => (y j).1 := by
      funext j; simp only [Function.comp_apply, finSuccAbove1_zero]
      have hidx : finCongr (Nat.add_comm 1 m) (finCongr (Nat.add_comm m 1) j.succ) = j.succ := Fin.ext rfl
      rw [hidx, Fin.cons_succ]
    simp only [Function.comp_apply, h0eq, Fin.cons_zero, hqb b]
    rw [harg]; split_ifs with hbb <;> simp [hbb]
  simp_rw [hterm_b] at h1
  simpa using h1

/-- **1-Form Divisibility Lemma:** If `p ≠ 0` and `α ∈ Λ^{1+m}(E)` vanishes on `ker p`,
then `∃ β ∈ Λ^m(E), α = p ∧ β` (via `β = ι_{e₀} α` for any `e₀` with `p e₀ = 1`). -/
lemma exists_wedge1_of_restrict_ker_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {m : ℕ}
    (p : E →ₗ[ZMod 2] ZMod 2) (hp : p ≠ 0) (α : AltFormOn E (1 + m))
    (h0 : α.compLinearMap (LinearMap.ker p).subtype = 0) :
    ∃ β : AltFormOn E m, α = wedgeAlt (linToAlt1 p) β := by
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : E, p e₀ = 1 := by
    by_contra hall; push Not at hall
    exact hp (LinearMap.ext fun x => (zmod2_eq_zero_or_one (p x)).elim id fun h => absurd h (hall x))
  let toCons : (Fin m → E) → Fin (1 + m) → E := fun v =>
    Fin.cons (α := fun _ => E) e₀ v ∘ finCongr (Nat.add_comm 1 m)
  have hcons_upd : ∀ [DecidableEq (Fin m)] (v : Fin m → E) (i : Fin m) (z : E),
      Function.update (toCons v) (finCongr (Nat.add_comm m 1) i.succ) z =
      toCons (Function.update v i z) := fun v i z => funext fun r => by
    dsimp only [toCons, Function.comp_apply]
    by_cases hr : r = finCongr (Nat.add_comm m 1) i.succ
    · subst hr; simp [Function.update]
    · rw [Function.update_of_ne hr]
      match r0 : finCongr (Nat.add_comm 1 m) r with
      | ⟨0, _⟩ => dsimp only [Function.comp_apply]; rw [r0]; rfl
      | ⟨j + 1, hj⟩ =>
        have hji : (⟨j, by omega⟩ : Fin m) ≠ i := fun h => hr (Fin.ext (by
          have h1 := congrArg Fin.val r0
          have h2 := congrArg Fin.val h
          simp [finCongr] at h1 h2 ⊢; omega))
        have hr0_eq : (⟨j + 1, hj⟩ : Fin (m + 1)) = (⟨j, by omega⟩ : Fin m).succ := rfl
        dsimp only [Function.comp_apply]; rw [r0, hr0_eq, Fin.cons_succ, Fin.cons_succ, Function.update_of_ne hji]
  let β : AltFormOn E m :=
    { toFun := fun v => α (toCons v)
      map_update_add' := fun v i x y => by
        have hupd := α.map_update_add (toCons v) (finCongr (Nat.add_comm m 1) i.succ) x y
        rw [hcons_upd v i (x + y), hcons_upd v i x, hcons_upd v i y] at hupd; exact hupd
      map_update_smul' := fun v i c x => by
        have hupd := α.map_update_smul (toCons v) (finCongr (Nat.add_comm m 1) i.succ) c x
        rw [hcons_upd v i (c • x), hcons_upd v i x] at hupd; exact hupd
      map_eq_zero_of_eq' := fun v {i j} hij hne =>
        α.map_eq_zero_of_eq (toCons v) (i := finCongr (Nat.add_comm m 1) i.succ)
          (j := finCongr (Nat.add_comm m 1) j.succ)
          (by simp [toCons, hij]) (fun h => hne (Fin.succ_injective _ ((finCongr _).injective h))) }
  refine ⟨β, ?_⟩
  ext x
  rw [wedgeAlt_linToAlt1_apply]
  let y : Fin (1 + m) → E := fun j => x j + p (x j) • e₀
  have hy_ker : ∀ j, y j ∈ LinearMap.ker p := fun j => by
    change p (x j + p (x j) • e₀) = 0
    rw [map_add, map_smul, he₀, smul_eq_mul, mul_one, zmod2_add_self]
  have hx_eq : x = fun j => p (x j) • e₀ + y j := funext fun j => by
    dsimp only [y]; rw [add_comm (x j), ← add_assoc, mod2_add_self, zero_add]
  conv_lhs => rw [hx_eq]
  rw [show (α (fun j => p (x j) • e₀ + y j)) = α.toMultilinearMap ((fun j => p (x j) • e₀) + y) from rfl,
      MultilinearMap.map_add_univ]
  have hpiece : ∀ S : Finset (Fin (1 + m)),
      S.piecewise (fun j => p (x j) • e₀) y = fun j => if j ∈ S then p (x j) • e₀ else y j := fun S => by
    ext j; by_cases hj : j ∈ S <;> simp [Finset.piecewise, hj]
  simp_rw [hpiece]
  have hcard_ne1 : ∀ S : Finset (Fin (1 + m)), S.card ≠ 1 →
      α.toMultilinearMap (fun j => if j ∈ S then p (x j) • e₀ else y j) = 0 := fun S hSc => by
    by_cases h0S : S = ∅
    · subst h0S
      have harg : (fun j : Fin (1 + m) => if j ∈ (∅ : Finset (Fin (1 + m))) then p (x j) • e₀ else y j) =
          fun j => (⟨y j, hy_ker j⟩ : LinearMap.ker p).1 := by ext j; simp
      rw [harg]; exact congrArg (fun f : AltFormOn (LinearMap.ker p) (1 + m) => f fun j => ⟨y j, hy_ker j⟩) h0
    · have hge2 : 1 < S.card := by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0S); omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hge2
      let f := fun r : Fin (1 + m) => if r ∈ S then p (x r) • e₀ else y r
      have hf1 := α.map_update_smul f i (p (x i)) e₀
      have hfi : Function.update f i (p (x i) • e₀) = f := by
        ext r; by_cases hr : r = i; · subst hr; simp [f, hi]
        · simp [Function.update_of_ne hr]
      rw [hfi] at hf1
      let g := Function.update f i e₀
      have hf2 := α.map_update_smul g j (p (x j)) e₀
      have hgj : Function.update g j (p (x j) • e₀) = g := by
        ext r; by_cases hr : r = j; · subst hr; simp [g, f, hj, Function.update_of_ne hij.symm]
        · simp [Function.update_of_ne hr]
      rw [hgj] at hf2
      have hzero : α (Function.update g j e₀) = 0 :=
        α.map_eq_zero_of_eq (Function.update g j e₀) (i := i) (j := j)
          (by simp [g, Function.update_of_ne hij]) hij
      change α f = 0; rw [hf1, hf2, hzero, smul_zero, smul_zero]
  rw [show (∑ S : Finset (Fin (1 + m)), α.toMultilinearMap (fun j => if j ∈ S then p (x j) • e₀ else y j)) =
      ∑ S ∈ (Finset.univ : Finset (Fin (1 + m))).powersetCard 1,
        α.toMultilinearMap (fun j => if j ∈ S then p (x j) • e₀ else y j) by
        symm; exact Finset.sum_subset (Finset.subset_univ _) fun S _ hS =>
          hcard_ne1 S (fun hc => hS (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩))]
  symm
  refine Finset.sum_bij (fun i _ => ({i} : Finset (Fin (1 + m))))
    (fun i _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton i⟩)
    (fun i₁ _ i₂ _ h => Finset.singleton_injective h)
    (fun S hS => by
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
      exact ⟨i, Finset.mem_univ _, rfl⟩)
    (fun i _ => by
      have hf_eq : (fun j : Fin (1 + m) => if j ∈ ({i} : Finset (Fin (1 + m))) then p (x j) • e₀ else y j) =
          Function.update y i (p (x i) • e₀) := by ext j; by_cases hj : j = i <;> simp [hj]
      change p (x i) * α (toCons (x ∘ finSuccAbove1 i)) =
        α (fun j => if j ∈ ({i} : Finset (Fin (1 + m))) then p (x j) • e₀ else y j)
      rw [hf_eq, α.map_update_smul, smul_eq_mul]; congr 1
      have hxy : α (toCons (x ∘ finSuccAbove1 i)) = α (toCons (y ∘ finSuccAbove1 i)) := by
        have hstep : ∀ (k : ℕ) (hk : k ≤ m) (u v : Fin m → E),
            (∀ r : Fin m, r.1 < k → u r = v r + p (x (finSuccAbove1 i r)) • e₀) →
            (∀ r : Fin m, k ≤ r.1 → u r = v r) →
            α (toCons u) = α (toCons v) := by
          intro k; induction k with
          | zero => intro _ u v _ hge; exact congrArg α (congrArg toCons (funext fun r => hge r (Nat.zero_le _)))
          | succ k ih =>
            intro hk u v hlt hge
            let r₀ : Fin m := ⟨k, by omega⟩
            let u' : Fin m → E := Function.update u r₀ (v r₀)
            have h1 : α (toCons u) = α (toCons u') := by
              have hu_eq : u = Function.update u' r₀ (v r₀ + p (x (finSuccAbove1 i r₀)) • e₀) := by
                ext r; by_cases hr : r = r₀
                · subst hr; simp [u', hlt r₀ (Nat.lt_succ_self k)]
                · simp [u', Function.update_of_ne hr]
              have hupd := α.map_update_add (toCons u') (finCongr (Nat.add_comm m 1) r₀.succ)
                (v r₀) (p (x (finSuccAbove1 i r₀)) • e₀)
              rw [hcons_upd, hcons_upd, hcons_upd] at hupd
              have h0_smul : α (toCons (Function.update u' r₀ (p (x (finSuccAbove1 i r₀)) • e₀))) = 0 := by
                have hsm := α.map_update_smul (toCons u') (finCongr (Nat.add_comm m 1) r₀.succ)
                  (p (x (finSuccAbove1 i r₀))) e₀
                rw [hcons_upd, hcons_upd] at hsm; rw [hsm]
                have heq0 : α (toCons (Function.update u' r₀ e₀)) = 0 :=
                  α.map_eq_zero_of_eq (toCons (Function.update u' r₀ e₀))
                    (i := 0) (j := finCongr (Nat.add_comm m 1) r₀.succ)
                    (by
                      have h0' : finCongr (Nat.add_comm 1 m) (0 : Fin (1 + m)) = 0 := Fin.ext rfl
                      simp [toCons, h0'])
                    (by intro h; have := congrArg Fin.val h; simp [finCongr] at this)
                rw [heq0, smul_zero]
              have hu'_self : Function.update u' r₀ (v r₀) = u' := by ext r; by_cases hr : r = r₀ <;> simp [u', hr]
              rw [← hu_eq, hu'_self, h0_smul, add_zero] at hupd; exact hupd
            rw [h1]
            exact ih (by omega) u' v
              (fun r hr => by
                have hne : r ≠ r₀ := fun h => by subst h; dsimp [r₀] at hr; omega
                dsimp only [u']; rw [Function.update_of_ne hne]; exact hlt r (by omega))
              (fun r hr => by
                by_cases hrr : r = r₀
                · subst hrr; simp [u']
                · have hne : r.1 ≠ k := fun h => hrr (Fin.ext h)
                  dsimp only [u']; rw [Function.update_of_ne hrr]; exact hge r (by omega))
        exact hstep m (le_refl m) (x ∘ finSuccAbove1 i) (y ∘ finSuccAbove1 i)
          (fun r _ => by dsimp only [Function.comp_apply, y]; rw [add_assoc, mod2_add_self, add_zero])
          (fun r hr => absurd r.isLt (not_lt.mpr hr))
      rw [hxy]
      let σ : Equiv.Perm (Fin (1 + m)) :=
        (Equiv.ofBijective (fun r : Fin (1 + m) =>
          Fin.cases (motive := fun _ => Fin (1 + m)) i (fun j => finSuccAbove1 i j)
            (finCongr (Nat.add_comm 1 m) r))
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ h => by
            obtain ⟨s₁, hs₁⟩ : ∃ s₁ : Fin (m + 1), s₁ = finCongr (Nat.add_comm 1 m) r₁ := ⟨_, rfl⟩
            obtain ⟨s₂, hs₂⟩ : ∃ s₂ : Fin (m + 1), s₂ = finCongr (Nat.add_comm 1 m) r₂ := ⟨_, rfl⟩
            dsimp only at h; rw [← hs₁, ← hs₂] at h
            have hs_eq : s₁ = s₂ := by
              revert h
              refine Fin.cases ?_ (fun j₁ => ?_) s₁ <;> refine Fin.cases ?_ (fun j₂ => ?_) s₂ <;> intro h
              · rfl
              · exfalso; simp only [Fin.cases_zero, Fin.cases_succ] at h; exact (finSuccAbove1_ne i j₂) h.symm
              · exfalso; simp only [Fin.cases_zero, Fin.cases_succ] at h; exact (finSuccAbove1_ne i j₁) h
              · simp only [Fin.cases_succ] at h
                exact congrArg Fin.succ (finSuccAbove1_injective i h)
            exact (finCongr (Nat.add_comm 1 m)).injective (hs₁.symm.trans (hs_eq.trans hs₂)), rfl⟩))
      have hperm : toCons (y ∘ finSuccAbove1 i) = (Function.update y i e₀) ∘ σ := by
        funext r
        obtain ⟨s, hs⟩ : ∃ s : Fin (m + 1), s = finCongr (Nat.add_comm 1 m) r := ⟨_, rfl⟩
        dsimp only [toCons, Function.comp_apply, σ, Equiv.ofBijective_apply]
        rw [← hs]; refine Fin.cases (by simp) (fun j => ?_) s
        simp [Function.update_of_ne (finSuccAbove1_ne i j)]
      rw [hperm, alternatingMap_perm_zmod2])

/-- **Multi-1-Form Divisibility Lemma:** If `α ∈ Λ^{1+m}(E)` vanishes on `⋂_{b : Fin k} ker (q b)`,
then `α = ∑ b : Fin k, q b ∧ γ b` for some `γ : Fin k → AltFormOn E m`. -/
lemma exists_sum_wedge1_of_restrict_iInf_ker_zero {m : ℕ} :
    ∀ (k : ℕ) {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
      (q : Fin k → E →ₗ[ZMod 2] ZMod 2) (α : AltFormOn E (1 + m)),
      α.compLinearMap (⨅ b : Fin k, LinearMap.ker (q b)).subtype = 0 →
      ∃ γ : Fin k → AltFormOn E m, α = ∑ b : Fin k, wedgeAlt (linToAlt1 (q b)) (γ b) := by
  intro k; induction k with
  | zero =>
    intro E _ _ _ q α h0
    have htop : (⨅ b : Fin 0, LinearMap.ker (q b)) = ⊤ := by ext x; simp
    refine ⟨Fin.elim0, ?_⟩; ext x
    have h1 := congrArg (fun f : AltFormOn (⨅ b : Fin 0, LinearMap.ker (q b) : Submodule (ZMod 2) E) (1 + m) =>
      f fun i => ⟨x i, htop ▸ Submodule.mem_top⟩) h0
    simpa using h1
  | succ k ih =>
    intro E _ _ _ q α h0
    by_cases hq0 : q 0 = 0
    · have hker_eq : (⨅ b : Fin (k + 1), LinearMap.ker (q b)) = ⨅ b : Fin k, LinearMap.ker (q b.succ) := by
        ext x; simp only [Submodule.mem_iInf, Fin.forall_fin_succ, hq0, LinearMap.ker_zero, Submodule.mem_top, true_and]
      obtain ⟨γ', hγ'⟩ := ih (fun b => q b.succ) α (by
        ext y; exact congrArg (fun f : AltFormOn (⨅ b : Fin (k + 1), LinearMap.ker (q b) : Submodule (ZMod 2) E) (1 + m) =>
          f fun i => ⟨(y i).1, hker_eq.symm ▸ (y i).2⟩) h0)
      refine ⟨Fin.cons 0 γ', ?_⟩
      rw [Fin.sum_univ_succ, hq0]; simp only [Fin.cons_zero, Fin.cons_succ]
      have hz : linToAlt1 (0 : E →ₗ[ZMod 2] ZMod 2) = 0 := by ext v; rfl
      rw [hz, show wedgeAlt (0 : AltFormOn E 1) (0 : AltFormOn E m) = 0 from by
        ext v; rw [wedgeAlt_apply]; exact Finset.sum_eq_zero fun _ _ => by simp, zero_add]
      exact hγ'
    · let H := LinearMap.ker (q 0)
      let qH : Fin k → H →ₗ[ZMod 2] ZMod 2 := fun b => (q b.succ).comp H.subtype
      have hH_van : (α.compLinearMap H.subtype).compLinearMap (⨅ b : Fin k, LinearMap.ker (qH b)).subtype = 0 := by
        ext y
        have hmem : ∀ i, (y i).1.1 ∈ ⨅ b : Fin (k + 1), LinearMap.ker (q b) := fun i => by
          rw [Submodule.mem_iInf]; refine Fin.cases (y i).1.2 fun b => (Submodule.mem_iInf _).mp (y i).2 b
        exact congrArg (fun f : AltFormOn (⨅ b : Fin (k + 1), LinearMap.ker (q b) : Submodule (ZMod 2) E) (1 + m) =>
          f fun i => ⟨(y i).1.1, hmem i⟩) h0
      obtain ⟨γH, hγH⟩ := ih qH (α.compLinearMap H.subtype) hH_van
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl H
      let projH : E →ₗ[ZMod 2] H := Submodule.projectionOnto H C hC
      let γTail : Fin k → AltFormOn E m := fun b => (γH b).compLinearMap projH
      have hdiff_H : (α + ∑ b : Fin k, wedgeAlt (linToAlt1 (q b.succ)) (γTail b)).compLinearMap H.subtype = 0 := by
        ext y
        simp only [AlternatingMap.compLinearMap_apply, add_apply, altFormOn_sum_apply,
          zero_apply]
        have hαH := congrArg (fun f : AltFormOn H (1 + m) => f y) hγH
        simp only [AlternatingMap.compLinearMap_apply, altFormOn_sum_apply] at hαH
        have hsum_eq : (∑ b : Fin k, wedgeAlt (linToAlt1 (q b.succ)) (γTail b) (H.subtype ∘ y)) =
            ∑ b : Fin k, wedgeAlt (linToAlt1 (qH b)) (γH b) y := by
          refine Finset.sum_congr rfl fun b _ => ?_
          have hw := congrArg (fun f : AltFormOn H (1 + m) => f y)
            (wedgeAlt_compLinearMap H.subtype (linToAlt1 (q b.succ)) (γTail b))
          have h1 : (linToAlt1 (q b.succ)).compLinearMap H.subtype = linToAlt1 (qH b) := by ext v; rfl
          have h2 : (γTail b).compLinearMap H.subtype = γH b := by
            ext v; change γH b (fun i => projH (H.subtype (v i))) = γH b v
            congr 1; funext i; exact Submodule.projectionOnto_apply_left hC (v i)
          rw [h1, h2] at hw; exact hw
        change α (H.subtype ∘ y) + ∑ b : Fin k, wedgeAlt (linToAlt1 (q b.succ)) (γTail b) (H.subtype ∘ y) = 0
        have hαH' : α (H.subtype ∘ y) = ∑ b : Fin k, wedgeAlt (linToAlt1 (qH b)) (γH b) y := hαH
        rw [hsum_eq, hαH', zmod2_add_self]
      obtain ⟨γ0, hγ0⟩ := exists_wedge1_of_restrict_ker_zero (q 0) hq0 _ hdiff_H
      refine ⟨Fin.cons γ0 γTail, ?_⟩
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      ext v
      have hv := congrArg (fun f : AltFormOn E (1 + m) => f v) hγ0
      simp only [add_apply] at hv ⊢
      calc α v = (α v + (∑ b : Fin k, wedgeAlt (linToAlt1 (q b.succ)) (γTail b)) v) +
            (∑ b : Fin k, wedgeAlt (linToAlt1 (q b.succ)) (γTail b)) v := by
              rw [add_assoc, zmod2_add_self, add_zero]
        _ = _ := by rw [hv]

/-- Helper: contracting `(ℓ ∧ τ)` at `v ∈ ker ℓ` yields `(ι_v τ) ∧ ℓ`. -/
lemma wedgeAlt_alt1_alt3_cons_of_ker {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    (ℓ : E →ₗ[ZMod 2] ZMod 2) (τ : AltFormOn E 3) (v : E) (hv : ℓ v = 0) (x : Fin 3 → E) :
    wedgeAlt (linToAlt1 ℓ) τ (Fin.cons (α := fun _ => E) v x) =
      wedgeAlt (alt2ToAltForm (contractAlt3 τ v)) (linToAlt1 ℓ) x := by
  have hcomm := congrArg (fun f : AltFormOn E 3 => f x)
    (wedgeAlt_comm_eq (alt2ToAltForm (contractAlt3 τ v)) (linToAlt1 ℓ))
  simp only [AlternatingMap.domDomCongr_apply] at hcomm
  rw [hcomm, wedgeAlt_linToAlt1_apply, wedgeAlt_linToAlt1_apply, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, hv, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.cons_succ]
  have harg : (Fin.cons (α := fun _ => E) v x ∘ finSuccAbove1 i.succ) =
      ![v, x (finSuccAbove1 i 0), x (finSuccAbove1 i 1)] := by
    funext r; fin_cases r <;> fin_cases i <;> rfl
  have harg2 : ((x ∘ finCongr (Nat.add_comm 1 2)) ∘ finSuccAbove1 i) =
      ![x (finSuccAbove1 i 0), x (finSuccAbove1 i 1)] := by
    funext r; fin_cases r <;> fin_cases i <;> rfl
  have hℓ : ℓ ((x ∘ finCongr (Nat.add_comm 1 2)) i) = ℓ (x i) := rfl
  rw [harg, harg2, hℓ]; rfl

/-- **FRONT B ENGINE 1 — Zero-Cut `Λ¹ ∧ Λ³ → Λ⁴` Multi-Form Rigidity (`2s + 2`):**
If `τ₁, …, τ_s ∈ Λ³(E)` have uniform contraction rank `≥ 2s + 2` across every nonzero
combination and every nonzero vector, then `∑_i ℓ_i ∧ τ_i = 0` in `Λ⁴(E)` forces `∀ i, ℓ_i = 0`! -/
theorem multiform_lin_wedge_cubic_rigidity {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ} (hs : 1 ≤ s)
    (τ : Fin s → AltFormOn E 3)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : E, v ≠ 0 →
      2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin))
    (ℓ : Fin s → E →ₗ[ZMod 2] ZMod 2)
    (hsyz : ∑ i : Fin s, wedgeAlt (linToAlt1 (ℓ i)) (τ i) = 0) :
    ∀ i : Fin s, ℓ i = 0 := by
  by_cases hE0 : ∀ v : E, v = 0
  · intro i; ext x; rw [hE0 x, map_zero, LinearMap.zero_apply]
  · push Not at hE0; obtain ⟨v₀, hv₀⟩ := hE0
    have hE_ge : 2 * s + 2 ≤ finrank (ZMod 2) E := by
      let c0 : Fin s → ZMod 2 := Pi.single ⟨0, hs⟩ (1 : ZMod 2)
      have hc : c0 ≠ 0 := fun h => by have := congrFun h ⟨0, hs⟩; simp [c0] at this
      have h1 := hrk c0 hc v₀ hv₀
      have h2 := LinearMap.finrank_range_add_finrank_ker (contractAlt3 (∑ i, c0 i • τ i) v₀).bilin
      omega
    let K : Submodule (ZMod 2) E := ⨅ i : Fin s, LinearMap.ker (ℓ i)
    have hK_pos : 0 < finrank (ZMod 2) K := by
      have hcod : finrank (ZMod 2) E - finrank (ZMod 2) K ≤ s := codim_iInf_ker_le ℓ
      omega
    obtain ⟨v, hvK⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hK_pos
    have hv_ne : v.1 ≠ 0 := fun h => hvK (Subtype.ext h)
    have hv_ker : ∀ i : Fin s, ℓ i v.1 = 0 := fun i => (Submodule.mem_iInf _).mp v.2 i
    have hsyz3 : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (contractAlt3 (τ i) v.1)) (linToAlt1 (ℓ i)) = 0 := by
      ext x
      have h1 := congrArg (fun f : AltFormOn E 4 => f (Fin.cons (α := fun _ => E) v.1 x)) hsyz
      rw [altFormOn_sum_apply] at h1 ⊢
      simp only [zero_apply] at h1 ⊢
      rw [← h1]
      exact Finset.sum_congr rfl fun i _ => (wedgeAlt_alt1_alt3_cons_of_ker (ℓ i) (τ i) v.1 (hv_ker i) x).symm
    have hrk_v : ∀ c : Fin s → ZMod 2, c ≠ 0 →
        2 * 1 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (contractAlt3 (τ i) v.1).bilin)) := by
      intro c hc
      have hsum : (∑ i : Fin s, c i • (contractAlt3 (τ i) v.1).bilin) =
          (contractAlt3 (∑ i : Fin s, c i • τ i) v.1).bilin := by
        rw [contractAlt3_sum_form]; exact Finset.sum_congr rfl fun i _ => (contractAlt3_smul_form _ _ _).symm
      rw [hsum]; simpa using hrk c hc v.1 hv_ne
    have hall := (exterior_kform_koszul_rigidity_all_s_k (k := 1) hs (le_refl 1)
      (fun i => contractAlt3 (τ i) v.1) hrk_v (fun i => linToAlt1 (ℓ i)) hsyz3).1 rfl
    intro i; ext x
    have := congrArg (fun f : AltFormOn E 1 => f ![x]) (hall i)
    simpa [linToAlt1] using this

/-- Helper: alternating bilinear maps over `𝔽₂` are symmetric (`B x y = B y x`). -/
lemma alt2_bilin_symm {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ω : Alt2FormOn E) (x y : E) : ω.bilin x y = ω.bilin y x := by
  have h0 := ω.alt (x + y)
  simp only [map_add, LinearMap.add_apply, ω.alt, zero_add, add_zero] at h0
  calc ω.bilin x y = (ω.bilin x y + ω.bilin y x) + ω.bilin y x := by rw [add_assoc, zmod2_add_self, add_zero]
    _ = ω.bilin y x := by rw [add_comm (ω.bilin x y), h0, zero_add]

/-- **FRONT B ENGINE 2 — Zero-Cut `Λ² ∧ Λ³ → Λ⁵` Multi-Form Rigidity (`6s + 2`):**
If `τ₁, …, τ_s ∈ Λ³(E)` have uniform contraction rank `≥ 6s + 2` across every nonzero
combination and every nonzero vector, then `∑_i ω_i ∧ τ_i = 0` in `Λ⁵(E)` (`ω_i ∈ Λ²(E)` arbitrary,
ZERO rank assumption on `ω_i`!) forces `∀ i, (ω i).bilin = 0`! -/
theorem multiform_quad_wedge_cubic_rigidity {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ} (hs : 1 ≤ s)
    (τ : Fin s → AltFormOn E 3)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : E, v ≠ 0 →
      6 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin))
    (ω : Fin s → Alt2FormOn E)
    (hsyz : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0) :
    ∀ i : Fin s, (ω i).bilin = 0 := by
  classical
  by_cases hE0 : ∀ v : E, v = 0
  · intro i; ext x y; change (ω i).bilin x y = 0; rw [hE0 x, map_zero, LinearMap.zero_apply]
  · push Not at hE0; obtain ⟨v₀, hv₀⟩ := hE0
    have hE_ge : 6 * s + 2 ≤ finrank (ZMod 2) E := by
      let c0 : Fin s → ZMod 2 := Pi.single ⟨0, hs⟩ (1 : ZMod 2)
      have hc : c0 ≠ 0 := fun h => by have := congrFun h ⟨0, hs⟩; simp [c0] at this
      have h1 := hrk c0 hc v₀ hv₀
      have h2 := LinearMap.finrank_range_add_finrank_ker (contractAlt3 (∑ i, c0 i • τ i) v₀).bilin
      omega
    -- Step 1: For every v ≠ 0, restricting to H_v = ⋂_i ker(ω_i(v, ·)) gives M_{ab}(v) via Track 39 (k = 2, 4s + 2)
    have hex_M : ∀ v : E, v ≠ 0 → ∃ M : Fin s → Fin s → ZMod 2,
        let H_v : Submodule (ZMod 2) E := ⨅ i : Fin s, LinearMap.ker ((ω i).bilin v)
        ∀ a : Fin s, restrictBilin ((ω a).bilin + (contractAlt3 (∑ b, M a b • τ b) v).bilin) H_v = 0 := by
      intro v hv
      let H_v : Submodule (ZMod 2) E := ⨅ i : Fin s, LinearMap.ker ((ω i).bilin v)
      have hH_cod : finrank (ZMod 2) E - finrank (ZMod 2) H_v ≤ s := codim_iInf_ker_le fun i => (ω i).bilin v
      have hsyz_H : ∑ i : Fin s, wedgeAlt (alt2ToAltForm ((contractAlt3 (τ i) v).restrict H_v))
          (alt2ToAltForm ((ω i).restrict H_v)) = 0 := by
        ext x
        have h1 := congrArg (fun f : AltFormOn E 5 => f (Fin.cons (α := fun _ => E) v (fun j => (x j).1))) hsyz
        rw [altFormOn_sum_apply] at h1 ⊢
        simp only [zero_apply] at h1 ⊢
        rw [← h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hker_i : ∀ j : Fin 4, (ω i).bilin v (x j).1 = 0 := fun j => (Submodule.mem_iInf _).mp (x j).2 i
        conv_rhs => rw [wedgeAlt_alt2_alt3_cons_of_ker (ω i) (τ i) v (fun j => (x j).1) hker_i, wedgeAlt_alt2_comm]
        have hres := congrArg (fun f : AltFormOn H_v 4 => f x)
          (wedgeAlt_compLinearMap H_v.subtype (alt2ToAltForm (contractAlt3 (τ i) v)) (alt2ToAltForm (ω i)))
        exact hres.symm
      have hrk_H : ∀ c : Fin s → ZMod 2, c ≠ 0 →
          2 * 2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • ((contractAlt3 (τ i) v).restrict H_v).bilin)) := by
        intro c hc
        have hsum_eq : (∑ i : Fin s, c i • ((contractAlt3 (τ i) v).restrict H_v).bilin) =
            restrictBilin (contractAlt3 (∑ i : Fin s, c i • τ i) v).bilin H_v := by
          ext x y
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Alt2FormOn.restrict, restrictBilin,
            LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, Submodule.coe_subtype]
          change _ = (∑ i : Fin s, c i • τ i) ![v, x.1, y.1]
          rw [altFormOn_sum_apply]; rfl
        rw [hsum_eq]
        have hdrop := finrank_range_restrict_ge (contractAlt3 (∑ i : Fin s, c i • τ i) v).bilin H_v
        have h6 := hrk c hc v hv
        omega
      obtain ⟨A, _, hA⟩ := (exterior_kform_koszul_rigidity_all_s_k (k := 2) hs (by omega)
        (fun i => (contractAlt3 (τ i) v).restrict H_v) hrk_H
        (fun i => alt2ToAltForm ((ω i).restrict H_v)) hsyz_H).2 (le_refl 2)
      refine ⟨fun a b => A a b Fin.elim0, fun a => ?_⟩
      ext x y
      have h1 := congrArg (fun f : AltFormOn H_v 2 => f ![x, y]) (hA a)
      have hP0 : (Finset.univ : Finset (Fin 2)).powersetCard 0 = {∅} := by decide
      have hE0 : ((Finset.univ : Finset (Fin 2)).powersetCard 0).attach = {⟨∅, by simp [hP0]⟩} := by
        ext ⟨S, hS⟩; simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact Finset.mem_singleton.mp (hP0 ▸ hS)
      have hev0 : ∀ (M : AltFormOn H_v 0) (B : Alt2FormOn H_v),
          wedgeAlt M (alt2ToAltForm B) ![x, y] = M Fin.elim0 * B.bilin x y := fun M B => by
        rw [wedgeAlt_apply, hE0, Finset.sum_singleton]
        have hf0 : (fun a : Fin 0 => ![x, y] ((∅ : Finset (Fin 2)).orderEmbOfFin Finset.card_empty a)) = Fin.elim0 :=
          funext fun a => Fin.elim0 a
        have hf2 : (fun b : Fin 2 => ![x, y] ((∅ : Finset (Fin 2))ᶜ.orderEmbOfFin
            (card_compl_of_card_eq (p := 0) (q := 2) Finset.card_empty) b)) = ![x, y] :=
          funext fun j => by
            have h0c := orderEmbOfFin_eq_of_strictMono'
              (card_compl_of_card_eq (p := 0) (q := 2) Finset.card_empty) id strictMono_id (fun _ => by simp) j
            rw [h0c]; rfl
        rw [hf0, hf2]; rfl
      simp only [AlternatingMap.domDomCongr_apply, altFormOn_sum_apply] at h1
      have harg_eq : (![x, y] ∘ finCongr rfl) = ![x, y] := rfl
      rw [harg_eq] at h1
      have hsum_eval : (∑ b : Fin s, wedgeAlt (A a b) (alt2ToAltForm ((contractAlt3 (τ b) v).restrict H_v)) ![x, y]) =
          (contractAlt3 (∑ b, (A a b Fin.elim0) • τ b) v).bilin x.1 y.1 := by
        rw [contractAlt3_sum_form]; simp only [LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hev0, contractAlt3_smul_form]; rfl
      rw [hsum_eval] at h1
      change (ω a).bilin x.1 y.1 + (contractAlt3 (∑ b, (A a b Fin.elim0) • τ b) v).bilin x.1 y.1 = 0
      change (ω a).bilin x.1 y.1 = (contractAlt3 (∑ b, (A a b Fin.elim0) • τ b) v).bilin x.1 y.1 at h1
      rw [h1, zmod2_add_self]
    -- Step 2: Pigeonhole uniqueness — for fixed a, at most 2^s vectors v have v = 0 or M(v) a ≠ 0!
    let : Fintype E := Fintype.ofEquiv (Fin (finrank (ZMod 2) E) → ZMod 2)
      (Module.finBasis (ZMod 2) E).equivFun.symm.toEquiv
    intro a
    let mFun : E → Fin s → ZMod 2 := fun v =>
      if hv : v = 0 then 0 else (Classical.choose (hex_M v hv)) a
    have hm_spec : ∀ (v : E) (hv : v ≠ 0),
        restrictBilin ((ω a).bilin + (contractAlt3 (∑ b, mFun v b • τ b) v).bilin)
          (⨅ i : Fin s, LinearMap.ker ((ω i).bilin v)) = 0 := fun v hv => by
      dsimp only [mFun]; simp only [hv, ↓reduceDIte]; exact Classical.choose_spec (hex_M v hv) a
    let BadNe : Finset E := Finset.univ.filter fun v : E => v ≠ 0 ∧ mFun v ≠ 0
    have hinj : Set.InjOn mFun (BadNe : Set E) := by
      intro v₁ hv₁ v₂ hv₂ hmeq
      have h1 := (Finset.mem_filter.mp hv₁).2
      have h2 := (Finset.mem_filter.mp hv₂).2
      by_contra hne
      have hadd_ne : v₁ + v₂ ≠ 0 := fun h0 => hne (by
        calc v₁ = (v₁ + v₂) + v₂ := by rw [add_assoc, mod2_add_self, add_zero]
          _ = v₂ := by rw [h0, zero_add])
      have hrk1 : finrank (ZMod 2) (LinearMap.range ((ω a).bilin + (contractAlt3 (∑ b, mFun v₁ b • τ b) v₁).bilin)) ≤ 2 * s :=
        le_trans (finrank_range_le_two_mul_codim_of_restrict_zero _ _ (hm_spec v₁ h1.1))
          (Nat.mul_le_mul_left 2 (codim_iInf_ker_le fun i => (ω i).bilin v₁))
      have hrk2 : finrank (ZMod 2) (LinearMap.range ((ω a).bilin + (contractAlt3 (∑ b, mFun v₁ b • τ b) v₂).bilin)) ≤ 2 * s := by
        rw [hmeq]
        exact le_trans (finrank_range_le_two_mul_codim_of_restrict_zero _ _ (hm_spec v₂ h2.1))
          (Nat.mul_le_mul_left 2 (codim_iInf_ker_le fun i => (ω i).bilin v₂))
      have hsum_b : ((ω a).bilin + (contractAlt3 (∑ b, mFun v₁ b • τ b) v₁).bilin) +
          ((ω a).bilin + (contractAlt3 (∑ b, mFun v₁ b • τ b) v₂).bilin) =
          (contractAlt3 (∑ b, mFun v₁ b • τ b) (v₁ + v₂)).bilin := by
        rw [contractAlt3_add_vec]; ext x y
        simp only [LinearMap.add_apply]
        have hz : (ω a).bilin x y + (ω a).bilin x y = 0 := zmod2_add_self _
        calc ((ω a).bilin x y + (contractAlt3 (∑ b, mFun v₁ b • τ b) v₁).bilin x y) +
             ((ω a).bilin x y + (contractAlt3 (∑ b, mFun v₁ b • τ b) v₂).bilin x y)
            = ((ω a).bilin x y + (ω a).bilin x y) +
              ((contractAlt3 (∑ b, mFun v₁ b • τ b) v₁).bilin x y +
               (contractAlt3 (∑ b, mFun v₁ b • τ b) v₂).bilin x y) := by ring
          _ = _ := by rw [hz, zero_add]
      have hle4 := finrank_range_add_le
        ((ω a).bilin + (contractAlt3 (∑ b, mFun v₁ b • τ b) v₁).bilin)
        ((ω a).bilin + (contractAlt3 (∑ b, mFun v₁ b • τ b) v₂).bilin)
      rw [hsum_b] at hle4
      have h6 := hrk (mFun v₁) h1.2 (v₁ + v₂) hadd_ne
      omega
    have hBadNe_card : BadNe.card ≤ 2 ^ s - 1 := by
      have hsub : Finset.image mFun BadNe ⊆ (Finset.univ : Finset (Fin s → ZMod 2)).erase 0 := by
        intro c hc; rcases Finset.mem_image.mp hc with ⟨v, hv, rfl⟩
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hv).2.2, Finset.mem_univ _⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
      exact h1
    let Bad : Finset E := insert 0 BadNe
    have hBad_card : Bad.card ≤ 2 ^ s := by
      have h1 := Finset.card_insert_le (0 : E) BadNe
      have h2 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      dsimp only [Bad]; omega
    -- Step 3: For any x, y : E, pick v ∈ U_{x, y} \ Bad!
    ext x y
    let f2s : Fin (s + s) → E →ₗ[ZMod 2] ZMod 2 := fun j =>
      if h : j.1 < s then (ω ⟨j.1, h⟩).bilin x else (ω ⟨j.1 - s, by omega⟩).bilin y
    let U : Submodule (ZMod 2) E := ⨅ j : Fin (s + s), LinearMap.ker (f2s j)
    have hU_dim : 4 * s + 2 ≤ finrank (ZMod 2) U := by
      have hcod : finrank (ZMod 2) E - finrank (ZMod 2) U ≤ s + s := codim_iInf_ker_le f2s
      omega
    let Ufin : Finset E := Finset.univ.filter fun v : E => v ∈ U
    have hU_card : Ufin.card = 2 ^ finrank (ZMod 2) U := by
      have h1 : Fintype.card U = 2 ^ finrank (ZMod 2) U := by
        have := Module.card_eq_pow_finrank (K := ZMod 2) (V := U); rwa [ZMod.card] at this
      rw [← h1, Fintype.card_of_subtype Ufin (fun v => by simp [Ufin])]
    have hgt : Bad.card < Ufin.card := by
      rw [hU_card]
      have hpow : 2 ^ s < 2 ^ finrank (ZMod 2) U := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hex_v : ∃ v ∈ Ufin, v ∉ Bad := by
      by_contra hall; push Not at hall
      exact not_le_of_gt hgt (Finset.card_le_card fun v hv => hall v hv)
    obtain ⟨v, hvU, hvBad⟩ := hex_v
    have hv_ne : v ≠ 0 := fun h => hvBad (h ▸ Finset.mem_insert_self 0 BadNe)
    have hm0 : mFun v = 0 := by
      by_contra hne; exact hvBad (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ne, hne⟩))
    have hv_in : v ∈ U := (Finset.mem_filter.mp hvU).2
    have hxH : x ∈ ⨅ i : Fin s, LinearMap.ker ((ω i).bilin v) := by
      rw [Submodule.mem_iInf]; intro i
      have hmem := (Submodule.mem_iInf _).mp hv_in ⟨i.1, by omega⟩
      change (ω i).bilin v x = 0
      rw [alt2_bilin_symm]
      simpa [f2s, i.isLt] using hmem
    have hyH : y ∈ ⨅ i : Fin s, LinearMap.ker ((ω i).bilin v) := by
      rw [Submodule.mem_iInf]; intro i
      have hmem := (Submodule.mem_iInf _).mp hv_in ⟨s + i.1, by omega⟩
      change (ω i).bilin v y = 0
      rw [alt2_bilin_symm]
      have hnot : ¬ (s + i.1 < s) := by omega
      have hsub : (⟨s + i.1 - s, by omega⟩ : Fin s) = i := Fin.ext (by dsimp; omega)
      simpa [f2s, hnot, hsub] using hmem
    have h0 := LinearMap.congr_fun (LinearMap.congr_fun (hm_spec v hv_ne) ⟨x, hxH⟩) ⟨y, hyH⟩
    simp only [restrictBilin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.add_apply, hm0, Pi.zero_apply, zero_smul, Finset.sum_const_zero] at h0
    have hz_c : (contractAlt3 (0 : AltFormOn E 3) v).bilin x y = 0 := rfl
    rw [hz_c, add_zero] at h0
    exact h0

/-- Helper: contracting `∑_b c_b • (ℓ_b ∧ ω_b)` at `w ∈ ⋂_b ker ℓ_b` has rank `≤ 2 * m`. -/
lemma finrank_range_contract_sum_wedge12_le {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {m : ℕ}
    (ℓ : Fin m → E →ₗ[ZMod 2] ZMod 2) (ω : Fin m → Alt2FormOn E)
    (w : E) (hw : ∀ i, ℓ i w = 0) :
    finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i : Fin m, wedgeAlt (linToAlt1 (ℓ i)) (alt2ToAltForm (ω i))) w).bilin) ≤ 2 * m := by
  have h1 : ∀ i : Fin m,
      finrank (ZMod 2) (LinearMap.range (contractAlt3 (wedgeAlt (linToAlt1 (ℓ i)) (alt2ToAltForm (ω i))) w).bilin) ≤ 2 := fun i => by
    have hle : LinearMap.range (contractAlt3 (wedgeAlt (linToAlt1 (ℓ i)) (alt2ToAltForm (ω i))) w).bilin ≤
        Submodule.span (ZMod 2) (Set.range ![(ω i).bilin w, ℓ i]) := by
      rintro _ ⟨x, rfl⟩
      have hfn : (contractAlt3 (wedgeAlt (linToAlt1 (ℓ i)) (alt2ToAltForm (ω i))) w).bilin x =
          ℓ i x • (ω i).bilin w + (ω i).bilin w x • ℓ i := LinearMap.ext fun y => by
        change wedgeAlt (linToAlt1 (ℓ i)) (alt2ToAltForm (ω i)) ![w, x, y] = ℓ i x * (ω i).bilin w y + (ω i).bilin w x * ℓ i y
        rw [wedgeAlt_linToAlt1_apply, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hw i, zero_mul, zero_add]
        have h1' : (![w, x, y] ∘ finSuccAbove1 (1 : Fin 3)) = ![w, y] := by ext r; fin_cases r <;> rfl
        have h2' : (![w, x, y] ∘ finSuccAbove1 (2 : Fin 3)) = ![w, x] := by ext r; fin_cases r <;> rfl
        rw [h1', h2']; change ℓ i x * (ω i).bilin w y + ℓ i y * (ω i).bilin w x = _; ring
      rw [hfn]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    exact le_trans (Submodule.finrank_mono hle) (finrank_span_range_le_card ![(ω i).bilin w, ℓ i])
  rw [contractAlt3_sum_form]
  have hsum : ∀ (S : Finset (Fin m)),
      finrank (ZMod 2) (LinearMap.range (∑ i ∈ S, (contractAlt3 (wedgeAlt (linToAlt1 (ℓ i)) (alt2ToAltForm (ω i))) w).bilin)) ≤ 2 * S.card := by
    intro S; induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.card_empty, LinearMap.range_zero, finrank_bot, mul_zero]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have hadd := finrank_range_add_le
        (contractAlt3 (wedgeAlt (linToAlt1 (ℓ a)) (alt2ToAltForm (ω a))) w).bilin
        (∑ i ∈ S, (contractAlt3 (wedgeAlt (linToAlt1 (ℓ i)) (alt2ToAltForm (ω i))) w).bilin)
      have ha2 := h1 a; omega
  simpa using hsum Finset.univ

/-- Helper: turning `AltFormOn E 1` back into `E →ₗ[ZMod 2] ZMod 2`. -/
def alt1ToLin {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : AltFormOn E 1) : E →ₗ[ZMod 2] ZMod 2 where
  toFun x := f ![x]
  map_add' x y := by
    have h := f.map_update_add ![x] 0 x y
    have h1 : Function.update ![x] 0 (x + y) = ![x + y] := by ext i; rw [Fin.eq_zero i]; rfl
    have h2 : Function.update ![x] 0 x = ![x] := by ext i; rw [Fin.eq_zero i]; rfl
    have h3 : Function.update ![x] 0 y = ![y] := by ext i; rw [Fin.eq_zero i]; rfl
    rw [h1, h2, h3] at h; exact h
  map_smul' c x := by
    have h := f.map_update_smul ![x] 0 c x
    have h1 : Function.update ![x] 0 (c • x) = ![c • x] := by ext i; rw [Fin.eq_zero i]; rfl
    have h2 : Function.update ![x] 0 x = ![x] := by ext i; rw [Fin.eq_zero i]; rfl
    rw [h1, h2] at h; exact h

lemma linToAlt1_alt1ToLin {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : AltFormOn E 1) : linToAlt1 (alt1ToLin f) = f := by
  ext v; change f ![v 0] = f v; congr 1; ext i; rw [Fin.eq_zero i]; rfl

/-- Helper (Part 1 of hyperplane collapse): shifts `ζ_b` into `p ∧ q_b`, applies Track 39 (`k = 3`)
on `F' = ker p`, and cancels `p` to yield a degree-4 syzygy on `F'` with `q_b|_{F'}` linearly independent! -/
lemma hyperplane_collapse_step1_cancel_p {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s k : ℕ} (hs : 1 ≤ s)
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
      6 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i, c i • ((ω i).restrict (LinearMap.ker p)).bilin))) :
    ∃ (q : Fin k → F →ₗ[ZMod 2] ZMod 2) (β : Fin s → AltFormOn F 2),
      LinearIndependent (ZMod 2) (fun b : Fin k => (q b).comp (LinearMap.ker p).subtype) ∧
      (∑ i : Fin s, wedgeAlt (alt2ToAltForm ((ω i).restrict (LinearMap.ker p)))
          ((β i).compLinearMap (LinearMap.ker p).subtype) +
       ∑ b : Fin k, wedgeAlt (linToAlt1 ((q b).comp (LinearMap.ker p).subtype))
          (((σ b).compLinearMap F.subtype).compLinearMap (LinearMap.ker p).subtype) = 0) := by
  let F' : Submodule (ZMod 2) F := LinearMap.ker p
  -- Step 1: Shift each ζ b by a span(ω) combination so ζ' b vanishes identically on F' = ker p
  choose cShift hcShift using hζ_drop
  let ζ' : Fin k → Alt2FormOn F := fun b =>
    { bilin := (ζ b).bilin + ∑ i, cShift b i • (ω i).bilin
      alt := fun x => by
        simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          (ζ b).alt, zero_add]
        exact Finset.sum_eq_zero fun i _ => by rw [(ω i).alt, mul_zero] }
  let u' : Fin s → AltFormOn F 3 := fun i => u i + ∑ b : Fin k, cShift b i • (σ b).compLinearMap F.subtype
  have hsyz' : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (u' i) +
      ∑ b : Fin k, wedgeAlt (alt2ToAltForm (ζ' b)) ((σ b).compLinearMap F.subtype) = 0 := by
    have h1 : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (u' i) =
        (∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (u i)) +
        ∑ b : Fin k, ∑ i : Fin s, cShift b i • wedgeAlt (alt2ToAltForm (ω i)) ((σ b).compLinearMap F.subtype) := by
      simp_rw [u', wedgeAlt_add_right, Finset.sum_add_distrib, wedgeAlt_sum_right, wedgeAlt_smul_right]
      congr 1; exact Finset.sum_comm
    have h2 : ∑ b : Fin k, wedgeAlt (alt2ToAltForm (ζ' b)) ((σ b).compLinearMap F.subtype) =
        (∑ b : Fin k, wedgeAlt (alt2ToAltForm (ζ b)) ((σ b).compLinearMap F.subtype)) +
        ∑ b : Fin k, ∑ i : Fin s, cShift b i • wedgeAlt (alt2ToAltForm (ω i)) ((σ b).compLinearMap F.subtype) := by
      have hζ_alt : ∀ b : Fin k, alt2ToAltForm (ζ' b) =
          alt2ToAltForm (ζ b) + ∑ i : Fin s, cShift b i • alt2ToAltForm (ω i) := fun b => by
        ext v; simp only [add_apply, altFormOn_sum_apply, smul_apply, smul_eq_mul]
        change (ζ b).bilin (v 0) (v 1) + (∑ i : Fin s, cShift b i • (ω i).bilin) (v 0) (v 1) =
          (ζ b).bilin (v 0) (v 1) + ∑ i : Fin s, cShift b i * (ω i).bilin (v 0) (v 1)
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      simp_rw [hζ_alt, wedgeAlt_add_left, Finset.sum_add_distrib, wedgeAlt_sum_left, wedgeAlt_smul_left]
    rw [h1, h2]
    ext v; simp only [add_apply, zero_apply]
    have h0v := congrArg (fun f : AltFormOn F 5 => f v) hsyz
    simp only [add_apply, zero_apply] at h0v
    have hcancel : ∀ a b c : ZMod 2, (a + c) + (b + c) = a + b := fun a b c => by
      have hc : c + c = 0 := zmod2_add_self c
      calc (a + c) + (b + c) = (a + b) + (c + c) := by ring
        _ = a + b := by rw [hc, add_zero]
    rw [hcancel, h0v]
  -- Step 2: Each ζ' b vanishes on F' = ker p, so ζ' b = p ∧ q b!
  have hζ'_van : ∀ b : Fin k, (alt2ToAltForm (ζ' b)).compLinearMap F'.subtype = 0 := fun b => by
    ext v; exact LinearMap.congr_fun (LinearMap.congr_fun (hcShift b) (v 0)) (v 1)
  choose qAlt hqAlt using fun b : Fin k => exists_wedge1_of_restrict_ker_zero (m := 1) p hp (alt2ToAltForm (ζ' b)) (hζ'_van b)
  let q : Fin k → F →ₗ[ZMod 2] ZMod 2 := fun b => alt1ToLin (qAlt b)
  have hζ'_eq : ∀ b : Fin k, alt2ToAltForm (ζ' b) = wedgeAlt (linToAlt1 p) (linToAlt1 (q b)) := fun b => by
    rw [linToAlt1_alt1ToLin]; exact hqAlt b
  have hq_li : LinearIndependent (ZMod 2) (fun b : Fin k => (q b).comp F'.subtype) := by
    rw [Fintype.linearIndependent_iff]; intro d hd
    have hdep_F' : ((∑ b : Fin k, d b • q b).comp F'.subtype) = 0 := by
      ext x; have hx := LinearMap.congr_fun hd x; simpa [LinearMap.sum_apply, LinearMap.smul_apply] using hx
    have hmult : ∃ c₀ : ZMod 2, ∑ b : Fin k, d b • q b = c₀ • p := by
      obtain ⟨e₀, he₀⟩ : ∃ e₀ : F, p e₀ = 1 := by
        by_contra hall; push Not at hall
        exact hp (LinearMap.ext fun x => (zmod2_eq_zero_or_one (p x)).elim id fun h => absurd h (hall x))
      refine ⟨(∑ b : Fin k, d b • q b) e₀, LinearMap.ext fun x => ?_⟩
      have hxker : x + p x • e₀ ∈ F' := by
        change p (x + p x • e₀) = 0; rw [map_add, map_smul, he₀, smul_eq_mul, mul_one, zmod2_add_self]
      have h0 := LinearMap.congr_fun hdep_F' ⟨x + p x • e₀, hxker⟩
      change (∑ b : Fin k, d b • q b) (x + p x • e₀) = 0 at h0
      rw [map_add, map_smul, smul_eq_mul] at h0
      simp only [LinearMap.smul_apply, smul_eq_mul]
      calc (∑ b, d b • q b) x = ((∑ b, d b • q b) x + p x * (∑ b, d b • q b) e₀) + p x * (∑ b, d b • q b) e₀ := by
              rw [add_assoc, zmod2_add_self, add_zero]
        _ = (∑ b, d b • q b) e₀ * p x := by rw [h0, zero_add, mul_comm]
    obtain ⟨c₀, hc₀⟩ := hmult
    have hsum_ζ' : ∑ b : Fin k, d b • alt2ToAltForm (ζ' b) = 0 := by
      have hpull_sum : ∑ b : Fin k, d b • alt2ToAltForm (ζ' b) =
          wedgeAlt (linToAlt1 p) (∑ b : Fin k, d b • linToAlt1 (q b)) := by
        rw [wedgeAlt_sum_right]
        exact Finset.sum_congr rfl fun b _ => by rw [hζ'_eq b, wedgeAlt_smul_right]
      rw [hpull_sum]
      have hlin : (∑ b : Fin k, d b • linToAlt1 (q b)) = c₀ • linToAlt1 p := by
        ext v; simp only [altFormOn_sum_apply, smul_apply, smul_eq_mul]
        change ∑ b : Fin k, d b * q b (v 0) = c₀ * p (v 0)
        have h0 := LinearMap.congr_fun hc₀ (v 0)
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h0
        exact h0
      rw [hlin, wedgeAlt_smul_right, wedgeAlt_self_eq_zero (by omega), smul_zero]
    have hsum_b : (∑ i : Fin s, (∑ b : Fin k, d b * cShift b i) • (ω i).bilin) +
        (∑ b : Fin k, d b • (ζ b).bilin) = 0 := by
      ext x y
      have h0 := congrArg (fun f : AltFormOn F 2 => f ![x, y]) hsum_ζ'
      simp only [altFormOn_sum_apply, smul_apply, smul_eq_mul, zero_apply,
        alt2ToAltForm, AlternatingMap.coe_mk, ζ', LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply] at h0 ⊢
      have hrew : ∑ b : Fin k, d b * ((ζ b).bilin x y + ∑ i : Fin s, cShift b i * (ω i).bilin x y) =
          (∑ i : Fin s, (∑ b : Fin k, d b * cShift b i) * (ω i).bilin x y) +
          ∑ b : Fin k, d b * (ζ b).bilin x y := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [add_comm]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [← hrew]; exact h0
    have hd0 := hζ_indep (fun i => ∑ b : Fin k, d b * cShift b i) d hsum_b
    intro b; exact congrFun hd0 b
  -- Step 3: Restrict hsyz' to F' = ker p ⇒ ∑_i ω_i|_{F'} ∧ u'_i|_{F'} = 0 in Λ⁵(F')
  have hsyz_F' : ∑ i : Fin s, wedgeAlt (alt2ToAltForm ((ω i).restrict F')) ((u' i).compLinearMap F'.subtype) = 0 := by
    ext x
    have h1 := congrArg (fun f : AltFormOn F 5 => f (F'.subtype ∘ x)) hsyz'
    simp only [add_apply, altFormOn_sum_apply, zero_apply] at h1 ⊢
    have h2 : ∑ b : Fin k, wedgeAlt (alt2ToAltForm (ζ' b)) ((σ b).compLinearMap F.subtype) (F'.subtype ∘ x) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      have hw := congrArg (fun f : AltFormOn F' 5 => f x)
        (wedgeAlt_compLinearMap F'.subtype (alt2ToAltForm (ζ' b)) ((σ b).compLinearMap F.subtype))
      rw [hζ'_van b] at hw
      have hz : wedgeAlt (0 : AltFormOn F' 2) (((σ b).compLinearMap F.subtype).compLinearMap F'.subtype) = 0 := by
        ext v; rw [wedgeAlt_apply]; exact Finset.sum_eq_zero fun _ _ => by simp
      rw [hz, zero_apply] at hw; exact hw
    rw [h2, add_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ =>
      congrArg (fun f : AltFormOn F' 5 => f x) (wedgeAlt_compLinearMap F'.subtype (alt2ToAltForm (ω i)) (u' i))
  -- Step 4: Apply Track 39 (s forms, k = 3, threshold 6s + 2) on F'
  obtain ⟨A, hAsym, hA⟩ := (exterior_kform_koszul_rigidity_all_s_k (k := 3) hs (by omega)
    (fun i => (ω i).restrict F') (fun c hc => by simpa using hrk_F' c hc)
    (fun i => (u' i).compLinearMap F'.subtype) hsyz_F').2 (by omega)
  obtain ⟨CF', hCF'⟩ := Submodule.exists_isCompl F'
  let projF' : F →ₗ[ZMod 2] F' := Submodule.projectionOnto F' CF' hCF'
  let ALift : Fin s → Fin s → AltFormOn F 1 := fun i j => (A i j).compLinearMap projF'
  have hALift_sym : ∀ i j, ALift i j = ALift j i := fun i j => by dsimp only [ALift]; rw [hAsym i j]
  have hu'_shift_van : ∀ i : Fin s,
      (u' i + ∑ j : Fin s, wedgeAlt (ALift i j) (alt2ToAltForm (ω j))).compLinearMap F'.subtype = 0 := fun i => by
    ext x
    simp only [AlternatingMap.compLinearMap_apply, add_apply, altFormOn_sum_apply, zero_apply]
    have hAi := congrArg (fun f : AltFormOn F' 3 => f x) (hA i)
    simp only [AlternatingMap.domDomCongr_apply, altFormOn_sum_apply] at hAi
    have hAi' : (u' i).compLinearMap F'.subtype x =
        ∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm ((ω j).restrict F')) x := hAi
    have hsum_eq : (∑ j : Fin s, wedgeAlt (ALift i j) (alt2ToAltForm (ω j)) (F'.subtype ∘ x)) =
        ∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm ((ω j).restrict F')) x := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hw := congrArg (fun f : AltFormOn F' 3 => f x)
        (wedgeAlt_compLinearMap F'.subtype (ALift i j) (alt2ToAltForm (ω j)))
      have h1 : (ALift i j).compLinearMap F'.subtype = A i j := by
        ext v; change A i j (fun r => projF' (F'.subtype (v r))) = A i j v
        congr 1; funext r; exact Submodule.projectionOnto_apply_left hCF' (v r)
      have h2 : (alt2ToAltForm (ω j)).compLinearMap F'.subtype = alt2ToAltForm ((ω j).restrict F') := rfl
      rw [h1, h2] at hw; exact hw
    change (u' i).compLinearMap F'.subtype x + ∑ j : Fin s, wedgeAlt (ALift i j) (alt2ToAltForm (ω j)) (F'.subtype ∘ x) = 0
    rw [hsum_eq, hAi', zmod2_add_self]
  choose β hβ using fun i : Fin s => exists_wedge1_of_restrict_ker_zero (m := 2) p hp _ (hu'_shift_van i)
  -- Step 5: Substitute u'_i = ∑_j ALift_{ij} ∧ ω_j + p ∧ β_i into hsyz' and cancel p onto F'!
  have hp_wedge0 : wedgeAlt (linToAlt1 p)
      (∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (β i) +
       ∑ b : Fin k, wedgeAlt (linToAlt1 (q b)) ((σ b).compLinearMap F.subtype)) = 0 := by
    have hsym0 : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (∑ j : Fin s, wedgeAlt (ALift i j) (alt2ToAltForm (ω j))) = 0 := by
      have hterm_eq : ∀ i j : Fin s,
          wedgeAlt (alt2ToAltForm (ω i)) (wedgeAlt (ALift i j) (alt2ToAltForm (ω j))) =
          wedgeAlt (alt2ToAltForm (ω j)) (wedgeAlt (ALift j i) (alt2ToAltForm (ω i))) := fun i j => by
        let NF := finrank (ZMod 2) F
        let eF : F ≃ₗ[ZMod 2] (Fin NF → ZMod 2) := (Module.finBasis (ZMod 2) F).equivFun
        have hcomp : ∀ (a b : Fin s),
            (wedgeAlt (alt2ToAltForm (ω a)) (wedgeAlt (ALift a b) (alt2ToAltForm (ω b)))).compLinearMap eF.symm.toLinearMap =
            wedgeAlt ((alt2ToAltForm (ω a)).compLinearMap eF.symm.toLinearMap)
              (wedgeAlt ((ALift a b).compLinearMap eF.symm.toLinearMap) ((alt2ToAltForm (ω b)).compLinearMap eF.symm.toLinearMap)) :=
          fun a b => by rw [wedgeAlt_compLinearMap, wedgeAlt_compLinearMap]
        have hExt : toExtAlg ((wedgeAlt (alt2ToAltForm (ω i)) (wedgeAlt (ALift i j) (alt2ToAltForm (ω j)))).compLinearMap eF.symm.toLinearMap) =
            toExtAlg ((wedgeAlt (alt2ToAltForm (ω j)) (wedgeAlt (ALift j i) (alt2ToAltForm (ω i)))).compLinearMap eF.symm.toLinearMap) := by
          rw [hcomp i j, hcomp j i, toExtAlg_wedgeAlt, toExtAlg_wedgeAlt, toExtAlg_wedgeAlt, toExtAlg_wedgeAlt, hALift_sym i j]
          ring
        have hF_eq : (wedgeAlt (alt2ToAltForm (ω i)) (wedgeAlt (ALift i j) (alt2ToAltForm (ω j)))).compLinearMap eF.symm.toLinearMap =
            (wedgeAlt (alt2ToAltForm (ω j)) (wedgeAlt (ALift j i) (alt2ToAltForm (ω i)))).compLinearMap eF.symm.toLinearMap := by
          have h1 := congrArg (ofExtAlg 5) hExt; simpa [ofExtAlg_toExtAlg] using h1
        ext v; have hv := congrArg (fun f : AltFormOn (Fin NF → ZMod 2) 5 => f (eF ∘ v)) hF_eq
        simpa [Function.comp_def] using hv
      have hdiag0 : ∀ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (wedgeAlt (ALift i i) (alt2ToAltForm (ω i))) = 0 := fun i => by
        let NF := finrank (ZMod 2) F
        let eF : F ≃ₗ[ZMod 2] (Fin NF → ZMod 2) := (Module.finBasis (ZMod 2) F).equivFun
        have hExt : toExtAlg ((wedgeAlt (alt2ToAltForm (ω i)) (wedgeAlt (ALift i i) (alt2ToAltForm (ω i)))).compLinearMap eF.symm.toLinearMap) = 0 := by
          rw [wedgeAlt_compLinearMap, wedgeAlt_compLinearMap, toExtAlg_wedgeAlt, toExtAlg_wedgeAlt]
          rw [ExtAlg.mul_comm' (toExtAlg ((ALift i i).compLinearMap eF.symm.toLinearMap)), ← ExtAlg.mul_assoc',
              ExtAlg.mul_self_of_isHomog_pos (by omega) (toExtAlg_isHomog _), zero_mul]
        have hF0 : (wedgeAlt (alt2ToAltForm (ω i)) (wedgeAlt (ALift i i) (alt2ToAltForm (ω i)))).compLinearMap eF.symm.toLinearMap = 0 := by
          have h1 := congrArg (ofExtAlg 5) hExt
          rw [ofExtAlg_toExtAlg] at h1; rw [h1]; ext v; simp [ofExtAlg]
        ext v; have hv := congrArg (fun f : AltFormOn (Fin NF → ZMod 2) 5 => f (eF ∘ v)) hF0
        simpa [Function.comp_def] using hv
      simp_rw [wedgeAlt_sum_right]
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
          wedgeAlt (alt2ToAltForm (ω p.1)) (wedgeAlt (ALift p.1 p.2) (alt2ToAltForm (ω p.2))) = 0 :=
        Finset.sum_eq_zero fun p hp => by rw [(Finset.mem_filter.mp hp).2]; exact hdiag0 p.2
      have hsw : ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.2 < p.1),
          wedgeAlt (alt2ToAltForm (ω p.1)) (wedgeAlt (ALift p.1 p.2) (alt2ToAltForm (ω p.2))) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 < p.2),
          wedgeAlt (alt2ToAltForm (ω p.1)) (wedgeAlt (ALift p.1 p.2) (alt2ToAltForm (ω p.2))) :=
        Finset.sum_bij (fun p _ => (p.2, p.1))
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
          (fun p _ => hterm_eq p.1 p.2)
      rw [hdg, zero_add, hsw]; ext v; simp only [add_apply, zero_apply]; exact zmod2_add_self _
    have hu'_eq : ∀ i : Fin s, u' i =
        (∑ j : Fin s, wedgeAlt (ALift i j) (alt2ToAltForm (ω j))) + wedgeAlt (linToAlt1 p) (β i) := fun i => by
      ext v
      have h1 := congrArg (fun f : AltFormOn F 3 => f v) (hβ i)
      simp only [add_apply] at h1 ⊢
      calc u' i v = (u' i v + (∑ j : Fin s, wedgeAlt (ALift i j) (alt2ToAltForm (ω j))) v) +
            (∑ j : Fin s, wedgeAlt (ALift i j) (alt2ToAltForm (ω j))) v := by
              rw [add_assoc, zmod2_add_self, add_zero]
        _ = (∑ j : Fin s, wedgeAlt (ALift i j) (alt2ToAltForm (ω j))) v + wedgeAlt (linToAlt1 p) (β i) v := by
              rw [h1, add_comm]
    let NF := finrank (ZMod 2) F
    let eF : F ≃ₗ[ZMod 2] (Fin NF → ZMod 2) := (Module.finBasis (ZMod 2) F).equivFun
    have hExt_eq : toExtAlg ((wedgeAlt (linToAlt1 p)
        (∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (β i) +
         ∑ b : Fin k, wedgeAlt (linToAlt1 (q b)) ((σ b).compLinearMap F.subtype))).compLinearMap eF.symm.toLinearMap) =
        toExtAlg ((∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (u' i) +
         ∑ b : Fin k, wedgeAlt (alt2ToAltForm (ζ' b)) ((σ b).compLinearMap F.subtype)).compLinearMap eF.symm.toLinearMap) := by
      have hRHS_rew : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (u' i) =
          ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (wedgeAlt (linToAlt1 p) (β i)) := by
        simp_rw [hu'_eq, wedgeAlt_add_right, Finset.sum_add_distrib, hsym0, zero_add]
      rw [hRHS_rew]
      simp_rw [hζ'_eq]
      have hL : (wedgeAlt (linToAlt1 p)
          (∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (β i) +
           ∑ b : Fin k, wedgeAlt (linToAlt1 (q b)) ((σ b).compLinearMap F.subtype))).compLinearMap eF.symm.toLinearMap =
          (∑ i : Fin s, wedgeAlt ((linToAlt1 p).compLinearMap eF.symm.toLinearMap)
            (wedgeAlt ((alt2ToAltForm (ω i)).compLinearMap eF.symm.toLinearMap) ((β i).compLinearMap eF.symm.toLinearMap))) +
          (∑ b : Fin k, wedgeAlt ((linToAlt1 p).compLinearMap eF.symm.toLinearMap)
            (wedgeAlt ((linToAlt1 (q b)).compLinearMap eF.symm.toLinearMap) (((σ b).compLinearMap F.subtype).compLinearMap eF.symm.toLinearMap))) := by
        rw [wedgeAlt_add_right, wedgeAlt_sum_right, wedgeAlt_sum_right]
        ext v; simp only [AlternatingMap.compLinearMap_apply, add_apply, altFormOn_sum_apply]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun i _ => ?_
          have h1 := congrArg (fun f : AltFormOn (Fin NF → ZMod 2) 5 => f v)
            (wedgeAlt_compLinearMap eF.symm.toLinearMap (linToAlt1 p) (wedgeAlt (alt2ToAltForm (ω i)) (β i)))
          rw [wedgeAlt_compLinearMap] at h1; exact h1
        · refine Finset.sum_congr rfl fun b _ => ?_
          have h1 := congrArg (fun f : AltFormOn (Fin NF → ZMod 2) 5 => f v)
            (wedgeAlt_compLinearMap eF.symm.toLinearMap (linToAlt1 p) (wedgeAlt (linToAlt1 (q b)) ((σ b).compLinearMap F.subtype)))
          rw [wedgeAlt_compLinearMap] at h1; exact h1
      have hR : (∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (wedgeAlt (linToAlt1 p) (β i)) +
          ∑ b : Fin k, wedgeAlt (wedgeAlt (linToAlt1 p) (linToAlt1 (q b))) ((σ b).compLinearMap F.subtype)).compLinearMap eF.symm.toLinearMap =
          (∑ i : Fin s, wedgeAlt ((alt2ToAltForm (ω i)).compLinearMap eF.symm.toLinearMap)
            (wedgeAlt ((linToAlt1 p).compLinearMap eF.symm.toLinearMap) ((β i).compLinearMap eF.symm.toLinearMap))) +
          (∑ b : Fin k, wedgeAlt (wedgeAlt ((linToAlt1 p).compLinearMap eF.symm.toLinearMap) ((linToAlt1 (q b)).compLinearMap eF.symm.toLinearMap))
            (((σ b).compLinearMap F.subtype).compLinearMap eF.symm.toLinearMap)) := by
        ext v; simp only [AlternatingMap.compLinearMap_apply, add_apply, altFormOn_sum_apply]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun i _ => ?_
          have h1 := congrArg (fun f : AltFormOn (Fin NF → ZMod 2) 5 => f v)
            (wedgeAlt_compLinearMap eF.symm.toLinearMap (alt2ToAltForm (ω i)) (wedgeAlt (linToAlt1 p) (β i)))
          rw [wedgeAlt_compLinearMap] at h1; exact h1
        · refine Finset.sum_congr rfl fun b _ => ?_
          have h1 := congrArg (fun f : AltFormOn (Fin NF → ZMod 2) 5 => f v)
            (wedgeAlt_compLinearMap eF.symm.toLinearMap (wedgeAlt (linToAlt1 p) (linToAlt1 (q b))) ((σ b).compLinearMap F.subtype))
          rw [wedgeAlt_compLinearMap] at h1; exact h1
      rw [hL, hR, toExtAlg_add, toExtAlg_add, toExtAlg_sum, toExtAlg_sum, toExtAlg_sum, toExtAlg_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun i _ => by rw [toExtAlg_wedgeAlt, toExtAlg_wedgeAlt, toExtAlg_wedgeAlt, toExtAlg_wedgeAlt]; ring
      · refine Finset.sum_congr rfl fun b _ => by rw [toExtAlg_wedgeAlt, toExtAlg_wedgeAlt, toExtAlg_wedgeAlt, toExtAlg_wedgeAlt]; ring
    rw [hsyz'] at hExt_eq
    have hF0 : (wedgeAlt (linToAlt1 p)
        (∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (β i) +
         ∑ b : Fin k, wedgeAlt (linToAlt1 (q b)) ((σ b).compLinearMap F.subtype))).compLinearMap eF.symm.toLinearMap = 0 := by
      have h1 := congrArg (ofExtAlg 5) hExt_eq
      rw [ofExtAlg_toExtAlg] at h1; rw [h1]; ext v; simp [ofExtAlg, toExtAlg]
    ext v; have hv := congrArg (fun f : AltFormOn (Fin NF → ZMod 2) 5 => f (eF ∘ v)) hF0
    simpa [Function.comp_def] using hv
  refine ⟨q, β, hq_li, ?_⟩
  have hvan := restrict_ker_zero_of_wedge1_zero p hp _ hp_wedge0
  ext x
  have hx := congrArg (fun f : AltFormOn F' 4 => f x) hvan
  simp only [AlternatingMap.compLinearMap_apply, add_apply, altFormOn_sum_apply, zero_apply] at hx ⊢
  rw [← hx]; refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ =>
      (congrArg (fun f : AltFormOn F' (2 + 2) => f x) (wedgeAlt_compLinearMap F'.subtype (alt2ToAltForm (ω i)) (β i))).symm
  · refine Finset.sum_congr rfl fun b _ =>
      (congrArg (fun f : AltFormOn F' (1 + 3) => f x)
        (wedgeAlt_compLinearMap F'.subtype (linToAlt1 (q b)) ((σ b).compLinearMap F.subtype))).symm

/-- Step 2 of hyperplane collapse, phrased over an abstract finite-dimensional space `V` to avoid
nested submodule typeclass diamonds: from a degree-4 syzygy `∑ ω'_i ∧ β'_i + ∑ q'_b ∧ σ'_b = 0`
with linearly independent `q'_b`, restricts to `K = ⋂_b ker(q'_b)`, uses Track 39 `k = 2` rigidity
to express `β'_i` modulo `span(ω')` and `span(q')`, extracts `σ'_0|_K` as `∑ γ_{i,0} ∧ ω'_i|_K`,
and produces a nonzero `w ∈ K` whose contraction on `K` has rank `≤ 2s`. -/
lemma hyperplane_collapse_step2_on_ker {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (ω' : Fin s → Alt2FormOn V) (β' : Fin s → AltFormOn V 2)
    (q' : Fin k → V →ₗ[ZMod 2] ZMod 2) (σ' : Fin k → AltFormOn V 3)
    (hq_li : LinearIndependent (ZMod 2) q')
    (hsyz4 : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω' i)) (β' i) +
             ∑ b : Fin k, wedgeAlt (linToAlt1 (q' b)) (σ' b) = 0)
    (hrk_K_hyp : ∀ (K : Submodule (ZMod 2) V), finrank (ZMod 2) V - finrank (ZMod 2) K ≤ k →
      ∀ c : Fin s → ZMod 2, c ≠ 0 →
        4 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i, c i • ((ω' i).restrict K).bilin))) :
    ∃ (K : Submodule (ZMod 2) V) (w : K),
      finrank (ZMod 2) V - finrank (ZMod 2) K ≤ k ∧ w ≠ 0 ∧
      finrank (ZMod 2) (LinearMap.range (restrictBilin (contractAlt3 (σ' ⟨0, hk⟩) w.1).bilin K)) ≤ 2 * s := by
  let K : Submodule (ZMod 2) V := ⨅ b : Fin k, LinearMap.ker (q' b)
  have hK_cod : finrank (ZMod 2) V - finrank (ZMod 2) K ≤ k := codim_iInf_ker_le q'
  have hsyz4_K : ∑ i : Fin s, wedgeAlt (alt2ToAltForm ((ω' i).restrict K))
      ((β' i).compLinearMap K.subtype) = 0 := by
    ext x
    have hx := congrArg (fun f : AltFormOn V 4 => f (K.subtype ∘ x)) hsyz4
    simp only [add_apply, altFormOn_sum_apply, zero_apply] at hx ⊢
    have hq0 : ∑ b : Fin k, wedgeAlt (linToAlt1 (q' b)) (σ' b) (K.subtype ∘ x) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [wedgeAlt_linToAlt1_apply]
      exact Finset.sum_eq_zero fun r _ => by
        have hqr : q' b (K.subtype (x r)) = 0 := (Submodule.mem_iInf _).mp (x r).2 b
        change q' b (K.subtype (x r)) * _ = 0; rw [hqr, zero_mul]
    rw [hq0, add_zero] at hx
    rw [← hx]; refine Finset.sum_congr rfl fun i _ => ?_
    have hw := wedgeAlt_compLinearMap K.subtype (alt2ToAltForm (ω' i)) (β' i)
    exact (congrArg (fun f : AltFormOn K (2 + 2) => f x) hw).symm
  have hrk_K : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * 2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • ((ω' i).restrict K).bilin)) := by
    intro c hc; simpa using hrk_K_hyp K hK_cod c hc
  obtain ⟨C0, hC0sym, hC0⟩ := (exterior_kform_koszul_rigidity_all_s_k (k := 2) hs (by omega)
    (fun i => (ω' i).restrict K) hrk_K
    (fun i => (β' i).compLinearMap K.subtype) hsyz4_K).2 (le_refl 2)
  let cMat : Fin s → Fin s → ZMod 2 := fun i j => C0 i j Fin.elim0
  have hcMat_sym : ∀ i j, cMat i j = cMat j i := fun i j => by dsimp only [cMat]; rw [hC0sym i j]
  have hβ_van_K : ∀ i : Fin s,
      (β' i + ∑ j : Fin s, cMat i j • alt2ToAltForm (ω' j)).compLinearMap K.subtype = 0 := fun i => by
    ext x
    have h1 := congrArg (fun f : AltFormOn K 2 => f x) (hC0 i)
    have hP0 : (Finset.univ : Finset (Fin 2)).powersetCard 0 = {∅} := by decide
    have hE0 : ((Finset.univ : Finset (Fin 2)).powersetCard 0).attach = {⟨∅, by simp [hP0]⟩} := by
      ext ⟨S, hS⟩; simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.mem_singleton.mp (hP0 ▸ hS)
    have hev0 : ∀ (M : AltFormOn K 0) (B : Alt2FormOn K),
        wedgeAlt M (alt2ToAltForm B) x = M Fin.elim0 * B.bilin (x 0) (x 1) := fun M B => by
      rw [wedgeAlt_apply, hE0, Finset.sum_singleton]
      have hf0 : (fun a : Fin 0 => x ((∅ : Finset (Fin 2)).orderEmbOfFin Finset.card_empty a)) = Fin.elim0 :=
        funext fun a => Fin.elim0 a
      have hf2 : (fun b : Fin 2 => x ((∅ : Finset (Fin 2))ᶜ.orderEmbOfFin
          (card_compl_of_card_eq (p := 0) (q := 2) Finset.card_empty) b)) = x :=
        funext fun j => by
          have h0c := orderEmbOfFin_eq_of_strictMono'
            (card_compl_of_card_eq (p := 0) (q := 2) Finset.card_empty) id strictMono_id (fun _ => by simp) j
          rw [h0c]; rfl
      rw [hf0, hf2]; rfl
    simp only [AlternatingMap.domDomCongr_apply, altFormOn_sum_apply] at h1
    have harg_eq : (x ∘ finCongr rfl) = x := rfl
    rw [harg_eq] at h1
    simp only [AlternatingMap.compLinearMap_apply, add_apply, altFormOn_sum_apply,
      smul_apply, smul_eq_mul, zero_apply]
    change (β' i).compLinearMap K.subtype x +
      ∑ j : Fin s, cMat i j * (ω' j).bilin (x 0).1 (x 1).1 = 0
    rw [h1]
    have heq : ∑ j : Fin s, wedgeAlt (C0 i j) (alt2ToAltForm ((ω' j).restrict K)) x =
        ∑ j : Fin s, cMat i j * (ω' j).bilin (x 0).1 (x 1).1 :=
      Finset.sum_congr rfl fun j _ => hev0 (C0 i j) ((ω' j).restrict K)
    rw [heq, zmod2_add_self]
  choose γ hγ using fun i : Fin s =>
    exists_sum_wedge1_of_restrict_iInf_ker_zero (m := 1) k q' _ (hβ_van_K i)
  have hsum_q' : ∑ b : Fin k, wedgeAlt (linToAlt1 (q' b))
      ((∑ i : Fin s, wedgeAlt (γ i b) (alt2ToAltForm (ω' i))) + σ' b) = 0 := by
    have hcsym0 : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω' i))
        (∑ j : Fin s, cMat i j • alt2ToAltForm (ω' j)) = 0 := by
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
          cMat p.1 p.2 • wedgeAlt (alt2ToAltForm (ω' p.1)) (alt2ToAltForm (ω' p.2)) = 0 :=
        Finset.sum_eq_zero fun p hp => by rw [(Finset.mem_filter.mp hp).2, wedgeAlt_self_eq_zero (by omega), smul_zero]
      have hsw : ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.2 < p.1),
          cMat p.1 p.2 • wedgeAlt (alt2ToAltForm (ω' p.1)) (alt2ToAltForm (ω' p.2)) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 < p.2),
          cMat p.1 p.2 • wedgeAlt (alt2ToAltForm (ω' p.1)) (alt2ToAltForm (ω' p.2)) :=
        Finset.sum_bij (fun p _ => (p.2, p.1))
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
          (fun p _ => by dsimp only; rw [hcMat_sym p.1 p.2, wedgeAlt_alt2_comm])
      rw [hdg, zero_add, hsw]; ext v; simp only [add_apply, zero_apply]; exact zmod2_add_self _
    have hβ_eq : ∀ i : Fin s, β' i =
        (∑ j : Fin s, cMat i j • alt2ToAltForm (ω' j)) +
        ∑ b : Fin k, wedgeAlt (linToAlt1 (q' b)) (γ i b) := fun i => by
      ext v
      have h1 := congrArg (fun f : AltFormOn V 2 => f v) (hγ i)
      simp only [add_apply] at h1 ⊢
      calc β' i v =
            (β' i v + (∑ j : Fin s, cMat i j • alt2ToAltForm (ω' j)) v) +
            (∑ j : Fin s, cMat i j • alt2ToAltForm (ω' j)) v := by
              rw [add_assoc, zmod2_add_self, add_zero]
        _ = (∑ j : Fin s, cMat i j • alt2ToAltForm (ω' j)) v +
            (∑ b : Fin k, wedgeAlt (linToAlt1 (q' b)) (γ i b)) v := by rw [h1, add_comm]
    let NV := finrank (ZMod 2) V
    let eV : V ≃ₗ[ZMod 2] (Fin NV → ZMod 2) := (Module.finBasis (ZMod 2) V).equivFun
    have hExt_eq : toExtAlg ((∑ b : Fin k, wedgeAlt (linToAlt1 (q' b))
        ((∑ i : Fin s, wedgeAlt (γ i b) (alt2ToAltForm (ω' i))) + σ' b)).compLinearMap eV.symm.toLinearMap) =
        toExtAlg ((∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω' i)) (β' i) +
         ∑ b : Fin k, wedgeAlt (linToAlt1 (q' b)) (σ' b)).compLinearMap eV.symm.toLinearMap) := by
      have hR_rew : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω' i)) (β' i) =
          ∑ i : Fin s, ∑ b : Fin k, wedgeAlt (alt2ToAltForm (ω' i)) (wedgeAlt (linToAlt1 (q' b)) (γ i b)) := by
        simp_rw [hβ_eq, wedgeAlt_add_right, Finset.sum_add_distrib, hcsym0, zero_add, wedgeAlt_sum_right]
      rw [hR_rew]
      have hL : (∑ b : Fin k, wedgeAlt (linToAlt1 (q' b))
          ((∑ i : Fin s, wedgeAlt (γ i b) (alt2ToAltForm (ω' i))) + σ' b)).compLinearMap eV.symm.toLinearMap =
          (∑ b : Fin k, ∑ i : Fin s, wedgeAlt ((linToAlt1 (q' b)).compLinearMap eV.symm.toLinearMap)
            (wedgeAlt ((γ i b).compLinearMap eV.symm.toLinearMap) ((alt2ToAltForm (ω' i)).compLinearMap eV.symm.toLinearMap))) +
          (∑ b : Fin k, wedgeAlt ((linToAlt1 (q' b)).compLinearMap eV.symm.toLinearMap)
            ((σ' b).compLinearMap eV.symm.toLinearMap)) := by
        simp_rw [wedgeAlt_add_right, Finset.sum_add_distrib, wedgeAlt_sum_right]
        ext v; simp only [AlternatingMap.compLinearMap_apply, add_apply, altFormOn_sum_apply]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
          have h1 := congrArg (fun f : AltFormOn (Fin NV → ZMod 2) 4 => f v)
            (wedgeAlt_compLinearMap eV.symm.toLinearMap (linToAlt1 (q' b)) (wedgeAlt (γ i b) (alt2ToAltForm (ω' i))))
          rw [wedgeAlt_compLinearMap] at h1; exact h1
        · refine Finset.sum_congr rfl fun b _ =>
            congrArg (fun f : AltFormOn (Fin NV → ZMod 2) 4 => f v)
              (wedgeAlt_compLinearMap eV.symm.toLinearMap (linToAlt1 (q' b)) (σ' b))
      have hR : ((∑ i : Fin s, ∑ b : Fin k, wedgeAlt (alt2ToAltForm (ω' i)) (wedgeAlt (linToAlt1 (q' b)) (γ i b))) +
          ∑ b : Fin k, wedgeAlt (linToAlt1 (q' b)) (σ' b)).compLinearMap eV.symm.toLinearMap =
          (∑ i : Fin s, ∑ b : Fin k, wedgeAlt ((alt2ToAltForm (ω' i)).compLinearMap eV.symm.toLinearMap)
            (wedgeAlt ((linToAlt1 (q' b)).compLinearMap eV.symm.toLinearMap) ((γ i b).compLinearMap eV.symm.toLinearMap))) +
          (∑ b : Fin k, wedgeAlt ((linToAlt1 (q' b)).compLinearMap eV.symm.toLinearMap)
            ((σ' b).compLinearMap eV.symm.toLinearMap)) := by
        ext v; simp only [AlternatingMap.compLinearMap_apply, add_apply, altFormOn_sum_apply]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
          have h1 := congrArg (fun f : AltFormOn (Fin NV → ZMod 2) 4 => f v)
            (wedgeAlt_compLinearMap eV.symm.toLinearMap (alt2ToAltForm (ω' i)) (wedgeAlt (linToAlt1 (q' b)) (γ i b)))
          rw [wedgeAlt_compLinearMap] at h1; exact h1
        · refine Finset.sum_congr rfl fun b _ =>
            congrArg (fun f : AltFormOn (Fin NV → ZMod 2) 4 => f v)
              (wedgeAlt_compLinearMap eV.symm.toLinearMap (linToAlt1 (q' b)) (σ' b))
      rw [hL, hR, toExtAlg_add, toExtAlg_add]
      refine congrArg₂ (· + ·) ?_ rfl
      rw [toExtAlg_sum, toExtAlg_sum]; simp_rw [toExtAlg_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by
        rw [toExtAlg_wedgeAlt, toExtAlg_wedgeAlt, toExtAlg_wedgeAlt, toExtAlg_wedgeAlt]; ring
    rw [hsyz4] at hExt_eq
    have hV0 : (∑ b : Fin k, wedgeAlt (linToAlt1 (q' b))
        ((∑ i : Fin s, wedgeAlt (γ i b) (alt2ToAltForm (ω' i))) + σ' b)).compLinearMap eV.symm.toLinearMap = 0 := by
      have h1 := congrArg (ofExtAlg 4) hExt_eq
      rw [ofExtAlg_toExtAlg] at h1; rw [h1]; ext v; simp [ofExtAlg, toExtAlg]
    ext v; have hv := congrArg (fun f : AltFormOn (Fin NV → ZMod 2) 4 => f (eV ∘ v)) hV0
    simpa [Function.comp_def] using hv
  let b0 : Fin k := ⟨0, hk⟩
  let ℓK : Fin s → K →ₗ[ZMod 2] ZMod 2 := fun i => (alt1ToLin (γ i b0)).comp K.subtype
  have hσ0_K : (σ' b0).compLinearMap K.subtype =
      ∑ i : Fin s, wedgeAlt (linToAlt1 (ℓK i)) (alt2ToAltForm ((ω' i).restrict K)) := by
    have hvan0 := restrict_iInf_ker_zero_of_sum_wedge1_zero q' hq_li _ hsum_q' b0
    ext x
    have hx := congrArg (fun f : AltFormOn K 3 => f x) hvan0
    simp only [AlternatingMap.compLinearMap_apply, add_apply, altFormOn_sum_apply, zero_apply] at hx ⊢
    have hsum_eq : (∑ i : Fin s, wedgeAlt (γ i b0) (alt2ToAltForm (ω' i)) (K.subtype ∘ x)) =
        ∑ i : Fin s, wedgeAlt (linToAlt1 (ℓK i)) (alt2ToAltForm ((ω' i).restrict K)) x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hw := wedgeAlt_compLinearMap K.subtype (γ i b0) (alt2ToAltForm (ω' i))
      have hwx := congrArg (fun f : AltFormOn K (1 + 2) => f x) hw
      have hγK : (γ i b0).compLinearMap K.subtype = linToAlt1 (ℓK i) := by
        rw [← linToAlt1_alt1ToLin (γ i b0)]; ext v; rfl
      have hωK : (alt2ToAltForm (ω' i)).compLinearMap K.subtype = alt2ToAltForm ((ω' i).restrict K) := rfl
      rw [hγK, hωK] at hwx; exact hwx
    have hx' : (∑ i : Fin s, wedgeAlt (γ i b0) (alt2ToAltForm (ω' i)) (K.subtype ∘ x)) +
        σ' b0 (K.subtype ∘ x) = 0 := hx
    rw [hsum_eq] at hx'
    have hsolve : ∀ a b : ZMod 2, a + b = 0 → b = a := fun a b h => by
      calc b = (a + b) + a := by rw [add_comm a b, add_assoc, zmod2_add_self, add_zero]
        _ = a := by rw [h, zero_add]
    exact hsolve _ _ hx'
  have hK_dim_ge : 4 * s + 2 ≤ finrank (ZMod 2) K := by
    let c0 : Fin s → ZMod 2 := Pi.single ⟨0, hs⟩ (1 : ZMod 2)
    have hc : c0 ≠ 0 := fun h => by have := congrFun h ⟨0, hs⟩; simp [c0] at this
    have h1 := hrk_K c0 hc
    let B0 : K →ₗ[ZMod 2] K →ₗ[ZMod 2] ZMod 2 := ∑ i : Fin s, c0 i • ((ω' i).restrict K).bilin
    have h2 : finrank (ZMod 2) (LinearMap.range B0) ≤ finrank (ZMod 2) K := LinearMap.finrank_range_le B0
    dsimp only [B0] at h2; omega
  let eK0 : K ≃ₗ[ZMod 2] (Fin (finrank (ZMod 2) K) → ZMod 2) := (Module.finBasis (ZMod 2) K).equivFun
  let ℓCoord : Fin s → (Fin (finrank (ZMod 2) K) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    fun i => (ℓK i).comp eK0.symm.toLinearMap
  let Wker0 : Submodule (ZMod 2) (Fin (finrank (ZMod 2) K) → ZMod 2) :=
    ⨅ i : Fin s, LinearMap.ker (ℓCoord i)
  have hker_pos : 0 < finrank (ZMod 2) Wker0 := by
    have hcod := codim_iInf_ker_le ℓCoord
    rw [Module.finrank_fin_fun] at hcod
    dsimp only [Wker0]; omega
  obtain ⟨w0, hw0ne⟩ := Module.finrank_pos_iff_exists_ne_zero (R := ZMod 2) |>.mp hker_pos
  let wK : K := eK0.symm w0.1
  have hwK_ne : wK ≠ 0 := fun h0 => hw0ne (Subtype.ext (by
    have := congrArg eK0 h0; simpa [wK] using this))
  have hwK_ker : ∀ i : Fin s, ℓK i wK = 0 := fun i => (Submodule.mem_iInf _).mp w0.2 i
  refine ⟨K, wK, hK_cod, hwK_ne, ?_⟩
  have hrk_K_w := finrank_range_contract_sum_wedge12_le ℓK (fun i => (ω' i).restrict K) wK hwK_ker
  have hbilin_eq : restrictBilin (contractAlt3 (σ' b0) wK.1).bilin K =
      (contractAlt3 (∑ i : Fin s, wedgeAlt (linToAlt1 (ℓK i)) (alt2ToAltForm ((ω' i).restrict K))) wK).bilin := by
    ext a b
    have h := congrArg (fun f : AltFormOn K 3 => f ![wK, a, b]) hσ0_K
    have hf : (K.subtype ∘ ![wK, a, b]) = ![wK.1, a.1, b.1] := by ext i; fin_cases i <;> rfl
    change σ' b0 ![wK.1, a.1, b.1] = _
    rw [← hf]; exact h
  rw [hbilin_eq]; exact hrk_K_w

end FrontBMultiFormPositive

end MultiformCubicKoszul.Proofs
