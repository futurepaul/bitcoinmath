module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic
public import RhoFloor.Frontier.Track23
public import RhoFloor.Frontier.Track30
public import RhoFloor.Frontier.Track35
public import RhoFloor.Frontier.Track36
public import RhoFloor.Frontier.Track39
public import RhoFloor.Frontier.Track42SingleForm

/-!
# Track 42 (Part II): Multi-Form Cubic × Cubic Koszul Rigidity (`Λ³ ∧ Λ³ → Λ⁶` at `9 s² + 9 s + 2`),
  Zero-Cut `Λ¹ ∧ Λ³ → Λ⁴` (`2s + 2`) & `Λ² ∧ Λ³ → Λ⁵` (`6s + 2`), and Universal All-`s`
  Galois `6s` Obstruction Family on `(𝔽_{2^{3s}})³ ≅ 𝔽₂^{9s}`
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track42

open scoped BigOperators Matrix
open Module Submodule
open RhoFloor.Frontier.Track23
open RhoFloor.Frontier.Track30
open RhoFloor.Frontier.Track35
open RhoFloor.Frontier.Track36
open RhoFloor.Frontier.Track39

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
private lemma finrank_range_contract_sum_wedge12_le {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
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
private def alt1ToLin {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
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

private lemma linToAlt1_alt1ToLin {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : AltFormOn E 1) : linToAlt1 (alt1ToLin f) = f := by
  ext v; change f ![v 0] = f v; congr 1; ext i; rw [Fin.eq_zero i]; rfl

/-- Helper (Part 1 of hyperplane collapse): shifts `ζ_b` into `p ∧ q_b`, applies Track 39 (`k = 3`)
on `F' = ker p`, and cancels `p` to yield a degree-4 syzygy on `F'` with `q_b|_{F'}` linearly independent! -/
private lemma hyperplane_collapse_step1_cancel_p {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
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

/-- Multi-form degree-6 exterior multiplication `u ↦ ∑_i τ_i ∧ u_i` from `(Λ³(E))^s` to `Λ⁶(E)`. -/
def multiWedgeAlt3 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s : ℕ}
    (τ : Fin s → AltFormOn E 3) : (Fin s → AltFormOn E 3) →ₗ[ZMod 2] AltFormOn E 6 where
  toFun u := ∑ i : Fin s, wedgeAlt (τ i) (u i)
  map_add' u₁ u₂ := by
    simp only [Pi.add_apply, wedgeAlt_add_right, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, RingHom.id_apply, wedgeAlt_smul_right, Finset.smul_sum]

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

end FrontBMultiFormPositive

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

end RhoFloor.Frontier.Track42
