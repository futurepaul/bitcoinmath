module

public import MultiformCubicKoszul.ConstDegDCollapse

/-!
# Front C: Cubic × Cubic Degree-6 Rigidity (`Λ³ ∧ Λ³ → Λ⁶`)

Exact `(3, 3)` degree-6 Boolean bridge (`f2DerivIter_six_cubic_mul_cubic`), universal `4 ≤ N ≤ 9`
impossibility wall (`cubic_wedge_cubic_wall_4_to_9`), explicit 4-dimensional `AG(2, 3)` Cartan
isotropic subspace in `Λ³(𝔽₂^9)` (`ag23_cartan_isotropic_4dim_f2_9`), universal contraction-rank
`≥ 22` Koszul rigidity (`cubic_wedge_cubic_koszul_rigidity`, `cubic_mul_cubic_deg5_koszul_rigidity`),
and infinite non-vacuity Galois `coord_0(det)` family on `(GaloisField 2 m)^3`
(`galois_det3_contraction_rank_exact`, `galois_det3_koszul_rigidity_all_m_ge_11`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiformCubicKoszul.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-! ============================================================================
    SECTION 4 (FRONT C): CUBIC × CUBIC DEGREE-6 RIGIDITY (`Λ³ ∧ Λ³ → Λ⁶`),
    UNIVERSAL `4 ≤ N ≤ 9` IMPOSSIBILITY WALL, `AG(2, 3)` 4-DIM CARTAN SUBSPACE,
    CONTRACTION-RANK RIGIDITY AT `22`, AND INFINITE GALOIS `coord_0(det)` FAMILY
    ============================================================================ -/

section FrontCCubicWedgeCubic

/-- **Exact `(3, 3)` Cubic × Cubic Degree-6 Boolean Derivative Bridge:** -/
theorem f2DerivIter_six_cubic_mul_cubic {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {f g : E → ZMod 2} (hf : IsDegLe 3 f) (hg : IsDegLe 3 g) (dirs : Fin 6 → E) (x : E) :
    f2DerivIter dirs (fun z => f z * g z) x = wedgeAlt (topFormOn 3 f hf) (topFormOn 3 g hg) dirs :=
  f2DerivIter_mul_eq_wedgeAlt (p := 3) (q := 3) hf hg dirs x


private lemma alt3_add_0 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (τ : AltFormOn E 3) (v₁ v₂ x y : E) :
    τ ![v₁ + v₂, x, y] = τ ![v₁, x, y] + τ ![v₂, x, y] := by
  have h := τ.map_update_add ![v₁, x, y] 0 v₁ v₂
  have h1 : Function.update ![v₁, x, y] 0 (v₁ + v₂) = ![v₁ + v₂, x, y] := by ext i; fin_cases i <;> rfl
  have h2 : Function.update ![v₁, x, y] 0 v₁ = ![v₁, x, y] := by ext i; fin_cases i <;> rfl
  have h3 : Function.update ![v₁, x, y] 0 v₂ = ![v₂, x, y] := by ext i; fin_cases i <;> rfl
  rw [h1, h2, h3] at h; exact h

private lemma alt3_zero_0 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (τ : AltFormOn E 3) (x y : E) :
    τ ![0, x, y] = 0 := by
  have h := τ.map_update_smul ![0, x, y] 0 0 0
  have h1 : Function.update ![0, x, y] 0 ((0 : ZMod 2) • (0 : E)) = ![0, x, y] := by ext i; fin_cases i <;> simp
  have h2 : Function.update ![0, x, y] 0 0 = ![0, x, y] := by ext i; fin_cases i <;> simp
  rw [h1, h2, zero_smul] at h; exact h


lemma wedgeAlt_self_three {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (τ : AltFormOn E 3) : wedgeAlt τ τ = 0 := by
  let e : E ≃ₗ[ZMod 2] (Fin (finrank (ZMod 2) E) → ZMod 2) := (Module.finBasis (ZMod 2) E).equivFun; let τF := τ.compLinearMap e.symm.toLinearMap
  have h0 : wedgeAlt τF τF = 0 := by
    have hE : toExtAlg (wedgeAlt τF τF) = 0 := by rw [toExtAlg_wedgeAlt]; exact ExtAlg.mul_self_of_isHomog_pos (by omega) (toExtAlg_isHomog τF)
    rw [← ofExtAlg_toExtAlg (wedgeAlt τF τF), hE]; ext v; simp [ofExtAlg]
  ext v; have h1 := congrArg (fun f : AltFormOn E 6 => f v) (wedgeAlt_compLinearMap e.toLinearMap τF τF)
  have hτF : τF.compLinearMap e.toLinearMap = τ := by ext w; simp [τF]
  rw [hτF, h0] at h1; simpa using h1.symm

/-- **FRONT C WALL — Universal `4 ≤ N ≤ 9` Impossibility Wall (`dim ker(τ ∧ ·) ≥ 2`):**
For EVERY `4 ≤ N ≤ 9` and EVERY nonzero 3-form `τ ∈ Λ³(𝔽₂^N)`, `ker(τ ∧ · : Λ³ → Λ⁶)` has dimension `≥ 2`
(combinatorial `C(N,3) - C(N,6) ≥ 2` for `4 ≤ N ≤ 8`; alternating 9-form pairing parity on `𝔽₂^9` for `N = 9`)!
(Note: at `N = 3`, `dim Λ³(𝔽₂^3) = 1` so `ker = Λ³` has dim `1` trivially; for `N ≤ 2`, `Λ³ = 0`.) -/
theorem cubic_wedge_cubic_wall_4_to_9 {N : ℕ} (hN4 : 4 ≤ N) (hN9 : N ≤ 9)
    (τ : AltFormOn (Fin N → ZMod 2) 3) (hτ : τ ≠ 0) :
    2 ≤ finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) := by
  have : FiniteDimensional (ZMod 2) (AltFormOn (Fin N → ZMod 2) 3) := finiteDimensional_altFormOn 3; have : FiniteDimensional (ZMod 2) (AltFormOn (Fin N → ZMod 2) 6) := finiteDimensional_altFormOn 6
  have hdim3 : finrank (ZMod 2) (AltFormOn (Fin N → ZMod 2) 3) = Nat.choose N 3 := by rw [finrank_altFormOn, Module.finrank_fin_fun]
  have hdim6 : finrank (ZMod 2) (AltFormOn (Fin N → ZMod 2) 6) = Nat.choose N 6 := by rw [finrank_altFormOn, Module.finrank_fin_fun]
  by_cases h9 : N = 9
  · subst h9
    let B : AltFormOn (Fin 9 → ZMod 2) 3 →ₗ[ZMod 2] AltFormOn (Fin 9 → ZMod 2) 3 →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun u =>
          { toFun := fun v => (toExtAlg τ * toExtAlg u * toExtAlg v).coeff Finset.univ
            map_add' := fun v₁ v₂ => by rw [toExtAlg_add, mul_add]; rfl
            map_smul' := fun c v => by rw [toExtAlg_smul, ExtAlg.mul_smul_comm']; rfl }
        map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
          change (toExtAlg τ * toExtAlg (u₁ + u₂) * toExtAlg v).coeff Finset.univ = (toExtAlg τ * toExtAlg u₁ * toExtAlg v).coeff Finset.univ + (toExtAlg τ * toExtAlg u₂ * toExtAlg v).coeff Finset.univ
          rw [toExtAlg_add, mul_add, ExtAlg.add_mul']; rfl
        map_smul' := fun c u => LinearMap.ext fun v => by
          change (toExtAlg τ * toExtAlg (c • u) * toExtAlg v).coeff Finset.univ = c * (toExtAlg τ * toExtAlg u * toExtAlg v).coeff Finset.univ
          rw [toExtAlg_smul, ExtAlg.mul_smul_comm', ExtAlg.smul_mul_assoc']; rfl }
    have hBalt : ∀ u, B u u = 0 := fun u => by
      change (toExtAlg τ * toExtAlg u * toExtAlg u).coeff Finset.univ = 0; rw [ExtAlg.mul_assoc', ExtAlg.mul_self_of_isHomog_pos (by omega) (toExtAlg_isHomog u), mul_zero]; rfl
    have hker_eq : LinearMap.ker B = LinearMap.ker (wedgeLeftAlt3 τ) := by
      ext u; simp only [LinearMap.mem_ker, wedgeLeftAlt3, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro hBu
        have hExt0 : toExtAlg (wedgeAlt τ u) = 0 := by
          ext S; by_cases hSc : S.card = 6
          · let v : AltFormOn (Fin 9 → ZMod 2) 3 := ofExtAlg 3 (ExtAlg.basisElem Sᶜ)
            have hScc : Sᶜ.card = 3 := by have := Finset.card_compl S; simp at this; omega
            have hv : toExtAlg v = ExtAlg.basisElem Sᶜ := toExtAlg_ofExtAlg (by rw [← hScc]; exact ExtAlg.isHomog_basisElem Sᶜ)
            have h0 : (toExtAlg τ * toExtAlg u * ExtAlg.basisElem Sᶜ).coeff Finset.univ = 0 := by rw [← hv]; exact LinearMap.congr_fun hBu v
            have hsdiff : Finset.univ \ Sᶜ = S := by ext i; simp
            rw [toExtAlg_wedgeAlt]
            have hcoeff : (toExtAlg τ * toExtAlg u * ExtAlg.basisElem Sᶜ).coeff Finset.univ = (toExtAlg τ * toExtAlg u).coeff S := by rw [ExtAlg.mul_comm', ExtAlg.basisElem_mul_coeff]; simp [hsdiff]
            rwa [hcoeff] at h0
          · by_contra hne; exact hSc (toExtAlg_isHomog (wedgeAlt τ u) S hne)
        rw [← ofExtAlg_toExtAlg (wedgeAlt τ u), hExt0]; ext v; simp [ofExtAlg]
      · intro h0; ext v; change (toExtAlg τ * toExtAlg u * toExtAlg v).coeff Finset.univ = 0
        rw [← toExtAlg_wedgeAlt, h0, show toExtAlg (0 : AltFormOn (Fin 9 → ZMod 2) 6) = 0 from by ext U; simp [toExtAlg], zero_mul]; rfl
    have h84 : Nat.choose 9 3 = 84 := by decide
    have heven_rg : Even (finrank (ZMod 2) (LinearMap.range B)) := even_finrank_range_alternating 84 (by rw [hdim3, h84]) B hBalt
    have hrn := LinearMap.finrank_range_add_finrank_ker B; rw [hdim3, h84, hker_eq] at hrn
    have hpos : 0 < finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨(⟨τ, wedgeAlt_self_three τ⟩ : LinearMap.ker (wedgeLeftAlt3 τ)), fun h => hτ (congrArg Subtype.val h)⟩
    rcases heven_rg with ⟨k, hk⟩; omega
  · have hrn := LinearMap.finrank_range_add_finrank_ker (wedgeLeftAlt3 τ)
    have hrg : finrank (ZMod 2) (LinearMap.range (wedgeLeftAlt3 τ)) ≤ Nat.choose N 6 := le_trans (Submodule.finrank_le _) (le_of_eq hdim6)
    have hN8 : N ≤ 8 := by omega
    clear hN9 h9
    have hgap : Nat.choose N 6 + 2 ≤ Nat.choose N 3 := by interval_cases N <;> decide
    omega

private def ag23Lines : Fin 4 → Fin 3 → Finset (Fin 9) := ![![{0, 1, 2}, {3, 4, 5}, {6, 7, 8}], ![{0, 3, 6}, {1, 4, 7}, {2, 5, 8}], ![{0, 4, 8}, {1, 5, 6}, {2, 3, 7}], ![{0, 5, 7}, {1, 3, 8}, {2, 4, 6}]]

/-- **FRONT C EXPLICIT WITNESS — 4-Dimensional `AG(2, 3)` Cartan Isotropic Subspace in `Λ³(𝔽₂^9)`:** -/
theorem ag23_cartan_isotropic_4dim_f2_9 :
    ∃ τ : Fin 4 → AltFormOn (Fin 9 → ZMod 2) 3,
      LinearIndependent (ZMod 2) τ ∧ ∀ a b : Fin 4, wedgeAlt (τ a) (τ b) = 0 := by
  have hcard : ∀ a r, (ag23Lines a r).card = 3 := by decide
  have hhom : ∀ a, ExtAlg.IsHomog 3 (∑ r : Fin 3, ExtAlg.basisElem (ag23Lines a r)) := fun a =>
    ExtAlg.isHomog_sum Finset.univ _ fun r _ => by rw [← hcard a r]; exact ExtAlg.isHomog_basisElem (ag23Lines a r)
  let τ : Fin 4 → AltFormOn (Fin 9 → ZMod 2) 3 := fun a => ofExtAlg 3 (∑ r : Fin 3, ExtAlg.basisElem (ag23Lines a r))
  have hto : ∀ a, toExtAlg (τ a) = ∑ r : Fin 3, ExtAlg.basisElem (ag23Lines a r) := fun a => toExtAlg_ofExtAlg (hhom a)
  have hsum_id : ∀ a b : Fin 4, (∑ r : Fin 3, (ExtAlg.basisElem (ag23Lines a r)).coeff (ag23Lines b 0)) = if a = b then 1 else 0 := by decide
  have hnd : ∀ a b : Fin 4, a ≠ b → ∀ r₁ r₂ : Fin 3, ¬ Disjoint (ag23Lines a r₁) (ag23Lines b r₂) := by decide
  refine ⟨τ, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc b
    have hcoeff := congrArg (fun f : AltFormOn (Fin 9 → ZMod 2) 3 => (toExtAlg f).coeff (ag23Lines b 0)) hc
    rw [toExtAlg_sum, ExtAlg.coeff_sum, show (toExtAlg (0 : AltFormOn (Fin 9 → ZMod 2) 3)).coeff (ag23Lines b 0) = 0 from by simp [toExtAlg]] at hcoeff
    have hdiag : ∀ a : Fin 4, (toExtAlg (c a • τ a)).coeff (ag23Lines b 0) = if a = b then c a else 0 := fun a => by
      rw [toExtAlg_smul, hto a]; change c a * (∑ r : Fin 3, ExtAlg.basisElem (ag23Lines a r)).coeff (ag23Lines b 0) = _; rw [ExtAlg.coeff_sum, hsum_id a b]; split_ifs <;> simp
    simp_rw [hdiag] at hcoeff; simpa using hcoeff
  · intro a b
    have hExt : toExtAlg (wedgeAlt (τ a) (τ b)) = 0 := by
      rw [toExtAlg_wedgeAlt, hto a, hto b]
      by_cases hab : a = b
      · subst hab; exact ExtAlg.mul_self_of_isHomog_pos (by omega) (hhom a)
      · rw [Finset.sum_mul]; refine Finset.sum_eq_zero fun r₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun r₂ _ => ?_; rw [ExtAlg.basisElem_mul_basisElem]; simp [hnd a b hab r₁ r₂]
    rw [← ofExtAlg_toExtAlg (wedgeAlt (τ a) (τ b)), hExt]; ext v; simp [ofExtAlg]

private lemma orderEmbOfFin_eq_of_strictMono {n k : ℕ} {S : Finset (Fin n)} (hS : S.card = k)
    (f : Fin k → Fin n) (hf : StrictMono f) (hmem : ∀ i, f i ∈ S) (i : Fin k) :
    S.orderEmbOfFin hS i = f i :=
  congrArg (fun φ : Fin k ↪o Fin n => φ i)
    (Finset.orderEmbOfFin_unique' hS (f := OrderEmbedding.ofStrictMono f hf) hmem).symm

private lemma sm1 {n : ℕ} (a : Fin n) : StrictMono ![a] :=
  fun i j h => by fin_cases i; fin_cases j; exact absurd h (lt_irrefl _)

private lemma sm2 {n : ℕ} {a b : Fin n} (h : a < b) : StrictMono ![a, b] :=
  fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact h

private lemma sm3 {n : ℕ} {a b c : Fin n} (h1 : a < b) (h2 : b < c) : StrictMono ![a, b, c] :=
  fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact h1 | exact h2 | exact lt_trans h1 h2

private lemma alt3_cons_insert0 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (v : E) (w : Fin 5 → E) (T : Finset (Fin 5)) (hT : T.card = 2)
    (hI : (insert (0 : Fin 6) (T.map (Fin.succEmb 5))).card = 3) (A : AltFormOn E 3) :
    A (fun a : Fin 3 => Fin.cons (α := fun _ => E) v w ((insert 0 (T.map (Fin.succEmb 5))).orderEmbOfFin hI a)) =
      (alt2ToAltForm (contractAlt3 A v)) (fun a : Fin 2 => w (T.orderEmbOfFin hT a)) := by
  let fEmb : Fin 3 → Fin 6 := Fin.cons 0 (Fin.succ ∘ T.orderEmbOfFin hT)
  have hfMono : StrictMono fEmb := fun a b hab => by
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | exact Fin.succ_pos _
            | exact Fin.succ_lt_succ_iff.mpr ((T.orderEmbOfFin hT).strictMono (by decide))
  have hmem : ∀ r : Fin 3, fEmb r ∈ insert (0 : Fin 6) (T.map (Fin.succEmb 5)) := fun r => by
    refine Fin.cases (Finset.mem_insert_self _ _) (fun r' => Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, T.orderEmbOfFin_mem hT r', rfl⟩)) r
  have hfun : (fun a : Fin 3 => Fin.cons (α := fun _ => E) v w ((insert 0 (T.map (Fin.succEmb 5))).orderEmbOfFin hI a)) =
      ![v, w (T.orderEmbOfFin hT 0), w (T.orderEmbOfFin hT 1)] := by
    funext a; rw [orderEmbOfFin_eq_of_strictMono hI fEmb hfMono hmem a]; fin_cases a <;> rfl
  rw [hfun]; rfl

private lemma alt3_cons_mapSucc {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (v : E) (w : Fin 5 → E) (U : Finset (Fin 5)) (hU : U.card = 3)
    (hM : (U.map (Fin.succEmb 5)).card = 3) (A : AltFormOn E 3) :
    A (fun a : Fin 3 => Fin.cons (α := fun _ => E) v w ((U.map (Fin.succEmb 5)).orderEmbOfFin hM a)) =
      A (fun a : Fin 3 => w (U.orderEmbOfFin hU a)) := by
  have hfMono : StrictMono (Fin.succ ∘ U.orderEmbOfFin hU) := fun _ _ h => Fin.succ_lt_succ_iff.mpr ((U.orderEmbOfFin hU).strictMono h)
  have hmem : ∀ r : Fin 3, (Fin.succ ∘ U.orderEmbOfFin hU) r ∈ U.map (Fin.succEmb 5) := fun r => Finset.mem_map.mpr ⟨_, U.orderEmbOfFin_mem hU r, rfl⟩
  exact congrArg A (funext fun a => by rw [orderEmbOfFin_eq_of_strictMono hM _ hfMono hmem a]; rfl)

private lemma orderEmbOfFin_congr {n k : ℕ} {S T : Finset (Fin n)} (hEq : S = T) (hS : S.card = k) (hT : T.card = k) (a : Fin k) :
    S.orderEmbOfFin hS a = T.orderEmbOfFin hT a := by subst hEq; rfl

private lemma fin5_insert0_compl (T : Finset (Fin 5)) :
    (insert (0 : Fin 6) (T.map (Fin.succEmb 5)))ᶜ = Tᶜ.map (Fin.succEmb 5) := by
  have hse : ∀ a : Fin 5, Fin.succEmb 5 a = a.succ := fun _ => rfl; ext i; refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Finset.mem_compl, Finset.mem_insert, true_or, not_true_eq_false, Finset.mem_map, hse, Fin.succ_ne_zero, and_false, exists_false]
  · simp only [Finset.mem_compl, Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map, hse, Fin.succ_inj, exists_eq_right]

private lemma fin5_mapSucc_compl (T : Finset (Fin 5)) :
    (Tᶜ.map (Fin.succEmb 5))ᶜ = insert (0 : Fin 6) (T.map (Fin.succEmb 5)) := by
  rw [← fin5_insert0_compl T, compl_compl]

private lemma sum_wedge33_in {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (τ u : AltFormOn E 3) (v : E) (w : Fin 5 → E) :
    (∑ T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2,
      if h : T.card = 2 then
        (alt2ToAltForm (contractAlt3 τ v)) (fun a => w (T.orderEmbOfFin h a)) *
        u (fun b => w (Tᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 3) h) b))
      else 0) =
    ∑ S ∈ ((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun S => (0 : Fin 6) ∈ S),
      if h : S.card = 3 then
        τ (fun a => Fin.cons (α := fun _ => E) v w (S.orderEmbOfFin h a)) *
        u (fun b => Fin.cons (α := fun _ => E) v w (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 3) (q := 3) h) b))
      else 0 := by
  have hse : ∀ a : Fin 5, Fin.succEmb 5 a = a.succ := fun _ => rfl
  have hnotmem : ∀ T : Finset (Fin 5), (0 : Fin 6) ∉ T.map (Fin.succEmb 5) := fun T h => by
    rcases Finset.mem_map.mp h with ⟨j, _, hj⟩; exact Fin.succ_ne_zero j hj
  refine Finset.sum_bij (fun T _ => insert (0 : Fin 6) (T.map (Fin.succEmb 5)))
    (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_insert_of_notMem (hnotmem T), Finset.card_map, (Finset.mem_powersetCard.mp hT).2]⟩, Finset.mem_insert_self _ _⟩)
    (fun T₁ _ T₂ _ hEq => by
      ext j; have := congrArg (fun S => j.succ ∈ S) hEq; simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map, hse, Fin.succ_inj, exists_eq_right] at this
      exact eq_iff_iff.mp this)
    (fun S hS => by
      let T := Finset.univ.filter fun j : Fin 5 => j.succ ∈ S
      have hST : insert (0 : Fin 6) (T.map (Fin.succEmb 5)) = S := by
        ext i; refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Finset.mem_insert, true_or, true_iff]; exact (Finset.mem_filter.mp hS).2
        · simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map, hse, Fin.succ_inj, exists_eq_right, T, Finset.mem_filter, Finset.mem_univ, true_and]
      have hTc : T.card = 2 := by have := congrArg Finset.card hST; rw [Finset.card_insert_of_notMem (hnotmem T), Finset.card_map, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2] at this; omega
      exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTc⟩, hST⟩)
    (fun T hT => by
      have hTc : T.card = 2 := (Finset.mem_powersetCard.mp hT).2
      have hI : (insert (0 : Fin 6) (T.map (Fin.succEmb 5))).card = 3 := by rw [Finset.card_insert_of_notMem (hnotmem T), Finset.card_map, hTc]
      have hTcc : Tᶜ.card = 3 := card_compl_of_card_eq (p := 2) (q := 3) hTc
      have hM : (Tᶜ.map (Fin.succEmb 5)).card = 3 := by rw [Finset.card_map, hTcc]
      simp only [hTc, hI, ↓reduceDIte]; rw [alt3_cons_insert0 v w T hTc hI τ]; congr 1; rw [← alt3_cons_mapSucc v w Tᶜ hTcc hM u]
      exact congrArg u (funext fun a => congrArg (Fin.cons (α := fun _ => E) v w)
        (orderEmbOfFin_congr (fin5_insert0_compl T).symm hM (card_compl_of_card_eq (p := 3) (q := 3) hI) a)))

private lemma sum_wedge33_out {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (τ u : AltFormOn E 3) (v : E) (w : Fin 5 → E) :
    (∑ T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2,
      if h : T.card = 2 then
        (alt2ToAltForm (contractAlt3 u v)) (fun a => w (T.orderEmbOfFin h a)) *
        τ (fun b => w (Tᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 3) h) b))
      else 0) =
    ∑ S ∈ ((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun S => (0 : Fin 6) ∉ S),
      if h : S.card = 3 then
        τ (fun a => Fin.cons (α := fun _ => E) v w (S.orderEmbOfFin h a)) *
        u (fun b => Fin.cons (α := fun _ => E) v w (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 3) (q := 3) h) b))
      else 0 := by
  have hse : ∀ a : Fin 5, Fin.succEmb 5 a = a.succ := fun _ => rfl
  have hnotmem : ∀ T : Finset (Fin 5), (0 : Fin 6) ∉ T.map (Fin.succEmb 5) := fun T h => by
    rcases Finset.mem_map.mp h with ⟨j, _, hj⟩; exact Fin.succ_ne_zero j hj
  refine Finset.sum_bij (fun T _ => Tᶜ.map (Fin.succEmb 5))
    (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_map]; exact card_compl_of_card_eq (p := 2) (q := 3) (Finset.mem_powersetCard.mp hT).2⟩, hnotmem Tᶜ⟩)
    (fun T₁ _ T₂ _ hEq => by
      ext j; have := congrArg (fun S => j.succ ∈ S) hEq; simp only [Finset.mem_map, hse, Fin.succ_inj, exists_eq_right, Finset.mem_compl] at this
      exact not_iff_not.mp (eq_iff_iff.mp this))
    (fun S hS => by
      let T := Finset.univ.filter fun j : Fin 5 => j.succ ∉ S
      have hST : Tᶜ.map (Fin.succEmb 5) = S := by
        ext i; refine Fin.cases ?_ (fun j => ?_) i
        · exact iff_of_false (hnotmem Tᶜ) (Finset.mem_filter.mp hS).2
        · simp only [Finset.mem_map, hse, Fin.succ_inj, exists_eq_right, Finset.mem_compl, T, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      have hTc : T.card = 2 := by
        have h1 := congrArg Finset.card hST; rw [Finset.card_map, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2] at h1; have h2 := Finset.card_compl T; rw [Fintype.card_fin] at h2; omega
      exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTc⟩, hST⟩)
    (fun T hT => by
      have hTc : T.card = 2 := (Finset.mem_powersetCard.mp hT).2; have hTcc : Tᶜ.card = 3 := card_compl_of_card_eq (p := 2) (q := 3) hTc
      have hM : (Tᶜ.map (Fin.succEmb 5)).card = 3 := by rw [Finset.card_map, hTcc]
      have hI : (insert (0 : Fin 6) (T.map (Fin.succEmb 5))).card = 3 := by rw [Finset.card_insert_of_notMem (hnotmem T), Finset.card_map, hTc]
      simp only [hTc, hM, ↓reduceDIte]; rw [mul_comm, alt3_cons_mapSucc v w Tᶜ hTcc hM τ]; congr 1; rw [← alt3_cons_insert0 v w T hTc hI u]
      exact congrArg u (funext fun a => congrArg (Fin.cons (α := fun _ => E) v w)
        (orderEmbOfFin_congr (fin5_mapSucc_compl T).symm hI (card_compl_of_card_eq (p := 3) (q := 3) hM) a)))

/-- Interior contraction identity for `(3, 3)` syzygies: `τ ∧ u = 0 ⇒ (ι_v τ) ∧ u + (ι_v u) ∧ τ = 0`. -/
lemma contractAlt3_wedge33_eq_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (τ u : AltFormOn E 3) (h0 : wedgeAlt τ u = 0) (v : E) :
    wedgeAlt (alt2ToAltForm (contractAlt3 τ v)) u + wedgeAlt (alt2ToAltForm (contractAlt3 u v)) τ = 0 := by
  ext w; have hev : wedgeAlt τ u (Fin.cons (α := fun _ => E) v w) = 0 := congrArg (fun f : AltFormOn E 6 => f (Fin.cons (α := fun _ => E) v w)) h0
  rw [wedgeAlt_apply] at hev; let P6 := (Finset.univ : Finset (Fin 6)).powersetCard 3; let P5 := (Finset.univ : Finset (Fin 5)).powersetCard 2
  let t6 : Finset (Fin 6) → ZMod 2 := fun S =>
    if h : S.card = 3 then
      τ (fun a => Fin.cons (α := fun _ => E) v w (S.orderEmbOfFin h a)) *
      u (fun b => Fin.cons (α := fun _ => E) v w (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 3) (q := 3) h) b))
    else 0
  have h6 : ∑ S ∈ P6, t6 S = 0 := by
    rw [← hev, ← Finset.sum_attach P6 t6]
    exact Finset.sum_congr rfl fun S _ => by simp only [t6, (Finset.mem_powersetCard.mp S.2).2, ↓reduceDIte]
  have h5a : wedgeAlt (alt2ToAltForm (contractAlt3 τ v)) u w =
      ∑ S ∈ P6.filter (fun S => (0 : Fin 6) ∈ S), t6 S := by
    rw [← sum_wedge33_in τ u v w, wedgeAlt_apply, ← Finset.sum_attach P5]
    exact Finset.sum_congr rfl fun T _ => by simp only [(Finset.mem_powersetCard.mp T.2).2, ↓reduceDIte]
  have h5b : wedgeAlt (alt2ToAltForm (contractAlt3 u v)) τ w =
      ∑ S ∈ P6.filter (fun S => (0 : Fin 6) ∉ S), t6 S := by
    rw [← sum_wedge33_out τ u v w, wedgeAlt_apply, ← Finset.sum_attach P5]
    exact Finset.sum_congr rfl fun T _ => by simp only [(Finset.mem_powersetCard.mp T.2).2, ↓reduceDIte]
  have hsplit : P6 = P6.filter (fun S => (0 : Fin 6) ∈ S) ∪ P6.filter (fun S => (0 : Fin 6) ∉ S) := by ext S; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (P6.filter fun S => (0 : Fin 6) ∈ S) (P6.filter fun S => (0 : Fin 6) ∉ S) := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  change wedgeAlt (alt2ToAltForm (contractAlt3 τ v)) u w + wedgeAlt (alt2ToAltForm (contractAlt3 u v)) τ w = 0; rw [h5a, h5b, ← Finset.sum_union hdisj, ← hsplit, h6]

private lemma wedge12_apply_three {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ℓ : E →ₗ[ZMod 2] ZMod 2) (ω : Alt2FormOn E) (a₀ a₁ a₂ : E) :
    wedgeAlt (linToAlt1 ℓ) (alt2ToAltForm ω) ![a₀, a₁, a₂] =
      ℓ a₀ * ω.bilin a₁ a₂ + ℓ a₁ * ω.bilin a₀ a₂ + ℓ a₂ * ω.bilin a₀ a₁ := by
  rw [wedgeAlt_apply]
  have hP : (Finset.univ : Finset (Fin 3)).powersetCard 1 = {{0}, {1}, {2}} := by decide
  let t : Finset (Fin 3) → ZMod 2 := fun S =>
    if h : S.card = 1 then ℓ (![a₀, a₁, a₂] (S.orderEmbOfFin h 0)) *
      ω.bilin (![a₀, a₁, a₂] (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 1) (q := 2) h) 0))
        (![a₀, a₁, a₂] (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 1) (q := 2) h) 1)) else 0
  have hE : (∑ S ∈ ((Finset.univ : Finset (Fin 3)).powersetCard 1).attach, (linToAlt1 ℓ) (fun i => ![a₀, a₁, a₂] (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i)) *
        (alt2ToAltForm ω) (fun j => ![a₀, a₁, a₂] (S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 1) (q := 2) (Finset.mem_powersetCard.mp S.2).2) j))) =
      ∑ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard 1, t S := by
    conv_rhs => rw [← Finset.sum_attach]
    exact Finset.sum_congr rfl fun S _ => by simp [t, (Finset.mem_powersetCard.mp S.2).2, linToAlt1, alt2ToAltForm]
  rw [hE, hP, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have ht : ∀ (i j k : Fin 3) (hjk : j < k) (h : ({i} : Finset (Fin 3)).card = 1), (∀ r : Fin 1, ![i] r ∈ ({i} : Finset (Fin 3))) → (∀ r : Fin 2, ![j, k] r ∈ ({i} : Finset (Fin 3))ᶜ) →
      t {i} = ℓ (![a₀, a₁, a₂] i) * ω.bilin (![a₀, a₁, a₂] j) (![a₀, a₁, a₂] k) := fun i j k hjk h h1 h2 => by
    have e0 := orderEmbOfFin_eq_of_strictMono h ![i] (sm1 i) h1 0; have c0 := orderEmbOfFin_eq_of_strictMono (card_compl_of_card_eq (p := 1) (q := 2) h) ![j, k] (sm2 hjk) h2 0
    have c1 := orderEmbOfFin_eq_of_strictMono (card_compl_of_card_eq (p := 1) (q := 2) h) ![j, k] (sm2 hjk) h2 1; simp only [t, h, ↓reduceDIte, e0, c0, c1]; rfl
  rw [ht 0 1 2 (by decide) (by decide) (by decide) (by decide), ht 1 0 2 (by decide) (by decide) (by decide) (by decide), ht 2 0 1 (by decide) (by decide) (by decide) (by decide)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

private lemma wedge22_apply_four {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (A B : Alt2FormOn E) (a₀ a₁ a₂ a₃ : E) :
    wedgeAlt (alt2ToAltForm A) (alt2ToAltForm B) ![a₀, a₁, a₂, a₃] = A.bilin a₀ a₁ * B.bilin a₂ a₃ + A.bilin a₀ a₂ * B.bilin a₁ a₃ + A.bilin a₀ a₃ * B.bilin a₁ a₂ +
      A.bilin a₁ a₂ * B.bilin a₀ a₃ + A.bilin a₁ a₃ * B.bilin a₀ a₂ + A.bilin a₂ a₃ * B.bilin a₀ a₁ := by
  rw [wedgeAlt_apply]
  have hP : (Finset.univ : Finset (Fin 4)).powersetCard 2 = {{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}} := by decide
  let t : Finset (Fin 4) → ZMod 2 := fun S =>
    if h : S.card = 2 then A.bilin (![a₀, a₁, a₂, a₃] (S.orderEmbOfFin h 0)) (![a₀, a₁, a₂, a₃] (S.orderEmbOfFin h 1)) *
      B.bilin (![a₀, a₁, a₂, a₃] (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 2) h) 0))
        (![a₀, a₁, a₂, a₃] (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 2) h) 1)) else 0
  have hE : (∑ S ∈ ((Finset.univ : Finset (Fin 4)).powersetCard 2).attach, (alt2ToAltForm A) (fun i => ![a₀, a₁, a₂, a₃] (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i)) *
        (alt2ToAltForm B) (fun j => ![a₀, a₁, a₂, a₃] (S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 2) (Finset.mem_powersetCard.mp S.2).2) j))) =
      ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, t S := by
    conv_rhs => rw [← Finset.sum_attach]
    exact Finset.sum_congr rfl fun S _ => by simp [t, (Finset.mem_powersetCard.mp S.2).2, alt2ToAltForm]
  rw [hE, hP, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have ht : ∀ (i j k l : Fin 4) (hij : i < j) (hkl : k < l) (h : ({i, j} : Finset (Fin 4)).card = 2),
      (∀ r : Fin 2, ![i, j] r ∈ ({i, j} : Finset (Fin 4))) → (∀ r : Fin 2, ![k, l] r ∈ ({i, j} : Finset (Fin 4))ᶜ) →
      t {i, j} = A.bilin (![a₀, a₁, a₂, a₃] i) (![a₀, a₁, a₂, a₃] j) * B.bilin (![a₀, a₁, a₂, a₃] k) (![a₀, a₁, a₂, a₃] l) :=
    fun i j k l hij hkl h h1 h2 => by
      have e0 := orderEmbOfFin_eq_of_strictMono h ![i, j] (sm2 hij) h1 0; have e1 := orderEmbOfFin_eq_of_strictMono h ![i, j] (sm2 hij) h1 1
      have c0 := orderEmbOfFin_eq_of_strictMono (card_compl_of_card_eq (p := 2) (q := 2) h) ![k, l] (sm2 hkl) h2 0
      have c1 := orderEmbOfFin_eq_of_strictMono (card_compl_of_card_eq (p := 2) (q := 2) h) ![k, l] (sm2 hkl) h2 1; simp only [t, h, ↓reduceDIte, e0, e1, c0, c1]; rfl
  rw [ht 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide), ht 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]; ring

private lemma wedge23_apply_five {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (A : Alt2FormOn E) (B : AltFormOn E 3) (a₀ a₁ a₂ a₃ a₄ : E) :
    wedgeAlt (alt2ToAltForm A) B ![a₀, a₁, a₂, a₃, a₄] = A.bilin a₀ a₁ * B ![a₂, a₃, a₄] + A.bilin a₀ a₂ * B ![a₁, a₃, a₄] + A.bilin a₀ a₃ * B ![a₁, a₂, a₄] +
      A.bilin a₀ a₄ * B ![a₁, a₂, a₃] + A.bilin a₁ a₂ * B ![a₀, a₃, a₄] + A.bilin a₁ a₃ * B ![a₀, a₂, a₄] +
      A.bilin a₁ a₄ * B ![a₀, a₂, a₃] + A.bilin a₂ a₃ * B ![a₀, a₁, a₄] + A.bilin a₂ a₄ * B ![a₀, a₁, a₃] +
      A.bilin a₃ a₄ * B ![a₀, a₁, a₂] := by
  rw [wedgeAlt_apply]
  have hP : (Finset.univ : Finset (Fin 5)).powersetCard 2 = {{0,1}, {0,2}, {0,3}, {0,4}, {1,2}, {1,3}, {1,4}, {2,3}, {2,4}, {3,4}} := by decide
  let v := ![a₀, a₁, a₂, a₃, a₄]
  let t : Finset (Fin 5) → ZMod 2 := fun S =>
    if h : S.card = 2 then A.bilin (v (S.orderEmbOfFin h 0)) (v (S.orderEmbOfFin h 1)) *
      B ![v (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 3) h) 0),
          v (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 3) h) 1),
          v (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 3) h) 2)] else 0
  have hE : (∑ S ∈ ((Finset.univ : Finset (Fin 5)).powersetCard 2).attach, (alt2ToAltForm A) (fun i => v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i)) *
        B (fun j => v (S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 3) (Finset.mem_powersetCard.mp S.2).2) j))) =
      ∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2, t S := by
    conv_rhs => rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [t, (Finset.mem_powersetCard.mp S.2).2, ↓reduceDIte, alt2ToAltForm, AlternatingMap.coe_mk]
    congr 1; exact congrArg B (funext fun j => by fin_cases j <;> rfl)
  rw [hE, hP, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have ht : ∀ (i j k l m : Fin 5) (hij : i < j) (hkl : k < l) (hlm : l < m) (h : ({i, j} : Finset (Fin 5)).card = 2),
      (∀ r : Fin 2, ![i, j] r ∈ ({i, j} : Finset (Fin 5))) → (∀ r : Fin 3, ![k, l, m] r ∈ ({i, j} : Finset (Fin 5))ᶜ) →
      t {i, j} = A.bilin (v i) (v j) * B ![v k, v l, v m] := fun i j k l m hij hkl hlm h h1 h2 => by
    have e0 := orderEmbOfFin_eq_of_strictMono h ![i, j] (sm2 hij) h1 0; have e1 := orderEmbOfFin_eq_of_strictMono h ![i, j] (sm2 hij) h1 1
    have c0 := orderEmbOfFin_eq_of_strictMono (card_compl_of_card_eq (p := 2) (q := 3) h) ![k, l, m] (sm3 hkl hlm) h2 0
    have c1 := orderEmbOfFin_eq_of_strictMono (card_compl_of_card_eq (p := 2) (q := 3) h) ![k, l, m] (sm3 hkl hlm) h2 1
    have c2 := orderEmbOfFin_eq_of_strictMono (card_compl_of_card_eq (p := 2) (q := 3) h) ![k, l, m] (sm3 hkl hlm) h2 2; simp only [t, h, ↓reduceDIte, e0, e1, c0, c1, c2]; rfl
  rw [ht 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ht 0 2 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 0 3 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 0 4 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 1 2 0 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 1 3 0 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 1 4 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 2 3 0 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 2 4 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 3 4 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  dsimp only [v]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]; ring

private lemma finrank_range_contract_wedge12_le_two {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (ℓ : E →ₗ[ZMod 2] ZMod 2) (ω : Alt2FormOn E) (w : E) (hw : ℓ w = 0) :
    finrank (ZMod 2) (LinearMap.range (contractAlt3 (wedgeAlt (linToAlt1 ℓ) (alt2ToAltForm ω)) w).bilin) ≤ 2 := by
  have hle : LinearMap.range (contractAlt3 (wedgeAlt (linToAlt1 ℓ) (alt2ToAltForm ω)) w).bilin ≤
      Submodule.span (ZMod 2) (Set.range ![ω.bilin w, ℓ]) := by
    rintro _ ⟨x, rfl⟩
    have hfn : (contractAlt3 (wedgeAlt (linToAlt1 ℓ) (alt2ToAltForm ω)) w).bilin x = ℓ x • (ω.bilin w) + ω.bilin w x • ℓ :=
      LinearMap.ext fun y => by
        change wedgeAlt (linToAlt1 ℓ) (alt2ToAltForm ω) ![w, x, y] = ℓ x * ω.bilin w y + ω.bilin w x * ℓ y; rw [wedge12_apply_three, hw, zero_mul, zero_add]; ring
    rw [hfn]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  exact le_trans (Submodule.finrank_mono hle) (finrank_span_range_le_card ![ω.bilin w, ℓ])

private lemma cubic_wedge_cubic_low_rank_contra {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (τ u' : AltFormOn E 3) (hu' : wedgeAlt τ u' = 0)
    (hrk : ∀ v : E, v ≠ 0 → 22 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin))
    (v : E) (hv : v ≠ 0) (hηne : (contractAlt3 u' v).bilin ≠ 0)
    (hηlt : finrank (ZMod 2) (LinearMap.range (contractAlt3 u' v).bilin) < 14) : False := by
  let ω := contractAlt3 τ v; let η := contractAlt3 u' v; change finrank (ZMod 2) (LinearMap.range η.bilin) < 14 at hηlt
  have hωrk : 22 ≤ finrank (ZMod 2) (LinearMap.range ω.bilin) := hrk v hv; rcases even_finrank_range_alternating (finrank (ZMod 2) E) rfl η.bilin η.alt with ⟨r, hr⟩
  have hr_pos : 1 ≤ r := by
    by_contra h0; push Not at h0
    have hbot : LinearMap.range η.bilin = ⊥ := Submodule.finrank_eq_zero.mp (by omega); exact hηne (LinearMap.ext fun x => (Submodule.mem_bot (ZMod 2)).mp (hbot ▸ ⟨x, rfl⟩))
  have hr_le : r ≤ 6 := by omega
  obtain ⟨I, hI_codim, hI_iso⟩ := alternating_exists_isotropic_codim_le r η.bilin η.alt (by omega)
  have hη_symm : ∀ a b : E, η.bilin a b = η.bilin b a := fun a b => by
    have h0 := η.alt (a + b); simp only [map_add, LinearMap.add_apply, η.alt, zero_add, add_zero] at h0
    calc η.bilin a b = (η.bilin a b + η.bilin b a) + η.bilin b a := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = η.bilin b a := by rw [add_comm (η.bilin a b), h0, zero_add]
  have hI_not_ker : ∃ b₀ ∈ I, η.bilin b₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h1 := Submodule.finrank_mono (show I ≤ LinearMap.ker η.bilin from fun x hx => hall x hx); have hrn := LinearMap.finrank_range_add_finrank_ker η.bilin; omega
  obtain ⟨b₀, hb₀I, hb₀ne⟩ := hI_not_ker
  have hex_y₀ : ∃ y₀ : E, η.bilin y₀ b₀ = 1 := by
    by_contra h0; push Not at h0; exact hb₀ne (LinearMap.ext fun y => by
      rcases zmod2_eq_zero_or_one (η.bilin y b₀) with h | h
      · rw [hη_symm, h]; rfl
      · exact absurd h (h0 y))
  obtain ⟨y₀, hy₀⟩ := hex_y₀
  let φ : E →ₗ[ZMod 2] (I →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun x => (ω.bilin x).comp I.subtype, map_add' := fun _ _ => LinearMap.ext fun _ => by simp [map_add],
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [map_smul] }
  let ψ0 : I →ₗ[ZMod 2] ZMod 2 := (η.bilin y₀).comp I.subtype
  have hex_z : ∃ z ∈ LinearMap.ker η.bilin, φ (y₀ + z) ≠ 0 ∧ φ (y₀ + z) ≠ ψ0 := by
    by_contra hall; push Not at hall
    have hspan : ∀ z ∈ LinearMap.ker η.bilin, φ z ∈ Submodule.span (ZMod 2) ({ψ0} : Set (I →ₗ[ZMod 2] ZMod 2)) := fun z hz => by
      have h1 : φ (y₀ + z) ∈ Submodule.span (ZMod 2) ({ψ0} : Set _) := (Classical.em (φ (y₀ + z) = 0)).elim (fun h => h ▸ Submodule.zero_mem _) (fun h => hall z hz h ▸ Submodule.subset_span rfl)
      have h2 : φ y₀ ∈ Submodule.span (ZMod 2) ({ψ0} : Set _) :=
        (Classical.em (φ y₀ = 0)).elim (fun h => h ▸ Submodule.zero_mem _) (fun h => by
          have := hall 0 (Submodule.zero_mem _); rw [add_zero] at this; exact this h ▸ Submodule.subset_span rfl)
      have hadd : φ z = φ (y₀ + z) + φ y₀ := by rw [map_add]; ext b; simp only [LinearMap.add_apply]; rw [add_comm (φ y₀ b), add_assoc, zmod2_add_self, add_zero]
      rw [hadd]; exact Submodule.add_mem _ h1 h2
    have hrg_ker : finrank (ZMod 2) (LinearMap.range (φ.comp (LinearMap.ker η.bilin).subtype)) ≤ 1 := by
      have hle : LinearMap.range (φ.comp (LinearMap.ker η.bilin).subtype) ≤ Submodule.span (ZMod 2) ({ψ0} : Set _) := by
        rintro _ ⟨z, rfl⟩; exact hspan z.1 z.2
      exact le_trans (Submodule.finrank_mono hle) ((finrank_span_le_card ({ψ0} : Set _)).trans (by simp))
    have hrn_sub := LinearMap.finrank_range_add_finrank_ker (φ.comp (LinearMap.ker η.bilin).subtype)
    have hker_dim : finrank (ZMod 2) (LinearMap.ker η.bilin) - 1 ≤ finrank (ZMod 2) (LinearMap.ker φ) := by
      have h1 := Submodule.finrank_mono (show (LinearMap.ker (φ.comp (LinearMap.ker η.bilin).subtype)).map (LinearMap.ker η.bilin).subtype ≤ LinearMap.ker φ from by rintro _ ⟨z, hz, rfl⟩; exact hz)
      rw [Submodule.finrank_map_subtype_eq] at h1; omega
    let resI : (E →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (I →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun f => f.comp I.subtype, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hres_ker : finrank (ZMod 2) (LinearMap.ker resI) ≤ r := by
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl I
      let toC : LinearMap.ker resI →ₗ[ZMod 2] (C →ₗ[ZMod 2] ZMod 2) :=
        { toFun := fun f => f.1.comp C.subtype, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective toC := by
        rw [injective_iff_map_eq_zero]; intro f hf; ext x
        rcases Submodule.mem_sup.mp (show x ∈ I ⊔ C by rw [hC.sup_eq_top]; trivial) with ⟨a, ha, b, hb, rfl⟩
        change f.1 (a + b) = 0; rw [map_add, show f.1 a = 0 from LinearMap.congr_fun f.2 ⟨a, ha⟩, show f.1 b = 0 from LinearMap.congr_fun hf ⟨b, hb⟩, add_zero]
      have h1 := LinearMap.finrank_le_finrank_of_injective hinj; let eC := (Module.finBasis (ZMod 2) C).equivFun
      let ΦC : (C →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] (Fin (finrank (ZMod 2) C) → ZMod 2) :=
        { toFun := fun g i => g (eC.symm (Pi.single i 1))
          invFun := fun c =>
            { toFun := fun x => ∑ i, c i * eC x i
              map_add' := fun x₁ x₂ => by simp [map_add, mul_add, Finset.sum_add_distrib]
              map_smul' := fun s x => by simp [map_smul, Finset.mul_sum, mul_left_comm] }
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
          left_inv := fun g => LinearMap.ext fun x => by
            have hx : x = ∑ i, eC x i • eC.symm (Pi.single i 1) := by
              apply eC.injective; ext j; simp [map_sum, map_smul, Pi.single_apply]
            conv_rhs => rw [hx]
            simp [map_sum, map_smul, mul_comm]
          right_inv := fun c => funext fun i => by simp [Pi.single_apply] }
      have h2 : finrank (ZMod 2) (C →ₗ[ZMod 2] ZMod 2) = finrank (ZMod 2) C := by rw [ΦC.finrank_eq, Module.finrank_fin_fun]
      have h3 := Submodule.finrank_sup_add_finrank_inf_eq I C; rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h3; omega
    have hφ_rg : finrank (ZMod 2) (LinearMap.range ω.bilin) - r ≤ finrank (ZMod 2) (LinearMap.range φ) := by
      have hr1 := LinearMap.finrank_range_add_finrank_ker (ω.bilin.domRestrict (LinearMap.ker φ))
      have hrg_le : LinearMap.range (ω.bilin.domRestrict (LinearMap.ker φ)) ≤ LinearMap.ker resI := by
        rintro _ ⟨x, rfl⟩; exact x.2
      have hker_eq : (LinearMap.ker (ω.bilin.domRestrict (LinearMap.ker φ))).map (LinearMap.ker φ).subtype = LinearMap.ker ω.bilin := by
        ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply]
        exact ⟨fun ⟨z, hz, hzx⟩ => hzx ▸ hz, fun hx => ⟨⟨x, LinearMap.ext fun b => by change ω.bilin x b.1 = 0; rw [hx]; rfl⟩, hx, rfl⟩⟩
      have hk1 : finrank (ZMod 2) (LinearMap.ker (ω.bilin.domRestrict (LinearMap.ker φ))) = finrank (ZMod 2) (LinearMap.ker ω.bilin) := by rw [← hker_eq, Submodule.finrank_map_subtype_eq]
      have hr2 := Submodule.finrank_mono hrg_le; have hrnφ := LinearMap.finrank_range_add_finrank_ker φ; have hrnω := LinearMap.finrank_range_add_finrank_ker ω.bilin; omega
    have hrnφ := LinearMap.finrank_range_add_finrank_ker φ; have hrnη := LinearMap.finrank_range_add_finrank_ker η.bilin; omega
  obtain ⟨z, hzker, hφne0, hφneψ⟩ := hex_z; let y : E := y₀ + z
  have hηy : ∀ x : E, η.bilin y x = η.bilin y₀ x := fun x => by
    dsimp only [y]; rw [map_add, LinearMap.add_apply, LinearMap.congr_fun hzker x]; simp
  have hex_z₀ : ∃ z₀ : I, ω.bilin y z₀.1 = 0 ∧ η.bilin y z₀.1 = 1 := by
    by_contra hnone; push Not at hnone
    have hker_sub : LinearMap.ker (φ y) ≤ LinearMap.ker ψ0 := fun b hb => (zmod2_eq_zero_or_one (ψ0 b)).elim id fun h => absurd (by rw [hηy b.1]; exact h) (hnone b hb)
    have hφ_dim : finrank (ZMod 2) (LinearMap.range (φ y)) = 1 := by
      have hle : finrank (ZMod 2) (LinearMap.range (φ y)) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range (φ y)); rwa [Module.finrank_self] at this
      have hpos : 0 < finrank (ZMod 2) (LinearMap.range (φ y)) := by
        by_contra h0; have : LinearMap.range (φ y) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        exact hφne0 (LinearMap.ext fun b => (Submodule.mem_bot (ZMod 2)).mp (this ▸ ⟨b, rfl⟩))
      omega
    have hψ_dim : finrank (ZMod 2) (LinearMap.range ψ0) = 1 := by
      have hle : finrank (ZMod 2) (LinearMap.range ψ0) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range ψ0); rwa [Module.finrank_self] at this
      have hpos : 0 < finrank (ZMod 2) (LinearMap.range ψ0) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨ψ0 ⟨b₀, hb₀I⟩, ⟨⟨b₀, hb₀I⟩, rfl⟩⟩, fun h => by
          have := congrArg Subtype.val h; change η.bilin y₀ b₀ = 0 at this; rw [hy₀] at this; exact one_ne_zero this⟩
      omega
    have hker_eq : LinearMap.ker (φ y) = LinearMap.ker ψ0 := by
      have hr1 := LinearMap.finrank_range_add_finrank_ker (φ y); have hr2 := LinearMap.finrank_range_add_finrank_ker ψ0; exact Submodule.eq_of_le_of_finrank_eq hker_sub (by omega)
    exact hφneψ (LinearMap.ext fun b => by
      rcases zmod2_eq_zero_or_one (φ y b) with h1 | h1 <;> rcases zmod2_eq_zero_or_one (ψ0 b) with h2 | h2
      · rw [h1, h2]
      · exfalso; have : b ∈ LinearMap.ker ψ0 := hker_eq ▸ h1; change ψ0 b = 0 at this; rw [h2] at this; exact one_ne_zero this
      · exfalso; have : b ∈ LinearMap.ker (φ y) := hker_eq.symm ▸ h2; change φ y b = 0 at this; rw [h1] at this; exact one_ne_zero this
      · rw [h1, h2])
  obtain ⟨z₀, hz₀ω, hz₀η⟩ := hex_z₀; let J : Submodule (ZMod 2) E := I ⊓ (LinearMap.ker (ω.bilin y) ⊓ LinearMap.ker (η.bilin y))
  have hJ_codim : finrank (ZMod 2) E - finrank (ZMod 2) J ≤ r + 2 := by
    have h1 : finrank (ZMod 2) E - finrank (ZMod 2) (LinearMap.ker (ω.bilin y)) ≤ 1 := by
      have := LinearMap.finrank_range_add_finrank_ker (ω.bilin y)
      have hrg : finrank (ZMod 2) (LinearMap.range (ω.bilin y)) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range (ω.bilin y)); rwa [Module.finrank_self] at this
      omega
    have h2 : finrank (ZMod 2) E - finrank (ZMod 2) (LinearMap.ker (η.bilin y)) ≤ 1 := by
      have := LinearMap.finrank_range_add_finrank_ker (η.bilin y)
      have hrg : finrank (ZMod 2) (LinearMap.range (η.bilin y)) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range (η.bilin y)); rwa [Module.finrank_self] at this
      omega
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (ω.bilin y)) (LinearMap.ker (η.bilin y))
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq I (LinearMap.ker (ω.bilin y) ⊓ LinearMap.ker (η.bilin y)); have h5 := Submodule.finrank_le (LinearMap.ker (ω.bilin y) ⊔ LinearMap.ker (η.bilin y))
    have h6 := Submodule.finrank_le (I ⊔ (LinearMap.ker (ω.bilin y) ⊓ LinearMap.ker (η.bilin y)))
    have h7 : finrank (ZMod 2) J = finrank (ZMod 2) (I ⊓ (LinearMap.ker (ω.bilin y) ⊓ LinearMap.ker (η.bilin y)) : Submodule (ZMod 2) E) := rfl
    have h8 := Submodule.finrank_le I; have h9 := Submodule.finrank_le J; omega
  have h5 : wedgeAlt (alt2ToAltForm ω) u' + wedgeAlt (alt2ToAltForm η) τ = 0 := contractAlt3_wedge33_eq_zero τ u' hu' v
  have hsyz_J : ∑ _i : Fin 1, wedgeAlt (alt2ToAltForm (ω.restrict J)) (alt2ToAltForm ((contractAlt3 u' y).restrict J)) = 0 := by
    simp only [Finset.univ_unique, Finset.sum_singleton]; ext x
    have hx4 : x = ![x 0, x 1, x 2, x 3] := by ext i; fin_cases i <;> rfl
    have h0 := congrArg (fun f : AltFormOn E 5 => f ![y, (x 0).1, (x 1).1, (x 2).1, (x 3).1]) h5; simp only [add_apply, zero_apply, wedge23_apply_five] at h0
    have hω0 : ∀ i : Fin 4, ω.bilin y (x i).1 = 0 := fun i => (x i).2.2.1; have hη0 : ∀ i : Fin 4, η.bilin y (x i).1 = 0 := fun i => (x i).2.2.2
    have hηI : ∀ i j : Fin 4, η.bilin (x i).1 (x j).1 = 0 := fun i j => hI_iso (x i).1 (x i).2.1 (x j).1 (x j).2.1
    simp only [hω0, hη0, hηI, zero_mul, zero_add, add_zero] at h0; rw [hx4, wedge22_apply_four]; exact h0
  have hrk_J : ∀ c : Fin 1 → ZMod 2, c ≠ 0 → 2 * 2 * 1 + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin 1, c i • (ω.restrict J).bilin)) := fun c hc => by
    have hc1 : c 0 = 1 := (zmod2_eq_zero_or_one (c 0)).resolve_left fun h0 => hc (funext fun i => by rw [Fin.eq_zero i]; exact h0)
    have hsum1 : (∑ i : Fin 1, c i • (ω.restrict J).bilin) = restrictBilin ω.bilin J := by simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hc1, one_smul]; rfl
    rw [hsum1]; have hdrop := finrank_range_restrict_ge ω.bilin J; omega
  obtain ⟨A, _, hA⟩ := (exterior_kform_koszul_rigidity_all_s_k (s := 1) (k := 2) (le_refl 1) (by omega)
    (fun _ => ω.restrict J) hrk_J (fun _ => alt2ToAltForm ((contractAlt3 u' y).restrict J)) hsyz_J).2 (le_refl 2)
  let cJ : ZMod 2 := A 0 0 Fin.elim0
  have hu'_J : ∀ x₁ x₂ : J, u' ![y, x₁.1, x₂.1] = cJ * ω.bilin x₁.1 x₂.1 := fun x₁ x₂ => by
    have h := congrArg (fun f : AltFormOn J 2 => f ![x₁, x₂]) (hA 0); simp only [AlternatingMap.domDomCongr_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, wedgeAlt_apply] at h
    have hP0 : (Finset.univ : Finset (Fin 2)).powersetCard 0 = {∅} := by decide
    have hE0 : ((Finset.univ : Finset (Fin 2)).powersetCard 0).attach = {⟨∅, by simp [hP0]⟩} := by
      ext ⟨S, hS⟩; simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]; exact Finset.mem_singleton.mp (hP0 ▸ hS)
    rw [hE0, Finset.sum_singleton] at h; have hfun0 : (fun a : Fin 0 => (![x₁, x₂] ∘ finCongr rfl) ((∅ : Finset (Fin 2)).orderEmbOfFin Finset.card_empty a)) = Fin.elim0 := funext fun a => Fin.elim0 a
    have hfun2 : (fun b : Fin 2 => (![x₁, x₂] ∘ finCongr rfl) ((∅ : Finset (Fin 2))ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 0) (q := 2) Finset.card_empty) b)) = ![x₁, x₂] :=
      funext fun b => by
        have h0c := orderEmbOfFin_eq_of_strictMono (card_compl_of_card_eq (p := 0) (q := 2) Finset.card_empty) id strictMono_id (fun _ => by simp) b
        simp only [Function.comp_apply, finCongr_refl, Equiv.refl_apply, h0c, id_eq]
    rw [hfun0, hfun2] at h; exact h
  let ℓJ : J →ₗ[ZMod 2] ZMod 2 := ((contractAlt3 u' y).bilin z₀.1 + cJ • ω.bilin z₀.1).comp J.subtype
  have hτ_J : τ.compLinearMap J.subtype = wedgeAlt (linToAlt1 ℓJ) (alt2ToAltForm (ω.restrict J)) := by
    ext x; have hx3 : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
    have h0 := congrArg (fun f : AltFormOn E 5 => f ![y, z₀.1, (x 0).1, (x 1).1, (x 2).1]) h5; simp only [add_apply, zero_apply, wedge23_apply_five] at h0
    have hω0 : ∀ i : Fin 3, ω.bilin y (x i).1 = 0 := fun i => (x i).2.2.1; have hη0 : ∀ i : Fin 3, η.bilin y (x i).1 = 0 := fun i => (x i).2.2.2
    have hηz : ∀ i : Fin 3, η.bilin z₀.1 (x i).1 = 0 := fun i => hI_iso z₀.1 z₀.2 (x i).1 (x i).2.1
    have hηI : ∀ i j : Fin 3, η.bilin (x i).1 (x j).1 = 0 := fun i j => hI_iso (x i).1 (x i).2.1 (x j).1 (x j).2.1
    simp only [hz₀ω, hz₀η, hω0, hη0, hηz, hηI, zero_mul, one_mul, zero_add, add_zero] at h0; rw [hu'_J (x 1) (x 2), hu'_J (x 0) (x 2), hu'_J (x 0) (x 1)] at h0
    have hf3 : (fun i : Fin 3 => (![x 0, x 1, x 2] i).1) = ![(x 0).1, (x 1).1, (x 2).1] := by ext i; fin_cases i <;> rfl
    rw [hx3, wedge12_apply_three]; change τ (fun i => (![x 0, x 1, x 2] i).1) = _; rw [hf3]; have hℓ_def : ∀ i : Fin 3, ℓJ (x i) = u' ![y, z₀.1, (x i).1] + cJ * ω.bilin z₀.1 (x i).1 := fun _ => rfl
    have h0' : (ℓJ (x 0) * ω.bilin (x 1).1 (x 2).1 + ℓJ (x 1) * ω.bilin (x 0).1 (x 2).1 + ℓJ (x 2) * ω.bilin (x 0).1 (x 1).1) +
        τ ![(x 0).1, (x 1).1, (x 2).1] = 0 := by simp_rw [hℓ_def]; rw [← h0]; ring
    have hrearr : ∀ a b : ZMod 2, a + b = 0 → b = a := fun a b h => by
      calc b = (a + b) + a := by rw [add_comm a b, add_assoc, zmod2_add_self, add_zero]
        _ = a := by rw [h, zero_add]
    exact hrearr _ _ h0'
  have hE_ge : 22 ≤ finrank (ZMod 2) E := le_trans hωrk (by have := LinearMap.finrank_range_add_finrank_ker ω.bilin; omega)
  have hkerℓ_pos : 0 < finrank (ZMod 2) (LinearMap.ker ℓJ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ℓJ
    have hrg : finrank (ZMod 2) (LinearMap.range ℓJ) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range ℓJ); rwa [Module.finrank_self] at this
    omega
  obtain ⟨w, hwne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hkerℓ_pos; have hw_ne : w.1.1 ≠ 0 := fun h0 => hwne (Subtype.ext (Subtype.ext h0))
  have hrk_w_J : finrank (ZMod 2) (LinearMap.range (restrictBilin (contractAlt3 τ w.1.1).bilin J)) ≤ 2 := by
    have hEq : restrictBilin (contractAlt3 τ w.1.1).bilin J =
        (contractAlt3 (wedgeAlt (linToAlt1 ℓJ) (alt2ToAltForm (ω.restrict J))) w.1).bilin := by
      ext a b; have h := congrArg (fun f : AltFormOn J 3 => f ![w.1, a, b]) hτ_J
      have hf : (fun i : Fin 3 => (![w.1, a, b] i).1) = ![w.1.1, a.1, b.1] := by ext i; fin_cases i <;> rfl
      change τ ![w.1.1, a.1, b.1] = wedgeAlt (linToAlt1 ℓJ) (alt2ToAltForm (ω.restrict J)) ![w.1, a, b]; rw [← hf]; exact h
    rw [hEq]; exact finrank_range_contract_wedge12_le_two ℓJ (ω.restrict J) w.1 w.2
  have hdrop_w := finrank_range_restrict_ge (contractAlt3 τ w.1.1).bilin J; have hrk_w := hrk w.1.1 hw_ne; omega

/-- **FRONT C HEADLINE — Universal Cubic × Cubic Contraction-Rank Koszul Rigidity (`Λ³ ∧ Λ³ → Λ⁶`):**
On ANY finite-dimensional `𝔽₂`-space `E`, if a nonzero 3-form `τ ∈ Λ³(E)` satisfies
`∀ v ≠ 0, 22 ≤ sympRank(ι_v τ)`, then EVERY degree-6 syzygy `τ ∧ u = 0` (`u ∈ Λ³(E)`) is
100% Koszul-trivial (`u = 0 ∨ u = τ`, hence `dim ker(τ ∧ ·) = 1`)! -/
theorem cubic_wedge_cubic_koszul_rigidity {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (τ : AltFormOn E 3) (hτ : τ ≠ 0)
    (hrk : ∀ v : E, v ≠ 0 → 22 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin)) :
    (∀ u : AltFormOn E 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
    finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1 := by
  have : FiniteDimensional (ZMod 2) (AltFormOn E 3) := finiteDimensional_altFormOn 3
  have hmain : ∀ u : AltFormOn E 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ := fun u hu => by
    have hloc : ∀ v : E, (contractAlt3 u v).bilin = 0 ∨ (contractAlt3 u v).bilin = (contractAlt3 τ v).bilin := fun v => by
      by_cases hv : v = 0
      · subst hv; left; ext x y; exact alt3_zero_0 u x y
      · by_contra hboth; push Not at hboth; rcases hboth with ⟨hηne, hηneω⟩
        let ω := contractAlt3 τ v; let η := contractAlt3 u v
        by_cases h1 : finrank (ZMod 2) (LinearMap.range η.bilin) < 14
        · exact cubic_wedge_cubic_low_rank_contra τ u hu hrk v hv hηne h1
        · by_cases h2 : finrank (ZMod 2) (LinearMap.range (ω.bilin + η.bilin)) < 14
          · have hsum_eq : (contractAlt3 (u + τ) v).bilin = ω.bilin + η.bilin := by
              ext x y; change u ![v, x, y] + τ ![v, x, y] = τ ![v, x, y] + u ![v, x, y]; ring
            have hsum_ne : (contractAlt3 (u + τ) v).bilin ≠ 0 := fun h0 => hηneω (LinearMap.ext fun x => LinearMap.ext fun y => by
              have hxy : η.bilin x y + ω.bilin x y = 0 := LinearMap.congr_fun (LinearMap.congr_fun h0 x) y
              calc η.bilin x y = (η.bilin x y + ω.bilin x y) + ω.bilin x y := by rw [add_assoc, zmod2_add_self, add_zero]
                _ = ω.bilin x y := by rw [hxy, zero_add])
            exact cubic_wedge_cubic_low_rank_contra τ (u + τ) (by rw [wedgeAlt_add_right, hu, wedgeAlt_self_three, add_zero])
              hrk v hv hsum_ne (by rwa [hsum_eq])
          · have hsyz2 : ∑ i : Fin 2, wedgeAlt (alt2ToAltForm (![ω, η] i)) (![u, τ] i) = 0 := by
              rw [Fin.sum_univ_two]; exact contractAlt3_wedge33_eq_zero τ u hu v
            have hrk2 : ∀ c : Fin 2 → ZMod 2, c ≠ 0 → 2 * 3 * 2 + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin 2, c i • (![ω, η] i).bilin)) := fun c hc => by
              rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;> rcases zmod2_eq_zero_or_one (c 1) with h1' | h1'
              · exact absurd (funext fun i => by fin_cases i <;> assumption) hc
              · have hs : (∑ i : Fin 2, c i • (![ω, η] i).bilin) = η.bilin := by rw [Fin.sum_univ_two, h0, h1', zero_smul, one_smul, zero_add]; rfl
                rw [hs]; omega
              · have hs : (∑ i : Fin 2, c i • (![ω, η] i).bilin) = ω.bilin := by rw [Fin.sum_univ_two, h0, h1', zero_smul, one_smul, add_zero]; rfl
                have hωrk : 22 ≤ finrank (ZMod 2) (LinearMap.range ω.bilin) := hrk v hv; rw [hs]; omega
              · have hs : (∑ i : Fin 2, c i • (![ω, η] i).bilin) = ω.bilin + η.bilin := by rw [Fin.sum_univ_two, h0, h1', one_smul, one_smul]; rfl
                rw [hs]; omega
            obtain ⟨A, _, hA⟩ := (exterior_kform_koszul_rigidity_all_s_k (s := 2) (k := 3) (by omega) (by omega)
              ![ω, η] hrk2 ![u, τ] hsyz2).2 (by omega)
            let mkLin : AltFormOn E 1 → (E →ₗ[ZMod 2] ZMod 2) := fun f =>
              { toFun := fun x => f ![x]
                map_add' := fun x y => by
                  have h := f.map_update_add ![x] 0 x y
                  have h1 : Function.update ![x] 0 (x + y) = ![x + y] := by ext i; rw [Fin.eq_zero i]; rfl
                  have h2 : Function.update ![x] 0 x = ![x] := by ext i; rw [Fin.eq_zero i]; rfl
                  have h3 : Function.update ![x] 0 y = ![y] := by ext i; rw [Fin.eq_zero i]; rfl
                  rw [h1, h2, h3] at h; exact h
                map_smul' := fun c x => by
                  have h := f.map_update_smul ![x] 0 c x
                  have h1 : Function.update ![x] 0 (c • x) = ![c • x] := by ext i; rw [Fin.eq_zero i]; rfl
                  have h2 : Function.update ![x] 0 x = ![x] := by ext i; rw [Fin.eq_zero i]; rfl
                  rw [h1, h2] at h; exact h }
            let ℓ₀ := mkLin (A 1 0); let ℓ₁ := mkLin (A 1 1); have hω_ge : 22 ≤ finrank (ZMod 2) (LinearMap.range ω.bilin) := hrk v hv
            have hE_ge : 22 ≤ finrank (ZMod 2) E := le_trans hω_ge (by have := LinearMap.finrank_range_add_finrank_ker ω.bilin; omega)
            have hker_pos : 0 < finrank (ZMod 2) (LinearMap.ker ℓ₀ ⊓ LinearMap.ker ℓ₁ : Submodule (ZMod 2) E) := by
              have h1 := LinearMap.finrank_range_add_finrank_ker ℓ₀; have h2 := LinearMap.finrank_range_add_finrank_ker ℓ₁
              have hr1 : finrank (ZMod 2) (LinearMap.range ℓ₀) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range ℓ₀); rwa [Module.finrank_self] at this
              have hr2 : finrank (ZMod 2) (LinearMap.range ℓ₁) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range ℓ₁); rwa [Module.finrank_self] at this
              have h3 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker ℓ₀) (LinearMap.ker ℓ₁); have h4 := Submodule.finrank_le (LinearMap.ker ℓ₀ ⊔ LinearMap.ker ℓ₁); omega
            obtain ⟨w, hwne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
            have hτ_eq : τ = wedgeAlt (linToAlt1 ℓ₀) (alt2ToAltForm ω) + wedgeAlt (linToAlt1 ℓ₁) (alt2ToAltForm η) := by
              have h := hA 1; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h; ext x; have hx := congrArg (fun f : AltFormOn E 3 => f x) h
              have hA0 : A 1 0 = linToAlt1 ℓ₀ := by ext a; change A 1 0 a = A 1 0 ![a 0]; congr 1; ext i; rw [Fin.eq_zero i]; rfl
              have hA1 : A 1 1 = linToAlt1 ℓ₁ := by ext a; change A 1 1 a = A 1 1 ![a 0]; congr 1; ext i; rw [Fin.eq_zero i]; rfl
              simpa [hA0, hA1] using hx
            have hcw_eq : (contractAlt3 τ w.1).bilin = (contractAlt3 (wedgeAlt (linToAlt1 ℓ₀) (alt2ToAltForm ω)) w.1).bilin +
                (contractAlt3 (wedgeAlt (linToAlt1 ℓ₁) (alt2ToAltForm η)) w.1).bilin := by
              ext x y; change τ ![w.1, x, y] = _; rw [hτ_eq]; rfl
            have hrg_le : LinearMap.range (contractAlt3 τ w.1).bilin ≤ LinearMap.range (contractAlt3 (wedgeAlt (linToAlt1 ℓ₀) (alt2ToAltForm ω)) w.1).bilin ⊔
                LinearMap.range (contractAlt3 (wedgeAlt (linToAlt1 ℓ₁) (alt2ToAltForm η)) w.1).bilin := by
              rintro _ ⟨x, rfl⟩; rw [hcw_eq]; exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
            have hsup := Submodule.finrank_sup_add_finrank_inf_eq
              (LinearMap.range (contractAlt3 (wedgeAlt (linToAlt1 ℓ₀) (alt2ToAltForm ω)) w.1).bilin)
              (LinearMap.range (contractAlt3 (wedgeAlt (linToAlt1 ℓ₁) (alt2ToAltForm η)) w.1).bilin)
            have hr0 := finrank_range_contract_wedge12_le_two ℓ₀ ω w.1 w.2.1; have hr1 := finrank_range_contract_wedge12_le_two ℓ₁ η w.1 w.2.2
            have hrw := hrk w.1 (fun h0 => hwne (Subtype.ext h0)); have hmono := Submodule.finrank_mono hrg_le; omega
    have hT_ne : ∀ v : E, v ≠ 0 → (contractAlt3 τ v).bilin ≠ 0 := fun v hv h0 => by
      have := hrk v hv; rw [h0, LinearMap.range_zero, finrank_bot] at this; omega
    have hU_add : ∀ v₁ v₂ : E, (contractAlt3 u (v₁ + v₂)).bilin = (contractAlt3 u v₁).bilin + (contractAlt3 u v₂).bilin := fun v₁ v₂ => LinearMap.ext fun x => LinearMap.ext fun y => alt3_add_0 u v₁ v₂ x y
    have hT_add : ∀ v₁ v₂ : E, (contractAlt3 τ (v₁ + v₂)).bilin = (contractAlt3 τ v₁).bilin + (contractAlt3 τ v₂).bilin := fun v₁ v₂ => LinearMap.ext fun x => LinearMap.ext fun y => alt3_add_0 τ v₁ v₂ x y
    by_cases hE0 : ∀ v : E, v = 0
    · left; ext w; have hw3 : w = ![0, w 1, w 2] := by ext i; fin_cases i; exact hE0 (w 0); rfl; rfl
      rw [hw3]; exact alt3_zero_0 u (w 1) (w 2)
    · push Not at hE0; obtain ⟨v₁, hv₁⟩ := hE0
      rcases hloc v₁ with h1 | h1
      · left; ext w
        have hEq : (contractAlt3 u (w 0)).bilin = 0 := by
          rcases hloc (w 0) with h2 | h2
          · exact h2
          · by_cases hw0 : w 0 = 0
            · rw [hw0]; ext x y; exact alt3_zero_0 u x y
            · exfalso; rcases hloc (v₁ + w 0) with h3 | h3
              · rw [hU_add, h1, h2, zero_add] at h3; exact hT_ne (w 0) hw0 h3
              · rw [hU_add, h1, h2, zero_add, hT_add] at h3
                exact hT_ne v₁ hv₁ (LinearMap.ext fun x => LinearMap.ext fun y => by
                  have hxy := LinearMap.congr_fun (LinearMap.congr_fun h3 x) y; simp only [LinearMap.add_apply] at hxy
                  calc (contractAlt3 τ v₁).bilin x y = ((contractAlt3 τ v₁).bilin x y + (contractAlt3 τ (w 0)).bilin x y) + (contractAlt3 τ (w 0)).bilin x y := by rw [add_assoc, zmod2_add_self, add_zero]
                    _ = 0 := by rw [← hxy, zmod2_add_self])
        have hw3 : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
        rw [hw3]; exact LinearMap.congr_fun (LinearMap.congr_fun hEq (w 1)) (w 2)
      · right; ext w
        have hEq : (contractAlt3 u (w 0)).bilin = (contractAlt3 τ (w 0)).bilin := by
          rcases hloc (w 0) with h2 | h2
          · by_cases hw0 : w 0 = 0
            · rw [hw0]; ext x y; change u ![0, x, y] = τ ![0, x, y]; rw [alt3_zero_0, alt3_zero_0]
            · exfalso; rcases hloc (v₁ + w 0) with h3 | h3
              · rw [hU_add, h1, h2, add_zero] at h3; exact hT_ne v₁ hv₁ h3
              · rw [hU_add, h1, h2, add_zero, hT_add] at h3
                exact hT_ne (w 0) hw0 (LinearMap.ext fun x => LinearMap.ext fun y => by
                  have hxy := LinearMap.congr_fun (LinearMap.congr_fun h3 x) y; simp only [LinearMap.add_apply] at hxy
                  calc (contractAlt3 τ (w 0)).bilin x y = ((contractAlt3 τ v₁).bilin x y + (contractAlt3 τ (w 0)).bilin x y) + (contractAlt3 τ v₁).bilin x y := by rw [add_comm ((contractAlt3 τ v₁).bilin x y), add_assoc, zmod2_add_self, add_zero]
                    _ = 0 := by rw [← hxy, zmod2_add_self])
          · exact h2
        have hw3 : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
        rw [hw3]; exact LinearMap.congr_fun (LinearMap.congr_fun hEq (w 1)) (w 2)
  refine ⟨hmain, ?_⟩
  have hker_eq : LinearMap.ker (wedgeLeftAlt3 τ) = Submodule.span (ZMod 2) ({τ} : Set (AltFormOn E 3)) := by
    ext u; simp only [LinearMap.mem_ker, wedgeLeftAlt3, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mem_span_singleton]
    exact ⟨fun hu => (hmain u hu).elim (fun h => ⟨0, by rw [h, zero_smul]⟩) (fun h => ⟨1, by rw [h, one_smul]⟩),
      fun ⟨c, hc⟩ => by rw [← hc, wedgeAlt_smul_right, wedgeAlt_self_three, smul_zero]⟩
  rw [hker_eq, finrank_span_singleton hτ]

/-- Boolean degree-6 cubic × cubic corollary: on any finite-dimensional `𝔽₂`-space `E`, if `c₁, c₂ ∈ IsDegLe 3`
with `c₁` having contraction rank `≥ 22` everywhere nonzero, then `IsDegLe 5 (c₁ * c₂) → IsDegLe 2 c₂ ∨ IsDegLe 2 (c₁ + c₂)`. -/
theorem cubic_mul_cubic_deg5_koszul_rigidity {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {c₁ c₂ : E → ZMod 2} (hc₁ : IsDegLe 3 c₁) (hc₂ : IsDegLe 3 c₂)
    (hτne : topFormOn 3 c₁ hc₁ ≠ 0)
    (hrk : ∀ v : E, v ≠ 0 → 22 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (topFormOn 3 c₁ hc₁) v).bilin))
    (h5 : IsDegLe 5 (fun x => c₁ x * c₂ x)) :
    IsDegLe 2 c₂ ∨ IsDegLe 2 (fun x => c₁ x + c₂ x) := by
  have hwedge : wedgeAlt (topFormOn 3 c₁ hc₁) (topFormOn 3 c₂ hc₂) = 0 := by ext v; rw [← f2DerivIter_six_cubic_mul_cubic hc₁ hc₂ v 0]; exact h5 v 0
  rcases (cubic_wedge_cubic_koszul_rigidity (topFormOn 3 c₁ hc₁) hτne hrk).1 (topFormOn 3 c₂ hc₂) hwedge with h0 | hEq
  · left; intro d x
    rw [f2DerivIter_base_indep hc₂ d x]; exact congrArg (fun f : AltFormOn E 3 => f d) h0
  · right; intro d x
    have h1 : f2DerivIter d c₂ 0 = f2DerivIter d c₁ 0 := congrArg (fun f : AltFormOn E 3 => f d) hEq; change f2DerivIter d (c₁ + c₂) x = 0
    rw [f2DerivIter_add, Pi.add_apply, f2DerivIter_base_indep hc₁ d x, f2DerivIter_base_indep hc₂ d x, h1, zmod2_add_self]

/-- **FRONT C INFINITE REALIZATION FAMILY — Galois `tr(det)` on `(𝔽_{2^m})^3 ≅ 𝔽₂^{3m}`:** -/
theorem galois_det3_contraction_rank_exact (m : ℕ) (hm : 1 ≤ m) :
    ∃ τ : AltFormOn (Fin (3 * m) → ZMod 2) 3,
      ∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin) = 2 * m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; let K := GaloisField 2 m; have hK_dim : finrank (ZMod 2) K = m := GaloisField.finrank 2 (by omega); let V := Fin 3 → K
  have hV_dim : finrank (ZMod 2) V = 3 * m := by rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hK_dim]
  let b : Module.Basis (Fin m) (ZMod 2) K := (Module.finBasis (ZMod 2) K).reindex (finCongr hK_dim); let tr : K →ₗ[ZMod 2] ZMod 2 := b.coord ⟨0, hm⟩
  have htr1 : tr (b ⟨0, hm⟩) = 1 := by simp [tr]
  let detK : V [⋀^Fin 3]→ₗ[K] K := Matrix.detRowAlternating
  let τV : AltFormOn V 3 :=
    { toFun := fun v => tr (detK v)
      map_update_add' := fun v i x y => by rw [detK.map_update_add, map_add]
      map_update_smul' := fun v i c x => by
        have hsm : (c : ZMod 2) • x = (algebraMap (ZMod 2) K c) • x := (algebraMap_smul K c x).symm; rw [hsm, detK.map_update_smul, smul_eq_mul, ← Algebra.smul_def, map_smul]; rfl
      map_eq_zero_of_eq' := fun v {i j} heq hne => by rw [detK.map_eq_zero_of_eq v heq hne, map_zero] }
  have hrkV : ∀ v : V, v ≠ 0 → finrank (ZMod 2) (LinearMap.range (contractAlt3 τV v).bilin) = 2 * m := fun v hv => by
    let f : K →ₗ[ZMod 2] V :=
      { toFun := fun a => a • v, map_add' := fun a₁ a₂ => add_smul a₁ a₂ v,
        map_smul' := fun c a => funext fun i => by
          change (c • a) * v i = c • (a * v i); rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def] }
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]; intro a ha
      by_contra ha0; exact hv (funext fun i => (smul_eq_zero.mp (congrFun ha i)).resolve_left ha0)
    have hline_dim : finrank (ZMod 2) (LinearMap.range f) = m := by rw [LinearMap.finrank_range_of_inj hinj, hK_dim]
    have hker_eq : LinearMap.ker (contractAlt3 τV v).bilin = LinearMap.range f := by
      ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range, f, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro hx; by_contra hnot
        obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 3, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
        let α : K := x i₀ * (v i₀)⁻¹; let x' : V := x - α • v
        have hx'i : x' i₀ = 0 := by change x i₀ - (x i₀ * (v i₀)⁻¹) * v i₀ = 0; rw [mul_assoc, inv_mul_cancel₀ hi₀, mul_one, sub_self]
        have hx'ne : x' ≠ 0 := fun h0 => hnot ⟨α, (sub_eq_zero.mp h0).symm⟩
        obtain ⟨j₀, hj₀⟩ : ∃ j : Fin 3, x' j ≠ 0 := by by_contra h; push Not at h; exact hx'ne (funext h)
        have hij : j₀ ≠ i₀ := fun h => hj₀ (h ▸ hx'i)
        obtain ⟨k₀, hki, hkj⟩ : ∃ k₀ : Fin 3, k₀ ≠ i₀ ∧ k₀ ≠ j₀ := by fin_cases i₀ <;> fin_cases j₀ <;> first | contradiction | decide
        let e_k : V := Pi.single k₀ (1 : K)
        have hdet_eq : detK ![v, x, e_k] = detK ![v, x', e_k] := by
          have h1 : x = x' + α • v := by simp [x']
          have hupd := detK.map_update_add ![v, x', e_k] 1 x' (α • v); have hsm := detK.map_update_smul ![v, v, e_k] 1 α v
          have hzero : detK ![v, v, e_k] = 0 := detK.map_eq_zero_of_eq ![v, v, e_k] (i := 0) (j := 1) rfl (by decide)
          have h2 : Function.update ![v, x', e_k] 1 (x' + α • v) = ![v, x, e_k] := by ext r; fin_cases r <;> simp [h1]
          have h3 : Function.update ![v, x', e_k] 1 x' = ![v, x', e_k] := by ext r; fin_cases r <;> simp
          have h4 : Function.update ![v, x', e_k] 1 (α • v) = Function.update ![v, v, e_k] 1 (α • v) := by ext r; fin_cases r <;> simp
          have h5 : Function.update ![v, v, e_k] 1 v = ![v, v, e_k] := by ext r; fin_cases r <;> simp
          rw [h2, h3, h4, hsm, h5, hzero, smul_zero, add_zero] at hupd; exact hupd
        have hdet_ne : detK ![v, x, e_k] ≠ 0 := by
          rw [hdet_eq]; change (Matrix.of ![v, x', e_k]).det ≠ 0; rw [Matrix.det_fin_three]
          fin_cases i₀ <;> fin_cases j₀ <;> fin_cases k₀ <;> simp_all [e_k, Matrix.of_apply]
        let y : V := ((detK ![v, x, e_k])⁻¹ * b ⟨0, hm⟩) • e_k
        have hdet_y : detK ![v, x, y] = b ⟨0, hm⟩ := by
          have h1 := detK.map_update_smul ![v, x, e_k] 2 ((detK ![v, x, e_k])⁻¹ * b ⟨0, hm⟩) e_k
          have h2 : Function.update ![v, x, e_k] 2 (((detK ![v, x, e_k])⁻¹ * b ⟨0, hm⟩) • e_k) = ![v, x, y] := by ext r; fin_cases r <;> simp [y]
          have h3 : Function.update ![v, x, e_k] 2 e_k = ![v, x, e_k] := by ext r; fin_cases r <;> simp
          rw [h2, h3, smul_eq_mul] at h1; rw [h1]; field_simp
        have h0 := LinearMap.congr_fun hx y; change tr (detK ![v, x, y]) = 0 at h0; rw [hdet_y, htr1] at h0; exact one_ne_zero h0
      · rintro ⟨a, rfl⟩; refine LinearMap.ext fun y => ?_
        change tr (detK ![v, a • v, y]) = 0; have hsm := detK.map_update_smul ![v, v, y] 1 a v; have hzero : detK ![v, v, y] = 0 := detK.map_eq_zero_of_eq ![v, v, y] (i := 0) (j := 1) rfl (by decide)
        have h1 : Function.update ![v, v, y] 1 (a • v) = ![v, a • v, y] := by ext r; fin_cases r <;> simp
        have h2 : Function.update ![v, v, y] 1 v = ![v, v, y] := by ext r; fin_cases r <;> simp
        rw [h1, h2, hzero, smul_zero] at hsm; rw [hsm, map_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker (contractAlt3 τV v).bilin
    rw [hV_dim, hker_eq, hline_dim] at hrn; omega
  let eV : V ≃ₗ[ZMod 2] (Fin (3 * m) → ZMod 2) := (Module.finBasis (ZMod 2) V).equivFun.trans (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hV_dim).symm)
  refine ⟨τV.compLinearMap eV.symm.toLinearMap, fun v hv => ?_⟩
  have hev_ne : eV.symm v ≠ 0 := fun h0 => hv (by rw [← eV.apply_symm_apply v, h0, map_zero])
  have hpull : (contractAlt3 (τV.compLinearMap eV.symm.toLinearMap) v).bilin = (pullAlt2 eV.symm.toLinearMap (contractAlt3 τV (eV.symm v))).bilin :=
    LinearMap.ext fun x => LinearMap.ext fun y => by
      simp only [contractAlt3, pullAlt2, AlternatingMap.compLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk]
      exact congrArg τV (funext fun i => by fin_cases i <;> rfl)
  rw [hpull]
  let Φ : ((Fin (3 * m) → ZMod 2) →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun f => f.comp eV.toLinearMap, invFun := fun g => g.comp eV.symm.toLinearMap,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun f => LinearMap.ext fun x => by simp, right_inv := fun g => LinearMap.ext fun x => by simp }
  have hmap : (LinearMap.range (pullAlt2 eV.symm.toLinearMap (contractAlt3 τV (eV.symm v))).bilin).map Φ.toLinearMap =
      LinearMap.range (contractAlt3 τV (eV.symm v)).bilin := by
    ext f; simp only [Submodule.mem_map, LinearMap.mem_range]
    exact ⟨fun ⟨_, ⟨x, rfl⟩, hfx⟩ => ⟨eV.symm x, by rw [← hfx]; exact LinearMap.ext fun y => by simp [Φ, pullAlt2]⟩,
      fun ⟨x, hfx⟩ => ⟨_, ⟨eV x, rfl⟩, by rw [← hfx]; exact LinearMap.ext fun y => by simp [Φ, pullAlt2]⟩⟩
  rw [← Φ.finrank_map_eq, hmap]; exact hrkV (eV.symm v) hev_ne

/-- Infinite non-vacuous witness corollary: for EVERY `m ≥ 11`, `τ_m ∈ Λ³(𝔽₂^{3m})` has `dim ker(τ_m ∧ ·) = 1`! -/
theorem galois_det3_koszul_rigidity_all_m_ge_11 (m : ℕ) (hm : 11 ≤ m) :
    ∃ τ : AltFormOn (Fin (3 * m) → ZMod 2) 3, (∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 → finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin) = 2 * m) ∧
      (∀ u : AltFormOn (Fin (3 * m) → ZMod 2) 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
      finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1 := by
  obtain ⟨τ, hrk⟩ := galois_det3_contraction_rank_exact m (by omega)
  have hτ_ne : τ ≠ 0 := fun h0 => by
    have h1 := hrk (Pi.single ⟨0, by omega⟩ 1) (by intro h; have := congrFun h ⟨0, by omega⟩; simp at this)
    have h2 : (contractAlt3 τ (Pi.single ⟨0, by omega⟩ 1)).bilin = 0 := LinearMap.ext fun x => LinearMap.ext fun y => by rw [h0]; rfl
    rw [h2, LinearMap.range_zero, finrank_bot] at h1; omega
  obtain ⟨h1, h2⟩ := cubic_wedge_cubic_koszul_rigidity τ hτ_ne fun v hv => by rw [hrk v hv]; omega
  exact ⟨τ, hrk, h1, h2⟩

end FrontCCubicWedgeCubic


end MultiformCubicKoszul.Proofs
