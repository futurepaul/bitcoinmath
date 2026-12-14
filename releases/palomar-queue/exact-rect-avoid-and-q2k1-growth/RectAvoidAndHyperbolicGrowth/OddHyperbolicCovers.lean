module

public import RectAvoidAndHyperbolicGrowth.Track20OddCovers
public import RectAvoidAndHyperbolicGrowth.F4ResXorSeam

/-!
# Odd-`b` Hyperbolic Zero-Fiber & Full-Cube Cover Breakthroughs

Self-contained pure-Mathlib4 proofs of:
- Arbitrary-field (including char 2) two-family maximal totally singular intersection parity
  (`hyperbolic_max_ts_inter_parity`).
- Universal `𝔽_q` odd-`b` quadratic lower bound (`hyperbolic_odd_fq_linear_cover_ineq`,
  `hyperbolic_odd_fq_affine_cover_ineq`), upgrading `Q_5` over `𝔽₃` to `≥ 88` and over `𝔽₄` to
  `≥ 267`, plus `t`-block `Q_5` seam conservation `≥ 267 · 257^{t - 1}`.
- Exact linear cover classification `cover_linear(Q_5⁻¹(0), 𝔽₂) = 20`
  (`ip_f2_b5_linear_cover_exact_20`) via concentration-subspace extraction and Fano-plane closure.
- Unconditional all-affine `𝔽₂` odd-`b` lower bound `≥ 2^{2k} + 3` (`k ≥ 2`) via shift-isometry
  parity transfer, directional multiplicity ceilings, and weighted-incidence convexity, narrowing
  `Q_5` to `[19, 20]` and the full 10-bit cube to `[50, 51]`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RectAvoidAndHyperbolicGrowth.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-! ## Section 3 — `[FRONT B1]` Odd-`b` Hyperbolic Zero-Fiber Covers & Exact `Q_5` Linear Classification -/

section Section3FrontB1OddCovers

/-! ### 3.0 Compact Combinatorial & Submodule Counting Helpers -/

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]; congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma card_sub_nz {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] [DecidableEq V] (U : Submodule K V) [DecidablePred (· ∈ U)] :
    ((Finset.univ.filter fun v : V => v ∈ U).erase 0).card = Fintype.card K ^ finrank K U - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, U.zero_mem⟩)]
  have h1 : (Finset.univ.filter fun v : V => v ∈ U).card = Fintype.card U := (Fintype.card_subtype (· ∈ U)).symm
  rw [h1, Module.card_eq_pow_finrank (K := K) (V := U)]

private lemma card_affineSheet {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] [DecidableEq V] (z₀ : V) (W : Submodule K V)
    [DecidablePred fun x : V => x ∈ affineSheetSet z₀ W] :
    (Finset.univ.filter fun x : V => x ∈ affineSheetSet z₀ W).card = Fintype.card K ^ finrank K W := by
  classical
  have hbij : Finset.univ.filter (fun x : V => x ∈ affineSheetSet z₀ W) =
      Finset.univ.image (fun w : W => z₀ + w.1) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h => ⟨⟨x - z₀, h⟩, add_sub_cancel z₀ x⟩,
      fun ⟨w, hw⟩ => by rw [← hw]; change (z₀ + w.1) - z₀ ∈ W; simp [w.2]⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (add_left_cancel h)),
    Finset.card_univ, Module.card_eq_pow_finrank (K := K) (V := W)]

private lemma sum_mult_eq {α β : Type*} (S : Finset α) (I : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] :
    ∑ a ∈ S, (I.filter fun b => R a b).card = ∑ b ∈ I, (S.filter fun a => R a b).card := by
  simp_rw [Finset.card_filter]; exact Finset.sum_comm

private lemma sum_mult_pair_eq {α β : Type*} [DecidableEq β]
    (S : Finset α) (I : Finset β) (R : α → β → Prop) [∀ a b, Decidable (R a b)] :
    ∑ a ∈ S, (I.filter fun b => R a b).card * ((I.filter fun b => R a b).card - 1) =
    ∑ b₁ ∈ I, ∑ b₂ ∈ I.erase b₁, (S.filter fun a => R a b₁ ∧ R a b₂).card := by
  have h1 : ∀ a ∈ S, (I.filter fun b => R a b).card * ((I.filter fun b => R a b).card - 1) =
      ∑ b₁ ∈ I, ∑ b₂ ∈ I.erase b₁, if R a b₁ ∧ R a b₂ then 1 else 0 := fun a _ => by
    let T := I.filter fun b => R a b
    have hT : ∑ b₁ ∈ I, ∑ b₂ ∈ I.erase b₁, (if R a b₁ ∧ R a b₂ then 1 else 0) =
        ∑ b₁ ∈ T, (T.erase b₁).card := by
      have hite : ∀ b₁ ∈ I, (∑ b₂ ∈ I.erase b₁, if R a b₁ ∧ R a b₂ then 1 else 0) =
          if R a b₁ then (T.erase b₁).card else 0 := fun b₁ _ => by
        by_cases hR1 : R a b₁
        · simp only [hR1, ↓reduceIte, true_and]; rw [← Finset.card_filter]; congr 1; ext b₂; simp only [T, Finset.mem_filter, Finset.mem_erase]; tauto
        · simp [hR1]
      rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
    rw [hT, Finset.sum_congr rfl fun b₁ hb₁ => Finset.card_erase_of_mem hb₁, Finset.sum_const, smul_eq_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun b₁ _ => by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₂ _ => by rw [Finset.card_filter]

private lemma card_sym_pair_even {α : Type*} [DecidableEq α] (S : Finset α) (R : α → α → Prop)
    [∀ x y, Decidable (R x y)] (hsym : ∀ x y, R x y → R y x) :
    2 * (((S ×ˢ S).filter fun x => x.1 ≠ x.2 ∧ R x.1 x.2).image fun x => ({x.1, x.2} : Finset α)).card =
      ∑ a ∈ S, ((S.erase a).filter fun b => R a b).card := by
  let P := (S ×ˢ S).filter fun x => x.1 ≠ x.2 ∧ R x.1 x.2; let Q := P.image fun x => ({x.1, x.2} : Finset α)
  have hP_card : P.card = ∑ a ∈ S, ((S.erase a).filter fun b => R a b).card := by
    let mkEmb : α → (α ↪ α × α) := fun a => ⟨fun b => (a, b), fun _ _ h => congrArg Prod.snd h⟩
    have h1 : P = S.biUnion fun a => ((S.erase a).filter fun b => R a b).map (mkEmb a) := by
      ext ⟨a, b⟩
      simp only [P, mkEmb, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
        Finset.mem_erase]
      constructor
      · rintro ⟨⟨ha, hb⟩, hne, hR⟩
        exact ⟨a, ha, b, ⟨⟨hne.symm, hb⟩, hR⟩, rfl⟩
      · rintro ⟨a', ha', b', ⟨⟨hne, hb'⟩, hR⟩, hEq⟩
        have haeq : a' = a := congrArg Prod.fst hEq; have hbeq : b' = b := congrArg Prod.snd hEq; subst haeq; subst hbeq; exact ⟨⟨ha', hb'⟩, hne.symm, hR⟩
    rw [h1, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun a _ => Finset.card_map _
    · intro a₁ _ a₂ _ hne
      change Disjoint (((S.erase a₁).filter fun b => R a₁ b).map (mkEmb a₁))
                      (((S.erase a₂).filter fun b => R a₂ b).map (mkEmb a₂))
      rw [Finset.disjoint_left]; intro x h1 h2; rcases Finset.mem_map.mp h1 with ⟨b₁, _, rfl⟩; rcases Finset.mem_map.mp h2 with ⟨b₂, _, hEq⟩; exact hne (congrArg Prod.fst hEq).symm
  have hfib2 : ∀ s ∈ Q, (P.filter fun x => ({x.1, x.2} : Finset α) = s).card = 2 := fun s hs => by
    rcases Finset.mem_image.mp hs with ⟨⟨a₀, b₀⟩, hab, rfl⟩; have hab' := Finset.mem_filter.mp hab; have hab_ne : a₀ ≠ b₀ := hab'.2.1
    have heq : P.filter (fun x => ({x.1, x.2} : Finset α) = {a₀, b₀}) = {(a₀, b₀), (b₀, a₀)} := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; constructor
      · rintro ⟨huvP, hset⟩
        have huv : u ≠ v := (Finset.mem_filter.mp huvP).2.1; have hu : u ∈ ({a₀, b₀} : Finset α) := hset ▸ Finset.mem_insert_self u {v}
        have hv : v ∈ ({a₀, b₀} : Finset α) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v); rcases Finset.mem_insert.mp hu with rfl | hu'
        · rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact absurd rfl huv
          · exact Or.inl ⟨rfl, Finset.mem_singleton.mp hv'⟩
        · rw [Finset.mem_singleton.mp hu'] at huv ⊢; rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Or.inr ⟨rfl, rfl⟩
          · rw [Finset.mem_singleton.mp hv'] at huv; exact absurd rfl huv
      · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
        · subst u; subst v; exact ⟨hab, rfl⟩
        · subst u; subst v
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp hab'.1).2,
            (Finset.mem_product.mp hab'.1).1⟩, hab_ne.symm, hsym a₀ b₀ hab'.2.2⟩, Finset.pair_comm b₀ a₀⟩
    rw [heq, Finset.card_pair (fun h => hab_ne (congrArg Prod.fst h))]
  rw [← hP_card, Finset.card_eq_sum_card_fiberwise (f := fun x : α × α => ({x.1, x.2} : Finset α))
    (s := P) (t := Q) (fun x hx => Finset.mem_image_of_mem _ hx),
    Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### 3.1 Universal Alternating-Form Parity & Totally-Singular 2-Family Law -/


private lemma stdW0_sing (K : Type*) [Field K] (b : ℕ) :
    ∀ v ∈ stdW0 K b, hyperbolicQ K b v = 0 := fun v hv => by
  change dotProduct v.1 v.2 = 0; rw [hv, dotProduct_zero]

private lemma stdW0_dim (K : Type*) [Field K] (b : ℕ) : finrank K (stdW0 K b) = b := by
  let eW₀ : stdW0 K b ≃ₗ[K] (Fin b → K) :=
    { toFun := fun v => v.1.1
      invFun := fun x => ⟨(x, 0), rfl⟩
      left_inv := fun ⟨⟨x, y⟩, hy⟩ => Subtype.ext (Prod.ext rfl hy.symm)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [eW₀.finrank_eq, Module.finrank_fin_fun]

private lemma stdW0_perp (K : Type*) [Field K] (b : ℕ) : hypPerp (stdW0 K b) = stdW0 K b := by
  have hle : stdW0 K b ≤ hypPerp (stdW0 K b) := fun v₁ hv₁ v₂ hv₂ => by change dotProduct v₁.1 v₂.2 + dotProduct v₂.1 v₁.2 = 0; rw [hv₁, hv₂, dotProduct_zero, dotProduct_zero, add_zero]
  have hsum := finrank_add_finrank_hypPerp (stdW0 K b); have hdim := stdW0_dim K b; exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- Every linear totally singular subspace `U ⊆ Q_b⁻¹(0)` extends in ONE step to a `b`-dimensional
linear totally singular subspace `W' = U ⊔ (hypPerp U ⊓ stdW0)` over EVERY field `K` (including `𝔽₂`). -/
private lemma hyperbolic_linear_extends_to_max {K : Type*} [Field K] {b : ℕ}
    (U : Submodule K ((Fin b → K) × (Fin b → K)))
    (hU : ∀ u ∈ U, hyperbolicQ K b u = 0) :
    ∃ W' : Submodule K ((Fin b → K) × (Fin b → K)),
      finrank K W' = b ∧ U ≤ W' ∧ ∀ w ∈ W', hyperbolicQ K b w = 0 := by
  have hU_iso : U ≤ hypPerp U := fun u₁ hu₁ u₂ hu₂ => by have h1 := hU u₁ hu₁; have h2 := hU u₂ hu₂; have h3 := hU (u₁ + u₂) (U.add_mem hu₁ hu₂); rw [hyperbolicQ_add] at h3; linear_combination h3 - h1 - h2
  let W' : Submodule K ((Fin b → K) × (Fin b → K)) := U ⊔ (hypPerp U ⊓ stdW0 K b); refine ⟨W', ?_, le_sup_left, ?_⟩
  · have hinf_eq : U ⊓ (hypPerp U ⊓ stdW0 K b) = U ⊓ stdW0 K b := by
      ext z; constructor
      · rintro ⟨hu, _, hw0⟩; exact ⟨hu, hw0⟩
      · rintro ⟨hu, hw0⟩; exact ⟨hu, hU_iso hu, hw0⟩
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (hypPerp U ⊓ stdW0 K b); rw [hinf_eq] at h1; have h2 := Submodule.finrank_sup_add_finrank_inf_eq (hypPerp U) (stdW0 K b)
    have h3 : hypPerp U ⊔ stdW0 K b = hypPerp (U ⊓ stdW0 K b) := by rw [hypPerp_inf_eq_sup, stdW0_perp]
    rw [h3] at h2; have h4 := finrank_add_finrank_hypPerp U; have h5 := finrank_add_finrank_hypPerp (U ⊓ stdW0 K b); have h6 := stdW0_dim K b; change finrank K ↥(U ⊔ (hypPerp U ⊓ stdW0 K b)) = b; omega
  · intro z hz; rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, ⟨hv_perp, hv0⟩, rfl⟩; rw [hyperbolicQ_add, hU u hu, stdW0_sing K b v hv0, hyperbolicPolar_symm, hv_perp u hu]; ring

/-- Every alternating bilinear form `B` (`∀ v, B v v = 0`) on a finite-dimensional `K`-vector space
has EVEN rank (`Even (finrank K V - finrank K (ker B))`), over EVERY field `K` (including char 2)! -/
private lemma alternating_bilin_rank_even {K : Type*} [Field K] :
    ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      finrank K V ≤ n →
      ∀ (B : V →ₗ[K] V →ₗ[K] K), (∀ v : V, B v v = 0) →
      Even (finrank K V - finrank K (LinearMap.ker B)) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hle B _; have h0 : finrank K V = 0 := by omega
    rw [h0, Nat.zero_sub]; exact ⟨0, rfl⟩
  | succ n ih =>
    intro V _ _ _ hle B halt; have hskew : ∀ x y : V, B x y + B y x = 0 := fun x y => by have h := halt (x + y); simp only [map_add, LinearMap.add_apply, halt x, halt y, add_zero, zero_add] at h; rw [add_comm]; exact h
    by_cases hker : LinearMap.ker B = ⊤
    · rw [hker, finrank_top, Nat.sub_self]; exact Even.zero
    · have hex_u : ∃ u : V, u ∉ LinearMap.ker B := by
        by_contra hall; push Not at hall; exact hker (top_unique fun x _ => hall x)
      obtain ⟨u, hu⟩ := hex_u; have hex_v : ∃ v : V, B u v ≠ 0 := by by_contra hall; push Not at hall; exact hu (LinearMap.mem_ker.mpr (LinearMap.ext hall))
      obtain ⟨v₀, hv₀⟩ := hex_v; let v : V := (B u v₀)⁻¹ • v₀; have hBuv : B u v = 1 := by simp [v, inv_mul_cancel₀ hv₀]
      have hBvu : B v u = -1 := by have h := hskew u v; rw [hBuv] at h; linear_combination h
      let U : Submodule K V := LinearMap.ker (B u) ⊓ LinearMap.ker (B v); let P : Submodule K V := Submodule.span K ({u, v} : Set V); have hP_eq : P = (K ∙ u) ⊔ (K ∙ v) := by dsimp only [P]; rw [← Submodule.span_union, Set.singleton_union]
      have hcomp : IsCompl P U := by
        refine ⟨?_, ?_⟩
        · rw [disjoint_iff]; ext w; simp only [Submodule.mem_inf, Submodule.mem_bot]; constructor
          · rintro ⟨hwP, hwU⟩
            rw [hP_eq] at hwP; rcases Submodule.mem_sup.mp hwP with ⟨x, hx, y, hy, rfl⟩; rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
            rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩; have h1 : B u (a • u + c • v) = 0 := hwU.1; have h2 : B v (a • u + c • v) = 0 := hwU.2
            simp only [map_add, map_smul, smul_eq_mul, halt u, halt v, hBuv, hBvu,
              mul_zero, mul_one, zero_add, add_zero, mul_neg] at h1 h2
            rw [neg_eq_zero.mp h2, h1, zero_smul, zero_smul, add_zero]
          · rintro rfl; exact ⟨P.zero_mem, U.zero_mem⟩
        · rw [codisjoint_iff]; ext w; simp only [Submodule.mem_top, iff_true]; let a : K := B w v; let c : K := B u w; let w' : V := w - (a • u + c • v)
          have hw'U : w' ∈ U := ⟨by
            change B u (w - (a • u + c • v)) = 0
            simp only [map_sub, map_add, map_smul, smul_eq_mul, halt u, hBuv, mul_zero, zero_add, mul_one, c, sub_self],
            by change B v (w - (a • u + c • v)) = 0
               simp only [map_sub, map_add, map_smul, smul_eq_mul, halt v, hBvu, mul_zero, add_zero, mul_neg, mul_one, a]
               linear_combination hskew v w⟩
          have hP : a • u + c • v ∈ P := P.add_mem
            (P.smul_mem a (Submodule.subset_span (Set.mem_insert u {v})))
            (P.smul_mem c (Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))))
          rw [← add_sub_cancel (a • u + c • v) w]; exact Submodule.add_mem_sup hP hw'U
      have hdimP : finrank K P = 2 := by
        let f : Fin 2 → P := ![⟨u, Submodule.subset_span (Set.mem_insert u {v})⟩,
          ⟨v, Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩]
        have hind : LinearIndependent K f := by
          rw [Fintype.linearIndependent_iff]; intro g hg; have hval : g 0 • u + g 1 • v = 0 := by simpa [Fin.sum_univ_two, f] using congrArg Subtype.val hg
          have h1 := congrArg (B u) hval; have h2 := congrArg (B v) hval
          simp only [map_add, map_smul, map_zero, smul_eq_mul, halt u, halt v, hBuv, hBvu,
            mul_zero, zero_add, add_zero, mul_one, mul_neg] at h1 h2
          have hg0 : g 0 = 0 := neg_eq_zero.mp h2; intro i; fin_cases i <;> assumption
        have hsp : ⊤ ≤ Submodule.span K (Set.range f) := by
          intro x _; have hx : x.1 ∈ (K ∙ u) ⊔ (K ∙ v) := hP_eq ▸ x.2; rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, hsum⟩; rcases Submodule.mem_span_singleton.mp hx₁ with ⟨a, rfl⟩; rcases Submodule.mem_span_singleton.mp hx₂ with ⟨c, rfl⟩
          rw [show x = a • f 0 + c • f 1 from Subtype.ext (by simpa [f] using hsum.symm)]
          exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
            (Submodule.smul_mem _ c (Submodule.subset_span ⟨1, rfl⟩))
        rw [Module.finrank_eq_card_basis (Basis.mk hind hsp), Fintype.card_fin]
      have hdimU : finrank K U + 2 = finrank K V := by have h := Submodule.finrank_add_eq_of_isCompl hcomp; omega
      let BU : U →ₗ[K] U →ₗ[K] K :=
        { toFun := fun x => (B x.1).comp U.subtype
          map_add' := fun x y => by ext z; simp
          map_smul' := fun c x => by ext z; simp }
      have hker_le_U : LinearMap.ker B ≤ U := fun w hw => by
        have hBw : B w = 0 := LinearMap.mem_ker.mp hw; refine ⟨?_, ?_⟩
        · change B u w = 0; have hwu : B w u = 0 := by rw [hBw]; simp
          linear_combination hskew u w - hwu
        · change B v w = 0; have hwv : B w v = 0 := by rw [hBw]; simp
          linear_combination hskew v w - hwv
      have hker_map : (LinearMap.ker BU).map U.subtype = LinearMap.ker B := by
        ext w; simp only [Submodule.mem_map, LinearMap.mem_ker]; constructor
        · rintro ⟨⟨w', hw'U⟩, hBUw', rfl⟩
          ext z; rcases Submodule.mem_sup.mp (show z ∈ P ⊔ U by rw [hcomp.sup_eq_top]; trivial) with ⟨p, hpP, z', hz'U, rfl⟩
          have hBp : B w' p = 0 := by
            rw [hP_eq] at hpP; rcases Submodule.mem_sup.mp hpP with ⟨p₁, hp₁, p₂, hp₂, rfl⟩; rcases Submodule.mem_span_singleton.mp hp₁ with ⟨a, rfl⟩
            rcases Submodule.mem_span_singleton.mp hp₂ with ⟨c, rfl⟩; have hwu : B w' u = 0 := by have huw : B u w' = 0 := hw'U.1; linear_combination hskew u w' - huw
            have hwv : B w' v = 0 := by have hvw : B v w' = 0 := hw'U.2; linear_combination hskew v w' - hvw
            simp [hwu, hwv]
          have hBz' : B w' z' = 0 := congrArg (fun f => f ⟨z', hz'U⟩) hBUw'; simp [hBp, hBz']
        · intro hBw; refine ⟨⟨w, hker_le_U hBw⟩, ?_, rfl⟩
          ext z; change B w z.1 = 0; rw [hBw]; rfl
      have hker_dim : finrank K (LinearMap.ker BU) = finrank K (LinearMap.ker B) := by rw [← hker_map, Submodule.finrank_map_subtype_eq]
      obtain ⟨r, hr⟩ := ih U (by omega) BU (fun x => halt x.1); rw [hker_dim] at hr; have hkle : finrank K (LinearMap.ker B) ≤ finrank K U := by rw [← hker_dim]; exact Submodule.finrank_le _
      exact ⟨r + 1, by omega⟩

/-- Extract the canonical alternating bilinear form on `π_y(W)` for a totally singular linear `W ⊆ Q_b⁻¹(0)`. -/
private lemma exists_alt_bilin_of_ts {K : Type*} [Field K] {b : ℕ}
    (W : Submodule K ((Fin b → K) × (Fin b → K))) (hQ : ∀ w ∈ W, hyperbolicQ K b w = 0) :
    let sndMap : ((Fin b → K) × (Fin b → K)) →ₗ[K] (Fin b → K) := LinearMap.snd K _ _
    ∃ A : (W.map sndMap) →ₗ[K] (W.map sndMap) →ₗ[K] K,
      (∀ y : W.map sndMap, A y y = 0) ∧
      (∀ (x : Fin b → K) (y : W.map sndMap), (x, y.1) ∈ W → ∀ y' : W.map sndMap, A y y' = dotProduct x y'.1) := by
  classical
  let sndMap : ((Fin b → K) × (Fin b → K)) →ₗ[K] (Fin b → K) := LinearMap.snd K _ _; have hiso : W ≤ hypPerp W := (hyperbolic_const_sheet_totally_isotropic 0 W 0 (by simpa using hQ)).1
  have hlift : ∀ y : W.map sndMap, ∃ x : Fin b → K, (x, y.1) ∈ W := fun y => by rcases Submodule.mem_map.mp y.2 with ⟨⟨x, y'⟩, hw, hy'⟩; change y' = y.1 at hy'; subst hy'; exact ⟨x, hw⟩
  have hwd : ∀ (x₁ x₂ y : Fin b → K), (x₁, y) ∈ W → (x₂, y) ∈ W →
      ∀ y' ∈ W.map sndMap, dotProduct x₁ y' = dotProduct x₂ y' := fun x₁ x₂ y h1 h2 y' hy' => by
    rcases Submodule.mem_map.mp hy' with ⟨⟨x', y''⟩, hw', rfl⟩; have hdiff : (x₁ - x₂, (0 : Fin b → K)) ∈ W := by have hsub : (x₁, y) - (x₂, y) = (x₁ - x₂, (0 : Fin b → K)) := Prod.ext rfl (sub_self y); rw [← hsub]; exact W.sub_mem h1 h2
    have hp := hiso hdiff (x', y'') hw'; change dotProduct (x₁ - x₂) y'' + dotProduct x' 0 = 0 at hp; rw [dotProduct_zero, add_zero, sub_dotProduct, sub_eq_zero] at hp; exact hp
  let A : (W.map sndMap) →ₗ[K] (W.map sndMap) →ₗ[K] K :=
    { toFun := fun y =>
        { toFun := fun y' => dotProduct (hlift y).choose y'.1
          map_add' := fun _ _ => dotProduct_add _ _ _
          map_smul' := fun _ _ => by simp [dotProduct_smul] }
      map_add' := fun y₁ y₂ => by
        ext y'; have hsum : ((hlift y₁).choose + (hlift y₂).choose, (y₁ + y₂).1) ∈ W := W.add_mem (hlift y₁).choose_spec (hlift y₂).choose_spec; simpa [add_dotProduct] using hwd _ _ (y₁ + y₂).1 (hlift (y₁ + y₂)).choose_spec hsum y'.1 y'.2
      map_smul' := fun c y => by
        ext y'; have hsm : (c • (hlift y).choose, (c • y).1) ∈ W := W.smul_mem c (hlift y).choose_spec
        simpa [smul_dotProduct] using hwd _ _ (c • y).1 (hlift (c • y)).choose_spec hsm y'.1 y'.2 }
  exact ⟨A, fun y => hQ _ (hlift y).choose_spec,
    fun x y hxy y' => hwd _ x y.1 (hlift y).choose_spec hxy y'.1 y'.2⟩

/-- **`[ADVANCE B1.1]` Universal Maximal Totally-Singular Intersection Parity Law (Every Field `K`, Every `b`):**
For EVERY field `K`, EVERY `b : ℕ`, and ANY two `b`-dimensional linear totally singular subspaces
`W₁, W₂ ⊆ Q_b⁻¹(0) ⊆ K^b × K^b`:
  `finrank K ↥(W₁ ⊓ W₂) % 2 = (b + finrank K ↥(W₁ ⊓ stdW0 K b) + finrank K ↥(W₂ ⊓ stdW0 K b)) % 2`. -/
theorem hyperbolic_max_ts_inter_parity {K : Type*} [Field K] {b : ℕ}
    (W₁ W₂ : Submodule K ((Fin b → K) × (Fin b → K)))
    (hd₁ : finrank K W₁ = b) (hd₂ : finrank K W₂ = b)
    (hQ₁ : ∀ w ∈ W₁, hyperbolicQ K b w = 0)
    (hQ₂ : ∀ w ∈ W₂, hyperbolicQ K b w = 0) :
    finrank K ↥(W₁ ⊓ W₂) % 2 =
      (b + finrank K ↥(W₁ ⊓ stdW0 K b) + finrank K ↥(W₂ ⊓ stdW0 K b)) % 2 := by
  classical
  let sndMap : ((Fin b → K) × (Fin b → K)) →ₗ[K] (Fin b → K) := LinearMap.snd K (Fin b → K) (Fin b → K)
  let inrMap : (Fin b → K) →ₗ[K] ((Fin b → K) × (Fin b → K)) := LinearMap.inr K (Fin b → K) (Fin b → K); let P₁ : Submodule K (Fin b → K) := W₁.map sndMap
  let P₂ : Submodule K (Fin b → K) := W₂.map sndMap; have hiso₁ : W₁ ≤ hypPerp W₁ := (hyperbolic_const_sheet_totally_isotropic 0 W₁ 0 (by simpa using hQ₁)).1
  have hiso₂ : W₂ ≤ hypPerp W₂ := (hyperbolic_const_sheet_totally_isotropic 0 W₂ 0 (by simpa using hQ₂)).1
  have hker_snd : ∀ W : Submodule K ((Fin b → K) × (Fin b → K)),
      finrank K ↥(W ⊓ stdW0 K b) + finrank K (W.map sndMap) = finrank K W := by
    intro W; have hrn := LinearMap.finrank_range_add_finrank_ker (sndMap.comp W.subtype); have hrg : LinearMap.range (sndMap.comp W.subtype) = W.map sndMap := by ext y; simp [Submodule.mem_map]
    have hker : (LinearMap.ker (sndMap.comp W.subtype)).map W.subtype = W ⊓ stdW0 K b := by
      ext z; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
        Submodule.coe_subtype, Submodule.mem_inf]
      exact ⟨fun ⟨⟨z', hz'W⟩, hz'0, hz'eq⟩ => ⟨hz'eq ▸ hz'W, hz'eq ▸ hz'0⟩,
        fun ⟨hzW, hz0⟩ => ⟨⟨z, hzW⟩, hz0, rfl⟩⟩
    rw [hrg, ← Submodule.finrank_map_subtype_eq W (LinearMap.ker (sndMap.comp W.subtype)), hker] at hrn; omega
  have hdim_emb_perp : ∀ Q : Submodule K (Fin b → K),
      finrank K ↥(hypPerp (Q.map inrMap) ⊓ stdW0 K b) + finrank K Q = b := by
    intro Q
    have hdisj : Q.map inrMap ⊓ stdW0 K b = ⊥ := by
      ext ⟨x, y⟩; simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.mem_bot]; constructor
      · rintro ⟨⟨q, _, hq⟩, hy0⟩
        exact Prod.ext (congrArg Prod.fst hq).symm hy0
      · intro h0; have hx : x = 0 := congrArg Prod.fst h0; have hy : y = 0 := congrArg Prod.snd h0; subst hx; subst hy; exact ⟨⟨0, Q.zero_mem, rfl⟩, rfl⟩
    have hsup : hypPerp (Q.map inrMap) ⊔ stdW0 K b = ⊤ := by
      rw [← stdW0_perp K b, ← hypPerp_inf_eq_sup, hdisj]; ext z; simp only [Submodule.mem_top, iff_true]; intro u hu; have hu0 : u = 0 := by simpa [Submodule.mem_bot] using hu
      rw [hu0, map_zero]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (hypPerp (Q.map inrMap)) (stdW0 K b); rw [hsup, finrank_top] at h1; have hV : finrank K ((Fin b → K) × (Fin b → K)) = 2 * b := by simp; ring
    have h2 := finrank_add_finrank_hypPerp (Q.map inrMap); have h3 : finrank K (Q.map inrMap) = finrank K Q := (Submodule.equivMapOfInjective inrMap (fun _ _ h => congrArg Prod.snd h) Q).finrank_eq.symm; have h4 := stdW0_dim K b
    rw [hV, h4] at h1; rw [h3] at h2; omega
  have hW_inf_W0_eq : ∀ W : Submodule K ((Fin b → K) × (Fin b → K)), finrank K W = b → W ≤ hypPerp W →
      W ⊓ stdW0 K b = hypPerp ((W.map sndMap).map inrMap) ⊓ stdW0 K b := by
    intro W hdW hiso
    have hle : W ⊓ stdW0 K b ≤ hypPerp ((W.map sndMap).map inrMap) ⊓ stdW0 K b := by
      rintro ⟨x, y⟩ ⟨hW, hy0⟩
      change y = 0 at hy0; subst hy0; refine ⟨?_, rfl⟩
      rintro u hu
      rcases Submodule.mem_map.mp hu with ⟨y', hy', rfl⟩; rcases Submodule.mem_map.mp hy' with ⟨⟨x', y''⟩, hw', hy''⟩; change y'' = y' at hy''; subst hy''
      have hp := hiso hW (x', y'') hw'; change dotProduct x y'' + dotProduct x' 0 = 0 at hp; rw [dotProduct_zero, add_zero] at hp; change dotProduct x y'' + dotProduct 0 0 = 0; simpa using hp
    have h1 := hker_snd W; have h2 := hdim_emb_perp (W.map sndMap); have hfeq : finrank K ↥(W ⊓ stdW0 K b) = finrank K ↥(hypPerp ((W.map sndMap).map inrMap) ⊓ stdW0 K b) := by omega
    exact Submodule.eq_of_le_of_finrank_eq hle hfeq
  have hW1_W0 := hW_inf_W0_eq W₁ hd₁ hiso₁; have hW2_W0 := hW_inf_W0_eq W₂ hd₂ hiso₂; obtain ⟨A₁, hA₁_alt, hA₁_dot⟩ := exists_alt_bilin_of_ts W₁ hQ₁
  obtain ⟨A₂, hA₂_alt, hA₂_dot⟩ := exists_alt_bilin_of_ts W₂ hQ₂; let P12 : Submodule K (Fin b → K) := P₁ ⊓ P₂; let i1 : P12 →ₗ[K] P₁ := Submodule.inclusion inf_le_left; let i2 : P12 →ₗ[K] P₂ := Submodule.inclusion inf_le_right
  let B : P12 →ₗ[K] P12 →ₗ[K] K :=
    { toFun := fun y => (A₁ (i1 y)).comp i1 - (A₂ (i2 y)).comp i2
      map_add' := fun a c => by ext z; simp [map_add]; ring
      map_smul' := fun r a => by ext z; simp [map_smul, mul_sub] }
  have hBalt : ∀ y : P12, B y y = 0 := fun y => by change A₁ (i1 y) (i1 y) - A₂ (i2 y) (i2 y) = 0; rw [hA₁_alt, hA₂_alt, sub_self]
  obtain ⟨r, hr⟩ := alternating_bilin_rank_even (finrank K P12) P12 le_rfl B hBalt
  have hmap_eq : (W₁ ⊓ W₂).map sndMap = (LinearMap.ker B).map P12.subtype := by
    ext y; simp only [Submodule.mem_map, LinearMap.mem_ker]; constructor
    · rintro ⟨⟨x, y'⟩, ⟨h1, h2⟩, hy'⟩
      change y' = y at hy'; subst hy'; have hyP12 : y' ∈ P12 := ⟨Submodule.mem_map.mpr ⟨(x, y'), h1, rfl⟩, Submodule.mem_map.mpr ⟨(x, y'), h2, rfl⟩⟩; refine ⟨⟨y', hyP12⟩, ?_, rfl⟩
      ext z; change A₁ (i1 ⟨y', hyP12⟩) (i1 z) - A₂ (i2 ⟨y', hyP12⟩) (i2 z) = 0; rw [hA₁_dot x (i1 ⟨y', hyP12⟩) h1 (i1 z), hA₂_dot x (i2 ⟨y', hyP12⟩) h2 (i2 z)]; change dotProduct x z.1 - dotProduct x z.1 = 0; rw [sub_self]
    · rintro ⟨⟨y', hy'P12⟩, hBy', rfl⟩
      rcases Submodule.mem_map.mp hy'P12.1 with ⟨⟨x₁, y₁⟩, hx₁, hy₁⟩; change y₁ = y' at hy₁; subst y₁; rcases Submodule.mem_map.mp hy'P12.2 with ⟨⟨x₂, y₂⟩, hx₂, hy₂⟩; change y₂ = y' at hy₂; subst y₂
      have hdiff_perp : (x₁ - x₂, (0 : Fin b → K)) ∈ hypPerp (P12.map inrMap) := by
        intro u hu; rcases Submodule.mem_map.mp hu with ⟨z, hzP12, rfl⟩; have hz0 : A₁ (i1 ⟨y', hy'P12⟩) (i1 ⟨z, hzP12⟩) - A₂ (i2 ⟨y', hy'P12⟩) (i2 ⟨z, hzP12⟩) = 0 := congrArg (fun f => f ⟨z, hzP12⟩) hBy'
        rw [hA₁_dot x₁ _ hx₁ _, hA₂_dot x₂ _ hx₂ _] at hz0; change dotProduct (x₁ - x₂) z + dotProduct 0 0 = 0; rw [dotProduct_zero, add_zero, sub_dotProduct]; exact hz0
      have hP12_inr : P12.map inrMap = P₁.map inrMap ⊓ P₂.map inrMap := by
        ext ⟨a, c⟩; simp only [Submodule.mem_map, Submodule.mem_inf, P12, inrMap]; constructor
        · rintro ⟨q, ⟨hq1, hq2⟩, hEq⟩; exact ⟨⟨q, hq1, hEq⟩, ⟨q, hq2, hEq⟩⟩
        · rintro ⟨⟨q1, hq1, h1⟩, ⟨q2, hq2, h2⟩⟩
          have hq : q1 = q2 := congrArg Prod.snd (h1.trans h2.symm); subst hq; exact ⟨q1, ⟨hq1, hq2⟩, h1⟩
      rw [hP12_inr, hypPerp_inf_eq_sup, Submodule.mem_sup] at hdiff_perp; rcases hdiff_perp with ⟨u₁, hu₁, u₂, hu₂, hsum⟩
      have hu₁' : (u₁.1, (0 : Fin b → K)) ∈ W₁ ⊓ stdW0 K b := by
        rw [hW1_W0]; refine ⟨fun v hv => ?_, rfl⟩
        rcases Submodule.mem_map.mp hv with ⟨z, hz, rfl⟩; have h := hu₁ (inrMap z) (Submodule.mem_map.mpr ⟨z, hz, rfl⟩); change dotProduct u₁.1 z + dotProduct 0 u₁.2 = 0 at h; change dotProduct u₁.1 z + dotProduct 0 0 = 0; simpa using h
      have hu₂' : (u₂.1, (0 : Fin b → K)) ∈ W₂ ⊓ stdW0 K b := by
        rw [hW2_W0]; refine ⟨fun v hv => ?_, rfl⟩
        rcases Submodule.mem_map.mp hv with ⟨z, hz, rfl⟩; have h := hu₂ (inrMap z) (Submodule.mem_map.mpr ⟨z, hz, rfl⟩); change dotProduct u₂.1 z + dotProduct 0 u₂.2 = 0 at h; change dotProduct u₂.1 z + dotProduct 0 0 = 0; simpa using h
      have hsum1 : u₁.1 + u₂.1 = x₁ - x₂ := congrArg Prod.fst hsum; have hx_eq : x₁ - u₁.1 = x₂ + u₂.1 := funext fun i => by have hi := congrFun hsum1 i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linear_combination -hi
      have h1 : (x₁ - u₁.1, y') ∈ W₁ := by have hsub : (x₁, y') - (u₁.1, (0 : Fin b → K)) = (x₁ - u₁.1, y') := Prod.ext rfl (sub_zero y'); rw [← hsub]; exact W₁.sub_mem hx₁ hu₁'.1
      have h2 : (x₁ - u₁.1, y') ∈ W₂ := by rw [hx_eq]; have hadd : (x₂, y') + (u₂.1, (0 : Fin b → K)) = (x₂ + u₂.1, y') := Prod.ext rfl (add_zero y'); rw [← hadd]; exact W₂.add_mem hx₂ hu₂'.1
      exact ⟨(x₁ - u₁.1, y'), ⟨h1, h2⟩, rfl⟩
  have hinfW0 : (W₁ ⊓ W₂) ⊓ stdW0 K b = hypPerp ((P₁ ⊔ P₂).map inrMap) ⊓ stdW0 K b := by
    have h1 : (W₁ ⊓ W₂) ⊓ stdW0 K b = (W₁ ⊓ stdW0 K b) ⊓ (W₂ ⊓ stdW0 K b) := by ext z; simp only [Submodule.mem_inf]; tauto
    rw [h1, hW1_W0, hW2_W0]
    have h2 : (hypPerp (P₁.map inrMap) ⊓ stdW0 K b) ⊓ (hypPerp (P₂.map inrMap) ⊓ stdW0 K b) =
        (hypPerp (P₁.map inrMap) ⊓ hypPerp (P₂.map inrMap)) ⊓ stdW0 K b := by
      ext z; simp only [Submodule.mem_inf]; tauto
    rw [h2]
    have h3 : hypPerp (P₁.map inrMap) ⊓ hypPerp (P₂.map inrMap) = hypPerp ((P₁ ⊔ P₂).map inrMap) := by
      rw [Submodule.map_sup]; ext z; simp only [Submodule.mem_inf]
      exact ⟨fun ⟨hz1, hz2⟩ u hu => by
          rcases Submodule.mem_sup.mp hu with ⟨a, ha, c, hc, rfl⟩
          rw [map_add, hz1 a ha, hz2 c hc, add_zero],
        fun hz => ⟨fun a ha => hz a (Submodule.mem_sup_left ha), fun c hc => hz c (Submodule.mem_sup_right hc)⟩⟩
    rw [h3]
  have hrn12 := hker_snd (W₁ ⊓ W₂); rw [hmap_eq, Submodule.finrank_map_subtype_eq, hinfW0] at hrn12; have hdim_sup_perp := hdim_emb_perp (P₁ ⊔ P₂)
  have hdim_P12 := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂; have hrn1 := hker_snd W₁; have hrn2 := hker_snd W₂
  have hkerB_le : finrank K (LinearMap.ker B) ≤ finrank K P12 := Submodule.finrank_le _; have hrn1' : finrank K ↥(W₁ ⊓ stdW0 K b) + finrank K P₁ = b := hrn1.trans hd₁; have hrn2' : finrank K ↥(W₂ ⊓ stdW0 K b) + finrank K P₂ = b := hrn2.trans hd₂
  have hdim_P12' : finrank K ↥(P₁ ⊔ P₂) + finrank K P12 = finrank K P₁ + finrank K P₂ := hdim_P12; omega

/-! ### 3.2 Orthogonality Multiplicity Ceiling & Universal Odd-`b` `𝔽_q` Super-Constant Lower Bound -/

open Classical in
/-- Exact count `#{ z ∈ Q_b⁻¹(0) | ω_b(p, z) ≠ 0 } = (q - 1) * q^(2b - 2)` for `p ∈ Q_b⁻¹(0) \ {0}`. -/
private lemma hyperbolic_outside_perp_card {K : Type*} [Field K] [Fintype K] {b : ℕ} (hb : 1 ≤ b)
    (p : (Fin b → K) × (Fin b → K)) (hpQ : hyperbolicQ K b p = 0) (hp0 : p ≠ 0) :
    (Finset.univ.filter fun z : (Fin b → K) × (Fin b → K) =>
      hyperbolicQ K b z = 0 ∧ hyperbolicPolar K b p z ≠ 0).card =
      (Fintype.card K - 1) * Fintype.card K ^ (2 * b - 2) := by
  classical
  let q := Fintype.card K; have hq_pos : 0 < q := Fintype.card_pos; let V := (Fin b → K) × (Fin b → K); let A : Finset V := Finset.univ.filter fun z : V => hyperbolicQ K b z = 0 ∧ hyperbolicPolar K b p z ≠ 0
  let B : Finset V := Finset.univ.filter fun w : V => hyperbolicPolar K b p w ≠ 0
  have hcard_mul : A.card * q = B.card := by
    have hbij : (A ×ˢ (Finset.univ : Finset K)).card = B.card := by
      refine Finset.card_bij (fun x _ => x.1 + x.2 • p) ?_ ?_ ?_
      · rintro ⟨z, t⟩ hx
        have hz := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [map_add, map_smul, smul_eq_mul, hyperbolicPolar_self, hpQ, mul_zero, mul_zero, add_zero]; exact hz.2
      · rintro ⟨z₁, t₁⟩ hx₁ ⟨z₂, t₂⟩ hx₂ hEq
        have hz₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hx₁).1).2; have hz₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hx₂).1).2
        have hQ1 : hyperbolicQ K b (z₁ + t₁ • p) = t₁ * hyperbolicPolar K b p z₁ := by
          rw [hyperbolicQ_add, hz₁.1, zero_add, hyperbolicQ_smul, hpQ, mul_zero, add_zero,
            map_smul, smul_eq_mul, hyperbolicPolar_symm]
        have hQ2 : hyperbolicQ K b (z₂ + t₂ • p) = t₂ * hyperbolicPolar K b p z₂ := by
          rw [hyperbolicQ_add, hz₂.1, zero_add, hyperbolicQ_smul, hpQ, mul_zero, add_zero,
            map_smul, smul_eq_mul, hyperbolicPolar_symm]
        have hpol_eq : hyperbolicPolar K b p z₁ = hyperbolicPolar K b p z₂ := by have h1 := congrArg (hyperbolicPolar K b p) hEq; simp only [map_add, map_smul, smul_eq_mul, hyperbolicPolar_self, hpQ, mul_zero, add_zero] at h1; exact h1
        have ht : t₁ = t₂ := by have hQeq := congrArg (hyperbolicQ K b) hEq; rw [hQ1, hQ2, hpol_eq] at hQeq; exact mul_right_cancel₀ hz₂.2 hQeq
        subst ht; exact Prod.ext (add_right_cancel hEq) rfl
      · intro w hwB; have hw := (Finset.mem_filter.mp hwB).2; let t : K := hyperbolicQ K b w / hyperbolicPolar K b p w
        refine ⟨(w - t • p, t),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Finset.mem_univ _⟩,
          sub_add_cancel w (t • p)⟩
        · have hsub : w - t • p = w + (-t) • p := by rw [sub_eq_add_neg, neg_smul]
          rw [hsub, hyperbolicQ_add, hyperbolicQ_smul, hpQ, mul_zero, add_zero,
            map_smul, smul_eq_mul, hyperbolicPolar_symm]
          simp only [t, neg_mul, div_mul_cancel₀ _ hw, add_neg_cancel]
        · rw [map_sub, map_smul, smul_eq_mul, hyperbolicPolar_self, hpQ, mul_zero, mul_zero, sub_zero]; exact hw
    simpa [Finset.card_product, q] using hbij
  have hB_card : B.card = (q - 1) * q ^ (2 * b - 1) := by
    let L : V →ₗ[K] K := hyperbolicPolar K b p; have hL_ne : L ≠ 0 := fun h0 => hp0 (hyperbolicPolar_nondegen p fun z => congrArg (fun f => f z) h0)
    have hL_surj : Function.Surjective L := by
      have hex : ∃ v : V, L v ≠ 0 := by by_contra h; push Not at h; exact hL_ne (LinearMap.ext h)
      obtain ⟨v, hv⟩ := hex; intro c; exact ⟨(c * (L v)⁻¹) • v, by simp [mul_assoc, inv_mul_cancel₀ hv]⟩
    have hker_dim : finrank K (LinearMap.ker L) = 2 * b - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L; rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_self] at hrn; have hV : finrank K V = 2 * b := by simp [V]; ring
      omega
    have hker_card : (Finset.univ.filter fun w : V => hyperbolicPolar K b p w = 0).card = q ^ (2 * b - 1) := by
      have h1 : (Finset.univ.filter fun w : V => hyperbolicPolar K b p w = 0).card = Fintype.card (LinearMap.ker L) :=
        (Fintype.card_subtype (· ∈ LinearMap.ker L)).symm
      rw [h1, Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker L), hker_dim]
    have hcomp := card_filter_add_not (Finset.univ : Finset V) (fun w => hyperbolicPolar K b p w = 0)
    have hV_card : (Finset.univ : Finset V).card = q ^ (2 * b) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← pow_add]; congr 1; omega
    rw [hV_card, hker_card] at hcomp
    have hpow : q ^ (2 * b) = q * q ^ (2 * b - 1) := by
      conv_lhs => rw [show 2 * b = (2 * b - 1) + 1 by omega, pow_succ']
    have hZ : ((B.card : ℕ) : ℤ) = (((q - 1) * q ^ (2 * b - 1) : ℕ) : ℤ) := by
      have hcompZ : (q ^ (2 * b - 1) : ℤ) + (B.card : ℤ) = (q : ℤ) * (q ^ (2 * b - 1) : ℤ) := by
        exact_mod_cast (hpow ▸ hcomp)
      simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ q from hq_pos), Nat.cast_one]; push_cast at hcompZ ⊢; linarith
    exact_mod_cast hZ
  rw [hB_card] at hcard_mul
  have hpow : q ^ (2 * b - 1) = q ^ (2 * b - 2) * q := by
    conv_lhs => rw [show 2 * b - 1 = (2 * b - 2) + 1 by omega, pow_succ]
  rw [hpow, ← mul_assoc] at hcard_mul; exact Nat.eq_of_mul_eq_mul_right hq_pos hcard_mul

open Classical in
/-- Exact count `#{ z ∈ W | ω_b(p, z) ≠ 0 } = 0` if `p ∈ W`, else `(q - 1) * q^(b - 1)`. -/
private lemma hyperbolic_sheet_outside_perp_card {K : Type*} [Field K] [Fintype K] {b : ℕ} (hb : 1 ≤ b)
    (W : Submodule K ((Fin b → K) × (Fin b → K))) (hdW : finrank K W = b)
    (hQ : ∀ w ∈ W, hyperbolicQ K b w = 0) (p : (Fin b → K) × (Fin b → K)) :
    (Finset.univ.filter fun z : (Fin b → K) × (Fin b → K) =>
      z ∈ W ∧ hyperbolicPolar K b p z ≠ 0).card =
      if p ∈ W then 0 else (Fintype.card K - 1) * Fintype.card K ^ (b - 1) := by
  classical
  let q := Fintype.card K; have hq_pos : 0 < q := Fintype.card_pos; have hiso : W ≤ hypPerp W := (hyperbolic_const_sheet_totally_isotropic 0 W 0 (by simpa using hQ)).1
  have hperp : hypPerp W = W := (Submodule.eq_of_le_of_finrank_eq hiso (by have := finrank_add_finrank_hypPerp W; omega)).symm; split_ifs with hpW
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro z _ ⟨hzW, hne⟩; exact hne (hiso hpW z hzW)
  · let L : W →ₗ[K] K := (hyperbolicPolar K b p).comp W.subtype; have hL_ne : L ≠ 0 := fun h0 => hpW (hperp ▸ fun w hw => congrArg (fun f => f ⟨w, hw⟩) h0)
    have hL_surj : Function.Surjective L := by
      have hex : ∃ w : W, L w ≠ 0 := by by_contra h; push Not at h; exact hL_ne (LinearMap.ext h)
      obtain ⟨w, hw⟩ := hex; intro c; exact ⟨(c * (L w)⁻¹) • w, by simp [mul_assoc, inv_mul_cancel₀ hw]⟩
    have hker_dim : finrank K (LinearMap.ker L) = b - 1 := by have hrn := LinearMap.finrank_range_add_finrank_ker L; rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_self, hdW] at hrn; omega
    have hcard_eq : (Finset.univ.filter fun z : (Fin b → K) × (Fin b → K) =>
        z ∈ W ∧ hyperbolicPolar K b p z ≠ 0).card = (Finset.univ.filter fun w : W => L w ≠ 0).card :=
      Finset.card_bij (fun z hz => ⟨z, (Finset.mem_filter.mp hz).2.1⟩)
        (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.2⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨z, hzW⟩ hz => ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzW, (Finset.mem_filter.mp hz).2⟩, rfl⟩)
    rw [hcard_eq]
    have hker_card : (Finset.univ.filter fun w : W => L w = 0).card = q ^ (b - 1) := by
      have h1 : (Finset.univ.filter fun w : W => L w = 0).card = Fintype.card (LinearMap.ker L) :=
        (Fintype.card_subtype (· ∈ LinearMap.ker L)).symm
      rw [h1, Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker L), hker_dim]
    have hcomp := card_filter_add_not (Finset.univ : Finset W) (fun w => L w = 0); rw [Finset.card_univ, Module.card_eq_pow_finrank (K := K) (V := W), hdW, hker_card] at hcomp
    have hpow : q ^ b = q * q ^ (b - 1) := by conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
    have hZ : (((Finset.univ.filter fun w : W => L w ≠ 0).card : ℕ) : ℤ) =
        (((q - 1) * q ^ (b - 1) : ℕ) : ℤ) := by
      have hcompZ : (q ^ (b - 1) : ℤ) + ((Finset.univ.filter fun w : W => L w ≠ 0).card : ℤ) =
          (q : ℤ) * (q ^ (b - 1) : ℤ) := by exact_mod_cast (hpow ▸ hcomp)
      simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ q from hq_pos), Nat.cast_one]; push_cast at hcompZ ⊢; linarith
    exact_mod_cast hZ

open Classical in
/-- Universal orthogonality multiplicity ceiling: `q^(b - 1) + m(p) ≤ |I|` for EVERY `p ∈ Q_b⁻¹(0) \ {0}`! -/
private lemma hyperbolic_linear_cover_mult_le {K : Type*} [Field K] [Fintype K] {b : ℕ} (hb : 1 ≤ b)
    {ι : Type*} (I : Finset ι) (W : ι → Submodule K ((Fin b → K) × (Fin b → K)))
    (hdim : ∀ α ∈ I, finrank K (W α) = b)
    (hQ : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K b w = 0)
    (hcov : ∀ z : (Fin b → K) × (Fin b → K), hyperbolicQ K b z = 0 → ∃ α ∈ I, z ∈ W α)
    (p : (Fin b → K) × (Fin b → K)) (hpQ : hyperbolicQ K b p = 0) (hp0 : p ≠ 0) :
    Fintype.card K ^ (b - 1) + (I.filter fun α => p ∈ W α).card ≤ I.card := by
  classical
  let q := Fintype.card K; have hq2 : 2 ≤ q := Fintype.one_lt_card; let Ep : Finset ((Fin b → K) × (Fin b → K)) := Finset.univ.filter fun z => hyperbolicQ K b z = 0 ∧ hyperbolicPolar K b p z ≠ 0; let Iout : Finset ι := I.filter fun α => p ∉ W α
  have hEp_cov : Ep ⊆ Iout.biUnion fun α =>
      Finset.univ.filter fun z => z ∈ W α ∧ hyperbolicPolar K b p z ≠ 0 := by
    intro z hz; have hz' := (Finset.mem_filter.mp hz).2; obtain ⟨α, hαI, hzW⟩ := hcov z hz'.1
    have hp_not : p ∉ W α := fun hpW =>
      hz'.2 ((hyperbolic_const_sheet_totally_isotropic 0 (W α) 0 (by simpa using hQ α hαI)).1 hpW z hzW)
    exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_filter.mpr ⟨hαI, hp_not⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzW, hz'.2⟩⟩
  have hcard_le : Ep.card ≤ Iout.card * ((q - 1) * q ^ (b - 1)) := by
    calc Ep.card
        ≤ (Iout.biUnion fun α => Finset.univ.filter fun z => z ∈ W α ∧ hyperbolicPolar K b p z ≠ 0).card :=
          Finset.card_le_card hEp_cov
      _ ≤ ∑ α ∈ Iout, (Finset.univ.filter fun z => z ∈ W α ∧ hyperbolicPolar K b p z ≠ 0).card :=
          Finset.card_biUnion_le
      _ = ∑ _α ∈ Iout, ((q - 1) * q ^ (b - 1)) := Finset.sum_congr rfl fun α hα => by
          have hα' := Finset.mem_filter.mp hα
          rw [hyperbolic_sheet_outside_perp_card hb (W α) (hdim α hα'.1) (hQ α hα'.1) p]
          simp only [hα'.2, ↓reduceIte]; rfl
      _ = Iout.card * ((q - 1) * q ^ (b - 1)) := by simp
  rw [hyperbolic_outside_perp_card hb p hpQ hp0] at hcard_le; have hpow : q ^ (2 * b - 2) = q ^ (b - 1) * q ^ (b - 1) := by rw [← pow_add]; congr 1; omega
  change (q - 1) * q ^ (2 * b - 2) ≤ _ at hcard_le; rw [hpow] at hcard_le
  have hIout_ge : q ^ (b - 1) ≤ Iout.card := Nat.le_of_mul_le_mul_right
    (by have heq : q ^ (b - 1) * ((q - 1) * q ^ (b - 1)) = (q - 1) * (q ^ (b - 1) * q ^ (b - 1)) := by ring
        rw [heq]; exact hcard_le)
    (Nat.mul_pos (by omega) (Nat.pow_pos Fintype.card_pos))
  have hpart := card_filter_add_not I (fun α => p ∈ W α); change (I.filter fun α => p ∈ W α).card + Iout.card = I.card at hpart; change q ^ (b - 1) + (I.filter fun α => p ∈ W α).card ≤ I.card; omega

/-- **`[ADVANCE B1.2]` Universal Odd-`b` Linear Cover Inequality Over Every Finite Field `𝔽_q` (`b = 2k + 1`):**
  `N * (N - 2) * (q - 1) ≤ 2 * (N - q^{2k}) * (N - q^{2k} - 1) * (q^{2k+1} - 1)`
proving **`cover_linear(Q_{2k+1}⁻¹(0), 𝔽_q) ≥ q^{2k} + Ω(q^k)`**! -/
theorem hyperbolic_odd_fq_linear_cover_ineq {K : Type*} [Field K] [Fintype K] {k : ℕ} (hk : 1 ≤ k)
    {ι : Type*} (I : Finset ι)
    (W : ι → Submodule K ((Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K)))
    (hQ : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K (2 * k + 1) w = 0)
    (hcov : ∀ z : (Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K),
      hyperbolicQ K (2 * k + 1) z = 0 → ∃ α ∈ I, z ∈ W α) :
    let q := Fintype.card K; let N := I.card
    q ^ (2 * k) + 1 ≤ N ∧
    N * (N - 2) * (q - 1) ≤
      2 * (N - q ^ (2 * k)) * (N - q ^ (2 * k) - 1) * (q ^ (2 * k + 1) - 1) := by
  classical
  let b := 2 * k + 1; let q := Fintype.card K; let N := I.card; have hb : 1 ≤ b := by omega
  have hq2 : 2 ≤ q := Fintype.one_lt_card; have hq_pos : 0 < q := Fintype.card_pos
  have hext : ∀ α : ι, ∃ W' : Submodule K ((Fin b → K) × (Fin b → K)),
      α ∈ I → finrank K W' = b ∧ W α ≤ W' ∧ ∀ w ∈ W', hyperbolicQ K b w = 0 := fun α => by
    by_cases hα : α ∈ I
    · obtain ⟨W', hd, hle, hQ'⟩ := hyperbolic_linear_extends_to_max (W α) (hQ α hα); exact ⟨W', fun _ => ⟨hd, hle, hQ'⟩⟩
    · exact ⟨⊥, fun h => absurd h hα⟩
  choose W' hW' using hext; have hcov' : ∀ z : (Fin b → K) × (Fin b → K), hyperbolicQ K b z = 0 → ∃ α ∈ I, z ∈ W' α := fun z hz => by obtain ⟨α, hα, hzW⟩ := hcov z hz; exact ⟨α, hα, (hW' α hα).2.1 hzW⟩
  let Fnz : Finset ((Fin b → K) × (Fin b → K)) := Finset.univ.filter fun p => hyperbolicQ K b p = 0 ∧ p ≠ 0
  have hFnz_card : Fnz.card = (q ^ (2 * k) + 1) * (q ^ b - 1) := by
    have hF0 := hyperbolic_fiber0_card_general (K := K) hb
    have h0_mem : (0 : (Fin b → K) × (Fin b → K)) ∈
        Finset.univ.filter (fun p : (Fin b → K) × (Fin b → K) => hyperbolicQ K b p = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hyperbolicQ, dotProduct]⟩
    have herase : Fnz = (Finset.univ.filter fun p : (Fin b → K) × (Fin b → K) =>
        hyperbolicQ K b p = 0).erase 0 := by
      ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
    rw [herase, Finset.card_erase_of_mem h0_mem, hF0, show b - 1 = 2 * k by omega]; have hqb : q ^ b = q ^ (2 * k) * q := by rw [show b = 2 * k + 1 by rfl, pow_succ]
    have h1 : 1 ≤ q ^ b := Nat.one_le_pow b q hq_pos; have h2 : 1 ≤ q ^ (2 * k) * (q ^ b + q - 1) := Nat.mul_pos (Nat.one_le_pow _ q hq_pos) (by omega)
    have hZ : ((q ^ (2 * k) * (q ^ b + q - 1) - 1 : ℕ) : ℤ) = (((q ^ (2 * k) + 1) * (q ^ b - 1) : ℕ) : ℤ) := by
      simp only [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_add, Nat.cast_sub h1, Nat.cast_one]; have hsubq : ((q ^ b + q - 1 : ℕ) : ℤ) = (q ^ b : ℤ) + (q : ℤ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ q ^ b + q)]; push_cast; ring
      rw [hsubq]; have hqbZ : ((q ^ b : ℕ) : ℤ) = ((q ^ (2 * k) : ℕ) : ℤ) * (q : ℤ) := by exact_mod_cast hqb
      push_cast at hqbZ ⊢; nlinarith
    exact_mod_cast hZ
  have hsheet_nz_card : ∀ α ∈ I, (Fnz.filter fun p => p ∈ W' α).card = q ^ b - 1 := fun α hα => by
    have hsub : (Fnz.filter fun p => p ∈ W' α) =
        (Finset.univ.filter fun p : (Fin b → K) × (Fin b → K) => p ∈ W' α).erase 0 := by
      ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; exact ⟨fun ⟨⟨_, hp0⟩, hpW⟩ => ⟨hp0, hpW⟩, fun ⟨hp0, hpW⟩ => ⟨⟨(hW' α hα).2.2 p hpW, hp0⟩, hpW⟩⟩
    rw [hsub, card_sub_nz (W' α), (hW' α hα).1]
  let m : ((Fin b → K) × (Fin b → K)) → ℕ := fun p => (I.filter fun α => p ∈ W' α).card
  have hm_ge1 : ∀ p ∈ Fnz, 1 ≤ m p := fun p hp => by obtain ⟨α, hα, hpW⟩ := hcov' p (Finset.mem_filter.mp hp).2.1; exact Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, hpW⟩⟩
  have hN_ge : q ^ (2 * k) + 1 ≤ N := by
    let p0 : (Fin b → K) × (Fin b → K) := (Pi.single ⟨0, by omega⟩ 1, 0)
    have hp0F : p0 ∈ Fnz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [p0, hyperbolicQ, dotProduct],
      fun h0 => by have h1 := congrFun (congrArg Prod.fst h0) ⟨0, by omega⟩; simp [p0] at h1⟩
    have hle := hyperbolic_linear_cover_mult_le hb I W' (fun α hα => (hW' α hα).1)
      (fun α hα => (hW' α hα).2.2) hcov' p0 (Finset.mem_filter.mp hp0F).2.1 (Finset.mem_filter.mp hp0F).2.2
    have hm1 := hm_ge1 p0 hp0F; have hbm1 : b - 1 = 2 * k := by omega
    change q ^ (b - 1) + m p0 ≤ N at hle; rw [hbm1] at hle; omega
  refine ⟨hN_ge, ?_⟩
  let c := N - q ^ (2 * k)
  have hm_le_c : ∀ p ∈ Fnz, m p ≤ c := fun p hp => by
    have hle := hyperbolic_linear_cover_mult_le hb I W' (fun α hα => (hW' α hα).1)
      (fun α hα => (hW' α hα).2.2) hcov' p (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
    change q ^ (b - 1) + m p ≤ N at hle; rw [show b - 1 = 2 * k by omega] at hle; omega
  have hsum_m : ∑ p ∈ Fnz, m p = N * (q ^ b - 1) := by rw [sum_mult_eq, Finset.sum_congr rfl hsheet_nz_card, Finset.sum_const, smul_eq_mul]
  have hsum_ex : ∑ p ∈ Fnz, (m p - 1) = (c - 1) * (q ^ b - 1) := by
    have hadd : ∑ p ∈ Fnz, (m p - 1) + Fnz.card = ∑ p ∈ Fnz, m p := by rw [show Fnz.card = ∑ _p ∈ Fnz, 1 by simp, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (hm_ge1 p hp)
    rw [hsum_m, hFnz_card,
      show N * (q ^ b - 1) = (q ^ (2 * k) + 1) * (q ^ b - 1) + (c - 1) * (q ^ b - 1) by
        rw [← add_mul]; congr 1; omega] at hadd
    omega
  have hub : ∑ p ∈ Fnz, m p * (m p - 1) ≤ c * (c - 1) * (q ^ b - 1) := by
    calc ∑ p ∈ Fnz, m p * (m p - 1) ≤ ∑ p ∈ Fnz, c * (m p - 1) :=
          Finset.sum_le_sum fun p hp => Nat.mul_le_mul_right _ (hm_le_c p hp)
      _ = c * ∑ p ∈ Fnz, (m p - 1) := (Finset.mul_sum _ _ _).symm
      _ = c * (c - 1) * (q ^ b - 1) := by rw [hsum_ex]; ring
  let G : Finset ι := I.filter fun α => finrank K ↥(W' α ⊓ stdW0 K b) % 2 = 0; let L : Finset ι := I.filter fun α => ¬ (finrank K ↥(W' α ⊓ stdW0 K b) % 2 = 0); have hGL_card : G.card + L.card = N := card_filter_add_not I _
  have hsame_ge : ∀ α ∈ I, ∀ β ∈ I,
      finrank K ↥(W' α ⊓ stdW0 K b) % 2 = finrank K ↥(W' β ⊓ stdW0 K b) % 2 →
      q - 1 ≤ (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card := fun α hα β hβ hpar => by
    have hodd := hyperbolic_max_ts_inter_parity (W' α) (W' β) (hW' α hα).1 (hW' β hβ).1
      (hW' α hα).2.2 (hW' β hβ).2.2
    have hdim_ge1 : 1 ≤ finrank K ↥(W' α ⊓ W' β) := by
      have : finrank K ↥(W' α ⊓ W' β) % 2 = 1 := by omega
      omega
    have hsub : (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β) =
        (Finset.univ.filter fun p : (Fin b → K) × (Fin b → K) => p ∈ (W' α ⊓ W' β : Submodule K _)).erase 0 := by
      ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Submodule.mem_inf]; exact ⟨fun ⟨⟨_, hp0⟩, h1, h2⟩ => ⟨hp0, h1, h2⟩, fun ⟨hp0, h1, h2⟩ => ⟨⟨(hW' α hα).2.2 p h1, hp0⟩, h1, h2⟩⟩
    rw [hsub, card_sub_nz (W' α ⊓ W' β)]; have hqle : q ^ 1 ≤ q ^ finrank K ↥(W' α ⊓ W' β) := Nat.pow_le_pow_right hq_pos hdim_ge1; rw [pow_one] at hqle; change q - 1 ≤ q ^ finrank K ↥(W' α ⊓ W' β) - 1; omega
  have hfam_lb : ∀ S : Finset ι, S ⊆ I →
      (∀ α ∈ S, ∀ β ∈ S, finrank K ↥(W' α ⊓ stdW0 K b) % 2 = finrank K ↥(W' β ⊓ stdW0 K b) % 2) →
      S.card * (S.card - 1) * (q - 1) ≤
        ∑ α ∈ S, ∑ β ∈ I.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card := fun S hSI hpar => by
    calc S.card * (S.card - 1) * (q - 1)
        = ∑ α ∈ S, ∑ _β ∈ S.erase α, (q - 1) := by
            rw [Finset.sum_congr rfl fun α hα => by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hα]]
            simp [mul_assoc]
      _ ≤ ∑ α ∈ S, ∑ β ∈ S.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card :=
          Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ =>
            hsame_ge α (hSI hα) β (hSI (Finset.mem_of_mem_erase hβ)) (hpar α hα β (Finset.mem_of_mem_erase hβ))
      _ ≤ ∑ α ∈ S, ∑ β ∈ I.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card :=
          Finset.sum_le_sum fun α _ => Finset.sum_le_sum_of_subset (Finset.erase_subset_erase α hSI)
  have hlb_fam : (G.card * (G.card - 1) + L.card * (L.card - 1)) * (q - 1) ≤
      ∑ p ∈ Fnz, m p * (m p - 1) := by
    rw [sum_mult_pair_eq]
    have hsplit : ∑ α ∈ I, ∑ β ∈ I.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card =
        ∑ α ∈ G, ∑ β ∈ I.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card +
        ∑ α ∈ L, ∑ β ∈ I.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]; congr 1; ext α; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [hsplit, add_mul]
    exact Nat.add_le_add
      (hfam_lb G (Finset.filter_subset _ _) fun α hα β hβ =>
        (Finset.mem_filter.mp hα).2.trans (Finset.mem_filter.mp hβ).2.symm)
      (hfam_lb L (Finset.filter_subset _ _) fun α hα β hβ => by
        have h1 := (Finset.mem_filter.mp hα).2; have h2 := (Finset.mem_filter.mp hβ).2; omega)
  have hcs : N * (N - 2) ≤ 2 * (G.card * (G.card - 1) + L.card * (L.card - 1)) := by
    have hN2 : 2 ≤ N := by have : 1 ≤ q ^ (2 * k) := Nat.one_le_pow _ q hq_pos; omega
    have hZ : ((N * (N - 2) : ℕ) : ℤ) ≤ ((2 * (G.card * (G.card - 1) + L.card * (L.card - 1)) : ℕ) : ℤ) := by
      have hcase : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) ^ 2 - (n : ℤ) := fun n => by
        cases n with | zero => simp | succ x => simp [Nat.cast_add]; ring
      have hGLZ : (G.card : ℤ) + (L.card : ℤ) = (N : ℤ) := by exact_mod_cast hGL_card
      rw [Nat.cast_mul, Nat.cast_sub hN2, Nat.cast_mul, Nat.cast_add, hcase G.card, hcase L.card]
      push_cast; nlinarith [sq_nonneg ((G.card : ℤ) - (L.card : ℤ))]
    exact_mod_cast hZ
  have h1 := Nat.mul_le_mul_right (q - 1) hcs; have h2 : 2 * (G.card * (G.card - 1) + L.card * (L.card - 1)) * (q - 1) ≤ 2 * (c * (c - 1) * (q ^ b - 1)) := by have := Nat.mul_le_mul_left 2 (hlb_fam.trans hub); linarith
  have h3 := h1.trans h2; simpa [mul_assoc] using h3

/-- **`[ADVANCE B1.2B]` Universal Odd-`b` ALL-AFFINE Cover Inequality Over Every `𝔽_q` (`q ≥ 3`):** -/
theorem hyperbolic_odd_fq_affine_cover_ineq {K : Type*} [Field K] [Fintype K]
    (hK3 : ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1) {k : ℕ} (hk : 1 ≤ k)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K))
    (W : ι → Submodule K ((Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K (2 * k + 1) (z α + w) = 0)
    (hcov : ∀ p : (Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K),
      hyperbolicQ K (2 * k + 1) p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    let q := Fintype.card K; let N := I.card
    q ^ (2 * k) + 1 ≤ N ∧
    N * (N - 2) * (q - 1) ≤
      2 * (N - q ^ (2 * k)) * (N - q ^ (2 * k) - 1) * (q ^ (2 * k + 1) - 1) := by
  classical
  have hlift : ∀ α : ι, ∃ W' : Submodule K ((Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K)),
      α ∈ I → (∀ p ∈ affineSheetSet (z α) (W α), p ∈ W') ∧
        ∀ w ∈ W', hyperbolicQ K (2 * k + 1) w = 0 := fun α => by
    by_cases hα : α ∈ I
    · obtain ⟨W', _, hsub, hQ⟩ := hyperbolic_affine_sheet_lifts_to_linear hK3 (z α) (W α) (hin α hα); exact ⟨W', fun _ => ⟨hsub, hQ⟩⟩
    · exact ⟨⊥, fun h => absurd h hα⟩
  choose W' hW' using hlift
  exact hyperbolic_odd_fq_linear_cover_ineq hk I W'
    (fun α hα => (hW' α hα).2)
    (fun p hp => by obtain ⟨α, hα, hmem⟩ := hcov p hp; exact ⟨α, hα, (hW' α hα).1 p hmem⟩)

/-- **`[ADVANCE B1.2C]` Upgraded `Q_5⁻¹(0)` Lower Bound Over `𝔽₃` (`≥ 88`, Tightening `[83, 91]` → `[88, 91]`; prior lower bound `83` vs. upper bound `91`):** -/
theorem hyperbolic_b5_f3_cover_ge_88 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → ZMod 3) × (Fin 5 → ZMod 3))
    (W : ι → Submodule (ZMod 3) ((Fin 5 → ZMod 3) × (Fin 5 → ZMod 3)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 3) 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → ZMod 3) × (Fin 5 → ZMod 3),
      hyperbolicQ (ZMod 3) 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    88 ≤ I.card := by
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hge, hineq⟩ := hyperbolic_odd_fq_affine_cover_ineq ⟨(2 : ZMod 3), h20, h21⟩
    (k := 2) (by omega) I z W hin hcov
  rw [ZMod.card] at hge hineq; norm_num at hge hineq; by_contra hlt; push Not at hlt; have : I.card ≤ 87 := by omega
  interval_cases h : I.card <;> omega

/-- **`[ADVANCE B1.2D]` Upgraded `Q_5⁻¹(0)` Lower Bound Over `𝔽₄` (`≥ 267`, Tightening `[258, 274]` → `[267, 274]`; prior lower bound `258` vs. upper bound `274`):** -/
theorem hyperbolic_b5_f4_cover_ge_267 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → F4) × (Fin 5 → F4))
    (W : ι → Submodule F4 ((Fin 5 → F4) × (Fin 5 → F4)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ F4 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → F4) × (Fin 5 → F4),
      hyperbolicQ F4 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    267 ≤ I.card := by
  obtain ⟨hge, hineq⟩ := hyperbolic_odd_fq_affine_cover_ineq ⟨F4.omega, F4.omega_ne_zero, F4.omega_ne_one⟩
    (k := 2) (by omega) I z W hin hcov
  rw [F4.card_eq_four] at hge hineq; norm_num at hge hineq; by_contra hlt; push Not at hlt; have : I.card ≤ 266 := by omega
  interval_cases h : I.card <;> omega

open Classical in
/-- **`[ADVANCE B1.2E]` Upgraded `t`-Block `Q_5` `𝔽₄`-Sound `Res(⊕)` First-Capture Seam Cover (`≥ 267 · 257^{t - 1}`):** -/
theorem res_xor_f4_tblock_q5_seam_cover_ge {t n : ℕ} (ht : 1 ≤ t)
    (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n)))
    (hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation n Clauses)
    (π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin 5 → F4) × (Fin 5 → F4)))
    (hsurj_var : ∀ f : Fin t → (Fin 5 → F4) × (Fin 5 → F4),
      (∀ i : Fin t, hyperbolicQ F4 5 (f i) = 0) → ∃ z ∈ variety F4 F, π z = f)
    (hconf : ∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
      ∀ z ∈ sheet F4 pf.lines[u.1], ∀ i : Fin t, hyperbolicQ F4 5 (π z i) = 0) :
    267 * 257 ^ (t - 1) ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
      IsFirstCaptureSeamStep F4 F pf.lines u.1).card := by
  classical
  let I : Finset (Fin pf.lines.length) := Finset.univ.filter fun u =>
    IsFirstCaptureSeamStep F4 F pf.lines u.1
  have hpick : ∀ u : Fin pf.lines.length, ∃ z₀ : Fin n → F4, u ∈ I → z₀ ∈ sheet F4 pf.lines[u.1] := fun u => by
    by_cases hu : u ∈ I
    · obtain ⟨_, _, z₀, _, hz₀, _⟩ := (Finset.mem_filter.mp hu).2; exact ⟨z₀, fun _ => hz₀⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose z₀ hz₀ using hpick
  have hlb := hyperbolic_prod_cover_lb_general (K := F4) ⟨F4.omega, F4.omega_ne_zero, F4.omega_ne_one⟩
    (b := 5) (by omega) (L := 267) hyperbolic_b5_f4_cover_ge_267 t ht I
    (fun u => π (z₀ u)) (fun u => (clauseDir F4 pf.lines[u.1]).map π)
    (fun u hu w hw i => by
      rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩; have hzv : z₀ u + v ∈ sheet F4 pf.lines[u.1] := by rw [(sheet_eq_affine_and_codim_invariance F4 pf.lines[u.1]).1 (z₀ u) (hz₀ u hu)]; simpa using hv
      rw [show π (z₀ u) i + π v i = π (z₀ u + v) i by simp [map_add]]
      exact hconf u (Finset.mem_filter.mp hu).2 (z₀ u + v) hzv i)
    (fun f hf => by
      obtain ⟨z, hzV, rfl⟩ := hsurj_var f hf; obtain ⟨u, hu, p₀, q₀, _, _, _, _, _, hbin, hleak, _, hmin⟩ := seam_conservation_cover F4 F Clauses hsound pf z hzV; let uFin : Fin pf.lines.length := ⟨u, hu⟩
      have huI : uFin ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨p₀, q₀, hbin⟩, hu, z, hzV, hleak.1.2, hmin⟩⟩; refine ⟨uFin, huI, ?_⟩
      have hdiff : z - z₀ uFin ∈ clauseDir F4 pf.lines[uFin.1] := ((sheet_eq_affine_and_codim_invariance F4 pf.lines[uFin.1]).1 (z₀ uFin) (hz₀ uFin huI) z).mp hleak.1.2
      rw [← map_sub]; exact Submodule.mem_map_of_mem hdiff)
  have h257 : Fintype.card F4 ^ (5 - 1) + 1 = 257 := by rw [F4.card_eq_four]; norm_num
  rwa [h257] at hlb

/-! ### 3.3 Exact `cover_linear(Q_5⁻¹(0), 𝔽₂) = 20` (`[ADVANCE B1.3]`) -/

private lemma min_pair_sum_19 (a b : ℕ) (h : a + b = 19) :
    162 ≤ a * (a - 1) + b * (b - 1) := by
  have hZ : (162 : ℤ) ≤ ((a * (a - 1) + b * (b - 1) : ℕ) : ℤ) := by
    have hcase : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) ^ 2 - (n : ℤ) := fun n => by
      cases n with | zero => simp | succ x => simp [Nat.cast_add]; ring
    rw [Nat.cast_add, hcase a, hcase b]; have hab : (a : ℤ) + (b : ℤ) = 19 := by exact_mod_cast h
    have hne : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
    have habs := Int.one_le_abs hne; nlinarith [sq_abs ((a : ℤ) - (b : ℤ))]
  exact_mod_cast hZ

private lemma q5_f2_linear19_arith_cases (g l eG eL e2 c0 c1 c2 c3 IG IL : ℕ)
    (hgl : g + l = 19)
    (hbal : g * (g - 1) + l * (l - 1) + 12 * eG + 12 * eL + 6 * e2 = 186)
    (hc : c0 + c1 + c2 + c3 = 31)
    (hIG : IG = c1 + 2 * c2 + 3 * c3) (hIL : IL = 3 * c0 + 2 * c1 + c2)
    (hGG : 2 * c2 + 6 * c3 = g * (g - 1) + 12 * eG)
    (hLL : 2 * c1 + 6 * c0 = l * (l - 1) + 12 * eL)
    (hGL : 4 * (c1 + c2) = 6 * e2) (hmod : IG % 6 = g % 6) :
    (g = 12 ∧ l = 7 ∧ eG = 0 ∧ eL = 1 ∧ e2 = 0 ∧ IG = 66 ∧ IL = 27) ∨
    (g = 12 ∧ l = 7 ∧ eG = 1 ∧ eL = 0 ∧ e2 = 0 ∧ IG = 72 ∧ IL = 21 ∧ c0 = 7 ∧ c1 = 0 ∧ c2 = 0) ∨
    (g = 9 ∧ l = 10 ∧ eG = 0 ∧ eL = 1 ∧ e2 = 2 ∧ IG = 39 ∧ IL = 54) ∨
    (g = 9 ∧ l = 10 ∧ eG = 1 ∧ eL = 0 ∧ e2 = 2 ∧ IG = 45 ∧ IL = 48) := by
  have hg_rng : 6 ≤ g ∧ g ≤ 13 := by
    have h186 : g * (g - 1) + l * (l - 1) ≤ 186 := by omega
    have hZ : ((g * (g - 1) + l * (l - 1) : ℕ) : ℤ) ≤ 186 := by exact_mod_cast h186
    have hcase : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) ^ 2 - (n : ℤ) := fun n => by
      cases n with | zero => simp | succ x => simp [Nat.cast_add]; ring
    rw [Nat.cast_add, hcase g, hcase l] at hZ; have hglZ : (g : ℤ) + (l : ℤ) = 19 := by exact_mod_cast hgl
    have : 6 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 13 := by constructor <;> nlinarith
    omega
  obtain ⟨hg1, hg2⟩ := hg_rng; have hl : l = 19 - g := by omega
  subst hl
  interval_cases g
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · have heG_le : eG ≤ 2 := by omega
    have heL_le : eL ≤ 2 := by omega
    interval_cases eG <;> interval_cases eL
    · exfalso; omega
    · right; right; left; refine ⟨rfl, rfl, rfl, rfl, by omega, by omega, by omega⟩
    · exfalso; omega
    · right; right; right; refine ⟨rfl, rfl, rfl, rfl, by omega, by omega, by omega⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · have heG_le : eG ≤ 1 := by omega
    interval_cases eG
    · left; refine ⟨rfl, rfl, rfl, by omega, by omega, by omega, by omega⟩
    · right; left; refine ⟨rfl, rfl, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exfalso; omega

open Classical in
/-- Stage 1 of `ip_f2_b5_linear_cover_exact_20`: any 19-sheet maximal totally singular cover of
`Q_5⁻¹(0)` over `𝔽₂` possesses a unique 5-dimensional totally singular concentration space `Wstar`
with multiplicity `3` on `Wstar \ {0}` and multiplicity `1` on `(Q_5⁻¹(0) \ {0}) \ Wstar`. -/
private lemma ip_f2_b5_linear19_extract_Wstar {ι : Type*} (I : Finset ι)
    (W' : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))
    (hcard19 : I.card = 19)
    (hdim5 : ∀ α ∈ I, finrank (ZMod 2) (W' α) = 5)
    (hQ' : ∀ α ∈ I, ∀ w ∈ W' α, hyperbolicQ (ZMod 2) 5 w = 0)
    (hcov' : ∀ z : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)), hyperbolicQ (ZMod 2) 5 z = 0 → ∃ α ∈ I, z ∈ W' α) :
    ∃ Wstar : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)),
      finrank (ZMod 2) Wstar = 5 ∧
      (∀ w ∈ Wstar, hyperbolicQ (ZMod 2) 5 w = 0) ∧
      (∀ p : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)), hyperbolicQ (ZMod 2) 5 p = 0 → p ≠ 0 →
        (I.filter fun α => p ∈ W' α).card = if p ∈ Wstar then 3 else 1) := by
  classical
  let Fnz : Finset ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) := Finset.univ.filter fun p => hyperbolicQ (ZMod 2) 5 p = 0 ∧ p ≠ 0
  have hFnz_card : Fnz.card = 527 := by
    have hF0 : (Finset.univ.filter fun p : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => hyperbolicQ (ZMod 2) 5 p = 0).card = 528 := by
      have h := hyperbolic_fiber0_card_general (K := ZMod 2) (b := 5) (by omega); rw [ZMod.card] at h; norm_num at h; rw [← h]; congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h0_mem : (0 : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))) ∈ Finset.univ.filter (fun p : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => hyperbolicQ (ZMod 2) 5 p = 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hyperbolicQ, dotProduct]⟩
    have herase : Fnz = (Finset.univ.filter fun p : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => hyperbolicQ (ZMod 2) 5 p = 0).erase 0 := by
      ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    rw [herase, Finset.card_erase_of_mem h0_mem, hF0]
  have hW'_nz : ∀ α ∈ I, (Fnz.filter fun p => p ∈ W' α).card = 31 := fun α hα => by
    have hsub : (Fnz.filter fun p => p ∈ W' α) = (Finset.univ.filter fun p : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => p ∈ W' α).erase 0 := by
      ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; exact ⟨fun ⟨⟨_, hp0⟩, hpW⟩ => ⟨hp0, hpW⟩, fun ⟨hp0, hpW⟩ => ⟨⟨hQ' α hα p hpW, hp0⟩, hpW⟩⟩
    rw [hsub, card_sub_nz (W' α), hdim5 α hα, ZMod.card]; norm_num
  have hinter_card : ∀ α ∈ I, ∀ β ∈ I,
      (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card = 2 ^ finrank (ZMod 2) ↥(W' α ⊓ W' β) - 1 := fun α hα β _ => by
    have hsub : (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β) =
        (Finset.univ.filter fun p : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => p ∈ (W' α ⊓ W' β : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))).erase 0 := by
      ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Submodule.mem_inf]; exact ⟨fun ⟨⟨_, hp0⟩, h1, h2⟩ => ⟨hp0, h1, h2⟩, fun ⟨hp0, h1, h2⟩ => ⟨⟨hQ' α hα p h1, hp0⟩, h1, h2⟩⟩
    rw [hsub, card_sub_nz (W' α ⊓ W' β), ZMod.card]
  let m : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) → ℕ := fun p => (I.filter fun α => p ∈ W' α).card
  have hm_ge1 : ∀ p ∈ Fnz, 1 ≤ m p := fun p hp => by obtain ⟨α, hα, hpW⟩ := hcov' p (Finset.mem_filter.mp hp).2.1; exact Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, hpW⟩⟩
  have hm_le3 : ∀ p ∈ Fnz, m p ≤ 3 := fun p hp => by
    have hle := hyperbolic_linear_cover_mult_le (b := 5) (by omega) I W' hdim5 hQ' hcov' p
      (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
    change Fintype.card (ZMod 2) ^ 4 + m p ≤ I.card at hle; rw [ZMod.card, hcard19] at hle; norm_num at hle; omega
  have hsum_m : ∑ p ∈ Fnz, m p = 589 := by rw [sum_mult_eq, Finset.sum_congr rfl hW'_nz, Finset.sum_const, smul_eq_mul, hcard19]
  let n2 := (Fnz.filter fun p => m p = 2).card; let n3 := (Fnz.filter fun p => m p = 3).card
  have hsum_ex : ∑ p ∈ Fnz, (m p - 1) = 62 := by
    have hadd : ∑ p ∈ Fnz, (m p - 1) + Fnz.card = ∑ p ∈ Fnz, m p := by rw [show Fnz.card = ∑ _p ∈ Fnz, 1 by simp, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (hm_ge1 p hp)
    omega
  have hn23_ex : n2 + 2 * n3 = 62 := by
    have ht : ∀ p ∈ Fnz, m p - 1 = (if m p = 2 then 1 else 0) + 2 * (if m p = 3 then 1 else 0) := fun p hp => by have := hm_ge1 p hp; have := hm_le3 p hp; split_ifs <;> omega
    have h1 : ∑ p ∈ Fnz, (m p - 1) = n2 + 2 * n3 := by rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter]
    omega
  have hsum_mm : ∑ p ∈ Fnz, m p * (m p - 1) = 2 * n2 + 6 * n3 := by
    have ht : ∀ p ∈ Fnz, m p * (m p - 1) =
        2 * (if m p = 2 then 1 else 0) + 6 * (if m p = 3 then 1 else 0) := fun p hp => by
      have h1 := hm_ge1 p hp; have h3 := hm_le3 p hp; interval_cases h : m p <;> simp
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.card_filter, ← Finset.card_filter]
  have hn3_ge19 : 19 ≤ n3 := by
    let G0 := I.filter fun α => finrank (ZMod 2) ↥(W' α ⊓ stdW0 (ZMod 2) 5) % 2 = 0; let L0 := I.filter fun α => ¬ (finrank (ZMod 2) ↥(W' α ⊓ stdW0 (ZMod 2) 5) % 2 = 0); have hGL0 : G0.card + L0.card = 19 := by rw [card_filter_add_not, hcard19]
    have hGL0_u : G0 ∪ L0 = I := Finset.ext fun α => by simp only [G0, L0, Finset.mem_union, Finset.mem_filter]; exact ⟨fun h => h.elim And.left And.left, fun h => by by_cases hp : finrank (ZMod 2) ↥(W' α ⊓ stdW0 (ZMod 2) 5) % 2 = 0 <;> simp [h, hp]⟩
    have hsplit : ∑ α ∈ I, ∑ β ∈ I.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card =
        ∑ α ∈ G0, ∑ β ∈ I.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card +
        ∑ α ∈ L0, ∑ β ∈ I.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card := by
      rw [← hGL0_u, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1), hGL0_u]
    have hfam_ge : ∀ S : Finset ι, S ⊆ I →
        (∀ α ∈ S, ∀ β ∈ S, finrank (ZMod 2) ↥(W' α ⊓ stdW0 (ZMod 2) 5) % 2 =
          finrank (ZMod 2) ↥(W' β ⊓ stdW0 (ZMod 2) 5) % 2) →
        S.card * (S.card - 1) ≤ ∑ α ∈ S, ∑ β ∈ I.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card := fun S hSI hpar => by
      calc S.card * (S.card - 1) = ∑ α ∈ S, (S.erase α).card := by
            rw [Finset.sum_congr rfl fun α hα => Finset.card_erase_of_mem hα, Finset.sum_const, smul_eq_mul]
        _ = ∑ α ∈ S, ∑ _β ∈ S.erase α, 1 := Finset.sum_congr rfl fun _ _ => by simp
        _ ≤ ∑ α ∈ S, ∑ β ∈ S.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card :=
            Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ => by
              have hβS := Finset.mem_of_mem_erase hβ
              rw [hinter_card α (hSI hα) β (hSI hβS)]
              have hodd := hyperbolic_max_ts_inter_parity (W' α) (W' β) (hdim5 α (hSI hα)) (hdim5 β (hSI hβS))
                (hQ' α (hSI hα)) (hQ' β (hSI hβS))
              have hpeq := hpar α hα β hβS
              have hpos : 1 ≤ finrank (ZMod 2) ↥(W' α ⊓ W' β) := by omega
              have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hpos; omega
        _ ≤ _ := Finset.sum_le_sum fun α _ => Finset.sum_le_sum_of_subset (Finset.erase_subset_erase α hSI)
    have hG_ge := hfam_ge G0 (Finset.filter_subset _ _) fun α hα β hβ =>
      (Finset.mem_filter.mp hα).2.trans (Finset.mem_filter.mp hβ).2.symm
    have hL_ge := hfam_ge L0 (Finset.filter_subset _ _) fun α hα β hβ => by have := (Finset.mem_filter.mp hα).2; have := (Finset.mem_filter.mp hβ).2; omega
    have h162 := min_pair_sum_19 G0.card L0.card hGL0; have hdc := sum_mult_pair_eq Fnz I (fun p α => p ∈ W' α); change ∑ p ∈ Fnz, m p * (m p - 1) = _ at hdc; omega
  let T : Finset ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) := Fnz.filter fun p => m p = 3; have hT_card : T.card = n3 := rfl
  have hT_ortho_m1 : ∀ p ∈ T, ∀ q ∈ Fnz, hyperbolicPolar (ZMod 2) 5 p q ≠ 0 → m q = 1 := fun p hpT q hqF hpol => by
    have hpF := (Finset.mem_filter.mp hpT).1; have hmp : m p = 3 := (Finset.mem_filter.mp hpT).2; let Ep : Finset ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) := Finset.univ.filter fun z => hyperbolicQ (ZMod 2) 5 z = 0 ∧ hyperbolicPolar (ZMod 2) 5 p z ≠ 0
    let Iout : Finset ι := I.filter fun α => p ∉ W' α; have hIout_card : Iout.card = 16 := by have := card_filter_add_not I (fun α => p ∈ W' α); change m p + Iout.card = I.card at this; omega
    have hEp_card : Ep.card = 256 := by
      have h := hyperbolic_outside_perp_card (K := ZMod 2) (b := 5) (by omega) p
        (Finset.mem_filter.mp hpF).2.1 (Finset.mem_filter.mp hpF).2.2
      rw [ZMod.card] at h; norm_num at h; exact h
    have hEp_sub : Ep ⊆ Fnz := fun z hz => by have hz' := (Finset.mem_filter.mp hz).2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'.1, fun h0 => by subst h0; exact hz'.2 (by simp)⟩
    have hsum_Ep : ∑ z ∈ Ep, m z = 256 := by
      have h1 : ∀ z ∈ Ep, m z = (Iout.filter fun α => z ∈ W' α).card := fun z hz =>
        congrArg Finset.card (Finset.ext fun α => by
          simp only [Iout, Finset.mem_filter]
          exact ⟨fun ⟨hαI, hzW⟩ => ⟨⟨hαI, fun hpW => (Finset.mem_filter.mp hz).2.2
            ((hyperbolic_const_sheet_totally_isotropic 0 (W' α) 0 (by simpa using hQ' α hαI)).1 hpW z hzW)⟩, hzW⟩,
            fun ⟨⟨hαI, _⟩, hzW⟩ => ⟨hαI, hzW⟩⟩)
      rw [Finset.sum_congr rfl h1, sum_mult_eq]
      have h2 : ∀ α ∈ Iout, (Ep.filter fun z => z ∈ W' α).card = 16 := fun α hα => by
        have hα' := Finset.mem_filter.mp hα; have hsheet := hyperbolic_sheet_outside_perp_card (b := 5) (by omega) (W' α) (hdim5 α hα'.1) (hQ' α hα'.1) p
        simp only [hα'.2, ↓reduceIte, ZMod.card] at hsheet; norm_num at hsheet; rw [← hsheet]; refine congrArg Finset.card (Finset.ext fun z => ?_)
        simp only [Ep, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun ⟨⟨_, hne⟩, hzW⟩ => ⟨hzW, hne⟩, fun ⟨hzW, hne⟩ => ⟨⟨hQ' α hα'.1 z hzW, hne⟩, hzW⟩⟩
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hIout_card]
    have hsum_ex_Ep : ∑ z ∈ Ep, (m z - 1) = 0 := by
      have hadd : ∑ z ∈ Ep, (m z - 1) + Ep.card = ∑ z ∈ Ep, m z := by rw [show Ep.card = ∑ _z ∈ Ep, 1 by simp, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun z hz => Nat.sub_add_cancel (hm_ge1 z (hEp_sub hz))
      omega
    have hq0 := (Finset.sum_eq_zero_iff.mp hsum_ex_Ep) q
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hqF).2.1, hpol⟩)
    have hq1 := hm_ge1 q hqF; omega
  let Wstar : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) := Submodule.span (ZMod 2) (T : Set ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))
  have hWstar_iso : Wstar ≤ hypPerp Wstar := fun u hu v hv => by
    have hT_iso : ∀ p ∈ T, ∀ q ∈ T, hyperbolicPolar (ZMod 2) 5 p q = 0 := fun p hp q hq => by by_contra hne; have hm1 := hT_ortho_m1 p hp q (Finset.mem_filter.mp hq).1 hne; have hm3 : m q = 3 := (Finset.mem_filter.mp hq).2; omega
    refine Submodule.span_induction (p := fun x _ => hyperbolicPolar (ZMod 2) 5 x v = 0) ?_ (by simp)
      (fun _ _ _ _ h1 h2 => by rw [map_add, LinearMap.add_apply, h1, h2, add_zero])
      (fun _ _ _ hx => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hx, mul_zero]) hu
    intro x hx
    exact Submodule.span_induction (p := fun y _ => hyperbolicPolar (ZMod 2) 5 x y = 0)
      (fun y hy => hT_iso x hx y hy) (by simp)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun _ _ _ hy => by rw [map_smul, smul_eq_mul, hy, mul_zero]) hv
  have hWstar_dim : finrank (ZMod 2) Wstar = 5 := by
    have hle5 : finrank (ZMod 2) Wstar ≤ 5 := by have h1 := Submodule.finrank_mono hWstar_iso; have h2 := finrank_add_finrank_hypPerp Wstar; omega
    have hcard_ge20 : 20 ≤ Fintype.card Wstar := by
      have h0notT : (0 : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))) ∉ T := fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2 rfl
      have hsub : insert (0 : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))) T ⊆ Finset.univ.filter fun v : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => v ∈ Wstar := fun v hv =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rcases Finset.mem_insert.mp hv with rfl | hvT
          · exact Wstar.zero_mem
          · exact Submodule.subset_span hvT⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem h0notT, hT_card, (Fintype.card_subtype (· ∈ Wstar)).symm] at h2; omega
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Wstar), ZMod.card] at hcard_ge20; by_contra hne5; have : 2 ^ finrank (ZMod 2) Wstar ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega); omega
  have hWstar_perp : hypPerp Wstar = Wstar := (Submodule.eq_of_le_of_finrank_eq hWstar_iso (by have h := finrank_add_finrank_hypPerp Wstar; omega)).symm
  have hout_m1 : ∀ q ∈ Fnz, q ∉ Wstar → m q = 1 := fun q hqF hqnot => by
    have hex : ∃ p ∈ T, hyperbolicPolar (ZMod 2) 5 p q ≠ 0 := by
      by_contra hall; push Not at hall; apply (show q ∉ hypPerp Wstar by rwa [hWstar_perp]); intro v hv; rw [hyperbolicPolar_symm]
      exact Submodule.span_induction (p := fun x _ => hyperbolicPolar (ZMod 2) 5 x q = 0)
        (fun x hx => hall x hx) (by simp)
        (fun _ _ _ _ h1 h2 => by rw [map_add, LinearMap.add_apply, h1, h2, add_zero])
        (fun _ _ _ hx => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hx, mul_zero]) hv
    obtain ⟨p, hpT, hne⟩ := hex; exact hT_ortho_m1 p hpT q hqF hne
  let WstarNz : Finset ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) := (Finset.univ.filter fun v : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => v ∈ Wstar).erase 0
  have hWstarNz_card : WstarNz.card = 31 := by rw [card_sub_nz Wstar, hWstar_dim, ZMod.card]; norm_num
  have hsum_in_Wstar : ∑ p ∈ Fnz.filter (· ∈ Wstar), (m p - 1) = 62 := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not Fnz (· ∈ Wstar) (fun p => m p - 1)).symm
    have hzero : ∑ p ∈ Fnz.filter (· ∉ Wstar), (m p - 1) = 0 := Finset.sum_eq_zero fun q hq => by have hq' := Finset.mem_filter.mp hq; simp [hout_m1 q hq'.1 hq'.2]
    omega
  have hFW_eq : Fnz.filter (· ∈ Wstar) = WstarNz := by
    have hsub : Fnz.filter (· ∈ Wstar) ⊆ WstarNz := fun p hp => by have hp' := Finset.mem_filter.mp hp; exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp'.1).2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2⟩⟩
    have hub_ex : ∑ p ∈ Fnz.filter (· ∈ Wstar), (m p - 1) ≤ (Fnz.filter (· ∈ Wstar)).card * 2 := by
      calc ∑ p ∈ Fnz.filter (· ∈ Wstar), (m p - 1) ≤ ∑ _p ∈ Fnz.filter (· ∈ Wstar), 2 :=
            Finset.sum_le_sum fun p hp => by have := hm_le3 p (Finset.mem_filter.mp hp).1; omega
        _ = (Fnz.filter (· ∈ Wstar)).card * 2 := by simp
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have hWstar_Q : ∀ w ∈ Wstar, hyperbolicQ (ZMod 2) 5 w = 0 := fun w hw => by
    by_cases hw0 : w = 0
    · subst hw0; simp [hyperbolicQ, dotProduct]
    · have hwNz : w ∈ WstarNz := Finset.mem_erase.mpr ⟨hw0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩; exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hFW_eq ▸ hwNz)).1).2.1
  have hm_Wstar3 : ∀ p ∈ WstarNz, m p = 3 := by
    have hsum2 : ∑ p ∈ WstarNz, (2 - (m p - 1)) = 0 := by
      have h1 : ∑ p ∈ WstarNz, (2 - (m p - 1)) + ∑ p ∈ WstarNz, (m p - 1) = ∑ _p ∈ WstarNz, 2 := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p hp => by have := hm_le3 p (Finset.mem_filter.mp (hFW_eq ▸ hp)).1; omega
      have h31 : (∑ _p ∈ WstarNz, 2) = 62 := by simp [hWstarNz_card]
      rw [← hFW_eq] at h1; rw [hsum_in_Wstar] at h1; rw [hFW_eq, h31] at h1; omega
    intro p hp; have h0 := (Finset.sum_eq_zero_iff.mp hsum2) p hp; have := hm_le3 p (Finset.mem_filter.mp (hFW_eq ▸ hp)).1; omega
  refine ⟨Wstar, hWstar_dim, hWstar_Q, fun p hpQ hp0 => ?_⟩
  by_cases hpW : p ∈ Wstar
  · simp only [hpW, ↓reduceIte]; exact hm_Wstar3 p (Finset.mem_erase.mpr ⟨hp0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpW⟩⟩)
  · simp only [hpW, ↓reduceIte]; exact hout_m1 p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpQ, hp0⟩) hpW

open Classical in
/-- Fano-plane closure elimination for Case 2 (`|G| = 12, |L| = 7, eL = 0, c0 = 7, c1 = c2 = 0`)
of `ip_f2_b5_linear_cover_exact_20`. -/
private lemma ip_f2_b5_linear19_case2_fano_contra {ι : Type*} (I G L : Finset ι)
    (W' : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))
    (Wstar : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))
    (hWstar_dim : finrank (ZMod 2) Wstar = 5)
    (hWstar_Q : ∀ w ∈ Wstar, hyperbolicQ (ZMod 2) 5 w = 0)
    (hL_sub : L ⊆ I)
    (hL_even : ∀ β ∈ L, finrank (ZMod 2) ↥(W' β ⊓ Wstar) % 2 = 0)
    (hW'_dim : ∀ α ∈ I, finrank (ZMod 2) (W' α) = 5)
    (hW'_Q : ∀ α ∈ I, ∀ w ∈ W' α, hyperbolicQ (ZMod 2) 5 w = 0)
    (hdim_lt5 : ∀ α ∈ I, ∀ β ∈ I, α ≠ β → finrank (ZMod 2) ↥(W' α ⊓ W' β) ≤ 4)
    (hinter_Wstar_card : ∀ α ∈ I, ∀ β ∈ I, α ≠ β →
      (((Finset.univ.filter fun v : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) => v ∈ Wstar).erase 0).filter
        fun p => p ∈ W' α ∧ p ∈ W' β).card = 2 ^ finrank (ZMod 2) ↥(W' α ⊓ W' β) - 1)
    (hWstar_inter_card : ∀ α ∈ I,
      (((Finset.univ.filter fun v : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) => v ∈ Wstar).erase 0).filter
        fun p => p ∈ W' α).card = 2 ^ finrank (ZMod 2) ↥(W' α ⊓ Wstar) - 1)
    (hmGL : ∀ p ∈ (Finset.univ.filter fun v : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) => v ∈ Wstar).erase 0,
      (G.filter fun α => p ∈ W' α).card + (L.filter fun β => p ∈ W' β).card = 3)
    (hL7 : L.card = 7)
    (hIL21 : ∑ β ∈ L, (((Finset.univ.filter fun v : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) => v ∈ Wstar).erase 0).filter
      fun p => p ∈ W' β).card = 21)
    (heL0 : ∑ β ∈ L, ((L.erase β).filter fun γ => finrank (ZMod 2) ↥(W' β ⊓ W' γ) = 3).card = 0)
    (hc0_7 : (((Finset.univ.filter fun v : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) => v ∈ Wstar).erase 0).filter
      fun p => (G.filter fun α => p ∈ W' α).card = 0).card = 7)
    (hc1_0 : (((Finset.univ.filter fun v : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) => v ∈ Wstar).erase 0).filter
      fun p => (G.filter fun α => p ∈ W' α).card = 1).card = 0)
    (hc2_0 : (((Finset.univ.filter fun v : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) => v ∈ Wstar).erase 0).filter
      fun p => (G.filter fun α => p ∈ W' α).card = 2).card = 0)
    (hG3_pos : 0 < (G.filter fun α => finrank (ZMod 2) ↥(W' α ⊓ Wstar) = 3).card) : False := by
  classical
  let WstarNz : Finset ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) := (Finset.univ.filter fun v : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) => v ∈ Wstar).erase 0; let mG : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) → ℕ := fun p => (G.filter fun α => p ∈ W' α).card
  let mL : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) → ℕ := fun p => (L.filter fun β => p ∈ W' β).card; let S0 : Finset ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) := WstarNz.filter fun p => mG p = 0
  have hL_in_S0 : ∀ β ∈ L, ∀ p ∈ WstarNz, p ∈ W' β → p ∈ S0 := fun β hβ p hpW hpβ => by
    refine Finset.mem_filter.mpr ⟨hpW, ?_⟩; by_contra hne0
    have h1 : mG p ≠ 1 := fun hm1 => by have hpos : 1 ≤ (WstarNz.filter fun q => mG q = 1).card := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpW, hm1⟩⟩; exact absurd hpos (by rw [hc1_0]; decide)
    have h2 : mG p ≠ 2 := fun hm2 => by have hpos : 1 ≤ (WstarNz.filter fun q => mG q = 2).card := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpW, hm2⟩⟩; exact absurd hpos (by rw [hc2_0]; decide)
    have hsum := hmGL p hpW; have hLpos : 1 ≤ mL p := Finset.card_pos.mpr ⟨β, Finset.mem_filter.mpr ⟨hβ, hpβ⟩⟩; change mG p + mL p = 3 at hsum; omega
  have hL_card3 : ∀ β ∈ L, (WstarNz.filter fun p => p ∈ W' β).card = 3 := by
    have hle3 : ∀ β ∈ L, (WstarNz.filter fun p => p ∈ W' β).card ≤ 3 := fun β hβ => by
      have hle7 : (WstarNz.filter fun p => p ∈ W' β).card ≤ 7 :=
        (Finset.card_le_card fun p hp =>
          hL_in_S0 β hβ p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2).trans hc0_7.le
      have hβI := hL_sub hβ; rw [hWstar_inter_card β hβI] at hle7 ⊢; have hle5 : finrank (ZMod 2) ↥(W' β ⊓ Wstar) ≤ 5 := (Submodule.finrank_mono inf_le_right).trans hWstar_dim.le; have hpb := hL_even β hβ
      have hd : finrank (ZMod 2) ↥(W' β ⊓ Wstar) = 0 ∨ finrank (ZMod 2) ↥(W' β ⊓ Wstar) = 2 ∨
          finrank (ZMod 2) ↥(W' β ⊓ Wstar) = 4 := by omega
      rcases hd with h0 | h2 | h4
      · rw [h0] at hle7 ⊢; omega
      · rw [h2] at hle7 ⊢; omega
      · rw [h4] at hle7 ⊢; omega
    have hsum0 : ∑ β ∈ L, (3 - (WstarNz.filter fun p => p ∈ W' β).card) = 0 := by
      have h1 : ∑ β ∈ L, (3 - (WstarNz.filter fun p => p ∈ W' β).card) +
          ∑ β ∈ L, (WstarNz.filter fun p => p ∈ W' β).card = ∑ _β ∈ L, 3 := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun β hβ => Nat.sub_add_cancel (hle3 β hβ)
      change ∑ β ∈ L, (WstarNz.filter fun p => p ∈ W' β).card = 21 at hIL21; simp only [Finset.sum_const, smul_eq_mul, hL7, hIL21] at h1; omega
    intro β hβ; have h0 := (Finset.sum_eq_zero_iff.mp hsum0) β hβ; have hl := hle3 β hβ; omega
  have hS0_add : ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → x + y ∈ S0 := fun x hx y hy hxy => by
    let Lx : Finset ι := L.filter fun β => x ∈ W' β; have hLx_card : Lx.card = 3 := by have hsum := hmGL x (Finset.mem_filter.mp hx).1; have hm0 := (Finset.mem_filter.mp hx).2; change mG x + Lx.card = 3 at hsum; omega
    let parts : ι → Finset ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) := fun β => (WstarNz.filter fun p => p ∈ W' β).erase x
    have hdisj : Set.PairwiseDisjoint (Lx : Set ι) parts := fun β₁ hβ₁ β₂ hβ₂ hne => by
      rw [Function.onFun, Finset.disjoint_left]; intro z hz₁ hz₂; have hz_ne : z ≠ x := Finset.ne_of_mem_erase hz₁; have hz1 := Finset.mem_filter.mp (Finset.mem_of_mem_erase hz₁); have hz2 := Finset.mem_filter.mp (Finset.mem_of_mem_erase hz₂)
      have hβ₁L := (Finset.mem_filter.mp hβ₁).1; have hβ₂L := (Finset.mem_filter.mp hβ₂).1; have hβ₁I := hL_sub hβ₁L; have hβ₂I := hL_sub hβ₂L
      have hcard2 : 2 ≤ 2 ^ finrank (ZMod 2) ↥(W' β₁ ⊓ W' β₂) - 1 := by
        rw [← hinter_Wstar_card β₁ hβ₁I β₂ hβ₂I hne]
        have hsub : ({x, z} : Finset ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))) ⊆
            WstarNz.filter fun p => p ∈ W' β₁ ∧ p ∈ W' β₂ := fun p hp => by
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
              (Finset.mem_filter.mp hβ₁).2, (Finset.mem_filter.mp hβ₂).2⟩
          · rw [Finset.mem_singleton.mp hp']; exact Finset.mem_filter.mpr ⟨hz1.1, hz1.2, hz2.2⟩
        have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hz_ne.symm] at hc
      have hpar := hyperbolic_max_ts_inter_parity (W' β₁) (W' β₂) (hW'_dim β₁ hβ₁I) (hW'_dim β₂ hβ₂I)
        (hW'_Q β₁ hβ₁I) (hW'_Q β₂ hβ₂I)
      have hpar1 := hyperbolic_max_ts_inter_parity (W' β₁) Wstar (hW'_dim β₁ hβ₁I) hWstar_dim
        (hW'_Q β₁ hβ₁I) hWstar_Q
      have hpar2 := hyperbolic_max_ts_inter_parity (W' β₂) Wstar (hW'_dim β₂ hβ₂I) hWstar_dim
        (hW'_Q β₂ hβ₂I) hWstar_Q
      have hle4 := hdim_lt5 β₁ hβ₁I β₂ hβ₂I hne; have hgt1 : 1 < finrank (ZMod 2) ↥(W' β₁ ⊓ W' β₂) := by by_contra hle1; push Not at hle1; have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hle1; omega
      have hpb1 := hL_even β₁ hβ₁L; have hpb2 := hL_even β₂ hβ₂L; have hdim3 : finrank (ZMod 2) ↥(W' β₁ ⊓ W' β₂) = 3 := by omega
      have hpos : 1 ≤ ∑ a ∈ L, ((L.erase a).filter fun γ => finrank (ZMod 2) ↥(W' a ⊓ W' γ) = 3).card :=
        (Finset.card_pos.mpr ⟨β₂, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm, hβ₂L⟩, hdim3⟩⟩).trans_le
          (Finset.single_le_sum (f := fun a => ((L.erase a).filter fun γ => finrank (ZMod 2) ↥(W' a ⊓ W' γ) = 3).card)
            (fun _ _ => Nat.zero_le _) hβ₁L)
      omega
    have hbi_card : (Lx.biUnion parts).card = 6 := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun β hβ => by
        have hβ' := Finset.mem_filter.mp hβ
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hβ'.2⟩),
          hL_card3 β hβ'.1],
        Finset.sum_const, smul_eq_mul, hLx_card]
    have hsub : Lx.biUnion parts ⊆ S0.erase x := fun z hz => by
      rcases Finset.mem_biUnion.mp hz with ⟨β, hβ, hzβ⟩
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hzβ,
        hL_in_S0 β (Finset.mem_filter.mp hβ).1 z (Finset.mem_filter.mp (Finset.mem_of_mem_erase hzβ)).1
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hzβ)).2⟩
    have heq_er := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hx, hc0_7, hbi_card]); rcases Finset.mem_biUnion.mp (heq_er.symm ▸ Finset.mem_erase.mpr ⟨hxy.symm, hy⟩) with ⟨β, hβ, hyβ⟩
    have hxy_ne0 : x + y ≠ 0 := fun h0 => hxy (by
      have h := congrArg (· + y) h0; rw [add_assoc, char2_add_self y, add_zero, zero_add] at h; exact h)
    exact hL_in_S0 β (Finset.mem_filter.mp hβ).1 (x + y)
      (Finset.mem_erase.mpr ⟨hxy_ne0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Wstar.add_mem (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1)).2
                      (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1)).2⟩⟩)
      ((W' β).add_mem (Finset.mem_filter.mp hβ).2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyβ)).2)
  let V0 : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) :=
    { carrier := { v | v = 0 ∨ v ∈ S0 }
      zero_mem' := Or.inl rfl
      add_mem' := fun {a b} ha hb => by
        rcases ha with rfl | haS; · simpa using hb
        rcases hb with rfl | hbS; · simpa using Or.inr haS
        by_cases hab : a = b
        · subst hab; exact Or.inl (char2_add_self a)
        · exact Or.inr (hS0_add a haS b hbS hab)
      smul_mem' := fun c {a} ha => by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · exact Or.inl (by simp)
        · simpa using ha }
  have hV0_le : V0 ≤ Wstar := fun v hv => hv.elim (fun h => h ▸ Wstar.zero_mem)
    (fun hvS => (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hvS).1)).2)
  have hV0_dim : finrank (ZMod 2) V0 = 3 := by
    have h0not : (0 : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))) ∉ S0 := fun h => Finset.ne_of_mem_erase (Finset.mem_filter.mp h).1 rfl
    have hcard : Fintype.card V0 = 8 := by
      have hset : Finset.univ.filter (fun v : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => v ∈ V0) = insert 0 S0 := by ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]; rfl
      rw [Fintype.card_subtype, hset, Finset.card_insert_of_notMem h0not, hc0_7]
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := V0), ZMod.card] at hcard; exact Nat.pow_right_injective (le_refl 2) (show 2 ^ finrank (ZMod 2) V0 = 2 ^ 3 by omega)
  obtain ⟨α, hαG3⟩ := Finset.card_pos.mp hG3_pos; have hα' := Finset.mem_filter.mp hαG3; have hsup := Submodule.finrank_sup_add_finrank_inf_eq (W' α ⊓ Wstar) V0
  have hsup_le : finrank (ZMod 2) ↥((W' α ⊓ Wstar) ⊔ V0) ≤ 5 := (Submodule.finrank_mono (sup_le inf_le_right hV0_le)).trans hWstar_dim.le; have hinf_pos : 0 < finrank (ZMod 2) ↥((W' α ⊓ Wstar) ⊓ V0) := by omega
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (W' α ⊓ Wstar) ⊓ V0)
    (fun hbot => by rw [hbot, finrank_bot] at hinf_pos; omega)
  have hmG0 : mG p = 0 := (Finset.mem_filter.mp (hp.2.resolve_left hp0)).2; have hposG : 1 ≤ mG p := Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hα'.1, hp.1.1⟩⟩; omega

/-- **`[ADVANCE B1.3]` EXACT Linear Cover Number `cover_linear(Q_5⁻¹(0), 𝔽₂) = 20`:** -/
theorem ip_f2_b5_linear_cover_exact_20 :
    (∀ {ι : Type*} (I : Finset ι)
      (W : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 5 w = 0) →
      (∀ z : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 z = 0 → ∃ α ∈ I, z ∈ W α) →
      20 ≤ I.card) ∧
    (∃ (W : Fin 20 → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ i, finrank (ZMod 2) (W i) = 5) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) 5 w = 0) ∧
      (∀ z : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 z = 0 → ∃ i, z ∈ W i)) := by
  refine ⟨?_, ip_f2_b5_cover_le_20⟩
  intro ι I W hQ hcov
  classical
  have hge19 : 19 ≤ I.card := by
    obtain ⟨hge, hineq⟩ := hyperbolic_odd_fq_linear_cover_ineq (K := ZMod 2) (k := 2) (by omega) I W hQ hcov; rw [ZMod.card] at hge hineq; norm_num at hge hineq; by_contra hlt; push Not at hlt; interval_cases h : I.card <;> omega
  by_contra hlt20; push Not at hlt20; have hcard19 : I.card = 19 := by omega
  have hext : ∀ α : ι, ∃ W' : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)),
      α ∈ I → finrank (ZMod 2) W' = 5 ∧ W α ≤ W' ∧ ∀ w ∈ W', hyperbolicQ (ZMod 2) 5 w = 0 := fun α => by
    by_cases hα : α ∈ I
    · obtain ⟨W', hd, hle, hQ'⟩ := hyperbolic_linear_extends_to_max (W α) (hQ α hα); exact ⟨W', fun _ => ⟨hd, hle, hQ'⟩⟩
    · exact ⟨⊥, fun h => absurd h hα⟩
  choose W' hW' using hext; have hcov' : ∀ z : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)), hyperbolicQ (ZMod 2) 5 z = 0 → ∃ α ∈ I, z ∈ W' α := fun z hz => by obtain ⟨α, hα, hzW⟩ := hcov z hz; exact ⟨α, hα, (hW' α hα).2.1 hzW⟩
  have hdistinct : ∀ α ∈ I, ∀ β ∈ I, α ≠ β → W' α ≠ W' β := fun α hα β hβ hne hEq => by
    have hcov_er : ∀ z : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)), hyperbolicQ (ZMod 2) 5 z = 0 → ∃ γ ∈ I.erase β, z ∈ W' γ := fun z hz => by
      obtain ⟨γ, hγ, hzW⟩ := hcov' z hz
      by_cases hγβ : γ = β
      · subst hγβ; exact ⟨α, Finset.mem_erase.mpr ⟨hne, hα⟩, hEq ▸ hzW⟩
      · exact ⟨γ, Finset.mem_erase.mpr ⟨hγβ, hγ⟩, hzW⟩
    obtain ⟨_, hineq⟩ := hyperbolic_odd_fq_linear_cover_ineq (K := ZMod 2) (k := 2) (by omega)
      (I.erase β) W' (fun γ hγ => (hW' γ (Finset.mem_of_mem_erase hγ)).2.2) hcov_er
    rw [Finset.card_erase_of_mem hβ, hcard19, ZMod.card] at hineq; norm_num at hineq
  have hdim_lt5 : ∀ α ∈ I, ∀ β ∈ I, α ≠ β → finrank (ZMod 2) ↥(W' α ⊓ W' β) ≤ 4 := fun α hα β hβ hne => by
    by_contra hge5; push Not at hge5; have hle5 : finrank (ZMod 2) ↥(W' α ⊓ W' β) ≤ 5 := (Submodule.finrank_mono inf_le_left).trans (hW' α hα).1.le; have heq5 : finrank (ZMod 2) ↥(W' α ⊓ W' β) = 5 := by omega
    exact hdistinct α hα β hβ hne
      ((Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [heq5, (hW' α hα).1])).symm.trans
       (Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [heq5, (hW' β hβ).1])))
  obtain ⟨Wstar, hWstar_dim, hWstar_Q, hm_exact⟩ := ip_f2_b5_linear19_extract_Wstar I W' hcard19
    (fun α hα => (hW' α hα).1) (fun α hα => (hW' α hα).2.2) hcov'
  let WstarNz : Finset ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) := (Finset.univ.filter fun v : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => v ∈ Wstar).erase 0
  have hWstarNz_card : WstarNz.card = 31 := by rw [card_sub_nz Wstar, hWstar_dim, ZMod.card]; norm_num
  have hinter_le_Wstar : ∀ α ∈ I, ∀ β ∈ I, α ≠ β → W' α ⊓ W' β ≤ Wstar := fun α hα β hβ hne v ⟨hvα, hvβ⟩ => by
    by_cases hv0 : v = 0
    · subst hv0; exact Wstar.zero_mem
    · by_contra hvnot; have hm1 := hm_exact v ((hW' α hα).2.2 v hvα) hv0; simp only [hvnot, ↓reduceIte] at hm1
      have hsub : ({α, β} : Finset ι) ⊆ I.filter fun γ => v ∈ W' γ := fun γ hγ => by
        rcases Finset.mem_insert.mp hγ with rfl | hγ'
        · exact Finset.mem_filter.mpr ⟨hα, hvα⟩
        · rw [Finset.mem_singleton.mp hγ']; exact Finset.mem_filter.mpr ⟨hβ, hvβ⟩
      have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hne] at h2; omega
  have hinter_Wstar_card : ∀ α ∈ I, ∀ β ∈ I, α ≠ β →
      (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card = 2 ^ finrank (ZMod 2) ↥(W' α ⊓ W' β) - 1 := fun α hα β hβ hne => by
    have hsub : (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β) =
        (Finset.univ.filter fun p : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => p ∈ (W' α ⊓ W' β : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))).erase 0 := by
      ext p; simp only [WstarNz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Submodule.mem_inf]
      exact ⟨fun ⟨⟨hp0, _⟩, h1, h2⟩ => ⟨hp0, h1, h2⟩,
        fun ⟨hp0, h1, h2⟩ => ⟨⟨hp0, hinter_le_Wstar α hα β hβ hne ⟨h1, h2⟩⟩, h1, h2⟩⟩
    rw [hsub, card_sub_nz (W' α ⊓ W' β), ZMod.card]
  have hWstar_inter_card : ∀ α ∈ I,
      (WstarNz.filter fun p => p ∈ W' α).card = 2 ^ finrank (ZMod 2) ↥(W' α ⊓ Wstar) - 1 := fun α _ => by
    have hsub : (WstarNz.filter fun p => p ∈ W' α) =
        (Finset.univ.filter fun p : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => p ∈ (W' α ⊓ Wstar : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))).erase 0 := by
      ext p; simp only [WstarNz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Submodule.mem_inf]; exact ⟨fun ⟨⟨hp0, hpW⟩, hpα⟩ => ⟨hp0, hpα, hpW⟩, fun ⟨hp0, hpα, hpW⟩ => ⟨⟨hp0, hpW⟩, hpα⟩⟩
    rw [hsub, card_sub_nz (W' α ⊓ Wstar), ZMod.card]
  -- Partition `I = G ∪ L` relative to `W*`'s family!
  let parWstar := finrank (ZMod 2) ↥(Wstar ⊓ stdW0 (ZMod 2) 5) % 2; let G : Finset ι := I.filter fun α => finrank (ZMod 2) ↥(W' α ⊓ stdW0 (ZMod 2) 5) % 2 = parWstar
  let L : Finset ι := I.filter fun α => ¬ (finrank (ZMod 2) ↥(W' α ⊓ stdW0 (ZMod 2) 5) % 2 = parWstar); have hGL_card : G.card + L.card = 19 := by rw [card_filter_add_not, hcard19]
  have hdisjGL : Disjoint G L := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunGL : G ∪ L = I := Finset.ext fun α => by
    simp only [G, L, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h => by
      by_cases hp : finrank (ZMod 2) ↥(W' α ⊓ stdW0 (ZMod 2) 5) % 2 = parWstar <;> simp [h, hp]⟩
  let eG := (((G ×ˢ G).filter fun x => x.1 ≠ x.2 ∧ finrank (ZMod 2) ↥(W' x.1 ⊓ W' x.2) = 3).image
    fun x => ({x.1, x.2} : Finset ι)).card
  let eL := (((L ×ˢ L).filter fun x => x.1 ≠ x.2 ∧ finrank (ZMod 2) ↥(W' x.1 ⊓ W' x.2) = 3).image
    fun x => ({x.1, x.2} : Finset ι)).card
  let e2 := G.sum fun α => (L.filter fun β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 2).card; let e4 := G.sum fun α => (L.filter fun β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 4).card
  have heG_eq := card_sym_pair_even G (fun α β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 3) (fun _ _ h => by rwa [inf_comm]); have heL_eq := card_sym_pair_even L (fun α β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 3) (fun _ _ h => by rwa [inf_comm])
  have hsame_sum : ∀ S : Finset ι, S ⊆ I →
      (∀ α ∈ S, ∀ β ∈ S, finrank (ZMod 2) ↥(W' α ⊓ stdW0 (ZMod 2) 5) % 2 =
        finrank (ZMod 2) ↥(W' β ⊓ stdW0 (ZMod 2) 5) % 2) →
      ∑ α ∈ S, ∑ β ∈ S.erase α, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card =
        S.card * (S.card - 1) + 6 * ∑ α ∈ S, ((S.erase α).filter fun β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 3).card := fun S hSI hpar => by
    have ha : ∀ α ∈ S, ∑ β ∈ S.erase α, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card =
        (S.card - 1) + 6 * ((S.erase α).filter fun β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 3).card := fun α hα => by
      have ht : ∀ β ∈ S.erase α, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card =
          1 + 6 * (if finrank (ZMod 2) ↥(W' α ⊓ W' β) = 3 then 1 else 0) := fun β hβ => by
        have hβS := Finset.mem_of_mem_erase hβ; have hne := (Finset.ne_of_mem_erase hβ).symm; rw [hinter_Wstar_card α (hSI hα) β (hSI hβS) hne]
        have hodd := hyperbolic_max_ts_inter_parity (W' α) (W' β) (hW' α (hSI hα)).1 (hW' β (hSI hβS)).1
          (hW' α (hSI hα)).2.2 (hW' β (hSI hβS)).2.2
        have hle4 := hdim_lt5 α (hSI hα) β (hSI hβS) hne; have hpeq := hpar α hα β hβS; have hd : finrank (ZMod 2) ↥(W' α ⊓ W' β) = 1 ∨ finrank (ZMod 2) ↥(W' α ⊓ W' β) = 3 := by omega
        rcases hd with h1 | h3
        · rw [h1]; decide
        · rw [h3]; decide
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem hα, ← Finset.mul_sum, ← Finset.card_filter]
    rw [Finset.sum_congr rfl ha, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
  have hGG_sum : ∑ α ∈ G, ∑ β ∈ G.erase α, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card =
      G.card * (G.card - 1) + 12 * eG := by
    have h := hsame_sum G (Finset.filter_subset _ _) fun α hα β hβ =>
      (Finset.mem_filter.mp hα).2.trans (Finset.mem_filter.mp hβ).2.symm
    change 2 * eG = _ at heG_eq; omega
  have hLL_sum : ∑ α ∈ L, ∑ β ∈ L.erase α, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card =
      L.card * (L.card - 1) + 12 * eL := by
    have h := hsame_sum L (Finset.filter_subset _ _) fun α hα β hβ => by have h1 := (Finset.mem_filter.mp hα).2; have h2 := (Finset.mem_filter.mp hβ).2; dsimp only [parWstar] at h1 h2; omega
    change 2 * eL = _ at heL_eq; omega
  have hGL_sum : ∑ α ∈ G, ∑ β ∈ L, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card = 3 * e2 + 15 * e4 := by
    have ha : ∀ α ∈ G, ∑ β ∈ L, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card =
        3 * (L.filter fun β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 2).card +
        15 * (L.filter fun β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 4).card := fun α hα => by
      have hα' := Finset.mem_filter.mp hα
      have ht : ∀ β ∈ L, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card =
          3 * (if finrank (ZMod 2) ↥(W' α ⊓ W' β) = 2 then 1 else 0) +
          15 * (if finrank (ZMod 2) ↥(W' α ⊓ W' β) = 4 then 1 else 0) := fun β hβ => by
        have hβ' := Finset.mem_filter.mp hβ; have hne : α ≠ β := fun hEq => Finset.disjoint_left.mp hdisjGL hα (hEq ▸ hβ); rw [hinter_Wstar_card α hα'.1 β hβ'.1 hne]
        have hev := hyperbolic_max_ts_inter_parity (W' α) (W' β) (hW' α hα'.1).1 (hW' β hβ'.1).1
          (hW' α hα'.1).2.2 (hW' β hβ'.1).2.2
        have hle4 := hdim_lt5 α hα'.1 β hβ'.1 hne; have hpa := hα'.2; have hpb := hβ'.2; dsimp only [parWstar] at hpa hpb
        have hd : finrank (ZMod 2) ↥(W' α ⊓ W' β) = 0 ∨ finrank (ZMod 2) ↥(W' α ⊓ W' β) = 2 ∨
            finrank (ZMod 2) ↥(W' α ⊓ W' β) = 4 := by omega
        rcases hd with h0 | h2 | h4
        · rw [h0]; decide
        · rw [h2]; decide
        · rw [h4]; decide
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.card_filter, ← Finset.card_filter]
    rw [Finset.sum_congr rfl ha, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hbal_full : G.card * (G.card - 1) + L.card * (L.card - 1) + 12 * eG + 12 * eL + 6 * e2 + 30 * e4 = 186 := by
    have h186 : ∑ p ∈ WstarNz, (I.filter fun α => p ∈ W' α).card * ((I.filter fun α => p ∈ W' α).card - 1) = 186 := by
      have ht : ∀ p ∈ WstarNz, (I.filter fun α => p ∈ W' α).card * ((I.filter fun α => p ∈ W' α).card - 1) = 6 := fun p hp => by
        have hpW := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2; have hm3 := hm_exact p (hWstar_Q p hpW) (Finset.ne_of_mem_erase hp); simp only [hpW, ↓reduceIte] at hm3; rw [hm3]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul, hWstarNz_card]
    rw [sum_mult_pair_eq] at h186
    have hLG_sum : ∑ α ∈ L, ∑ β ∈ G, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card = 3 * e2 + 15 * e4 := by
      rw [Finset.sum_comm, ← hGL_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
        congrArg Finset.card (Finset.ext fun p => by simp only [Finset.mem_filter]; exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩)
    have hfull : ∑ α ∈ I, ∑ β ∈ I.erase α, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card =
        (∑ α ∈ G, ∑ β ∈ G.erase α, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card +
         ∑ α ∈ G, ∑ β ∈ L, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card) +
        (∑ α ∈ L, ∑ β ∈ L.erase α, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card +
         ∑ α ∈ L, ∑ β ∈ G, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card) := by
      rw [← hunGL, Finset.sum_union hdisjGL]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun α hα => ?_
        have h_er : (G ∪ L).erase α = G.erase α ∪ L := Finset.ext fun β => by
          simp only [Finset.mem_erase, Finset.mem_union]
          exact ⟨fun ⟨hne, h⟩ => h.elim (fun h1 => Or.inl ⟨hne, h1⟩) Or.inr,
            fun h => h.elim (fun ⟨hne, h1⟩ => ⟨hne, Or.inl h1⟩)
              (fun h2 => ⟨fun hEq => Finset.disjoint_left.mp hdisjGL hα (hEq ▸ h2), Or.inr h2⟩)⟩
        rw [h_er, Finset.sum_union (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisjGL)]
      · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun α hα => ?_
        have h_er : (G ∪ L).erase α = L.erase α ∪ G := Finset.ext fun β => by
          simp only [Finset.mem_erase, Finset.mem_union]
          exact ⟨fun ⟨hne, h⟩ => h.elim Or.inr (fun h2 => Or.inl ⟨hne, h2⟩),
            fun h => h.elim (fun ⟨hne, h2⟩ => ⟨hne, Or.inr h2⟩)
              (fun h1 => ⟨fun hEq => Finset.disjoint_left.mp hdisjGL (hEq ▸ h1) hα, Or.inl h1⟩)⟩
        rw [h_er, Finset.sum_union (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisjGL.symm)]
    rw [hfull, hGG_sum, hLL_sum, hGL_sum, hLG_sum] at h186; omega
  have he4_zero : e4 = 0 := by have := min_pair_sum_19 G.card L.card hGL_card; omega
  -- Local counts `c0, c1, c2, c3`, `IG`, `IL` on `W* \ {0}`!
  let mG : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) → ℕ := fun p => (G.filter fun α => p ∈ W' α).card; let mL : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) → ℕ := fun p => (L.filter fun α => p ∈ W' α).card
  have hmGL : ∀ p ∈ WstarNz, mG p + mL p = 3 := fun p hp => by
    have hdisj : Disjoint (G.filter fun α => p ∈ W' α) (L.filter fun α => p ∈ W' α) :=
      Finset.disjoint_left.mpr fun α h1 h2 =>
        Finset.disjoint_left.mp hdisjGL (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
    have h1 : mG p + mL p = (I.filter fun α => p ∈ W' α).card := by
      dsimp only [mG, mL]; rw [← Finset.card_union_of_disjoint hdisj]; refine congrArg Finset.card (Finset.ext fun α => ?_)
      simp only [Finset.mem_union, Finset.mem_filter]; rw [← hunGL]; simp only [Finset.mem_union]
      exact ⟨fun h => h.elim (fun ⟨a, b⟩ => ⟨Or.inl a, b⟩) (fun ⟨a, b⟩ => ⟨Or.inr a, b⟩),
        fun ⟨h, b⟩ => h.elim (fun a => Or.inl ⟨a, b⟩) (fun a => Or.inr ⟨a, b⟩)⟩
    have hpW := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2; have hm3 := hm_exact p (hWstar_Q p hpW) (Finset.ne_of_mem_erase hp); simp only [hpW, ↓reduceIte] at hm3; rw [h1, hm3]
  let c0 := (WstarNz.filter fun p => mG p = 0).card; let c1 := (WstarNz.filter fun p => mG p = 1).card; let c2 := (WstarNz.filter fun p => mG p = 2).card; let c3 := (WstarNz.filter fun p => mG p = 3).card
  have hc_sum : c0 + c1 + c2 + c3 = 31 := by
    have ht : ∀ p ∈ WstarNz, (1 : ℕ) = (if mG p = 0 then 1 else 0) + (if mG p = 1 then 1 else 0) +
        (if mG p = 2 then 1 else 0) + (if mG p = 3 then 1 else 0) := fun p hp => by
      have := hmGL p hp; split_ifs <;> omega
    have h1 : WstarNz.card = c0 + c1 + c2 + c3 := by
      rw [show WstarNz.card = ∑ _p ∈ WstarNz, 1 by simp, Finset.sum_congr rfl ht,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter]
    omega
  let IG := ∑ α ∈ G, (WstarNz.filter fun p => p ∈ W' α).card; let IL := ∑ β ∈ L, (WstarNz.filter fun p => p ∈ W' β).card
  have hIG_eq : IG = c1 + 2 * c2 + 3 * c3 := by
    rw [show IG = ∑ p ∈ WstarNz, mG p from (sum_mult_eq WstarNz G (fun p α => p ∈ W' α)).symm]
    have ht : ∀ p ∈ WstarNz, mG p = (if mG p = 1 then 1 else 0) +
        2 * (if mG p = 2 then 1 else 0) + 3 * (if mG p = 3 then 1 else 0) := fun p hp => by
      have := hmGL p hp; split_ifs <;> omega
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter]
  have hIL_eq : IL = 3 * c0 + 2 * c1 + c2 := by
    rw [show IL = ∑ p ∈ WstarNz, mL p from (sum_mult_eq WstarNz L (fun p β => p ∈ W' β)).symm]
    have ht : ∀ p ∈ WstarNz, mL p = 3 * (if mG p = 0 then 1 else 0) +
        2 * (if mG p = 1 then 1 else 0) + (if mG p = 2 then 1 else 0) := fun p hp => by
      have := hmGL p hp; split_ifs <;> omega
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter]
  have hGG_c : 2 * c2 + 6 * c3 = G.card * (G.card - 1) + 12 * eG := by
    have ht : ∀ p ∈ WstarNz, mG p * (mG p - 1) =
        2 * (if mG p = 2 then 1 else 0) + 6 * (if mG p = 3 then 1 else 0) := fun p hp => by
      have hle3 : mG p ≤ 3 := by have := hmGL p hp; omega
      interval_cases h : mG p <;> simp
    have h1 : ∑ p ∈ WstarNz, mG p * (mG p - 1) = 2 * c2 + 6 * c3 := by
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.card_filter, ← Finset.card_filter]
    have h2 : ∑ p ∈ WstarNz, mG p * (mG p - 1) = ∑ α ∈ G, ∑ β ∈ G.erase α, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card := sum_mult_pair_eq WstarNz G (fun p α => p ∈ W' α); rw [h1, hGG_sum] at h2; exact h2
  have hLL_c : 2 * c1 + 6 * c0 = L.card * (L.card - 1) + 12 * eL := by
    have ht : ∀ p ∈ WstarNz, mL p * (mL p - 1) =
        2 * (if mG p = 1 then 1 else 0) + 6 * (if mG p = 0 then 1 else 0) := fun p hp => by
      have h3 := hmGL p hp; have hle3 : mG p ≤ 3 := by omega
      have hmL : mL p = 3 - mG p := by omega
      rw [hmL]; interval_cases h : mG p <;> simp
    have h1 : ∑ p ∈ WstarNz, mL p * (mL p - 1) = 2 * c1 + 6 * c0 := by
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.card_filter, ← Finset.card_filter]
    have h2 : ∑ p ∈ WstarNz, mL p * (mL p - 1) = ∑ α ∈ L, ∑ β ∈ L.erase α, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card := sum_mult_pair_eq WstarNz L (fun p β => p ∈ W' β); rw [h1, hLL_sum] at h2; exact h2
  have hGL_c : 4 * (c1 + c2) = 6 * e2 := by
    have ht : ∀ p ∈ WstarNz, mG p * mL p = 2 * (if mG p = 1 then 1 else 0) + 2 * (if mG p = 2 then 1 else 0) := fun p hp => by
      have h3 := hmGL p hp; have hle3 : mG p ≤ 3 := by omega
      have hmL : mL p = 3 - mG p := by omega
      rw [hmL]; interval_cases h : mG p <;> simp
    have h1 : ∑ p ∈ WstarNz, mG p * mL p = 2 * (c1 + c2) := by
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.card_filter, ← Finset.card_filter, ← mul_add]
    have h2 : ∑ p ∈ WstarNz, mG p * mL p = ∑ α ∈ G, ∑ β ∈ L, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card := by
      have hrew : ∀ p ∈ WstarNz, mG p * mL p = ∑ α ∈ G, ∑ β ∈ L, if p ∈ W' α ∧ p ∈ W' β then 1 else 0 := fun p _ => by
        dsimp only [mG, mL]; rw [Finset.card_filter, Finset.card_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by
            by_cases h1 : p ∈ W' α <;> by_cases h2 : p ∈ W' β <;> simp [h1, h2]
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => (Finset.card_filter _ _).symm
    rw [h1, hGL_sum, he4_zero] at h2; omega
  have hIG_mod6 : IG % 6 = G.card % 6 := by
    have hsum_mod : ∀ (S : Finset ι) (f : ι → ℕ), (∀ x ∈ S, f x % 6 = 1) → (∑ x ∈ S, f x) % 6 = S.card % 6 := by
      intro S f hf; induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]; have := hf a (Finset.mem_insert_self a s); have := ih fun x hx => hf x (Finset.mem_insert_of_mem hx); omega
    refine hsum_mod G (fun α => (WstarNz.filter fun p => p ∈ W' α).card) fun α hα => ?_
    have hα' := Finset.mem_filter.mp hα; rw [hWstar_inter_card α hα'.1]; have hpar := hyperbolic_max_ts_inter_parity (W' α) Wstar (hW' α hα'.1).1 hWstar_dim (hW' α hα'.1).2.2 hWstar_Q
    have hle5 : finrank (ZMod 2) ↥(W' α ⊓ Wstar) ≤ 5 := (Submodule.finrank_mono inf_le_right).trans hWstar_dim.le; have hpa := hα'.2; dsimp only [parWstar] at hpa
    have hd : finrank (ZMod 2) ↥(W' α ⊓ Wstar) = 1 ∨ finrank (ZMod 2) ↥(W' α ⊓ Wstar) = 3 ∨
        finrank (ZMod 2) ↥(W' α ⊓ Wstar) = 5 := by omega
    rcases hd with h1 | h3 | h5
    · rw [h1]; decide
    · rw [h3]; decide
    · rw [h5]; decide
  have hcases := q5_f2_linear19_arith_cases G.card L.card eG eL e2 c0 c1 c2 c3 IG IL
    hGL_card (by omega) hc_sum hIG_eq hIL_eq hGG_c hLL_c hGL_c hIG_mod6
  -- Eliminate the ONLY 4 arithmetic survivors!
  let G3 : Finset ι := G.filter fun α => finrank (ZMod 2) ↥(W' α ⊓ Wstar) = 3; let L4 : Finset ι := L.filter fun β => finrank (ZMod 2) ↥(W' β ⊓ Wstar) = 4
  have hIG_ub_if_mem : (∃ α₀ ∈ G, W' α₀ = Wstar) → IG ≤ 31 + (G.card - 1) + 6 * eG := by
    rintro ⟨α₀, hα₀G, hα₀eq⟩
    have hsplit : IG = (WstarNz.filter fun p => p ∈ W' α₀).card +
        ∑ α ∈ G.erase α₀, (WstarNz.filter fun p => p ∈ W' α).card := (Finset.add_sum_erase G _ hα₀G).symm
    have h0_31 : (WstarNz.filter fun p => p ∈ W' α₀).card = 31 := by rw [hα₀eq, Finset.filter_true_of_mem fun p hp => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2, hWstarNz_card]
    let S3 := (G.erase α₀).filter fun α => finrank (ZMod 2) ↥(W' α₀ ⊓ W' α) = 3
    have hrest : ∑ α ∈ G.erase α₀, (WstarNz.filter fun p => p ∈ W' α).card = (G.card - 1) + 6 * S3.card := by
      have ht : ∀ α ∈ G.erase α₀, (WstarNz.filter fun p => p ∈ W' α).card =
          1 + 6 * (if finrank (ZMod 2) ↥(W' α₀ ⊓ W' α) = 3 then 1 else 0) := fun α hα => by
        have hα' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hα); have hα₀' := Finset.mem_filter.mp hα₀G; have hne := (Finset.ne_of_mem_erase hα).symm; rw [hWstar_inter_card α hα'.1, ← hα₀eq, inf_comm]
        have hpar := hyperbolic_max_ts_inter_parity (W' α₀) (W' α) (hW' α₀ hα₀'.1).1 (hW' α hα'.1).1
          (hW' α₀ hα₀'.1).2.2 (hW' α hα'.1).2.2
        have hle4 := hdim_lt5 α₀ hα₀'.1 α hα'.1 hne; have hpa := hα'.2; have hpa0 := hα₀'.2; dsimp only [parWstar] at hpa hpa0; have hd : finrank (ZMod 2) ↥(W' α₀ ⊓ W' α) = 1 ∨ finrank (ZMod 2) ↥(W' α₀ ⊓ W' α) = 3 := by omega
        rcases hd with h1 | h3
        · rw [h1]; decide
        · rw [h3]; decide
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem hα₀G, ← Finset.mul_sum, ← Finset.card_filter]
    have hcnt_le : S3.card ≤ eG := by
      have hoG_split := (Finset.add_sum_erase G (fun α =>
        ((G.erase α).filter fun β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 3).card) hα₀G).symm
      have htail : S3.card ≤ ∑ α ∈ G.erase α₀, ((G.erase α).filter fun β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 3).card := by
        calc S3.card = ∑ _α ∈ S3, 1 := by simp
          _ ≤ ∑ α ∈ S3, ((G.erase α).filter fun β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 3).card :=
              Finset.sum_le_sum fun α hα => Finset.card_pos.mpr ⟨α₀, by
                have hα' := Finset.mem_filter.mp hα
                exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hα'.1).symm, hα₀G⟩,
                  by rw [inf_comm]; exact hα'.2⟩⟩
          _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      change 2 * eG = _ at heG_eq; change _ = S3.card + _ at hoG_split; omega
    omega
  have hIL_ub : IL ≤ 3 * L.card + 12 * L4.card := by
    have ht : ∀ β ∈ L, (WstarNz.filter fun p => p ∈ W' β).card ≤
        3 + 12 * (if finrank (ZMod 2) ↥(W' β ⊓ Wstar) = 4 then 1 else 0) := fun β hβ => by
      have hβ' := Finset.mem_filter.mp hβ; rw [hWstar_inter_card β hβ'.1]; have hpar := hyperbolic_max_ts_inter_parity (W' β) Wstar (hW' β hβ'.1).1 hWstar_dim (hW' β hβ'.1).2.2 hWstar_Q
      have hle5 : finrank (ZMod 2) ↥(W' β ⊓ Wstar) ≤ 5 := (Submodule.finrank_mono inf_le_right).trans hWstar_dim.le; have hpb := hβ'.2; dsimp only [parWstar] at hpb
      have hd : finrank (ZMod 2) ↥(W' β ⊓ Wstar) = 0 ∨ finrank (ZMod 2) ↥(W' β ⊓ Wstar) = 2 ∨
          finrank (ZMod 2) ↥(W' β ⊓ Wstar) = 4 := by omega
      rcases hd with h0 | h2 | h4
      · rw [h0]; decide
      · rw [h2]; decide
      · rw [h4]; decide
    calc IL ≤ ∑ β ∈ L, (3 + 12 * (if finrank (ZMod 2) ↥(W' β ⊓ Wstar) = 4 then 1 else 0)) := Finset.sum_le_sum ht
      _ = 3 * L.card + 12 * L4.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm, ← Finset.mul_sum, ← Finset.card_filter]
  have hL4_pairs : L4.card * (L4.card - 1) ≤ 2 * eL := by
    rw [heL_eq]
    calc L4.card * (L4.card - 1) = ∑ β ∈ L4, (L4.erase β).card := by
          rw [Finset.sum_congr rfl fun β hβ => Finset.card_erase_of_mem hβ, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ β ∈ L4, ((L.erase β).filter fun γ => finrank (ZMod 2) ↥(W' β ⊓ W' γ) = 3).card :=
          Finset.sum_le_sum fun β hβ => Finset.card_le_card fun γ hγ => by
            have hβ' := Finset.mem_filter.mp hβ; have hγ' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hγ)
            have hne := (Finset.ne_of_mem_erase hγ).symm
            have hβI := (Finset.mem_filter.mp hβ'.1).1; have hγI := (Finset.mem_filter.mp hγ'.1).1
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm, hγ'.1⟩, ?_⟩
            have hle4 := hdim_lt5 β hβI γ hγI hne
            have hpar := hyperbolic_max_ts_inter_parity (W' β) (W' γ) (hW' β hβI).1 (hW' γ hγI).1
              (hW' β hβI).2.2 (hW' γ hγI).2.2
            have hsup := Submodule.finrank_sup_add_finrank_inf_eq (W' β ⊓ Wstar) (W' γ ⊓ Wstar)
            have hsup_le : finrank (ZMod 2) ↥((W' β ⊓ Wstar) ⊔ (W' γ ⊓ Wstar)) ≤ 5 :=
              (Submodule.finrank_mono (sup_le inf_le_right inf_le_right)).trans hWstar_dim.le
            have hinf_le : finrank (ZMod 2) ↥((W' β ⊓ Wstar) ⊓ (W' γ ⊓ Wstar)) ≤ finrank (ZMod 2) ↥(W' β ⊓ W' γ) :=
              Submodule.finrank_mono fun v ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => ⟨h1, h2⟩
            have hpb := (Finset.mem_filter.mp hβ'.1).2; have hpg := (Finset.mem_filter.mp hγ'.1).2
            dsimp only [parWstar] at hpb hpg; omega
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hG3_L4_e2 : G3.card * L4.card ≤ e2 := by
    calc G3.card * L4.card = ∑ _α ∈ G3, L4.card := by simp
      _ ≤ ∑ α ∈ G3, (L.filter fun β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 2).card :=
          Finset.sum_le_sum fun α hα => Finset.card_le_card fun β hβ => by
            have hα' := Finset.mem_filter.mp hα; have hβ' := Finset.mem_filter.mp hβ
            have hαI := (Finset.mem_filter.mp hα'.1).1; have hβI := (Finset.mem_filter.mp hβ'.1).1
            refine Finset.mem_filter.mpr ⟨hβ'.1, ?_⟩
            have hsup := Submodule.finrank_sup_add_finrank_inf_eq (W' α ⊓ Wstar) (W' β ⊓ Wstar)
            have hsup_le : finrank (ZMod 2) ↥((W' α ⊓ Wstar) ⊔ (W' β ⊓ Wstar)) ≤ 5 :=
              (Submodule.finrank_mono (sup_le inf_le_right inf_le_right)).trans hWstar_dim.le
            have hinf_le : finrank (ZMod 2) ↥((W' α ⊓ Wstar) ⊓ (W' β ⊓ Wstar)) ≤ finrank (ZMod 2) ↥(W' α ⊓ W' β) :=
              Submodule.finrank_mono fun v ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => ⟨h1, h2⟩
            have hpar := hyperbolic_max_ts_inter_parity (W' α) (W' β) (hW' α hαI).1 (hW' β hβI).1
              (hW' α hαI).2.2 (hW' β hβI).2.2
            have hne4 : finrank (ZMod 2) ↥(W' α ⊓ W' β) ≠ 4 := fun h4 => by
              have hpos : 0 < e4 := (Finset.card_pos.mpr ⟨β, Finset.mem_filter.mpr ⟨hβ'.1, h4⟩⟩).trans_le
                (Finset.single_le_sum (f := fun x => (L.filter fun γ => finrank (ZMod 2) ↥(W' x ⊓ W' γ) = 4).card)
                  (fun _ _ => Nat.zero_le _) hα'.1)
              omega
            have hle5 : finrank (ZMod 2) ↥(W' α ⊓ W' β) ≤ 5 := (Submodule.finrank_mono inf_le_left).trans (hW' α hαI).1.le
            have hpa := (Finset.mem_filter.mp hα'.1).2; have hpb := (Finset.mem_filter.mp hβ'.1).2
            dsimp only [parWstar] at hpa hpb; omega
      _ ≤ e2 := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hIG_of_not_mem : (∀ α ∈ G, W' α ≠ Wstar) → IG = G.card + 6 * G3.card := fun hnot => by
    have ht : ∀ α ∈ G, (WstarNz.filter fun p => p ∈ W' α).card =
        1 + 6 * (if finrank (ZMod 2) ↥(W' α ⊓ Wstar) = 3 then 1 else 0) := fun α hα => by
      have hα' := Finset.mem_filter.mp hα; rw [hWstar_inter_card α hα'.1]; have hpar := hyperbolic_max_ts_inter_parity (W' α) Wstar (hW' α hα'.1).1 hWstar_dim (hW' α hα'.1).2.2 hWstar_Q
      have hne5 : finrank (ZMod 2) ↥(W' α ⊓ Wstar) ≠ 5 := fun h5 => hnot α hα
        ((Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [h5, (hW' α hα'.1).1])).symm.trans
         (Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [h5, hWstar_dim])))
      have hle5 : finrank (ZMod 2) ↥(W' α ⊓ Wstar) ≤ 5 := (Submodule.finrank_mono inf_le_right).trans hWstar_dim.le; have hpa := hα'.2; dsimp only [parWstar] at hpa
      have hd : finrank (ZMod 2) ↥(W' α ⊓ Wstar) = 1 ∨ finrank (ZMod 2) ↥(W' α ⊓ Wstar) = 3 := by omega
      rcases hd with h1 | h3
      · rw [h1]; decide
      · rw [h3]; decide
    calc IG = ∑ α ∈ G, (1 + 6 * (if finrank (ZMod 2) ↥(W' α ⊓ Wstar) = 3 then 1 else 0)) := Finset.sum_congr rfl ht
      _ = G.card + 6 * G3.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.card_filter]
  rcases hcases with
    ⟨hG12, hL7, heG0, heL1, he2_0, hIG66, hIL27⟩ |
    ⟨hG12, hL7, heG1, heL0, he2_0, hIG72, hIL21, hc0_7, hc1_0, hc2_0⟩ |
    ⟨hG9, hL10, heG0, heL1, he2_2, hIG39, hIL54⟩ |
    ⟨hG9, hL10, heG1, heL0, he2_2, hIG45, hIL48⟩
  · have hG3_9 : G3.card = 9 := by have := hIG_of_not_mem (fun α hα hEq => by have := hIG_ub_if_mem ⟨α, hα, hEq⟩; omega); omega
    have hL4_ge1 : 1 ≤ L4.card := by omega
    rw [hG3_9, he2_0] at hG3_L4_e2; omega
  · have hG3_10 : G3.card = 10 := by
      have := hIG_of_not_mem (fun α hα hEq => by have := hIG_ub_if_mem ⟨α, hα, hEq⟩; omega); omega
    exact ip_f2_b5_linear19_case2_fano_contra I G L W' Wstar hWstar_dim hWstar_Q
      (Finset.filter_subset _ _)
      (fun β hβ => by
        have hβ' := Finset.mem_filter.mp hβ; have hpar := hyperbolic_max_ts_inter_parity (W' β) Wstar (hW' β hβ'.1).1 hWstar_dim (hW' β hβ'.1).2.2 hWstar_Q
        have hpb := hβ'.2; dsimp only [parWstar] at hpb; omega)
      (fun α hα => (hW' α hα).1) (fun α hα => (hW' α hα).2.2) hdim_lt5
      hinter_Wstar_card hWstar_inter_card hmGL hL7 hIL21 (by change 2 * eL = _ at heL_eq; omega)
      hc0_7 hc1_0 hc2_0 (by change 0 < G3.card; omega)
  · have hL4_ge2 : 2 ≤ L4.card := by omega
    have hnot : ∀ α ∈ G, W' α ≠ Wstar := fun α hα hEq => by
      obtain ⟨β, hβL4⟩ := Finset.card_pos.mp (show 0 < L4.card by omega); have hβ' := Finset.mem_filter.mp hβL4
      have hpos : 0 < e4 := (Finset.card_pos.mpr ⟨β, Finset.mem_filter.mpr ⟨hβ'.1, by rw [hEq, inf_comm]; exact hβ'.2⟩⟩).trans_le
        (Finset.single_le_sum (f := fun x => (L.filter fun γ => finrank (ZMod 2) ↥(W' x ⊓ W' γ) = 4).card)
          (fun _ _ => Nat.zero_le _) hα)
      omega
    have hG3_5 : G3.card = 5 := by have := hIG_of_not_mem hnot; omega
    have hmul := Nat.mul_le_mul (show 5 ≤ G3.card by omega) hL4_ge2; omega
  · have hL4_le1 : L4.card ≤ 1 := by
      by_contra h; push Not at h; have : 2 * 1 ≤ L4.card * (L4.card - 1) := Nat.mul_le_mul (by omega) (by omega); omega
    omega

/-! ### 3.4 Unconditional All-Affine `𝔽₂` Odd-`b` Upgrade (`≥ 2^{2k} + 3`, `Q_5 ≥ 19`, Full Cube `≥ 50`) -/

/-- No `b`-dimensional affine sheet can lie in a nonzero fiber `Q_b⁻¹(val)` (`val ≠ 0`), over EVERY field `K`! -/
theorem hyperbolic_no_dim_b_sheet_in_nonzero_fiber {K : Type*} [Field K] {b : ℕ}
    (z₀ : (Fin b → K) × (Fin b → K)) (W : Submodule K ((Fin b → K) × (Fin b → K)))
    (val : K) (hval : val ≠ 0) (hconst : ∀ w ∈ W, hyperbolicQ K b (z₀ + w) = val) :
    finrank K W < b := by
  have ⟨hiso, hle⟩ := hyperbolic_const_sheet_totally_isotropic z₀ W val hconst; by_contra hge; push Not at hge; have hdb : finrank K W = b := by omega
  have hperpW : hypPerp W = W := (Submodule.eq_of_le_of_finrank_eq hiso (by have := finrank_add_finrank_hypPerp W; omega)).symm; have hQz₀ : hyperbolicQ K b z₀ = val := by simpa using hconst 0 W.zero_mem
  have hz₀_perp : z₀ ∈ hypPerp (W ⊓ stdW0 K b) := fun w ⟨hwW, hw0⟩ => by have h1 := hconst w hwW; rw [hyperbolicQ_add, hQz₀, stdW0_sing K b w hw0, add_zero] at h1; linear_combination h1
  rw [hypPerp_inf_eq_sup, hperpW, stdW0_perp, Submodule.mem_sup] at hz₀_perp; rcases hz₀_perp with ⟨u, huW, v, hv0, hsum⟩; have h1 := hconst (-u) (W.neg_mem huW)
  rw [show z₀ + -u = v by rw [← hsum]; abel, stdW0_sing K b v hv0] at h1; exact hval h1.symm

/-- Over `𝔽₂`, any `b`-dim affine sheet `p + W_ref ⊆ Q_b⁻¹(0)` induces a linear equivalence `Φ : V ≃ₗ V`
with `Q_b(p + Φ w) = Q_b(w)`, transferring the 2-family parity law to EVERY point `p ∈ Q_b⁻¹(0)`! -/
private lemma exists_shift_parity_f2 {b : ℕ}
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
  classical
  have hQp : hyperbolicQ (ZMod 2) b p = 0 := by simpa using hQ 0 Wref.zero_mem
  have hiso : Wref ≤ hypPerp Wref := (hyperbolic_const_sheet_totally_isotropic p Wref 0 hQ).1; have hperp : hypPerp Wref = Wref := (Submodule.eq_of_le_of_finrank_eq hiso (by have := finrank_add_finrank_hypPerp Wref; omega)).symm
  let eBas := Module.finBasisOfFinrankEq (ZMod 2) Wref hd; let e : Fin b → (Fin b → ZMod 2) × (Fin b → ZMod 2) := fun i => (eBas i).1; have he_mem : ∀ i, e i ∈ Wref := fun i => (eBas i).2
  let Ψ : ((Fin b → ZMod 2) × (Fin b → ZMod 2)) →ₗ[ZMod 2] (Fin b → ZMod 2) :=
    { toFun := fun v i => hyperbolicPolar (ZMod 2) b (e i) v
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => by simp [map_smul] }
  have hkerΨ : LinearMap.ker Ψ = Wref := by
    rw [← hperp]; ext v; simp only [LinearMap.mem_ker, Ψ, funext_iff, Pi.zero_apply]; constructor
    · intro h w hw; have hw_val : w = ∑ i : Fin b, eBas.repr ⟨w, hw⟩ i • e i := by have h := congrArg Subtype.val (eBas.sum_repr ⟨w, hw⟩); rw [Submodule.coe_sum] at h; exact h.symm
      rw [hw_val, hyperbolicPolar_symm, map_sum, LinearMap.sum_apply]; exact Finset.sum_eq_zero fun i _ => by have hi : hyperbolicPolar (ZMod 2) b (e i) v = 0 := h i; rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hi, mul_zero]
    · intro hv i; change hyperbolicPolar (ZMod 2) b (e i) v = 0; rw [hyperbolicPolar_symm]; exact hv (e i) (he_mem i)
  have hΨ_surj : Function.Surjective Ψ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ; have hV : finrank (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)) = 2 * b := by simp; ring
    rw [hkerΨ, hd] at hrn; exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))
  choose g hg using fun j : Fin b => hΨ_surj (Pi.single j 1); have heg : ∀ i j : Fin b, hyperbolicPolar (ZMod 2) b (e i) (g j) = if i = j then 1 else 0 := fun i j => by simpa [Ψ, Pi.single_apply, eq_comm] using congrFun (hg j) i
  let f : Fin b → (Fin b → ZMod 2) × (Fin b → ZMod 2) := fun j =>
    g j + ∑ i ∈ Finset.univ.filter (fun i : Fin b => i < j), hyperbolicPolar (ZMod 2) b (g i) (g j) • e i
  have hef : ∀ k j : Fin b, hyperbolicPolar (ZMod 2) b (e k) (f j) = if k = j then 1 else 0 := fun k j => by
    simp only [f, map_add, map_sum, map_smul, smul_eq_mul, heg]; rw [Finset.sum_eq_zero fun i _ => by rw [hiso (he_mem k) (e i) (he_mem i), mul_zero], add_zero]
  have hpol_self0 : ∀ v : (Fin b → ZMod 2) × (Fin b → ZMod 2), hyperbolicPolar (ZMod 2) b v v = 0 := fun v => by rw [hyperbolicPolar_self, two_mul]; exact char2_add_self _
  have hff : ∀ k j : Fin b, hyperbolicPolar (ZMod 2) b (f k) (f j) = 0 := by
    have hlt : ∀ k j : Fin b, k < j → hyperbolicPolar (ZMod 2) b (f k) (f j) = 0 := fun k j hkj => by
      have h1 : hyperbolicPolar (ZMod 2) b (f k) (f j) =
          hyperbolicPolar (ZMod 2) b (g k) (g j) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin b => i < j), hyperbolicPolar (ZMod 2) b (g i) (g j) * hyperbolicPolar (ZMod 2) b (g k) (e i) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin b => i < k), hyperbolicPolar (ZMod 2) b (g i) (g k) * hyperbolicPolar (ZMod 2) b (e i) (g j) := by
        have hzero : ∀ x : Fin b, ∑ x1 ∈ Finset.univ.filter (fun i : Fin b => i < k),
            hyperbolicPolar (ZMod 2) b (g x1) (g k) * hyperbolicPolar (ZMod 2) b (e x1) (e x) = 0 := fun x =>
          Finset.sum_eq_zero fun x1 _ => by rw [hiso (he_mem x1) (e x) (he_mem x), mul_zero]
        simp only [f, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hzero, add_zero]
        ring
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
        Finset.sum_eq_zero fun i hi => by have hij : i ≠ j := ne_of_lt (lt_trans (Finset.mem_filter.mp hi).2 hkj); rw [heg i j]; simp [hij]
      rw [hs1, hs2, add_zero]; exact char2_add_self _
    intro k j; rcases lt_trichotomy k j with h | rfl | h
    · exact hlt k j h
    · exact hpol_self0 (f k)
    · rw [hyperbolicPolar_symm]; exact hlt j k h
  let f' : Fin b → (Fin b → ZMod 2) × (Fin b → ZMod 2) := fun j => f j + hyperbolicQ (ZMod 2) b (p + f j) • e j
  have hef' : ∀ k j : Fin b, hyperbolicPolar (ZMod 2) b (e k) (f' j) = if k = j then 1 else 0 := fun k j => by simp only [f', map_add, map_smul, smul_eq_mul, hef, hiso (he_mem k) (e j) (he_mem j), mul_zero, add_zero]
  have hff' : ∀ k j : Fin b, hyperbolicPolar (ZMod 2) b (f' k) (f' j) = 0 := fun k j => by
    by_cases hkj : k = j
    · subst hkj; exact hpol_self0 (f' k)
    · simp only [f', map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hff k j, hiso (he_mem k) (e j) (he_mem j), hef k j, hkj, ↓reduceIte, mul_zero, add_zero, zero_add]
      rw [hyperbolicPolar_symm, hef j k]; simp [Ne.symm hkj]
  have hQf' : ∀ j : Fin b, hyperbolicQ (ZMod 2) b (p + f' j) = 0 := fun j => by
    let c := hyperbolicQ (ZMod 2) b (p + f j); have hpe : hyperbolicPolar (ZMod 2) b p (e j) + hyperbolicQ (ZMod 2) b (e j) = 0 := by have h := hQ (e j) (he_mem j); rw [hyperbolicQ_add, hQp, zero_add] at h; exact h
    have hc2 : c * c = c := by rcases zmod2_eq_zero_or_one c with h | h <;> rw [h] <;> decide
    rw [show p + f' j = (p + f j) + c • e j by simp only [f', c]; abel,
      hyperbolicQ_add, hyperbolicQ_smul, map_add, LinearMap.add_apply, map_smul, smul_eq_mul,
      map_smul, smul_eq_mul, hyperbolicPolar_symm (f j) (e j), hef j j]
    simp only [↓reduceIte, mul_one, hc2]; have h1 : c * hyperbolicPolar (ZMod 2) b p (e j) + c * hyperbolicQ (ZMod 2) b (e j) = 0 := by rw [← mul_add, hpe, mul_zero]
    linear_combination h1 + char2_add_self c
  let Φlin : ((Fin b → ZMod 2) × (Fin b → ZMod 2)) →ₗ[ZMod 2] ((Fin b → ZMod 2) × (Fin b → ZMod 2)) :=
    { toFun := fun w => ∑ i : Fin b, w.1 i • e i + ∑ j : Fin b, w.2 j • f' j
      map_add' := fun a c => by
        change ∑ i : Fin b, (a.1 i + c.1 i) • e i + ∑ j : Fin b, (a.2 j + c.2 j) • f' j =
          (∑ i : Fin b, a.1 i • e i + ∑ j : Fin b, a.2 j • f' j) +
          (∑ i : Fin b, c.1 i • e i + ∑ j : Fin b, c.2 j • f' j)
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
  let Φ : ((Fin b → ZMod 2) × (Fin b → ZMod 2)) ≃ₗ[ZMod 2] ((Fin b → ZMod 2) × (Fin b → ZMod 2)) := LinearEquiv.ofBijective Φlin ⟨hΦ_inj, LinearMap.injective_iff_surjective.mp hΦ_inj⟩
  have hΦ : ∀ w, hyperbolicQ (ZMod 2) b (p + Φ w) = hyperbolicQ (ZMod 2) b w := by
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
        rw [hpol_s, hyperbolicQ_smul]; rcases zmod2_eq_zero_or_one (y a) with hy | hy
        · simp [hy]
        · rw [hy, one_mul, one_mul, one_mul]; have h := hQf' a; rw [hyperbolicQ_add, hQp, zero_add] at h; exact h
    intro w; let u : (Fin b → ZMod 2) × (Fin b → ZMod 2) := ∑ i : Fin b, w.1 i • e i; let v : (Fin b → ZMod 2) × (Fin b → ZMod 2) := ∑ j : Fin b, w.2 j • f' j
    have hQu : hyperbolicQ (ZMod 2) b (p + u) = 0 := hQ u (Submodule.sum_mem Wref fun i _ => Wref.smul_mem _ (he_mem i)); have hQv : hyperbolicQ (ZMod 2) b (p + v) = 0 := hQ_sum_f' Finset.univ w.2
    have hQadd_p : hyperbolicQ (ZMod 2) b (p + (u + v)) =
        hyperbolicQ (ZMod 2) b (p + u) + hyperbolicQ (ZMod 2) b (p + v) +
        hyperbolicQ (ZMod 2) b p + hyperbolicPolar (ZMod 2) b u v := by
      have h1 := hyperbolicQ_add (p + u) v; have h2 := hyperbolicQ_add p v; rw [show p + (u + v) = (p + u) + v by abel, h1, map_add, LinearMap.add_apply, h2]; linear_combination -char2_add_self (hyperbolicQ (ZMod 2) b p)
    change hyperbolicQ (ZMod 2) b (p + (u + v)) = dotProduct w.1 w.2; rw [hQadd_p, hQu, hQv, hQp, zero_add, zero_add, zero_add]
    simp only [u, v, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hef', dotProduct]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro j _ hji; simp [hji]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  refine ⟨fun W => finrank (ZMod 2) ↥(W.map Φ.symm.toLinearMap ⊓ stdW0 (ZMod 2) b) % 2, fun W₁ W₂ hd₁ hd₂ hQ₁ hQ₂ => ?_⟩
  have hQ1' : ∀ w ∈ W₁.map Φ.symm.toLinearMap, hyperbolicQ (ZMod 2) b w = 0 := fun w hw => by rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩; change hyperbolicQ (ZMod 2) b (Φ.symm u) = 0; rw [← hΦ (Φ.symm u), Φ.apply_symm_apply]; exact hQ₁ u hu
  have hQ2' : ∀ w ∈ W₂.map Φ.symm.toLinearMap, hyperbolicQ (ZMod 2) b w = 0 := fun w hw => by rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩; change hyperbolicQ (ZMod 2) b (Φ.symm u) = 0; rw [← hΦ (Φ.symm u), Φ.apply_symm_apply]; exact hQ₂ u hu
  have hpar := hyperbolic_max_ts_inter_parity (W₁.map Φ.symm.toLinearMap) (W₂.map Φ.symm.toLinearMap)
    (by rw [LinearEquiv.finrank_map_eq, hd₁]) (by rw [LinearEquiv.finrank_map_eq, hd₂]) hQ1' hQ2'
  have hinf_eq : finrank (ZMod 2) ↥(W₁.map Φ.symm.toLinearMap ⊓ W₂.map Φ.symm.toLinearMap) = finrank (ZMod 2) ↥(W₁ ⊓ W₂) := by
    have hmap : (W₁ ⊓ W₂).map Φ.symm.toLinearMap = W₁.map Φ.symm.toLinearMap ⊓ W₂.map Φ.symm.toLinearMap := by
      ext x; simp only [Submodule.mem_map, Submodule.mem_inf]; constructor
      · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨u, h1, rfl⟩, ⟨u, h2, rfl⟩⟩
      · rintro ⟨⟨u1, h1, hu1⟩, ⟨u2, h2, hu2⟩⟩
        exact ⟨u1, ⟨h1, by rw [Φ.symm.injective (hu1.trans hu2.symm)]; exact h2⟩, hu1⟩
    rw [← hmap, LinearEquiv.finrank_map_eq]
  have hmod_eq : finrank (ZMod 2) ↥(W₁ ⊓ W₂) % 2 =
      (b + finrank (ZMod 2) ↥(W₁.map Φ.symm.toLinearMap ⊓ stdW0 (ZMod 2) b) % 2 +
        finrank (ZMod 2) ↥(W₂.map Φ.symm.toLinearMap ⊓ stdW0 (ZMod 2) b) % 2) % 2 := by
    have h1 : finrank (ZMod 2) ↥(W₁ ⊓ W₂) % 2 =
        (b + finrank (ZMod 2) ↥(W₁.map Φ.symm.toLinearMap ⊓ stdW0 (ZMod 2) b) +
          finrank (ZMod 2) ↥(W₂.map Φ.symm.toLinearMap ⊓ stdW0 (ZMod 2) b)) % 2 := by
      rw [← hinf_eq]; exact hpar
    rw [h1]; omega
  exact ⟨hmod_eq, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩

open Classical in
/-- All-affine `𝔽₂` directional multiplicity ceiling: `2^(b - 1) + c(v) ≤ |I|` for EVERY `v ≠ 0`! -/
private lemma hyperbolic_f2_dir_mult_le {b : ℕ} (hb : 1 ≤ b)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (z α + w) = 0)
    (hcov : ∀ p : (Fin b → ZMod 2) × (Fin b → ZMod 2),
      hyperbolicQ (ZMod 2) b p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α))
    (v : (Fin b → ZMod 2) × (Fin b → ZMod 2)) (hv0 : v ≠ 0) :
    2 ^ (b - 1) + (I.filter fun α => finrank (ZMod 2) (W α) = b ∧ v ∈ W α).card ≤ I.card := by
  classical
  let V := (Fin b → ZMod 2) × (Fin b → ZMod 2)
  let Ev : Finset V := Finset.univ.filter fun x =>
    hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = hyperbolicQ (ZMod 2) b v + 1
  have hEv_card : Ev.card = 2 ^ (2 * b - 2) := by
    rcases zmod2_eq_zero_or_one (hyperbolicQ (ZMod 2) b v) with hQv | hQv
    · have heq : Ev = Finset.univ.filter fun x => hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x ≠ 0 := by
        ext x; simp only [Ev, hQv, zero_add, Finset.mem_filter, Finset.mem_univ, true_and]; rcases zmod2_eq_zero_or_one (hyperbolicPolar (ZMod 2) b v x) with h | h <;> simp [h]
      rw [heq]; have h := hyperbolic_outside_perp_card (K := ZMod 2) hb v hQv hv0; rw [ZMod.card] at h; simpa using h
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have heq : Ev = Finset.univ.filter fun x => hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = 0 := by ext x; simp only [Ev, hQv, h11, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [heq]; let H := Finset.univ.filter fun x : V => hyperbolicPolar (ZMod 2) b v x = 0; let H1 := Finset.univ.filter fun x : V => hyperbolicQ (ZMod 2) b x = 1 ∧ hyperbolicPolar (ZMod 2) b v x = 0
      have hpol_vv : hyperbolicPolar (ZMod 2) b v v = 0 := by rw [hyperbolicPolar_self, two_mul]; exact char2_add_self _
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
              by rw [map_add, hy'.2, hpol_vv, add_zero]⟩, by rw [add_assoc, char2_add_self v, add_zero]⟩)
      have hpart : (Finset.univ.filter fun x : V =>
          hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = 0).card + H1.card = H.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun x _ h1 h2 => by rw [h1.1] at h2; exact absurd h2.1 (by decide))]; congr 1; ext x; simp only [H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_eq_zero_or_one (hyperbolicQ (ZMod 2) b x) with h | h <;> simp [h]
      have hH_card : H.card = 2 ^ (2 * b - 1) := by
        let L : V →ₗ[ZMod 2] ZMod 2 := hyperbolicPolar (ZMod 2) b v; have hL_ne : L ≠ 0 := fun h0 => hv0 (hyperbolicPolar_nondegen v fun x => congrArg (fun f => f x) h0)
        have hL_surj : Function.Surjective L := by
          have hex : ∃ w, L w ≠ 0 := by by_contra h; push Not at h; exact hL_ne (LinearMap.ext h)
          obtain ⟨w, hw⟩ := hex; intro c; exact ⟨(c * (L w)⁻¹) • w, by simp [mul_assoc, inv_mul_cancel₀ hw]⟩
        have hker : finrank (ZMod 2) (LinearMap.ker L) = 2 * b - 1 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker L; have hV : finrank (ZMod 2) V = 2 * b := by simp [V]; ring
          rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_self] at hrn; omega
        have h1 : H.card = Fintype.card (LinearMap.ker L) := by
          rw [Fintype.card_subtype]; refine congrArg Finset.card (Finset.ext fun x => ?_)
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker, L]
        rw [h1, Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L), hker, ZMod.card]
      have hpow : 2 ^ (2 * b - 1) = 2 * 2 ^ (2 * b - 2) := by
        conv_lhs => rw [show 2 * b - 1 = (2 * b - 2) + 1 by omega, pow_succ']
      have hcard_eq : (Finset.univ.filter fun x : V =>
          hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = 0).card =
          (Finset.univ.filter fun x =>
          hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = 0).card := rfl
      rw [← hbij, hcard_eq, hH_card, hpow] at hpart; omega
  let Iout : Finset ι := I.filter fun α => ¬ (finrank (ZMod 2) (W α) = b ∧ v ∈ W α)
  have hEv_cov : Ev ⊆ Iout.biUnion fun α => Ev.filter fun x => x ∈ affineSheetSet (z α) (W α) := fun x hx => by
    have hx' := (Finset.mem_filter.mp hx).2; obtain ⟨α, hαI, hxS⟩ := hcov x hx'.1
    have hnot : ¬ (finrank (ZMod 2) (W α) = b ∧ v ∈ W α) := fun ⟨_, hvW⟩ => by
      have hxv : (x + v) - z α ∈ W α := by rw [show (x + v) - z α = (x - z α) + v by abel]; exact (W α).add_mem hxS hvW
      have hQxv : hyperbolicQ (ZMod 2) b (x + v) = 0 := by have h := hin α hαI _ hxv; rwa [add_sub_cancel] at h
      rw [hyperbolicQ_add, hx'.1, zero_add, hyperbolicPolar_symm, hx'.2] at hQxv; exact absurd (show (1 : ZMod 2) = 0 by linear_combination hQxv - char2_add_self (hyperbolicQ (ZMod 2) b v)) (by decide)
    exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_filter.mpr ⟨hαI, hnot⟩, Finset.mem_filter.mpr ⟨hx, hxS⟩⟩
  have hhit_le : ∀ α ∈ Iout, (Ev.filter fun x => x ∈ affineSheetSet (z α) (W α)).card ≤ 2 ^ (b - 1) := fun α hα => by
    have hα' := Finset.mem_filter.mp hα; have ⟨hiso, hle_b⟩ := hyperbolic_const_sheet_totally_isotropic (z α) (W α) 0 (hin α hα'.1)
    by_cases hdb : finrank (ZMod 2) (W α) = b
    · have hvnot : v ∉ W α := fun hvW => hα'.2 ⟨hdb, hvW⟩; have hperp : hypPerp (W α) = W α := (Submodule.eq_of_le_of_finrank_eq hiso (by have := finrank_add_finrank_hypPerp (W α); omega)).symm
      let L : W α →ₗ[ZMod 2] ZMod 2 := (hyperbolicPolar (ZMod 2) b v).comp (W α).subtype; have hL_ne : L ≠ 0 := fun h0 => hvnot (hperp ▸ fun w hw => congrArg (fun f => f ⟨w, hw⟩) h0)
      have hL_surj : Function.Surjective L := by
        have hex : ∃ w : W α, L w ≠ 0 := by by_contra h; push Not at h; exact hL_ne (LinearMap.ext h)
        obtain ⟨w, hw⟩ := hex; intro c; exact ⟨(c * (L w)⁻¹) • w, by simp [mul_assoc, inv_mul_cancel₀ hw]⟩
      have hker : finrank (ZMod 2) (LinearMap.ker L) = b - 1 := by have hrn := LinearMap.finrank_range_add_finrank_ker L; rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_self, hdb] at hrn; omega
      let c0 : ZMod 2 := hyperbolicQ (ZMod 2) b v + 1 - hyperbolicPolar (ZMod 2) b v (z α); obtain ⟨w₀, hw₀⟩ := hL_surj c0
      have hsub : (Ev.filter fun x => x ∈ affineSheetSet (z α) (W α)).card ≤
          (Finset.univ.filter fun w : W α => L w = c0).card :=
        Finset.card_le_card_of_injOn (fun x => if h : x ∈ affineSheetSet (z α) (W α) then ⟨x - z α, h⟩ else (0 : W α))
          (fun x hx => by
            have hx' := Finset.mem_filter.mp hx; have hxE := (Finset.mem_filter.mp hx'.1).2; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hx'.2, ↓reduceDIte]
            change hyperbolicPolar (ZMod 2) b v (x - z α) = c0; rw [map_sub, hxE.2])
          (fun x₁ hx₁ x₂ hx₂ hEq => by
            have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2; simp only [h1, h2, ↓reduceDIte] at hEq
            exact sub_left_inj.mp (congrArg Subtype.val hEq))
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
    · calc (Ev.filter fun x => x ∈ affineSheetSet (z α) (W α)).card
          ≤ (Finset.univ.filter fun x : V => x ∈ affineSheetSet (z α) (W α)).card := Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
        _ = 2 ^ finrank (ZMod 2) (W α) := by rw [card_affineSheet, ZMod.card]
        _ ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul : 2 ^ (2 * b - 2) ≤ Iout.card * 2 ^ (b - 1) := by
    calc 2 ^ (2 * b - 2) = Ev.card := hEv_card.symm
      _ ≤ (Iout.biUnion fun α => Ev.filter fun x => x ∈ affineSheetSet (z α) (W α)).card := Finset.card_le_card hEv_cov
      _ ≤ ∑ α ∈ Iout, (Ev.filter fun x => x ∈ affineSheetSet (z α) (W α)).card := Finset.card_biUnion_le
      _ ≤ ∑ _α ∈ Iout, 2 ^ (b - 1) := Finset.sum_le_sum hhit_le
      _ = Iout.card * 2 ^ (b - 1) := by simp
  rw [show 2 ^ (2 * b - 2) = 2 ^ (b - 1) * 2 ^ (b - 1) by rw [← pow_add]; congr 1; omega] at hmul; have hIout_ge := Nat.le_of_mul_le_mul_right hmul (by positivity); have hpart := card_filter_add_not I (fun α => finrank (ZMod 2) (W α) = b ∧ v ∈ W α)
  change (I.filter fun α => finrank (ZMod 2) (W α) = b ∧ v ∈ W α).card + Iout.card = I.card at hpart; omega

private def phiWeight (m : ℕ) : ℕ :=
  2 * m * (m - 1) - (m / 2) * (m / 2 - 1) - ((m + 1) / 2) * ((m + 1) / 2 - 1)

private def epMin (m : ℕ) : ℕ :=
  (m / 2) * (m / 2 - 1) / 2 + ((m + 1) / 2) * ((m + 1) / 2 - 1) / 2

private lemma two_mul_phiWeight_eq (m : ℕ) : 2 * phiWeight m = 3 * m * m - 2 * m - m % 2 := by
  unfold phiWeight; rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : (t + t) / 2 = t := by omega
    have h2 : (t + t + 1) / 2 = t := by omega
    have h3 : (t + t) % 2 = 0 := by omega
    rw [h1, h2, h3]
    cases t with
    | zero => simp
    | succ k =>
      have hk1 : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
      have hA : (k + 1) * k ≤ 2 * (k + 1 + (k + 1)) * (k + 1 + (k + 1) - 1) := by rw [hk1]; nlinarith
      have hB : (k + 1) * k ≤ 2 * (k + 1 + (k + 1)) * (k + 1 + (k + 1) - 1) - (k + 1) * k := by
        rw [hk1]; have : (k + 1) * k + (k + 1) * k ≤ 2 * (k + 1 + (k + 1)) * (2 * k + 1) := by nlinarith
        omega
      have hC : 2 * (k + 1 + (k + 1)) ≤ 3 * (k + 1 + (k + 1)) * (k + 1 + (k + 1)) := by nlinarith
      have hZ : ((2 * (2 * (k + 1 + (k + 1)) * (k + 1 + (k + 1) - 1) - (k + 1) * k - (k + 1) * k) : ℕ) : ℤ) =
          ((3 * (k + 1 + (k + 1)) * (k + 1 + (k + 1)) - 2 * (k + 1 + (k + 1)) - 0 : ℕ) : ℤ) := by
        rw [Nat.sub_zero, Nat.cast_mul, Nat.cast_sub hB, Nat.cast_sub hA, Nat.cast_sub hC, hk1]
        push_cast; ring
      simp only [Nat.add_sub_cancel] at hZ ⊢; exact_mod_cast hZ
  · have h1 : (2 * t + 1) / 2 = t := by omega
    have h2 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    have h3 : (2 * t + 1) % 2 = 1 := by omega
    rw [h1, h2, h3]
    cases t with
    | zero => simp
    | succ k =>
      have hA : (k + 1) * k ≤ 2 * (2 * (k + 1) + 1) * (2 * (k + 1)) := by nlinarith
      have hB : (k + 1 + 1) * (k + 1) ≤ 2 * (2 * (k + 1) + 1) * (2 * (k + 1)) - (k + 1) * k := by
        have : (k + 1) * k + (k + 1 + 1) * (k + 1) ≤ 2 * (2 * (k + 1) + 1) * (2 * (k + 1)) := by nlinarith
        omega
      have hC : 2 * (2 * (k + 1) + 1) ≤ 3 * (2 * (k + 1) + 1) * (2 * (k + 1) + 1) := by nlinarith
      have hD : 1 ≤ 3 * (2 * (k + 1) + 1) * (2 * (k + 1) + 1) - 2 * (2 * (k + 1) + 1) := by
        have : 2 * (2 * (k + 1) + 1) + 1 ≤ 3 * (2 * (k + 1) + 1) * (2 * (k + 1) + 1) := by nlinarith
        omega
      have hZ : ((2 * (2 * (2 * (k + 1) + 1) * (2 * (k + 1)) - (k + 1) * k - (k + 1 + 1) * (k + 1)) : ℕ) : ℤ) =
          ((3 * (2 * (k + 1) + 1) * (2 * (k + 1) + 1) - 2 * (2 * (k + 1) + 1) - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub hB, Nat.cast_sub hA, Nat.cast_sub hD, Nat.cast_sub hC]
        push_cast; ring
      simp only [Nat.add_sub_cancel] at hZ ⊢; exact_mod_cast hZ

private lemma phiWeight_ge_same_opp (g l : ℕ) :
    g * (g - 1) + l * (l - 1) + 4 * g * l ≤ phiWeight (g + l) := by
  have h1 := two_mul_phiWeight_eq (g + l)
  have hZ : ((2 * (g * (g - 1) + l * (l - 1) + 4 * g * l) : ℕ) : ℤ) ≤
      ((3 * (g + l) * (g + l) - 2 * (g + l) - (g + l) % 2 : ℕ) : ℤ) := by
    have hcase : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) ^ 2 - (n : ℤ) := fun n => by
      cases n with | zero => simp | succ k => simp [Nat.cast_add]; ring
    have hA : 2 * (g + l) ≤ 3 * (g + l) * (g + l) := by cases g + l <;> nlinarith
    have hB : (g + l) % 2 ≤ 3 * (g + l) * (g + l) - 2 * (g + l) := by
      cases hgl : g + l with
      | zero => simp
      | succ k =>
        have hlt := Nat.mod_lt (k + 1) (by omega : 0 < 2); have : 2 * (k + 1) + 1 ≤ 3 * (k + 1) * (k + 1) := by nlinarith
        omega
    rw [Nat.cast_sub hB, Nat.cast_sub hA, Nat.cast_mul, Nat.cast_add, Nat.cast_add, hcase g, hcase l]; rcases Nat.mod_two_eq_zero_or_one (g + l) with hm0 | hm1
    · rw [hm0]; push_cast; nlinarith [sq_nonneg ((g : ℤ) - (l : ℤ))]
    · rw [hm1]; push_cast; have hne0 : (g : ℤ) - (l : ℤ) ≠ 0 := by omega
      have habs := Int.one_le_abs hne0; nlinarith [sq_abs ((g : ℤ) - (l : ℤ))]
  have hN : 2 * (g * (g - 1) + l * (l - 1) + 4 * g * l) ≤ 2 * phiWeight (g + l) := by rw [h1]; exact_mod_cast hZ
  omega

private lemma epMin_le_same_pairs (g l : ℕ) :
    epMin (g + l) ≤ g * (g - 1) / 2 + l * (l - 1) / 2 := by
  have hev : ∀ n : ℕ, Even (n * (n - 1)) := fun n => by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
  have h1 := phiWeight_ge_same_opp g l
  have htot : g * (g - 1) + l * (l - 1) + 2 * g * l = (g + l) * ((g + l) - 1) := by
    have hcase : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) ^ 2 - (n : ℤ) := fun n => by
      cases n with | zero => simp | succ k => simp [Nat.cast_add]; ring
    have hZ : ((g * (g - 1) + l * (l - 1) + 2 * g * l : ℕ) : ℤ) = (((g + l) * ((g + l) - 1) : ℕ) : ℤ) := by rw [Nat.cast_add, Nat.cast_add, hcase g, hcase l, hcase (g + l)]; push_cast; ring
    exact_mod_cast hZ
  have hmul2 : 2 * (g + l) * (g + l - 1) = 2 * ((g + l) * (g + l - 1)) := by ring
  rcases hev ((g + l) / 2) with ⟨a, ha⟩; rcases hev (((g + l) + 1) / 2) with ⟨b, hb⟩; rcases hev g with ⟨c, hc⟩; rcases hev l with ⟨d, hd⟩
  by_cases hgl : g + l ≤ 1
  · have h0 : epMin (g + l) = 0 := by
      have hcases : g + l = 0 ∨ g + l = 1 := by omega
      rcases hcases with h | h <;> rw [h] <;> decide
    omega
  · have h2tot : 2 * (g + l) * (g + l - 1) = 4 * c + 4 * d + 4 * g * l := by
      rw [hmul2, ← htot, hc, hd]; ring
    have hpos : 0 < c + c + (d + d) + 4 * g * l := by
      rw [← hc, ← hd]; rcases eq_or_ne g 0 with rfl | hg0
      · have hl2 : 2 ≤ l := by omega
        have : 2 * 1 ≤ l * (l - 1) := Nat.mul_le_mul hl2 (by omega); omega
      · rcases eq_or_ne l 0 with rfl | hl0
        · have hg2 : 2 ≤ g := by omega
          have : 2 * 1 ≤ g * (g - 1) := Nat.mul_le_mul hg2 (by omega); omega
        · have hgl1 : 1 ≤ g * l := Nat.mul_pos (Nat.pos_of_ne_zero hg0) (Nat.pos_of_ne_zero hl0); have h4gl : 4 ≤ 4 * g * l := by rw [mul_assoc]; omega
          omega
    unfold phiWeight at h1; rw [h2tot, ha, hb, hc, hd] at h1; unfold epMin; rw [ha, hb, hc, hd]
    rw [show (a + a) / 2 = a by omega, show (b + b) / 2 = b by omega,
        show (c + c) / 2 = c by omega, show (d + d) / 2 = d by omega]
    omega

private lemma phiWeight_two_mul_le (m M : ℕ) (h1 : 1 ≤ m) (hmM : m ≤ M) (hM : 2 ≤ M) :
    2 * phiWeight m ≤ (3 * M + 2) * (m - 1) := by
  rw [two_mul_phiWeight_eq]
  cases m with
  | zero => omega
  | succ m' =>
    cases m' with
    | zero => simp
    | succ m'' =>
      have hA : 2 * (m'' + 2) ≤ 3 * (m'' + 2) * (m'' + 2) := by nlinarith
      have hB : (m'' + 2) % 2 ≤ 3 * (m'' + 2) * (m'' + 2) - 2 * (m'' + 2) := by
        have hlt := Nat.mod_lt (m'' + 2) (by omega : 0 < 2); have : 2 * (m'' + 2) + 1 ≤ 3 * (m'' + 2) * (m'' + 2) := by nlinarith
        omega
      have hZ : ((3 * (m'' + 2) * (m'' + 2) - 2 * (m'' + 2) - (m'' + 2) % 2 : ℕ) : ℤ) ≤
          (((3 * M + 2) * (m'' + 1) : ℕ) : ℤ) := by
        rw [Nat.cast_sub hB, Nat.cast_sub hA]; push_cast; have : (m'' + 2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hmM
        nlinarith [Nat.zero_le ((m'' + 2) % 2)]
      exact_mod_cast hZ

private lemma epMin_sq_bound (M : ℕ) (hM : 2 ≤ M) :
    (M + 1) ^ 2 ≤ 4 * (epMin M + (M - 1)) + 5 := by
  unfold epMin; rcases Nat.even_or_odd M with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : (t + t) / 2 = t := by omega
    have h2 : (t + t + 1) / 2 = t := by omega
    rw [h1, h2]
    have hev : Even (t * (t - 1)) := by
      rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
    rcases hev with ⟨a, ha⟩
    cases t with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel] at ha ⊢; rw [ha, show (a + a) / 2 = a by omega, show k + 1 + (k + 1) - 1 = 2 * k + 1 by omega]; nlinarith
  · have h1 : (2 * t + 1) / 2 = t := by omega
    have h2 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    rw [h1, h2]
    have hev1 : Even (t * (t - 1)) := by
      rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
    have hev2 : Even ((t + 1) * t) := by
      rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + k + 1) * k, by ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    rcases hev1 with ⟨a, ha⟩; rcases hev2 with ⟨b, hb⟩
    cases t with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel] at ha hb ⊢; rw [ha, hb, show (a + a) / 2 = a by omega, show (b + b) / 2 = b by omega]; nlinarith

private lemma phiWeight_convex_slope (m M2 : ℕ) (h1 : 1 ≤ m) (hm : m ≤ M2) (hM2 : 3 ≤ M2) :
    (M2 - 2) * phiWeight m ≤ (M2 - 2) * (if 2 ≤ m then 4 else 0) +
      (phiWeight M2 - 4) * (if 2 ≤ m then m - 2 else m - 1) := by
  by_cases hm1 : m = 1
  · subst hm1; simp [phiWeight]
  · have hm2 : 2 ≤ m := by omega
    simp only [hm2, ↓reduceIte]; have hphi_m := two_mul_phiWeight_eq m; have hphi_M := two_mul_phiWeight_eq M2; have hA1 : 2 * m ≤ 3 * m * m := by nlinarith
    have hB1 : m % 2 ≤ 3 * m * m - 2 * m := by
      have hlt := Nat.mod_lt m (by omega : 0 < 2); have : 2 * m + 1 ≤ 3 * m * m := by nlinarith
      omega
    have hA2 : 2 * M2 ≤ 3 * M2 * M2 := by nlinarith
    have hB2 : M2 % 2 ≤ 3 * M2 * M2 - 2 * M2 := by
      have hlt := Nat.mod_lt M2 (by omega : 0 < 2); have : 2 * M2 + 1 ≤ 3 * M2 * M2 := by nlinarith
      omega
    have hC2 : 8 ≤ 3 * M2 * M2 - 2 * M2 - M2 % 2 := by
      have hlt := Nat.mod_lt M2 (by omega : 0 < 2); have : 8 + 2 * M2 + 1 ≤ 3 * M2 * M2 := by nlinarith
      omega
    have hge4 : 4 ≤ phiWeight M2 := by omega
    have hZ : (((M2 - 2) * (2 * phiWeight m) : ℕ) : ℤ) ≤
        (((M2 - 2) * 8 + (2 * phiWeight M2 - 8) * (m - 2) : ℕ) : ℤ) := by
      rw [hphi_m, hphi_M]; push_cast
      rw [Nat.cast_sub (by omega : 2 ≤ M2), Nat.cast_sub hB1, Nat.cast_sub hA1,
        Nat.cast_sub hC2, Nat.cast_sub hB2, Nat.cast_sub hA2, Nat.cast_sub hm2]; push_cast
      have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm2
      have hmMZ : (m : ℤ) ≤ (M2 : ℤ) := by exact_mod_cast hm
      have hM2Z : (3 : ℤ) ≤ (M2 : ℤ) := by exact_mod_cast hM2
      have hmod1 : (0 : ℤ) ≤ (m % 2 : ℤ) ∧ (m % 2 : ℤ) ≤ 1 := ⟨by omega, by omega⟩; have hmod2 : (0 : ℤ) ≤ (M2 % 2 : ℤ) ∧ (M2 % 2 : ℤ) ≤ 1 := ⟨by omega, by omega⟩
      by_cases hmeq : m = M2
      · subst hmeq; linarith
      · by_cases hm2eq : m = 2
        · subst hm2eq; simp
        · have hm3 : (3 : ℤ) ≤ (m : ℤ) := by omega
          have hlt : (m : ℤ) + 1 ≤ (M2 : ℤ) := by omega
          have hprod : (2 : ℤ) ≤ ((M2 : ℤ) - 2) * ((M2 : ℤ) - (m : ℤ)) := by nlinarith
          have hcub : (0 : ℤ) ≤ ((m : ℤ) - 2) * (3 * (((M2 : ℤ) - 2) * ((M2 : ℤ) - (m : ℤ))) - 1) := mul_nonneg (by omega) (by linarith)
          have hrem : (0 : ℤ) ≤ ((M2 : ℤ) - 2) * ((m : ℤ) % 2) := mul_nonneg (by omega) hmod1.1; have hrem2 : ((m : ℤ) - 2) * ((M2 : ℤ) % 2) ≤ (m : ℤ) - 2 := by nlinarith
          linarith
    have hN : (M2 - 2) * (2 * phiWeight m) ≤ (M2 - 2) * 8 + (2 * phiWeight M2 - 8) * (m - 2) := by exact_mod_cast hZ
    have hL : 2 * ((M2 - 2) * phiWeight m) = (M2 - 2) * (2 * phiWeight m) := by ring
    have hR : 2 * ((M2 - 2) * 4 + (phiWeight M2 - 4) * (m - 2)) = (M2 - 2) * 8 + (2 * phiWeight M2 - 8) * (m - 2) := by
      have hsub : 2 * (phiWeight M2 - 4) = 2 * phiWeight M2 - 8 := by omega
      calc 2 * ((M2 - 2) * 4 + (phiWeight M2 - 4) * (m - 2))
          = (M2 - 2) * 8 + (2 * (phiWeight M2 - 4)) * (m - 2) := by ring
        _ = (M2 - 2) * 8 + (2 * phiWeight M2 - 8) * (m - 2) := by rw [hsub]
    omega

private lemma q5_f2_affine_k2_smallM2_contra (r M : ℕ) (hr1 : 15 ≤ r) (hr2 : r ≤ 18)
    (hM1 : 2 ≤ M) (hM2 : M ≤ r) (hM2le : min M (r - M + 2) ≤ 2)
    (hD : M - 1 + epMin M ≤ 16 * (r + 18 - 33))
    (hphi : 2 * r * (r - 1) ≤ phiWeight M + 4 * (16 * (r + 18 - 33) - (M - 1))) : False := by
  have hM18 : M ≤ 18 := by omega
  interval_cases r <;> interval_cases M <;> simp [phiWeight, epMin] at hM2le hD hphi

private lemma q5_f2_affine_k2_largeM2_contra (r M : ℕ) (hr1 : 15 ≤ r) (hr2 : r ≤ 18)
    (hM1 : 2 ≤ M) (hM2 : M ≤ r) (hM2ge : 3 ≤ min M (r - M + 2))
    (hD : M - 1 + epMin M ≤ 16 * (r + 18 - 33))
    (hphi : (min M (r - M + 2) - 2) * (2 * r * (r - 1)) ≤
      (min M (r - M + 2) - 2) * (phiWeight M + 4 * epMin M) +
      (phiWeight (min M (r - M + 2)) - 4) * (16 * (r + 18 - 33) - (M - 1) - epMin M)) : False := by
  have hM18 : M ≤ 18 := by omega
  interval_cases r <;> interval_cases M <;> simp [phiWeight, epMin] at hM2ge hD hphi

private lemma ip_f2_kge4_arith_contra (K2 M : ℕ) (hK : 256 ≤ K2)
    (h1 : (M + 1) ^ 2 ≤ 12 * K2 + 5) (h2 : 4 * (K2 - 1) * (K2 - 2) ≤ (3 * M + 2) * (3 * K2)) : False := by
  have hZ1 : ((M + 1 : ℤ) ^ 2) ≤ 12 * (K2 : ℤ) + 5 := by exact_mod_cast h1
  have hZ2 : 4 * ((K2 : ℤ) - 1) * ((K2 : ℤ) - 2) ≤ 3 * (3 * (M : ℤ) + 2) * (K2 : ℤ) := by
    have h := Nat.cast_le (α := ℤ).mpr h2
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ K2),
      Nat.cast_sub (by omega : 2 ≤ K2)] at h
    push_cast at h ⊢; linarith
  have hK2Z : (256 : ℤ) ≤ (K2 : ℤ) := by exact_mod_cast hK
  have hlin : 4 * (K2 : ℤ) - 9 ≤ 9 * ((M : ℤ) + 1) := by nlinarith
  nlinarith

/-- **`[ADVANCE B1.4]` UNCONDITIONAL All-Affine Odd-`b` `𝔽₂` Lower Bound (`≥ 2^{2k} + 3` for ALL `k ≥ 2`):** -/
theorem ip_f2_odd_affine_cover_ge_2pow2k_add_3 {k : ℕ} (hk : 2 ≤ k) :
    ∀ {ι : Type*} (I : Finset ι)
      (z : ι → (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2))
      (W : ι → Submodule (ZMod 2) ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2))),
      (∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) (2 * k + 1) (z α + w) = 0) →
      (∀ p : (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2),
        hyperbolicQ (ZMod 2) (2 * k + 1) p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) →
      2 ^ (2 * k) + 3 ≤ I.card := by
  classical
  intro ι I z W hin hcov; let b := 2 * k + 1; let K2 := 2 ^ (2 * k); let n := I.card; let V := (Fin b → ZMod 2) × (Fin b → ZMod 2); have hcard : I.card = n := rfl
  change K2 + 3 ≤ n; by_contra hlt; push Not at hlt; let Ib : Finset ι := I.filter fun α => finrank (ZMod 2) (W α) = b; let r := Ib.card; let F0 : Finset V := Finset.univ.filter fun p => hyperbolicQ (ZMod 2) b p = 0
  have hF0_card : F0.card = K2 * (2 * K2 + 1) := by
    have h := hyperbolic_fiber0_card_general (K := ZMod 2) (b := b) (by omega)
    rw [ZMod.card, show b - 1 = 2 * k by omega, show 2 ^ b = 2 * K2 by rw [show b = 2 * k + 1 by rfl, pow_succ'],
      show 2 * K2 + 2 - 1 = 2 * K2 + 1 by omega] at h
    rw [← h]; refine congrArg Finset.card (Finset.ext fun p => ?_)
    simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and]
  let mb : V → ℕ := fun p => (Ib.filter fun α => p ∈ affineSheetSet (z α) (W α)).card; let Fcov : Finset V := F0.filter fun p => 1 ≤ mb p
  have huncov_le : (F0.filter fun p => mb p = 0).card ≤ (n - r) * K2 := by
    let Inotb := I.filter fun α => ¬ (finrank (ZMod 2) (W α) = b); have hpart : r + Inotb.card = n := by rw [← hcard]; exact card_filter_add_not I _
    have hsub : F0.filter (fun p => mb p = 0) ⊆
        Inotb.biUnion fun α => Finset.univ.filter fun p => p ∈ affineSheetSet (z α) (W α) := fun p hp => by
      have hp' := Finset.mem_filter.mp hp; obtain ⟨α, hαI, hpα⟩ := hcov p (Finset.mem_filter.mp hp'.1).2
      have hnotb : finrank (ZMod 2) (W α) ≠ b := fun hdb => by have : 1 ≤ mb p := Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hαI, hdb⟩, hpα⟩⟩; omega
      exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_filter.mpr ⟨hαI, hnotb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpα⟩⟩
    calc (F0.filter fun p => mb p = 0).card
        ≤ (Inotb.biUnion fun α => Finset.univ.filter fun p => p ∈ affineSheetSet (z α) (W α)).card := Finset.card_le_card hsub
      _ ≤ ∑ α ∈ Inotb, (Finset.univ.filter fun p => p ∈ affineSheetSet (z α) (W α)).card := Finset.card_biUnion_le
      _ ≤ ∑ _α ∈ Inotb, K2 := Finset.sum_le_sum fun α hα => by
          rw [card_affineSheet, ZMod.card]
          have hα' := Finset.mem_filter.mp hα
          have hle := (hyperbolic_const_sheet_totally_isotropic (z α) (W α) 0 (hin α hα'.1)).2
          have hne : finrank (ZMod 2) (W α) ≠ 2 * k + 1 := hα'.2
          exact Nat.pow_le_pow_right (by omega) (by omega)
      _ = (n - r) * K2 := by simp; omega
  have hsum_mb : ∑ p ∈ F0, mb p = r * (2 * K2) := by
    rw [sum_mult_eq]
    have heach : ∀ α ∈ Ib, (F0.filter fun p => p ∈ affineSheetSet (z α) (W α)).card = 2 * K2 := fun α hα => by
      have hα' := Finset.mem_filter.mp hα
      have heq : F0.filter (fun p => p ∈ affineSheetSet (z α) (W α)) =
          Finset.univ.filter (fun p => p ∈ affineSheetSet (z α) (W α)) := by
        ext p; simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun h => h.2, fun hp => ⟨by have := hin α hα'.1 (p - z α) hp; rwa [add_sub_cancel] at this, hp⟩⟩
      rw [heq, card_affineSheet, ZMod.card, hα'.2, show b = 2 * k + 1 by rfl, pow_succ']
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
  have hFcov_part : Fcov.card + (F0.filter fun p => mb p = 0).card = F0.card := by
    have h1 : Fcov = F0.filter fun p => ¬ (mb p = 0) := by ext p; simp only [Fcov, Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
    rw [h1, add_comm]; exact card_filter_add_not F0 _
  have hK2_ge16 : 16 ≤ K2 := (by norm_num : 16 = 2 ^ (2 * 2)) ▸ Nat.pow_le_pow_right (by omega) (by omega); have hr_le_n : r ≤ n := by rw [← hcard]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hsum_Fcov : ∑ p ∈ Fcov, mb p = r * (2 * K2) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not F0 (fun p => 1 ≤ mb p) mb).symm; have hzero : ∑ p ∈ F0.filter (fun p => ¬ (1 ≤ mb p)), mb p = 0 := Finset.sum_eq_zero fun p hp => by have := (Finset.mem_filter.mp hp).2; omega
    change ∑ p ∈ F0, mb p = ∑ p ∈ Fcov, mb p + _ at hsplit; omega
  have h21_le : 2 * K2 + 1 ≤ r + n := by
    have h1 : Fcov.card ≤ r * (2 * K2) := by rw [← hsum_Fcov, show Fcov.card = ∑ _p ∈ Fcov, 1 by simp]; exact Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
    have h2 : K2 * (2 * K2 + 1) ≤ r * (2 * K2) + (n - r) * K2 := by omega
    have h3 : (2 * K2 + 1) * K2 ≤ (r + n) * K2 := by
      have h2Z : ((K2 * (2 * K2 + 1) : ℕ) : ℤ) ≤ ((r * (2 * K2) + (n - r) * K2 : ℕ) : ℤ) := by exact_mod_cast h2
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr_le_n] at h2Z; have hZ : (((2 * K2 + 1) * K2 : ℕ) : ℤ) ≤ (((r + n) * K2 : ℕ) : ℤ) := by push_cast at h2Z ⊢; nlinarith
      exact_mod_cast hZ
    exact Nat.le_of_mul_le_mul_right h3 (by omega)
  have hr_ge : K2 - 1 ≤ r := by omega
  let D := ∑ p ∈ Fcov, (mb p - 1)
  have hD_le : D ≤ K2 * (r + n - (2 * K2 + 1)) := by
    have hadd : D + Fcov.card = r * (2 * K2) := by rw [← hsum_Fcov, show Fcov.card = ∑ _p ∈ Fcov, 1 by simp, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (Finset.mem_filter.mp hp).2
    have hZ : ((D : ℕ) : ℤ) ≤ ((K2 * (r + n - (2 * K2 + 1)) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub h21_le]; have h1Z : (D : ℤ) + (Fcov.card : ℤ) = (r : ℤ) * (2 * (K2 : ℤ)) := by exact_mod_cast hadd
      have h2Z : (Fcov.card : ℤ) + ((F0.filter fun p => mb p = 0).card : ℤ) = (K2 : ℤ) * (2 * (K2 : ℤ) + 1) := by
        exact_mod_cast (hF0_card ▸ hFcov_part)
      have h3Z : ((F0.filter fun p => mb p = 0).card : ℤ) ≤ ((n : ℤ) - (r : ℤ)) * (K2 : ℤ) := by have := Nat.cast_le (α := ℤ).mpr huncov_le; rwa [Nat.cast_mul, Nat.cast_sub hr_le_n] at this
      push_cast; nlinarith
    exact_mod_cast hZ
  -- Global `φ(m_b(p))` double counting: `2 * r * (r - 1) ≤ ∑_{p ∈ Fcov} phiWeight (mb p)`!
  have hphi_lb : 2 * r * (r - 1) ≤ ∑ p ∈ Fcov, phiWeight (mb p) := by
    let wt : ι → ι → ℕ := fun α β => if finrank (ZMod 2) ↥(W α ⊓ W β) % 2 = 1 then 1 else 2
    have hpair_ge2 : ∀ α ∈ Ib, ∀ β ∈ Ib.erase α,
        2 ≤ wt α β * (Fcov.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)).card := fun α hα β hβ => by
      have hα' := Finset.mem_filter.mp hα; have hβ' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hβ)
      obtain ⟨p₀, hp₀α, hp₀β⟩ := hyperbolic_dim_b_sheets_nonempty_inter_general (z α) (z β) (W α) (W β)
        hα'.2 hβ'.2 (hin α hα'.1) (hin β hβ'.1)
      have hinter_card : (Fcov.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)).card =
          2 ^ finrank (ZMod 2) ↥(W α ⊓ W β) := by
        have hbij : (Fcov.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)) =
            Finset.univ.image (fun w : ↥(W α ⊓ W β) => p₀ + w.1) := by
          ext p; simp only [Fcov, F0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]; constructor
          · rintro ⟨_, hpα, hpβ⟩
            refine ⟨⟨p - p₀, ?_, ?_⟩, add_sub_cancel p₀ p⟩
            · rw [show p - p₀ = (p - z α) - (p₀ - z α) by abel]; exact (W α).sub_mem hpα hp₀α
            · rw [show p - p₀ = (p - z β) - (p₀ - z β) by abel]; exact (W β).sub_mem hpβ hp₀β
          · rintro ⟨w, rfl⟩
            have hpα : p₀ + w.1 ∈ affineSheetSet (z α) (W α) := by change (p₀ + w.1) - z α ∈ W α; rw [show (p₀ + w.1) - z α = (p₀ - z α) + w.1 by abel]; exact (W α).add_mem hp₀α w.2.1
            have hpβ : p₀ + w.1 ∈ affineSheetSet (z β) (W β) := by change (p₀ + w.1) - z β ∈ W β; rw [show (p₀ + w.1) - z β = (p₀ - z β) + w.1 by abel]; exact (W β).add_mem hp₀β w.2.2
            have hQ0 : hyperbolicQ (ZMod 2) b (p₀ + w.1) = 0 := by have h := hin α hα'.1 _ hpα; rwa [add_sub_cancel] at h
            exact ⟨⟨hQ0, Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, hpα⟩⟩⟩, hpα, hpβ⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a c h => Subtype.ext (add_left_cancel h)),
          Finset.card_univ, Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(W α ⊓ W β)), ZMod.card]
      rw [hinter_card]; dsimp only [wt]; split_ifs with hodd
      · have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ finrank (ZMod 2) ↥(W α ⊓ W β)); omega
      · have := Nat.one_le_pow (finrank (ZMod 2) ↥(W α ⊓ W β)) 2 (by omega); omega
    have hpt_le : ∀ p ∈ Fcov,
        (∑ α ∈ Ib.filter (fun α => p ∈ affineSheetSet (z α) (W α)),
         ∑ β ∈ (Ib.filter (fun α => p ∈ affineSheetSet (z α) (W α))).erase α, wt α β) ≤ phiWeight (mb p) := fun p hp => by
      let Ip := Ib.filter fun α => p ∈ affineSheetSet (z α) (W α); obtain ⟨α₀, hα₀⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hp).2
      have hQ_p : ∀ α ∈ Ip, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (p + w) = 0 := fun α hα w hw => by
        have hα' := Finset.mem_filter.mp hα; have h1 : (p + w) - z α ∈ W α := by rw [show (p + w) - z α = (p - z α) + w by abel]; exact (W α).add_mem hα'.2 hw
        have h2 := hin α (Finset.mem_filter.mp hα'.1).1 _ h1; rwa [add_sub_cancel] at h2
      obtain ⟨fam, hfam⟩ := exists_shift_parity_f2 p (W α₀) (Finset.mem_filter.mp (Finset.mem_filter.mp hα₀).1).2 (hQ_p α₀ hα₀)
      let Gp := Ip.filter fun α => fam (W α) = 0; let Lp := Ip.filter fun α => ¬ (fam (W α) = 0); have hGLp : Gp.card + Lp.card = mb p := card_filter_add_not Ip _
      have hwt_fam : ∀ α ∈ Ip, ∀ β ∈ Ip.erase α, wt α β = if fam (W α) = fam (W β) then 1 else 2 := fun α hα β hβ => by
        have hβp := Finset.mem_of_mem_erase hβ
        have ⟨hpar, hl1, hl2⟩ := hfam (W α) (W β)
          (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hβp).1).2
          (hQ_p α hα) (hQ_p β hβp)
        dsimp only [wt, b] at hpar ⊢
        by_cases hfe : fam (W α) = fam (W β)
        · have h1 : finrank (ZMod 2) ↥(W α ⊓ W β) % 2 = 1 := by omega
          simp only [hfe, h1, ↓reduceIte]
        · have h0 : finrank (ZMod 2) ↥(W α ⊓ W β) % 2 ≠ 1 := by omega
          simp only [hfe, h0, ↓reduceIte]
      have hdisj : Disjoint Gp Lp := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1; have hun : Gp ∪ Lp = Ip := by ext α; simp only [Gp, Lp, Finset.mem_union, Finset.mem_filter]; tauto
      have hhalf : ∀ (A B : Finset ι), Disjoint A B → A ∪ B = Ip →
          (∀ α ∈ A, ∀ β ∈ A, fam (W α) = fam (W β)) → (∀ α ∈ A, ∀ β ∈ B, fam (W α) ≠ fam (W β)) →
          ∑ α ∈ A, ∑ β ∈ Ip.erase α, wt α β = A.card * (A.card - 1) + 2 * A.card * B.card := fun A B hAB hABu hAA hABne => by
        have ha : ∀ α ∈ A, ∑ β ∈ Ip.erase α, wt α β = (A.card - 1) + 2 * B.card := fun α hα => by
          have hαIp : α ∈ Ip := hABu ▸ Finset.mem_union_left B hα
          have h_er : Ip.erase α = A.erase α ∪ B := by
            rw [← hABu]; ext β; simp only [Finset.mem_erase, Finset.mem_union]
            exact ⟨fun ⟨hne, h⟩ => h.elim (fun h1 => Or.inl ⟨hne, h1⟩) Or.inr,
              fun h => h.elim (fun ⟨hne, h1⟩ => ⟨hne, Or.inl h1⟩)
                (fun h2 => ⟨fun hEq => Finset.disjoint_left.mp hAB hα (hEq ▸ h2), Or.inr h2⟩)⟩
          rw [h_er, Finset.sum_union (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hAB)]
          have h1 : ∑ β ∈ A.erase α, wt α β = A.card - 1 := by
            have hconst : ∀ β ∈ A.erase α, wt α β = 1 := fun β hβ => by
              rw [hwt_fam α hαIp β (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hβ, hABu ▸ Finset.mem_union_left B (Finset.mem_of_mem_erase hβ)⟩)]; simp [hAA α hα β (Finset.mem_of_mem_erase hβ)]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hα]
          have h2 : ∑ β ∈ B, wt α β = 2 * B.card := by
            have hconst : ∀ β ∈ B, wt α β = 2 := fun β hβ => by rw [hwt_fam α hαIp β (Finset.mem_erase.mpr ⟨fun hEq => Finset.disjoint_left.mp hAB hα (hEq ▸ hβ), hABu ▸ Finset.mem_union_right A hβ⟩)]; simp [hABne α hα β hβ]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
          rw [h1, h2]
        rw [Finset.sum_congr rfl ha, Finset.sum_const, smul_eq_mul]; ring
      have hfam_lt2 : ∀ α ∈ Ip, fam (W α) < 2 := fun α hα =>
        (hfam (W α) (W α) (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2 (hQ_p α hα) (hQ_p α hα)).2.1
      have hsum_val : ∑ α ∈ Ip, ∑ β ∈ Ip.erase α, wt α β =
          Gp.card * (Gp.card - 1) + Lp.card * (Lp.card - 1) + 4 * Gp.card * Lp.card := by
        rw [← hun, Finset.sum_union hdisj, hun]
        have h1 := hhalf Gp Lp hdisj hun
          (fun α hα β hβ => (Finset.mem_filter.mp hα).2.trans (Finset.mem_filter.mp hβ).2.symm)
          (fun α hα β hβ => by have := (Finset.mem_filter.mp hα).2; have := (Finset.mem_filter.mp hβ).2; omega)
        have h2 := hhalf Lp Gp hdisj.symm (by rw [Finset.union_comm, hun])
          (fun α hα β hβ => by
            have := (Finset.mem_filter.mp hα).2; have := (Finset.mem_filter.mp hβ).2
            have := hfam_lt2 α (Finset.mem_filter.mp hα).1; have := hfam_lt2 β (Finset.mem_filter.mp hβ).1; omega)
          (fun α hα β hβ => by have := (Finset.mem_filter.mp hα).2; have := (Finset.mem_filter.mp hβ).2; omega)
        rw [h1, h2]; ring
      rw [hsum_val, ← hGLp]; exact phiWeight_ge_same_opp Gp.card Lp.card
    have hdc : ∑ p ∈ Fcov,
        (∑ α ∈ Ib.filter (fun α => p ∈ affineSheetSet (z α) (W α)),
         ∑ β ∈ (Ib.filter (fun α => p ∈ affineSheetSet (z α) (W α))).erase α, wt α β) =
        ∑ α ∈ Ib, ∑ β ∈ Ib.erase α,
          wt α β * (Fcov.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)).card := by
      have hrew : ∀ p ∈ Fcov,
          (∑ α ∈ Ib.filter (fun α => p ∈ affineSheetSet (z α) (W α)),
           ∑ β ∈ (Ib.filter (fun α => p ∈ affineSheetSet (z α) (W α))).erase α, wt α β) =
          ∑ α ∈ Ib, ∑ β ∈ Ib.erase α,
            if p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β) then wt α β else 0 := fun p _ => by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun α _ => ?_
        by_cases hα : p ∈ affineSheetSet (z α) (W α)
        · simp only [hα, ↓reduceIte, true_and]; rw [← Finset.sum_filter]; congr 1; ext β; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
        · simp [hα]
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    calc 2 * r * (r - 1) = ∑ α ∈ Ib, ∑ _β ∈ Ib.erase α, 2 := by
          rw [Finset.sum_congr rfl fun α hα => by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hα]]
          simp [r]; ring
      _ ≤ ∑ α ∈ Ib, ∑ β ∈ Ib.erase α,
            wt α β * (Fcov.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)).card :=
          Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ => hpair_ge2 α hα β hβ
      _ = ∑ p ∈ Fcov, _ := hdc.symm
      _ ≤ ∑ p ∈ Fcov, phiWeight (mb p) := Finset.sum_le_sum hpt_le
  -- Pick max-multiplicity point `p₀ ∈ Fcov` (`M := mb p₀ ≥ 2`) and construct `epMin M` distinct extra points!
  have hFcov_ne : Fcov.Nonempty := by
    have hpos : 0 < ∑ p ∈ Fcov, mb p := by rw [hsum_Fcov]; exact Nat.mul_pos (by omega) (by omega)
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h] at hpos; simp at hpos
  obtain ⟨p₀, hp₀F, hp₀max⟩ := Finset.exists_max_image Fcov mb hFcov_ne; let M := mb p₀; have hM_le_r : M ≤ r := Finset.card_le_card (Finset.filter_subset _ _)
  have hM_ge2 : 2 ≤ M := by
    by_contra hlt2; push Not at hlt2; have hall1 : ∀ p ∈ Fcov, phiWeight (mb p) = 0 := fun p hp => by have := (Finset.mem_filter.mp hp).2; have := hp₀max p hp; rw [show mb p = 1 by omega]; decide
    rw [Finset.sum_eq_zero hall1] at hphi_lb; have : 2 * 2 * 1 ≤ 2 * r * (r - 1) := Nat.mul_le_mul (by omega) (by omega); omega
  have hc_le2 : ∀ v : V, v ≠ 0 → (Ib.filter fun α => v ∈ W α).card ≤ 2 := fun v hv0 => by
    have h := hyperbolic_f2_dir_mult_le (b := b) (by omega) I z W hin hcov v hv0; have hfilt : (Ib.filter fun α => v ∈ W α) = I.filter fun α => finrank (ZMod 2) (W α) = b ∧ v ∈ W α := by ext α; simp only [Ib, Finset.mem_filter]; tauto
    rw [show b - 1 = 2 * k by omega, ← hfilt, hcard] at h; omega
  have hmb_q_le : ∀ q ∈ Fcov, q ≠ p₀ → mb q ≤ r - M + 2 := fun q _ hqne => by
    let Ip0 := Ib.filter fun α => p₀ ∈ affineSheetSet (z α) (W α); let Iq := Ib.filter fun α => q ∈ affineSheetSet (z α) (W α)
    have hinter : (Iq ∩ Ip0).card ≤ 2 := by
      have hsub : Iq ∩ Ip0 ⊆ Ib.filter fun α => q - p₀ ∈ W α := fun α hα => by
        rcases Finset.mem_inter.mp hα with ⟨h1, h2⟩; refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, ?_⟩
        rw [show q - p₀ = (q - z α) - (p₀ - z α) by abel]; exact (W α).sub_mem (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      exact (Finset.card_le_card hsub).trans (hc_le2 (q - p₀) (sub_ne_zero.mpr hqne))
    have hunion : (Iq ∪ Ip0).card ≤ r := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hcard_u := Finset.card_union_add_card_inter Iq Ip0; have hIp0 : Ip0.card = M := rfl; change Iq.card ≤ r - M + 2; omega
  have hex_Sep : ∃ Sep : Finset V, Sep ⊆ Fcov.erase p₀ ∧ epMin M ≤ Sep.card ∧ ∀ q ∈ Sep, 2 ≤ mb q := by
    let Ip0 := Ib.filter fun α => p₀ ∈ affineSheetSet (z α) (W α); have hIp0_eq : Ip0.card = M := rfl; obtain ⟨α₀, hα₀⟩ := Finset.card_pos.mp (show 0 < Ip0.card by omega)
    have hQ_p0 : ∀ α ∈ Ip0, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (p₀ + w) = 0 := fun α hα w hw => by
      have hα' := Finset.mem_filter.mp hα; have h1 : (p₀ + w) - z α ∈ W α := by rw [show (p₀ + w) - z α = (p₀ - z α) + w by abel]; exact (W α).add_mem hα'.2 hw
      have h2 := hin α (Finset.mem_filter.mp hα'.1).1 _ h1; rwa [add_sub_cancel] at h2
    obtain ⟨fam, hfam⟩ := exists_shift_parity_f2 p₀ (W α₀)
      (Finset.mem_filter.mp (Finset.mem_filter.mp hα₀).1).2 (hQ_p0 α₀ hα₀)
    let G0 := Ip0.filter fun α => fam (W α) = 0; let L0 := Ip0.filter fun α => ¬ (fam (W α) = 0); have hGL0 : G0.card + L0.card = M := card_filter_add_not Ip0 _
    let P_unord : Finset (Finset ι) :=
      ((G0 ×ˢ G0).filter fun x => x.1 ≠ x.2 ∧ True).image (fun x => ({x.1, x.2} : Finset ι)) ∪
      ((L0 ×ˢ L0).filter fun x => x.1 ≠ x.2 ∧ True).image (fun x => ({x.1, x.2} : Finset ι))
    have hP_card : epMin M ≤ P_unord.card := by
      have hpair_img : ∀ S : Finset ι,
          (((S ×ˢ S).filter fun x => x.1 ≠ x.2 ∧ True).image (fun x => ({x.1, x.2} : Finset ι))).card =
          S.card * (S.card - 1) / 2 := fun S => by
        have h := card_sym_pair_even S (fun _ _ => True) (fun _ _ _ => trivial)
        have hsum : ∑ a ∈ S, ((S.erase a).filter fun _ => True).card = S.card * (S.card - 1) := by
          rw [Finset.sum_congr rfl fun a ha => by rw [Finset.filter_true, Finset.card_erase_of_mem ha],
            Finset.sum_const, smul_eq_mul]
        omega
      have hdisj : Disjoint (((G0 ×ˢ G0).filter fun x => x.1 ≠ x.2 ∧ True).image (fun x => ({x.1, x.2} : Finset ι)))
          (((L0 ×ˢ L0).filter fun x => x.1 ≠ x.2 ∧ True).image (fun x => ({x.1, x.2} : Finset ι))) := by
        rw [Finset.disjoint_left]; intro s h1 h2; rcases Finset.mem_image.mp h1 with ⟨⟨a, c⟩, hac, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨⟨u, v⟩, huv, hEq⟩
        have haG := (Finset.mem_product.mp (Finset.mem_filter.mp hac).1).1; have ha_in : a ∈ ({u, v} : Finset ι) := hEq ▸ Finset.mem_insert_self a {c}; rcases Finset.mem_insert.mp ha_in with rfl | ha'
        · exact (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).1).2 (Finset.mem_filter.mp haG).2
        · rw [Finset.mem_singleton.mp ha'] at haG; exact (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).2).2 (Finset.mem_filter.mp haG).2
      rw [Finset.card_union_of_disjoint hdisj, hpair_img G0, hpair_img L0, ← hGL0]; exact epMin_le_same_pairs G0.card L0.card
    have hcard2_sub : ∀ s ∈ P_unord, s.card = 2 ∧ s ⊆ Ip0 := fun s hs => by
      rcases Finset.mem_union.mp hs with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨⟨α, β⟩, h, rfl⟩; have h' := Finset.mem_filter.mp h
        exact ⟨Finset.card_pair h'.2.1, fun γ hγ => by
          rcases Finset.mem_insert.mp hγ with rfl | hγ'
          · exact (Finset.mem_filter.mp (Finset.mem_product.mp h'.1).1).1
          · rw [Finset.mem_singleton.mp hγ']; exact (Finset.mem_filter.mp (Finset.mem_product.mp h'.1).2).1⟩
      · rcases Finset.mem_image.mp h2 with ⟨⟨α, β⟩, h, rfl⟩; have h' := Finset.mem_filter.mp h
        exact ⟨Finset.card_pair h'.2.1, fun γ hγ => by
          rcases Finset.mem_insert.mp hγ with rfl | hγ'
          · exact (Finset.mem_filter.mp (Finset.mem_product.mp h'.1).1).1
          · rw [Finset.mem_singleton.mp hγ']; exact (Finset.mem_filter.mp (Finset.mem_product.mp h'.1).2).1⟩
    have hpick_q : ∀ s : Finset ι, ∃ q : V, s ∈ P_unord → q ∈ Fcov.erase p₀ ∧ ∀ α ∈ s, q ∈ affineSheetSet (z α) (W α) := fun s => by
      by_cases hs : s ∈ P_unord
      · have hex_pair : ∃ α ∈ Ip0, ∃ β ∈ Ip0, fam (W α) = fam (W β) ∧ s = {α, β} := by
          rcases Finset.mem_union.mp hs with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨⟨α, β⟩, h, rfl⟩; have h' := Finset.mem_product.mp (Finset.mem_filter.mp h).1
            exact ⟨α, (Finset.mem_filter.mp h'.1).1, β, (Finset.mem_filter.mp h'.2).1,
              (Finset.mem_filter.mp h'.1).2.trans (Finset.mem_filter.mp h'.2).2.symm, rfl⟩
          · rcases Finset.mem_image.mp h2 with ⟨⟨α, β⟩, h, rfl⟩; have h' := Finset.mem_product.mp (Finset.mem_filter.mp h).1; have hα := Finset.mem_filter.mp h'.1; have hβ := Finset.mem_filter.mp h'.2; dsimp only at hα hβ
            have ⟨_, hl1, hl2⟩ := hfam (W α) (W β) (Finset.mem_filter.mp (Finset.mem_filter.mp hα.1).1).2
              (Finset.mem_filter.mp (Finset.mem_filter.mp hβ.1).1).2 (hQ_p0 α hα.1) (hQ_p0 β hβ.1)
            exact ⟨α, hα.1, β, hβ.1, by omega, rfl⟩
        obtain ⟨α, hα, β, hβ, hfeq, rfl⟩ := hex_pair
        have ⟨hpar, _, _⟩ := hfam (W α) (W β) (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hβ).1).2 (hQ_p0 α hα) (hQ_p0 β hβ)
        dsimp only [b] at hpar; have hpos : 0 < finrank (ZMod 2) ↥(W α ⊓ W β) := by omega
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W α ⊓ W β)
          (fun hbot => by rw [hbot, finrank_bot] at hpos; omega)
        let q : V := p₀ + v; have hqne : q ≠ p₀ := fun h => hv0 (by simpa [q] using h)
        have hqα : q ∈ affineSheetSet (z α) (W α) := by change (p₀ + v) - z α ∈ W α; rw [show (p₀ + v) - z α = (p₀ - z α) + v by abel]; exact (W α).add_mem (Finset.mem_filter.mp hα).2 hv.1
        have hqβ : q ∈ affineSheetSet (z β) (W β) := by change (p₀ + v) - z β ∈ W β; rw [show (p₀ + v) - z β = (p₀ - z β) + v by abel]; exact (W β).add_mem (Finset.mem_filter.mp hβ).2 hv.2
        have hqFcov : q ∈ Fcov := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ_p0 α hα v hv.1⟩,
          Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hα).1, hqα⟩⟩⟩
        exact ⟨q, fun _ => ⟨Finset.mem_erase.mpr ⟨hqne, hqFcov⟩, fun γ hγ => by
          rcases Finset.mem_insert.mp hγ with rfl | hγ'; · exact hqα
          · rw [Finset.mem_singleton.mp hγ']; exact hqβ⟩⟩
      · exact ⟨0, fun h => absurd h hs⟩
    choose qOf hqOf using hpick_q
    have hinj : Set.InjOn qOf (P_unord : Set (Finset ι)) := fun s₁ hs₁ s₂ hs₂ hEq => by
      have hq1 := hqOf s₁ hs₁; have hq2 := hqOf s₂ hs₂
      have hsub : s₁ ∪ s₂ ⊆ Ib.filter fun α => qOf s₁ - p₀ ∈ W α := fun α hα => by
        rcases Finset.mem_union.mp hα with h1 | h2
        · have hαp0 := (hcard2_sub s₁ hs₁).2 h1; refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hαp0).1, ?_⟩
          rw [show qOf s₁ - p₀ = (qOf s₁ - z α) - (p₀ - z α) by abel]; exact (W α).sub_mem (hq1.2 α h1) (Finset.mem_filter.mp hαp0).2
        · have hαp0 := (hcard2_sub s₂ hs₂).2 h2; refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hαp0).1, ?_⟩
          rw [hEq, show qOf s₂ - p₀ = (qOf s₂ - z α) - (p₀ - z α) by abel]; exact (W α).sub_mem (hq2.2 α h2) (Finset.mem_filter.mp hαp0).2
      have hun_le2 := (Finset.card_le_card hsub).trans (hc_le2 _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hq1.1)))
      exact (Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [(hcard2_sub s₁ hs₁).1]; exact hun_le2)).trans
        (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [(hcard2_sub s₂ hs₂).1]; exact hun_le2)).symm
    refine ⟨P_unord.image qOf, fun q hq => by rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩; exact (hqOf s hs).1,
      by rw [Finset.card_image_of_injOn hinj]; exact hP_card, fun q hq => by
        rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩
        have hsub : s ⊆ Ib.filter fun α => qOf s ∈ affineSheetSet (z α) (W α) := fun α hα =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ((hcard2_sub s hs).2 hα)).1, (hqOf s hs).2 α hα⟩
        calc 2 = s.card := (hcard2_sub s hs).1.symm
          _ ≤ mb (qOf s) := Finset.card_le_card hsub⟩
  obtain ⟨Sep, hSep_sub, hSep_card, hSep_ge2⟩ := hex_Sep
  have hD_ge_ep : (M - 1) + epMin M ≤ D := by
    have hsplit : D = (M - 1) + ∑ p ∈ Fcov.erase p₀, (mb p - 1) := (Finset.add_sum_erase Fcov (fun p => mb p - 1) hp₀F).symm
    have hsep_le : epMin M ≤ ∑ p ∈ Fcov.erase p₀, (mb p - 1) :=
      hSep_card.trans (by
        calc Sep.card = ∑ _p ∈ Sep, 1 := by simp
          _ ≤ ∑ p ∈ Sep, (mb p - 1) := Finset.sum_le_sum fun p hp => by have := hSep_ge2 p hp; omega
          _ ≤ _ := Finset.sum_le_sum_of_subset hSep_sub)
    omega
  by_cases hk2 : k = 2
  · have hK2_16 : K2 = 16 := by simp [K2, hk2]
    have hD_le16 : D ≤ 16 * (r + 18 - 33) := hD_le.trans (by rw [hK2_16]; exact Nat.mul_le_mul_left 16 (by omega)); let M2 := min M (r - M + 2); let R := D - (M - 1)
    have hsum_er_ex : ∑ p ∈ Fcov.erase p₀, (mb p - 1) = R := by have hsplit := (Finset.add_sum_erase Fcov (fun p => mb p - 1) hp₀F).symm; change D = M - 1 + _ at hsplit; omega
    have hM2_ge : ∀ p ∈ Fcov.erase p₀, mb p ≤ M2 := fun p hp =>
      le_min (hp₀max p (Finset.mem_of_mem_erase hp)) (hmb_q_le p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp))
    have hsplit_phi := (Finset.add_sum_erase Fcov (fun p => phiWeight (mb p)) hp₀F).symm; rw [hsplit_phi] at hphi_lb
    by_cases hM2_le2 : M2 ≤ 2
    · have hub_er : ∑ p ∈ Fcov.erase p₀, phiWeight (mb p) ≤ 4 * R := by
        rw [← hsum_er_ex, Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
        have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2; have := hM2_ge p hp; have hle2 : mb p ≤ 2 := by omega
        interval_cases hmp : mb p <;> decide
      have hcontra : 2 * r * (r - 1) ≤ phiWeight M + 4 * (16 * (r + 18 - 33) - (M - 1)) := by change 2 * r * (r - 1) ≤ phiWeight M + _ at hphi_lb; dsimp only [R] at hub_er; omega
      exact q5_f2_affine_k2_smallM2_contra r M (by omega) (by omega) hM_ge2 hM_le_r hM2_le2 (by omega) hcontra
    · have hM2_ge3 : 3 ≤ M2 := by omega
      have hslope4 : (M2 - 2) * 4 ≤ phiWeight M2 - 4 := by
        have : M2 ≤ 18 := by omega
        interval_cases hM2 : M2 <;> decide
      have hub_er : (M2 - 2) * ∑ p ∈ Fcov.erase p₀, phiWeight (mb p) ≤
          (M2 - 2) * (4 * epMin M) + (phiWeight M2 - 4) * (R - epMin M) := by
        have hpart_phi := (Finset.sum_sdiff hSep_sub (f := fun p => phiWeight (mb p))).symm; have hpart_ex := (Finset.sum_sdiff hSep_sub (f := fun p => mb p - 1)).symm
        have hS_bd : (M2 - 2) * ∑ p ∈ Sep, phiWeight (mb p) ≤
            (M2 - 2) * (4 * Sep.card) + (phiWeight M2 - 4) * ∑ p ∈ Sep, (mb p - 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          calc ∑ p ∈ Sep, (M2 - 2) * phiWeight (mb p)
              ≤ ∑ p ∈ Sep, ((M2 - 2) * 4 + (phiWeight M2 - 4) * (mb p - 2)) := Finset.sum_le_sum fun p hp => by
                  have hge2 := hSep_ge2 p hp
                  simpa [hge2] using phiWeight_convex_slope (mb p) M2 (by omega) (hM2_ge p (hSep_sub hp)) hM2_ge3
            _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]; ring
        have hR_bd : (M2 - 2) * ∑ p ∈ (Fcov.erase p₀) \ Sep, phiWeight (mb p) ≤
            (phiWeight M2 - 4) * ∑ p ∈ (Fcov.erase p₀) \ Sep, (mb p - 1) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
          have hp_er := (Finset.mem_sdiff.mp hp).1
          have hc := phiWeight_convex_slope (mb p) M2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp_er)).2
            (hM2_ge p hp_er) hM2_ge3
          by_cases hm2 : 2 ≤ mb p
          · simp only [hm2, ↓reduceIte] at hc; have h1 : (phiWeight M2 - 4) * (mb p - 1) = (phiWeight M2 - 4) + (phiWeight M2 - 4) * (mb p - 2) := by rw [show mb p - 1 = 1 + (mb p - 2) by omega, mul_add, mul_one]
            omega
          · simpa [hm2] using hc
        have hsum_sub2 : ∑ p ∈ Sep, (mb p - 2) + Sep.card = ∑ p ∈ Sep, (mb p - 1) := by rw [show Sep.card = ∑ _p ∈ Sep, 1 by simp, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p hp => by have := hSep_ge2 p hp; omega
        have hcomb : (M2 - 2) * ∑ p ∈ Fcov.erase p₀, phiWeight (mb p) ≤
            (M2 - 2) * (4 * Sep.card) + (phiWeight M2 - 4) * (R - Sep.card) := by
          rw [hpart_phi, mul_add, add_comm ((M2 - 2) * ∑ x ∈ Fcov.erase p₀ \ Sep, phiWeight (mb x))]; have hrem : ∑ p ∈ Sep, (mb p - 2) + ∑ p ∈ (Fcov.erase p₀) \ Sep, (mb p - 1) = R - Sep.card := by omega
          have h1 := Nat.add_le_add hS_bd hR_bd; rw [add_assoc, ← mul_add (phiWeight M2 - 4), hrem] at h1; exact h1
        have hmono : (M2 - 2) * (4 * Sep.card) + (phiWeight M2 - 4) * (R - Sep.card) ≤
            (M2 - 2) * (4 * epMin M) + (phiWeight M2 - 4) * (R - epMin M) := by
          have hSep_le_R : Sep.card ≤ R := by omega
          have h1 : (M2 - 2) * (4 * (Sep.card - epMin M)) ≤ (phiWeight M2 - 4) * (Sep.card - epMin M) := by have := Nat.mul_le_mul_right (Sep.card - epMin M) hslope4; linarith
          have h2 : (M2 - 2) * (4 * Sep.card) = (M2 - 2) * (4 * epMin M) + (M2 - 2) * (4 * (Sep.card - epMin M)) := by
            have hs : Sep.card = epMin M + (Sep.card - epMin M) := by omega
            calc (M2 - 2) * (4 * Sep.card) = (M2 - 2) * (4 * (epMin M + (Sep.card - epMin M))) := by rw [← hs]
              _ = (M2 - 2) * (4 * epMin M) + (M2 - 2) * (4 * (Sep.card - epMin M)) := by ring
          have h3 : (phiWeight M2 - 4) * (R - epMin M) =
              (phiWeight M2 - 4) * (R - Sep.card) + (phiWeight M2 - 4) * (Sep.card - epMin M) := by
            rw [show R - epMin M = (R - Sep.card) + (Sep.card - epMin M) by omega, mul_add]
          omega
        exact hcomb.trans hmono
      have hcontra' : (M2 - 2) * (2 * r * (r - 1)) ≤
          (M2 - 2) * (phiWeight M + 4 * epMin M) + (phiWeight M2 - 4) * (16 * (r + 18 - 33) - (M - 1) - epMin M) := by
        have hmul := Nat.mul_le_mul_left (M2 - 2) hphi_lb; rw [mul_add] at hmul; have h1 := hmul.trans (Nat.add_le_add_left hub_er _)
        have h2 : (phiWeight M2 - 4) * (R - epMin M) ≤
            (phiWeight M2 - 4) * (16 * (r + 18 - 33) - (M - 1) - epMin M) := Nat.mul_le_mul_left _ (by omega)
        linarith
      exact q5_f2_affine_k2_largeM2_contra r M (by omega) (by omega) hM_ge2 hM_le_r hM2_ge3 (by omega) hcontra'
  · have hD_le3 : D ≤ 3 * K2 := hD_le.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right K2 (by omega)); have hM_sq : (M + 1) ^ 2 ≤ 12 * K2 + 5 := by have := epMin_sq_bound M hM_ge2; omega
    have hub_sum : 2 * ∑ p ∈ Fcov, phiWeight (mb p) ≤ (3 * M + 2) * D := by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun p hp => phiWeight_two_mul_le (mb p) M (Finset.mem_filter.mp hp).2 (hp₀max p hp) hM_ge2
    have hcontra : 4 * (K2 - 1) * (K2 - 2) ≤ (3 * M + 2) * (3 * K2) := by
      have h1 : (K2 - 1) * (K2 - 2) ≤ r * (r - 1) := Nat.mul_le_mul hr_ge (by omega); have h2 : (3 * M + 2) * D ≤ (3 * M + 2) * (3 * K2) := Nat.mul_le_mul_left _ hD_le3
      have h3 : 4 * (K2 - 1) * (K2 - 2) ≤ 2 * (2 * r * (r - 1)) := by
        calc 4 * (K2 - 1) * (K2 - 2) = 2 * (2 * ((K2 - 1) * (K2 - 2))) := by ring
          _ ≤ 2 * (2 * (r * (r - 1))) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 h1)
          _ = 2 * (2 * r * (r - 1)) := by ring
      omega
    by_cases hk3 : k = 3
    · have hK2_64 : K2 = 64 := by simp [K2, hk3]
      rw [hK2_64] at hM_sq hcontra; have hM_le26 : M ≤ 26 := by by_contra hgt; have h1 : 28 * 28 ≤ (M + 1) * (M + 1) := Nat.mul_le_mul (by omega) (by omega); rw [sq] at hM_sq; omega
      omega
    · have hK2_256 : 256 ≤ K2 := (by norm_num : 256 = 2 ^ (2 * 4)) ▸ Nat.pow_le_pow_right (by omega) (by omega); exact ip_f2_kge4_arith_contra K2 M hK2_256 hM_sq hcontra

/-- **`[ADVANCE B1.5]` Upgraded `Q_5⁻¹(0)` All-Affine Bracket (`[19, 20]`, Beating Track 20's `18`):** -/
theorem ip_f2_b5_affine_cover_bracket_19_20 :
    (∀ {ι : Type*} (I : Finset ι)
      (z : ι → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))
      (W : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 5 (z α + w) = 0) →
      (∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2),
        hyperbolicQ (ZMod 2) 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) →
      19 ≤ I.card) ∧
    (∃ (W : Fin 20 → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ i, finrank (ZMod 2) (W i) = 5) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) 5 w = 0) ∧
      (∀ z : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 z = 0 → ∃ i, z ∈ W i)) :=
  ⟨fun I z W hin hcov => by
    have h := ip_f2_odd_affine_cover_ge_2pow2k_add_3 (k := 2) (by omega) I z W hin hcov
    norm_num at h; exact h,
   ip_f2_b5_cover_le_20⟩

/-- **`[ADVANCE B1.6]` Upgraded Full-Cube `Q_5` Monochromatic Cover Bracket (`[50, 51]`, Beating Track 20's `49`):** -/
theorem ip_f2_b5_full_cube_cover_bracket_50_51 :
    (∀ {ι : Type*} (I : Finset ι)
      (z : ι → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))
      (W : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ α ∈ I, ∃ val : ZMod 2, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 5 (z α + w) = val) →
      (∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) →
      50 ≤ I.card) ∧
    (∃ (zOf : Fin 51 → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))
      (WOf : Fin 51 → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ i, ∃ val : ZMod 2, ∀ w ∈ WOf i, hyperbolicQ (ZMod 2) 5 (zOf i + w) = val) ∧
      (∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), ∃ i, p ∈ affineSheetSet (zOf i) (WOf i))) := by
  refine ⟨?_, ip_f2_b5_full_cube_cover_le_51⟩
  intro ι I z W hmono hcov
  classical
  let V := (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2); let I0 := I.filter fun α => hyperbolicQ (ZMod 2) 5 (z α) = 0
  let I1 := I.filter fun α => ¬ (hyperbolicQ (ZMod 2) 5 (z α) = 0); have hpart := card_filter_add_not I (fun α => hyperbolicQ (ZMod 2) 5 (z α) = 0)
  have hconst_z : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 5 (z α + w) = hyperbolicQ (ZMod 2) 5 (z α) := fun α hα w hw => by
    obtain ⟨val, hval⟩ := hmono α hα; have h0 : hyperbolicQ (ZMod 2) 5 (z α) = val := by simpa using hval 0 (W α).zero_mem
    rw [hval w hw, h0]
  have hI0_ge : 19 ≤ I0.card :=
    ip_f2_b5_affine_cover_bracket_19_20.1 I0 z W
      (fun α hα w hw => by have hα' := Finset.mem_filter.mp hα; rw [hconst_z α hα'.1 w hw, hα'.2])
      (fun p hp => by
        obtain ⟨α, hα, hpS⟩ := hcov p; have hQα : hyperbolicQ (ZMod 2) 5 (z α) = 0 := by have h := hconst_z α hα (p - z α) hpS; rw [add_sub_cancel] at h; rw [← h, hp]
        exact ⟨α, Finset.mem_filter.mpr ⟨hα, hQα⟩, hpS⟩)
  let F1 : Finset V := Finset.univ.filter fun p => hyperbolicQ (ZMod 2) 5 p = 1
  have hF1_card : F1.card = 496 := by
    have hF0 : (Finset.univ.filter fun p : V => hyperbolicQ (ZMod 2) 5 p = 0).card = 528 := by
      have h := hyperbolic_fiber0_card_general (K := ZMod 2) (b := 5) (by omega); rw [ZMod.card] at h; norm_num at h; rw [← h]; refine congrArg Finset.card (Finset.ext fun p => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have htot := card_filter_add_not (Finset.univ : Finset V) (fun p => hyperbolicQ (ZMod 2) 5 p = 0)
    have hF1_eq : Finset.univ.filter (fun p : V => ¬ (hyperbolicQ (ZMod 2) 5 p = 0)) = F1 := by ext p; simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and]; rcases zmod2_eq_zero_or_one (hyperbolicQ (ZMod 2) 5 p) with h | h <;> simp [h]
    have hV : (Finset.univ : Finset V).card = 1024 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]; norm_num
    rw [hF1_eq, hV] at htot; omega
  have hF1_cov : F1 ⊆ I1.biUnion fun α => Finset.univ.filter fun p => p ∈ affineSheetSet (z α) (W α) := fun p hp => by
    obtain ⟨α, hα, hpS⟩ := hcov p; have hQα : hyperbolicQ (ZMod 2) 5 (z α) ≠ 0 := by have h := hconst_z α hα (p - z α) hpS; rw [add_sub_cancel] at h; rw [← h, (Finset.mem_filter.mp hp).2]; decide
    exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, hQα⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpS⟩⟩
  have h496_le : 496 ≤ I1.card * 16 := by
    calc 496 = F1.card := hF1_card.symm
      _ ≤ (I1.biUnion fun α => Finset.univ.filter fun p => p ∈ affineSheetSet (z α) (W α)).card := Finset.card_le_card hF1_cov
      _ ≤ ∑ α ∈ I1, (Finset.univ.filter fun p => p ∈ affineSheetSet (z α) (W α)).card := Finset.card_biUnion_le
      _ ≤ ∑ _α ∈ I1, 16 := Finset.sum_le_sum fun α hα => by
          have hα' := Finset.mem_filter.mp hα
          have hlt5 := hyperbolic_no_dim_b_sheet_in_nonzero_fiber (z α) (W α)
            (hyperbolicQ (ZMod 2) 5 (z α)) hα'.2 (hconst_z α hα'.1)
          rw [card_affineSheet, ZMod.card]
          exact (Nat.pow_le_pow_right (by omega) (by omega : finrank (ZMod 2) (W α) ≤ 4)).trans (by norm_num)
      _ = I1.card * 16 := by simp
  change I0.card + I1.card = I.card at hpart; omega

end Section3FrontB1OddCovers

end RectAvoidAndHyperbolicGrowth.Proofs
