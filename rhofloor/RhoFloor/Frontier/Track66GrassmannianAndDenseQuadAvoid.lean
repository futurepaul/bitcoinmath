module

public import RhoFloor.Frontier.Track66Grassmannian
@[expose] public section
namespace RhoFloor.Track66
open Matrix Finset
open scoped Matrix
noncomputable section

open Module Track57 Track60 BeamAvoidFloor RangeAvoidanceDeepFloor
variable {N r m k t : ℕ} (K W : Submodule Bit (Square N))

/-- Equal classes modulo K ∩ W among the shifts imply equal eliminated classes. -/
theorem gabidulin_unique_class (hw : RankSeparated W r) (x y : W) (u v : K)
    (hx : (x.val + u.val).rank ≤ r) (hy : (y.val + v.val).rank ≤ r)
    (he : (W.comap K.subtype).mkQ u = (W.comap K.subtype).mkQ v) :
    (K.comap W.subtype).mkQ x = (K.comap W.subtype).mkQ y := by
  have h : u.val - v.val ∈ W := (Submodule.Quotient.eq (W.comap K.subtype) (x := u) (y := v)).mp he
  have hl := (rank_difference _ _).trans (Nat.add_le_add hx hy)
  rw [show x.val + u.val - (y.val + v.val) = (x.val-y.val)+(u.val-v.val) by abel] at hl
  have hz : x.val - y.val + (u.val - v.val) = 0 := by
    by_contra hn
    have := hw _ (W.add_mem (W.sub_mem x.property y.property) h) hn
    omega
  apply (Submodule.Quotient.eq _).mpr
  change x.val - y.val ∈ K
  rw [eq_neg_of_add_eq_zero_left hz]
  exact K.neg_mem (K.sub_mem u.property v.property)

theorem gabidulin_quotient_unique_coset_avoid (hw : RankSeparated W r)
    (hd : finrank Bit K < finrank Bit W) :
    ∃ Mstar ∈ W, ∀ Z ∈ K, r < (Mstar + Z).rank := by
  classical
  let P := K.comap W.subtype
  let Q := W.comap K.subtype
  have he : finrank Bit P = finrank Bit Q := by
    rw [← W.finrank_map_subtype_eq, ← K.finrank_map_subtype_eq Q]
    unfold P Q
    rw [
      Submodule.map_comap_subtype, Submodule.map_comap_subtype, inf_comm]
  have hc : Nat.card (K ⧸ Q) < Nat.card (W ⧸ P) := by
    rw [Module.natCard_eq_pow_finrank (K := Bit), Module.natCard_eq_pow_finrank (K := Bit)
      (V := W ⧸ P)]
    apply Nat.pow_lt_pow_right (by simp [Bit, ZMod.card])
    have := P.finrank_quotient_add_finrank
    have := Q.finrank_quotient_add_finrank
    omega
  by_contra! h
  choose x hx using P.mkQ_surjective
  choose u hu hr using fun c => h (x c).val (x c).property
  let f (c : W ⧸ P) := Q.mkQ ⟨u c,hu c⟩
  apply hc.not_ge
  apply Nat.card_le_card_of_injective f
  intro c d hcd
  exact (hx c).symm.trans ((gabidulin_unique_class K W hw (x c) (x d)
    ⟨u c,hu c⟩ ⟨u d,hu d⟩ (hr c) (hr d) hcd).trans (hx d))

theorem gabidulin_constant_rate_avoid (hk : 2*r+1 ≤ N) (hd : finrank Bit K < N*(N-2*r)) :
    ∃ Mstar, ∀ Z ∈ K, r < (Mstar + Z).rank := by
  obtain ⟨he,hw⟩ := tiled_gabidulin_space hk
  obtain ⟨X,_,hx⟩ := gabidulin_quotient_unique_coset_avoid K _ hw (hd.trans_eq he.symm)
  exact ⟨X,hx⟩

section Projection
variable {U V : Type} [AddCommGroup U] [Module Bit U] [Module.Finite Bit U]
  [AddCommGroup V] [Module Bit V]

private theorem mem_of_basis (S : Submodule Bit V) (f : U → V)
    (ha : ∀ x y, f (x+y) = f x + f y)
    (hb : ∀ i, f (finBasis Bit U i) ∈ S) (x : U) : f x ∈ S := by
  have he : S.mkQ.comp (linearOfAdd f ha) = 0 := (finBasis Bit U).ext fun i =>
    (Submodule.Quotient.mk_eq_zero S).mpr (hb i)
  exact (Submodule.Quotient.mk_eq_zero S).mp (LinearMap.congr_fun he x)

theorem quadratic_residual_span (F : U → V) (h : Quadratic F) :
    ∃ S : Submodule Bit V, finrank Bit S ≤ (finrank Bit U).choose 2 ∧
      ∀ x y, polar F x y ∈ S := by
  let e := finBasis Bit U
  let f := fun p : upperPairs (finrank Bit U) => polar F (e p.val.1) (e p.val.2)
  let S := Submodule.span Bit (Set.range f)
  refine ⟨S, (finrank_range_le_card f).trans (by rw [Fintype.card_coe, card_upperPairs]), fun x y => ?_⟩
  have van (i j) (hij : i < j) : polar F (e i) (e j) ∈ S :=
    Submodule.subset_span (Set.mem_range_self (f := f) ⟨(i,j), (mem_upperPairs _).mpr hij⟩)
  apply mem_of_basis S (fun u => polar F u y) (fun _ _ => h.2 _ _ _)
  intro i
  rw [polar_symm]
  apply mem_of_basis S (fun u => polar F u (e i)) (fun _ _ => h.2 _ _ _)
  intro j
  rcases lt_trichotomy j i with hji|rfl|hij
  · exact van _ _ hji
  · rw [polar, twice_zero, h.1, sub_sub, twice_zero, sub_zero]
    exact S.zero_mem
  rw [polar_symm]
  exact van _ _ hij

end Projection

/-- Split the domain, then project off the polar span common to every branch. -/
theorem variableBranching {I J : Type} [Fintype I] [Fintype J]
    (B : Word I → Dial m) (C : Word J →ₗ[Bit] Dial m)
    (cover : ∀ x, ∃ i j, B i + C j = x)
    (G : QuadPrinter m k)
    (hk : (Fintype.card J).choose 2 + Fintype.card I + Fintype.card J + 1 ≤ k) :
    ∃ ystar, Avoids G.eval ystar := by
  classical
  let F := fun x => G.eval x - G.constBit
  have hF : Quadratic F := printer_quadratic G
  have hc : Quadratic (fun x => F (C x)) := by
    have hp (x y) : polar (fun x => F (C x)) x y = polar F (C x) (C y) := by
      simp only [polar, map_add]
    exact ⟨by simp only [map_zero, hF.1], fun x y z => by rw [hp,hp,hp,map_add,hF.2]⟩
  obtain ⟨S,hd,hS⟩ := quadratic_residual_span _ hc
  let n := finrank Bit (Dial k ⧸ S)
  let π : Dial k →ₗ[Bit] Dial n := (finBasis Bit (Dial k ⧸ S)).equivFun.toLinearMap.comp S.mkQ
  have hn : Fintype.card I + Fintype.card J < n := by
    have he := S.finrank_quotient_add_finrank
    change n + _ = _ at he
    simp only [Word, finrank_pi, Fintype.card_fin] at hd he
    omega
  let A (i : Word I) (x : Word J) := π (F (B i + C x)) - π (F (B i))
  have ha (i : Word I) (x y : Word J) : A i (x+y) = A i x + A i y := by
    have hz : π (polar F (C x) (C y)) = 0 := by
      have hh : S.mkQ (polar F (C x) (C y)) = 0 := by
        apply (Submodule.Quotient.mk_eq_zero S).mpr
        simpa only [polar, map_add] using hS x y
      simp only [π, LinearMap.comp_apply, hh, map_zero]
    have he := congrArg π (hF.2 (B i) (C x) (C y))
    simp only [polar, map_add, map_sub] at he hz
    simp only [A, map_add, ← add_assoc]
    linear_combination (norm := abel) he + hz
  let L i := linearOfAdd (A i) (ha i)
  let b i := π (F (B i))
  have hsum : ∑ i, 2^finrank Bit (LinearMap.range (L i)) < 2^Fintype.card (Fin n) := by
    apply lt_of_le_of_lt (sum_le_sum (s := univ) fun i _ =>
      Nat.pow_le_pow_right (by decide : 0 < 2) (L i).finrank_range_le)
    simp only [Word, finrank_pi, sum_const, card_univ, smul_eq_mul, Fintype.card_fun,
      Bit, ZMod.card, Fintype.card_fin, ← pow_add]
    exact Nat.pow_lt_pow_right (by decide) hn
  have hs := pure_nat_cond_exp_affine_union_avoid L b hsum
  have hsur : Function.Surjective π :=
    (finBasis Bit (Dial k ⧸ S)).equivFun.surjective.comp S.mkQ_surjective
  obtain ⟨y,hy⟩ := hsur (unionTarget (fun i => affineImage (L i) (b i)))
  refine ⟨y + G.constBit,fun x hx => ?_⟩
  obtain ⟨i,j,rfl⟩ := cover x
  apply hs i j
  change (π (F (B i + C j)) - b i) + b i = _
  rw [sub_add_cancel, ← hy, show F (B i + C j) = y from sub_eq_iff_eq_add.mpr hx]

theorem denseQuadPrinter_variableBranching_avoid (G : QuadPrinter m k)
    (hk : Nat.choose (m-t) 2 + m + 1 ≤ k) : ∃ ystar, Avoids G.eval ystar := by
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (n := min t m)
    (by simp)
  let B (x : Word S) := assemble x 0
  let C : Word ↥(Sᶜ) →ₗ[Bit] Dial m := linearOfAdd (assemble (S := S) 0) (by
    intro x y; funext i; by_cases hi : i ∈ S <;> simp [assemble, hi])
  apply variableBranching B C _ G
  · have he : #(Sᶜ) = m-t := by rw [card_compl, Fintype.card_fin, hS]; omega
    rw [Fintype.card_coe, Fintype.card_coe, he, hS]
    omega
  intro x
  refine ⟨fun i => x i.val, fun j => x j.val, ?_⟩
  change assemble (S := S) (fun i => x i.val) 0 + assemble (S := S) 0 (fun i => x i.val) = x
  funext i
  by_cases hi : i ∈ S <;> simp [assemble, hi]
