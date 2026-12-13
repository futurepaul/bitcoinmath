module

public import AlgebraicRigidityIPS.Expansion
public import AlgebraicRigidityIPS.LocalMaps
public import AlgebraicRigidityIPS.DualLinear
public import AlgebraicRigidityIPS.BooleanPolynomials

@[expose] public section

namespace AlgebraicRigidityIPS.QuadraticClosure

open AlgebraicRigidityIPS.LocalMaps

open AlgebraicRigidityIPS.Expansion

open AlgebraicRigidityIPS.BooleanPolynomials

open AlgebraicRigidityIPS.DualLinear

open scoped BigOperators

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Canonical ideal `Ideal.span (pinPoly spec.toPrinter y '' U)` in `BoolPoly m`. -/
def pinIdeal {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    (U : Finset (Fin N)) : Ideal (BoolPoly m) :=
  Ideal.span (pinPoly spec.toPrinter y '' (U : Set (Fin N)))

theorem pinIdeal_mono {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    {U₁ U₂ : Finset (Fin N)} (h : U₁ ⊆ U₂) :
    pinIdeal spec y U₁ ≤ pinIdeal spec y U₂ :=
  Ideal.span_mono (Set.image_mono (Finset.coe_subset.mpr h))


section Section2ElevenQuartersClosure

/-- **`(r, 11/4)` Variable Expansion (`HasElevenQuartersExpansion spec r`):**
Every nonempty subset `U` of at most `r` pins spans strictly more than `(11 / 4) |U|` variables
(`11 * |U| < 4 * |N(U)|`). Unlike `7/2`, this GENUINELY holds at `r = Ω(m)` on stretching
`N = m + 1` `Goldreich4Spec` expanders! -/
def HasElevenQuartersExpansion {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (r : ℕ) : Prop :=
  ∀ U : Finset (Fin N), U.Nonempty → U.card ≤ r → 11 * U.card < 4 * (varsUnion spec U).card

/-- Every `(s_max, 23/8)` `IsGoldreich4BoundaryExpander` strictly satisfies
`HasElevenQuartersExpansion spec s_max` (since `23 / 8 = 2.875 > 2.75 = 11 / 4`). -/
theorem hasElevenQuarters_of_isGoldreich4BoundaryExpander {m N Δ_Q s_max : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : IsGoldreich4BoundaryExpander spec s_max) :
    HasElevenQuartersExpansion spec s_max := by
  intro U hne hle
  have h1 : 1 ≤ U.card := Finset.one_le_card.mpr hne
  have h23 := hExp U h1 hle
  dsimp only [varsUnion]
  omega

/-- **Non-Vacuous Stretching `(Ω(m), 11/4)` `Goldreich4Spec` Existence
(`exists_eleven_quarters_stretching_goldreich4`):**
For EVERY `k ≥ 20` (`m = 2 * k`, `N = m + 1`), there EXISTS a genuine stretching 1-resilient
`Goldreich4Spec (2 * k) (2 * k + 1) 3` satisfying BOTH `IsGoldreich4BoundaryExpander` AND
`HasElevenQuartersExpansion` up to `r = (2 * k) / 2 ^ 92`, genuinely avoiding some target `y₀`! -/
theorem exists_eleven_quarters_stretching_goldreich4 (k : ℕ) (hk : 20 ≤ k) :
    ∃ spec : Goldreich4Spec (2 * k) (2 * k + 1) 3,
      IsGoldreich4BoundaryExpander spec ((2 * k) / 2 ^ 92) ∧
      HasElevenQuartersExpansion spec ((2 * k) / 2 ^ 92) ∧
      (∃ y₀ : Fin (2 * k + 1) → ZMod 2, spec.toPrinter.Avoids y₀) := by
  obtain ⟨spec, hExp⟩ := exists_expanding_goldreich4_spec k hk
  refine ⟨spec, hExp, hasElevenQuarters_of_isGoldreich4BoundaryExpander spec hExp, ?_⟩
  by_contra hno
  push Not at hno
  have hsurj : Function.Surjective spec.toPrinter.eval := fun y => by
    by_contra hnone; exact hno y (fun x hx => hnone ⟨x, hx⟩)
  have hle : Fintype.card (Fin (2 * k + 1) → ZMod 2) ≤ Fintype.card (Fin (2 * k) → ZMod 2) :=
    Fintype.card_le_of_surjective spec.toPrinter.eval hsurj
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hle
  have hlt : 2 ^ (2 * k) < 2 ^ (2 * k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

end Section2ElevenQuartersClosure

section Section3AROperatorAndBounty4B

/-- Exact graded-lex rank on Boolean monomials `S : Finset (Fin m)`:
`monRank S = S.card * 2 ^ m + ∑ v ∈ S, 2 ^ v.val`. Strictly ordered by degree first, then
reverse-lexicographically by highest variable index. -/
def monRank {m : ℕ} (S : Finset (Fin m)) : ℕ :=
  S.card * 2 ^ m + ∑ v ∈ S, 2 ^ v.val

private theorem sum_range_pow_two_lt (n : ℕ) : (∑ k ∈ Finset.range n, 2 ^ k) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem monRank_sum_lt {m : ℕ} (S : Finset (Fin m)) : (∑ v ∈ S, 2 ^ v.val) < 2 ^ m := by
  have hle : (∑ v ∈ S, 2 ^ v.val) ≤ ∑ v : Fin m, 2 ^ v.val :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have heq : (∑ v : Fin m, 2 ^ v.val) = ∑ k ∈ Finset.range m, 2 ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) m]
  have hlt := sum_range_pow_two_lt m
  omega

theorem monRank_lt_of_card_lt {m : ℕ} {S T : Finset (Fin m)} (h : S.card < T.card) :
    monRank S < monRank T := by
  unfold monRank
  have hS := monRank_sum_lt S
  have hpow : (S.card + 1) * 2 ^ m ≤ T.card * 2 ^ m := Nat.mul_le_mul_right _ h
  rw [add_mul, one_mul] at hpow
  omega

theorem monRank_card_le_of_le {m : ℕ} {S T : Finset (Fin m)} (h : monRank S ≤ monRank T) :
    S.card ≤ T.card := by
  by_contra hlt
  push Not at hlt
  have := monRank_lt_of_card_lt hlt
  omega

private theorem sum_pow_two_fin_injective {m : ℕ} {S T : Finset (Fin m)}
    (h : (∑ v ∈ S, 2 ^ v.val) = ∑ v ∈ T, 2 ^ v.val) : S = T := by
  by_contra hne
  let A := S \ T
  let B := T \ S
  have hSumEq : (∑ v ∈ A, 2 ^ v.val) = ∑ v ∈ B, 2 ^ v.val := by
    have hdisjA : Disjoint (S ∩ T) A := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mp hv1).2
    have hdisjB : Disjoint (S ∩ T) B := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mp hv1).1
    have hS : (∑ v ∈ S, 2 ^ v.val) = (∑ v ∈ S ∩ T, 2 ^ v.val) + ∑ v ∈ A, 2 ^ v.val := by
      rw [← Finset.sum_union hdisjA]
      congr 1; ext v; simp only [A, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hT : (∑ v ∈ T, 2 ^ v.val) = (∑ v ∈ S ∩ T, 2 ^ v.val) + ∑ v ∈ B, 2 ^ v.val := by
      rw [← Finset.sum_union hdisjB]
      congr 1; ext v; simp only [B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    omega
  have hABne : (A ∪ B).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hemp
    exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp.1)
      (Finset.sdiff_eq_empty_iff_subset.mp hemp.2))
  let v₀ := (A ∪ B).max' hABne
  have hv₀_mem : v₀ ∈ A ∪ B := Finset.max'_mem (A ∪ B) hABne
  have hv₀_le : ∀ w ∈ A ∪ B, w.val ≤ v₀.val := fun w hw => Finset.le_max' (A ∪ B) w hw
  have hbound : ∀ X : Finset (Fin m), (∀ w ∈ X, w.val < v₀.val) → (∑ w ∈ X, 2 ^ w.val) < 2 ^ v₀.val := by
    intro X hX
    have hmap : (∑ w ∈ X, 2 ^ w.val) = ∑ k ∈ X.image Fin.val, 2 ^ k := by
      rw [Finset.sum_image]
      intro a _ b _ hEq; exact Fin.ext hEq
    rw [hmap]
    have hsub : X.image Fin.val ⊆ Finset.range v₀.val := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
      exact Finset.mem_range.mpr (hX w hw)
    exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub) (sum_range_pow_two_lt v₀.val)
  rcases Finset.mem_union.mp hv₀_mem with hv₀A | hv₀B
  · have hge : 2 ^ v₀.val ≤ ∑ v ∈ A, 2 ^ v.val :=
      Finset.single_le_sum (f := fun v : Fin m => 2 ^ v.val) (fun _ _ => Nat.zero_le _) hv₀A
    have hlt : (∑ v ∈ B, 2 ^ v.val) < 2 ^ v₀.val := by
      refine hbound B fun w hw => ?_
      have hle := hv₀_le w (Finset.mem_union_right _ hw)
      have hne_w : w ≠ v₀ := fun hEq =>
        (Finset.mem_sdiff.mp hw).2 (hEq ▸ (Finset.mem_sdiff.mp hv₀A).1)
      exact lt_of_le_of_ne hle (fun hval => hne_w (Fin.ext hval))
    omega
  · have hge : 2 ^ v₀.val ≤ ∑ v ∈ B, 2 ^ v.val :=
      Finset.single_le_sum (f := fun v : Fin m => 2 ^ v.val) (fun _ _ => Nat.zero_le _) hv₀B
    have hlt : (∑ v ∈ A, 2 ^ v.val) < 2 ^ v₀.val := by
      refine hbound A fun w hw => ?_
      have hle := hv₀_le w (Finset.mem_union_left _ hw)
      have hne_w : w ≠ v₀ := fun hEq =>
        (Finset.mem_sdiff.mp hw).2 (hEq ▸ (Finset.mem_sdiff.mp hv₀B).1)
      exact lt_of_le_of_ne hle (fun hval => hne_w (Fin.ext hval))
    omega

theorem monRank_injective {m : ℕ} : Function.Injective (@monRank m) := by
  intro S T hEq
  have hS := monRank_sum_lt S
  have hT := monRank_sum_lt T
  have hcard : S.card = T.card := by
    have h1 := monRank_card_le_of_le (le_of_eq hEq)
    have h2 := monRank_card_le_of_le (le_of_eq hEq.symm)
    omega
  unfold monRank at hEq
  rw [hcard] at hEq
  exact sum_pow_two_fin_injective (Nat.add_left_cancel hEq)

@[simp] theorem monRank_empty {m : ℕ} : monRank (∅ : Finset (Fin m)) = 0 := by
  simp [monRank]

private theorem coeff_ne_zero_iff {m : ℕ} (p : BoolPoly m) (S : Finset (Fin m)) :
    p.coeff S ≠ 0 ↔ S ∈ p.supp :=
  (not_iff_not.mpr (BoolPoly.coeff_eq_zero_iff p S)).trans not_not

/-- Lift any `BoolPoly m` ring endomorphism to a `ZMod 2`-linear map. -/
def ringHomToLinearMap {m : ℕ} (φ : BoolPoly m →+* BoolPoly m) :
    BoolPoly m →ₗ[ZMod 2] BoolPoly m where
  toFun := φ
  map_add' := φ.map_add
  map_smul' c p := by
    simp only [RingHom.id_apply]
    rcases f2_eq_zero_or_one c with rfl | rfl
    · simp
    · simp

private theorem eval_substConstOutside_raw {m : ℕ} (V₁ : Finset (Fin m)) (x₀ : Fin m → ZMod 2)
    (r : BoolPoly m) (x : Fin m → ZMod 2) :
    (∑ S ∈ r.supp, (∏ v ∈ S \ V₁, x₀ v) • BoolPoly.monomial (S ∩ V₁)).eval x =
      r.eval (fun v => if v ∈ V₁ then x v else x₀ v) := by
  rw [BoolPoly.eval_sum]
  conv_rhs => unfold BoolPoly.eval
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [BoolPoly.smul_eq_const_mul, BoolPoly.eval_mul, BoolPoly.eval_const, BoolPoly.eval_monomial]
  have hdisj : Disjoint (S ∩ V₁) (S \ V₁) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mp hv1).2
  have hsplit : (∏ v ∈ S, if v ∈ V₁ then x v else x₀ v) =
      (∏ v ∈ S ∩ V₁, if v ∈ V₁ then x v else x₀ v) *
      (∏ v ∈ S \ V₁, if v ∈ V₁ then x v else x₀ v) := by
    rw [← Finset.prod_union hdisj]
    congr 1; ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  rw [hsplit]
  rw [mul_comm (∏ v ∈ S \ V₁, x₀ v)]
  congr 1
  · refine Finset.prod_congr rfl fun v hv => by simp [(Finset.mem_inter.mp hv).2]
  · refine Finset.prod_congr rfl fun v hv => by simp [(Finset.mem_sdiff.mp hv).2]

/-- Constant-substitution ring homomorphism fixing all variables in `V₁` and substituting
`x_v ↦ x₀ v` for all `v ∉ V₁`. -/
def substConstOutside {m : ℕ} (V₁ : Finset (Fin m)) (x₀ : Fin m → ZMod 2) :
    BoolPoly m →+* BoolPoly m where
  toFun p := ∑ S ∈ p.supp, (∏ v ∈ S \ V₁, x₀ v) • BoolPoly.monomial (S ∩ V₁)
  map_one' := by simp
  map_zero' := by simp
  map_add' p q := by
    apply BoolPoly.ext_eval; intro x
    rw [BoolPoly.eval_add, eval_substConstOutside_raw, eval_substConstOutside_raw,
      eval_substConstOutside_raw, BoolPoly.eval_add]
  map_mul' p q := by
    apply BoolPoly.ext_eval; intro x
    rw [BoolPoly.eval_mul, eval_substConstOutside_raw, eval_substConstOutside_raw,
      eval_substConstOutside_raw, BoolPoly.eval_mul]

theorem eval_substConstOutside {m : ℕ} (V₁ : Finset (Fin m)) (x₀ : Fin m → ZMod 2)
    (p : BoolPoly m) (x : Fin m → ZMod 2) :
    (substConstOutside V₁ x₀ p).eval x = p.eval (fun v => if v ∈ V₁ then x v else x₀ v) :=
  eval_substConstOutside_raw V₁ x₀ p x

theorem substConstOutside_fix {m : ℕ} (V₁ : Finset (Fin m)) (x₀ : Fin m → ZMod 2)
    {p : BoolPoly m} (hp : p.SupportedOn V₁) :
    substConstOutside V₁ x₀ p = p := by
  apply BoolPoly.ext_eval
  intro x
  rw [eval_substConstOutside]
  exact BoolPoly.eval_eq_of_supportedOn hp fun v hv => by simp [hv]

theorem substConstOutside_monomial {m : ℕ} (V₁ : Finset (Fin m)) (x₀ : Fin m → ZMod 2)
    (S : Finset (Fin m)) :
    substConstOutside V₁ x₀ (BoolPoly.monomial S) =
      (∏ v ∈ S \ V₁, x₀ v) • BoolPoly.monomial (S ∩ V₁) := by
  simp [substConstOutside, BoolPoly.monomial]

theorem substConstOutside_supportedOn {m : ℕ} (V₁ : Finset (Fin m)) (x₀ : Fin m → ZMod 2)
    (p : BoolPoly m) : (substConstOutside V₁ x₀ p).SupportedOn V₁ := by
  intro T hT
  have hcoeff : (substConstOutside V₁ x₀ p).coeff T ≠ 0 := (coeff_ne_zero_iff _ _).mpr hT
  dsimp only [substConstOutside, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hcoeff
  rw [BoolPoly.coeff_sum] at hcoeff
  have hex : ∃ S ∈ p.supp, ((∏ v ∈ S \ V₁, x₀ v) • BoolPoly.monomial (S ∩ V₁)).coeff T ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hcoeff (Finset.sum_eq_zero hall)
  obtain ⟨S, _, hne⟩ := hex
  rw [BoolPoly.coeff_smul, BoolPoly.coeff_monomial] at hne
  split_ifs at hne with hEq
  · rw [hEq]; exact Finset.inter_subset_right
  · simp at hne

theorem substConstOutside_zero_monomial {m : ℕ} (V₁ : Finset (Fin m)) (S : Finset (Fin m)) :
    substConstOutside V₁ (fun _ => 0) (BoolPoly.monomial S) =
      if S ⊆ V₁ then BoolPoly.monomial S else 0 := by
  rw [substConstOutside_monomial]
  by_cases hsub : S ⊆ V₁
  · have hsd : S \ V₁ = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
    simp [hsub, hsd]
  · have hne : (S \ V₁).Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt Finset.sdiff_eq_empty_iff_subset.mp hsub)
    obtain ⟨v, hv⟩ := hne
    have hprod0 : (∏ _ ∈ S \ V₁, (0 : ZMod 2)) = 0 := Finset.prod_eq_zero hv rfl
    simp [hsub, hprod0]

theorem substConstOutside_zero_supp_subset {m : ℕ} (V₁ : Finset (Fin m)) (p : BoolPoly m) :
    (substConstOutside V₁ (fun _ => 0) p).supp ⊆ p.supp := by
  intro T hT
  have hcoeff : (substConstOutside V₁ (fun _ => 0) p).coeff T ≠ 0 := (coeff_ne_zero_iff _ _).mpr hT
  have heq : substConstOutside V₁ (fun _ => 0) p =
      ∑ S ∈ p.supp, if S ⊆ V₁ then BoolPoly.monomial S else 0 := by
    conv_lhs => rw [BoolPoly.eq_sum_monomial p, map_sum]
    exact Finset.sum_congr rfl fun S _ => substConstOutside_zero_monomial V₁ S
  rw [heq, BoolPoly.coeff_sum] at hcoeff
  by_contra hnot
  apply hcoeff
  refine Finset.sum_eq_zero fun S hS => ?_
  have hne : T ≠ S := fun h => hnot (h ▸ hS)
  split_ifs with hsub
  · simp [BoolPoly.coeff_monomial, hne]
  · simp

/-- Graded-lex ideal reducibility: monomial `S` is reducible modulo `I` iff `I` contains a
polynomial `h` whose graded-lex leading monomial is `S`. -/
def IsIdealReducible {m : ℕ} (I : Ideal (BoolPoly m)) (S : Finset (Fin m)) : Prop :=
  ∃ h ∈ I, S ∈ h.supp ∧ ∀ T ∈ h.supp, monRank T ≤ monRank S

theorem not_isIdealReducible_empty_of_one_not_mem {m : ℕ} {I : Ideal (BoolPoly m)}
    (h1 : (1 : BoolPoly m) ∉ I) : ¬ IsIdealReducible I ∅ := by
  rintro ⟨h, hhI, h0mem, hmax⟩
  have hEq : h = 1 := by
    apply BoolPoly.ext_coeff
    intro T
    by_cases hT : T = ∅
    · subst hT
      have hc : h.coeff ∅ ≠ 0 := (coeff_ne_zero_iff h ∅).mpr h0mem
      rw [BoolPoly.coeff_one]; simp only [↓reduceIte]
      rcases f2_eq_zero_or_one (h.coeff ∅) with h0 | h1'
      · exact (hc h0).elim
      · exact h1'
    · rw [BoolPoly.coeff_one]; simp only [hT, ↓reduceIte]
      rw [BoolPoly.coeff_eq_zero_iff]
      intro hTmem
      have hle := hmax T hTmem
      rw [monRank_empty] at hle
      exact hT (monRank_injective (by rw [monRank_empty]; omega))
  exact h1 (hEq ▸ hhI)

/-- A polynomial `p` is graded-lex reduced modulo `I` iff none of its support monomials is
`IsIdealReducible I`. -/
def IsReduced {m : ℕ} (I : Ideal (BoolPoly m)) (p : BoolPoly m) : Prop :=
  ∀ S ∈ p.supp, ¬ IsIdealReducible I S

theorem isReduced_zero {m : ℕ} (I : Ideal (BoolPoly m)) : IsReduced I 0 := by
  intro S hS; simp at hS

theorem isReduced_add {m : ℕ} {I : Ideal (BoolPoly m)} {p q : BoolPoly m}
    (hp : IsReduced I p) (hq : IsReduced I q) : IsReduced I (p + q) := by
  intro S hS
  have hmem : S ∈ symmDiff p.supp q.supp := hS
  rw [Finset.mem_symmDiff] at hmem
  rcases hmem with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact hp S h1
  · exact hq S h2

theorem isReduced_sum {m : ℕ} {ι : Type*} {I : Ideal (BoolPoly m)}
    (s : Finset ι) (f : ι → BoolPoly m) (hf : ∀ i ∈ s, IsReduced I (f i)) :
    IsReduced I (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isReduced_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isReduced_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem exists_reduced_monomial {m : ℕ} (I : Ideal (BoolPoly m)) (S : Finset (Fin m)) :
    ∃ r : BoolPoly m,
      BoolPoly.monomial S + r ∈ I ∧
      IsReduced I r ∧
      ∀ T ∈ r.supp, monRank T ≤ monRank S := by
  induction hk : monRank S using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases hred : IsIdealReducible I S
    · obtain ⟨h, hhI, hSmem, hmax⟩ := hred
      let p' := BoolPoly.monomial S + h
      have hp'_lt : ∀ T ∈ p'.supp, monRank T < k := by
        intro T hT
        have hmem : T ∈ symmDiff (BoolPoly.monomial S).supp h.supp := hT
        rw [Finset.mem_symmDiff] at hmem
        rcases hmem with ⟨hT1, hT2⟩ | ⟨hT1, hT2⟩
        · have hTS : T = S := by simpa [BoolPoly.monomial] using hT1
          exact (hT2 (hTS ▸ hSmem)).elim
        · have hne : T ≠ S := fun hEq => hT2 (by simp [BoolPoly.monomial, hEq])
          have hle := hmax T hT1
          have hne_r : monRank T ≠ monRank S := fun hEq => hne (monRank_injective hEq)
          omega
      have hex : ∀ T ∈ p'.supp, ∃ r : BoolPoly m,
          BoolPoly.monomial T + r ∈ I ∧ IsReduced I r ∧ ∀ U ∈ r.supp, monRank U ≤ monRank T :=
        fun T hT => ih (monRank T) (hp'_lt T hT) T rfl
      choose r hr using hex
      let rSum := ∑ T ∈ p'.supp.attach, r T.1 T.2
      refine ⟨rSum, ?_, ?_, ?_⟩
      · have hdecomp : BoolPoly.monomial S + rSum =
            h + ∑ T ∈ p'.supp.attach, (BoolPoly.monomial T.1 + r T.1 T.2) := by
          rw [Finset.sum_add_distrib]
          have hp'_sum : (∑ T ∈ p'.supp.attach, BoolPoly.monomial T.1) = p' := by
            rw [Finset.sum_attach p'.supp (fun T => BoolPoly.monomial T)]
            exact (BoolPoly.eq_sum_monomial p').symm
          rw [hp'_sum]
          dsimp only [p']
          calc BoolPoly.monomial S + rSum
              = BoolPoly.monomial S + rSum + (h + h) := by rw [BoolPoly.add_self, add_zero]
            _ = h + (BoolPoly.monomial S + h + rSum) := by ring
        rw [hdecomp]
        exact Ideal.add_mem I hhI (Ideal.sum_mem I fun T _ => (hr T.1 T.2).1)
      · exact isReduced_sum _ _ fun T _ => (hr T.1 T.2).2.1
      · intro U hU
        have hcoeff : rSum.coeff U ≠ 0 := (coeff_ne_zero_iff _ _).mpr hU
        dsimp only [rSum] at hcoeff
        rw [BoolPoly.coeff_sum] at hcoeff
        have hexU : ∃ T ∈ p'.supp.attach, (r T.1 T.2).coeff U ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hcoeff (Finset.sum_eq_zero hall)
        obtain ⟨T, _, hUmem⟩ := hexU
        have hUT := (hr T.1 T.2).2.2 U ((coeff_ne_zero_iff _ _).mp hUmem)
        have hTk := hp'_lt T.1 T.2
        omega
    · refine ⟨BoolPoly.monomial S, ?_, ?_, ?_⟩
      · rw [BoolPoly.add_self]; exact Ideal.zero_mem I
      · intro T hT
        have hTS : T = S := by simpa [BoolPoly.monomial] using hT
        rwa [hTS]
      · intro T hT
        have hTS : T = S := by simpa [BoolPoly.monomial] using hT
        rw [hTS, hk]

theorem reduced_remainder_unique {m : ℕ} {I : Ideal (BoolPoly m)} {r₁ r₂ : BoolPoly m}
    (hmem : r₁ + r₂ ∈ I) (hr₁ : IsReduced I r₁) (hr₂ : IsReduced I r₂) : r₁ = r₂ := by
  by_contra hne
  have h0 : r₁ + r₂ ≠ 0 := fun h => hne (by
    have h2 := congrArg (· + r₂) h
    rw [add_assoc, BoolPoly.add_self, add_zero, zero_add] at h2
    exact h2)
  have hsupp_ne : (r₁ + r₂).supp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply h0
    apply BoolPoly.ext_coeff
    intro S
    rw [BoolPoly.coeff_zero, BoolPoly.coeff_eq_zero_iff, hemp]
    exact Finset.notMem_empty S
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image (r₁ + r₂).supp monRank hsupp_ne
  have hred : IsIdealReducible I S := ⟨r₁ + r₂, hmem, hSmem, hSmax⟩
  have hsym : S ∈ symmDiff r₁.supp r₂.supp := hSmem
  rw [Finset.mem_symmDiff] at hsym
  rcases hsym with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact hr₁ S h1 hred
  · exact hr₂ S h2 hred

/-- Canonical graded-lex normal-form remainder on a single monomial modulo `I`. -/
noncomputable def idealRemMon {m : ℕ} (I : Ideal (BoolPoly m)) (S : Finset (Fin m)) : BoolPoly m :=
  (exists_reduced_monomial I S).choose

private theorem idealRemMon_spec {m : ℕ} (I : Ideal (BoolPoly m)) (S : Finset (Fin m)) :
    BoolPoly.monomial S + idealRemMon I S ∈ I ∧
    IsReduced I (idealRemMon I S) ∧
    ∀ T ∈ (idealRemMon I S).supp, monRank T ≤ monRank S :=
  (exists_reduced_monomial I S).choose_spec

/-- **Canonical Graded-Lex Remainder Linear Operator (`idealRem I`):**
Maps every `p : BoolPoly m` to its unique graded-lex reduced remainder modulo `I`. -/
noncomputable def idealRem {m : ℕ} (I : Ideal (BoolPoly m)) : BoolPoly m →ₗ[ZMod 2] BoolPoly m where
  toFun p := ∑ S : Finset (Fin m), p.coeff S • idealRemMon I S
  map_add' p q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => by rw [BoolPoly.coeff_add, add_smul]
  map_smul' c p := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => by rw [BoolPoly.coeff_smul, smul_smul]

theorem idealRem_eq_sum_supp {m : ℕ} (I : Ideal (BoolPoly m)) (p : BoolPoly m) :
    idealRem I p = ∑ S ∈ p.supp, idealRemMon I S := by
  dsimp only [idealRem, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Finset.sum_subset (Finset.subset_univ p.supp)]
  · refine Finset.sum_congr rfl fun S hS => by
      have h1 : p.coeff S = 1 := by
        rcases f2_eq_zero_or_one (p.coeff S) with h0 | h1
        · exact ((coeff_ne_zero_iff p S).mpr hS h0).elim
        · exact h1
      rw [h1, one_smul]
  · intro S _ hnot
    have h0 : p.coeff S = 0 := (BoolPoly.coeff_eq_zero_iff p S).mpr hnot
    rw [h0, zero_smul]

theorem idealRem_sub_mem {m : ℕ} (I : Ideal (BoolPoly m)) (p : BoolPoly m) :
    p + idealRem I p ∈ I := by
  have hEq : p + idealRem I p = ∑ S ∈ p.supp, (BoolPoly.monomial S + idealRemMon I S) := by
    rw [idealRem_eq_sum_supp, Finset.sum_add_distrib, ← BoolPoly.eq_sum_monomial p]
  rw [hEq]
  exact Ideal.sum_mem I fun S _ => (idealRemMon_spec I S).1

theorem idealRem_isReduced {m : ℕ} (I : Ideal (BoolPoly m)) (p : BoolPoly m) :
    IsReduced I (idealRem I p) := by
  rw [idealRem_eq_sum_supp]
  exact isReduced_sum _ _ fun S _ => (idealRemMon_spec I S).2.1

theorem idealRem_eq_of_mem_and_isReduced {m : ℕ} {I : Ideal (BoolPoly m)} {p r : BoolPoly m}
    (hmem : p + r ∈ I) (hred : IsReduced I r) : idealRem I p = r := by
  refine reduced_remainder_unique ?_ (idealRem_isReduced I p) hred
  have h1 := idealRem_sub_mem I p
  have hsum : idealRem I p + r = (p + idealRem I p) + (p + r) := by
    calc idealRem I p + r = idealRem I p + r + (p + p) := by rw [BoolPoly.add_self, add_zero]
      _ = (p + idealRem I p) + (p + r) := by ring
  rw [hsum]
  exact Ideal.add_mem I h1 hmem

theorem idealRem_eq_zero_iff {m : ℕ} {I : Ideal (BoolPoly m)} {p : BoolPoly m} :
    idealRem I p = 0 ↔ p ∈ I := by
  constructor
  · intro h0
    have h := idealRem_sub_mem I p
    rwa [h0, add_zero] at h
  · intro hp
    exact idealRem_eq_of_mem_and_isReduced (by rwa [add_zero]) (isReduced_zero I)

theorem idealRem_deg_le {m : ℕ} (I : Ideal (BoolPoly m)) (p : BoolPoly m) :
    (idealRem I p).deg ≤ p.deg := by
  rw [idealRem_eq_sum_supp]
  refine BoolPoly.deg_sum_le _ _ p.deg fun S hS => ?_
  rw [BoolPoly.deg_le_iff]
  intro T hT
  have hrank := (idealRemMon_spec I S).2.2 T hT
  exact le_trans (monRank_card_le_of_le hrank) (BoolPoly.card_le_deg hS)

theorem idealRem_one_of_one_not_mem {m : ℕ} {I : Ideal (BoolPoly m)}
    (h1 : (1 : BoolPoly m) ∉ I) : idealRem I 1 = 1 := by
  refine idealRem_eq_of_mem_and_isReduced (by rw [BoolPoly.add_self]; exact Ideal.zero_mem I) ?_
  intro S hS
  have hS0 : S = ∅ := by simpa using hS
  rw [hS0]
  exact not_isIdealReducible_empty_of_one_not_mem h1

theorem idealRem_supportedOn {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (U : Finset (Fin N)) (V : Finset (Fin m))
    (hUV : varsUnion spec U ⊆ V) {p : BoolPoly m} (hp : p.SupportedOn V) :
    (idealRem (pinIdeal spec y U) p).SupportedOn V := by
  let φ := substConstOutside V (fun _ => 0)
  let r := idealRem (pinIdeal spec y U) p
  have hr_mem : p + φ r ∈ pinIdeal spec y U := by
    have h1 : φ (p + r) ∈ pinIdeal spec y U := by
      refine Submodule.span_induction (p := fun h _ => φ h ∈ pinIdeal spec y U)
        ?_ ?_ ?_ ?_ (idealRem_sub_mem (pinIdeal spec y U) p)
      · rintro _ ⟨j, hjU, rfl⟩
        have hjV : (pinPoly spec.toPrinter y j).SupportedOn V :=
          BoolPoly.supportedOn_mono
            ((Finset.subset_biUnion_of_mem spec.vars hjU).trans hUV)
            (pinPoly_goldreich4_supportedOn spec y j)
        rw [substConstOutside_fix V _ hjV]
        exact Ideal.subset_span ⟨j, hjU, rfl⟩
      · rw [map_zero]; exact Ideal.zero_mem _
      · intro a b _ _ ha hb; rw [map_add]; exact Ideal.add_mem _ ha hb
      · intro c a _ ha; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha
    rwa [map_add, substConstOutside_fix V _ hp] at h1
  have hr_red : IsReduced (pinIdeal spec y U) (φ r) := fun S hS =>
    idealRem_isReduced (pinIdeal spec y U) p S (substConstOutside_zero_supp_subset V r hS)
  have hEq : r = φ r := idealRem_eq_of_mem_and_isReduced hr_mem hr_red
  change r.SupportedOn V
  rw [hEq]
  exact substConstOutside_supportedOn V (fun _ => 0) r

theorem idealRem_eq_of_irred_preserved {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) {U₁ U₂ : Finset (Fin N)} (hU12 : U₁ ⊆ U₂)
    (V : Finset (Fin m)) (hUV : varsUnion spec U₁ ⊆ V)
    (hPres : ∀ T : Finset (Fin m), T ⊆ V →
      IsIdealReducible (pinIdeal spec y U₂) T → IsIdealReducible (pinIdeal spec y U₁) T)
    {p : BoolPoly m} (hp : p.SupportedOn V) :
    idealRem (pinIdeal spec y U₂) p = idealRem (pinIdeal spec y U₁) p := by
  let r := idealRem (pinIdeal spec y U₁) p
  have hr_supp : r.SupportedOn V := idealRem_supportedOn spec y U₁ V hUV hp
  refine idealRem_eq_of_mem_and_isReduced
    (pinIdeal_mono spec y hU12 (idealRem_sub_mem (pinIdeal spec y U₁) p)) ?_
  intro T hT hred2
  exact idealRem_isReduced (pinIdeal spec y U₁) p T hT (hPres T (hr_supp T hT) hred2)

/-- **General Alekhnovich–Razborov `R`-Operator Soundness (`syzygyDegD_and_dualLinear_of_arOperator`):**
Any `ZMod 2`-linear operator `R : BoolPoly m →ₗ[ZMod 2] BoolPoly m` satisfying:
1. `R 1 = 1`;
2. `R (pinPoly G y i) = 0` for all `i` (when `2 ≤ D`);
3. `R (var v * p) = R (var v * R p)` for all `v` and all `p` with `p.deg + 1 ≤ D`;
immediately yields a `DualLinear m` pseudo-expectation `E(p) := (R p).coeff ∅` certifying
`IsEmpty (SyzygyDegDCert D G y)` AND both `SplitBranchTree` and `SplitBranchSyzygyTree` depth bounds! -/
theorem syzygyDegD_and_dualLinear_of_arOperator {D m N : ℕ}
    (G : QuadPrinter m N) (y : Fin N → ZMod 2)
    (R : BoolPoly m →ₗ[ZMod 2] BoolPoly m)
    (hOne : R 1 = 1)
    (hPin : 2 ≤ D → ∀ i : Fin N, R (pinPoly G y i) = 0)
    (hStep : ∀ (v : Fin m) (p : BoolPoly m), p.deg + 1 ≤ D →
      R (BoolPoly.var v * p) = R (BoolPoly.var v * R p)) :
    (∃ E : DualLinear m, E.evalMon ∅ = 1 ∧
      ∀ (i : Fin N) (S : Finset (Fin m)), S.card + 2 ≤ D →
        E.eval (BoolPoly.monomial S * pinPoly G y i) = 0) ∧
    IsEmpty (SyzygyDegDCert D G y) ∧
    (∀ t : SplitBranchTree G y, D < t.depth + 2) ∧
    (∀ (D₀ : ℕ) (t : SplitBranchSyzygyTree D₀ G y), D < D₀ + t.depth) := by
  have hAnnR : ∀ (i : Fin N) (S : Finset (Fin m)), S.card + 2 ≤ D →
      R (BoolPoly.monomial S * pinPoly G y i) = 0 := by
    intro i S
    induction S using Finset.induction_on with
    | empty =>
      intro hD
      simpa using hPin (by omega) i
    | @insert v S' hvNot ih =>
      intro hSD
      have hcard : (insert v S').card = S'.card + 1 := Finset.card_insert_of_notMem hvNot
      have hprod : BoolPoly.monomial (insert v S') * pinPoly G y i =
          BoolPoly.var v * (BoolPoly.monomial S' * pinPoly G y i) := by
        rw [← Finset.singleton_union, ← BoolPoly.monomial_mul_monomial, mul_assoc]; rfl
      have hdeg : (BoolPoly.monomial S' * pinPoly G y i).deg + 1 ≤ D := by
        have h1 := BoolPoly.deg_mul_le (BoolPoly.monomial S') (pinPoly G y i)
        have h2 := deg_pinPoly_le_two G y i
        rw [BoolPoly.deg_monomial] at h1
        omega
      rw [hprod, hStep v _ hdeg, ih (by omega), mul_zero, map_zero]
  let E : DualLinear m := ⟨fun S => (R (BoolPoly.monomial S)).coeff ∅⟩
  have hE_eval : ∀ p : BoolPoly m, E.eval p = (R p).coeff ∅ := fun p => by
    unfold DualLinear.eval
    conv_rhs => rw [BoolPoly.eq_sum_monomial p, map_sum, BoolPoly.coeff_sum]
  have hE1 : E.evalMon ∅ = 1 := by
    change (R (BoolPoly.monomial ∅)).coeff ∅ = 1
    rw [BoolPoly.monomial_empty, hOne]
    simp
  have hEann : ∀ (i : Fin N) (S : Finset (Fin m)), S.card + 2 ≤ D →
      E.eval (BoolPoly.monomial S * pinPoly G y i) = 0 := fun i S hSD => by
    rw [hE_eval, hAnnR i S hSD]
    simp
  have himp := syzygyDegD_impossible_of_pseudoExp E hE1 hEann
  exact ⟨⟨E, hE1, hEann⟩, himp.1, himp.2.1, himp.2.2⟩

/-- A `ZMod 2`-linear strict degree-dropping elimination map from `pinIdeal spec y U₂` to
`pinIdeal spec y U₁` over variable set `V₁`: fixes `BoolPoly(V₁)`, strictly drops the degree of
every monomial not supported on `V₁`, and maps `pinIdeal U₂` into `pinIdeal U₁`. -/
structure StrictDegDrop {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    (U₁ U₂ : Finset (Fin N)) (V₁ : Finset (Fin m)) where
  toLinearMap : BoolPoly m →ₗ[ZMod 2] BoolPoly m
  hFix : ∀ p : BoolPoly m, p.SupportedOn V₁ → toLinearMap p = p
  hDrop : ∀ S : Finset (Fin m), ¬ S ⊆ V₁ → (toLinearMap (BoolPoly.monomial S)).deg < S.card
  hIdeal : ∀ h : BoolPoly m, h ∈ pinIdeal spec y U₂ → toLinearMap h ∈ pinIdeal spec y U₁

/-- **Core Locality Theorem for `StrictDegDrop` (`irred_preserved_of_strictDegDrop`):**
Every `StrictDegDrop spec y U₁ U₂ V₁` unconditionally preserves graded-lex irreducibility on ALL
monomials `T ⊆ V₁`! -/
theorem irred_preserved_of_strictDegDrop {m N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q}
    {y : Fin N → ZMod 2} {U₁ U₂ : Finset (Fin N)} {V₁ : Finset (Fin m)}
    (Ψ : StrictDegDrop spec y U₁ U₂ V₁)
    {T : Finset (Fin m)} (hTV : T ⊆ V₁)
    (hred : IsIdealReducible (pinIdeal spec y U₂) T) :
    IsIdealReducible (pinIdeal spec y U₁) T := by
  obtain ⟨h, hhI, hTmem, hTmax⟩ := hred
  let h' := Ψ.toLinearMap h
  have hh'I : h' ∈ pinIdeal spec y U₁ := Ψ.hIdeal h hhI
  have hterm_lt : ∀ A ∈ h.supp.erase T, ∀ B ∈ (Ψ.toLinearMap (BoolPoly.monomial A)).supp,
      monRank B < monRank T := by
    intro A hA B hB
    have hAne : A ≠ T := (Finset.mem_erase.mp hA).1
    have hAmem : A ∈ h.supp := (Finset.mem_erase.mp hA).2
    have hAle : monRank A ≤ monRank T := hTmax A hAmem
    have hAlt : monRank A < monRank T :=
      lt_of_le_of_ne hAle (fun hEq => hAne (monRank_injective hEq))
    by_cases hAV : A ⊆ V₁
    · have hfix : Ψ.toLinearMap (BoolPoly.monomial A) = BoolPoly.monomial A :=
        Ψ.hFix _ (fun U hU => by
          have hUA : U = A := by simpa [BoolPoly.monomial] using hU
          rw [hUA]; exact hAV)
      rw [hfix] at hB
      have hBA : B = A := by simpa [BoolPoly.monomial] using hB
      rwa [hBA]
    · have hdeg := Ψ.hDrop A hAV
      have hBcard : B.card < A.card := lt_of_le_of_lt (BoolPoly.card_le_deg hB) hdeg
      have hAcard : A.card ≤ T.card := monRank_card_le_of_le hAle
      exact monRank_lt_of_card_lt (lt_of_lt_of_le hBcard hAcard)
  have hdecomp : h' = BoolPoly.monomial T +
      ∑ A ∈ h.supp.erase T, Ψ.toLinearMap (BoolPoly.monomial A) := by
    dsimp only [h']
    conv_lhs => rw [BoolPoly.eq_sum_monomial h, map_sum, ← Finset.add_sum_erase _ _ hTmem]
    have hfixT : Ψ.toLinearMap (BoolPoly.monomial T) = BoolPoly.monomial T :=
      Ψ.hFix _ (fun U hU => by
        have hUT : U = T := by simpa [BoolPoly.monomial] using hU
        rw [hUT]; exact hTV)
    rw [hfixT]
  refine ⟨h', hh'I, ?_, ?_⟩
  · rw [← coeff_ne_zero_iff, hdecomp, BoolPoly.coeff_add, BoolPoly.coeff_monomial, BoolPoly.coeff_sum]
    simp only [↓reduceIte]
    have h0 : (∑ A ∈ h.supp.erase T, (Ψ.toLinearMap (BoolPoly.monomial A)).coeff T) = 0 := by
      refine Finset.sum_eq_zero fun A hA => ?_
      rw [BoolPoly.coeff_eq_zero_iff]
      intro hT_in
      have := hterm_lt A hA T hT_in
      omega
    rw [h0, add_zero]
    decide
  · intro B hB
    rw [hdecomp] at hB
    have hsym : B ∈ symmDiff (BoolPoly.monomial T).supp
        (∑ A ∈ h.supp.erase T, Ψ.toLinearMap (BoolPoly.monomial A)).supp := hB
    rw [Finset.mem_symmDiff] at hsym
    rcases hsym with ⟨hB1, _⟩ | ⟨hB2, _⟩
    · have hBT : B = T := by simpa [BoolPoly.monomial] using hB1
      rw [hBT]
    · have hcoeff := (coeff_ne_zero_iff _ _).mpr hB2
      rw [BoolPoly.coeff_sum] at hcoeff
      have hex : ∃ A ∈ h.supp.erase T, (Ψ.toLinearMap (BoolPoly.monomial A)).coeff B ≠ 0 := by
        by_contra hall; push Not at hall; exact hcoeff (Finset.sum_eq_zero hall)
      obtain ⟨A, hA, hAB⟩ := hex
      exact le_of_lt (hterm_lt A hA B ((coeff_ne_zero_iff _ _).mp hAB))

/-- 3-unique-variable pigeonhole: whenever `2 * W.card < (spec.uniqueVars W \ S).card`, some
pin `i ∈ W` has `≥ 3` variables outside `S ∪ varsUnion spec (W.erase i)`. -/
theorem goldreich4_three_unique_pigeonhole {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (S : Finset (Fin m)) (W : Finset (Fin N))
    (hgt : 2 * W.card < (spec.uniqueVars W \ S).card) :
    ∃ i ∈ W, 3 ≤ (spec.vars i \ (S ∪ varsUnion spec (W.erase i))).card := by
  have hsum : (spec.uniqueVars W \ S).card =
      ∑ i ∈ W, ((spec.uniqueVars W \ S).filter fun v => v ∈ spec.vars i).card := by
    rw [Finset.card_eq_sum_ones]
    have heach : ∀ v ∈ spec.uniqueVars W \ S,
        (1 : ℕ) = ∑ i ∈ W, if v ∈ spec.vars i then 1 else 0 := by
      intro v hv
      have hc1 : (W.filter fun i => v ∈ spec.vars i).card = 1 :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
      rw [← Finset.card_filter, hc1]
    rw [Finset.sum_congr rfl heach, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.card_filter]
  have hex_i : ∃ i ∈ W, 3 ≤ ((spec.uniqueVars W \ S).filter fun v => v ∈ spec.vars i).card := by
    by_contra hall
    push Not at hall
    have hle : (spec.uniqueVars W \ S).card ≤ 2 * W.card := by
      rw [hsum]
      calc (∑ i ∈ W, ((spec.uniqueVars W \ S).filter fun v => v ∈ spec.vars i).card)
          ≤ ∑ _ ∈ W, 2 := Finset.sum_le_sum fun i hi => Nat.le_of_lt_succ (hall i hi)
        _ = 2 * W.card := by simp [mul_comm]
    omega
  obtain ⟨i, hiW, hi3⟩ := hex_i
  have hsub : (spec.uniqueVars W \ S).filter (fun v => v ∈ spec.vars i) ⊆
      spec.vars i \ (S ∪ varsUnion spec (W.erase i)) := by
    intro v hv
    have hvSdiff := (Finset.mem_filter.mp hv).1
    have hvUniq := (Finset.mem_sdiff.mp hvSdiff).1
    have hvNotS := (Finset.mem_sdiff.mp hvSdiff).2
    have hvVi := (Finset.mem_filter.mp hv).2
    refine Finset.mem_sdiff.mpr ⟨hvVi, fun hmem => ?_⟩
    rcases Finset.mem_union.mp hmem with hvS | hvNbr
    · exact hvNotS hvS
    · rcases Finset.mem_biUnion.mp hvNbr with ⟨j, hjErase, hvj⟩
      rcases Finset.mem_erase.mp hjErase with ⟨hji, hjW⟩
      have hc1 : (W.filter fun r => v ∈ spec.vars r).card = 1 := (Finset.mem_filter.mp hvUniq).2
      have hmem_j : j ∈ W.filter fun r => v ∈ spec.vars r := Finset.mem_filter.mpr ⟨hjW, hvj⟩
      have hmem_i : i ∈ W.filter fun r => v ∈ spec.vars r := Finset.mem_filter.mpr ⟨hiW, hvVi⟩
      exact hji (Finset.card_le_one.mp (le_of_eq hc1) j hmem_j i hmem_i)
  exact ⟨i, hiW, le_trans hi3 (Finset.card_le_card hsub)⟩

end Section3AROperatorAndBounty4B


end AlgebraicRigidityIPS.QuadraticClosure
