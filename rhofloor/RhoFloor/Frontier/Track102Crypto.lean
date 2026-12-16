module
public import RhoFloor.Frontier.Track102Products

@[expose] public section
noncomputable section
namespace RhoFloor.Track102
open Finset Module Filter
open scoped BigOperators Classical
variable {V W : Type} [AddCommGroup V] [Module Bit V] [AddCommGroup W] [Module Bit W]

theorem row_complement (A : V →ₗ[Bit] W) (b : Dual Bit V)
    (outside : ¬ ∃ a : Dual Bit W, a.comp A = b) :
    ∃ v, A v = 0 ∧ b v = 1 := by
  by_contra! h
  have sub : A.rangeRestrict.ker ≤ b.ker := by
    rw [LinearMap.ker_rangeRestrict]
    intro x hx
    exact (by decide : ∀ i : Bit, i ≠ 1 → i = 0) _ (h x hx)
  let L := A.rangeRestrict.liftOfSurjective A.surjective_rangeRestrict ⟨b,sub⟩
  obtain ⟨a,ha⟩ := L.exists_extend
  apply outside
  refine ⟨a,LinearMap.ext fun x => ?_⟩
  change (a.comp A.range.subtype) (A.rangeRestrict x) = _
  rw [ha]
  simp [L]

theorem fixed_key_balance [Fintype V] (A : V →ₗ[Bit] W) (b : Dual Bit V)
    (outside : ¬ ∃ a : Dual Bit W, a.comp A = b) (F : W → Bit) :
    ∑ x, χ (F (A x) + b x) = 0 := by
  obtain ⟨v,hv,bv⟩ := row_complement A b outside
  let g := fun x => χ (F (A x)+b x)
  have h := Fintype.sum_equiv (Equiv.addRight v) (fun x => -g x) g (by
    intro x
    simp [g,hv,bv,sign_add,show χ 1 = -1 by simp [χ,phase]])
  rw [sum_neg_distrib] at h
  change ∑ x, g x = 0
  linarith

theorem hash_collision [Fintype V] [Fintype (Dual Bit V)] (ℓ q : ℕ)
    (x : Fin q → V) (inj : Function.Injective x) :
    (𝔼 a : Fin ℓ → Dual Bit V,
      if ∃ i j, i < j ∧ ∀ t, a t (x i) = a t (x j) then (1:ℝ) else 0) ≤
      (q.choose 2 : ℝ) / 2^ℓ := by
  let S := (univ ×ˢ univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2)
  let c := fun (a : Fin ℓ → Dual Bit V) (p : Fin q × Fin q) =>
    ∏ t, if a t (x p.1-x p.2) = 0 then (1:ℝ) else 0
  have each (p : Fin q × Fin q) (hp : p ∈ S) : (𝔼 a, c a p) ≤ (1/2:ℝ)^ℓ :=
    (fair_masks _ (sub_ne_zero.mpr (inj.ne (mem_filter.mp hp).2.ne)) ℓ).le
  apply le_trans (b := 𝔼 a, ∑ p ∈ S, c a p)
  · apply expect_le_expect
    intro a _
    have pos (p : Fin q × Fin q) (_ : p ∈ S) : 0 ≤ c a p :=
      prod_nonneg fun _ _ => by split <;> norm_num
    split_ifs with hit
    · obtain ⟨i,j,hij,eq⟩ := hit
      have good : (i,j) ∈ S := by simp [S,hij]
      exact le_trans (by simp [c,eq]) (single_le_sum pos good)
    exact sum_nonneg pos
  rw [expect_sum_comm]
  have h := sum_le_card_nsmul _ _ _ each
  have e : S.card = q.choose 2 := by unfold S; rw [card_product_filter_lt,card_univ,Fintype.card_fin]
  simpa [e,nsmul_eq_mul,div_eq_mul_inv] using h

theorem affine_four (a : Dual Bit V) (b : Bit) (x u v : V) :
    (a x+b)+(a (x+u)+b)+(a (x+v)+b)+(a (x+u+v)+b) = 0 ∧
    #{z : Bit × Bit × Bit × Bit | z.1+z.2.1+z.2.2.1+z.2.2.2 = 0} = 8 := by
  constructor
  · simp only [map_add]
    exact (by decide : ∀ w i j c : Bit, w+c+(w+i+c)+(w+j+c)+(w+i+j+c) = 0) _ _ _ _
  decide

theorem transcript_image (n s Δ : ℕ) (A : Cube (n+s) →ₗ[Bit] Cube (n+Δ))
    (onto : Function.Surjective A) (ok : Cube (n+s) → Prop) (y : Cube (n+Δ)) :
    Δ ≤ s ∧ Nat.card {x // A x = y} = 2^(s-Δ) ∧
      ∃ x₀, A x₀ = y ∧ ((∃ x, A x = y ∧ ok x) ↔ ∃ u : A.ker, ok (x₀+u)) := by
  obtain ⟨x,hx⟩ := onto y
  have dim := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at dim
  simp only [Cube,finrank_pi,Fintype.card_fin] at dim
  change n + Δ + finrank Bit A.ker = n+s at dim
  let shift : A.ker ≃ {z // A z = y} :=
    { toFun := fun u => ⟨x+u,by rw [map_add,hx,LinearMap.mem_ker.mp u.property,add_zero]⟩
      invFun := fun z => ⟨z-x,by rw [LinearMap.mem_ker,map_sub,hx,z.property,sub_self]⟩
      left_inv := by intro u; ext; simp
      right_inv := by intro z; ext; simp }
  refine ⟨by omega,?_,x,hx,?_⟩
  · rw [← Nat.card_congr shift,Module.natCard_eq_pow_finrank (K := Bit),
      Nat.card_eq_fintype_card,show Fintype.card Bit = 2 from ZMod.card 2,
      show finrank Bit A.ker = s-Δ by omega]
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨shift.symm ⟨z,hz⟩,by change ok (x+(z-x)); simpa⟩
  rintro ⟨u,hu⟩
  exact ⟨_,(shift u).property,hu⟩

theorem image_fraction (n Δ : ℕ) (G : Cube n → Cube (n+Δ)) :
    (univ.image G).card * 2^Δ ≤ Fintype.card (Cube (n+Δ)) := by
  apply le_trans (Nat.mul_le_mul_right _ card_image_le)
  simp [Cube,Bit,ZMod.card,pow_add]

def rates (secure : ℕ → ℕ → Prop) : Set ℝ :=
  {c | ∀ᶠ n in atTop, ∃ s, secure n s ∧ (s:ℝ) ≤ c*n}

theorem security_limit (secure : ℕ → ℕ → Prop) (α : ℝ)
    (necessary : ∀ᶠ n in atTop, ∀ s, secure n s → α*n ≤ s)
    (construction : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ s, secure n s ∧ (s:ℝ) ≤ (α+ε)*n) :
    IsGLB (rates secure) α := by
  constructor
  · intro c hc
    obtain ⟨n,⟨s,hs,bill⟩,low,hn⟩ := (Filter.Eventually.and hc
      (necessary.and (eventually_gt_atTop 0))).exists
    exact le_of_mul_le_mul_right ((low s hs).trans bill) (by positivity : (0:ℝ)<n)
  intro c hc
  by_contra! h
  have e := hc (show α+(c-α)/2 ∈ rates secure from construction _ (by linarith))
  linarith

theorem prf_infimum (secure : ℕ → ℕ → Prop) (core width : ℕ → ℕ)
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (core (width n):ℝ) ≤ ε*n)
    (hash_reduction : ∀ᶠ n in atTop, secure n (core (width n))) :
    IsGLB (rates secure) 0 := by
  apply security_limit
  · filter_upwards with n s _
    simp
  intro ε h
  filter_upwards [small ε h,hash_reduction] with n c s
  exact ⟨_,s,by simpa using c⟩

theorem prg_infimum (secure : ℕ → ℕ → Prop) (α : ℝ) (ℓ Δ outputs : ℕ → ℕ)
    (rounding : ∀ n, α*n ≤ Δ n ∧ (Δ n:ℝ) ≤ α*n+1)
    (enumeration : ∀ᶠ n in atTop, ∀ s, secure n s → Δ n ≤ s)
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (ℓ n:ℝ)+1 ≤ ε*n)
    (stretch : ∀ᶠ n in atTop, ℓ n ≤ n ∧ ℓ n + Δ n ≤ outputs (ℓ n))
    (p5_reduction : ∀ᶠ n in atTop, ℓ n ≤ n → ℓ n + Δ n ≤ outputs (ℓ n) →
      ∃ s, secure n s ∧ s ≤ ℓ n + Δ n) :
    IsGLB (rates secure) α := by
  apply security_limit
  · filter_upwards [enumeration] with n h s hs
    exact (rounding n).1.trans (by exact_mod_cast h s hs)
  intro ε e
  filter_upwards [small ε e,stretch,p5_reduction] with n h t red
  obtain ⟨s,hs,bill⟩ := red t.1 t.2
  have le : (s:ℝ) ≤ ℓ n + (Δ n:ℝ) := by exact_mod_cast bill
  exact ⟨s,hs,by linarith [(rounding n).2]⟩

end RhoFloor.Track102
