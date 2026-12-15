module

public import RhoFloor.Frontier.Track83Walsh

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

open scoped Classical
variable {ι J : Type} [Fintype ι] [Fintype J]

theorem signed_cubic (G : Cube ι → Cube J) (p : J → ι) (b : J → Bool)
    (f : J → Cube ι → Bool) (hf : ∀ i, Cylinder 3 (f i))
    (hG : ∀ i x, G x i = (x (p i) ^^ b i ^^ f i x))
    (hn : Fintype.card ι < Fintype.card J) :
    ∃ S : Finset J, S.card = 2 ∧ 1/2 ≤ bias G S := by
  obtain ⟨i,j,hij,hp⟩ := Fintype.exists_ne_map_eq_of_card_lt p hn
  refine ⟨{i,j},by simp [hij],collision hij (hG i) (hp.symm ▸ hG j) ?_⟩
  linarith only [cylinder_mass (hf i),cylinder_mass (hf j),
    Nat.cast_nonneg (α := ℚ) (weight (fun x => f i x && f j x))]

omit [Fintype J] in
private theorem partition_four (S : Finset J) (hs : S.card = 4)
    (f : J → Cube ι → Bool) (hf : ∀ i, Cylinder 2 (f i))
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x, f i x = true → f j x ≠ true) :
    ∀ x, ∏ i ∈ S, sign (f i x) = -1 := by
  let w (x : Cube ι) (i : J) := ((f i x).toNat:ℚ)
  have hu (x : Cube ι) (i : J) (hi : i ∈ S) (h : f i x = true) :
      ∀ j ∈ S, j ≠ i → f j x = false := fun j hj he =>
    Bool.eq_false_iff.mpr (hd i hi j hj he.symm x h)
  have ht (x : Cube ι) (_ : x ∈ univ) : ∑ i ∈ S, w x i ≤ 1 := by
    by_cases h : ∃ i ∈ S, f i x = true
    · obtain ⟨i,hi,h⟩ := h
      rw [sum_eq_single_of_mem i hi (fun j hj he => by simp [w,hu x i hi h j hj he])]
      simp [w,h]
    push Not at h
    rw [sum_eq_zero (fun i hi => by simp [w,Bool.eq_false_iff.mpr (h i hi)])]
    norm_num
  have he : ∑ x, ∑ i ∈ S, w x i = ∑ _x : Cube ι, (1:ℚ) := by
    rw [sum_comm]
    have hw (i : J) : ∑ x, w x i = mass ι/4 := by
      have h := cylinder_mass (hf i)
      simp only [weight,Nat.cast_sum] at h
      unfold w
      linarith
    simp_rw [hw]
    rw [sum_const,hs,nsmul_eq_mul,sum_const,card_univ,nsmul_eq_mul]
    unfold mass; norm_num; ring
  intro x
  have e := (sum_eq_sum_iff_of_le ht).mp he x (mem_univ _)
  by_cases h : ∃ i ∈ S, f i x = true
  · obtain ⟨i,hi,h⟩ := h
    rw [prod_eq_single_of_mem i hi (fun j hj he => by simp [hu x i hi h j hj he,sign])]
    simp [h,sign]
  push Not at h
  rw [sum_eq_zero (fun i hi => by simp [w,Bool.eq_false_iff.mpr (h i hi)])] at e
  contradiction

theorem signed_quadratic (G : Cube ι → Cube J) (p : J → ι) (b : J → Bool)
    (f : J → Cube ι → Bool) (hf : ∀ i, Cylinder 2 (f i))
    (hG : ∀ i x, G x i = (x (p i) ^^ b i ^^ f i x))
    (hn : 3*Fintype.card ι < Fintype.card J) :
    (∃ S : Finset J, S.card = 2 ∧ 1/4 ≤ bias G S) ∨
    (∃ S : Finset J, S.card = 4 ∧ bias G S = 1) := by
  obtain ⟨a,_,ha⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := univ) (t := univ) (f := p) (n := 3) (fun _ _ => mem_univ _)
    (by rw [card_univ,card_univ,mul_comm]; exact hn)
  obtain ⟨S,sub,hs⟩ := exists_subset_card_eq (show 4 ≤ _ from ha)
  have hp (i) (hi : i ∈ S) : p i = a := (mem_filter.mp (sub hi)).2
  by_cases h : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∃ x, f i x = true ∧ f j x = true
  · obtain ⟨i,hi,j,hj,hij,x,hx,hy⟩ := h
    refine Or.inl ⟨{i,j},by simp [hij],collision hij
      (p := a) (f := f i) (g := f j) (a := b i) (b := b j)
      (fun x => by rw [hG,hp i hi]) (fun x => by rw [hG,hp j hj]) ?_⟩
    linarith only [cylinder_mass (hf i),cylinder_mass (hf j),overlap (hf i) (hf j) hx hy]
  push Not at h
  have hh := partition_four S hs f hf h
  have e (x : Cube ι) : ∏ i ∈ S, sign (G x i) = -(∏ i ∈ S, sign (b i)) := by
    have eq (i) (hi : i ∈ S) :
        sign (G x i) = sign (x a)*sign (b i)*sign (f i x) := by
      rw [hG,hp i hi,Atlas.signed_xor,Atlas.signed_xor]
    rw [prod_congr rfl (eq · ·),prod_mul_distrib,prod_mul_distrib,prod_const,hs,hh]
    rw [show 4 = 2*2 from rfl,pow_mul,sign_square]; ring
  refine Or.inr ⟨S,hs,?_⟩
  rw [bias,div_eq_iff (mass_pos ι).ne']
  simp_rw [e]
  have hz : (∏ i ∈ S, sign (b i))^2 = 1 := by rw [← prod_pow]; simp [sign_square]
  rcases sq_eq_one_iff.mp hz with h|h <;> simp [mass,h]
