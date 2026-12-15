module

public import RhoFloor.Frontier.Track78Lattice

/-! A class of integral ideals as points in a complex lattice, up to the sign action. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track78
open NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open Ideal Filter Submodule QuadraticAlgebra
open scoped nonZeroDivisors Topology

variable {D : ℕ} (h : Fundamental D)

abbrev NI (D : ℕ) := (Ideal (𝓞 (K D)))⁰
abbrev Cl (D : ℕ) := ClassGroup (𝓞 (K D))

def classCount (C : Cl D) (s : ℝ) : ℕ :=
  Nat.card {I : NI D // absNorm I.val ≤ s ∧ ClassGroup.mk0 I = C}

def latticeIdeal (h : Fundamental D) (J : NI D) : Ideal (Order D) :=
  Ideal.comap (orderEquiv h).toRingHom J.val

def place (D : ℕ) : InfinitePlace (K D) := Classical.arbitrary _

def embedding (h : Fundamental D) : Order D →+* ℂ :=
  (place D).embedding.comp ((algebraMap (𝓞 (K D)) (K D)).comp (orderEquiv h).toRingHom)

def mixed (h : Fundamental D) : Order D →+* mixedSpace (K D) :=
  (mixedEmbedding (K D)).comp ((algebraMap (𝓞 (K D)) (K D)).comp (orderEquiv h).toRingHom)

theorem mixed_inj : Function.Injective (mixed h) :=
  (mixedEmbedding_injective (K D)).comp
    (RingOfIntegers.coe_injective.comp (orderEquiv h).injective)

theorem mixed_norm (x : Order D) :
    mixedEmbedding.norm (mixed h x) = ‖embedding h x‖ ^ 2 := by
  have ht := nrRealPlaces_eq_zero_iff.mp (real_places h)
  have hc : Fintype.card (InfinitePlace (K D)) = 1 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, real_places h, complex_places h]
  let y : K D := orderEquiv h x
  change mixedEmbedding.norm (mixedEmbedding (K D) y) = ‖(place D).embedding y‖ ^ 2
  rw [norm_eq_norm, ← prod_eq_abs_norm, norm_embedding_eq]
  have e (w : InfinitePlace (K D)) : w = place D :=
    (Fintype.card_le_one_iff_subsingleton.mp hc.le).elim _ _
  simp_rw [IsTotallyComplex.mult_eq, e]
  simp [hc]

theorem omega_bound : ‖embedding h ω‖ ≤ Real.sqrt D := by
  have he : ‖embedding h ω‖ ^ 2 = |((QuadraticAlgebra.norm (ω : Order D) : ℤ) : ℝ)| := by
    rw [← mixed_norm]
    change mixedEmbedding.norm (mixedEmbedding (K D) (orderEquiv h ω)) = _
    rw [norm_eq_norm, ← Algebra.coe_norm_int, Algebra.norm_eq_of_algEquiv,
      Algebra.norm_quadraticAlgebra_apply]
    simp
  apply Real.le_sqrt_of_sq_le
  rw [he, ← Int.cast_abs]
  norm_cast
  rw [QuadraticAlgebra.norm_def]
  simp [coeff]
  have := h.large
  rw [abs_le]
  constructor <;> omega

theorem mixed_mem (J : NI D) (x : Order D) :
    mixed h x ∈ idealSet (K D) J ↔ x ∈ latticeIdeal h J ∧ x ≠ 0 := by
  rw [mem_idealSet]
  constructor
  · rintro ⟨he,y,hy,hy'⟩
    have ey : y = orderEquiv h x :=
      RingOfIntegers.coe_injective (mixedEmbedding_injective (K D) hy')
    subst y
    refine ⟨hy, fun hx ↦ ?_⟩
    have := norm_pos_of_mem he
    rw [mixed_norm, hx, map_zero, _root_.norm_zero] at this
    norm_num at this
  · rintro ⟨hx,hne⟩
    refine ⟨⟨?_, ?_⟩, orderEquiv h x, hx, rfl⟩
    · intro i
      have hi := i.isLt
      simp [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces,
        real_places h, complex_places h] at hi
    · change mixedEmbedding.norm (mixed h x) ≠ 0
      intro he
      have hz : mixed h x = 0 := (norm_eq_zero_iff' (x := mixed h x)
        ⟨(orderEquiv h x : K D), rfl⟩).mp he
      exact hne (mixed_inj h (hz.trans (map_zero _).symm))

theorem class_principal {C : Cl D} {J : NI D} (hJ : ClassGroup.mk0 J = C⁻¹) (s : ℝ) :
    classCount C s =
      Nat.card {I : NI D // J.val ∣ I.val ∧ IsPrincipal I.val ∧
        absNorm I.val ≤ s * absNorm J.val} := by
  simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
  refine Nat.card_congr ?_
  refine ((Equiv.dvd J).subtypeEquiv fun I ↦ ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun I : NI D ↦ J ∣ I) _)
  rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
  simp_rw [Equiv.dvd_apply, Submonoid.coe_mul, ← Submonoid.mul_def, _root_.map_mul, hJ,
    inv_mul_eq_one, Nat.cast_mul, mul_comm s, eq_comm, and_comm, and_congr_left_iff]
  exact fun _ ↦
    (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J))).symm

theorem point_count {C : Cl D} {J : NI D} (hJ : ClassGroup.mk0 J = C⁻¹)
    {r : ℝ} (hr : 0 ≤ r) :
    Nat.card (points (latticeIdeal h J) (embedding h) r) - 1 =
      classCount C (r^2 / absNorm J.val) * 2 := by
  have hm : (absNorm J.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (absNorm_ne_zero_of_nonZeroDivisors J)
  let S := points (latticeIdeal h J) (embedding h) r
  have hz : 0 ∈ S := ⟨Ideal.zero_mem _, by simpa using hr⟩
  have he := card_isPrincipal_dvd_norm_le (K D) J (r^2)
  rw [torsion_two h] at he
  rw [class_principal hJ, div_mul_cancel₀ _ hm, he]
  change S.ncard - 1 = _
  rw [← Set.ncard_sdiff_singleton_of_mem hz]
  let g : ↥(S \ {0}) → {a : idealSet (K D) J // mixedEmbedding.norm a.val ≤ r^2} :=
    fun x ↦ ⟨⟨mixed h x.val, (mixed_mem h J x.val).mpr ⟨x.property.1.1,x.property.2⟩⟩,
      by rw [mixed_norm]; exact pow_le_pow_left₀ (norm_nonneg _) x.property.1.2 _⟩
  refine Nat.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)
  · intro x y e
    exact Subtype.ext (mixed_inj h (congrArg (fun a ↦ a.val.val) e))
  · rintro ⟨⟨a,ha⟩,he⟩
    obtain ⟨_,y,_,hy⟩ := mem_idealSet.mp ha
    obtain ⟨x,rfl⟩ := (orderEquiv h).surjective y
    change mixed h x = a at hy
    subst a
    obtain ⟨hx,hne⟩ := (mixed_mem h J x).mp ha
    change mixedEmbedding.norm (mixed h x) ≤ r^2 at he
    rw [mixed_norm] at he
    exact ⟨⟨x,⟨hx,le_of_sq_le_sq he hr⟩,hne⟩,rfl⟩

end RhoFloor.Frontier.Track78
