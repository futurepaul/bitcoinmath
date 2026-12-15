module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public section
noncomputable section
namespace RhoFloor.Track85.Crofton
open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V]

def separates (a s : Finset V) : Prop := (∃ i ∈ a, i ∈ s) ∧ ∃ j ∈ a, j ∉ s

instance (a s : Finset V) : Decidable (separates a s) := by unfold separates; infer_instance

def cuts (a : Finset V) := univ.filter (separates a)

def fibre (f : V → ℝ) (s : Finset V) : Set ℝ :=
  {t | univ.filter (fun i => f i < t) = s}

theorem interval (f : V → ℝ) {s : Finset V} (hs : s.Nonempty) (hc : sᶜ.Nonempty) :
    fibre f s = Set.Ioc (s.sup' hs f) (sᶜ.inf' hc f) := by
  ext t
  simp only [fibre,Set.mem_ofPred_eq,Finset.ext_iff,mem_filter,mem_univ,true_and,
    Set.mem_Ioc,sup'_lt_iff,le_inf'_iff,mem_compl]
  constructor
  · intro h
    exact ⟨fun i hi => (h i).mpr hi, fun i hi => le_of_not_gt (fun h' => hi ((h i).mp h'))⟩
  rintro ⟨l,r⟩ i
  exact ⟨fun h => by_contra fun hi => (not_lt.mpr (r i hi)) h,l i⟩

private theorem both {s a : Finset V} (h : s ∈ cuts a) : s.Nonempty ∧ sᶜ.Nonempty := by
  obtain ⟨_,⟨i,_,hi⟩,j,_,hj⟩ := mem_filter.mp h
  exact ⟨⟨i,hi⟩,j,mem_compl.mpr hj⟩

theorem threshold (f : V → ℝ) (a : Finset V) (ha : a.Nonempty) :
    a.sup' ha f - a.inf' ha f = ∑ s ∈ cuts a, volume.real (fibre f s) := by
  have eq : (⋃ s ∈ cuts a, fibre f s) = Set.Ioc (a.inf' ha f) (a.sup' ha f) := by
    ext t
    simp only [Set.mem_iUnion,fibre,Set.mem_ofPred_eq,Set.mem_Ioc,inf'_lt_iff,le_sup'_iff]
    constructor
    · rintro ⟨s,hs,rfl⟩
      simpa [cuts,separates] using hs
    rintro h
    exact ⟨_,by simpa [cuts,separates] using h,rfl⟩
  obtain ⟨i,hi⟩ := ha
  rw [← Real.volume_real_Ioc_of_le ((inf'_le f hi).trans (le_sup' f hi)),← eq]
  apply measureReal_biUnion_finset
  · intro s _ u _ h
    exact Set.disjoint_left.mpr fun _ h₁ h₂ => h (Eq.trans (Eq.symm h₁) h₂)
  · intro s hs
    rw [interval f (both hs).1 (both hs).2]
    exact measurableSet_Ioc
  intro s hs
  rw [interval f (both hs).1 (both hs).2,Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (p : V → E)

def project (g : E) (i : V) : ℝ := ⟪p i, g⟫

omit [Fintype V] in
private theorem extrema (s : Finset V) (hs : s.Nonempty) :
    Integrable (fun g => s.sup' hs (project p g)) (stdGaussian E) ∧
    Integrable (fun g => s.inf' hs (project p g)) (stdGaussian E) := by
  have h (i : V) : Integrable (fun g => project p g i) (stdGaussian E) :=
    (innerSL ℝ (p i)).integrable_comp IsGaussian.integrable_id
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using And.intro (h i) (h i)
  | cons i s hi hs ih =>
    simp only [cons_eq_insert,sup'_insert hs,inf'_insert hs]
    exact ⟨(h i).sup ih.1,(h i).inf ih.2⟩

def weight (s : Finset V) :=
  Real.sqrt (2 * Real.pi) / 2 *
    ∫ g, volume.real (fibre (project p g) s) ∂stdGaussian E

def width (a : Finset V) (ha : a.Nonempty) :=
  Real.sqrt (2 * Real.pi) / 2 *
    ∫ g, (a.sup' ha (project p g) - a.inf' ha (project p g)) ∂stdGaussian E

omit [DecidableEq V] [BorelSpace E] in
theorem nonnegative (s : Finset V) : 0 ≤ weight p s :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => measureReal_nonneg)

theorem hypergraph (a : Finset V) (ha : a.Nonempty) :
    width p a ha = ∑ s ∈ cuts a, weight p s := by
  unfold width weight
  simp_rw [threshold _ a ha]
  rw [integral_finsetSum, mul_sum]
  intro s hs
  obtain ⟨u,v⟩ := both hs
  simp_rw [interval _ u v, Real.volume_real_Ioc]
  exact ((extrema p _ v).2.sub (extrema p _ u).1).sup (integrable_const 0)

/-- Every homogeneous cut inequality transfers to Gaussian widths with
the same coefficients. Negative coefficients may encode the demand side. -/
theorem pricing {I : Type} [Fintype I] (a : I → Finset V)
    (ha : ∀ i, (a i).Nonempty) (r : I → ℝ)
    (cut : ∀ s, 0 ≤ ∑ i, if separates (a i) s then r i else 0) :
    0 ≤ ∑ i, r i * width p (a i) (ha i) := by
  simp_rw [hypergraph,cuts,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_nonneg
  intro s _
  simpa only [sum_mul,ite_mul,zero_mul] using mul_nonneg (cut s) (nonnegative p s)

theorem rectangle (w l d m : ℝ) :
    (d-l)*m + (d-w)*(2*m) + 4*((w+l-d)/2)*m = (l+d)*m := by ring

end RhoFloor.Track85.Crofton
