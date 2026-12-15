module

public import RhoFloor.Frontier.Track79Fibers

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

variable {V : Type} [AddCommGroup V] [Module Bit V] [Fintype V]
  {I : Type} [Fintype I]

def coeff (S : Finset V) := Real.sqrt (S.card : ℝ) / Real.sqrt (Fintype.card V)
def vector (f : BoolFn V) (S : Finset V) (x : V) : ℝ :=
  (cut S f x : ℝ) / Real.sqrt S.card

omit [AddCommGroup V] [Module Bit V] in
theorem coeff_sq (S : Finset V) : coeff S ^ 2 = (fraction S : ℝ) := by
  simp [coeff,fraction,div_pow]

omit [AddCommGroup V] [Module Bit V] [Fintype V] in
theorem vector_unit (f : BoolFn V) {S : Finset V} (hs : S.Nonempty) :
    ∑ x ∈ S, vector f S x ^ 2 = 1 := by
  classical
  have h : 0 < S.card := card_pos.mpr hs
  unfold vector
  rw [show (fun x => ((cut S f x : ℝ) / Real.sqrt S.card)^2) =
      fun x => ((cut S f x ^ 2 : ℚ) : ℝ) / S.card by funext x; simp [div_pow]]
  calc
    _ = ∑ _x ∈ S, (1:ℝ) / S.card := sum_congr rfl fun x hx => by simp [cut,hx]
    _ = 1 := by simp [h.ne']

omit [AddCommGroup V] [Module Bit V] in
theorem component (f : BoolFn V) (S : Finset V) (x : V) :
    coeff S * vector f S x = (cut S f x : ℝ) / Real.sqrt (Fintype.card V) := by
  classical
  by_cases h : x ∈ S
  · have hp : 0 < S.card := card_pos.mpr ⟨_,h⟩
    unfold coeff vector
    field_simp
  · simp [vector,cut,h]

omit [AddCommGroup V] [Module Bit V] [Fintype I] in
theorem orthogonal (f : BoolFn V) (t : V → I) {i j : I} (hne : i ≠ j) :
    ∑ x, vector f (part t i) x * vector f (part t j) x = 0 := by
  classical
  apply sum_eq_zero
  intro x _
  by_cases hx : t x = i
  · simp [vector,cut,hx,hne]
  · simp [vector,cut,hx]

omit [AddCommGroup V] [Module Bit V] in
theorem reconstruct (f : BoolFn V) (t : V → I) (x : V) :
    ∑ i, coeff (part t i) * vector f (part t i) x = phaseState f x := by
  classical
  simp [component,cut,phaseState,← sum_div,← Rat.cast_sum]

omit [AddCommGroup V] [Module Bit V] in
theorem overlap (f : BoolFn V) (S : Finset V) :
    (∑ x, vector f S x * phaseState f x)^2 = (fraction S : ℝ) := by
  classical
  have he (x : V) : vector f S x * phaseState f x =
      if x ∈ S then (1:ℝ) / (Real.sqrt S.card * Real.sqrt (Fintype.card V)) else 0 := by
    rw [vector,phaseState,div_mul_div_comm]
    by_cases hx : x ∈ S
    · simp only [cut,hx,↓reduceIte,← Rat.cast_mul,sign_mul,Rat.cast_one]
    · simp [cut,hx]
  simp only [he,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
    mul_one_div,div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),fraction]
  push_cast
  by_cases h : S.card = 0
  · simp [h]
  field_simp

omit [Module Bit V] in
theorem extent (t : V → I) : (∑ i, coeff (part t i))^2 ≤ Fintype.card I := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => coeff (part t i)) (fun _ => (1:ℝ))
  simpa [coeff_sq,← Rat.cast_sum,total_fraction] using h

/-- A simultaneous certificate for rank, extent and fidelity. A zero coefficient
can be dropped. Every remaining vector is a normalized affine quadratic phase. -/
theorem stabilizer_bounds (C : Circuit V) {f : BoolFn V} (hf : f ∈ wires C.gates)
    (hs : 1 ≤ C.mcSize) :
    ∃ t : V → (Fin (C.mcSize-1) → Bit),
      (∀ i, QuadCell f (part t i)) ∧
      (∀ x, ∑ i, coeff (part t i) * vector f (part t i) x = phaseState f x) ∧
      (∑ i, |coeff (part t i)|)^2 ≤ (2:ℝ)^(C.mcSize-1) ∧
      ∃ i, ((2:ℝ)^(C.mcSize-1))⁻¹ ≤ (∑ x, vector f (part t i) x * phaseState f x)^2 := by
  obtain ⟨t,ht⟩ := partition_quad C hf hs
  obtain ⟨i,hi⟩ := heavy t
  refine ⟨t,ht,reconstruct f t,?_,i,?_⟩
  · have hc (s : Finset V) : |coeff s| = coeff s := abs_of_nonneg (by unfold coeff; positivity)
    simpa [hc,Bit,ZMod.card] using extent t
  · rw [overlap]
    simpa [Bit,ZMod.card] using (Rat.cast_le (K := ℝ)).mpr hi

end
end RhoFloor.Track79
