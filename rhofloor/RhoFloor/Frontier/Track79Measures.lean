module

public import RhoFloor.Frontier.Track79Decomposition

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Quantum
open ComplexConjugate
variable {V : Type} [AddCommGroup V] [Module Bit V] [Fintype V]

/-- Real affine-quadratic amplitudes, with an arbitrary global phase and
a product of binary linear phase gates of order four. -/
def Stabilizer (v : V → ℂ) :=
  ∃ (S : Finset V) (q : BoolFn V) (z : ℂ) (L : List (D V)),
    S.Nonempty ∧ QuadCell q S ∧ ‖z‖ = 1 ∧
    ∀ x, v x = z * (L.map fun b => Complex.I ^ (b x).val).prod * (vector q S x : ℂ)

def Expansion (f : BoolFn V) (k : ℕ) (cost : ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (c : J → ℂ) (v : J → V → ℂ),
    Fintype.card J = k ∧ (∀ i, c i ≠ 0 → Stabilizer (v i)) ∧
    (∀ x, ∑ i, c i * v i x = (phaseState f x : ℂ)) ∧ (∑ i, ‖c i‖)^2 = cost

def rank (f : BoolFn V) := sInf {k : ℕ | ∃ cost, Expansion f k cost}
def extent (f : BoolFn V) := sInf {cost : ℝ | ∃ k, Expansion f k cost}

omit [AddCommGroup V] [Module Bit V] in
def score (f : BoolFn V) (v : V → ℂ) := ‖∑ x, conj (v x) * (phaseState f x : ℂ)‖^2

def fidelity (f : BoolFn V) := sSup {r : ℝ | ∃ v, Stabilizer v ∧ score f v = r}

omit [AddCommGroup V] [Module Bit V] in
theorem vector_norm (q : BoolFn V) {S : Finset V} (hs : S.Nonempty) :
    ∑ x, ‖(vector q S x : ℂ)‖^2 = 1 := by
  classical
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [← vector_unit q hs]
  exact (sum_subset (subset_univ S) (by intro x _ hx; simp [vector,cut,hx])).symm

theorem stabilizer_unit {v : V → ℂ} (h : Stabilizer v) : ∑ x, ‖v x‖^2 = 1 := by
  obtain ⟨S,q,z,L,hs,_,hz,h⟩ := h
  have hn (x : V) : ‖(L.map fun b => Complex.I ^ (b x).val).prod‖ = 1 := by
    clear h
    induction L with
    | nil => simp
    | cons b l ih => simp [norm_pow,ih]
  simp only [h,norm_mul,hn,hz,one_mul,vector_norm q hs]

omit [Fintype V] in
theorem real_atom {q : BoolFn V} {S : Finset V} (hs : S.Nonempty) (hq : QuadCell q S) :
    Stabilizer (fun x => (vector q S x : ℂ)) :=
  ⟨S,q,1,[],hs,hq,norm_one,by simp⟩

omit [AddCommGroup V] [Module Bit V] in
theorem score_real (q : BoolFn V) (S : Finset V) :
    score q (fun x => (vector q S x : ℂ)) = (∑ x, vector q S x * phaseState q x)^2 := by
  simp [score,← Complex.ofReal_mul,← Complex.ofReal_sum]

theorem score_bound {v : V → ℂ} (h : Stabilizer v) (f : BoolFn V) :
    score f v ≤ ∑ x, ‖(phaseState f x : ℂ)‖^2 := by
  unfold score
  have he := norm_sum_le (univ : Finset V) (fun x => conj (v x) * (phaseState f x : ℂ))
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) he 2) ?_
  simp only [norm_mul,RCLike.norm_conj]
  simpa only [stabilizer_unit h,one_mul] using
    sum_mul_sq_le_sq_mul_sq univ (fun x => ‖v x‖) (fun x => ‖(phaseState f x : ℂ)‖)

theorem measures (C : Circuit V) {f : BoolFn V} (hf : f ∈ wires C.gates)
    (hs : 1 ≤ C.mcSize) :
    rank f ≤ 2^(C.mcSize-1) ∧ extent f ≤ (2:ℝ)^(C.mcSize-1) ∧
    ((2:ℝ)^(C.mcSize-1))⁻¹ ≤ fidelity f := by
  obtain ⟨t,ht,hr,hc,i,hi⟩ := stabilizer_bounds C hf hs
  have he : Expansion f (2^(C.mcSize-1)) ((∑ j, |coeff (part t j)|)^2) := by
    refine ⟨_,inferInstance,(fun j => (coeff (part t j) : ℂ)),
      (fun j x => (vector f (part t j) x : ℂ)),by simp [Bit,ZMod.card],?_,?_,by simp⟩
    · intro j hj
      apply real_atom _ (ht j)
      by_contra h
      simp [not_nonempty_iff_eq_empty.mp h,coeff] at hj
    · intro x
      simpa using congrArg Complex.ofReal (hr x)
  refine ⟨Nat.sInf_le (s := {k : ℕ | ∃ cost, Expansion f k cost}) ⟨_,he⟩,?_,?_⟩
  · refine le_trans (csInf_le (s := {r : ℝ | ∃ k, Expansion f k r}) ?_ ⟨_,he⟩) hc
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,_,_,_,_,_,_,rfl⟩
    positivity
  · refine le_trans hi (le_csSup (s := {r : ℝ | ∃ v, Stabilizer v ∧ score f v = r}) ?_
      ⟨_,real_atom ?_ (ht i),score_real f _⟩)
    · exact ⟨_,fun _ ⟨_,hv,eq⟩ => eq ▸ score_bound hv f⟩
    · by_contra h
      rw [overlap,not_nonempty_iff_eq_empty.mp h] at hi
      simp [fraction] at hi
      exact (by positivity : 0 < (2:ℝ)^(C.mcSize-1)).not_ge hi

end Quantum

end
end RhoFloor.Track79
