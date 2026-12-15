import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-! The local inverse system and the middle catalecticant of a squared cubic. -/
noncomputable section
namespace RhoFloor.Track75
open MvPolynomial Module Submodule

variable {K I : Type} [Field K]

def dehom : MvPolynomial (Option I) K →ₐ[K] MvPolynomial I K :=
  aeval (fun o => Option.casesOn' o 1 X)

theorem dehom_partial (i : I) (f : MvPolynomial (Option I) K) :
    pderiv i (dehom f) = dehom (pderiv (some i) f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [dehom]
  | add f g h k => simp only [map_add,h,k]
  | mul_X f j h =>
    rw [map_mul,pderiv_mul,pderiv_mul,map_add,map_mul,map_mul,h]
    cases j with
    | none => simp [dehom, pderiv_X]
    | some j =>
      by_cases e : j = i <;> simp [dehom,pderiv_X,e]

def jet (f : MvPolynomial I K) : List I → MvPolynomial I K
  | [] => f
  | i :: t => pderiv i (jet f t)

def diffSpace (f : MvPolynomial I K) := span K (Set.range (jet f))

def generators (f : MvPolynomial I K) : Option I ⊕ Option I → MvPolynomial I K
  | .inl none => f
  | .inl (.some i) => pderiv i f
  | .inr none => 1
  | .inr (.some i) => X i

private theorem linear_mem {f g : MvPolynomial I K} (hg : g.IsHomogeneous 1)
    {U : Submodule K (MvPolynomial I K)} (h : ∀ i, X i * f ∈ U) : g * f ∈ U := by
  have e : g ∈ span K (Set.range X) := by
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact hg
  clear hg
  induction e using Submodule.span_induction with
  | mem _ h' => obtain ⟨i,rfl⟩ := h'; exact h i
  | zero => simp
  | add _ _ _ _ h k => rw [add_mul]; exact U.add_mem h k
  | smul a _ _ h => rw [smul_mul_assoc]; exact U.smul_mem a h

theorem cactus_inclusion {f : MvPolynomial (Option I) K} (hf : f.IsHomogeneous 3) :
    diffSpace (dehom f) ≤ span K (Set.range (generators (dehom f))) := by
  classical
  let U := span K (Set.range (generators (dehom f)))
  have gen (o : Option I ⊕ Option I) : generators (dehom f) o ∈ U := subset_span ⟨o,rfl⟩
  have sec (i j : I) : pderiv i (pderiv j (dehom f)) ∈ U := by
    rw [dehom_partial,dehom_partial]
    have h : pderiv (some i) (pderiv (some j) f) ∈ span K (Set.range X) := by
      rw [← homogeneousSubmodule_one_eq_span_X]
      exact hf.pderiv.pderiv
    generalize pderiv (some i) (pderiv (some j) f) = q at h ⊢
    induction h using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨o,rfl⟩ := h
      cases o with
      | none => simpa [dehom,generators] using gen (.inr none)
      | some j => simpa [dehom,generators] using gen (.inr (.some j))
    | zero => simp
    | add _ _ _ _ h k => rw [map_add]; exact U.add_mem h k
    | smul a _ _ h => rw [map_smul]; exact U.smul_mem a h
  have stable (i : I) : ∀ g ∈ U, pderiv i g ∈ U := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨o,rfl⟩ := h
      rcases o with (_|j)|(_|j)
      · exact gen (.inl (.some i))
      · exact sec i j
      · simp [generators]
      · by_cases e : j = i
        · subst j
          simpa [generators] using gen (.inr none)
        · simp [generators,pderiv_X_of_ne e]
    | zero => simp
    | add _ _ _ _ h k => rw [map_add]; exact U.add_mem h k
    | smul a _ _ h => rw [Derivation.map_smul]; exact U.smul_mem a h
  apply span_le.mpr
  rintro _ ⟨t,rfl⟩
  induction t with
  | nil => exact gen (.inl none)
  | cons i t ih => exact stable i _ ih

variable [Fintype I]

theorem cactus_bound {f : MvPolynomial (Option I) K} (hf : f.IsHomogeneous 3) :
    finrank K (diffSpace (dehom f)) ≤ 2*(Fintype.card I + 1) := by
  classical
  have := Module.Finite.span_of_finite K (Set.finite_range (generators (dehom f)))
  refine (Submodule.finrank_mono (cactus_inclusion hf)).trans ?_
  exact (finrank_range_le_card (R := K) (generators (dehom f))).trans (by simp; omega)

def cat33 (f : MvPolynomial I K) :=
  span K (Set.range fun p : I × I × I => pderiv p.1 (pderiv p.2.1 (pderiv p.2.2 f)))

theorem catalecticant_bound {f : MvPolynomial I K} (hf : f.IsHomogeneous 3)
    (h3 : (3 : K) ≠ 0) : finrank K (cat33 (f^2)) ≤ (Fintype.card I)^2 := by
  classical
  let b : I × I → MvPolynomial I K := fun p => X p.1 * pderiv p.2 f
  let U := span K (Set.range b)
  have hb (i j : I) : X i * pderiv j f ∈ U := subset_span ⟨(i,j),rfl⟩
  have mem : f ∈ U := by
    rw [← Submodule.smul_mem_iff U h3, ← Nat.cast_ofNat (R := K) (n := 3),
      Nat.cast_smul_eq_nsmul, ← hf.sum_X_mul_pderiv]
    exact U.sum_mem fun i _ => hb i i
  have pair (i j k : I) : pderiv i (pderiv j f) * pderiv k f ∈ U :=
    linear_mem hf.pderiv.pderiv (fun a => hb a k)
  have triple (i j k : I) : pderiv i (pderiv j (pderiv k f)) * f ∈ U := by
    have h : (pderiv i (pderiv j (pderiv k f))).totalDegree ≤ 0 :=
      hf.pderiv.pderiv.pderiv.totalDegree_le
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h), ← smul_eq_C_mul]
    exact U.smul_mem _ mem
  have sub : cat33 (f^2) ≤ U := by
    apply span_le.mpr
    rintro _ ⟨⟨i,j,k⟩,rfl⟩
    have e : pderiv i (pderiv j (pderiv k (f^2))) =
        2 • (pderiv i (pderiv j (pderiv k f)) * f + pderiv i (pderiv j f) * pderiv k f +
        pderiv i (pderiv k f) * pderiv j f + pderiv j (pderiv k f) * pderiv i f) := by
      simp only [pow_two,pderiv_mul,map_add,two_smul]
      ring
    change pderiv i (pderiv j (pderiv k (f^2))) ∈ U
    rw [e]
    exact U.nsmul_mem (U.add_mem (U.add_mem (U.add_mem (triple i j k)
      (pair i j k)) (pair i k j)) (pair j k i)) 2
  have : Module.Finite K U := Module.Finite.span_of_finite K (Set.finite_range b)
  exact (Submodule.finrank_mono sub).trans
    ((finrank_range_le_card (R := K) b).trans (by simp [pow_two]))

end RhoFloor.Track75
