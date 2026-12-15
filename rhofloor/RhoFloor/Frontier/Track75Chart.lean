import RhoFloor.Frontier.Track75Straighten

/-! A normal form with four diagonal weights, the all-ones tensor and one pure tensor. -/
noncomputable section
namespace RhoFloor.Track75.Hyper
open Matrix MvPolynomial

abbrev Six := V ⊕ Bool
abbrev Parameters := V ⊕ (Fin 3 × V)

variable {R S : Type} [CommRing R] [CommRing S]

def columns (d z : V → R) : Family Six R
  | .inl i => Pi.single i (d i)
  | .inr false => 1
  | .inr true => z

def chart (d u v w : V → R) : Tensor R :=
  assemble (columns d u) (columns 1 v) (columns 1 w)

theorem merge_weights (a b c u v w : V → R) :
    assemble (columns a u) (columns b v) (columns c w) = chart (a*b*c) u v w := by
  funext x
  unfold chart assemble
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases s with i|(_|_)
  · simp only [columns,Pi.single_apply,Pi.mul_apply,Pi.one_apply]
    split_ifs <;> simp
  · rfl
  · rfl

theorem p20_map (φ : R →+* S) (T : Tensor R) : φ (p20 T) = p20 (φ ∘ T) := by
  simp only [p20,combine,contract,monomial,Function.comp_apply,map_add,map_sub,
    map_sum,map_prod,map_mul,map_neg,map_intCast,map_ofNat]

def push (φ : R →+* S) (U : Family Six R) : Family Six S := fun s => φ ∘ U s

theorem p20_assemble_map (φ : R →+* S) (U W Z : Family Six R) :
    φ (p20 (assemble U W Z)) = p20 (assemble (push φ U) (push φ W) (push φ Z)) := by
  rw [p20_map]
  congr 1
  funext x
  simp [push,assemble]

private theorem push_columns (φ : R →+* S) (d z : V → R) :
    push φ (columns d z) = columns (φ ∘ d) (φ ∘ z) := by
  funext s i
  rcases s with j|(_|_)
  · by_cases h : i = j <;> simp [push,columns,h]
  · simp [push,columns]
  · rfl

def chartPolynomial : MvPolynomial Parameters ℤ :=
  p20 (chart (fun i => X (.inl i)) (fun i => X (.inr (0,i)))
    (fun i => X (.inr (1,i))) (fun i => X (.inr (2,i))))

theorem chart_eval (d u v w : V → R) :
    eval₂Hom (Int.castRingHom R) (Sum.elim d (fun p : Fin 3 × V => ![u,v,w] p.1 p.2))
      chartPolynomial = p20 (chart d u v w) := by
  unfold chartPolynomial chart
  rw [p20_assemble_map,push_columns,push_columns,push_columns]
  have h (φ : MvPolynomial Parameters ℤ →+* R) : φ ∘ (1 : V → MvPolynomial Parameters ℤ) = 1 :=
    funext fun _ => map_one φ
  simp only [h,Function.comp_def,eval₂Hom_X',Sum.elim_inl,Sum.elim_inr]
  rfl

def frame (U : Family Six R) : Matrix V V R := Matrix.of fun i j => U (.inl j) i
def coords (U : Family Six R) := (frame U).adjugate *ᵥ U (.inr false)
def regular (U : Family Six R) := (frame U).det ≠ 0 ∧ ∀ i, coords U i ≠ 0

theorem p20_covariant (U W Z : Family Six R) (g h k : Matrix V V R) :
    p20 (assemble (act g U) (act h W) (act k Z)) =
    (g.det*h.det*k.det)^5 * p20 (assemble U W Z) := by
  simp only [p20,combine,invariant_family]
  ring

variable {K : Type} [Field K]

theorem normalize (U : Family Six K) (hu : regular U) :
    ∃ (g : Matrix V V K) (d z : V → K), g.det ≠ 0 ∧ act g U = columns d z := by
  let a := fun i => (coords U i)⁻¹
  let g := diagonal a * (frame U).adjugate
  refine ⟨g, fun i => a i * (frame U).det, g *ᵥ U (.inr true), ?_, ?_⟩
  · unfold g
    rw [det_mul,det_diagonal,det_adjugate]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hu.2 i))
      (pow_ne_zero _ hu.1)
  funext s j
  rcases s with i|(_|_)
  · have e : U (.inl i) = frame U *ᵥ Pi.single i 1 := (mulVec_single_one (frame U) i).symm
    simp only [act,e,g,← mulVec_mulVec]
    rw [mulVec_mulVec _ (frame U).adjugate (frame U),adjugate_mul,smul_mulVec,
      one_mulVec,mulVec_diagonal]
    by_cases h : j = i <;> simp [columns,h]
  · simp only [act,g,← mulVec_mulVec,mulVec_diagonal,columns,Pi.one_apply]
    exact inv_mul_cancel₀ (hu.2 j)
  · rfl

theorem chart_for_regular (U W Z : Family Six K) (hu : regular U) (hw : regular W)
    (hz : regular Z) (h : chartPolynomial = 0) : p20 (assemble U W Z) = 0 := by
  obtain ⟨g,a,u,hg,eg⟩ := normalize U hu
  obtain ⟨i,b,v,hi,ei⟩ := normalize W hw
  obtain ⟨k,c,w,hk,ek⟩ := normalize Z hz
  have e := p20_covariant U W Z g i k
  rw [eg,ei,ek,merge_weights,← chart_eval,h,map_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left
    (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hg hi) hk))

end RhoFloor.Track75.Hyper
