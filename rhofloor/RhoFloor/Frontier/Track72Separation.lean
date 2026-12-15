module

public import RhoFloor.Frontier.Track72Counting

/-! The width lower bound needs disjoint input and output affine spaces
modulo constants. This condition is preserved block by block. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track72
open Track67 Submodule
variable {X A I J : Type} {S P Q : Space X} {n m j k b : ℕ}

def independent (F : Equiv.Perm (Cube n)) :=
  inputs n ⊓ aff (coords F) ≤ 1

def vary (x : Fin k → Cube n) (i : Fin k) (y : Cube n) : Cube (k*n) :=
  (splitBlocks k n).symm (Function.update x i y)

theorem vary_pull (F : Cube n → Cube n) (x : Fin k → Cube n) (i : Fin k) :
    (aff (coords (copies k F))).map (LinearMap.funLeft B B (vary x i)) ≤ aff (coords F) := by
  rw [map_aff]
  apply aff_le (aff_one _)
  intro j
  obtain ⟨⟨l,a⟩,rfl⟩ := finProdFinEquiv.surjective j
  have he : coords (copies k F) (finProdFinEquiv (l,a)) ∘ vary x i =
      fun y => F (Function.update x i y l) a := by
    funext y
    change splitBlocks k n (copies k F (vary x i y)) l a = _
    simp [copies,vary]
  rw [he]
  by_cases hl : l = i
  · subst l
    simp only [Function.update_self]
    exact aff_mem (coords F) a
  simp only [Function.update_of_ne hl]
  exact constant (aff_one _) _

theorem independent_copies {F : Equiv.Perm (Cube n)} (h : independent F) (k : ℕ) :
    independent (permCopies k F) := by
  intro z hz
  have hz₁ : z ∈ aff (coords (copies k (id : Cube n → Cube n))) := by
    rw [show copies k (id : Cube n → Cube n) = id from
      funext (fun x => (splitBlocks k n).symm_apply_apply x)]
    exact hz.1
  have fixed (x : Fin k → Cube n) (i : Fin k) (y : Cube n) :
      z (vary x i y) = z ((splitBlocks k n).symm x) := by
    have he : z ∘ vary x i ∈ (1 : Space (Cube n)) := h (show _ ∈ _ ⊓ _ from
      ⟨vary_pull id x i ⟨_,hz₁,rfl⟩,vary_pull F x i ⟨_,hz.2,rfl⟩⟩)
    have eq : (z ∘ vary x i) y = (z ∘ vary x i) (x i) := by
      rcases const_cases he with he|he <;> rw [he] <;> rfl
    simpa [vary] using eq
  apply mem_one.mpr
  refine ⟨z ((splitBlocks k n).symm 0),?_⟩
  funext y
  let x := splitBlocks k n y
  have part (s : Finset (Fin k)) :
      z ((splitBlocks k n).symm (s.piecewise x 0)) = z ((splitBlocks k n).symm 0) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih =>
      rw [Finset.piecewise_insert]
      exact (fixed _ _ _).trans ih
  have done := part Finset.univ
  simpa [x] using done.symm

theorem clean_linear {F : Equiv.Perm (Cube n)} (h : independent F) (k : ℕ) :
    k*n ≤ cleanAt F k := by
  let G := permCopies k F
  have sep : inputs (k*n) ⊓ aff (coords G) ≤ 1 := independent_copies h k
  have hi := finrank_mono sep
  have hs := finrank_sup_add_finrank_inf_eq (inputs (k*n)) (aff (coords G))
  obtain ⟨P,p,hp⟩ := MC_spec G
  have hu := (finrank_mono (sup_le p.le hp)).trans p.cost
  have hi' := dim_one (X := Cube (k*n))
  have h₁ := input_dim (k*n)
  have h₂ : dim (aff (coords G)) = k*n+1 := by rw [aff_dim G.surjective,Fintype.card_fin]
  have le : MC G ≤ cleanAt F k := (le_max_left ..).trans (bennett G).1
  unfold dim at *
  omega

/-- In least-significant-bit order the cycles are (3 4) and (5 6 7). -/
def examplePerm : Equiv.Perm (Cube 3) :=
  Equiv.swap ![1,1,0] ![0,0,1] * Equiv.swap ![1,0,1] ![1,1,1] *
    Equiv.swap ![1,0,1] ![0,1,1]

def squareParity (f : Cube 3 → B) (x y : Cube 3) :=
  f 0 + f x + f y + f (x+y)

theorem affine_square {f : Cube 3 → B} (h : f ∈ inputs 3) (x y : Cube 3) :
    squareParity f x y = 0 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp h
  obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun B).mp hv
  have parity (b a d : B) : b + (b+a) + (b+d) + (b+(a+d)) = 0 := by
    revert b a d; decide
  obtain ⟨b,rfl⟩ := mem_one.mp hu
  simp only [squareParity,Pi.add_apply,Finset.sum_apply,coords,id_eq,Pi.zero_apply,
    Pi.smul_apply,smul_eq_mul,mul_zero,Finset.sum_const_zero,add_zero,mul_add,
    Finset.sum_add_distrib]
  exact parity _ _ _

theorem example_independent : independent examplePerm := by
  intro z hz
  obtain ⟨u,hu,v,hv,he⟩ := mem_sup.mp hz.2
  obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun B).mp hv
  have h := hz.1
  rw [← he] at h
  obtain ⟨b,rfl⟩ := mem_one.mp hu
  let f (d a e g : B) (x : Cube 3) :=
    d + (a * examplePerm x 0 + e * examplePerm x 1 + g * examplePerm x 2)
  have check : ∀ d a e g : B, squareParity (f d a e g) ![1,0,0] ![0,1,0] = 0 →
      squareParity (f d a e g) ![1,0,0] ![0,0,1] = 0 →
      squareParity (f d a e g) ![0,1,0] ![0,0,1] = 0 → a = 0 ∧ e = 0 ∧ g = 0 := by
    unfold f
    decide +kernel
  rw [Fin.sum_univ_three] at h he
  have hz' := check b (c 0) (c 1) (c 2) (affine_square h _ _) (affine_square h _ _)
    (affine_square h _ _)
  rw [← he,hz'.1,hz'.2.1,hz'.2.2]
  simp

theorem example_lower (k : ℕ) : k*3 ≤ cleanAt examplePerm k :=
  clean_linear example_independent k

end RhoFloor.Track72
