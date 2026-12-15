module

public import RhoFloor.Frontier.Track80Walls
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fin.VecNotation

/-! The weighted affine Gram form detects simultaneous flattening on every coset. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Track80
open RhoFloor.Track67 Submodule Module Finset

variable {n k d : ℕ} {f a : Signal n} {V : Bank n}

/-- Binary summation, suitable for small exact certificates. -/
def sumCube : (n : ℕ) → Signal n → B
  | 0, f => f 0
  | n+1, f => sumCube n (fun x => f (Fin.cons 0 x)) + sumCube n (fun x => f (Fin.cons 1 x))

theorem sumCube_eq (f : Signal n) : sumCube n f = ∑ x, f x := by
  induction n with
  | zero => rw [sumCube,Fintype.sum_unique]; exact congrArg f (Subsingleton.elim ..)
  | succ n ih =>
    rw [sumCube,ih,ih,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => B)) f,
      Fintype.sum_prod_type]
    have two (g : B → B) : ∑ b, g b = g 0 + g 1 := Fin.sum_univ_two g
    rw [two]; rfl

def gram (f : Signal n) : A n →ₗ[B] Dual B (A n) :=
  LinearMap.mk₂ B (fun u v => ∑ x, f x * u.val x * v.val x)
    (by intros; simp [mul_add,add_mul,sum_add_distrib])
    (by intro c u v; rcases bit c with rfl|rfl <;> simp)
    (by intros; simp [mul_add,sum_add_distrib])
    (by intro c u v; rcases bit c with rfl|rfl <;> simp)

abbrev rankG (f : Signal n) := finrank B (LinearMap.range (gram f))

private theorem biorthogonal {M : Type} [AddCommGroup M] [Module B M] [Module.Finite B M]
    (w : Fin d → M) (E : Fin d → M →ₗ[B] B)
    (e : ∀ i j, E j (w i) = if i = j then 1 else 0) : d ≤ finrank B M := by
  have hi : LinearIndependent B w := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc j
    have hh := congrArg (E j) hc
    simpa [map_sum,e] using hh
  simpa using hi.fintype_card_le_finrank

theorem dual_certificate (u v : Fin d → Signal n) (hu : ∀ i, u i ∈ A n)
    (hv : ∀ j, v j ∈ A n)
    (h : ∀ i j, sumCube n (f * u i * v j) = if i = j then 1 else 0) :
    d ≤ rankG f := by
  let w : Fin d → LinearMap.range (gram f) :=
    fun i => ⟨gram f ⟨u i,hu i⟩,⟨⟨u i,hu i⟩,rfl⟩⟩
  let E : Fin d → LinearMap.range (gram f) →ₗ[B] B := fun j =>
    (LinearMap.applyₗ (R := B) (M₂ := B) (⟨v j,hv j⟩ : A n)).comp (LinearMap.range (gram f)).subtype
  refine biorthogonal w E ?_
  intro i j
  rw [← h,sumCube_eq]; rfl

theorem rank_kernel (f : Signal n) :
    rankG f + finrank B (LinearMap.ker (gram f)) = n+1 :=
  (LinearMap.finrank_range_add_finrank_ker (gram f)).trans dim_A

theorem radical_bound (hv : V ≤ A n)
    (h : ∀ a ∈ V, f*a ∈ A n ^ d) (hd : d+1 < n) :
    rankG f + dim V ≤ n+1 := by
  have le : V.comap (A n).subtype ≤ LinearMap.ker (gram f) := by
    intro a ha
    apply LinearMap.mem_ker.mpr
    ext b
    exact low_moment (h a.val ha) (d := 1) (by rw [pow_one]; exact b.property)
      (by simpa using hd)
  have e : dim V ≤ finrank B (LinearMap.ker (gram f)) :=
    (comapSubtypeEquivOfLe hv).finrank_eq.symm.le.trans (finrank_mono le)
  exact (Nat.add_le_add_left e _).trans (rank_kernel f).le

theorem linear_radical (h : waist_quad f ≤ k) (hd : k+3 < n) :
    rankG f + (k+1) ≤ n+1 := by
  obtain ⟨V,hV,e,hf⟩ := full_tests h (by omega)
  rw [← e]
  exact radical_bound hV.affine (d := 2+k) (fun a ha =>
    hV.linear_degree (by rw [mul_comm]; exact flat_scale (frozen ha) hf)) (by omega)

theorem isotropic_bound (h : waist_quad f ≤ k) (hd : k+2 < n)
    (hr : n+1 ≤ rankG f) : 2*(k+1) ≤ n+1 := by
  obtain ⟨V,hV,e,hf⟩ := full_tests h (by omega)
  let U := V.comap (A n).subtype
  have de : finrank B U = k+1 := (comapSubtypeEquivOfLe hV.affine).finrank_eq.trans e
  have hinj : Function.Injective (gram f) := by
    rw [← LinearMap.ker_eq_bot,← finrank_eq_zero]
    have := rank_kernel f; omega
  let T := (gram f).comp U.subtype
  have incl : LinearMap.range T ≤ U.dualAnnihilator := by
    rintro _ ⟨u,rfl⟩
    apply mem_dualAnnihilator _ |>.mpr
    intro v hv
    have ha : u.val.val ∈ V := u.property
    have hb : v.val ∈ V := hv
    have m : f*u.val.val*v.val ∈ flat V (Q n) := by
      rw [mul_comm _ v.val,mul_comm f]
      exact flat_scale (frozen hb) (flat_scale (frozen ha) hf)
    exact low_sum (hV.linear_degree m) (by simp; omega)
  have dr : k+1 ≤ finrank B U.dualAnnihilator :=
    de.symm.le.trans ((LinearMap.finrank_range_of_inj (f := T)
      (hinj.comp U.subtype_injective)).symm.le.trans (finrank_mono incl))
  have z := (Subspace.finrank_add_finrank_dualAnnihilator_eq U).trans dim_A
  omega

/-- A rank-one factor on six bits forces a second radical direction,
unless the factor is affine and the whole matrix vanishes. -/
theorem sr_six_lower {f : Signal 6} (hr : 6 ≤ rankG f) : 2 ≤ waist_SR1 f := by
  by_contra! hw
  obtain ⟨a,ha,hf⟩ : ∃ a, SR a ∧ f ∈ flat (plus 1 a) (Q 6) := by
    obtain ⟨V,hV,hf⟩ := waist_spec .sr f
    change waist .sr f < 2 at hw
    generalize waist .sr f = k at hV hw
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · cases hV
      exact ⟨_,sr_affine (zero_mem _),refine_flat le_sup_left hf⟩
    cases hV with | step h ha =>
      cases h; exact ⟨_,ha,hf⟩
  obtain ⟨u,hu,v,hv,l,hl,rfl⟩ := ha
  obtain ⟨p,hp,q,hq,rfl⟩ := split_flat hf
  rw [flat_one] at hp hq
  have small (b : Signal 6) (hb : b ∈ A 6) (he : (u*v+l)*b ∈ Q 6) :
      (p+(u*v+l)*q)*b ∈ A 6 ^ 4 := by
    rw [add_mul,mul_right_comm _ q,show 4 = 2+2 by decide,pow_add]
    exact add_mem (mul_mem_mul hp (aq hb)) (mul_mem_mul he hq)
  by_cases h : u ∈ (1 : Bank 6)
  · have ha : u*v+l ∈ A 6 := by
      rcases const_cases h with rfl|rfl <;> simp [hl,add_mem hv hl]
    have hb := radical_bound (V := A 6) le_rfl
      (fun b hb => small b hb (prodQ ha hb)) (by decide)
    rw [dim_A] at hb; omega
  have hb := radical_bound (V := plus 1 u) (plus_le unitA hu)
    (f := p+(u*v+l)*q) (d := 4) (by
      intro b h'
      apply small b (plus_le unitA hu h')
      rcases cases_plus h' with hc|⟨c,hc,rfl⟩
      · rcases const_cases hc with rfl|rfl <;> simp [add_mem (prodQ hu hv) (aq hl)]
      have e : (u*v+l)*u ∈ Q 6 := by
        rw [add_mul,mul_right_comm,idem]
        exact add_mem (prodQ hu hv) (prodQ hl hu)
      rw [mul_add]
      rcases const_cases hc with rfl|rfl
      · simpa using e
      · simpa using add_mem (add_mem (prodQ hu hv) (aq hl)) e) (by decide)
  rw [dim_new h,dim_one] at hb
  omega

end RhoFloor.Track80
