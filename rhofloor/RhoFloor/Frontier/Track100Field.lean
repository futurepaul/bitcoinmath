module

public import Mathlib.Tactic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section
noncomputable section
open Finset Module
namespace RhoFloor.Track100

variable {K : Type} [Field K] [Algebra (ZMod 2) K]

private def scaleEquiv (c : K) (hc : c ≠ 0) : K ≃ₗ[ZMod 2] K where
  toFun x := c*x
  invFun x := x/c
  left_inv x := mul_div_cancel_left₀ x hc
  right_inv x := mul_div_cancel₀ x hc
  map_add' _ _ := mul_add ..
  map_smul' _ _ := mul_smul_comm ..

def stabilizer (A : Submodule (ZMod 2) K) : Subalgebra (ZMod 2) K where
  carrier := {x | ∀ a ∈ A, x*a ∈ A}
  algebraMap_mem' r a ha := by rw [← Algebra.smul_def]; exact A.smul_mem _ ha
  add_mem' hx hy a ha := by rw [add_mul]; exact A.add_mem (hx _ ha) (hy _ ha)
  mul_mem' hx hy a ha := by rw [mul_assoc]; exact hx _ (hy _ ha)
  zero_mem' a _ := by rw [zero_mul]; exact A.zero_mem
  one_mem' a ha := by rwa [one_mul]

variable [FiniteDimensional (ZMod 2) K]
open Submodule

omit [FiniteDimensional (ZMod 2) K] in
/-- The stabilizer is a subalgebra. Prime extension degree leaves no intermediate case. -/
theorem prime_stabilizer (hp : (finrank (ZMod 2) K).Prime) (A : Submodule (ZMod 2) K)
    (ha : A ≠ ⊥) (ht : A ≠ ⊤) : stabilizer A = ⊥ := by
  rcases (Subalgebra.isSimpleOrder_of_finrank_prime _ _ hp).eq_bot_or_eq_top
      (stabilizer A) with he|he
  · exact he
  obtain ⟨a,ha,hz⟩ := (Submodule.ne_bot_iff A).mp ha
  exfalso
  apply ht
  apply eq_top_iff.mpr
  intro x _
  have hs : x/a ∈ stabilizer A := by rw [he]; trivial
  exact (div_mul_cancel₀ x hz) ▸ hs a ha

/-- Linear Kneser over a binary field of prime degree. The induction transfers
dimension from the right space to the left while preserving product containment. -/
theorem prime_product_span (hp : (finrank (ZMod 2) K).Prime)
    (A B : Submodule (ZMod 2) K) (ha : A ≠ ⊥) (hb : B ≠ ⊥) :
    min (finrank (ZMod 2) K) (finrank (ZMod 2) A + finrank (ZMod 2) B - 1) ≤
      finrank (ZMod 2) (A * B) := by
  induction h : finrank (ZMod 2) B using Nat.strong_induction_on generalizing A B with
  | ind n ih =>
    obtain ⟨b,bB,b0⟩ := (Submodule.ne_bot_iff B).mp hb
    have base : finrank (ZMod 2) A ≤ finrank (ZMod 2) (A * B) := by
      let f := scaleEquiv b b0
      rw [← f.finrank_map_eq A]
      apply finrank_mono
      rintro _ ⟨a,aa,rfl⟩
      change b*a ∈ A * B
      rw [mul_comm b a]
      exact Submodule.mul_mem_mul aa bB
    by_cases ht : A = ⊤
    · rw [ht, finrank_top] at base
      rw [ht]
      exact (min_le_left ..).trans base
    by_cases small : n ≤ 1
    · exact (min_le_right ..).trans (by omega)
    have hex : ∃ a ∈ A, ∃ y ∈ B, a/b*y ∉ A := by
      by_contra! hn
      have sub : B ≤ (ZMod 2) ∙ b := by
        intro y hy
        have hy' : y/b ∈ stabilizer A := by
          intro a aa
          rw [show y/b*a = a/b*y by ring]
          exact hn _ aa y hy
        rw [prime_stabilizer hp A ha ht, Algebra.mem_bot] at hy'
        obtain ⟨r,hr⟩ := hy'
        exact mem_span_singleton.mpr ⟨r, by rw [Algebra.smul_def,hr,div_mul_cancel₀ _ b0]⟩
      have dim := finrank_mono sub
      rw [finrank_span_singleton b0] at dim
      omega
    obtain ⟨a,aa,y,hy,out⟩ := hex
    have a0 : a ≠ 0 := by rintro rfl; simp at out
    let f := scaleEquiv (a/b) (div_ne_zero a0 b0)
    let C := B.map f.toLinearMap
    have eqC : finrank (ZMod 2) C = n := (f.finrank_map_eq _).trans h
    have lt : A ⊓ C < C := lt_of_le_not_ge inf_le_right fun hs =>
      out ((le_inf_iff.mp hs).1 (show f y ∈ C from ⟨_,hy,rfl⟩))
    have nz : A ⊓ C ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨a,⟨aa,b,bB,div_mul_cancel₀ a b0⟩,a0⟩
    have sup : A ⊔ C ≠ ⊥ := ne_bot_of_le_ne_bot ha le_sup_left
    have bound := ih _ ((finrank_lt_finrank_of_lt lt).trans_eq eqC) (A ⊔ C) (A ⊓ C) sup nz rfl
    rw [finrank_sup_add_finrank_inf_eq,eqC] at bound
    refine bound.trans ?_
    rw [← f.finrank_map_eq (A * B)]
    have sub : A * C ≤ (A * B).map f.toLinearMap := by
      apply Submodule.mul_le.mpr
      rintro x hx _ ⟨z,hz,rfl⟩
      exact ⟨x*z,Submodule.mul_mem_mul hx hz,show a/b*(x*z) = x*(a/b*z) by ring⟩
    apply finrank_mono
    refine le_trans ?_ sub
    apply Submodule.mul_le.mpr
    intro u hu v hv
    obtain ⟨x,hx,z,hz,rfl⟩ := mem_sup.mp hu
    rw [add_mul,mul_comm z]
    exact (A * C).add_mem (Submodule.mul_mem_mul hx hv.2) (Submodule.mul_mem_mul hv.1 hz)

theorem product_example :
    let L := GaloisField 2 3
    let A : Submodule (ZMod 2) L := ⊤
    (finrank (ZMod 2) L).Prime ∧ A ≠ ⊥ ∧ finrank (ZMod 2) (A*A) = 3 := by
  intro L A
  have dim : finrank (ZMod 2) L = 3 := GaloisField.finrank _ (by decide)
  have hp : (finrank (ZMod 2) L).Prime := by rw [dim]; decide
  have nz : A ≠ ⊥ := top_ne_bot
  have lo := prime_product_span hp A A nz nz
  have hi := (A*A).finrank_le
  have eq : finrank (ZMod 2) A = 3 := (finrank_top ..).trans dim
  exact ⟨hp,nz,by omega⟩

end RhoFloor.Track100
