module

public import RhoFloor.Frontier.Track89Radius
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
namespace RhoFloor.Track89

open Module Submodule Finset
noncomputable section

variable {I J X : Type} [AddCommGroup X] [Module Bit X]

private theorem separates (S : Submodule Bit X) (x : X) (hx : x ∉ S) :
    ∃ f : Dual Bit X, f x = 1 ∧ ∀ z ∈ S, f z = 0 := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one Bit
    (show S.mkQ x ≠ 0 from mt (Submodule.Quotient.mk_eq_zero S).mp hx)
  exact ⟨f.comp S.mkQ,hf,fun z hz => by
    rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero S).mpr hz,map_zero]⟩

theorem move_vector (S : Submodule Bit X) (u v : X) (hu : u ∉ S) (hv : v ∉ S) :
    ∃ e : X ≃ₗ[Bit] X, e u = v ∧ (∀ z ∈ S, e z = z) ∧
      ∀ f : Dual Bit X, f u = f v → ∀ z, f (e z) = f z := by
  have ht : ∃ p : Dual Bit X, p u = 1 ∧ p v = 1 ∧ ∀ z ∈ S, p z = 0 := by
    obtain ⟨f,hf,hs⟩ := separates S u hu
    obtain ⟨g,hg,ht⟩ := separates S v hv
    by_cases h : f v = 1
    · exact ⟨f,hf,h,hs⟩
    by_cases k : g u = 1
    · exact ⟨g,k,hg,ht⟩
    have b : ∀ x : Bit, x ≠ 1 → x = 0 := by decide
    exact ⟨f+g,by simp [hf,b _ k],by simp [hg,b _ h],fun z hz => by simp [hs z hz,ht z hz]⟩
  obtain ⟨p,hp,hq,hs⟩ := ht
  let e := LinearEquiv.transvection (show p (v-u) = 0 by rw [map_sub,hp,hq,sub_self])
  have he (z) : e z = z + p z • (v-u) := rfl
  refine ⟨e,by rw [he,hp,one_smul]; abel,fun z hz => by simp [he,hs z hz],?_⟩
  intro f hf z
  simp [he,hf]

theorem match_frame [Fintype J] (A : I → Dual Bit X) (B C : J → X)
    (hB : LinearIndependent Bit B) (hC : LinearIndependent Bit C)
    (h : ∀ i j, A i (B j) = A i (C j)) :
    ∃ e : X ≃ₗ[Bit] X, (∀ j, e (B j) = C j) ∧ ∀ i x, A i (e x) = A i x := by
  classical
  suffices ∀ s : Finset J, ∃ e : X ≃ₗ[Bit] X, (∀ j ∈ s, e (B j) = C j) ∧
      ∀ i x, A i (e x) = A i x by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearEquiv.refl _ _,by simp,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨e,he,ha⟩ := ih
    have hi := hB.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
    have eq : e.toLinearMap ∘ B '' (s : Set J) = C '' (s : Set J) := by
      apply Set.EqOn.image_eq
      exact fun i h' => he i h'
    have ht := hi.notMem_span_image (s := (s : Set J)) hj
    rw [eq] at ht
    obtain ⟨f,hf,hg,hq⟩ := move_vector _ _ _ ht (hC.notMem_span_image (s := (s : Set J)) hj)
    refine ⟨e.trans f,?_,fun i x => (hq (A i) ((ha i _).trans (h i j)) (e x)).trans (ha i x)⟩
    intro k hk
    rcases mem_insert.mp hk with rfl|hm
    · exact hf
    rw [LinearEquiv.trans_apply,he k hm]
    exact hg _ (subset_span (Set.mem_image_of_mem C hm))


theorem paired_frames [Fintype I] [Fintype J] [FiniteDimensional Bit X]
    (A C : I → Dual Bit X) (B D : J → X)
    (ha : LinearIndependent Bit A) (hb : LinearIndependent Bit B)
    (hc : LinearIndependent Bit C) (hd : LinearIndependent Bit D)
    (h : ∀ i j, A i (B j) = C i (D j)) :
    ∃ e : X ≃ₗ[Bit] X, (∀ j, e (B j) = D j) ∧ ∀ i x, C i (e x) = A i x := by
  obtain ⟨f,hf,_⟩ := match_frame (fun _ : Empty => (0 : Dual Bit (Dual Bit X))) C A hc ha
    (by simp)
  let η := Module.evalEquiv Bit X
  let g := (η.trans f.dualMap).trans η.symm
  have hg (i x) : C i (g x) = A i x := by
    change η (η.symm (f.dualMap (η x))) (C i) = _
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.dualMap_apply,hf]
    rfl
  obtain ⟨p,hp,hq⟩ := match_frame C (g.toLinearMap ∘ B) D
    (hb.map' _ (LinearMap.ker_eq_bot.mpr g.injective)) hd (fun i j => (hg i _).trans (h i j))
  exact ⟨g.trans p,hp,fun i x => (hq i (g x)).trans (hg i x)⟩
