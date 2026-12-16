module
public import RhoFloor.Frontier.Track104Obstruction

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

variable {I A N : Type} {l : ℕ}

theorem independent_forms {S Y : Type} [AddCommGroup Y] [Module Bit Y] (G : S → Y)
    (h : ∀ (V : Type) [AddCommGroup V] [Module Bit V] [FiniteDimensional Bit V],
      finrank Bit V ≤ 3 → ∀ L : Y →ₗ[Bit] V, Function.Surjective L → Function.Surjective (L ∘ G)) :
    Prescribes G := by
  intro M y
  have size : finrank Bit M.range ≤ 3 := by
    simpa [Three,Module.finrank_prod] using M.range.finrank_le
  obtain ⟨x,hx⟩ := h _ size M.rangeRestrict M.surjective_rangeRestrict (M.rangeRestrict y)
  exact ⟨x,congrArg Subtype.val hx⟩

theorem optimal_locality [Fintype I] [Fintype A] [Fintype N]
    (F : (I → Bit) →ₗ[Bit] (A → Bit)) (G : (I → Bit) → (N → Bit))
    (edges : ∀ i, ∃ a b, ∀ x, F x i = vertex x a - vertex x b)
    (u : N → Bool → I) (req : N → Bool → Bit) (rare : N → Bit) (ev : events G u req rare)
    (bias : A → Bit) (π : Output A N →ₗ[Bit] Bits l) (onto : Function.Surjective π)
    (cover : ∀ y, weight (π y) ≤ 3 → ∃ x, (F x+bias,G x) = y) :
    Fintype.card A + Fintype.card N ≤ Fintype.card I := by
  by_contra! h
  apply no_local_cover F G u req rare edges ev h
  intro M y
  obtain ⟨x,hx⟩ := decoded_triples π onto _ cover M (y+(bias,0))
  change M (F x+bias,G x) = _ at hx
  have eq : (F x+bias,G x) = (F x,G x)+(bias,(0 : N → Bit)) := by simp
  rw [eq,map_add,map_add] at hx
  exact ⟨x,add_right_cancel hx⟩

theorem optimal_degree [Fintype I] [Fintype A] (G : (I → Bit) → (A → Bit))
    (low : ∀ j, Degree 1 (fun x => G x j))
    (π : (A → Bit) →ₗ[Bit] Bits l) (onto : Function.Surjective π)
    (cover : ∀ y, weight (π y) ≤ 1 → ∃ x, G x = y) :
    Fintype.card A ≤ Fintype.card I := by
  let F : (I → Bit) →ₗ[Bit] (A → Bit) :=
    { toFun := fun x => G x-G 0
      map_add' := by
        intro x y
        funext i
        have h := (degree_base _).mp (((degree_step ..).mp (low i)) y) x 0
        simp only [derivBit,zero_add] at h
        simp only [Pi.add_apply,Pi.sub_apply]
        rw [← sub_add_cancel (G (x+y) i) (G x i),h]; abel
      map_smul' := by
        intro a x
        rcases (show ∀ b : Bit, b = 0 ∨ b = 1 by decide) a with rfl|rfl <;> simp }
  have sur : Function.Surjective F := by
    apply linear_onto
    intro L y
    obtain ⟨w,hw,e⟩ := decoded_forms π onto L (y+G 0)
    obtain ⟨x,rfl⟩ := cover w (by simpa using hw)
    exact ⟨x,by change L (G x-G 0) = _; rw [map_sub,e,map_add,add_sub_cancel_right]⟩
  simpa using LinearMap.finrank_le_finrank_of_surjective sur

theorem sparse_examples :
    let π : Output Bool Bool →ₗ[Bit] Bits 1 := LinearMap.pi fun _ =>
      (LinearMap.proj false).comp (LinearMap.fst ..)
    Function.Surjective π ∧ Prescribes (fun x : Output Bool Bool => x) ∧
      (∃ x, π x = 0 ∧ x ≠ 0) := by
  intro π
  refine ⟨fun y => ⟨(fun _ => y 0,0),funext fun i => by fin_cases i; rfl⟩,
    fun _ y => ⟨y,rfl⟩, (0,fun _ => 1),rfl,?_⟩
  exact fun e => one_ne_zero (congrFun (congrArg Prod.snd e) false)

end RhoFloor.Track104
