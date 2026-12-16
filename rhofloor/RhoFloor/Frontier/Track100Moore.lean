module

public import RhoFloor.Frontier.Track90Moore
public import RhoFloor.Frontier.Track100Field

@[expose] public section
noncomputable section
open Finset Module
namespace RhoFloor.Track100

variable {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]

theorem moore_nonsingular {d : ℕ} (v : Fin d → K) (h : LinearIndependent (ZMod 2) v) :
    (Matrix.of fun i j : Fin d => v i ^ (2^j.val)).det ≠ 0 :=
  Track90.every_column_active v h


/-- Fix d independent rows in Y. Vary the first row, moving the last free
row to the front (the sign disappears in characteristic two). -/
def mooreMap {d : ℕ} (Y : Submodule (ZMod 2) K) (v : Fin d → Y) : Y →ₗ[ZMod 2] K :=
  ((Track90.consecutive K (d+1)).toMultilinearMap.toLinearMap
    (Fin.cons 0 (Y.subtype ∘ v)) 0).comp Y.subtype

theorem moore_image [FiniteDimensional (ZMod 2) K] {d : ℕ} (Y : Submodule (ZMod 2) K)
    (v : Fin d → Y) (h : LinearIndependent (ZMod 2) v) :
    finrank (ZMod 2) Y ≤ finrank (ZMod 2) (LinearMap.range (mooreMap Y v)) + d := by
  have ker : LinearMap.ker (mooreMap Y v) ≤ Submodule.span (ZMod 2) (Set.range v) := by
    intro x hx
    by_contra hn
    have hi := (h.finCons hn).map' Y.subtype (LinearMap.ker_eq_bot.mpr Y.subtype_injective)
    apply Track90.every_column_active _ hi
    have he : Y.subtype ∘ Fin.cons x v =
        Function.update (Fin.cons (0 : K) (Y.subtype ∘ v) : Fin (d+1) → K) 0 (Y.subtype x) := by
      ext i
      cases i using Fin.cases <;> simp
    rw [he]
    exact hx
  have hl := Submodule.finrank_mono ker
  rw [finrank_span_eq_card h,Fintype.card_fin] at hl
  have hh := (mooreMap Y v).finrank_range_add_finrank_ker
  omega

theorem rich_image [FiniteDimensional (ZMod 2) K] {d R p t : ℕ}
    (Y : Submodule (ZMod 2) K) (v : Fin d → Y) (h : LinearIndependent (ZMod 2) v)
    (rich : (p+t-1)/t + 4*R ≤ finrank (ZMod 2) Y) (schedule : d+1 ≤ 4*R-2) :
    (p+t-1)/t + 1 ≤ finrank (ZMod 2) (LinearMap.range (mooreMap Y v)) := by
  have := moore_image Y v h
  omega

theorem moore_example :
    let L := GaloisField 2 3
    let Y : Submodule (ZMod 2) L := ⊤
    ∃ v : Fin 1 → Y, LinearIndependent (ZMod 2) v ∧
      2 ≤ finrank (ZMod 2) (LinearMap.range (mooreMap Y v)) := by
  intro L Y
  have hd : finrank (ZMod 2) Y = 3 := (finrank_top ..).trans
    (GaloisField.finrank _ (by decide))
  let e := finBasisOfFinrankEq (ZMod 2) Y hd
  have hv := e.linearIndependent.comp (Fin.castLEEmb (by decide : 1 ≤ 3)) (Fin.castLEEmb _).injective
  exact ⟨_,hv,by have := moore_image _ _ hv; omega⟩

end RhoFloor.Track100
