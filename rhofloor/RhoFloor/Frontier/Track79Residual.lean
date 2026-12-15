module

public import RhoFloor.Frontier.Track79Pairs

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Grass
open Matrix Function
variable {J : Type} [LinearOrder J] {k : ℕ}

open Compile Module
variable [Fintype J]

def residual : Table J →ₗ[Bit] LinearMap.ker (signature (J := J)) :=
  LinearMap.codRestrict _ (LinearMap.id - interpolate.comp signature)
    (by intro f; simp [LinearMap.mem_ker,interpolate_right])

theorem residual_zero (f : Table J) :
    residual f = 0 ↔ interpolate (signature f) = f := by
  rw [← Subtype.coe_inj]
  change f - interpolate (signature f) = 0 ↔ _
  rw [sub_eq_zero,eq_comm]

theorem residual_dim :
    (Fintype.card J).choose 2 + (Fintype.card J+1) +
      finrank Bit (LinearMap.ker (signature (J := J))) = 2^Fintype.card J := by
  have hr := LinearMap.finrank_range_add_finrank_ker (signature (J := J))
  rw [LinearMap.range_eq_top.mpr (fun w => ⟨interpolate w,interpolate_right _⟩),
    finrank_top] at hr
  simpa only [Word,Table,BoolFn,Low,Edge,finrank_pi,Fintype.card_sum,Fintype.card_option,
    Fintype.card_finset_len,Fintype.card_fun,show Fintype.card Bit = 2 from ZMod.card 2] using hr

theorem mcsp_budget (hn : 3 ≤ Fintype.card J) :
    Budget (2^Fintype.card J + 6*(Fintype.card J).choose 2 - Fintype.card J - 8)
      (lamp (Budget (W := Word J) 1)) := by
  have h (s : Edge J 2) : (fun f : Table J => quadratic f s) ∈ RM (Table J) 1 :=
    affine_coord signature (.inl s)
  obtain ⟨C,hc,hf⟩ := gr2_compile quadratic h hn
  let K := LinearMap.ker (signature (J := J))
  let A := (finBasis Bit K).equivFun
  let g (i : Fin (finrank Bit K)) (f : Table J) := 1 + A (residual f) i
  have hg (i) : g i ∈ haveWire C := by
    have ha : (fun f => A (residual f) i) ∈ RM (Table J) 1 :=
      affine_coord (A.toLinearMap.comp residual) i
    have hm (l : List (Gate (Table J))) : RM (Table J) 1 ≤ wires l := by
      induction l with
      | nil => exact le_rfl
      | cons _ _ ih => exact ih.trans le_sup_left
    exact add_mem (Track61.wire_one _) (hm _ ha)
  have hb := extend_checks C hf univ g hg
  have he : (lamp (fun f : Table J => Cone (quadratic f))) * ∏ i, g i =
      lamp (Budget (W := Word J) 1) := by
    apply lamp_of_iff
    intro f
    rw [Pi.mul_apply,Finset.prod_apply,membership,← residual_zero]
    by_cases hx : Cone (quadratic f)
    · simp only [lamp,hx,↓reduceIte,one_mul,true_and]
      constructor
      · intro ht
        apply A.injective
        rw [map_zero]
        funext i
        rcases bit_cases (A (residual f) i) with e|e
        · exact e
        exact (one_ne_zero (ht.symm.trans (prod_eq_zero (mem_univ i) (by simp [g,e])))).elim
      · intro e; simp [g,e]
    · simp [lamp,hx]
  rw [he,card_univ,Fintype.card_fin] at hb
  refine hb.mono ?_
  have hh : 3 ≤ (Fintype.card J).choose 2 := Nat.choose_le_choose 2 hn
  have := residual_dim (J := J)
  unfold K
  omega

end Grass

end
end RhoFloor.Track79
