module

public import RhoFloor.Frontier.Track84Ranks
public import RhoFloor.Frontier.Track84Keccak

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


attribute [local instance] Fin.instCommRing

variable {I J L M : Type} {F : Word I → Word L} {G : Word J → Word M} {k j r : ℕ}

theorem duo_cost (hf : Computes F k) (hg : Computes G j) : Computes (duo F G) (k+j) := by
  let u (z : Word (I ⊕ J)) := z ∘ Sum.inl
  let v (z : Word (I ⊕ J)) := z ∘ Sum.inr
  obtain ⟨P,p,hp⟩ := cost_subst (v := coords id) hf u
  obtain ⟨Q,q,hq⟩ := cost_subst (v := coords id) hg v
  have hu : aff (fun i => coords id i ∘ u) ≤ vars (I ⊕ J) :=
    aff_le (aff_one _) (fun i => aff_mem (coords id) (Sum.inl i))
  have hv : aff (fun i => coords id i ∘ v) ≤ vars (I ⊕ J) :=
    aff_le (aff_one _) (fun i => aff_mem (coords id) (Sum.inr i))
  have w := chain (chain .start p hu) q (hv.trans le_sup_left)
  rw [zero_add] at w
  refine ⟨_,w,aff_le ((aff_one _).trans w.le) ?_⟩
  rintro (i|i)
  · exact mem_sup_left (mem_sup_right (hp (aff_mem _ i)))
  exact mem_sup_right (hq (aff_mem _ i))

theorem duo_exact [Fintype I] (hr : 0 < r) (h : r ≤ cubicRank F) (hc : Computes F (r+1)) :
    Exact F (r+1) ∧ Exact (duo F F) (2*(r+1)) := by
  have hl (j) (hj : Computes (duo F F) j) := duo_lower (hr.trans_le h) (hr.trans_le h) hj
  refine ⟨⟨hc,fun j hj => ?_⟩,⟨by rw [two_mul]; exact duo_cost hc hc,fun j hj => ?_⟩⟩
  · have := hl _ (duo_cost hj hj); omega
  have := hl _ hj; omega

theorem chi5_pair : Exact (duo (chiPerm 2).symm (chiPerm 2).symm) 12 := by
  let e := rotation 2
  let D := (rowDetect 2).comp (LinearMap.funLeft B B (shuffle e))
  have hr : 5 ≤ cubicRank (chiPerm 2).symm := by
    apply rank_witness _ D
    · intro f hf
      apply row_low (m := 2) (f := f ∘ shuffle e)
      exact restrict_power (v := coords (id : RingBits 2 → _)) (U := vars (RingIx 2)) (shuffle e) (aff_one _)
        (fun i => aff_mem (coords id) (e.symm i)) hf
    intro i
    refine ⟨_,aff_mem _ (e (i + (2 : ℕ))),?_⟩
    have he : coords (chiPerm 2).symm (e (i + (2 : ℕ))) ∘ shuffle e =
        coords (rowBack 2) (i + (2 : ℕ)) := by
      ext x
      change shuffle e (rowBack 2 ((shuffle e).symm (shuffle e x))) _ = _
      rw [Equiv.symm_apply_apply]
      simp [shuffle,coords]
    intro j
    change rowDetect 2 (coords (chiPerm 2).symm (e (i + (2 : ℕ))) ∘ shuffle e) j = _
    rw [he]; exact row_identity (by decide) i j
  exact (duo_exact (by decide) hr (odd_keccak (m := 2) (by decide)).2.2.1.1).2

def H3 := twoPass (id : Cube 3 → Cube 3)

theorem cyclic_pair : SectionOf (cyclic 3) H3 ∧ Exact H3 4 ∧ Exact (duo H3 H3) 8 := by
  let b (i : Fin 3) := i-1
  let s (i : Fin 3) := univ.erase (b i)
  obtain ⟨D,hl,hf⟩ := cycle_witness (d := 1) (μ := id) (G := H3) (twoPass_section _)
    id b Function.injective_id s (by decide) (by decide) (by decide)
    (fun i => pin (b i) i (s i)) (fun i => pin_aff (b i) i (s i)) (fun _ _ => rfl)
  have hr : 3 ≤ cubicRank H3 := rank_witness H3 D hl hf
  exact ⟨twoPass_section _,duo_exact (by decide) hr (cyclic_exact (m := 3) (by decide)).2.2.1⟩

end RhoFloor.Track84
