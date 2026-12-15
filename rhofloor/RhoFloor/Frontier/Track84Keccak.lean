module

public import RhoFloor.Frontier.Track84ChiRank

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


attribute [local instance] Fin.instCommRing

variable {m k : ℕ}

def rowDetect (m : ℕ) : Word (RingBits m) →ₗ[B] RingBits m :=
  LinearMap.pi fun i => moment (mon (coords id) (segment i m)ᶜ)

theorem row_low {f : Word (RingBits m)} (hf : f ∈ inputs (2*m+1)^m) :
    rowDetect m f = 0 := by
  ext i
  have he : (segment i m)ᶜ.card = m := by
    rw [card_compl,segment_card i le_rfl,Fintype.card_fin]; omega
  exact low_moment (mon_mem _ he.le) hf (by rw [Fintype.card_fin]; omega)

theorem row_identity (hm : 1 ≤ m) (i j : RingIx m) :
    rowDetect m (coords (rowBack m) (i+m)) j = if j = i then 1 else 0 := by
  have h := row_low (trail_top i m)
  rw [trail_back,map_add] at h
  have he : rowDetect m (coords (rowBack m) (i+m)) =
      rowDetect m (mon (coords id) (segment i m)) := add_right_cancel (h.trans (double _).symm)
  rw [he]
  have e := top_indicator (n := 2*m+1) (segment j m) (segment i m)
    (by rw [segment_card j le_rfl,segment_card i le_rfl])
  have hin : ∀ i j : RingIx m, segment i m = segment j m ↔ i = j :=
    fun _ _ => (segment_inj hm).eq_iff
  simp only [hin] at e
  exact e

theorem row_exact (hm : 1 ≤ m) : Exact (rowBack m) (3*m) := by
  refine ⟨row_cost _,?_⟩
  rintro k ⟨P,p,h⟩
  have hh := detector (d := m-1) (aff_one _) p (rowDetect m)
    (fun f hf => row_low (by rwa [Nat.sub_add_cancel hm] at hf))
    (fun i => ⟨_,h (aff_mem _ (i+m)),row_identity hm i⟩)
  rw [Fintype.card_fin] at hh
  omega

private theorem chi_square (hm : 1 ≤ m) (i j : RingIx m) :
    let u : RingBits m := Pi.single (j+1) 1
    let v : RingBits m := Pi.single (j+2) 1
    chi m 0 i + chi m (u+v) i + (chi m u i + chi m v i) = if j = i then 1 else 0 := by
  have hh : ∀ a b c d e f : B, a+b+(1+(c+d))*(e+f)+(a+(1+c)*e+(b+(1+d)*f)) =
      c*f+d*e := by decide
  simp only [chi,Pi.zero_apply,Pi.add_apply,mul_zero,zero_add,hh]
  have h1 : (2 : RingIx m) ≠ 0 := by
    have h2 : ((2 : ℕ) : RingIx m) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega),Fin.val_zero] at hv
      contradiction
    simpa using h2
  have hn : i+1 ≠ j+2 ∨ i+2 ≠ j+1 := by
    by_contra! h
    apply h1
    have e := congrArg (fun x : RingIx m => x + 1) h.1
    change i+1+1 = j+2+1 at e
    rw [add_assoc,one_add_one_eq_two,h.2,add_left_inj] at e
    exact (add_eq_left.mp e.symm)
  have hne : (1 : RingIx m) ≠ 2 := by
    intro h
    have := add_eq_left.mp ((show (1 : RingIx m)+1 = 2 from one_add_one_eq_two).trans h.symm)
    exact h1 (h.symm.trans this)
  rcases hn with h|h <;> by_cases e : i = j <;>
    simp [Pi.single_apply,h,e,Ne.symm,eq_comm,hne]

theorem chi_exact (hm : 1 ≤ m) : Exact (chi m) (2*m+1) := by
  let v := coords (id : RingBits m → _)
  have hv (i) : v i ∈ inputs (2*m+1) := aff_mem _ _
  constructor
  · obtain ⟨P,p,h⟩ := products (fun i : RingIx m =>
      add_mem (one_le.mp (aff_one _)) (hv (i+1))) (fun i => hv (i+2))
    rw [Fintype.card_fin] at p
    exact ⟨_,p,aff_le ((aff_one _).trans p.le) (fun i => add_mem (p.le (hv i)) (h i))⟩
  rintro k ⟨P,p,h⟩
  let u (i : RingIx m) : RingBits m := Pi.single (i+1) 1
  let w (i : RingIx m) : RingBits m := Pi.single (i+2) 1
  have he := rectangles p (fun _ => 0) (fun i => u i + w i) u w (fun _ => zero_add _)
    (fun i => ⟨_,h (aff_mem _ i),chi_square hm i⟩)
  rwa [Fintype.card_fin] at he

def chiPerm (m : ℕ) : Equiv.Perm (RingBits m) :=
  ((shuffle (rotation m)).symm.trans (rowPerm m)).trans (shuffle (rotation m))

theorem odd_keccak (hm : 1 ≤ m) :
    (⇑(chiPerm m)) = chi m ∧ Exact (chi m) (2*m+1) ∧
    Exact (chiPerm m).symm (3*m) ∧ 2*(3*m) < 3*(2*m+1) := by
  refine ⟨?_,chi_exact hm,⟨?_,?_⟩,by omega⟩
  · funext x
    change shuffle (rotation m) (rowChi m ((shuffle (rotation m)).symm x)) = _
    rw [rotate_chi,Equiv.apply_symm_apply]
  · apply shuffle_cost (rotation m) (chiPerm m).symm
    convert row_cost m using 1
    funext y
    change (shuffle (rotation m)).symm
      (shuffle (rotation m) (rowBack m ((shuffle (rotation m)).symm (shuffle (rotation m) y)))) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  intro j h
  exact (row_exact hm).2 j (shuffle_cost (rotation m).symm (rowPerm m).symm j h)

end RhoFloor.Track84
