module

public import RhoFloor.Frontier.Track64Differences
public import RhoFloor.Frontier.Track64Moments

@[expose] public section

namespace RhoFloor.Track64
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58 RhoFloor.Track61

variable {n d r : ℕ}

def allBits (n : ℕ) := mon (univ : Finset (Fin n))

theorem allBits_exact (hn : 0 < n) :
    allBits n ∈ RM _ n ∧ allBits n ∉ RM _ (n-1) := by
  refine ⟨by simpa [allBits] using (mon_low (univ : Finset (Fin n))),fun h => ?_⟩
  have he := parity_barrier hn _ h
  rw [Fintype.sum_eq_single (1 : Cube n)] at he
  · simp [allBits,mon] at he
  · intro x hx
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact prod_eq_zero (mem_univ i) ((bit_cases (x i)).resolve_right hi)

def pureBlade (d r : ℕ) : BoolFn (Cube d × Cube r) :=
  fun x => allBits d x.1 + allBits r x.2

private theorem zeroBits (hn : 0 < n) : allBits n 0 = 0 :=
  prod_eq_zero (mem_univ (⟨0,hn⟩ : Fin n)) rfl

private theorem pure_restrict (hd : 0 < d) (us : Fin r → Cube r)
    (hz : cube r (fun i => ((0 : Cube d),us i)) (pureBlade d r) = 0) :
    cube r us (allBits r) = 0 := by
  let L := AddMonoidHom.inr (Cube d) (Cube r)
  have he : pureBlade d r ∘ L = allBits r := by funext x; simp [pureBlade,L,zeroBits hd]
  rw [← he]
  suffices ∀ k (v : Fin k → Cube r) (f : BoolFn (Cube d × Cube r)),
      cube k v (f ∘ L) = cube k (fun i => L (v i)) f ∘ L by
    rw [this]; exact funext fun x => congrFun hz _
  intro k v f
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    change cube k _ (diff (v 0) _) = _
    rw [show diff (v 0) (f ∘ L) = diff (L (v 0)) f ∘ L by ext; simp,ih]
    rfl

theorem pureBlade_mc_ge_deg (hd : 3 ≤ d) (hr : r < d) (hw : d ≤ 2*r)
    (C : Circuit (Cube d × Cube r)) (ho : pureBlade d r ∈ wires C.gates) :
    d ≤ C.mcSize := by
  by_contra h
  have hp : 0 < r := by omega
  have hs : pureBlade d r ∉ RM _ (d-1) := by
    intro hf
    have hh := pullback_RM (AddMonoidHom.inl (Cube d) (Cube r)) hf
    apply (allBits_exact (by omega : 0 < d)).2
    simpa [pureBlade,zeroBits hp] using hh
  have hf : pureBlade d r ∈ RM _ (d-1+1) := RM_mono (by unfold Circuit.mcSize at h; omega)
    (wire_degree _ C.legal ho)
  have low (y : Cube r) : Budget (diff (0,y) (pureBlade d r)) r 1 := by
    have hy := pullback_RM (AddMonoidHom.snd (Cube d) (Cube r)) (allBits_exact hp).1
    have he : diff ((0 : Cube d),y) (pureBlade d r) =
        diff (0,y) (fun x : Cube d × Cube r => allBits r x.2) := by
      ext x; simp [pureBlade]
    rw [he]
    have hb : Budget (fun x : Cube d × Cube r => allBits r x.2) r 0 := Or.inr ⟨r,hy,le_rfl⟩
    exact hb.der (0,y)
  have hu (y : Cube r) : ((0 : Cube d),y) ∈ topAnnihilator _ hf := by
    rw [top_iff]
    rcases low y with hz|⟨j,hj,hh⟩
    · exact Or.inl hz
    exact Or.inr ⟨_,hj,by omega⟩
  have hz (us : Fin r → Cube r) : cube r us (allBits r) = 0 := by
    apply pure_restrict (by omega : 0 < d)
    by_cases he : 2*r = d
    · refine saturated_boundary_zero C ho (by omega) hf hs (by omega) (by omega)
        (fun i : Fin r => (0,us i)) (fun i => hu _) ?_
      intro i
      rcases low (us i) with hz|⟨j,hj,hh⟩
      · exact Or.inl hz
      exact Or.inr ⟨_,hj,by omega⟩
    rcases saturated_kfold_annihilator_diff_deg_le C ho (by omega) hf hs
      (fun i => (0,us i)) (fun i => hu _) with h|⟨i,_,hi⟩
    · exact h
    omega
  apply (allBits_exact hp).2
  intro y x
  have hh : cube (r-1+1) (Fin.cons x y) (allBits r) = 0 := by
    suffices ∀ u : Fin (r-1+1) → Cube r, cube _ u (allBits r) = 0 from this _
    rwa [Nat.sub_add_cancel hp]
  have he := congrFun hh 0
  simpa only [cube_cons,cube_diff,diff_apply,zero_add,Pi.zero_apply,sub_eq_zero] using he

end
end RhoFloor.Track64
