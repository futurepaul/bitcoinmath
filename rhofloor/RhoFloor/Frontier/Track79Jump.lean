module

public import RhoFloor.Frontier.Track79Clifford
public import RhoFloor.Frontier.Track70Geometry
public import RhoFloor.Frontier.Track61WireProducts

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Jump

theorem moment_fourth {V : Type} [AddCommGroup V] [Module Bit V] [Fintype V] (f : BoolFn V) :
    fourth f = moment 2 f := by
  simp only [fourth,avg,moment,Fintype.sum_prod_type,mass,← pow_mul]

def shuffle : Six ≃ₗ[Bit] Triple × Triple where
  toFun x := ((x.2.1,x.1.1),(x.2.2,x.1.2))
  invFun x := ((x.1.2,x.2.2),(x.1.1,x.2.1))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem double_moment : u3pow doubleCCZ = u3pow ccz * u3pow ccz := by
  have e : doubleCCZ = tensor ccz ccz ∘ shuffle := by
    funext p
    simp [doubleCCZ,Games.pairing,liftPair,prod,tensor,ccz,shuffle,firstBit,secondBit,thirdBit]
    ring
  rw [← magic_gowers,← magic_gowers,moment_fourth,moment_fourth,← tensor_moment,e]
  generalize tensor ccz ccz = f
  unfold moment
  rw [Fintype.card_congr shuffle.toEquiv]
  congr 1
  apply Fintype.sum_equiv (shuffle.toEquiv.prodCongr shuffle.symm.dualMap.toEquiv)
  intro p
  unfold mass Xi corr
  congr 2
  apply mean_eq shuffle.toEquiv
  intro x
  change phase (diff p.1 (f ∘ shuffle) x + p.2 x) =
    phase (diff (shuffle p.1) f (shuffle x) + p.2 (shuffle.symm (shuffle x)))
  simp

def row (a : Triple) := avg fun b => corr (diff b (diff a ccz)) ^ 2
theorem ccz_moment : u3pow ccz = 11/32 := by
  have h : ∀ a : Triple, row a = if a = 0 then 1 else 1/4 := by decide +kernel
  have ht : u3pow ccz = avg row := by
    unfold row
    simp only [u3pow,gowersSum_step_sq_le]
  rw [ht,avg]
  simp only [h]
  decide +kernel

theorem f3_moment : u3pow f3 = (11/32)^2 := by
  rw [← magic_gowers,fourth_perm,magic_gowers,double_moment,ccz_moment,sq]

def wires3 : List (Gate Six) :=
  [((fun x => prod x.1.1 + x.2.1),(fun x => prod x.1.2 + x.2.2)),
    ((fun x => x.1.2.1),(fun x => x.1.2.2)), ((fun x => x.1.1.1),(fun x => x.1.1.2))]

theorem f3_exact :
    (Legal wires3 ∧ f3 ∈ wires wires3 ∧ wires3.length = 3) ∧
    ∀ C : Circuit Six, f3 ∈ wires C.gates → 3 ≤ C.mcSize := by
  constructor
  · refine ⟨?_,Submodule.mem_sup_right (Submodule.mem_span_singleton_self _),rfl⟩
    simp only [wires3,Legal,wires]
    refine ⟨⟨⟨trivial,?_,?_⟩,Submodule.mem_sup_left ?_,Submodule.mem_sup_left ?_⟩,
      Submodule.mem_sup_left (add_mem (Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self _)) (Submodule.mem_sup_left ?_)),
      add_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_sup_left ?_))⟩
    all_goals intro y x; simp [cube]
  · intro C hc
    by_contra! hn
    have hd : f3 ∈ RM Six 3 :=
      Track61.RM_mono (show C.gates.length + 1 ≤ 3 from hn) (Track61.wire_degree _ C.legal hc)
    let a : Six := (((1,0),0),0)
    let b : Six := (((0,1),0),0)
    let c : Six := ((0,(1,0)),0)
    let d : Six := ((0,(0,1)),0)
    have e := ((rm_succ.mp (rm_succ.mp (rm_succ.mp hd a) b) c) Fin.elim0 d)
    change diff c (diff b (diff a f3)) d = diff c (diff b (diff a f3)) 0 at e
    exact (by decide : diff c (diff b (diff a f3)) d ≠ diff c (diff b (diff a f3)) 0) e

end Jump

end
end RhoFloor.Track79
