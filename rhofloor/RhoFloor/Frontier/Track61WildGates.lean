module

public import RhoFloor.Frontier.Track61WireProducts

@[expose] public section

namespace RhoFloor.Track61
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58

open Matrix
namespace Wild

variable {m : ℕ}
abbrev X (m : ℕ) := Pairs (m+1)

def cross (m : ℕ) : Matrix (Fin m) (Fin m) Bit := Matrix.of (fun _ _ => 1) - 1

theorem cross_sq (t : ℕ) : cross (2*t) * cross (2*t) = 1 := by
  let J : Matrix (Fin (2*t)) (Fin (2*t)) Bit := Matrix.of fun _ _ => 1
  have he : J*J = 0 := by
    ext i j
    simp [J,Matrix.mul_apply,show (2:Bit) = 0 by decide]
  change (J-1)*(J-1) = _
  rw [sub_mul,mul_sub,he,mul_one,one_mul]
  ext i j
  simp only [Matrix.sub_apply,Matrix.zero_apply]
  simp only [sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
  rw [zero_add,← add_assoc,twice,zero_add]

def raw (x : X m) : Cube m := fun i => x.1 i.succ
def Y (i : Fin m) : BoolFn (X m) := fun x => (cross m *ᵥ raw x) i
def Z (i : Fin m) : BoolFn (X m) := fun x => x.2 i.succ
def left (m : ℕ) : BoolFn (X m) := fun x => x.1 0
def right (m : ℕ) : BoolFn (X m) := fun x => x.2 0
def base (m : ℕ) : Gate (X m) := (left m,right m)
def seed (m : ℕ) := left m * right m

theorem cross_apply (x : Cube m) (i : Fin m) :
    (cross m *ᵥ x) i = x i + ∑ j, x j := by
  rw [cross,Matrix.sub_mulVec,one_mulVec,Pi.sub_apply]
  simp [mulVec,dotProduct,sub_eq_add_neg,ZMod.neg_eq_self_mod_two,add_comm]

theorem left_low : left m ∈ RM (X m) 1 := by intro y x; simp [cube,left]
theorem right_low : right m ∈ RM (X m) 1 := by intro y x; simp [cube,right]

theorem y_low (i : Fin m) : Y i ∈ RM (X m) 1 := by
  intro y x
  have he : raw (x + y 0) = raw x + raw (y 0) := rfl
  simp only [cube,LinearMap.comp_apply,LinearMap.id_apply,diff_apply,Y,he,mulVec_add,
    Pi.add_apply,zero_add,add_sub_cancel_left,show raw (0 : X m) = 0 by rfl,mulVec_zero,
    Pi.zero_apply,sub_zero]

theorem z_low (i : Fin m) : Z i ∈ RM (X m) 1 := by intro y x; simp [cube,Z]

theorem seed_low : seed m ∈ RM (X m) 2 := RM_mul left_low right_low

def y (p : Option (Fin m)) : BoolFn (X m) := p.elim (∑ i, Y i) Y
def z (p : Option (Fin m)) : BoolFn (X m) := p.elim (∑ i, Z i) Z
def step (p : Option (Fin m)) : Gate (X m) := (seed m + y p,z p)
def out (p : Option (Fin m)) := (step p).1 * (step p).2

theorem y_affine (p : Option (Fin m)) : y p ∈ RM (X m) 1 := by
  cases p with
  | some i => exact y_low i
  | none => exact show (∑ i : Fin m, Y i) ∈ RM _ 1 from Submodule.sum_mem _ fun i _ => y_low i

theorem z_affine (p : Option (Fin m)) : z p ∈ RM (X m) 1 := by
  cases p with
  | some i => exact z_low i
  | none => exact show (∑ i : Fin m, Z i) ∈ RM _ 1 from Submodule.sum_mem _ fun i _ => z_low i

theorem out_degree (p : Option (Fin m)) : out p ∈ RM (X m) 3 :=
  RM_mul (add_mem seed_low (RM_mono (by decide : 1 ≤ 2) (y_affine p))) (z_affine p)

/-- Invertible input coordinates make the final output literally S₂. -/
theorem cancel (t : ℕ) :
    seed (2*t) + ∑ p : Option (Fin (2*t)), out p = S₂ (2*t+1) := by
  funext x
  have h (i : Fin (2*t)) :
      Y i x + (∑ j, Y j x) = x.1 i.succ := by
    have hh := cross_apply (cross _ *ᵥ raw x) i
    rw [mulVec_mulVec,cross_sq,one_mulVec] at hh
    exact hh.symm
  rw [Pi.add_apply,Finset.sum_apply,Fintype.sum_option,S₂,Fin.sum_univ_succ]
  congr 1
  change (seed _ x + (∑ i, Y i) x) * (∑ i, Z i) x +
    (∑ i, (seed _ x + Y i x) * Z i x) = _
  rw [Finset.sum_apply,Finset.sum_apply,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← add_mul,add_add_add_comm,twice,zero_add,add_comm (∑ j, Y j x),h]
  rfl

def a (m : ℕ) : X m := (Pi.single 0 1,0)
def b (m : ℕ) : X m := (0,Pi.single 0 1)
def test (i : Fin m) : X m := (0,Pi.single i.succ 1)

def detect (m : ℕ) : BoolFn (X m) →ₗ[Bit] Cube m :=
  LinearMap.pi fun i => ((LinearMap.proj (test i) : BoolFn (X m) →ₗ[Bit] Bit) -
    (LinearMap.proj 0 : BoolFn (X m) →ₗ[Bit] Bit)).comp ((diff (b m)).comp (diff (a m)))

theorem detect_low (f : BoolFn (X m)) (hf : f ∈ RM _ 2) : detect m f = 0 := by
  funext i
  exact sub_eq_zero.mpr (show diff (b m) (diff (a m) f) (test i) = diff (b m) (diff (a m) f) 0
    from hf ![a m,b m] _)

theorem seed_diff (w : BoolFn (X m)) (ha : ∀ x, w (x+a m) = w x)
    (hb : ∀ x, w (x+b m) = w x) (x : X m) :
    diff (b m) (diff (a m) (seed m * w)) x = w x := by
  simp only [diff_apply,Pi.mul_apply,ha,hb]
  simp only [Pi.mul_apply,seed,left,right,a,b,Prod.fst_add,Prod.snd_add,
    Pi.add_apply,Pi.single_eq_same,Pi.zero_apply]
  ring

theorem z_shift (p : Option (Fin m)) (d : X m) (hd : ∀ i : Fin m, d.2 i.succ = 0)
    (x : X m) : z p (x+d) = z p x := by
  cases p <;> simp [z,Finset.sum_apply,Z,hd]

theorem detect_out (p : Option (Fin m)) (i : Fin m) :
    detect m (out p) i = p.elim 1 (fun j => if i = j then 1 else 0) := by
  have h : out p = seed m * z p + y p * z p := add_mul _ _ _
  rw [h,map_add,detect_low _ (RM_mul (y_affine p) (z_affine p)),add_zero]
  have ha := z_shift p (a m) (by simp [a])
  have hb := z_shift p (b m) (by simp [b])
  change diff (b m) (diff (a m) (seed m * z p)) (test i) -
    diff (b m) (diff (a m) (seed m * z p)) 0 = _
  rw [seed_diff _ ha hb,seed_diff _ ha hb]
  cases p <;> simp [z,Z,test,Finset.sum_apply,Pi.single_apply,eq_comm]

theorem is_wild (hm : 1 ≤ m) (p : Option (Fin m)) : ¬ IsDCleanGate 2 (step p) := by
  intro h
  have he : detect m (out p) = 0 := detect_low _ h.2.2
  cases p with
  | none => simpa [detect_out] using congrFun he ⟨0,hm⟩
  | some i => simpa [detect_out] using congrFun he i

def gates (l : List (Option (Fin m))) := l.map step ++ [base m]

theorem build (l : List (Option (Fin m))) :
    Legal (gates l) ∧ RM (X m) 1 ≤ wires (gates l) ∧ seed m ∈ wires (gates l) ∧
      ∀ p ∈ l, out p ∈ wires (gates l) := by
  induction l with
  | nil =>
    exact ⟨⟨True.intro,left_low,right_low⟩,le_sup_left,
      mem_sup_right (mem_span_singleton_self _),by simp⟩
  | cons p l ih =>
    obtain ⟨hl,ha,hg,ho⟩ := ih
    exact ⟨⟨hl,add_mem hg (ha (y_affine p)),ha (z_affine p)⟩,ha.trans le_sup_left,
      mem_sup_left hg,by
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact mem_sup_right (mem_span_singleton_self _)
        · exact mem_sup_left (ho j hj)⟩

theorem wild_list (hm : 1 ≤ m) (l : List (Option (Fin m))) :
    wild 2 (gates l) = l.map out := by
  classical
  induction l with
  | nil =>
    have hc : IsDCleanGate 2 (base m) :=
      ⟨affine_low le_rfl left_low,affine_low le_rfl right_low,seed_low⟩
    simp [gates,wild,hc]
  | cons p l ih =>
    change wild 2 (step p :: gates l) = _
    rw [wild,ite_eq_right (is_wild hm p),ih]; rfl

end Wild

end
end RhoFloor.Track61
