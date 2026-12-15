module
public import RhoFloor.Frontier.Track91Budgets

@[expose] public section
noncomputable section
namespace RhoFloor.Track91
open RhoFloor.Frontier.Track52 Finset

variable {k r p : ℕ}

def uncond (k r : ℕ) := sInf {n | Solver k r n}
def cond (p : ℕ) (W : Pool (Bits k)) (r : ℕ) :=
  sInf {n | ∃ m, n = p+m ∧ Corrects W r m}

private theorem full_row (p : Slot k) :
    ∃ W, Build (Input k) ((univ : Finset (Slot k)).card-1) W ∧
      (fun x => unpack (L x) p) ∈ W := by
  let f (x : Bits k) := unpack (L x) p
  have h (x y : Bits k) : f (x+y) = f x + f y := by
    unfold f; rw [L_add]; cases e : p.1 <;> simp [unpack,e]
  have hz : f 0 = 0 := by simp [f,L_zero,unpack]
  let v (q : Slot k) (x : Bits k) := if x q = 0 then (0 : Bits k) else atom q
  have hv (q) : (fun x => f (v q x)) ∈ Input k := by
    rcases (show ∀ t : ZMod 2, t=0 ∨ t=1 by decide) (f (atom q)) with he|he
    · exact Or.inl (funext fun x => by simp [v,apply_ite,hz,he])
    refine Or.inr (Or.inr ⟨q,?_⟩)
    funext x
    simp only [v,apply_ite,hz,he]
    exact (show ∀ t : ZMod 2, (if t=0 then 0 else 1) = t by decide) _
  obtain ⟨W,b,hw⟩ := xor_sum (W := Input k) (Or.inl rfl) univ _ hv
  have he (x) (s : Finset (Slot k)) : ∑ q ∈ s, f (v q x) = f (∑ q ∈ s, v q x) := by
    induction s using Finset.induction_on with
    | empty => simp [hz]
    | insert i s hi ih => rw [sum_insert hi,sum_insert hi,ih,h]
  have he' (x) : ∑ q, v q x = x := by
    funext q
    rw [Finset.sum_apply q univ (fun i => v i x : Slot k → Slot k → ZMod 2)]
    rw [Fintype.sum_eq_single q (fun i hi => by simp [v,ite_apply,atom,Ne.symm hi])]
    rcases (show ∀ t : ZMod 2, t=0 ∨ t=1 by decide) (x q) with e|e <;> simp [v,e,atom]
  simp only [he,he'] at hw
  exact ⟨W,b,hw⟩

theorem solver_min (k r : ℕ) : Solver k r (uncond k r) := by
  obtain ⟨W,p,h⟩ := batch_build (fun i W => (fun x : Bits k => unpack (L x) i) ∈ W)
    (fun _ _ _ h e => h e) full_row
  exact Nat.sInf_mem (s := {n | Solver k r n}) ⟨_,W,L,p,h,fun _ _ => rfl⟩

theorem return_fare {W : Pool (Bits k)} (h : Plant k p W) (r : ℕ) :
    cond p W r ≤ p + 12*(3^k)^2 + uncond k (min (2*(3^k)^2) (r*(r-1))) := by
  rw [Nat.add_assoc]
  exact Nat.sInf_le (s := {n | ∃ m, n = p+m ∧ Corrects W r m})
    ⟨_,rfl,conditional_repair h (solver_min _ _)⟩

end RhoFloor.Track91
