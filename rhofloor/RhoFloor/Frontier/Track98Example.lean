module

public import RhoFloor.Frontier.Track98Coverage
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace RhoFloor.Track98
open Track67 Equiv Finset Module Submodule

def toySwap : Fin 16 → Fin 16 := ![10,4,9,5,1,3,7,6,14,2,0,15,13,12,8,11]

def toy : Perm (Cube 4) :=
  (bitsIndex 4).symm.permCongr
    ⟨toySwap,toySwap,by unfold Function.LeftInverse; decide +kernel,
      by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩

theorem toy_free : Function.Involutive toy ∧ ∀ x, toy x ≠ x := by
  have a : ∀ i, toySwap (toySwap i) = i := by decide +kernel
  have b : ∀ i, toySwap i ≠ i := by decide +kernel
  constructor
  · intro x
    simp [toy,a]
  intro x
  obtain ⟨i,rfl⟩ := (bitsIndex 4).symm.surjective x
  simpa [toy] using b i

theorem toy_polar (i : Fin 4) : ∃ x y : Cube 4,
    toy 0 + toy x + toy y + toy (x+y) = Pi.single i 1 := by
  refine ⟨(bitsIndex 4).symm (![11,15,15,12] i), (bitsIndex 4).symm (![10,10,13,8] i),?_⟩
  funext j
  revert i j
  decide +kernel

private theorem cheap_zero {S : Space (Cube 4)} {f : Word (Cube 4)} (h : Cheap S 0 f) : f ∈ S := by
  obtain ⟨j,hj,Q,p,fq⟩ := h
  obtain rfl : j = 0 := by omega
  cases p
  exact fq

theorem toy_sep : Separated toy 0 0 := by
  intro f a b
  have q := cheap_zero a
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp (cheap_zero b)
  obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun B).mp hv
  have z (i : Fin 4) : c i = 0 := by
    obtain ⟨x,y,e⟩ := toy_polar i
    have t := affine_parity q x y
    have p := affine_parity (show u ∈ inputs 4 from aff_one _ hu) x y
    have h : ∑ j, c j * (toy 0 + toy x + toy y + toy (x+y)) j = 0 := by
      simp only [Pi.add_apply,Finset.sum_apply,coords,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib] at t ⊢
      linear_combination t - p
    rw [e] at h
    simpa [Pi.single_apply] using h
  simpa [z] using hu

theorem toy_local : LocalHard toy 0 4 := by
  intro f hf nc x K hK g cg
  have eq : K = ⊤ := eq_top_of_finrank_eq (by
    exact le_antisymm (finrank_le K) ((show finrank B (Cube 4) = 4 by simp [Cube,Word]).le.trans hK))
  by_contra! bad
  have same : f = g := by
    funext y
    simpa using bad (y-x) (by rw [eq]; trivial)
  exact nc (toy_sep _ (same.symm ▸ cg) ⟨0,by omega,_,.start,hf⟩)

def toyKeys (k : Bits 8) : Perm (Cube 4) := if k.val = 0 then Equiv.addRight 1 else toy

theorem toy_replay :
    Replay toyKeys (fun _ => 0) 1 0 4 ∧ Bad (toyKeys 0) 0 4 ∧
    (1 : Bits 8) ∉ Set.range (decoder (fun _ => 0)) ∧
    Perm.sign (toyKeys 1) = 1 ∧ Function.Involutive (toyKeys 1) := by
  have e : toyKeys 1 = toy := by simp [toyKeys]
  refine ⟨?_,?_,by simp [decoder],e.symm ▸ all_swap (by decide) toy toy_free.1 toy_free.2⟩
  · intro z hz
    by_cases h : z.val = 0
    · exact ⟨0,0,Or.inr ⟨0,0,0,0,0,8,by decide⟩,by decide,Fin.ext h.symm⟩
    rw [toyKeys,ite_eq_right h] at hz
    exact (hz.elim (fun f => f toy_sep) (fun f => f toy_local)).elim
  left
  have iden : toyKeys 0 = Equiv.addRight 1 := by simp [toyKeys]
  rw [iden]
  intro h
  have c : Cheap (inputs 4) 0 (coords id 0) := ⟨0,by decide,_,.start,aff_mem _ _⟩
  have o : coords (id : Cube 4 → Cube 4) 0 ∈ aff (coords (Equiv.addRight 1)) := by
    have e : coords (id : Cube 4 → Cube 4) 0 = coords (Equiv.addRight 1) 0 + 1 := by
      ext x
      simp [coords,add_assoc]
    rw [e]
    exact add_mem (aff_mem _ _) (one_le.mp (aff_one _))
  obtain ⟨u,hu⟩ := Submodule.mem_one.mp (h _ c ⟨0,by decide,_,.start,o⟩)
  have a : u = 0 := congrFun hu 0
  have b : u = 1 := congrFun hu 1
  exact zero_ne_one (a.symm.trans b)

end RhoFloor.Track98
