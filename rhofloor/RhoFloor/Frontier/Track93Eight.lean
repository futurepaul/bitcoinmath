module

public import RhoFloor.Frontier.Track93Matrix

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

open Equiv

def bits (i : Fin 256) : Cube 8 := fun j =>
  if (BitVec.ofFin (w:=8) i).getLsbD j then 1 else 0

theorem bits_bijective : Function.Bijective bits := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro a b h
    have eq : BitVec.ofFin (w:=8) a = BitVec.ofFin (w:=8) b := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have e := congrFun h ⟨i,hi⟩
      simp only [bits] at e
      revert e
      cases (BitVec.ofFin (w:=8) a).getLsbD i <;>
        cases (BitVec.ofFin (w:=8) b).getLsbD i <;> simp
    exact congrArg BitVec.toFin eq
  rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,ZMod.card]; decide

def punctured : Finset (Cube 8) := univ.filter fun x => (support x).card ∈ Icc 1 3

def parts (g : Word (Cube 8)) (c : B) :=
  ((List.finRange 256).filter fun i =>
    decide ((support (bits i)).card ∈ Icc 1 3 ∧ g (bits i) = c)).map bits

def paired (g : Word (Cube 8)) : Perm (Cube 8) :=
  (parts g 0).formPerm * (parts g 1).formPerm

theorem parts_mem (g : Word (Cube 8)) (c : B) (x : Cube 8) :
    x ∈ parts g c ↔ x ∈ punctured ∧ g x = c := by
  obtain ⟨i,rfl⟩ := bits_bijective.surjective x
  simp [parts,bits_bijective.injective.eq_iff,punctured]

theorem parts_step (g : Word (Cube 8)) (c : B) (x : Cube 8) (h : x ∈ parts g c) :
    paired g x = (parts g c).formPerm x := by
  rw [paired,Perm.mul_apply]
  rcases bit c with rfl|rfl
  · rw [List.formPerm_apply_of_notMem (l := parts g 1) (x := x) (by
      simp [parts_mem,((parts_mem _ _ _).mp h).2])]
  have e := ((parts_mem _ _ _).mp (List.formPerm_apply_mem_of_mem h)).2
  exact List.formPerm_apply_of_notMem (by simp [parts_mem,e])

theorem parts_invariant (g : Word (Cube 8)) :
    g ∘ paired g = g ∧ ∀ x ∉ punctured, paired g x = x := by
  have fix (x) (h : x ∉ punctured) : paired g x = x := by
    rw [paired,Perm.mul_apply,List.formPerm_apply_of_notMem (l := parts g 1) (by simp [parts_mem,h]),
      List.formPerm_apply_of_notMem (by simp [parts_mem,h])]
  refine ⟨funext fun x => ?_,fix⟩
  by_cases h : x ∈ punctured
  · have mem := (parts_mem g (g x) x).mpr ⟨h,rfl⟩
    rw [Function.comp_apply,parts_step _ _ _ mem]
    exact ((parts_mem _ _ _).mp (List.formPerm_apply_mem_of_mem mem)).2
  simp [fix x h]

theorem parts_rank (g : Word (Cube 8)) (size : (parts g 0).length + (parts g 1).length = 92)
    (long : ∀ c, 2 ≤ (parts g c).length) :
    Perm.sign (paired g) = 1 ∧ (paired g).support = punctured ∧ punctured.card = 92 ∧
    dim (LinearMap.range (matrix (paired g) punctured 3)) = 90 := by
  have nd (c) : (parts g c).Nodup := List.Nodup.map bits_bijective.injective
    ((List.nodup_finRange _).filter _)
  have card : punctured.card = 92 := by
    have eq : punctured = (parts g 0).toFinset ∪ (parts g 1).toFinset := by
      ext x; simp only [mem_union,List.mem_toFinset,parts_mem,← and_or_left,bit,and_true]
    have dis : Disjoint (parts g 0).toFinset (parts g 1).toFinset := by
      simp only [disjoint_left,List.mem_toFinset,parts_mem]; grind
    rw [eq,card_union_of_disjoint dis,List.toFinset_card_of_nodup (nd _),
      List.toFinset_card_of_nodup (nd _),size]
  have rank := two_cycle_rank (X := punctured) (d := 3) (P := paired g) (by decide)
    (fun _ h => (mem_Icc.mp (mem_filter.mp h).2).2) (parts_invariant g).2 g (parts g)
    nd (fun c e => by have := long c; simp [e] at this) (parts_mem g) (parts_step g)
  refine ⟨?_,?_,card,by omega⟩
  · rw [paired,map_mul,cycle_sign (nd _) (long _),cycle_sign (nd _) (long _),
      neg_mul_neg,← pow_add,size]
    decide
  ext x
  rw [Perm.mem_support]
  refine ⟨fun h => Classical.byContradiction fun he => h ((parts_invariant g).2 x he),fun hx => ?_⟩
  have mem := (parts_mem g (g x) x).mpr ⟨hx,rfl⟩
  rw [parts_step _ _ _ mem]
  exact (List.formPerm_apply_mem_ne_self_iff _ (nd _) x mem).mpr (long _)

def adversary (x : Cube 8) := x 0 * x 1 + x 2 * x 3

def topSplit (x : Cube 8) : B := if (support x).card = 3 then x 0 else 0

theorem adversary_cheap : Cheap (Masks 8) 2 adversary ∧
    adversary (bits 0) ≠ adversary (bits 3) := by
  let v := coords (id : Cube 8 → Cube 8)
  let S := Masks 8
  have p : Program S 1 (plus S (v 0*v 1)) :=
    .gate .start (aff_mem v 0) (aff_mem v 1)
  have p' := p.gate (p.le (aff_mem v 2)) (p.le (aff_mem v 3))
  refine ⟨⟨_,le_rfl,_,p',add_mem (mem_sup_left (new_mem S (v 0*v 1))) (new_mem _ _)⟩,?_⟩
  decide +kernel

theorem eight_blind :
    (parts adversary 0).length = 78 ∧ (parts adversary 1).length = 14 ∧
    Perm.sign (paired adversary) = 1 ∧ (paired adversary).support = punctured ∧
    punctured.card = 92 ∧ dim (LinearMap.range (matrix (paired adversary) punctured 3)) = 90 ∧
    ∀ f ∈ Poly 8 3, moment f (adversary ∘ paired adversary) = 0 := by
  have a : (parts adversary 0).length = 78 := by decide +kernel
  have b : (parts adversary 1).length = 14 := by decide +kernel
  obtain ⟨ev,mv,ca,ra⟩ := parts_rank adversary (by omega) (fun c => by
    rcases bit c with rfl|rfl <;> omega)
  refine ⟨a,b,ev,mv,ca,ra,fun f hf => ?_⟩
  rw [(parts_invariant adversary).1]
  exact low_moment hf (cheap_degree adversary_cheap.1) (by decide)

theorem eight_other :
    (parts topSplit 0).length = 71 ∧ (parts topSplit 1).length = 21 ∧
    Perm.sign (paired topSplit) = 1 ∧ (paired topSplit).support = punctured ∧
    punctured.card = 92 ∧ dim (LinearMap.range (matrix (paired topSplit) punctured 3)) = 90 := by
  have a : (parts topSplit 0).length = 71 := by decide +kernel
  have b : (parts topSplit 1).length = 21 := by decide +kernel
  exact ⟨a,b,parts_rank topSplit (by omega) fun c => by rcases bit c with rfl|rfl <;> omega⟩

end RhoFloor.Track93
