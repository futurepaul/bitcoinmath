module
public import RhoFloor.Frontier.Track119Grid
public import Mathlib.Data.Sym.Card

@[expose] public section
namespace RhoFloor.Track119
open Finset Module Track105 Track114 Track115
open scoped Classical
noncomputable section

abbrev Cell := Grid Unit (Fin 4) (Fin 4)
abbrev Rim := {x : Cell // x.2.1 = 0 ∨ x.2.2 = 0}
abbrev Parameters := (Rim → ℚ) × (Sym2 Rim → ℚ)
abbrev Coefficients := Sym2 Cell → ℚ

def extendRim (f : Rim → ℚ) (x : Cell) :=
  f ⟨((),x.2.1,0),Or.inr rfl⟩+f ⟨((),0,x.2.2),Or.inl rfl⟩-f ⟨((),0,0),Or.inl rfl⟩

theorem on_rim (f : Rim → ℚ) (x : Rim) : extendRim f x = f x := by
  obtain ⟨⟨⟨⟩,i,j⟩,h⟩ := x
  change i = 0 ∨ j = 0 at h
  rcases h with rfl|rfl <;> simp [extendRim]

theorem extend_additive (f : Rim → ℚ) : additive (extendRim f) := by
  exact ⟨fun _ i => f ⟨((),i,0),Or.inr rfl⟩,
    fun _ j => f ⟨((),0,j),Or.inl rfl⟩-f ⟨((),0,0),Or.inl rfl⟩,
    fun _ _ _ => by simp [extendRim]; ring⟩

theorem reconstruct {f : Cell → ℚ} (h : additive f) (x : Cell) :
    extendRim (fun p => f p.val) x = f x := by
  obtain ⟨⟨⟩,i,j⟩ := x
  obtain ⟨u,v,e⟩ := h
  simp [extendRim,e]
  ring

def liftPair (m : Sym2 Rim → ℚ) (x y : Cell) :=
  extendRim (fun p => extendRim (fun q => m s(p,q)) y) x

theorem lift_sym (m : Sym2 Rim → ℚ) : symmetric (liftPair m) := by
  intro x y
  simp only [liftPair,extendRim]
  have e (i j : Rim) : m s(i,j) = m s(j,i) := congrArg m Sym2.eq_swap
  simp only [e]
  ring

def pack : Parameters →ₗ[ℚ] Coefficients where
  toFun p := Sym2.lift ⟨fun x y => if x = y then extendRim p.1 x else liftPair p.2 x y,by
    intro x y
    by_cases h : x = y
    · rw [h]
    simp [h,Ne.symm h,lift_sym p.2 x y]⟩
  map_add' p q := by
    funext i
    induction i using Sym2.ind with
    | _ x y =>
      simp only [Pi.add_apply,Sym2.lift_mk,Prod.fst_add,Prod.snd_add]
      split <;> simp only [liftPair,extendRim,Pi.add_apply] <;> ring
  map_smul' a p := by
    funext i
    induction i using Sym2.ind with
    | _ x y =>
      simp only [Pi.smul_apply,Sym2.lift_mk,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply]
      split <;> simp only [liftPair,extendRim,Pi.smul_apply,smul_eq_mul] <;> ring

theorem pack_at (p : Parameters) (x y : Cell) :
    pack p s(x,y) = if x = y then extendRim p.1 x else liftPair p.2 x y := rfl

def other (i : Fin 4) : Fin 4 := if i = 0 then 1 else 0
theorem other_ne : ∀ i, other i ≠ i := by decide

theorem recover_pair (p : Parameters) (x y : Cell) :
    complete (fun i j => pack p s(i,j))
      (corner (fun i j => pack p s(i,j)) other other) x y = liftPair p.2 x y := by
  by_cases h : x = y
  · subst x
    obtain ⟨⟨⟩,i,j⟩ := y
    simp [complete,corner,pack_at,other_ne,liftPair,extendRim]
    ring
  simp [complete,h,pack_at]

theorem pack_injective : Function.Injective pack := by
  intro p q h
  apply Prod.ext
  · funext i
    simpa only [pack_at,ite_true,on_rim] using congrFun h s(i.val,i.val)
  funext i
  induction i using Sym2.ind with
  | _ x y =>
    have eq : liftPair p.2 x y = liftPair q.2 x y := by
      rw [← recover_pair,← recover_pair,h]
    simpa only [liftPair,on_rim] using eq

theorem packed_iff (w : Coefficients) (c : ℚ) :
    w ∈ pack.range ↔ invariant additive
      (score c (fun x => w s(x,x)) (fun x y => w s(x,y))) := by
  let M (x y : Cell) := w s(x,y)
  have sym : symmetric M := fun _ _ => congrArg w Sym2.eq_swap
  rw [global_criterion _ _ _ sym other other other_ne other_ne 0 0]
  constructor
  · rintro ⟨p,rfl⟩
    unfold M
    simp only [recover_pair]
    simp only [pack_at,ite_true]
    exact ⟨extend_additive _,fun y => extend_additive _⟩
  rintro ⟨h,g⟩
  let A := complete M (corner M other other)
  have hs : symmetric A := completion_symmetric sym _
  let m := Sym2.lift (α := Rim) ⟨fun i j => A i.val j.val,fun _ _ => hs ..⟩
  have u (x y : Cell) : liftPair m x y = A x y := by
    have r (i : Rim) : extendRim (fun j => m s(i,j)) y = A i y := by
      change extendRim (fun j => A i j) y = A i y
      have a : additive (A i) := by
        rw [show A i = fun j => A j i from funext (hs i)]
        exact g i
      exact reconstruct a _
    simp only [liftPair,r]
    exact reconstruct (g y) x
  refine ⟨(fun x => w s(x.val,x.val),m),?_⟩
  funext i
  induction i using Sym2.ind with
  | _ x y =>
    rw [pack_at]
    split
    · rename_i e
      subst y
      exact reconstruct h x
    rename_i e
    exact (u x y).trans (by simp [A,complete,e,M])

theorem rank_certificate :
    finrank ℚ Coefficients = 136 ∧ finrank ℚ pack.range = 35 ∧
    finrank ℚ (Coefficients ⧸ pack.range) = 101 := by
  have u : Fintype.card Rim = 7 := by
    rw [Fintype.card_subtype]
    decide +kernel
  have v : Fintype.card Cell = 16 := by simp [Cell,Grid]
  have d : finrank ℚ Coefficients = 136 := by
    rw [Module.finrank_pi,Sym2.card,v]
    decide
  have r : finrank ℚ pack.range = 35 := by
    rw [LinearMap.finrank_range_of_inj pack_injective,finrank_prod,
      Module.finrank_pi,Module.finrank_pi,Sym2.card,u]
    decide
  have t := Submodule.finrank_quotient_add_finrank pack.range
  exact ⟨d,r,by omega⟩

end
end RhoFloor.Track119
