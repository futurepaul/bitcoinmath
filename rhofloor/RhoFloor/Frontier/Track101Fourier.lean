module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section
noncomputable section
namespace RhoFloor.Track101
open Real Filter Topology Finset

abbrev Sym := GaloisField 2 2
abbrev Board (h : ℕ) := Fin (2*h) → ZMod 3

theorem field_character :
    Nat.card Sym = 4 ∧ ∃ χ : ZMod 3 → Sym, χ 0 = 1 ∧ χ 1 ≠ 1 ∧
      ∀ x y, χ (x+y) = χ x * χ y := by
  have size : Nat.card Sym = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨ω,hω⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Symˣ)
  rw [Nat.card_units,size] at hω
  change orderOf ω = 3 at hω
  refine ⟨size,fun x => ↑(ω^x.val),by simp,?_,?_⟩
  · simp only [ZMod.val_one,pow_one]
    intro e
    have he := orderOf_eq_one_iff.mpr (Units.ext e : ω = 1)
    omega
  intro x y
  have he := pow_mod_orderOf ω (x.val+y.val)
  rw [hω,pow_add] at he
  simp only [ZMod.val_add,he,Units.val_mul]

theorem board_size (h : ℕ) : Fintype.card (Board h) = 9^h := by
  simp only [Board,Fintype.card_fun,ZMod.card,Fintype.card_fin,pow_mul]
  norm_num

def pairing {h : ℕ} (f x : Board h) := ∑ i, f i*x i

def transform {h : ℕ} (χ : ZMod 3 → Sym) (x : Board h → Sym) (f : Board h) :=
  ∑ u, χ (pairing f u)*x u

theorem translation {h : ℕ} (χ : ZMod 3 → Sym)
    (add : ∀ x y, χ (x+y) = χ x*χ y) (x : Board h → Sym) (a f : Board h) :
    transform χ (fun u => x (u-a)) f = χ (pairing f a)*transform χ x f := by
  unfold transform
  rw [← Equiv.sum_comp (Equiv.addRight a) (fun u => χ (pairing f u)*x (u-a)),mul_sum]
  apply sum_congr rfl
  intro u _
  change χ (pairing f (u+a))*x (u+a-a) = _
  simp only [pairing,Pi.add_apply,mul_add,sum_add_distrib,add,add_sub_cancel_right]
  ring

theorem orthogonal {h : ℕ} (χ : ZMod 3 → Sym) (z : χ 0 = 1) (nz : χ 1 ≠ 1)
    (add : ∀ x y, χ (x+y) = χ x*χ y) (a : Board h) :
    ∑ f, χ (pairing f a) = if a = 0 then 1 else 0 := by
  split
  next ha =>
    subst a
    have two : (2 : Sym) = 0 := by simpa using CharP.cast_eq_zero Sym 2
    have three : (3 : Sym) = 1 := by linear_combination two
    simp [pairing,z,three]
  next ha =>
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! all
      exact ha (funext all)
    let v : Board h := fun j => if i = j then (a i)⁻¹ else 0
    have hv : pairing v a = 1 := by simp [v,pairing,ite_mul,hi]
    have aux (f : Board h) : χ (pairing (v+f) a) = χ 1 * χ (pairing f a) := by
      rw [← add,← hv]
      simp [pairing,add_mul,sum_add_distrib]
    have e := Equiv.sum_comp (Equiv.addLeft v) (fun f => χ (pairing f a))
    simp only [Equiv.coe_addLeft,aux,← mul_sum] at e
    exact (mul_eq_zero.mp (show (χ 1-1)*(∑ f, χ (pairing f a)) = 0 by
      rw [sub_mul,e,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr nz)

theorem fourier_injective {h : ℕ} (χ : ZMod 3 → Sym) (z : χ 0 = 1) (nz : χ 1 ≠ 1)
    (add : ∀ x y, χ (x+y) = χ x*χ y) : Function.Injective (transform (h := h) χ) := by
  have inv (x : Board h → Sym) (a : Board h) :
      ∑ f, χ (pairing f (-a))*transform χ x f = x a := by
    simp only [transform,mul_sum,← mul_assoc,← add]
    rw [sum_comm]
    have e (u f : Board h) : pairing f (-a)+pairing f u = pairing f (u-a) := by
      simp [pairing,mul_add,sum_add_distrib,sub_eq_neg_add]
    simp_rw [e,← sum_mul,orthogonal χ z nz add,sub_eq_zero]
    simp [ite_mul]
  intro x y e
  funext a
  rw [← inv x a,e,inv]

theorem phase_graph {h : ℕ} (χ : ZMod 3 → Sym) (z : χ 0 = 1) (nz : χ 1 ≠ 1)
    (add : ∀ x y, χ (x+y) = χ x*χ y) (a : Board h) (x y : Board h → Sym) :
    (∃! b : Board h → Sym, b = transform χ x ∧
      transform χ y = fun f => χ (pairing f a)*b f) ↔ y = fun u => x (u-a) := by
  constructor
  · rintro ⟨b,⟨rfl,e⟩,_⟩
    apply fourier_injective χ z nz add
    rw [e]
    exact funext fun f => (translation χ add x a f).symm
  · rintro rfl
    exact ⟨transform χ x,⟨rfl,funext (translation χ add x a)⟩,fun _ h => h.1⟩

theorem uniform_sites {h : ℕ} (u v : Board h) : ∃! a, u-a = v := by
  exact ⟨u-v,by abel,fun a e => by rw [← e]; abel⟩

theorem direct_cost {M n : ℕ} (fit : 4*M ≤ n) : M*M+M ≤ n^2+n := by
  rw [sq]
  have : M ≤ n := by omega
  gcongr

end RhoFloor.Track101
