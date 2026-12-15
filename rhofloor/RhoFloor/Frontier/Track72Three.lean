module

public import RhoFloor.Frontier.Track72Marginals
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! Coefficient identities in the three distinct slots, so no commutation
of the tensor variables is needed. -/
@[expose] public section
namespace RhoFloor.Track72
open Matrix Equiv

abbrev V (R : Type) := Fin 3 → R
abbrev T3 (R : Type) := Fin 3 → Fin 3 → Fin 3 → R
abbrev Term (R : Type) := V R × V R × V R
variable {R : Type} [CommRing R] {r : ℕ}

def atom (a : Term R) : T3 R := fun i j k => a.1 i * a.2.1 j * a.2.2 k

def formula (t : Fin r → Term R) : T3 R := fun i j k => ∑ l, atom (t l) i j k

def Length (T : T3 R) (r : ℕ) := ∃ t : Fin r → Term R, formula t = T

def perm3 : T3 ℚ := fun i j k => if i = j ∨ j = k ∨ k = i then 0 else 1

def det3 : T3 ℤ := fun i j k =>
  if i = j ∨ j = k ∨ k = i then 0 else if i+1 = j then 1 else -1

def detQ : T3 ℚ := fun i j k => (det3 i j k : ℚ)

def glynn : Fin 4 → Term ℚ := ![
  (![1/4,1/4,1/4], ![1,1,1], ![1,1,1]),
  (![-1/4,-1/4,1/4], ![1,1,-1], ![1,1,-1]),
  (![-1/4,1/4,-1/4], ![1,-1,1], ![1,-1,1]),
  (![1/4,-1/4,-1/4], ![1,-1,-1], ![1,-1,-1])]

def five : Fin 5 → Term ℤ := ![
  (![0,-1,-1], ![1,0,0], ![0,0,1]),
  (![1,0,-1], ![0,1,0], ![1,1,1]),
  (![1,1,0], ![0,0,1], ![1,0,0]),
  (![0,0,1], ![1,1,0], ![0,1,1]),
  (![1,0,0], ![0,1,1], ![-1,-1,0])]

theorem glynn_exact : formula glynn = perm3 := by
  funext i j k
  revert i j k
  decide +kernel

theorem five_exact : formula five = det3 := by
  funext i j k
  revert i j k
  decide +kernel

def sl : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![1,0;0,-1], !![0,1;0,0], !![0,0;1,0]]

theorem sl_restriction :
    (∀ i, trace (sl i) = 0) ∧
    (∀ i j k, trace (sl i * sl j * sl k) = det3 i j k) := by
  decide +kernel

def pencil (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of (perm3 i)
def inv2 : Matrix (Fin 3) (Fin 3) ℚ := !![-1,1,1;1,-1,1;1,1,-1]

theorem noncommuting :
    inv2 * (pencil 0 + pencil 1 + pencil 2) = (2 : ℚ) • 1 ∧
    inv2 * pencil 0 * (inv2 * pencil 1) ≠ inv2 * pencil 1 * (inv2 * pencil 0) := by
  constructor
  · ext i j
    revert i j
    decide +kernel
  intro h
  have h' := congrArg (fun M => M 0 1) h
  revert h'
  decide +kernel

theorem sign_three (p : Sym 3) : weight Perm.sign p = detQ (p 0) (p 1) (p 2) := by
  let a : Sym 3 := swap 0 1
  let b : Sym 3 := swap 1 2
  let c : Sym 3 := swap 0 2
  have cases₃ : p = 1 ∨ p = a ∨ p = b ∨ p = c ∨ p = a*b ∨ p = b*a := by
    let v := fun q : Sym 3 => ![q 0,q 1,q 2]
    have inj : Function.Injective v := by
      intro r s h
      ext i : 1
      fin_cases i
      · exact congrFun h 0
      · exact congrFun h 1
      · exact congrFun h 2
    have all : ∀ x y z : Fin 3, x ≠ y → y ≠ z → z ≠ x →
        ![x,y,z] = v 1 ∨ ![x,y,z] = v a ∨ ![x,y,z] = v b ∨ ![x,y,z] = v c ∨
        ![x,y,z] = v (a*b) ∨ ![x,y,z] = v (b*a) := by
      dsimp [v,a,b,c]
      simp only [funext_iff]
      decide +kernel
    rw [← inj.eq_iff (a := p) (b := 1),← inj.eq_iff (a := p) (b := a),
      ← inj.eq_iff (a := p) (b := b),← inj.eq_iff (a := p) (b := c),
      ← inj.eq_iff (a := p) (b := a*b),← inj.eq_iff (a := p) (b := b*a)]
    exact all _ _ _ (p.injective.ne (by decide : (0 : Fin 3) ≠ 1))
      (p.injective.ne (by decide : (1 : Fin 3) ≠ 2))
      (p.injective.ne (by decide : (2 : Fin 3) ≠ 0))
  rcases cases₃ with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [weight,a,b,c,map_mul,map_one,Perm.sign_swap' ] <;> decide +kernel

theorem three_coeff (i j k : Fin 3) :
    coefficient 1 ![i,j,k] = perm3 i j k ∧ coefficient Perm.sign ![i,j,k] = detQ i j k := by
  let u : Tuple 3 := ![i,j,k]
  by_cases h : Function.Bijective u
  · let p := Equiv.ofBijective u h
    change coefficient 1 p = _ ∧ coefficient Perm.sign p = _
    rw [coeff_perm,coeff_perm,sign_three]
    have hij : i ≠ j := fun he => (by decide : (0 : Fin 3) ≠ 1) (p.injective he)
    have hjk : j ≠ k := fun he => (by decide : (1 : Fin 3) ≠ 2) (p.injective he)
    have hki : k ≠ i := fun he => (by decide : (2 : Fin 3) ≠ 0) (p.injective he)
    exact ⟨by simp [weight,perm3,hij,hjk,hki],rfl⟩
  have hd : i = j ∨ j = k ∨ k = i := by
    by_contra! bad
    apply h
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,rfl⟩
    intro a b
    fin_cases a <;> fin_cases b <;> simp [u] <;> grind
  have vanish (χ : Character 3) : coefficient χ u = 0 :=
    not_ne_iff.mp (fun hc => h ((coeff_support _ _).mp hc))
  change coefficient 1 u = _ ∧ coefficient Perm.sign u = _
  rw [vanish,vanish,perm3,detQ,det3,ite_eq_left hd,ite_eq_left hd]
  simp

end RhoFloor.Track72
