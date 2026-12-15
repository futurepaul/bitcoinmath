module

public import RhoFloor.Frontier.Track76Boundary
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
noncomputable section
namespace RhoFloor.Track85.Boolean
open LinearMap Fintype

abbrev Bits (d : ℕ) := Fin d → ZMod 2
abbrev Mixer (d : ℕ) := Bits d →ₗ[ZMod 2] Bits d
variable {d : ℕ}

def respects (L : Mixer d) := ∀ x y, L (x * y) = L x * L y

def select (p : Fin d → Option (Fin d)) : Mixer d :=
  LinearMap.pi fun j => (p j).elim 0 fun i => proj i

theorem select_spec (p : Fin d → Option (Fin d)) (x : Bits d) (j : Fin d) :
    select p x j = (p j).elim 0 x := by
  simp only [select,pi_apply]
  cases p j <;> rfl

theorem select_ok (p : Fin d → Option (Fin d)) : respects (select p) := by
  intro x y
  funext j
  simp only [Pi.mul_apply,select_spec]
  cases p j <;> simp

theorem rows (L : Mixer d) : respects L ↔ ∃ p, L = select p := by
  constructor
  · intro h
    have row (j : Fin d) : ∃ u : Option (Fin d), ∀ x, L x j = u.elim 0 x := by
      by_cases hz : ∀ x, L x j = 0
      · exact ⟨none,hz⟩
      push Not at hz
      obtain ⟨y,hy⟩ := hz
      have hh : ∃ i, L (Pi.single i (y i)) j ≠ 0 := by
        by_contra! hn
        apply hy
        have e := congrArg (fun z => L z j) (Finset.univ_sum_single y)
        simpa [map_sum,Finset.sum_apply,hn] using e.symm
      obtain ⟨i,hi⟩ := hh
      refine ⟨some i,fun x => ?_⟩
      have eq : x * Pi.single i (y i) = x i • (Pi.single i (y i) : Bits d) := by
        funext k
        by_cases he : k = i <;> simp [he]
      apply mul_right_cancel₀ hi
      have e := congrFun (h x (Pi.single i (y i))) j
      rw [eq,map_smul] at e
      exact e.symm
    choose p hp using row
    exact ⟨p,LinearMap.ext fun x => funext fun j => (hp j x).trans (select_spec p x j).symm⟩
  rintro ⟨p,rfl⟩
  exact select_ok _

theorem unique : Function.Injective (select (d := d)) := by
  intro p q h
  funext j
  have he (x : Bits d) : (p j).elim 0 x = (q j).elim 0 x := by
    rw [← select_spec,← select_spec,h]
  cases a : p j <;> cases b : q j
  · rfl
  · simpa [a,b] using he 1
  · simpa [a,b] using he 1
  rename_i i k
  by_cases e : k = i
  · rw [e]
  simpa [a,b,Pi.single_apply,e] using he (Pi.single i 1)

def permute (p : Equiv.Perm (Fin d)) : Mixer d := select (fun i => some (p i))

theorem permutation (L : Mixer d) :
    respects L ∧ Function.Bijective L ↔ ∃ p, L = permute p := by
  constructor
  · rintro ⟨h,b⟩
    obtain ⟨q,rfl⟩ := (rows L).mp h
    obtain ⟨u,hu⟩ := b.2 1
    have hh (j : Fin d) : ∃ i, q j = some i := by
      cases hj : q j with
      | some i => exact ⟨i,rfl⟩
      | none => have := congrFun hu j; simp [select_spec,hj] at this
    choose p hp using hh
    have inj : Function.Injective p := by
      intro i j e
      obtain ⟨x,hx⟩ := b.2 (Pi.single i 1)
      have eq : select q x j = select q x i := by rw [select_spec,select_spec,hp,hp,e]
      by_contra ne
      simp [hx,Ne.symm ne] at eq
    exact ⟨Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩,congrArg select (funext hp)⟩
  rintro ⟨p,rfl⟩
  refine ⟨select_ok _, ?_⟩
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun x i => x (p.symm i), ?_, ?_⟩ <;> intro x <;> funext i <;>
    simp [permute,select_spec]

theorem counts (n : ℕ) :
    Nat.card {L : Mixer n // respects L} = (n+1)^n ∧
    Nat.card {L : Mixer n // respects L ∧ Function.Bijective L} = n.factorial := by
  let a : (Fin n → Option (Fin n)) → {L : Mixer n // respects L} :=
    fun p => ⟨select p, select_ok p⟩
  have ha : Function.Bijective a :=
    ⟨fun _ _ e => unique (congrArg Subtype.val e), fun L => by
      obtain ⟨p,hp⟩ := (rows _).mp L.property
      exact ⟨p,Subtype.ext hp.symm⟩⟩
  let b : Equiv.Perm (Fin n) → {L : Mixer n // respects L ∧ Function.Bijective L} :=
    fun p => ⟨permute p,(permutation _).mpr ⟨p,rfl⟩⟩
  have hb : Function.Bijective b := by
    constructor
    · intro p q e
      exact Equiv.ext fun i => Option.some.inj (congrFun
        (unique (a₁ := fun j => some (p j)) (a₂ := fun j => some (q j)) (congrArg Subtype.val e)) i)
    intro L
    obtain ⟨p,hp⟩ := (permutation _).mp L.property
    exact ⟨p,Subtype.ext hp.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective a ha),← Nat.card_congr (Equiv.ofBijective b hb)]
  simp [Nat.card_eq_fintype_card,card_perm]

theorem shift_blocked (L : Mixer d) (a b j : Fin d) (hne : a ≠ b)
    (ha : L (Pi.single a 1) j = 1) (hb : L (Pi.single b 1) j = 1) : ¬respects L := by
  intro h
  have hz : (Pi.single a 1 : Bits d) * Pi.single b 1 = 0 := by
    funext k
    by_cases e : k = a <;> simp [Pi.single_apply,e,hne]
  have e := congrFun (h (Pi.single a 1) (Pi.single b 1)) j
  simp [hz,ha,hb] at e

end RhoFloor.Track85.Boolean
