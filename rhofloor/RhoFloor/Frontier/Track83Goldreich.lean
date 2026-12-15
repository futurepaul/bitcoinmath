module

public import RhoFloor.Frontier.Track83Split

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

variable {n : ℕ}

def pFive (a b c d e : Bits n) := a+b+c+d*e
def encOne (a b c d e r : Bits n) := (d*e+r,a+b+c-r)
def encTwo (a b c d e : Bits n) (m : Bits n × Bits n) := (d*e+m.1,a-m.1+m.2,b+c-m.2)

def decOne (y : Bits n × Bits n) := y.1+y.2
def decTwo (y : Bits n × Bits n × Bits n) := y.1+y.2.1+y.2.2

theorem one_mask (a b c d e : Bits n) :
    (∀ y, (∃! r, encOne a b c d e r = y) ↔ decOne y = pFive a b c d e) ∧
    Function.Surjective (fun r => (encOne a b c d e r).1) ∧
    Function.Surjective (fun r => (encOne a b c d e r).2) := by
  refine ⟨?_,fun z => ⟨z-d*e,by simp [encOne]⟩,fun z => ⟨a+b+c-z,by simp [encOne]⟩⟩
  rintro ⟨x,y⟩
  simp only [encOne,decOne,pFive,Prod.mk.injEq]
  constructor
  · rintro ⟨r,⟨rfl,rfl⟩,_⟩; abel
  intro h
  refine ⟨x-d*e,⟨by abel,?_⟩,fun r hr => ?_⟩
  · rw [← add_left_cancel_iff (a := x)]
    exact (by abel : x + (a+b+c-(x-d*e)) = a+b+c+d*e).trans h.symm
  rw [← hr.1]; abel

theorem two_masks (a b c d e : Bits n) :
    (∀ y, (∃! m, encTwo a b c d e m = y) ↔ decTwo y = pFive a b c d e) ∧
    Function.Surjective (fun m => (encTwo a b c d e m).1) ∧
    Function.Surjective (fun m => (encTwo a b c d e m).2) := by
  refine ⟨?_,fun z => ⟨(z-d*e,0),by simp [encTwo]⟩,?_⟩
  · rintro ⟨x,y,z⟩
    simp only [encTwo,decTwo,pFive,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨r,s⟩,⟨rfl,rfl,rfl⟩,_⟩; abel
    intro h
    refine ⟨(x-d*e,b+c-z),⟨by dsimp; abel,?_,by dsimp; abel⟩,?_⟩
    · apply add_left_cancel (a := x)
      apply add_right_cancel (b := z)
      exact (by abel : x + (a-(x-d*e)+(b+c-z)) + z = a+b+c+d*e).trans h.symm
    rintro ⟨r,s⟩ hr
    rw [← hr.1,← hr.2.2]
    exact Prod.ext (by dsimp; abel) (by dsimp; abel)
  rintro ⟨y,z⟩
  refine ⟨(a+(b+c-z)-y,b+c-z),?_⟩
  simp only [encTwo,Prod.mk.injEq]
  constructor <;> abel

theorem p5_reduction {X : Type} (a b c d e : X → Bits n) :
    let G := fun x => pFive (a x) (b x) (c x) (d x) (e x)
    (∀ y, (∀ x r, encOne (a x) (b x) (c x) (d x) (e x) r ≠ y) →
      ∀ x, G x ≠ decOne y) ∧
    (∀ y, (∀ x m, encTwo (a x) (b x) (c x) (d x) (e x) m ≠ y) →
      ∀ x, G x ≠ decTwo y) := by
  intro G
  constructor
  · intro y hy x h
    obtain ⟨r,hr,_⟩ := ((one_mask (a x) (b x) (c x) (d x) (e x)).1 y).mpr h.symm
    exact hy x r hr
  intro y hy x h
  obtain ⟨m,hm,_⟩ := ((two_masks (a x) (b x) (c x) (d x) (e x)).1 y).mpr h.symm
  exact hy x m hm

theorem mask_counts (s M : ℕ) :
    Fintype.card (Bits M) = 2^M ∧ Fintype.card (Bits M × Bits M) = 2^(2*M) ∧
    2*(s+M) - 2*M = 2*s ∧ 3*(s+2*M) - 2*(3*M) = 3*s := by
  simp [Bits,F,ZMod.card,two_mul,pow_add]
  omega
