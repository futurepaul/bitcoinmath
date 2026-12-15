module

public import RhoFloor.Frontier.Track67Program

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

variable {m s : ℕ}

/-- Directions for a fixed-data cell. A normal is represented by its
control functional and its data coefficients. -/
def closedHyps (f : Fin s → Cube m →ₗ[B] B) (π : Equiv.Perm (Fin s))
    (b : Cube m →ₗ[B] B) (d : Cube s) : Prop :=
  ∀ (x : Cube s) (h : Cube m), b h + ∑ i, d i * (f i h * x (π i)) = 0

theorem graph_directions (f : Fin s → Cube m →ₗ[B] B) (π : Equiv.Perm (Fin s))
    (hf : ∀ i, f i ≠ 0) (b : Cube m →ₗ[B] B) (d : Cube s)
    (h : closedHyps f π b d) : b = 0 ∧ d = 0 := by
  have hb : b = 0 := by apply LinearMap.ext; intro u; simpa using h 0 u
  refine ⟨hb, funext fun i => ?_⟩
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp (hf i)
  have he : d i * f i v = 0 := by simpa [hb,Pi.single_apply] using h (Pi.single (π i) 1) v
  exact (mul_eq_zero.mp he).resolve_right hv

def parityRow (m : ℕ) (i : Fin (m+1)) : Cube m →ₗ[B] B :=
  Fin.lastCases (motive := fun _ => Cube m →ₗ[B] B)
    (∑ j, LinearMap.proj j) (fun j => LinearMap.proj j) i

def control (a : Cube m) (i : Fin (m+1)) : B :=
  parityRow m i a + if i = Fin.last m then (m : B) + 1 + 1 else 0

def ringCell (shift : Cube (m+1) → Cube m) (p : Cube m × Cube (m+1)) :
    Cube m × Cube (m+1) :=
  let a := p.1 + shift p.2
  (a, fun i => p.2 i + control a i * p.2 (finRotate _ i))

private theorem parity_gap (a : Cube m) : ¬ ∀ i, control a i = 1 := by
  intro h
  have ha (j : Fin m) : a j = 1 := by
    simpa [control,parityRow] using h j.castSucc
  have hc := h (Fin.last m)
  simp [control,parityRow,LinearMap.sum_apply,ha,add_assoc] at hc

open scoped Fin.NatCast in
theorem ring_bijective (shift : Cube (m+1) → Cube m) :
    Function.Bijective (ringCell shift) := by
  apply Function.Injective.bijective_of_finite
  rintro ⟨a,x⟩ ⟨b,y⟩ e
  have h : a + shift x = b + shift y := congrArg Prod.fst e
  have hd := congrArg Prod.snd e
  simp only [ringCell, h] at hd
  have step (i : Fin (m+1)) (hi : x i ≠ y i) :
      control (b + shift y) i = 1 ∧ x (i+1) ≠ y (i+1) := by
    have he := congrFun hd i
    rw [finRotate_apply] at he
    constructor
    · rcases bit (control (b + shift y) i) with hz|ho
      · simp [hz,hi] at he
      exact ho
    exact fun ee => hi (add_right_cancel (by rwa [ee] at he))
  have xy : x = y := by
    by_contra hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have all (n : ℕ) : x (i + (Nat.cast n : Fin (m+1))) ≠ y (i + (Nat.cast n : Fin (m+1))) := by
      induction n with
      | zero => simpa using hi
      | succ n ih => simpa [add_assoc] using (step _ ih).2
    apply parity_gap (b + shift y)
    intro j
    simpa using (step _ (all (j-i).val)).1
  subst y
  exact Prod.ext (add_right_cancel h) rfl

def normalValue (b : Cube m →ₗ[B] B) (d : Cube s) (p : Cube m × Cube s) : B :=
  b p.1 + ∑ i, d i * p.2 i

/-- This includes zero shift and every data-dependent control translation. -/
theorem ring_no_normal (hm : 1 ≤ m) (shift : Cube (m+1) → Cube m)
    (b : Cube m →ₗ[B] B) (d : Cube (m+1))
    (hc : ∀ x a a', normalValue b d (ringCell shift (a,x)) =
      normalValue b d (ringCell shift (a',x))) : b = 0 ∧ d = 0 := by
  apply graph_directions (parityRow m) (finRotate _)
  · intro i
    induction i using Fin.lastCases with
    | last =>
      intro he
      have hh := DFunLike.congr_fun he (Pi.single (⟨0,hm⟩ : Fin m) 1)
      simp [parityRow,LinearMap.sum_apply,Pi.single_apply] at hh
    | cast j =>
      intro he
      have hh := DFunLike.congr_fun he (Pi.single j 1)
      simp [parityRow] at hh
  intro x h
  have he := hc x (h + shift x) (shift x)
  simp only [normalValue,ringCell,add_assoc h, double,add_zero,map_zero,zero_add,control] at he
  simp_rw [add_mul,add_left_comm (x _),mul_add,sum_add_distrib,← add_assoc (b h)] at he
  exact add_right_cancel (he.trans (zero_add _).symm)

def twist (x : Cube (m+3)) : Cube (m+2) := Pi.single 0 (x 0 * x 2)

theorem twisted_ring (b : Cube (m+2) →ₗ[B] B) (d : Cube (m+3))
    (hc : ∀ x a a', normalValue b d (ringCell twist (a,x)) =
      normalValue b d (ringCell twist (a',x))) : b = 0 ∧ d = 0 :=
  ring_no_normal (by omega) twist b d hc

end RhoFloor.Track90
