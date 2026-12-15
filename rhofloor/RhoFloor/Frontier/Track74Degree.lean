module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

abbrev F := ZMod 2
abbrev Cube (n : ℕ) := Fin n → F

theorem bit (b : F) : b = 0 ∨ b = 1 := by revert b; decide

@[simp] theorem twice (x : F) : x + x = 0 := by revert x; decide

theorem cancel (x y : F) : x + y + y = x := by rw [add_assoc, twice, add_zero]

def sign (b : F) : ℝ := if b = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := rfl
@[simp] theorem sign_one : sign 1 = -1 := by simp [sign]
@[simp] theorem sign_sq (x : F) : sign x ^ 2 = 1 := by simp [sign]
theorem sign_add (x y : F) : sign (x + y) = sign x * sign y := by
  rcases bit x with rfl|rfl <;> rcases bit y with rfl|rfl <;> simp

@[simp] theorem cube_size (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube, F, ZMod.card]

variable {V : Type} [AddCommGroup V] {d e : ℕ} {f g : V → F}

def diff (f : V → F) (a x : V) := f (x + a) + f x

/-- Boolean algebraic degree, by iterated additive differences. -/
def Deg : ℕ → (V → F) → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ u, Deg d (diff f u)

theorem Deg.const (c : F) (d : ℕ) : Deg d (fun _ : V => c) := by
  induction d generalizing c with
  | zero => exact fun _ _ => rfl
  | succ d ih => exact fun _ => ih _

theorem Deg.mono (hf : Deg d f) (h : d ≤ e) : Deg e f := by
  induction d generalizing e f with
  | zero =>
    have he : f = fun _ => f 0 := funext fun x => hf x 0
    rw [he]; exact .const _ _
  | succ d ih =>
    cases e with
    | zero => omega
    | succ e => exact fun u => ih (hf u) (by omega)

theorem Deg.add (hf : Deg d f) (hg : Deg d g) : Deg d (fun x => f x + g x) := by
  induction d generalizing f g with
  | zero => exact fun x y => congrArg₂ (· + ·) (hf x y) (hg x y)
  | succ d ih =>
    intro u
    convert ih (hf u) (hg u) using 1
    funext x; exact add_add_add_comm _ _ _ _

theorem Deg.sum {ι : Type} (s : Finset ι) (p : ι → V → F) (h : ∀ i ∈ s, Deg d (p i)) :
    Deg d (fun x => ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .const _ _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Deg.shift (hf : Deg d f) (a : V) : Deg d (fun x => f (x+a)) := by
  induction d generalizing f with
  | zero => exact fun x y => hf _ _
  | succ d ih =>
    intro u
    convert ih (hf u) using 1
    funext x; simp only [diff, add_right_comm x u a]

theorem Deg.mul (hf : Deg d f) (hg : Deg e g) : Deg (d+e) (fun x => f x * g x) := by
  induction d generalizing e f g with
  | zero =>
    rw [zero_add]
    have he : f = fun _ => f 0 := funext fun x => hf x 0
    rw [he]
    rcases bit (f 0) with h|h
    · simp only [h, zero_mul]; exact .const _ _
    · simpa only [h, one_mul] using hg
  | succ d ih =>
    induction e generalizing g with
    | zero =>
      have he : g = fun _ => g 0 := funext fun x => hg x 0
      rw [he]
      rcases bit (g 0) with h|h
      · simp only [h, mul_zero]; exact .const _ _
      · simpa only [h, mul_one] using hf
    | succ e jh =>
      intro u
      have h' := jh (hg u)
      rw [Nat.succ_add] at h'
      have h := (ih (hf u) (hg.shift u)).add h'
      convert h using 1
      · exact Nat.succ_add d e
      funext x
      simp only [diff, add_mul, mul_add]
      rw [add_assoc, ← add_assoc (f x * g (x + u)), twice, zero_add]

theorem Deg.affine (hf : Deg 1 f) (x y z : V) :
    f (x+y+z) + f x = f (y+z) + f 0 := by
  simpa [diff, add_assoc] using hf (y+z) x 0

theorem Deg.linear {f : V → F} (h : ∀ x y, f (x+y) = f x + f y) : Deg 1 f := by
  intro u x y
  simp only [diff, h, add_comm (f x) (f u), add_comm (f y) (f u), cancel]

theorem Deg.coord {ι : Type} (i : ι) : Deg 1 (fun x : ι → F => x i) :=
  .linear fun _ _ => rfl

theorem Deg.pre {U : Type} [AddCommGroup U] (hf : Deg d f) (a : U → V)
    (ha : ∀ x y, a (x+y) = a x + a y) : Deg d (fun x => f (a x)) := by
  induction d generalizing f with
  | zero => exact fun _ _ => hf _ _
  | succ d ih =>
    intro u
    convert ih (hf (a u)) using 1
    funext x; simp only [diff, ha]

/-- Depth counts binary products only. Both inputs may reuse arbitrary earlier wires. -/
inductive Layer (V : Type) [AddCommGroup V] : ℕ → (V → F) → Prop
  | base {f : V → F} (h : Deg 1 f) : Layer V 0 f
  | lift {d : ℕ} {f : V → F} : Layer V d f → Layer V (d+1) f
  | xor {d : ℕ} {f g : V → F} : Layer V d f → Layer V d g → Layer V d (fun x => f x + g x)
  | gate {d : ℕ} {f g : V → F} : Layer V d f → Layer V d g → Layer V (d+1) (fun x => f x * g x)

theorem Layer.degree (h : Layer V d f) : Deg (2^d) f := by
  induction h with
  | base h => exact h
  | lift _ ih => exact ih.mono (by rw [pow_succ]; omega)
  | xor _ _ a b => exact a.add b
  | gate _ _ a b => rw [pow_succ, mul_two]; exact a.mul b

end RhoFloor.Track74
