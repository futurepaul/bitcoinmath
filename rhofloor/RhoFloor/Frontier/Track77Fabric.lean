module

public import RhoFloor.Frontier.Track77Cuts
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi

@[expose] public section
noncomputable section
namespace RhoFloor.Track77.Fabric
open Finset

abbrev Word (m : ℕ) := Fin (m+1) → Bool
abbrev Edge (m : ℕ) (G : Type) := Fin (m+1) × Bool × G

variable {m : ℕ} {G : Type} [AddCommGroup G]

def step (g : Fin (m+1) → G) (t : Fin (m+1)) (b : Bool) := if b then g t else 0

def offset (g : Fin (m+1) → G) (k : Word m) := ∑ t, step g t (k t)

/-- Stage t has a straight edge and a translation edge at each wire. -/
structure Switches (m : ℕ) (G : Type) [AddCommGroup G] where
  g : Fin (m+1) → G
  parity : G →+ ZMod 2
  low : parity (g 0) = 1
  high : ∀ t, t ≠ 0 → parity (g t) = 0
  complete : Function.Bijective (offset g)

variable (B : Switches m G)

def dest (k : Word m) (i : G) := i + offset B.g k

theorem all_pairs (i : G) : Function.Bijective (fun k => dest B k i) :=
  (Equiv.addLeft i).bijective.comp B.complete

def move (e : Edge m G) := e.2.2 + step B.g e.1 e.2.1

def grad (p : ℕ → G → ℝ) (e : Edge m G) :=
  p (e.1.val+1) (move B e) - p e.1.val e.2.2

variable [Fintype G]

/-- Signed edge flow on an undirected graph. Testing against all potentials
is conservation at all vertices, by taking point indicators. -/
def Feasible (rate : Word m → ℝ) :=
  ∃ f : Word m → G → Edge m G → ℝ,
    (∀ k i p, ∑ e, f k i e * grad B p e = rate k * (p (m+1) (dest B k i) - p 0 i)) ∧
    (∀ e, ∑ k, ∑ i, |f k i e| ≤ 1)

def unit (k : Word m) (l : Word m) : ℝ := if k = l then 1 else 0
def uniform (m : ℕ) (R : ℝ) (_ : Word m) : ℝ := R / Fintype.card (Word m)

omit [Fintype G] in
theorem endpoint_parity (k : Word m) (i : G) :
    B.parity (dest B k i) = B.parity i + (if k 0 then 1 else 0) := by
  rw [dest,offset,map_add,map_sum,sum_eq_single (0 : Fin (m+1))]
  · cases k 0 <;> simp [step,B.low]
  · intro t _ h
    cases k t <;> simp [step,B.high t h]
  · simp

/-- Prefix sums give the unique forward route for a control word. -/
def position (k : Word m) (i : G) (t : ℕ) :=
  i + ∑ j ∈ range t, if h : j < m+1 then step B.g ⟨j,h⟩ (k ⟨j,h⟩) else 0

omit [Fintype G] in
theorem position_step (k : Word m) (i : G) (t : Fin (m+1)) :
    position B k i (t.val+1) = position B k i t.val + step B.g t (k t) := by
  unfold position
  rw [sum_range_succ,dite_eq_left t.isLt,add_assoc]

omit [Fintype G] in
theorem position_end (k : Word m) (i : G) : position B k i (m+1) = dest B k i := by
  unfold dest offset
  rw [sum_fin_eq_sum_range]
  rfl

variable [DecidableEq G]

def route (r : Word m → ℝ) (k : Word m) (i : G) (e : Edge m G) :=
  if k e.1 = e.2.1 then if position B k i e.1 = e.2.2 then r k else 0 else 0

theorem route_conservation (r : Word m → ℝ) (k : Word m) (i : G) (p : ℕ → G → ℝ) :
    ∑ e, route B r k i e * grad B p e = r k * (p (m+1) (dest B k i) - p 0 i) := by
  let u := fun j => p j (position B k i j)
  calc
    _ = ∑ t : Fin (m+1), r k * (u (t.val+1) - u t.val) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_prod_type]
      simp [route,ite_mul,grad,move,u,position_step,sum_ite_irrel]
    _ = _ := by
      rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun j => u (j+1) - u j),sum_range_sub]
      simp [u,position_end,show position B k i 0 = i by simp [position]]

theorem routing (r : Word m → ℝ) (hr : ∀ k, 0 ≤ r k)
    (h : ∀ t b, ∑ k, (if k t = b then r k else 0) ≤ 1) : Feasible B r := by
  refine ⟨route B r,route_conservation B r,?_⟩
  rintro ⟨t,b,x⟩
  apply le_trans _ (h t b)
  apply le_of_eq
  refine sum_congr rfl fun k _ => ?_
  by_cases e : k t = b
  · let d := position B k 0 t.val
    have he (i : G) : position B k i t.val = x ↔ i = x - d := by
      rw [eq_sub_iff_add_eq]
      simp [d,position]
    simp [route,e,he,apply_ite abs,abs_of_nonneg (hr k)]
  · simp [route,e]

theorem unit_primal (k : Word m) : Feasible B (unit k) := by
  apply routing
  · intro l; unfold unit; split <;> norm_num
  intro t b
  apply le_trans (b := ∑ l, unit k l)
  · refine sum_le_sum fun l _ => ?_
    unfold unit
    split_ifs <;> norm_num
  simp [unit]

private def toggle (t : Fin (m+1)) : Equiv.Perm (Word m) where
  toFun k s := if s = t then !(k s) else k s
  invFun k s := if s = t then !(k s) else k s
  left_inv k := by funext s; by_cases h : s = t <;> simp [h]
  right_inv k := by funext s; by_cases h : s = t <;> simp [h]

theorem half_words (t : Fin (m+1)) (b : Bool) (x : ℝ) :
    2 * ∑ k : Word m, (if k t = b then x else 0) = Fintype.card (Word m) * x := by
  rw [two_mul]
  conv_lhs => lhs; rw [← Equiv.sum_comp (toggle t) (fun k => if k t = b then x else 0)]
  rw [← sum_add_distrib]
  have he (k : Word m) :
      (if toggle t k t = b then x else 0) + (if k t = b then x else 0) = x := by
    simp only [toggle,Equiv.coe_fn_mk,ite_true]
    cases k t <;> cases b <;> simp
  simp [he]

theorem uniform_primal : Feasible B (uniform m 2) := by
  apply routing
  · intro l; unfold uniform; positivity
  intro t b
  have e := half_words t b (2 / Fintype.card (Word m))
  rw [mul_div_cancel₀ _ (by positivity)] at e
  unfold uniform
  linarith

end RhoFloor.Track77.Fabric
