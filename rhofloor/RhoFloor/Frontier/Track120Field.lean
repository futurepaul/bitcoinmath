module
public import RhoFloor.Frontier.Track120Tables
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
namespace RhoFloor.Track120
open Track113

-- Coordinates in the basis 1,u. Multiplication by u sends (a,b) to (b,a-b).
abbrev Quad := ℤ × ℤ
def timesU (x : Quad) : Quad := (x.2,x.1-x.2)
def powerU : ℕ → Quad
  | 0 => (1,0)
  | n+1 => timesU (powerU n)

def exponent (k : ℕ) := if k = 23 then 2 else if k = 1 ∨ k = 24 ∨ k = 26 then 1 else 0

def degree (x y z w i j s t : Bool) :=
  exponent (4*x.toNat+2*i.toNat+s.toNat) + exponent (8+4*y.toNat+2*j.toNat+s.toNat) +
  exponent (16+4*z.toNat+2*i.toNat+t.toNat) + exponent (24+4*w.toNat+2*j.toNat+t.toNat)

def enabled (x y z w i j s t : Bool) :=
  switch 7 9 s x i * switch 9 2 s y j * switch 4 10 t z i * switch 11 6 t w j

def quadTerm (n : ℕ) (i j s t : Bool) : Quad :=
  let x := n.testBit
  if enabled (x 1) (x 0) (x 3) (x 2) i j s t = 1 then
    powerU (degree (x 1) (x 0) (x 3) (x 2) i j s t) else (0,0)

def fieldCycle (n : ℕ) :=
  overBit fun i => overBit fun j => overBit fun s => overBit (quadTerm n i j s)

theorem field_cells : volume 4 4 4 = 12 ∧ ∀ i : Fin 16,
    fieldCycle i = if i.val = 11 then ((0,1) : Quad) else ((g i : ℤ),0) := by decide +kernel

noncomputable section
def u : ℝ := (Real.sqrt 5 - 1)/2
def eval (x : Quad) : ℝ := x.1 + x.2*u

theorem root : 0 < u ∧ u^2 + u = 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have n := Real.sqrt_nonneg 5
  unfold u
  constructor <;> nlinarith

theorem powers (m : ℕ) : eval (powerU m) = u^m := by
  induction m with
  | zero => simp [powerU,eval]
  | succ m ih =>
    rw [pow_succ,← ih,powerU]
    unfold eval timesU
    push_cast
    linear_combination -((powerU m).2:ℝ) * root.2

theorem real_g (i : Fin 16) : eval (fieldCycle i) =
    if i.val = 11 then u else (g i : ℝ) := by
  rw [field_cells.2]
  split <;> simp [eval]

theorem tensor_cells (t : ℕ) (x : Fin t → Fin 16) (h : ∀ i, (x i).val ≠ 11) :
    volume (4*t) (4*t) (4*t) = 12*t ∧ volume (6*t) (7*t) (4*t) = 17*t ∧
    (∏ i, eval (fieldCycle (x i))) = ∏ i, (g (x i) : ℝ) ∧
    (∏ i, unitG (x i)) = ∏ i, g (x i) := by
  simp [volume,real_g,h,unit_g.2]
  omega

theorem no_rational_root (a : ℚ) (ha : 0 ≤ a) (eq : a^2 + a = 1) : False := by
  have e : (a:ℝ)^2 + a = 1 := by exact_mod_cast eq
  have p : (0:ℝ) ≤ a := by exact_mod_cast ha
  have irr : Irrational (Real.sqrt 5) := by
    exact_mod_cast (show Nat.Prime 5 by decide).irrational_sqrt
  apply irr.ne_rat (2*a+1)
  push_cast
  have q : (2*(a:ℝ)+1)^2 = 5 := by nlinarith
  exact q ▸ Real.sqrt_sq (show 0 ≤ 2*(a:ℝ)+1 by positivity)

theorem field_obstruction (a b c d e : ℚ) (ha : 0 ≤ a)
    (ab : a+b = 1) (ad : a+d = 1) (cd : c+d = 1) (ed : e+d = 1)
    (bc : b = c*e) : False := by
  have hc : c = a := by linarith
  have he : e = a := by linarith
  rw [hc,he] at bc
  exact no_rational_root a ha (by nlinarith)

end
end RhoFloor.Track120
