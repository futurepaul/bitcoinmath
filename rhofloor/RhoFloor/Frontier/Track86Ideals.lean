module

public import RhoFloor.Frontier.Track86Edges
public import RhoFloor.Frontier.Track86Gram
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

/-- The seven square-free monomials of degree at most two on a three-bit scope. -/
def localForm (p : Fin 7 → ℝ) (a b c ab ac bc : ℝ) :=
  p 0 + p 1*a + p 2*b + p 3*c + p 4*ab + p 5*ac + p 6*bc

def Vanishes (p : Fin 7 → ℝ) (f : Bool → Bool → Bool) :=
  ∀ x y : Bool, let a := (sign x : ℝ)
                let b := (sign y : ℝ)
                let c := (sign (f x y) : ℝ)
                localForm p a b c (a*b) (a*c) (b*c) = 0

variable {I : Type} (o a b c : I) (p : Fin 7 → ℝ)

def localLift : Mat I →ₗ[ℚ] ℝ where
  toFun X := p 0*X o o + p 1*X o a + p 2*X o b + p 3*X o c +
    p 4*X a b + p 5*X a c + p 6*X b c
  map_add' X Y := by simp only [Matrix.add_apply,Rat.cast_add]; ring
  map_smul' q X := by simp only [Matrix.smul_apply,smul_eq_mul,Rat.cast_mul,
    RingHom.id_apply,Rat.smul_def]; ring

variable {X : Mat I} {y : Bool}

theorem full_quad (h : quadEq X o a b c y) (ho : X o o = 1)
    (hp : Vanishes p (fun u v => (u && v) ^^ y)) :
    localLift o a b c p X = 0 := by
  obtain ⟨h1,h2,h3⟩ := h
  have s : (1:ℝ) + X o a - (sign y:ℝ) * X o c - (sign y:ℝ) * X a c = 0 := by exact_mod_cast h1
  have t : (1:ℝ) + X o b - (sign y:ℝ) * X o c - (sign y:ℝ) * X b c = 0 := by exact_mod_cast h2
  have z : (1:ℝ) + X o a + X o b - X a b - 2*(sign y:ℝ)*X o c = 0 := by exact_mod_cast h3
  have h00 := hp false false
  have h01 := hp false true
  have h10 := hp true false
  have h11 := hp true true
  cases y <;>
    simp [localForm,localLift,sign,ho] at h00 h01 h10 h11 s t z ⊢
  · linear_combination
      ((1+(X o a:ℝ)+X o b+X a b)/4)*h00 + ((1+(X o a:ℝ)-X o b-X a b)/4)*h01 +
      ((1-(X o a:ℝ)+X o b-X a b)/4)*h10 + ((1-(X o a:ℝ)-X o b+X a b)/4)*h11 -
      (p 5)*s - (p 6)*t - ((p 3-p 5-p 6)/2)*z
  · linear_combination
      ((1+(X o a:ℝ)+X o b+X a b)/4)*h00 + ((1+(X o a:ℝ)-X o b-X a b)/4)*h01 +
      ((1-(X o a:ℝ)+X o b-X a b)/4)*h10 + ((1-(X o a:ℝ)-X o b+X a b)/4)*h11 +
      (p 5)*s + (p 6)*t + ((p 3-p 5-p 6)/2)*z

theorem full_xor (h : xorEq X o a b c y) (ho : X o o = 1) (hs : X.IsHermitian)
    (hp : Vanishes p (fun u v => (u ^^ v) ^^ y)) :
    localLift o a b c p X = 0 := by
  obtain ⟨h1,h2,h3⟩ := h
  have he : X a c = X c a := hs.isSymm.apply _ _
  have h00 := hp false false
  have h01 := hp false true
  have h10 := hp true false
  have h11 := hp true true
  cases y <;>
    simp [localForm,localLift,sign,ho,he,h1,h2,h3] at h00 h01 h10 h11 ⊢
  · linear_combination
      ((1+(X o a:ℝ)+X o b+X o c)/4)*h00 + ((1+(X o a:ℝ)-X o b-X o c)/4)*h01 +
      ((1-(X o a:ℝ)+X o b-X o c)/4)*h10 + ((1-(X o a:ℝ)-X o b+X o c)/4)*h11
  · linear_combination
      ((1+(X o a:ℝ)+X o b-X o c)/4)*h00 + ((1+(X o a:ℝ)-X o b+X o c)/4)*h01 +
      ((1-(X o a:ℝ)+X o b+X o c)/4)*h10 + ((1-(X o a:ℝ)-X o b-X o c)/4)*h11

theorem localLift_eval (x : Cube I) (hx : x o = false) :
    let u := (sign (x a):ℝ)
    let v := (sign (x b):ℝ)
    let w := (sign (x c):ℝ)
    localLift o a b c p (vecMulVec (spin x) (spin x)) = localForm p u v w (u*v) (u*w) (v*w) := by
  simp [localForm,localLift,vecMulVec,spin,hx,show sign false = 1 from rfl]
