import RhoFloor.Frontier.Track75Aronhold
import Mathlib.Tactic.LinearCombination

namespace RhoFloor.Track75
variable {R : Type} [CommRing R]

def blend (r : R) (u v : Ternary R) : Ternary R :=
  ⟨r*u.a+v.a, r*u.b+v.b, r*u.c+v.c, r*u.d+v.d, r*u.e+v.e,
   r*u.f+v.f, r*u.g+v.g, r*u.h+v.h, r*u.i+v.i, r*u.j+v.j⟩

theorem affine_cube (x y z r : R) (v : Ternary R) :
    aronhold (blend (2*r) (cube3 x y z) v) =
      2 * aronhold (blend r (cube3 x y z) v) - aronhold v := by
  simp only [aronhold,blend,cube3]
  ring

def mix (u v w : Ternary R) (a b c : R) : Ternary R :=
  ⟨a*u.a+b*v.a+c*w.a,
   a*u.b+b*v.b+c*w.b,
   a*u.c+b*v.c+c*w.c,
   a*u.d+b*v.d+c*w.d,
   a*u.e+b*v.e+c*w.e,
   a*u.f+b*v.f+c*w.f,
   a*u.g+b*v.g+c*w.g,
   a*u.h+b*v.h+c*w.h,
   a*u.i+b*v.i+c*w.i,
   a*u.j+b*v.j+c*w.j⟩

theorem mix_double (u v w : Ternary R) (a b c : R) :
    aronhold (mix u v w (2*a) (2*b) (2*c)) = 16*aronhold (mix u v w a b c) := by
  let t := mix u v w a b c
  have h : mix u v w (2*a) (2*b) (2*c) = blend 1 t t := by
    simp only [t,mix,blend]
    congr 1 <;> ring
  rw [h]
  change aronhold (blend 1 t t) = 16 * aronhold t
  simp only [aronhold,blend]
  ring


theorem quartic_zero {K : Type} [Field K] [CharZero K] (f : K → K → K → K)
    (d : ∀ a b c, f (2*a) (2*b) (2*c) = 16 * f a b c)
    (u : ∀ a b c, f (2*a) b c = 2*f a b c - f 0 b c)
    (v : ∀ a b c, f a (2*b) c = 2*f a b c - f a 0 c)
    (w : ∀ a b c, f a b (2*c) = 2*f a b c - f a b 0)
    (a b c : K) : f a b c = 0 := by
  have e (x y z : K) := d x y z
  simp_rw [u,v,w] at e
  have z : f 0 0 0 = 0 := by linear_combination (-1/15)*e 0 0 0
  have x1 : f a 0 0 = 0 := by
    have p := e a 0 0
    rw [z] at p
    linear_combination (-1/14)*p
  have x2 : f 0 b 0 = 0 := by
    have p := e 0 b 0
    rw [z] at p
    linear_combination (-1/14)*p
  have x3 : f 0 0 c = 0 := by
    have p := e 0 0 c
    rw [z] at p
    linear_combination (-1/14)*p
  have y1 : f 0 b c = 0 := by
    have p := e 0 b c
    rw [x3,x2,z] at p
    linear_combination (-1/12)*p
  have y2 : f a 0 c = 0 := by
    have p := e a 0 c
    rw [x3,x1,z] at p
    linear_combination (-1/12)*p
  have y3 : f a b 0 = 0 := by
    have p := e a b 0
    rw [x2,x1,z] at p
    linear_combination (-1/12)*p
  have p := e a b c
  rw [y1,y2,y3,x1,x2,x3,z] at p
  linear_combination (-1/8)*p

def pointCube (p : Fin 3 → R) := cube3 (p 0) (p 1) (p 2)

theorem rank_three_zero {K : Type} [Field K] [CharZero K]
    (p q r : Fin 3 → K) (x y z : K) :
    pf8 (ottaviani (mix (pointCube p) (pointCube q) (pointCube r) x y z)) = 0 := by
  let U := pointCube p
  let V := pointCube q
  let W := pointCube r
  let f := fun a b c => aronhold (mix U V W a b c)
  have e : f x y z = 0 := by
    apply quartic_zero f (mix_double U V W)
    · intro a b c
      have h (t : K) : mix U V W t b c = blend t U (mix U V W 0 b c) := by
        simp only [mix,blend]
        congr 1 <;> ring
      change aronhold (mix U V W (2*a) b c) =
        2 * aronhold (mix U V W a b c) - aronhold (mix U V W 0 b c)
      rw [h (2*a),h a]
      exact affine_cube _ _ _ _ _
    · intro a b c
      have h (t : K) : mix U V W a t c = blend t V (mix U V W a 0 c) := by
        simp only [mix,blend]
        congr 1 <;> ring
      change aronhold (mix U V W a (2*b) c) =
        2 * aronhold (mix U V W a b c) - aronhold (mix U V W a 0 c)
      rw [h (2*b),h b]
      exact affine_cube _ _ _ _ _
    · intro a b c
      have h (t : K) : mix U V W a b t = blend t W (mix U V W a b 0) := by
        simp only [mix,blend]
        congr 1 <;> ring
      change aronhold (mix U V W a b (2*c)) =
        2 * aronhold (mix U V W a b c) - aronhold (mix U V W a b 0)
      rw [h (2*c),h c]
      exact affine_cube _ _ _ _ _
  have h := aronhold_pfaffian (mix U V W x y z)
  change aronhold (mix U V W x y z) = 0 at e
  rw [e,neg_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

end RhoFloor.Track75
