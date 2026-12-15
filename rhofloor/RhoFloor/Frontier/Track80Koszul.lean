module

public import RhoFloor.Frontier.Track80PathRing

/-! The four-generator Koszul algebra in lexicographic exterior coordinates.
Degrees zero and four are the coefficient ring. Higher groups vanish. -/

@[expose] public section
namespace RhoFloor.Track80.Koszul

abbrev K1 (R : Type*) := R × R × R × R
abbrev K2 (R : Type*) := R × R × R × R × R × R
abbrev K3 (R : Type*) := R × R × R × R

variable {R : Type*} [CommRing R] (x : Fin 4 → R)

def d1 (a : K1 R) : R := a.1*x 0+a.2.1*x 1+a.2.2.1*x 2+a.2.2.2*x 3

def d2 (a : K2 R) : K1 R :=
  let (p,q,r,s,t,u) := a
  (-p*x 1-q*x 2-r*x 3,p*x 0-s*x 2-t*x 3,q*x 0+s*x 1-u*x 3,r*x 0+t*x 1+u*x 2)

def d3 (a : K3 R) : K2 R :=
  let (p,q,r,s) := a
  (p*x 2+q*x 3,-p*x 1+r*x 3,-q*x 1-r*x 2,p*x 0+s*x 3,q*x 0-s*x 2,r*x 0+s*x 1)

def d4 (z : R) : K3 R := (-z*x 3,z*x 2,-z*x 1,z*x 0)

def m11 (a b : K1 R) : K2 R :=
  let (p,q,r,s) := a
  let (u,v,w,t) := b
  (p*v-q*u,p*w-r*u,p*t-s*u,q*w-r*v,q*t-s*v,r*t-s*w)

def m12 (a : K1 R) (b : K2 R) : K3 R :=
  let (p,q,r,s) := a
  let (u,v,w,t,y,z) := b
  (p*t-q*v+r*u,p*y-q*w+s*u,p*z-r*w+s*v,q*z-r*y+s*t)

def m13 (a : K1 R) (b : K3 R) : R :=
  let (p,q,r,s) := a
  let (u,v,w,t) := b
  p*t-q*w+r*v-s*u

def m31 (b : K3 R) (a : K1 R) : R := -m13 a b

def m22 (a b : K2 R) : R :=
  let (p,q,r,s,t,u) := a
  let (v,w,y,z,c,d) := b
  p*d-q*c+r*z+s*y-t*w+u*v

theorem complex (a : K2 R) (b : K3 R) (c : R) :
    d1 x (d2 x a) = 0 ∧ d2 x (d3 x b) = 0 ∧ d3 x (d4 x c) = 0 := by
  refine ⟨?_,?_,?_⟩
  · simp [d1,d2]; ring
  · ext <;> simp [d2,d3] <;> ring
  · ext <;> simp [d3,d4] <;> ring

theorem associative (a b c : K1 R) (t : K2 R) :
    m12 c (m11 a b) = m12 a (m11 b c) ∧
    m22 (m11 a b) t = m13 a (m12 b t) ∧
    m31 (m12 a t) b = m13 a (m12 b t) := by
  refine ⟨?_,?_,?_⟩
  · ext <;> simp [m11,m12] <;> ring
  · simp [m11,m12,m13,m22]; ring
  · simp [m12,m13,m31]; ring

theorem leibniz11 (a b : K1 R) :
    d2 x (m11 a b) = d1 x a • b - d1 x b • a := by
  ext <;> simp [d1,d2,m11] <;> ring

theorem leibniz12 (a : K1 R) (b : K2 R) :
    d3 x (m12 a b) = d1 x a • b - m11 a (d2 x b) := by
  ext <;> simp [d1,d2,d3,m11,m12] <;> ring

theorem leibniz13 (a : K1 R) (b : K3 R) :
    d4 x (m13 a b) = d1 x a • b - m12 a (d3 x b) := by
  ext <;> simp [d1,d3,d4,m12,m13] <;> ring

theorem leibniz22 (a b : K2 R) :
    d4 x (m22 a b) = m12 (d2 x a) b + m12 (d2 x b) a := by
  ext <;> simp [d2,d4,m22,m12] <;> ring

theorem leibniz23 (a : K2 R) (b : K3 R) :
    m13 (d2 x a) b + m22 a (d3 x b) = 0 := by
  simp [m13,m22,d2,d3]; ring

theorem leibniz14 (a : K1 R) (z : R) :
    d1 x a * z = m13 a (d4 x z) := by
  simp [d1,d4,m13]; ring

def defining (a b c : K1 R) (u v : K3 R) :=
  d3 x u = m11 a b ∧ d3 x v = m11 b c

def triple (a c : K1 R) (u v : K3 R) := m31 u c + m13 a v

theorem cycle {a b c : K1 R} {u v : K3 R} (ha : d1 x a = 0) (hc : d1 x c = 0)
    (h : defining x a b c u v) : d4 x (triple a c u v) = 0 := by
  have e : ∀ p q, d4 x (-p+q) = -d4 x p + d4 x q := by
    intros; ext <;> simp [d4] <;> ring
  rw [triple,m31,e,leibniz13,leibniz13,ha,hc,h.1,h.2,(associative a b c 0).1]
  simp

def indeterminacy (a c : K1 R) : Set R :=
  {z | ∃ u v, d3 x u = 0 ∧ d3 x v = 0 ∧ z = triple a c u v}

theorem change_system {a b c : K1 R} {u v p q : K3 R}
    (h : defining x a b c u v) (g : defining x a b c p q) :
    triple a c p q - triple a c u v ∈ indeterminacy x a c := by
  have sub (r s : K3 R) : d3 x (r-s) = d3 x r - d3 x s := by
    ext <;> simp [d3] <;> ring
  refine ⟨p-u,q-v,by rw [sub,g.1,h.1,sub_self],by rw [sub,g.2,h.2,sub_self],?_⟩
  simp [triple,m31,m13]; ring

end RhoFloor.Track80.Koszul
