module

public import RhoFloor.Frontier.Track80Koszul

/-! Independence of representatives and the nonzero triple for the path formula. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Track80.Koszul
variable {R : Type*} [CommRing R] {x : Fin 4 → R} {a b c : K1 R} {u v : K3 R}

def values (x : Fin 4 → R) (a b c : K1 R) : Set R :=
  {z | ∃ u v, defining x a b c u v ∧ z = triple a c u v}

private theorem dadd (x : Fin 4 → R) (p q : K3 R) :
    d3 x (p+q) = d3 x p + d3 x q := by ext <;> simp [d3] <;> ring

private theorem left_change (hb : d1 x b = 0) (t : K2 R) (h : defining x a b c u v) :
    defining x (a+d2 x t) b c (u+m12 b t) v ∧
    triple (a+d2 x t) c (u+m12 b t) v = triple a c u v := by
  refine ⟨⟨?_,h.2⟩,?_⟩
  · rw [dadd,leibniz12,hb,h.1,zero_smul]
    ext <;> simp [m11] <;> ring
  · have e := leibniz23 x t v
    rw [h.2] at e
    have eq : triple (a+d2 x t) c (u+m12 b t) v =
        triple a c u v + (m13 (d2 x t) v + m22 t (m11 b c)) := by
      simp [triple,m13,m31,m12,m22,m11]; ring
    rw [eq,e,add_zero]

private theorem right_change (hb : d1 x b = 0) (t : K2 R) (h : defining x a b c u v) :
    defining x a b (c+d2 x t) u (v + -m12 b t) ∧
    triple a (c+d2 x t) u (v + -m12 b t) = triple a c u v := by
  refine ⟨⟨h.1,?_⟩,?_⟩
  · have neg (p : K3 R) : d3 x (-p) = -d3 x p := by ext <;> simp [d3] <;> ring
    rw [dadd,neg,leibniz12,hb,h.2,zero_smul]
    ext <;> simp [m11] <;> ring
  · have e := leibniz23 x t u
    rw [h.1] at e
    have eq : triple a (c+d2 x t) u (v + -m12 b t) =
        triple a c u v - (m13 (d2 x t) u + m22 t (m11 a b)) := by
      simp [triple,m13,m31,m12,m22,m11]; ring
    rw [eq,e,sub_zero]

private theorem middle_change (ha : d1 x a = 0) (hc : d1 x c = 0) (t : K2 R)
    (h : defining x a b c u v) :
    defining x a (b+d2 x t) c (u + -m12 a t) (v+m12 c t) ∧
    triple a c (u + -m12 a t) (v+m12 c t) = triple a c u v := by
  have neg (p : K3 R) : d3 x (-p) = -d3 x p := by ext <;> simp [d3] <;> ring
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [dadd,neg,leibniz12,ha,h.1,zero_smul]
    ext <;> simp [m11] <;> ring
  · rw [dadd,leibniz12,hc,h.2,zero_smul]
    ext <;> simp [m11] <;> ring
  · simp [triple,m13,m31,m12]; ring

theorem representatives (ha : d1 x a = 0) (hb : d1 x b = 0) (hc : d1 x c = 0)
    (p q r : K2 R) :
    values x (a+d2 x p) (b+d2 x q) (c+d2 x r) = values x a b c := by
  have move {a b c : K1 R} (ha : d1 x a = 0) (hb : d1 x b = 0) (hc : d1 x c = 0)
      (p q r : K2 R) : values x a b c ⊆ values x (a+d2 x p) (b+d2 x q) (c+d2 x r) := by
    rintro z ⟨u,v,h,rfl⟩
    have plus (a : K1 R) (ha : d1 x a = 0) (p : K2 R) : d1 x (a+d2 x p) = 0 := by
      rw [show d1 x (a+d2 x p) = d1 x a + d1 x (d2 x p) by simp [d1]; ring,
        ha,(complex x p 0 0).1,add_zero]
    obtain ⟨h1,e1⟩ := left_change hb p h
    obtain ⟨h2,e2⟩ := right_change hb r h1
    obtain ⟨h3,e3⟩ := middle_change (plus _ ha p) (plus _ hc r) q h2
    exact ⟨_,_,h3,(e3.trans (e2.trans e1)).symm⟩
  refine Set.Subset.antisymm ?_ (move ha hb hc p q r)
  have plus (a : K1 R) (ha : d1 x a = 0) (p : K2 R) : d1 x (a+d2 x p) = 0 := by
    rw [show d1 x (a+d2 x p) = d1 x a + d1 x (d2 x p) by simp [d1]; ring,
      ha,(complex x p 0 0).1,add_zero]
  have neg (p : K2 R) : d2 x (-p) = -d2 x p := by ext <;> simp [d2] <;> ring
  simpa [neg] using move (plus _ ha p) (plus _ hb q) (plus _ hc r) (-p) (-q) (-r)

end RhoFloor.Track80.Koszul

namespace RhoFloor.Track80.PathRing
open Koszul
variable (k : Type*) [Field k]

def alpha : K1 (Ring4 k) := (x k 0,0,0,0)
def beta : K1 (Ring4 k) := (0,x k 2,0,0)
def gamma : K1 (Ring4 k) := (0,0,0,x k 3)
def primitive : K3 (Ring4 k) := (x k 0,0,0,0)

theorem cycles : d1 (x k) (alpha k) = 0 ∧ d1 (x k) (beta k) = 0 ∧
    d1 (x k) (gamma k) = 0 := by
  simp [alpha,beta,gamma,d1,mul_comm (x k 2) (x k 1), kill k 0 0 (by decide),
    kill k 1 2 (by decide),kill k 3 3 (by decide)]

theorem primitives : defining (x k) (alpha k) (beta k) (gamma k) (primitive k) 0 := by
  simp [defining,d3,m11,alpha,beta,gamma,primitive,kill k 0 0 (by decide),
    kill k 2 3 (by decide)]
  change (-x k 0) * x k 1 = 0
  exact (neg_mul (x k 0) (x k 1)).trans ((congrArg Neg.neg (kill k 0 1 (by decide))).trans neg_zero)

theorem triple_value : triple (alpha k) (gamma k) (primitive k) 0 = x k 0*x k 3 := by
  simp [triple,m31,m13,alpha,gamma,primitive,mul_comm]

theorem excludes_zero : 0 ∉ values (x k) (alpha k) (beta k) (gamma k) := by
  rintro ⟨⟨a,b,e,c⟩,⟨u,v,r,d⟩,⟨h,g⟩,eq⟩
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p => p.2.2.2.2.2) g
  apply separate k a b r d
  · simpa [d3,m11,alpha,beta] using h1
  · simpa [d3,m11,beta,gamma,kill k 2 3 (by decide)] using h2
  · simpa [triple,m31,m13,alpha,gamma,mul_comm (x k 3)] using eq.symm

theorem path_massey :
    x k 0*x k 3 ∈ values (x k) (alpha k) (beta k) (gamma k) ∧
    d4 (x k) (x k 0*x k 3) = 0 ∧
    x k 0*x k 3 ∉ indeterminacy (x k) (alpha k) (gamma k) ∧
    ∀ p q r, 0 ∉ values (x k) (alpha k+d2 (x k) p) (beta k+d2 (x k) q)
      (gamma k+d2 (x k) r) := by
  obtain ⟨ha,hb,hc⟩ := cycles k
  refine ⟨⟨_,_,primitives k,(triple_value k).symm⟩,?_,?_,fun p q r => ?_⟩
  · rw [← triple_value]; exact cycle (x k) ha hc (primitives k)
  · rintro ⟨u,v,hu,hv,e⟩
    apply excludes_zero k
    have diff (p q : K3 (Ring4 k)) : d3 (x k) (p-q) = d3 (x k) p - d3 (x k) q := by
      ext <;> simp [d3] <;> ring
    refine ⟨primitive k-u,0-v,⟨by rw [diff,hu,sub_zero]; exact (primitives k).1,
      by rw [diff,hv,sub_zero]; exact (primitives k).2⟩,?_⟩
    rw [show triple (alpha k) (gamma k) (primitive k-u) (0-v) =
      triple (alpha k) (gamma k) (primitive k) 0 - triple (alpha k) (gamma k) u v by
        simp [triple,m31,m13]; ring,triple_value,e,sub_self]
  · rw [representatives ha hb hc]; exact excludes_zero k

end RhoFloor.Track80.PathRing
