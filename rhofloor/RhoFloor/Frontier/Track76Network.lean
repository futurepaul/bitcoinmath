module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
noncomputable section
namespace RhoFloor.Track76

/-- Distance labels from each source. The punctured labels are lower bounds
on walk length after deleting the first argument. They need not be finite
shortest distances: one may truncate unreachable values at g. -/
structure Geometry (V I : Type) (g : ℕ) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  src : I → V
  dst : I → V
  dist : I → V → ℕ
  self : ∀ i, dist i (src i) = 0
  zero : ∀ i u, dist i u = 0 → src i = u
  step : ∀ i {u v}, adj u v → dist i u + 1 = dist i v ∨ dist i v + 1 = dist i u
  prev : ∀ i u, 0 < dist i u → ∃ z, adj z u ∧ dist i z + 1 = dist i u
  avoid : V → I → V → ℕ
  start : ∀ u i, src i ≠ u → avoid u i (src i) = 0
  move : ∀ u i {v w}, v ≠ u → w ≠ u → adj v w → avoid u i w ≤ avoid u i v + 1
  /-- Two distinct last ports close a cycle together with a shortest path. -/
  girth : ∀ i {z u v}, adj z u → adj v u → z ≠ v →
    dist i z + 1 = dist i u → g ≤ dist i u + avoid u i v + 1

variable {V I P F E : Type} {g B T : ℕ} [Field F]

/-- Each packet is one scalar coordinate. Causality and decoding are in
kernel form: zero local data imply zero output, equivalently the linear
functional factors through the local observations. -/
structure Code (G : Geometry V I g) (P F : Type) [Field F] (B T : ℕ) where
  tail : P → V
  head : P → V
  edge : ∀ p, G.adj (tail p) (head p)
  time : P → ℕ
  pos : ∀ p, 0 < time p
  stop : ∀ p, time p ≤ T
  send : P → (I × Fin B → F) →ₗ[F] F
  causal : ∀ p x, send p x ≠ 0 →
    (∃ a, G.src a.1 = tail p ∧ x a ≠ 0) ∨
    ∃ q, head q = tail p ∧ time q < time p ∧ send q x ≠ 0
  decode : ∀ a x, x a ≠ 0 →
    (∃ b, G.src b.1 = G.dst a.1 ∧ x b ≠ 0) ∨
    ∃ p, head p = G.dst a.1 ∧ time p ≤ T ∧ send p x ≠ 0

namespace Code
variable {G : Geometry V I g} (C : Code G P F B T)

def Seen (x : I × Fin B → F) (u : V) (r : ℕ) : Prop :=
  (∃ a, G.src a.1 = u ∧ x a ≠ 0) ∨ ∃ p, C.head p = u ∧ C.time p ≤ r ∧ C.send p x ≠ 0

theorem trace {x : I × Fin B → F} {u : V} {r : ℕ} (h : C.Seen x u r) :
    ∃ a, x a ≠ 0 ∧ G.dist a.1 u ≤ r := by
  induction r using Nat.strong_induction_on generalizing u with
  | ind r ih =>
    rcases h with ⟨a, rfl, ha⟩ | ⟨p, rfl, ht, hp⟩
    · exact ⟨a, ha, (G.self _).le.trans (Nat.zero_le _)⟩
    have hh : C.Seen x (C.tail p) (C.time p - 1) := by
      rcases C.causal p x hp with h | ⟨q,hq,hlt,hn⟩
      · exact .inl h
      exact .inr ⟨q,hq,by omega,hn⟩
    have := C.pos p
    obtain ⟨a,ha,hd⟩ := ih _ (by omega) hh
    exact ⟨a,ha,by rcases G.step a.1 (C.edge p) with h | h <;> omega⟩

theorem punctured {x : I × Fin B → F} {u v : V} {r : ℕ}
    (h : C.Seen x v r) (hv : v ≠ u) (hu : ¬ C.Seen x u r) :
    ∃ a, x a ≠ 0 ∧ G.avoid u a.1 v ≤ r := by
  induction r using Nat.strong_induction_on generalizing v with
  | ind r ih =>
    rcases h with ⟨a,rfl,ha⟩ | ⟨p,rfl,ht,hp⟩
    · exact ⟨a, ha, (G.start _ _ hv).le.trans (Nat.zero_le _)⟩
    have hh : C.Seen x (C.tail p) (C.time p - 1) := by
      rcases C.causal p x hp with h | ⟨q,hq,hlt,hn⟩
      · exact .inl h
      exact .inr ⟨q,hq,by omega,hn⟩
    have hno : ¬ C.Seen x u (C.time p - 1) := by
      rintro (h | ⟨q,hq,hlt,hn⟩)
      · exact hu (.inl h)
      exact hu (.inr ⟨q,hq,by omega,hn⟩)
    have ht' : C.tail p ≠ u := fun e => hno (e ▸ hh)
    have := C.pos p
    obtain ⟨a,ha,hd⟩ := ih _ (by omega) hh ht' hno
    exact ⟨a,ha,by have := G.move u a.1 ht' hv (C.edge p); omega⟩

def mask (S : I → Prop) : (I × Fin B → F) →ₗ[F] (I × Fin B → F) := by
  classical
  exact { toFun := fun x a => if S a.1 then x a else 0
          map_add' := by intro x y; ext a; by_cases h : S a.1 <;> simp [h]
          map_smul' := by intro c x; ext a; by_cases h : S a.1 <;> simp [h] }

theorem masked {S : I → Prop} {x : I × Fin B → F} {a : I × Fin B}
    (h : mask S x a ≠ 0) : S a.1 := by
  classical
  by_contra hn
  simp [mask, hn] at h

theorem mask_agree (p : P) (x : I × Fin B → F) (S S' : I → Prop)
    (h : ∀ i, G.dist i (C.tail p) < C.time p → (S i ↔ S' i)) :
    C.send p (mask S x) = C.send p (mask S' x) := by
  classical
  by_contra hn
  have hn := sub_ne_zero.mpr hn
  rw [← map_sub] at hn
  have hh : C.Seen (mask S x - mask S' x) (C.tail p) (C.time p - 1) := by
    rcases C.causal p _ hn with h | ⟨q,hq,hlt,hn⟩
    · exact .inl h
    exact .inr ⟨q,hq,by omega,hn⟩
  obtain ⟨a,ha,hd⟩ := C.trace hh
  have := C.pos p
  simp [mask, h a.1 (by omega)] at ha

def front (G : Geometry V I g) (j : ℕ) (z u : V) (i : I) : Prop :=
  G.dist i z + 1 = j ∧ G.dist i u = j

def Silent (x : I × Fin B → F) (j s : ℕ) : Prop :=
  ∀ p, C.time p ≤ j + s → C.send p (mask (front G j (C.tail p) (C.head p)) x) = 0

/-- First arrival from a single geodesic branch cannot enter through
another port before the cycle threshold. -/
theorem quiet_branch {x : I × Fin B → F} {j s : ℕ} (hj : 0 < j)
    (hg : j + j + s < g) (hs : C.Silent x j s) {z u : V} (hz : G.adj z u) :
    ¬ C.Seen (mask (front G j z u) x) u (j + s) := by
  let y := mask (front G j z u) x
  suffices ∀ r, r ≤ j + s → ¬ C.Seen y u r from this _ le_rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr seen
    rcases seen with ⟨a,ha,hn⟩ | ⟨p,he,ht,hp⟩
    · have h := (masked hn).2
      rw [← ha, G.self] at h
      omega
    have hp' := C.pos p
    have hh : C.Seen y (C.tail p) (C.time p - 1) := by
      rcases C.causal p y hp with h | ⟨q,hq,hlt,hn⟩
      · exact .inl h
      exact .inr ⟨q,hq,by omega,hn⟩
    have hno := ih (C.time p - 1) (by omega) (by omega)
    have ne : C.tail p ≠ u := fun e => hno (e ▸ hh)
    obtain ⟨a,ha,hd⟩ := C.punctured hh ne hno
    obtain ⟨h1,h2⟩ := masked ha
    have ht' : z = C.tail p := by
      by_contra hne
      have h := G.girth a.1 hz (he ▸ C.edge p) hne (h1.trans h2.symm)
      omega
    apply hp
    simpa only [← ht',he] using hs p (by omega)

end Code
end RhoFloor.Track76
