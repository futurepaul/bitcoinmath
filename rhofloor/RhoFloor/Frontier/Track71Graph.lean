module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace RhoFloor.Track71
open Finset

structure UGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u
  dec : DecidableRel adj

variable {V : Type} (G : UGraph V)

instance : DecidableRel G.adj := G.dec

abbrev UGraph.simple : SimpleGraph V :=
  ⟨G.adj, ⟨fun _ _ => G.symm⟩, ⟨G.loopless⟩⟩

instance : DecidableRel G.simple.Adj := G.dec

abbrev UWalk := G.simple.Walk

abbrev UWalk.len {G : UGraph V} {u v : V} (w : UWalk G u v) := w.length

variable [Fintype V]

def neighbors (u : V) := G.simple.neighborFinset u
def deg (u : V) := #(neighbors G u)
def MaxDeg (Δ : ℕ) := ∀ u, deg G u ≤ Δ
def edgeSet := G.simple.edgeFinset

theorem handshaking : 2 * #(edgeSet G) = ∑ u, deg G u :=
  G.simple.sum_degrees_eq_twice_card_edges.symm

@[simp] theorem mem_edges {u v : V} : s(u,v) ∈ edgeSet G ↔ G.adj u v :=
  SimpleGraph.mem_edgeFinset

@[simp] theorem mem_neighbors {u v : V} : v ∈ neighbors G u ↔ G.adj u v :=
  SimpleGraph.mem_neighborFinset _ _ _

variable [DecidableEq V]

/-- Include the root at radius zero. Shell index zero means distance one. -/
def ball (u : V) : ℕ → Finset V
  | 0 => {u}
  | r + 1 => ball u r ∪ (ball u r).biUnion (neighbors G)

def shell (u : V) (r : ℕ) := ball G u (r + 1) \ ball G u r

variable {G} {u v : V} {r Δ : ℕ}

theorem ball_step : ball G u r ⊆ ball G u (r + 1) := by
  rw [ball]
  exact subset_union_left

theorem ball_move (hu : v ∈ ball G u r) {z : V} (h : G.adj v z) :
    z ∈ ball G u (r + 1) := by
  rw [ball]
  exact mem_union_right _ (mem_biUnion.mpr ⟨v, hu, (mem_neighbors G).mpr h⟩)

theorem walk_mem_ball (w : UWalk G u v) : v ∈ ball G u w.len := by
  suffices ∀ {a b : V} (p : UWalk G a b), a ∈ ball G b p.length by
    simpa [UWalk.len] using this w.reverse
  intro a b p
  induction p with
  | nil => simp [ball]
  | cons h _ ih => exact ball_move ih (G.symm h)

theorem ball_to_walk (h : v ∈ ball G u r) : ∃ w : UWalk G u v, w.len ≤ r := by
  induction r generalizing v with
  | zero =>
    simp [ball] at h
    subst v
    exact ⟨.nil, le_rfl⟩
  | succ r ih =>
    rw [ball, mem_union, mem_biUnion] at h
    rcases h with h | ⟨x,hx,he⟩
    · obtain ⟨w,hw⟩ := ih h
      exact ⟨w, hw.trans (Nat.le_succ _)⟩
    obtain ⟨w,hw⟩ := ih hx
    refine ⟨(.cons (G.symm ((mem_neighbors G).mp he)) w.reverse :
      UWalk G v u).reverse, ?_⟩
    rw [UWalk.len, SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_reverse]
    exact Nat.succ_le_succ hw

theorem shell_prev (h : v ∈ shell G u r) :
    ∃ x ∈ ball G u r, G.adj x v := by
  obtain ⟨h,hv⟩ := mem_sdiff.mp h
  simpa only [ball, mem_union, or_iff_right hv, mem_biUnion, mem_neighbors] using h

theorem shell_bound (hd : MaxDeg G Δ) (u : V) (r : ℕ) :
    #(shell G u r) ≤ Δ * (Δ - 1)^r := by
  induction r with
  | zero =>
    rw [pow_zero, mul_one]
    apply le_trans _ (hd u)
    apply card_le_card
    intro x hx
    obtain ⟨y,hy,he⟩ := shell_prev hx
    simp [ball] at hy
    exact (mem_neighbors G).mpr (hy ▸ he)
  | succ r ih =>
    let fresh := fun x => neighbors G x \ ball G u r
    have sub : shell G u (r + 1) ⊆ (shell G u r).biUnion fresh := by
      intro x hx
      obtain ⟨y,hy,he⟩ := shell_prev hx
      have hn := (mem_sdiff.mp hx).2
      exact mem_biUnion.mpr ⟨y, mem_sdiff.mpr ⟨hy,fun h => hn (ball_move h he)⟩,
        mem_sdiff.mpr ⟨(mem_neighbors G).mpr he,fun h => hn (ball_step h)⟩⟩
    have bound (x : V) (hx : x ∈ shell G u r) : #(fresh x) ≤ Δ - 1 := by
      obtain ⟨y,hy,he⟩ := shell_prev hx
      have hs : fresh x ⊆ (neighbors G x).erase y := by
        intro z hz
        obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
        exact mem_erase.mpr ⟨fun e => hz' (e.symm ▸ hy),hz⟩
      apply (card_le_card hs).trans
      rw [card_erase_of_mem ((mem_neighbors G).mpr (G.symm he))]
      exact Nat.sub_le_sub_right (hd x) 1
    refine (card_le_card sub).trans (card_biUnion_le.trans
      ((sum_le_card_nsmul _ _ _ bound).trans ?_))
    rw [smul_eq_mul,pow_succ,← mul_assoc]
    exact Nat.mul_le_mul_right _ ih

theorem ball_shell_card (G : UGraph V) (u : V) (r : ℕ) :
    #(ball G u (r + 1)) = #(ball G u r) + #(shell G u r) := by
  rw [shell, card_sdiff_of_subset ball_step, Nat.add_sub_of_le (card_le_card ball_step)]

theorem moore_ball_bound (hd : MaxDeg G Δ) (u : V) (r : ℕ) :
    #(ball G u r) ≤ 1 + Δ * ∑ t ∈ range r, (Δ - 1)^t := by
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    rw [ball_shell_card, sum_range_succ, mul_add, ← add_assoc]
    exact Nat.add_le_add ih (shell_bound hd _ _)

theorem moore_four (hd : MaxDeg G 4) (u : V) (r : ℕ) :
    #(ball G u r) ≤ 2 * 3^r - 1 := by
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    have h : #(shell G u r) ≤ 4 * 3^r := shell_bound hd _ _
    have : 0 < 3^r := Nat.pow_pos (by decide)
    rw [ball_shell_card, pow_succ]
    omega

theorem moore_three (hd : MaxDeg G 3) (u : V) (r : ℕ) :
    #(ball G u r) ≤ 3 * 2^r - 2 := by
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    have h : #(shell G u r) ≤ 3 * 2^r := shell_bound hd _ _
    have : 0 < 2^r := Nat.pow_pos (by decide)
    rw [ball_shell_card, pow_succ]
    omega

end RhoFloor.Track71
