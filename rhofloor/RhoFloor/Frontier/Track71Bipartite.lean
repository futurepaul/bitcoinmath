module

public import RhoFloor.Frontier.Track71Shannon
public import RhoFloor.Frontier.Track71Butterfly

@[expose] public section

namespace RhoFloor.Track71
open Finset

structure BiInstance (m n e k l : ℕ) where
  edge : Fin e → Fin m × Fin n
  left : Fin k → Fin m × Fin m
  right : Fin l → Fin n × Fin n

namespace BiInstance
variable {m n e k l : ℕ} (T : BiInstance m n e k l)

def graph : UGraph (Fin (m+n)) where
  adj x y := ∃ i, (x.val = (T.edge i).1.val ∧ y.val = m + (T.edge i).2.val) ∨
      (y.val = (T.edge i).1.val ∧ x.val = m + (T.edge i).2.val)
  symm := by rintro _ _ ⟨i,h⟩; exact ⟨i,h.symm⟩
  loopless := by rintro x ⟨i,h⟩; have := (T.edge i).1.isLt; omega
  dec := by unfold DecidableRel; infer_instance

def pairs : Fin (k+l) → Fin (m+n) × Fin (m+n) :=
  Fin.addCases (fun i => ((T.left i).1.castAdd n,(T.left i).2.castAdd n))
    (fun i => (Fin.natAdd m (T.right i).1,Fin.natAdd m (T.right i).2))

abbrev Code (R : ℝ) := BipartiteIntraPartCode (Fin m) (Fin n) (Fin e)
  (fun i => (T.edge i).1) (fun i => (T.edge i).2) T.left T.right (fun _ => 1) R

theorem upper {R : ℝ} (h : T.Code R) : 2 * (k + (l : ℝ)) * R ≤ e := by
  simpa using bipartite_shannon h

/-- Check all unordered pairs, their orientation and the number of distinct edges. -/
def census : Prop :=
  (∑ v, deg T.graph v) = 2 * e ∧
  (∀ i, (T.pairs i).1 < (T.pairs i).2 ∧ ¬ T.graph.adj (T.pairs i).1 (T.pairs i).2) ∧
  (∀ x y : Fin (m+n), x < y → ((x.val < m ↔ y.val < m) ↔ ∃ i, T.pairs i = (x,y)))

theorem edge_count (hc : T.census) : #(edgeSet T.graph) = e :=
  Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ((handshaking _).trans hc.1)

theorem routing_upper (hc : T.census) {r : ℚ} (F : MCFlow T.graph T.pairs r) :
    r * ((k + (l : ℚ)) * 2) ≤ e := by
  have h : ∀ i (w : UWalk T.graph (T.pairs i).1 (T.pairs i).2), 2 ≤ w.len := by
    intro i w
    have hne := (hc.2.1 i).1.ne
    have hn := (hc.2.1 i).2
    generalize (T.pairs i).1 = a at *
    generalize (T.pairs i).2 = b at *
    cases w with
    | nil => contradiction
    | cons ha w =>
      rw [UWalk.len,SimpleGraph.Walk.length_cons]
      have : w.length ≠ 0 := by
        intro he
        cases SimpleGraph.Walk.eq_of_length_eq_zero he
        exact hn ha
      omega
  simpa [T.edge_count hc] using flow_metric_bound F (fun _ => 2) h

end BiInstance

def trianglePairs : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(0,2),(1,2)]

def k23 : BiInstance 2 3 6 1 3 where
  edge := ![(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)]
  left := ![(0,1)]
  right := trianglePairs

def k33minus : BiInstance 3 3 8 3 3 where
  edge := ![(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)]
  left := trianglePairs
  right := trianglePairs

def k33 : BiInstance 3 3 9 3 3 where
  edge := ![(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]
  left := trianglePairs
  right := trianglePairs

theorem k23_census : k23.census := by unfold BiInstance.census; decide +kernel
theorem k33minus_census : k33minus.census := by unfold BiInstance.census; decide +kernel
theorem k33_census : k33.census := by unfold BiInstance.census; decide +kernel

theorem bipartite_counts :
    (#(edgeSet k23.graph), #(univ.image k23.pairs)) = (6,4) ∧
    (#(edgeSet k33minus.graph), #(univ.image k33minus.pairs)) = (8,6) ∧
    (#(edgeSet k33.graph), #(univ.image k33.pairs)) = (9,6) := by
  rw [k23.edge_count k23_census,k33minus.edge_count k33minus_census,k33.edge_count k33_census]
  decide

def twoHop {V : Type} {G : UGraph V} {a c : V} (b : V) (p : G.adj a b) (q : G.adj b c) :
    UWalk G a c := .cons p (.cons q .nil)

def k23Paths : ∀ i, Routes k23.graph (k23.pairs i).1 (k23.pairs i).2
  | 0 => [(1/4,twoHop 2 (by decide) (by decide)),
          (1/4,twoHop 3 (by decide) (by decide)),
          (1/4,twoHop 4 (by decide) (by decide))]
  | 1 => [(3/8,twoHop 0 (by decide) (by decide)),
          (3/8,twoHop 1 (by decide) (by decide))]
  | 2 => [(3/8,twoHop 0 (by decide) (by decide)),
          (3/8,twoHop 1 (by decide) (by decide))]
  | 3 => [(3/8,twoHop 0 (by decide) (by decide)),
          (3/8,twoHop 1 (by decide) (by decide))]

set_option maxHeartbeats 3000000 in
def k23Flow : MCFlow k23.graph k23.pairs (3/4) where
  paths := k23Paths
  nonneg := by decide +kernel
  amount := by decide +kernel
  capacity := by
    have h : ∀ u v : Fin 5, ∑ i, load s(u,v) (k23Paths i) ≤ 1 := by decide +kernel
    intro e _
    exact Sym2.inductionOn e h

theorem k23_li_li {R : ℝ} (C : k23.Code R) : R ≤ 3/4 := by
  have h := k23.upper C
  norm_num at h
  linarith

theorem k23_routing_optimum :
    Nonempty (MCFlow k23.graph k23.pairs (3/4)) ∧
    ∀ r, MCFlow k23.graph k23.pairs r → r ≤ 3/4 := by
  refine ⟨⟨k23Flow⟩,fun _ F => ?_⟩
  have h := k23.routing_upper k23_census F
  norm_num at h
  linarith

def k33minusPaths : ∀ i, Routes k33minus.graph (k33minus.pairs i).1 (k33minus.pairs i).2
  | 0 => [(1/6,twoHop 3 (by decide) (by decide)),
          (1/6,twoHop 4 (by decide) (by decide)),
          (1/3,twoHop 5 (by decide) (by decide))]
  | 1 => [(1/3,twoHop 3 (by decide) (by decide)),
          (1/3,twoHop 4 (by decide) (by decide))]
  | 2 => [(1/3,twoHop 3 (by decide) (by decide)),
          (1/3,twoHop 4 (by decide) (by decide))]
  | 3 => [(1/6,twoHop 0 (by decide) (by decide)),
          (1/6,twoHop 1 (by decide) (by decide)),
          (1/3,twoHop 2 (by decide) (by decide))]
  | 4 => [(1/3,twoHop 0 (by decide) (by decide)),
          (1/3,twoHop 1 (by decide) (by decide))]
  | 5 => [(1/3,twoHop 0 (by decide) (by decide)),
          (1/3,twoHop 1 (by decide) (by decide))]

set_option maxHeartbeats 3000000 in
def k33minusFlow : MCFlow k33minus.graph k33minus.pairs (2/3) where
  paths := k33minusPaths
  nonneg := by decide +kernel
  amount := by decide +kernel
  capacity := by
    have h : ∀ u v : Fin 6, ∑ i, load s(u,v) (k33minusPaths i) ≤ 1 := by decide +kernel
    intro e _
    exact Sym2.inductionOn e h

theorem k33minus_li_li {R : ℝ} (C : k33minus.Code R) : R ≤ 2/3 := by
  have h := k33minus.upper C
  norm_num at h
  linarith

theorem k33minus_routing_optimum :
    Nonempty (MCFlow k33minus.graph k33minus.pairs (2/3)) ∧
    ∀ r, MCFlow k33minus.graph k33minus.pairs r → r ≤ 2/3 := by
  refine ⟨⟨k33minusFlow⟩,fun _ F => ?_⟩
  have h := k33minus.routing_upper k33minus_census F
  norm_num at h
  linarith

def k33Paths : ∀ i, Routes k33.graph (k33.pairs i).1 (k33.pairs i).2
  | 0 => [(1/4,twoHop 3 (by decide) (by decide)),
          (1/4,twoHop 4 (by decide) (by decide)),
          (1/4,twoHop 5 (by decide) (by decide))]
  | 1 => [(1/4,twoHop 3 (by decide) (by decide)),
          (1/4,twoHop 4 (by decide) (by decide)),
          (1/4,twoHop 5 (by decide) (by decide))]
  | 2 => [(1/4,twoHop 3 (by decide) (by decide)),
          (1/4,twoHop 4 (by decide) (by decide)),
          (1/4,twoHop 5 (by decide) (by decide))]
  | 3 => [(1/4,twoHop 0 (by decide) (by decide)),
          (1/4,twoHop 1 (by decide) (by decide)),
          (1/4,twoHop 2 (by decide) (by decide))]
  | 4 => [(1/4,twoHop 0 (by decide) (by decide)),
          (1/4,twoHop 1 (by decide) (by decide)),
          (1/4,twoHop 2 (by decide) (by decide))]
  | 5 => [(1/4,twoHop 0 (by decide) (by decide)),
          (1/4,twoHop 1 (by decide) (by decide)),
          (1/4,twoHop 2 (by decide) (by decide))]

set_option maxHeartbeats 3000000 in
def k33Flow : MCFlow k33.graph k33.pairs (3/4) where
  paths := k33Paths
  nonneg := by decide +kernel
  amount := by decide +kernel
  capacity := by
    have h : ∀ u v : Fin 6, ∑ i, load s(u,v) (k33Paths i) ≤ 1 := by decide +kernel
    intro e _
    exact Sym2.inductionOn e h

theorem k33_li_li {R : ℝ} (C : k33.Code R) : R ≤ 3/4 := by
  have h := k33.upper C
  norm_num at h
  linarith

theorem k33_routing_optimum :
    Nonempty (MCFlow k33.graph k33.pairs (3/4)) ∧
    ∀ r, MCFlow k33.graph k33.pairs r → r ≤ 3/4 := by
  refine ⟨⟨k33Flow⟩,fun _ F => ?_⟩
  have h := k33.routing_upper k33_census F
  norm_num at h
  linarith

end RhoFloor.Track71
