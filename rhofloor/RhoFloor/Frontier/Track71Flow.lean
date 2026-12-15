module

public import RhoFloor.Frontier.Track71Graph
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace RhoFloor.Track71
open Finset

variable {V I : Type} [Fintype V] [DecidableEq V] {G : UGraph V} {u v : V}

theorem clipped_exists (G : UGraph V) (d : ℕ) (u v : V) :
    ∃ r, v ∈ ball G u r ∨ r = d + 1 := ⟨_, Or.inr rfl⟩

def clippedDist (G : UGraph V) (d : ℕ) (u v : V) :=
  Nat.find (clipped_exists G d u v)

theorem clippedDist_le (d : ℕ) (w : UWalk G u v) : clippedDist G d u v ≤ w.len :=
  Nat.find_min' _ (.inl (walk_mem_ball w))

theorem clippedDist_far {d : ℕ} (h : v ∉ ball G u d) : clippedDist G d u v = d + 1 := by
  rcases Nat.find_spec (clipped_exists G d u v) with hm | hm
  · have hle : clippedDist G d u v ≤ d + 1 := Nat.find_min' _ (.inr rfl)
    change v ∈ ball G u (clippedDist G d u v) at hm
    by_contra he
    have hd : clippedDist G d u v ≤ d := by omega
    exact h ((monotone_nat_of_le_succ (f := ball G u) (fun _ => ball_step)) hd hm)
  · exact hm

theorem row_distance {n d : ℕ} (hd : MaxDeg G 4) (hn : 4 * 3^d ≤ n)
    (u : V) {v : Fin n → V} (hv : Function.Injective v) :
    n * (d + 1) ≤ 2 * ∑ j, clippedDist G d u (v j) := by
  let near := fun j => v j ∈ ball G u d
  let far := univ.filter (fun j => ¬ near j)
  have hc : #(univ.filter near) ≤ #(ball G u d) :=
    card_le_card_of_injOn v (fun _ h => (mem_filter.mp h).2) hv.injOn
  have hp : #(univ.filter near) + #far = n := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := univ) near)
  have hb := moore_four hd u d
  have h : n ≤ 2 * #far := by omega
  calc
    _ ≤ 2 * #far * (d + 1) := Nat.mul_le_mul_right _ h
    _ = 2 * ∑ j ∈ far, clippedDist G d u (v j) := by
      rw [sum_congr rfl (fun j hj => clippedDist_far (G := G) (u := u) (v := v j)
        (d := d) (mem_filter.mp hj).2), sum_const, smul_eq_mul, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))

theorem cyclic_shift_averaging {n d : ℕ} (hd : MaxDeg G 4) (hn : 4 * 3^d ≤ n)
    (u : Fin n → V) {v : Fin n → V} (hv : Function.Injective v) :
    ∃ k : Fin n, n * (d + 1) ≤ 2 * ∑ i, clippedDist G d (u i) (v (i - k)) := by
  have : NeZero n := ⟨by have : 0 < 3^d := Nat.pow_pos (by decide); omega⟩
  suffices (∑ _ : Fin n, n * (d + 1)) ≤
      ∑ k : Fin n, 2 * ∑ i, clippedDist G d (u i) (v (i - k)) by
    obtain ⟨k,_,hk⟩ := exists_le_of_sum_le univ_nonempty this
    exact ⟨k,hk⟩
  rw [← mul_sum _ _ 2, sum_comm (f := fun k i => clippedDist G d (u i) (v (i - k))),mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Fintype.sum_equiv (Equiv.subLeft i) (fun k => clippedDist G d (u i) (v (i - k))) (fun j => clippedDist G d (u i) (v j))
    (fun _ => rfl)]
  exact row_distance hd hn _ hv

abbrev Routes (G : UGraph V) (u v : V) := List (ℚ × UWalk G u v)

def mass : Routes G u v → ℚ
  | [] => 0
  | (q,_) :: xs => q + mass xs

def load (e : Sym2 V) : Routes G u v → ℚ
  | [] => 0
  | (q,w) :: xs => q * w.edges.count e + load e xs

variable [Fintype I]

structure MCFlow (G : UGraph V) (demands : I → V × V) (rate : ℚ) where
  paths : ∀ i, Routes G (demands i).1 (demands i).2
  nonneg : ∀ i, ∀ p ∈ paths i, 0 ≤ p.1
  amount : ∀ i, mass (paths i) = rate
  capacity : ∀ e ∈ edgeSet G, ∑ i, load e (paths i) ≤ 1

theorem count_traversals (w : UWalk G u v) :
    ∑ e ∈ edgeSet G, w.edges.count e = w.len := by
  rw [UWalk.len, ← SimpleGraph.Walk.length_edges]
  have hs : ∀ e ∈ w.edges, e ∈ edgeSet G := fun _ he =>
    SimpleGraph.mem_edgeFinset.mpr (w.edges_subset_edgeSet he)
  generalize w.edges = l at hs ⊢
  induction l with
  | nil => simp
  | cons e l ih =>
    have he := hs e (by simp)
    simp only [List.count_cons,beq_iff_eq,sum_add_distrib,sum_ite_eq,he,↓reduceIte,
      ih (fun x hx => hs x (by simp [hx])),List.length_cons]

theorem routes_distance (L : ℕ) (hl : ∀ w : UWalk G u v, L ≤ w.len)
    (ps : Routes G u v) (hp : ∀ p ∈ ps, 0 ≤ p.1) :
    mass ps * L ≤ ∑ e ∈ edgeSet G, load e ps := by
  induction ps with
  | nil => simp [mass,load]
  | cons p ps ih =>
    obtain ⟨q,w⟩ := p
    simp only [mass, load, add_mul, sum_add_distrib, ← mul_sum, ← Nat.cast_sum,
      count_traversals]
    exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hl w)
      (hp (q,w) (by simp))) (ih fun x hx => hp x (by simp [hx]))

theorem flow_metric_bound {D : I → V × V} {rate : ℚ} (F : MCFlow G D rate)
    (L : I → ℕ) (hl : ∀ i (w : UWalk G (D i).1 (D i).2), L i ≤ w.len) :
    rate * ↑(∑ i, L i) ≤ (#(edgeSet G) : ℚ) := by
  rw [Nat.cast_sum, mul_sum]
  calc
    _ ≤ ∑ i, ∑ e ∈ edgeSet G, load e (F.paths i) := by
      refine sum_le_sum fun i _ => ?_
      simpa only [F.amount] using routes_distance (L i) (hl i) _ (F.nonneg i)
    _ = ∑ e ∈ edgeSet G, ∑ i, load e (F.paths i) := sum_comm
    _ ≤ ∑ _ ∈ edgeSet G, (1 : ℚ) := sum_le_sum F.capacity
    _ = _ := by simp

theorem flow_capacity {D : I → V × V} {rate : ℚ} (F : MCFlow G D rate) (d : ℕ) :
    rate * ↑(∑ i, clippedDist G d (D i).1 (D i).2) ≤ (#(edgeSet G) : ℚ) :=
  flow_metric_bound F _ fun _ => clippedDist_le d

end RhoFloor.Track71
